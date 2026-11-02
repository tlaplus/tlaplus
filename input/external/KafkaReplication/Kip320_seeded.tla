(*
 * Licensed to the Apache Software Foundation (ASF) under one or more
 * contributor license agreements. See the NOTICE file distributed with
 * this work for additional information regarding copyright ownership.
 * The ASF licenses this file to You under the Apache License, Version 2.0
 * (the "License"); you may not use this file except in compliance with
 * the License. You may obtain a copy of the License at
 *
 *    http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)
\* Modified for a mutation-testing corpus (see SOURCE.md): flattened. The base module
\* KafkaReplication.tla, the Kip279.tla truncation helpers and Util.tla Min/Max that this
\* spec uses are inlined into this root module; FiniteReplicatedLog and IdSequence are
\* vendored unchanged and INSTANCEd as in the original.

\* SEEDED FAULT (KIP-320 first try): identical to Kip320.tla except that the
\* Kip320 section below is replaced by the actions of the upstream
\* Kip320FirstTry.tla (no truncation on becoming follower; lazy truncation on
\* fetch; HW increment / ISR expansion check only the record epoch at the
\* fetch offset, not that the follower is on the leader's current epoch).
------------------------------- MODULE Kip320_seeded -------------------------------
(** 
 * We failed to fence fetch requests properly, which led to KIP-320. Here is a summary
 * of the basic replication rules that we found while verifying this model.
 *
 * 1) Whenever a follower bumps its epoch, it is required to use the OffsetForLeaderEpoch
 *    API to initialize its log. It must not begin fetching until its log matches the 
 *    leader's log up to the follower's end offset.
 * 2) The truncation phase when a replica is becoming a follower must also be fenced. It is
 *    not safe to use the state of a leader in another epoch to find the truncation point
 *    because that state may change.
 * 3) The leader will only bump the high watermark if followers in the ISR have acknowledged
 *    the leader and its epoch.
 * 4) Shrinking the ISR is generally safe, but expanding it requires caution. In particular,
 *    followers must have at least replicated up to the start of the leader's epoch to
 *    ensure that committed data from a previous epoch cannot be lost.
 *)

EXTENDS Integers, TLC

\* ---------------------------------------------------------------------------
\* Inlined from KafkaReplication.tla (core replication state and basic operators)
\* ---------------------------------------------------------------------------

(**
 * This module contains the core Kafka replication state and its basic oeprators.
 * We model a single partition with a constant replication factor. A replica in this
 * model has its own state and can be either a leader or a follower at any given time.
 *
 * The controller in this model does not have its own state, but is able to influence
 * the behavior by directly modify a quorum state (i.e. zookeeper) and by propagating
 * LeaderAndIsr requests to the replicas.
 *)

CONSTANTS 
    Replicas, 
    LogSize, 
    MaxRecords, 
    MaxLeaderEpoch

None == "NONE"
Nil == -1

ASSUME 
    /\ None \notin Replicas
    /\ MaxLeaderEpoch \in Nat

VARIABLES
    \* This is a function from the replicas to their local logs.  
    replicaLog,

    \* This is a function from the replicas to their local state. The replica state contains 
    \* leader/ISR information and the all-important high watermark.
    replicaState,
    
    \* Unique id generator for new records. Every producer write to a leader gets a new id
    \* so that we can ensure records are unique. 
    nextRecordId,

    \* This is a simple id sequence which is used to generate monotonically increasing
    \* leader epochs.
    nextLeaderEpoch,

    \* The LeaderAndIsr request is crucial in Kafka, so we want to model edge cases around 
    \* delivery of the request (e.g. lost requests and duplicates). We use a simple set of
    \* all LeaderAndIsr requests to enable this. Replicas choose arbitrarily from the set 
    \* which request to observe at any time, but generally they will ignore requests which
    \* contain a lower leader epoch than they expect.
    leaderAndIsrRequests,

    \* This is the model's equivalent of the state in Zookeeper, but generally we ignore 
    \* the complexity of Zookeeper itself. Instead we allow simple atomic operation to the 
    \* state directly within individual actions. We also elide details about propagation
    \* of quorum state, which enables ISR update fencing in Kafka. We assume unrealistically
    \* that quorum modifications are instantaneous and observed by all interested parties.
    quorumState
    
vars == <<replicaLog, replicaState, nextLeaderEpoch, nextRecordId, leaderAndIsrRequests, quorumState>> 

LeaderEpochSeq == INSTANCE IdSequence WITH MaxId <- MaxLeaderEpoch, nextId <- nextLeaderEpoch
RecordSeq == INSTANCE IdSequence WITH MaxId <- MaxRecords - 1, nextId <- nextRecordId

\* All records get an id and a leader epoch. To model the behavior of Kafka prior to the 
\* addition of the leader epoch in the message format, we simply ignore the epoch in the message.
LogRecords == [id : RecordSeq!IdSet, epoch : LeaderEpochSeq!IdSet] 

ReplicaLog == INSTANCE FiniteReplicatedLog WITH logs <- replicaLog
ReplicaOpt == Replicas \union {None}
LeaderEpochOpt == LeaderEpochSeq!IdSet \union {Nil}
QuorumState == [leaderEpoch: LeaderEpochOpt,
                leader : ReplicaOpt, 
                isr: SUBSET Replicas]
                
(**
 * Each replica has a cached copy of the quorum state and a local high watermark. These
 * get updated in accordance with the Kafka replication protocol. For example, the leader
 * epoch is updated when a LeaderAndIsr request is received. 
 *)                
ReplicaState == [hw : ReplicaLog!Offsets \union {LogSize}, 
                 leaderEpoch: LeaderEpochOpt,
                 leader : ReplicaOpt, 
                 isr: SUBSET Replicas]

TypeOk ==
    /\ LeaderEpochSeq!TypeOk
    /\ RecordSeq!TypeOk
    /\ ReplicaLog!TypeOk
    /\ replicaState \in [Replicas -> ReplicaState]
    /\ quorumState \in QuorumState
    /\ leaderAndIsrRequests \subseteq QuorumState

Init ==
    /\ LeaderEpochSeq!Init
    /\ RecordSeq!Init
    /\ ReplicaLog!Init
    /\ replicaState = [replica \in Replicas |-> [hw |-> ReplicaLog!StartOffset, 
                                                 leaderEpoch |-> Nil, 
                                                 leader |-> None, 
                                                 isr |-> {}]]
    /\ quorumState = [leaderEpoch |-> Nil,
                      leader |-> None, 
                      isr |-> Replicas]
    /\ leaderAndIsrRequests = {}

(**
 * Check whether a broker believes itself to be the leader. The presumed leader will accept
 * writes, so we depend on replication fencing for correct behavior.
 *)
ReplicaPresumesLeadership(replica) == replicaState[replica].leader = replica
IsTrueLeader(leader) ==
    /\ quorumState.leader = leader 
    /\ ReplicaPresumesLeadership(leader)
    /\ replicaState[leader].leaderEpoch = quorumState.leaderEpoch

\* Inlined from Util.tla.
Max(set) == CHOOSE max \in set : \A val \in set : max \geq val
Min(set) == CHOOSE min \in set : \A val \in set : min \leq val

(**
 * Helper function to "send" a new LeaderAndIsr request. The leader epoch is bumped,
 * the quorum state is updatd, and the new request is added to the LeaderAndIsr request set.
 *)
ControllerUpdateIsr(newLeader, newIsr) == \E newLeaderEpoch \in LeaderEpochSeq!IdSet :
    /\ LeaderEpochSeq!NextId(newLeaderEpoch)
    /\  LET newControllerState == [
            leader |-> newLeader,
            leaderEpoch |-> newLeaderEpoch, 
            isr |-> newIsr] 
        IN  /\ quorumState' = newControllerState 
            /\ leaderAndIsrRequests' = leaderAndIsrRequests \union {newControllerState} 
(**
 * The controller shrinks the ISR upon broker failure. We do not represent node failures
 * explicitly in this model. A broker can be taken out of the ISR and immediately begin
 * fetching, or it can wait some time and fetch later. One way to look at this is that 
 * we do not distinguish between a properly shutdown broker which ceases fetching and 
 * a zombie which may continue to make progres. All states are checked.
 * 
 * Note that the leader can fail or do a controlled shutdown just like any other broker.
 * The leader is set to None in this case and removed from the ISR (as long as there is
 * at least one other replica in the ISR). Election of a new leader is done in a separate
 * step.
 *)
ControllerShrinkIsr == \E replica \in Replicas :
    /\  \/  /\ quorumState.leader = replica
            /\ quorumState.isr = {replica}
            /\ ControllerUpdateIsr(None, quorumState.isr)
        \/  /\ quorumState.leader = replica
            /\ quorumState.isr # {replica}
            /\ ControllerUpdateIsr(None, quorumState.isr \ {replica})
        \/  /\ quorumState.leader # replica
            /\ replica \in quorumState.isr
            /\ ControllerUpdateIsr(quorumState.leader, quorumState.isr \ {replica})
    /\ UNCHANGED <<nextRecordId, replicaLog, replicaState>>

(**
 * Leader election by the controller is triggered by the failure of a broker or the need 
 * to balance leaders. For clean leader election, we choose a member of the ISR and we 
 * bump the leader epoch. In this model, the coice to elect a new leader can be made 
 * arbitarily by the controller. 
 *)
ControllerElectLeader == \E newLeader \in quorumState.isr :
    /\ quorumState.leader # newLeader 
    /\ ControllerUpdateIsr(newLeader, quorumState.isr)
    /\ UNCHANGED <<nextRecordId, replicaLog, replicaState>>

(**
 * A replica will become a leader if it receives a LeaderAndIsr request with a higher
 * epoch than is in its local state. Significantly, the high watermark upon becoming
 * a leader is typically behind the "true" high watermark from the previous leader. 
 *)
BecomeLeader == \E leaderAndIsrRequest \in leaderAndIsrRequests :
    LET leader == leaderAndIsrRequest.leader
    IN  /\ leader # None
        /\ leaderAndIsrRequest.leaderEpoch > replicaState[leader].leaderEpoch
        /\ replicaState' = [replicaState EXCEPT ![leader] = [
                hw |-> @.hw,
                leaderEpoch |-> leaderAndIsrRequest.leaderEpoch,
                leader |-> leader,
                isr |-> leaderAndIsrRequest.isr]]
        /\ UNCHANGED <<nextRecordId, replicaLog, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>

(**
 * A leader will accept a write from a producer as long as it presumes to be the leader.
 * In the event that it is wrong, we expect replication to fail, which will ultimately
 * result in an ISR shrink. Kafka's primary fencing of zombies comes in ISR shrinks.
 *)
LeaderWrite == \E replica \in Replicas, id \in RecordSeq!IdSet, offset \in ReplicaLog!Offsets :
    /\ ReplicaPresumesLeadership(replica)
    /\ RecordSeq!NextId(id)
    /\ LET record == [id |-> id, epoch |-> replicaState[replica].leaderEpoch]
       IN ReplicaLog!Append(replica, record, offset)
    /\ UNCHANGED <<replicaState, nextLeaderEpoch, quorumState, leaderAndIsrRequests>>

(**
 * Only the true leader (that is, the one currently designated in the quorum as the leader)
 * is allowed to update the ISR directly.
 *)
QuorumUpdateLeaderAndIsr(leader, newIsr) ==
    /\ IsTrueLeader(leader)
    /\ quorumState.leader = leader
    /\ quorumState' = [quorumState EXCEPT !.isr = newIsr]
    /\ replicaState' = [replicaState EXCEPT ![leader].isr = newIsr]

(**
 * The weak ISR property says that for any presumed leader, the replicas in its current
 * assumed ISR have replicated logs precisely up to the high watermark. This is a weak
 * property because the leaders are actually elected from the quorum ISR. Disagreement about
 * the true ISR can lead to the loss of committed data. In spite of its weakness, we 
 * intuitively expect it to be true, and it is illustrative to understand the cases in which
 * it doesn't
 *)
WeakIsr == \A r1 \in Replicas :
    \/ ~ ReplicaPresumesLeadership(r1)
    \/ LET  hw == replicaState[r1].hw
       IN   \/ hw = 0
            \/ \A r2 \in replicaState[r1].isr, offset \in 0 .. (hw - 1) : \E record \in LogRecords : 
                /\ ReplicaLog!HasEntry(r1, record, offset)        
                /\ ReplicaLog!HasEntry(r2, record, offset)  

(**
 * The strong ISR property says that if any replica presumes leadership, then all data below
 * its high watermark must be consistently replicated to all members of the true ISR. This 
 * ensures that any data which has been exposed to consumers will be present on any broker 
 * that becomes leader.
 *)
StrongIsr == \A r1 \in Replicas :
    \/ ~ ReplicaPresumesLeadership(r1)
    \/ LET  hw == replicaState[r1].hw
       IN   \/ hw = 0
            \/ \A r2 \in quorumState.isr, offset \in 0 .. (hw - 1) : \E record \in LogRecords : 
                /\ ReplicaLog!HasEntry(r1, record, offset)        
                /\ ReplicaLog!HasEntry(r2, record, offset) 

\* Added for the corpus: symmetry over the (interchangeable) replica ids, used
\* by the .cfg (SYMMETRY ReplicaSymmetry) to keep the state space tractable.
ReplicaSymmetry == Permutations(Replicas)

\* ---------------------------------------------------------------------------
\* Inlined from Kip279.tla (truncation-offset helpers)
\* ---------------------------------------------------------------------------

MatchingOffsets(replica1, replica2) ==
    {entry.offset : entry \in
        {entry \in ReplicaLog!GetAllEntries(replica1) : 
          ReplicaLog!HasEntry(replica2, entry.record, entry.offset)}}

(**
 * To find the offset to truncate to, we verify offset and epoch going backwards 
 * from the end of the follower's log. The truncation offset is one more than the 
 * first offset that matches.
 *
 * TODO: Does this match the implementation?
 *)
FirstNonMatchingOffsetFromTail(leader, follower) ==
    IF ReplicaLog!IsEmpty(leader)
    THEN 0
    ELSE LET matchingOffsets == MatchingOffsets(follower, leader)
         IN IF matchingOffsets = {} 
            THEN 0
            ELSE Max(matchingOffsets) + 1 

\* ---------------------------------------------------------------------------
\* Kip320FirstTry.tla (seeded fault: replaces the Kip320.tla section)
\* ---------------------------------------------------------------------------

(**
 * This was a first attempt at the improved fencing logic in KIP-320. The basic
 * idea was to have the followers send an expected epoch in the fetch request and
 * do the truncation upon receiving a LOG_TRUNCATION error. Rather than only doing
 * the truncation upon becoming a follower, we would simply begin fetching and only 
 * truncate when needed.
 *  
 * However, this model fails to guarantee the StrongIsr property because the leader
 * cannot guarantee that followers are on the same epoch when bumping the high watermark 
 * or expanding the ISR. You can run the model to find an example of this, but 
 * one case involves several fast leader elections and  a leader bumping the high 
 * watermark due to a follower on an older epoch. As the follower catches up to the 
 * current epoch, it may truncate the committed data, which results in a window during 
 * which it could be elected as leader and cause data loss.
 * 
 * Fixing the problem seems to be a simple matter of adding the current epoch to
 * the Fetch request, but then the existing logic of truncating only on leader epoch
 * changes makes more sense. For a given epoch, the follower only needs to truncate
 * once upon observing the new epoch and it should not need truncation again until
 * the next leader change.
 *)

\* Inlined from KafkaReplication.tla (used only by the first-try actions).
ReplicaIsFollowing(follower, leader) == replicaState[follower].leader = leader

(**
 * A follower is considered caught up to a particular offset if the epoch of 
 * the record at the previous offset is the same as what the leader has for
 * the same offset.
 *) 
IsFollowerCaughtUpToLeaderEpoch(leader, follower, endOffset) ==
    /\ ReplicaPresumesLeadership(leader)
    /\ ReplicaIsFollowing(follower, leader) 
    /\  \/ endOffset = 0
        \/  /\ endOffset > 0 
            /\ LET offset == endOffset - 1 IN \E record \in LogRecords : 
                /\ ReplicaLog!HasEntry(leader, record, offset)
                /\ ReplicaLog!HasOffset(follower, offset)
                /\ ReplicaLog!GetRecordAtOffset(follower, offset).epoch = record.epoch 

(**
 * A follower needs truncation if its end offset is ahead of the leader, or if the
 * epoch of the latest record does not match the record with the same offset on the
 * leader.
 *)
FollowerNeedsTruncation(follower, leader) ==
    \/ ReplicaLog!GetEndOffset(follower) > ReplicaLog!GetEndOffset(leader)
    \/ \E record \in LogRecords, offset \in ReplicaLog!Offsets : 
       /\ ReplicaLog!IsLatestEntry(follower, record, offset)
       /\ ReplicaLog!HasOffset(leader, offset)
       /\ ReplicaLog!GetRecordAtOffset(leader, offset).epoch # record.epoch

(**
 * Following KIP-320, truncation is possible at any time if the follower finds that
 * the epoch of its last appended entry does not match the same entry on the leader.
 *)
FollowerTruncate == \E leader, follower \in Replicas :
    /\ ReplicaPresumesLeadership(leader)
    /\ ReplicaIsFollowing(follower, leader)
    /\ FollowerNeedsTruncation(follower, leader)
    /\ LET truncationOffset == FirstNonMatchingOffsetFromTail(leader, follower) 
       IN  /\ ReplicaLog!TruncateTo(follower, truncationOffset)
           /\ replicaState' = [replicaState EXCEPT ![follower].hw = Min({truncationOffset, @})]
    /\ UNCHANGED <<nextRecordId, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>

(**
 * Following KIP-320, we are smarter about incrementing the high watermark. If
 * all replicas in the ISR acknowledge the leader and have matching epochs for 
 * the entry at the current high watermark, then we can increment. The leader
 * is able to verify the epoch of this record when the replica sends a fetch.
 *)
ImprovedLeaderIncHighWatermark == \E leader \in Replicas :
    /\ ReplicaPresumesLeadership(leader)
    /\ LET leaderHw == replicaState[leader].hw 
       IN \E record \in LogRecords : 
        /\ ReplicaLog!HasEntry(leader, record, leaderHw)
        /\ \A follower \in replicaState[leader].isr : IsFollowerCaughtUpToLeaderEpoch(leader, follower, leaderHw + 1)      
    /\ replicaState' = [replicaState EXCEPT ![leader].hw = @ + 1]
    /\ UNCHANGED <<nextRecordId, replicaLog, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>

(**
 * This is KIP-320 fetch behavior. Note the stronger fencing. We can only replicate
 * if the epoch at the end of the log is correct.
 *)
FollowerFetch == \E follower, leader \in Replicas :
    LET followerEndOffset == ReplicaLog!GetEndOffset(follower)
    IN  /\ IsFollowerCaughtUpToLeaderEpoch(leader, follower, followerEndOffset)
        /\ ReplicaLog!ReplicateTo(leader, follower)
        /\ LET  newEndOffset == followerEndOffset + 1
                leaderHw == replicaState[leader].hw
                followerHw == Min({leaderHw, newEndOffset}) 
           IN   replicaState' = [replicaState EXCEPT ![follower].hw = followerHw]
    /\ UNCHANGED <<nextRecordId, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>


LeaderShrinkIsrBetterFencing == \E leader \in Replicas :
    /\ LET isr == replicaState[leader].isr
           endOffset == ReplicaLog!GetEndOffset(leader) 
       IN  \E replica \in isr \ {leader} :
           /\ ~ IsFollowerCaughtUpToLeaderEpoch(leader, replica, endOffset) 
           /\ QuorumUpdateLeaderAndIsr(leader, isr \ {replica})
    /\ UNCHANGED <<nextRecordId, replicaLog, nextLeaderEpoch, leaderAndIsrRequests>>

LOCAL HasHighWatermarkReachedCurrentEpoch(leader) ==
    LET hw == replicaState[leader].hw
    IN  \/ hw = ReplicaLog!GetEndOffset(leader)
        \/ \E record \in LogRecords :
            /\ ReplicaLog!HasEntry(leader, record, hw)
            /\ record.epoch = replicaState[leader].leaderEpoch

(**
 * Note this version includes a bug fix in the ISR expansion logic following a leader election.
 * Basically the leader should not admit any new replicas into the ISR until they have at least
 * caught up to the start of the current epoch. 
 *)   
LeaderExpandIsrBetterFencing == \E leader \in Replicas :
    /\ LET isr == replicaState[leader].isr
           leaderHw == replicaState[leader].hw
       IN  \E replica \in Replicas \ isr :
           /\ IsFollowerCaughtUpToLeaderEpoch(leader, replica, leaderHw)
           /\ HasHighWatermarkReachedCurrentEpoch(leader)
           /\ QuorumUpdateLeaderAndIsr(leader, isr \union {replica})
    /\ UNCHANGED <<nextRecordId, replicaLog, nextLeaderEpoch, leaderAndIsrRequests>>

(**
 * In this model, the replica does not truncate upon becoming follower. It simply begins
 * fetching and relies on receiving a truncation error in order to indicate when truncation 
 * is necessary.
 *)
BecomeFollower == \E leader, replica \in Replicas, leaderAndIsrRequest \in leaderAndIsrRequests :
    /\ leader # replica
    /\ leaderAndIsrRequest.leader = leader
    /\ leaderAndIsrRequest.leaderEpoch > replicaState[replica].leaderEpoch
    /\ replicaState' = [replicaState EXCEPT ![replica] = 
        [leaderEpoch |-> leaderAndIsrRequest.leaderEpoch,                                                          
         leader |-> leader,
         isr |-> leaderAndIsrRequest.isr,                                                        
         hw |-> @.hw]]
    /\ UNCHANGED <<nextRecordId, replicaLog, quorumState, nextLeaderEpoch, leaderAndIsrRequests>>
    
Next ==
    \/ ControllerElectLeader 
    \/ ControllerShrinkIsr
    \/ BecomeLeader
    \/ LeaderExpandIsrBetterFencing
    \/ LeaderShrinkIsrBetterFencing
    \/ LeaderWrite
    \/ ImprovedLeaderIncHighWatermark 
    \/ BecomeFollower
    \/ FollowerFetch
    \/ FollowerTruncate

Spec == Init /\ [][Next]_vars 
             /\ SF_vars(ImprovedLeaderIncHighWatermark)
             /\ SF_vars(LeaderExpandIsrBetterFencing)
             /\ SF_vars(LeaderWrite)
             /\ WF_vars(BecomeFollower)
             /\ WF_vars(BecomeLeader)

=============================================================================
