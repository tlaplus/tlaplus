----------------------------- MODULE MessageBus -----------------------------
EXTENDS ClusterDecls

IsMsgEntry(e) ==
    /\ e.epoch \in 1..MaxEpoch
    /\ e.key \in Keys
    /\ e.val \in Values

IsValidMsg(m) ==
    \/ /\ m.type = "voteReq"
       /\ m.src \in Nodes
       /\ m.epoch \in 1..MaxEpoch
       /\ m.lastIdx \in 0..MaxLogLen
       /\ m.lastEpoch \in 0..MaxEpoch
    \/ /\ m.type = "voteResp"
       /\ m.src \in Nodes
       /\ m.dst \in Nodes
       /\ m.epoch \in 1..MaxEpoch
    \/ /\ m.type = "leaseReq"
       /\ m.src \in Nodes
       /\ m.epoch \in 1..MaxEpoch
    \/ /\ m.type = "leaseAck"
       /\ m.src \in Nodes
       /\ m.dst \in Nodes
       /\ m.epoch \in 1..MaxEpoch
    \/ /\ m.type = "appendReq"
       /\ m.src \in Nodes
       /\ m.dst \in Nodes
       /\ m.epoch \in 1..MaxEpoch
       /\ m.idx \in 1..MaxLogLen
       /\ m.prevEpoch \in 0..MaxEpoch
       /\ IsMsgEntry(m.entry)
       /\ m.leaderCommit \in 0..MaxLogLen
    \/ /\ m.type = "appendAck"
       /\ m.src \in Nodes
       /\ m.dst \in Nodes
       /\ m.epoch \in 1..MaxEpoch
       /\ m.idx \in 1..MaxLogLen

BusTypeOK == \A m \in msgs : IsValidMsg(m)

BusInit == msgs = {}

HasMsg(m) == m \in msgs

Send(m) == msgs' = msgs \cup {m}

SendMany(ms) == msgs' = msgs \cup ms

IsVoteReqFor(m, f) == m.type = "voteReq" /\ m.src # f

IsLeaseReq(m) == m.type = "leaseReq"

IsAppendReqFor(m, f) == m.type = "appendReq" /\ m.dst = f

HasVoteResp(src, dst, ep) ==
    [type |-> "voteResp", src |-> src, dst |-> dst, epoch |-> ep] \in msgs

HasLeaseAck(src, dst, ep) ==
    [type |-> "leaseAck", src |-> src, dst |-> dst, epoch |-> ep] \in msgs

HasAppendAck(src, dst, ep, minIdx) ==
    \E idx \in minIdx..MaxLogLen :
        [type |-> "appendAck", src |-> src, dst |-> dst,
         epoch |-> ep, idx |-> idx] \in msgs

=============================================================================
