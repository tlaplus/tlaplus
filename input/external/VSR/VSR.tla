-------------------------------- MODULE VSR --------------------------------
(***************************************************************************
 * Viewstamped Replication Revisited (MIT-CSAIL-TR-2012-021) — v2 Spec
 *
 * Faithful TLA+ specification of the core VR protocol from Liskov & Cowling,
 * "Viewstamped Replication Revisited" (July 2012):
 *   - Section 2.1: Asynchronous network (loss, delay, reordering, duplication)
 *                  and crash failures up to threshold f in 2f+1 replicas.
 *   - Section 4.1: Normal operation (Request, Prepare, PrepareOk, Commit,
 *                  Reply, client-table deduplication, execution).
 *   - Section 4.2: View changes (StartViewChange, DoViewChange, StartView).
 *   - Section 4.3: Replica recovery (Recovery, RecoveryResponse with nonces).
 *   - Section 5.1-5.2: State transfer (same-view, higher-view, and optional
 *                      checkpoint-based GC state transfer).
 *   - Section 5.3: Optional view-change log-suffix optimization.
 *   - Section 8:   Safety and liveness properties.
 *
 * Optional protocol extensions (Boolean CONSTANTS; FALSE = base §4 protocol):
 *   - EnableViewChangeLogSuffix (Section 5.3, p. 8):
 *       DVC carries only the latest log entry (suffix length 1); the new
 *       primary fetches any missing prefix before sending StartView.
 *   - EnableCheckpoints (Section 5.1-5.2, p. 7-8):
 *       Normal replicas may checkpoint committed ops (GC'ing the prefix for
 *       state transfer); slow replicas facing a GC gap fetch the checkpoint.
 *
 * Paper-level defects are preserved faithfully and each fix is gated behind
 * a Boolean CONSTANT (TRUE = fixed, FALSE = literal paper / buggy behavior):
 *   1. FixStateTransferTruncation (Section 5.2, p. 8):
 *        FALSE: Higher-view GetState eagerly truncates the log to
 *               commit-number before NewState arrives.
 *        TRUE:  Leave the log intact until NewState arrives.
 *   2. FixStateTransferViewUpdate (Section 5.2, p. 8):
 *        FALSE: Higher-view GetState eagerly advances view-number and
 *               last-normal-view while staying Normal.
 *        TRUE:  Keep view-number and last-normal-view unchanged until
 *               NewState arrives.
 *   3. FixNewStateGuard (Section 5.2, p. 8):
 *        FALSE: NewState is applied without checking that it advances
 *               op-number in the same view.
 *        TRUE:  Require view/op monotonicity on NewState so a stale
 *               NewState cannot roll back the log.
 *   4. FixStartViewGuard (Section 4.2, step 5, p. 6):
 *        FALSE: StartView only drops lower views (v >= View(r)), allowing a
 *               duplicate or late same-view StartView to roll back a Normal
 *               replica's log.
 *        TRUE:  Accept StartView only for a strictly higher view, or for
 *               the current view while status = ViewChange.
 *   5. FixRecoveryViewPersistence (Section 4.3 & Section 8.2, p. 6 & 13):
 *        FALSE: View-numbers are purely volatile. Sequential single-replica
 *               crashes (<= f down at once) allow split-brain across views,
 *               refuting Section 8.2's claim that the SVC round prevents it.
 *        TRUE:  Persist the view-number before sending DoViewChange (original
 *               VR's mechanism, noted on p. 13) and require CompleteRecovery
 *               to recover into a view >= the persisted view-number.
 *   6. FixViewChangeLogSuffix (Section 5.3, p. 8; active when
 *      EnableViewChangeLogSuffix = TRUE):
 *        FALSE: When assembling the missing prefix before a DVC suffix, the
 *               new primary may use its own uncommitted entries or fetch
 *               from any peer without checking last_normal_view, producing a
 *               Frankenlog that overwrites committed ops.
 *        TRUE:  Only fetch the missing prefix from a replica whose
 *               last_normal_view matches the winning DVC's last_normal_view
 *               (or whose commit_number covers the entire missing prefix).
 *   7. FixCheckpointViewJump (Section 5.2, p. 8; active when
 *      EnableCheckpoints = TRUE):
 *        FALSE: When a slow replica fetches a checkpoint taken in view cp_v,
 *               it immediately moves to view cp_v / last_normal_view = cp_v
 *               (paper text: "moves to the view in which that checkpoint was
 *               taken") before fetching the log suffix after the checkpoint.
 *        TRUE:  Install the checkpointed prefix without advancing view_number
 *               or last_normal_view until NewState/StartView completes the
 *               view transition; reject stale StartView/NewState from views
 *               < rep_cp_view[r], and never roll back a StartView past
 *               rep_commit_number[r].
 *   8. FixStartViewPrepareOk (Section 4.2, step 5, p. 6):
 *        FALSE: Backup sends PrepareOk on StartView only if its OWN old
 *               rep_commit_number[r] < m.op_num, causing a liveness stall
 *               when the new primary has a lower commit_number and needs
 *               PrepareOk from backups that already knew the commit.
 *        TRUE:  Send PrepareOk whenever m.commit_num < m.op_num (uncommitted
 *               according to the new primary's StartView message).
 ***************************************************************************)

EXTENDS Naturals, FiniteSets, Sequences, TLC

\* Model bounds & domains
CONSTANTS
    ReplicaCount,       \* Number of replicas (2f + 1, e.g., 3 or 5)
    Clients,            \* Set of client IDs (e.g., {c1})
    Values,             \* Set of distinct client operations (e.g., {v1, v2})
    MaxView,            \* Upper bound on view numbers (views are 0..MaxView)
    MaxCrashes,         \* Upper bound on total replica crashes (0 disables recovery)
    Nil                 \* Sentinel value (e.g., Nil)

\* Optional protocol extensions
CONSTANTS
    EnableViewChangeLogSuffix,
    EnableCheckpoints

\* Paper-defect fix toggles (all Boolean: TRUE = fixed, FALSE = literal paper)
CONSTANTS
    FixStateTransferTruncation,
    FixStateTransferViewUpdate,
    FixNewStateGuard,
    FixStartViewGuard,
    FixRecoveryViewPersistence,
    FixViewChangeLogSuffix,
    FixCheckpointViewJump,
    FixStartViewPrepareOk

\* Replica statuses (Figure 2)
CONSTANTS
    Normal,
    ViewChange,
    Recovering

ASSUME
    /\ ReplicaCount \in Nat /\ ReplicaCount >= 3
    /\ Clients # {}
    /\ Values # {}
    /\ MaxView \in Nat
    /\ MaxCrashes \in Nat
    /\ EnableViewChangeLogSuffix \in BOOLEAN
    /\ EnableCheckpoints \in BOOLEAN
    /\ FixStateTransferTruncation \in BOOLEAN
    /\ FixStateTransferViewUpdate \in BOOLEAN
    /\ FixNewStateGuard \in BOOLEAN
    /\ FixStartViewGuard \in BOOLEAN
    /\ FixRecoveryViewPersistence \in BOOLEAN
    /\ FixViewChangeLogSuffix \in BOOLEAN
    /\ FixCheckpointViewJump \in BOOLEAN
    /\ FixStartViewPrepareOk \in BOOLEAN

\***************************************************************************
\* Derived constants & domains
\***************************************************************************

Replicas == 1..ReplicaCount
F        == (ReplicaCount - 1) \div 2   \* Failure threshold: 2f + 1 <= ReplicaCount
Quorum   == ReplicaCount - F            \* Quorum size: f + 1 for 2f + 1 replicas
MaxOps   == Cardinality(Values)
Views    == 0..MaxView
OpNums   == 0..MaxOps
Nonces   == 0..MaxCrashes
CrashIds == 1..MaxCrashes

Statuses == {Normal, ViewChange, Recovering}

\* Primary selection (Section 4, p. 3 & Figure 2):
\* Replicas are numbered 1..ReplicaCount; view-number starts at 0;
\* primary is chosen round-robin starting with replica 1.
Primary(v) == 1 + (v % ReplicaCount)

LogEntry == [op: Values, client: Clients, req_num: 1..MaxOps]

\* Typed message sets for compact channels.
\* Modeling each channel as a monotonically growing set/table of sent messages
\* faithfully captures Section 2.1's asynchronous network: messages may be
\* lost (never read), delayed, reordered, or delivered multiple times.
\* Note: Prepare and Commit are only ever sent by Primary(view), so src is
\* uniquely determined by view.
PrepareOkMsgSet ==
    [view: Views, op_num: 1..MaxOps, src: Replicas]
CommitMsgSet ==
    [view: Views, commit_num: OpNums]
SVCMsgSet ==
    [view: Views, src: Replicas]
GetStateMsgSet ==
    [view: Views, op_num: OpNums, src: Replicas]
RecoveryMsgSet ==
    [src: Replicas, nonce: CrashIds]
RecoveryAckSet ==
    [nonce: CrashIds, view: Views, src: Replicas]
ReplyMsgSet ==
    [client: Clients, req_num: 1..MaxOps]
CommittedRecordSet ==
    [pos: 1..MaxOps, op: Values, view: Views]

EmptyPrepare  == [sent |-> FALSE, entry |-> <<>>, commit_num |-> 0]
EmptyDVC      == [sent |-> FALSE, log |-> <<>>, last_normal_view |-> 0, op_num |-> 0, commit_num |-> 0]
EmptySV       == [sent |-> FALSE, log |-> <<>>, op_num |-> 0, commit_num |-> 0]
EmptyNewState == [sent |-> FALSE, log |-> <<>>, op_num |-> 0, commit_num |-> 0]
EmptyRecLog   == [sent |-> FALSE, log |-> <<>>, op_num |-> 0, commit_num |-> 0]

\***************************************************************************
\* State variables
\***************************************************************************

\* Replica state (Figure 2, plus application state & protocol bookkeeping)
VARIABLES
    rep_status,             \* [Replicas -> Statuses]
    rep_view_number,        \* [Replicas -> Views]
    rep_last_normal_view,   \* [Replicas -> Views] (v' in Section 4.2)
    rep_op_number,          \* [Replicas -> OpNums]
    rep_commit_number,      \* [Replicas -> OpNums]
    rep_log,                \* [Replicas -> Seq(LogEntry)] (Len <= MaxOps)
    rep_app_state,          \* [Replicas -> Seq(LogEntry)] (executed prefix)
    rep_peer_op_number,     \* [Replicas -> [Replicas -> OpNums]] (PrepareOk tracking)
    rep_rec_nonce,          \* [Replicas -> Nonces] (active recovery nonce; 0 if none)
    rep_disk_view,          \* [Replicas -> Views] (persisted view for FixRecoveryViewPersistence)
    rep_cp_num,             \* [Replicas -> OpNums] (latest checkpoint op-number; 0 if none)
    rep_cp_view             \* [Replicas -> Views] (view in which latest checkpoint was taken)

\* Client state (Section 4, p. 3: one outstanding request per client)
VARIABLES
    client_req_num,         \* [Clients -> OpNums]
    client_pending,         \* [Clients -> Values \cup {Nil}]
    client_sent             \* SUBSET Values (values already issued by clients)

\* Network channels
VARIABLES
    prepare_msgs,           \* [Views -> [1..MaxOps -> Prepare record]]
    prepare_ok_msgs,        \* SUBSET PrepareOkMsgSet
    commit_msgs,            \* SUBSET CommitMsgSet
    svc_msgs,               \* SUBSET SVCMsgSet
    dvc_msgs,               \* [Views -> [Replicas -> DVC record]]
    sv_msgs,                \* [Views -> SV record]
    get_state_msgs,         \* SUBSET GetStateMsgSet
    new_state_msgs,         \* [Views -> [Replicas -> NewState snapshot]] (view, responder)
    recovery_msgs,          \* SUBSET RecoveryMsgSet
    recovery_resp_acks,     \* SUBSET RecoveryAckSet (all RecoveryResponse acks: backup + primary)
    recovery_resp_logs,     \* [CrashIds -> [Views -> RecLog]] (primary's log payload per nonce & view)
    reply_msgs              \* SUBSET ReplyMsgSet

\* Auxiliary / history variables (included in state; no lossy VIEW)
VARIABLES
    crash_count,            \* Total crashes so far (0..MaxCrashes)
    committed_ops           \* History of externally committed [pos, op, view]

rep_vars == <<
    rep_status, rep_view_number, rep_last_normal_view,
    rep_op_number, rep_commit_number, rep_log, rep_app_state,
    rep_peer_op_number, rep_rec_nonce, rep_disk_view,
    rep_cp_num, rep_cp_view
>>
client_vars == << client_req_num, client_pending, client_sent >>
msg_vars == <<
    prepare_msgs, prepare_ok_msgs, commit_msgs,
    svc_msgs, dvc_msgs, sv_msgs,
    get_state_msgs, new_state_msgs,
    recovery_msgs, recovery_resp_acks, recovery_resp_logs, reply_msgs
>>
aux_vars == << crash_count, committed_ops >>
vars == << rep_vars, client_vars, msg_vars, aux_vars >>

\* Symmetry sets over client IDs and operation values (safe for safety checks)
SymmetryValues           == Permutations(Values)
SymmetryClientsAndValues == Permutations(Clients) \cup Permutations(Values)

\***************************************************************************
\* Helper operators
\***************************************************************************

Min(a, b) == IF a <= b THEN a ELSE b
Max(a, b) == IF a >= b THEN a ELSE b

View(r) == rep_view_number[r]
IsPrimary(r) == Primary(View(r)) = r
IsNormalPrimary(r) == rep_status[r] = Normal /\ IsPrimary(r)
IsNormalBackup(r)  == rep_status[r] = Normal /\ ~IsPrimary(r)

\* Derive a replica's client-table entry for client c from (log, commit).
\* Because logs retain entries for client-table lookup and each client has
\* at most one outstanding request, the latest log entry for c uniquely
\* determines its latest request-number and whether it has been executed.
ClientTableEntry(log, commit, c) ==
    LET idxs == {i \in 1..Len(log) : log[i].client = c}
    IN IF idxs = {}
       THEN [req_num |-> 0, executed |-> TRUE]
       ELSE LET last == CHOOSE i \in idxs : \A j \in idxs : i >= j
            IN [req_num  |-> log[last].req_num,
                executed |-> last <= commit]

\* Append newly committed entries (Len(app_state) + 1 .. exec_end) to app_state.
\* Clamps exec_end to Len(log) so that if a paper bug produces commit > Len(log),
\* the spec records the bad commit_number cleanly and invariants catch it
\* instead of failing with an out-of-bounds index error.
ExecuteEntries(app_state, log, old_commit, new_commit) ==
    LET target   == Max(old_commit, new_commit)
        exec_end == Min(target, Len(log))
    IN IF exec_end <= Len(app_state)
       THEN app_state
       ELSE app_state \o SubSeq(log, Len(app_state) + 1, exec_end)

\* Replies generated when a primary executes newly committed ops.
NewRepliesForRange(log, start_idx, end_idx) ==
    {[client |-> log[i].client, req_num |-> log[i].req_num]
     : i \in start_idx..Min(end_idx, Len(log))}

\* Committed history entries recorded when a primary executes ops.
NewCommittedForRange(log, view, start_idx, end_idx) ==
    {[pos |-> i, op |-> log[i].op, view |-> view]
     : i \in start_idx..Min(end_idx, Len(log))}

\* Replace entries of old_log after req_op with responder's suffix
ApplyLogFrom(old_log, req_op, src_log, src_op_num) ==
    SubSeq(old_log, 1, req_op) \o SubSeq(src_log, req_op + 1, src_op_num)

\* Number of other replicas that have prepared at least op_num in r's current view
PreparedPeerCount(r, op_num) ==
    Cardinality({p \in Replicas \ {r} : rep_peer_op_number[r][p] >= op_num})

\* Recovering replicas currently down / not yet recovered
RecoveringReplicas == {r \in Replicas : rep_status[r] = Recovering}

\***************************************************************************
\* Initial state
\***************************************************************************

Init ==
    /\ rep_status           = [r \in Replicas |-> Normal]
    /\ rep_view_number      = [r \in Replicas |-> 0]
    /\ rep_last_normal_view = [r \in Replicas |-> 0]
    /\ rep_op_number        = [r \in Replicas |-> 0]
    /\ rep_commit_number    = [r \in Replicas |-> 0]
    /\ rep_log              = [r \in Replicas |-> <<>>]
    /\ rep_app_state        = [r \in Replicas |-> <<>>]
    /\ rep_peer_op_number   = [r \in Replicas |-> [p \in Replicas |-> 0]]
    /\ rep_rec_nonce        = [r \in Replicas |-> 0]
    /\ rep_disk_view        = [r \in Replicas |-> 0]
    /\ rep_cp_num           = [r \in Replicas |-> 0]
    /\ rep_cp_view          = [r \in Replicas |-> 0]
    /\ client_req_num       = [c \in Clients |-> 0]
    /\ client_pending       = [c \in Clients |-> Nil]
    /\ client_sent          = {}
    /\ prepare_msgs         = [v \in Views |-> [k \in 1..MaxOps |-> EmptyPrepare]]
    /\ prepare_ok_msgs      = {}
    /\ commit_msgs          = {}
    /\ svc_msgs             = {}
    /\ dvc_msgs             = [v \in Views |-> [r \in Replicas |-> EmptyDVC]]
    /\ sv_msgs              = [v \in Views |-> EmptySV]
    /\ get_state_msgs       = {}
    /\ new_state_msgs       = [v \in Views |-> [s \in Replicas |-> EmptyNewState]]
    /\ recovery_msgs        = {}
    /\ recovery_resp_acks   = {}
    /\ recovery_resp_logs   = [n \in CrashIds |-> [v \in Views |-> EmptyRecLog]]
    /\ reply_msgs           = {}
    /\ crash_count          = 0
    /\ committed_ops        = {}

\***************************************************************************
\* Section 4.1: Normal Operation
\***************************************************************************

\* Step 1-3 (new request): An idle client c sends a new operation v with
\* request-number s = client_req_num[c] + 1 to the primary r.
\* The primary checks s > client-table[c].req_num, advances op-number,
\* appends to its log, and broadcasts PREPARE to backups.
PrimaryReceiveNewRequest(r, c, v) ==
    /\ IsNormalPrimary(r)
    /\ client_pending[c] = Nil
    /\ v \notin client_sent
    /\ LET s     == client_req_num[c] + 1
           entry == [op |-> v, client |-> c, req_num |-> s]
           op_n  == rep_op_number[r] + 1
       IN /\ s > ClientTableEntry(rep_log[r], rep_commit_number[r], c).req_num
          /\ op_n <= MaxOps
          /\ rep_log' = [rep_log EXCEPT ![r] = Append(@, entry)]
          /\ rep_op_number' = [rep_op_number EXCEPT ![r] = op_n]
          /\ client_req_num' = [client_req_num EXCEPT ![c] = s]
          /\ client_pending' = [client_pending EXCEPT ![c] = v]
          /\ client_sent' = client_sent \cup {v}
          /\ prepare_msgs' = [prepare_msgs EXCEPT ![View(r)][op_n] =
                [sent       |-> TRUE,
                 entry      |-> <<entry>>,
                 commit_num |-> rep_commit_number[r]]]
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_commit_number, rep_app_state, rep_peer_op_number,
                    rep_rec_nonce, rep_disk_view, rep_cp_num, rep_cp_view,
                    prepare_ok_msgs, commit_msgs, svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, reply_msgs, aux_vars >>

\* Step 1-3 (retry): A client c with an outstanding request resends it
\* (e.g., after a view change dropped an uncommitted request or lost a reply).
\* Step 2: If s > table[c].req_num, accept and prepare it; if s = table[c].req_num
\* and already executed, resend the reply; otherwise drop (no-op).
PrimaryReceiveRetryRequest(r, c) ==
    /\ IsNormalPrimary(r)
    /\ client_pending[c] # Nil
    /\ LET s     == client_req_num[c]
           v     == client_pending[c]
           entry == [op |-> v, client |-> c, req_num |-> s]
           ct    == ClientTableEntry(rep_log[r], rep_commit_number[r], c)
           op_n  == rep_op_number[r] + 1
       IN \/ /\ s > ct.req_num
             /\ op_n <= MaxOps
             /\ rep_log' = [rep_log EXCEPT ![r] = Append(@, entry)]
             /\ rep_op_number' = [rep_op_number EXCEPT ![r] = op_n]
             /\ prepare_msgs' = [prepare_msgs EXCEPT ![View(r)][op_n] =
                   [sent       |-> TRUE,
                    entry      |-> <<entry>>,
                    commit_num |-> rep_commit_number[r]]]
             /\ UNCHANGED reply_msgs
          \/ /\ s = ct.req_num
             /\ ct.executed
             /\ [client |-> c, req_num |-> s] \notin reply_msgs
             /\ reply_msgs' = reply_msgs \cup {[client |-> c, req_num |-> s]}
             /\ UNCHANGED << rep_log, rep_op_number, prepare_msgs >>
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_commit_number, rep_app_state, rep_peer_op_number,
                    rep_rec_nonce, rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, aux_vars >>

\* Step 4 & 7: Backup r receives PREPARE in its current view in op-number order,
\* appends the request, sends PREPAREOK, and executes any newly committed ops.
BackupReceivePrepare(r) ==
    /\ IsNormalBackup(r)
    /\ rep_op_number[r] < MaxOps
    /\ LET next_op == rep_op_number[r] + 1
           m       == prepare_msgs[View(r)][next_op]
       IN /\ m.sent
          /\ LET new_log    == rep_log[r] \o m.entry
                 new_commit == Max(rep_commit_number[r], Min(m.commit_num, next_op))
             IN /\ rep_log' = [rep_log EXCEPT ![r] = new_log]
                /\ rep_op_number' = [rep_op_number EXCEPT ![r] = next_op]
                /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = new_commit]
                /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                      ExecuteEntries(@, new_log, rep_commit_number[r], new_commit)]
                /\ prepare_ok_msgs' = prepare_ok_msgs \cup
                      {[view   |-> View(r),
                        op_num |-> next_op,
                        src    |-> r]}
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, reply_msgs, aux_vars >>

\* Step 5a: Primary r records a PREPAREOK from a backup in its current view.
PrimaryReceivePrepareOk(r, src, k) ==
    /\ IsNormalPrimary(r)
    /\ src # r
    /\ [view |-> View(r), op_num |-> k, src |-> src] \in prepare_ok_msgs
    /\ k > rep_peer_op_number[r][src]
    /\ rep_peer_op_number' = [rep_peer_op_number EXCEPT ![r][src] = k]
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_op_number, rep_commit_number, rep_log, rep_app_state,
                    rep_rec_nonce, rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, msg_vars, aux_vars >>

\* Step 5b: Once f backups have sent PREPAREOK for commit_number + 1,
\* primary r executes the operation in order, advances commit-number,
\* and sends REPLY to the client.
PrimaryExecuteOp(r) ==
    /\ IsNormalPrimary(r)
    /\ rep_commit_number[r] < rep_op_number[r]
    /\ LET next_op == rep_commit_number[r] + 1
           entry   == rep_log[r][next_op]
       IN /\ PreparedPeerCount(r, next_op) >= F
          /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = next_op]
          /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                ExecuteEntries(@, rep_log[r], rep_commit_number[r], next_op)]
          /\ reply_msgs' = reply_msgs \cup
                {[client |-> entry.client, req_num |-> entry.req_num]}
          /\ committed_ops' = committed_ops \cup
                {[pos |-> next_op, op |-> entry.op, view |-> View(r)]}
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_op_number, rep_log, rep_peer_op_number,
                    rep_rec_nonce, rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, crash_count >>

\* Client c receives a reply for its currently pending request and becomes idle.
ClientReceiveReply(c) ==
    /\ client_pending[c] # Nil
    /\ [client |-> c, req_num |-> client_req_num[c]] \in reply_msgs
    /\ client_pending' = [client_pending EXCEPT ![c] = Nil]
    /\ UNCHANGED << rep_vars, client_req_num, client_sent, msg_vars, aux_vars >>

\* Step 6: Primary sends a COMMIT message to inform backups of the latest
\* commit-number (and act as a heartbeat when idle).
PrimarySendCommit(r) ==
    /\ IsNormalPrimary(r)
    /\ LET msg == [view |-> View(r), commit_num |-> rep_commit_number[r]]
       IN /\ msg \notin commit_msgs
          /\ commit_msgs' = commit_msgs \cup {msg}
    /\ UNCHANGED << rep_vars, client_vars,
                    prepare_msgs, prepare_ok_msgs, svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, reply_msgs, aux_vars >>

\* Step 7: Backup r receives a same-view COMMIT message and executes committed
\* operations already present in its log. (If m.commit_num > rep_op_number[r],
\* SendGetStateSameView handles fetching the missing entries.)
BackupReceiveCommit(r, c_num) ==
    /\ IsNormalBackup(r)
    /\ [view |-> View(r), commit_num |-> c_num] \in commit_msgs
    /\ LET new_commit == Min(c_num, rep_op_number[r])
       IN /\ new_commit > rep_commit_number[r]
          /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = new_commit]
          /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                ExecuteEntries(@, rep_log[r], rep_commit_number[r], new_commit)]
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_op_number, rep_log, rep_peer_op_number,
                    rep_rec_nonce, rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, msg_vars, aux_vars >>

\***************************************************************************
\* Section 5.1-5.2: State Transfer & Optional Checkpoints
\***************************************************************************

\* Optional (Section 5.1, p. 7-8): A Normal replica checkpoints a committed
\* prefix up to cp (1 <= cp <= commit_number) in its current view, logically
\* garbage-collecting log entries 1..cp for state transfer.
TakeCheckpoint(r, cp) ==
    /\ EnableCheckpoints
    /\ rep_status[r] = Normal
    /\ cp > rep_cp_num[r]
    /\ cp <= rep_commit_number[r]
    /\ cp <= Len(rep_app_state[r])
    /\ rep_cp_num' = [rep_cp_num EXCEPT ![r] = cp]
    /\ rep_cp_view' = [rep_cp_view EXCEPT ![r] = View(r)]
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_op_number, rep_commit_number, rep_log, rep_app_state,
                    rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    client_vars, msg_vars, aux_vars >>

\* Optional (Section 5.2, p. 8): Slow replica r faces a log GC gap with peer
\* src (its GetState op-number is below src's checkpoint) and fetches src's
\* checkpoint application state up to rep_cp_num[src].
\*
\* Paper defect (Section 5.2, p. 8):
\* - If ~FixCheckpointViewJump: r immediately moves to rep_cp_view[src]
\*   (advancing view_number and last_normal_view while staying Normal) before
\*   fetching the log suffix after the checkpoint.
\* - If FixCheckpointViewJump: r installs the checkpointed committed prefix
\*   without advancing view_number or last_normal_view (preserving its suffix
\*   past cp if its existing prefix 1..cp matches, otherwise dropping the
\*   diverged uncommitted suffix), then completes state transfer via
\*   GetState/NewState.
ReceiveCheckpoint(r, src) ==
    /\ EnableCheckpoints
    /\ rep_status[r] = Normal
    /\ src # r
    /\ rep_status[src] = Normal
    /\ rep_cp_num[src] > rep_commit_number[r]
    /\ \E req_op \in OpNums :
          req_op < rep_cp_num[src] /\ [view |-> View(src), op_num |-> req_op, src |-> r] \in get_state_msgs
    /\ LET cp         == rep_cp_num[src]
           cp_v       == rep_cp_view[src]
           cp_entries == SubSeq(rep_app_state[src], 1, cp)
       IN /\ rep_app_state' = [rep_app_state EXCEPT ![r] = cp_entries]
          /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = cp]
          /\ rep_cp_num' = [rep_cp_num EXCEPT ![r] = cp]
          /\ rep_cp_view' = [rep_cp_view EXCEPT ![r] = cp_v]
          /\ IF FixCheckpointViewJump
             THEN /\ UNCHANGED << rep_view_number, rep_last_normal_view >>
                  /\ IF Len(rep_log[r]) > cp /\ SubSeq(rep_log[r], 1, cp) = cp_entries
                     THEN UNCHANGED << rep_log, rep_op_number >>
                     ELSE /\ rep_log' = [rep_log EXCEPT ![r] = cp_entries]
                          /\ rep_op_number' = [rep_op_number EXCEPT ![r] = cp]
             ELSE \* Literal paper §5.2 p. 8: move to the view in which the checkpoint was taken
                  /\ rep_view_number' = [rep_view_number EXCEPT ![r] = Max(@, cp_v)]
                  /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = Max(@, cp_v)]
                  /\ rep_log' = [rep_log EXCEPT ![r] = cp_entries]
                  /\ rep_op_number' = [rep_op_number EXCEPT ![r] = cp]
    /\ UNCHANGED << rep_status, rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    client_vars, msg_vars, aux_vars >>

\* Case 1 (same view): A Normal backup learns from a same-view PREPARE (with
\* a gap) or same-view COMMIT (past its op-number) that it is missing entries
\* in its current view, and sends <GETSTATE v, op_number, r>.
SendGetStateSameView(r) ==
    /\ IsNormalBackup(r)
    /\ \/ \E k \in 1..MaxOps :
            k > rep_op_number[r] + 1 /\ prepare_msgs[View(r)][k].sent
       \/ \E c_num \in 1..MaxOps :
            c_num > rep_op_number[r] /\ [view |-> View(r), commit_num |-> c_num] \in commit_msgs
    /\ LET msg == [view |-> View(r), op_num |-> rep_op_number[r], src |-> r]
       IN /\ msg \notin get_state_msgs
          /\ get_state_msgs' = get_state_msgs \cup {msg}
    /\ UNCHANGED << rep_vars, client_vars,
                    prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* Case 2 (higher view): A Normal replica (backup or deposed old primary)
\* receives a PREPARE or COMMIT from a later view target_v > View(r) and
\* initiates state transfer from its latest committed entry.
\*
\* Paper defects (Section 5.2, p. 8):
\* - If ~FixStateTransferTruncation: eagerly truncates log & op_number to
\*   commit_number (can delete committed ops whose commit hasn't reached r).
\* - If ~FixStateTransferViewUpdate: eagerly advances view_number and
\*   last_normal_view to target_v while staying Normal (lets r's stale or
\*   truncated log win a subsequent view change).
SendGetStateHigherView(r, target_v) ==
    /\ rep_status[r] = Normal
    /\ target_v > View(r)
    /\ Primary(target_v) # r
    /\ \/ \E k \in 1..MaxOps : prepare_msgs[target_v][k].sent
       \/ \E c_num \in OpNums : [view |-> target_v, commit_num |-> c_num] \in commit_msgs
    /\ LET req_op == Min(rep_commit_number[r], rep_op_number[r])
           msg    == [view |-> target_v, op_num |-> req_op, src |-> r]
       IN /\ \/ msg \notin get_state_msgs
             \/ (~FixStateTransferTruncation /\ rep_op_number[r] > req_op)
             \/ ~FixStateTransferViewUpdate
          /\ IF FixStateTransferTruncation
             THEN UNCHANGED << rep_log, rep_op_number >>
             ELSE /\ rep_log' = [rep_log EXCEPT ![r] = SubSeq(@, 1, req_op)]
                  /\ rep_op_number' = [rep_op_number EXCEPT ![r] = req_op]
          /\ IF FixStateTransferViewUpdate
             THEN UNCHANGED << rep_view_number, rep_last_normal_view >>
             ELSE /\ rep_view_number' = [rep_view_number EXCEPT ![r] = target_v]
                  /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = target_v]
          /\ get_state_msgs' = get_state_msgs \cup {msg}
    /\ UNCHANGED << rep_status, rep_commit_number, rep_app_state,
                    rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* A Normal replica r in view m.view responds to GETSTATE with its log,
\* op-number, and commit-number (the requester slices from m.op_num + 1).
\* When EnableCheckpoints is TRUE, log entries <= rep_cp_num[r] are GC'd,
\* so r only answers if m.op_num >= rep_cp_num[r].
ReceiveGetState(r) ==
    /\ rep_status[r] = Normal
    /\ \E src \in Replicas \ {r} : \E req_op \in OpNums :
          /\ [view |-> View(r), op_num |-> req_op, src |-> src] \in get_state_msgs
          /\ rep_op_number[r] >= req_op
          /\ (EnableCheckpoints => req_op >= rep_cp_num[r])
    /\ LET resp == [sent       |-> TRUE,
                    log        |-> rep_log[r],
                    op_num     |-> rep_op_number[r],
                    commit_num |-> rep_commit_number[r]]
       IN /\ new_state_msgs[View(r)][r] # resp
          /\ new_state_msgs' = [new_state_msgs EXCEPT ![View(r)][r] = resp]
    /\ UNCHANGED << rep_vars, client_vars,
                    prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, get_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* Replica r receives NEWSTATE from peer src in view v in response to its
\* GETSTATE(v, req_op, r) and updates its log, op-number, view-number,
\* last-normal-view, and commit-number.
\*
\* Paper defect (Section 5.2, p. 8):
\* - If ~FixNewStateGuard: applies any matching-view (or higher-view) NewState
\*   without checking that it advances op-number in the same view, allowing a
\*   delayed NewState from a lagging peer to roll back r's log.
ReceiveNewState(r, v, src) ==
    /\ rep_status[r] = Normal
    /\ src # r
    /\ LET ns == new_state_msgs[v][src]
       IN /\ ns.sent
          /\ \E req_op \in OpNums :
                /\ [view |-> v, op_num |-> req_op, src |-> r] \in get_state_msgs
                /\ req_op <= ns.op_num
                /\ req_op <= rep_op_number[r]
                /\ LET new_log    == ApplyLogFrom(rep_log[r], req_op, ns.log, ns.op_num)
                       new_commit == Max(rep_commit_number[r], ns.commit_num)
                   IN /\ (EnableCheckpoints /\ FixCheckpointViewJump) => v >= rep_cp_view[r]
                      /\ IF FixNewStateGuard
                         THEN \/ \* Higher-view transfer: replace uncommitted suffix atomically
                                 /\ v > View(r)
                                 /\ req_op <= rep_commit_number[r]
                                 /\ ns.op_num >= rep_commit_number[r]
                              \/ \* Same-view transfer: strictly advance op_number (or commit_number)
                                 /\ v = View(r)
                                 /\ \/ ns.op_num > rep_op_number[r]
                                    \/ /\ ns.op_num = rep_op_number[r]
                                       /\ ns.commit_num > rep_commit_number[r]
                                    \* When eager view update is active without truncation, r may
                                    \* still hold stale uncommitted ops from an earlier view:
                                    \/ /\ ~FixStateTransferViewUpdate
                                       /\ FixStateTransferTruncation
                                       /\ req_op <= rep_commit_number[r]
                                       /\ new_log # rep_log[r]
                         ELSE \* Literal paper: accept any NewState for current (or higher) view
                              /\ IF FixStateTransferViewUpdate
                                 THEN v >= View(r)
                                 ELSE v = View(r)
                              /\ \/ v > View(r)
                                 \/ ns.op_num # rep_op_number[r]
                                 \/ ns.commit_num > rep_commit_number[r]
                                 \/ new_log # rep_log[r]
                      /\ rep_view_number' = [rep_view_number EXCEPT ![r] = v]
                      /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = v]
                      /\ rep_log' = [rep_log EXCEPT ![r] = new_log]
                      /\ rep_op_number' = [rep_op_number EXCEPT ![r] = ns.op_num]
                      /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = new_commit]
                      /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                            ExecuteEntries(@, new_log, rep_commit_number[r], new_commit)]
                      /\ IF Primary(v) # r /\ ns.commit_num < ns.op_num
                         THEN prepare_ok_msgs' = prepare_ok_msgs \cup
                                {[view |-> v, op_num |-> ns.op_num, src |-> r]}
                         ELSE UNCHANGED prepare_ok_msgs
    /\ UNCHANGED << rep_status, rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\***************************************************************************
\* Section 4.2 & Section 5.3: View Changes
\***************************************************************************

\* Step 1a (timer): A non-recovering replica that is not a Normal primary
\* suspects the primary, advances its view-number by 1, enters ViewChange,
\* and broadcasts STARTVIEWCHANGE.
TimerStartViewChange(r) ==
    /\ rep_status[r] # Recovering
    /\ ~IsNormalPrimary(r)
    /\ View(r) < MaxView
    /\ LET next_v == View(r) + 1
       IN /\ rep_view_number' = [rep_view_number EXCEPT ![r] = next_v]
          /\ rep_status' = [rep_status EXCEPT ![r] = ViewChange]
          /\ svc_msgs' = svc_msgs \cup {[view |-> next_v, src |-> r]}
    /\ UNCHANGED << rep_last_normal_view, rep_op_number, rep_commit_number,
                    rep_log, rep_app_state, rep_peer_op_number, rep_rec_nonce,
                    rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    dvc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* Step 1b (higher SVC or DVC): A non-recovering replica receives a
\* STARTVIEWCHANGE or DOVIEWCHANGE for a higher view v > View(r), advances
\* its view-number to v, sets status to ViewChange, and broadcasts SVC(v, r).
ReceiveHigherViewChangeMsg(r, v) ==
    /\ rep_status[r] # Recovering
    /\ v > View(r)
    /\ \/ \E p \in Replicas \ {r} : [view |-> v, src |-> p] \in svc_msgs
       \/ (Primary(v) = r /\ \E p \in Replicas \ {r} : dvc_msgs[v][p].sent)
    /\ rep_view_number' = [rep_view_number EXCEPT ![r] = v]
    /\ rep_status' = [rep_status EXCEPT ![r] = ViewChange]
    /\ svc_msgs' = svc_msgs \cup {[view |-> v, src |-> r]}
    /\ UNCHANGED << rep_last_normal_view, rep_op_number, rep_commit_number,
                    rep_log, rep_app_state, rep_peer_op_number, rep_rec_nonce,
                    rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    dvc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* Step 2: Once replica r in ViewChange has received STARTVIEWCHANGE messages
\* for View(r) from f other replicas, it sends DOVIEWCHANGE to Primary(View(r)).
\*
\* - If EnableViewChangeLogSuffix (Section 5.3, p. 8): include only the latest
\*   log entry (suffix of length 1) in DVC rather than the full log.
\* - If FixRecoveryViewPersistence (Section 4.3 & 8.2, p. 13): persist View(r)
\*   to rep_disk_view before sending DOVIEWCHANGE so r cannot recover into an
\*   earlier view after a crash.
SendDoViewChange(r) ==
    /\ rep_status[r] = ViewChange
    /\ ~dvc_msgs[View(r)][r].sent
    /\ Cardinality({p \in Replicas \ {r} : [view |-> View(r), src |-> p] \in svc_msgs}) >= F
    /\ IF FixRecoveryViewPersistence
       THEN rep_disk_view' = [rep_disk_view EXCEPT ![r] = Max(@, View(r))]
       ELSE UNCHANGED rep_disk_view
    /\ LET dvc_log ==
            IF EnableViewChangeLogSuffix /\ rep_op_number[r] > 0
            THEN SubSeq(rep_log[r], rep_op_number[r], rep_op_number[r])
            ELSE rep_log[r]
       IN dvc_msgs' = [dvc_msgs EXCEPT ![View(r)][r] =
            [sent             |-> TRUE,
             log              |-> dvc_log,
             last_normal_view |-> rep_last_normal_view[r],
             op_num           |-> rep_op_number[r],
             commit_num       |-> rep_commit_number[r]]]
    /\ UNCHANGED << rep_status, rep_view_number, rep_last_normal_view,
                    rep_op_number, rep_commit_number, rep_log, rep_app_state,
                    rep_peer_op_number, rep_rec_nonce, rep_cp_num, rep_cp_view,
                    client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs,
                    reply_msgs, aux_vars >>

\* Step 3 & 4: When the new primary r receives f+1 DOVIEWCHANGE messages for
\* View(r) from different replicas (including itself), it selects the log from
\* a message with the largest (last_normal_view, op_num), sets commit-number
\* to the largest commit_num in the quorum, becomes Normal, broadcasts
\* STARTVIEW, and executes any newly committed operations (sending replies).
\*
\* When EnableViewChangeLogSuffix is TRUE (Section 5.3, p. 8) and the winning
\* DVC has op_num > 1 (so its 1-entry suffix omits prefix 1..op_num-1):
\* - If ~FixViewChangeLogSuffix: r obtains prefix 1..op_num-1 from any
\*   non-recovering replica src (including itself) with op_num >= best.op_num-1
\*   without checking last_normal_view, allowing a Frankenlog from a stale
\*   uncommitted prefix!
\* - If FixViewChangeLogSuffix: r only accepts prefix 1..op_num-1 from a
\*   non-recovering replica src whose last_normal_view matches the winning
\*   DVC's last_normal_view (or, if the prefix is already committed in the DVC
\*   quorum, whose commit_number covers the entire missing prefix).
FinishStartView(r, v, new_log, new_op, old_commit, new_commit) ==
    /\ rep_status' = [rep_status EXCEPT ![r] = Normal]
    /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = v]
    /\ rep_log' = [rep_log EXCEPT ![r] = new_log]
    /\ rep_op_number' = [rep_op_number EXCEPT ![r] = new_op]
    /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = new_commit]
    /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
          ExecuteEntries(@, new_log, old_commit, new_commit)]
    /\ rep_peer_op_number' = [rep_peer_op_number EXCEPT ![r] =
          [p \in Replicas |-> 0]]
    /\ sv_msgs' = [sv_msgs EXCEPT ![v] =
          [sent       |-> TRUE,
           log        |-> new_log,
           op_num     |-> new_op,
           commit_num |-> new_commit]]
    /\ reply_msgs' = reply_msgs \cup
          NewRepliesForRange(new_log, old_commit + 1, new_commit)
    /\ committed_ops' = committed_ops \cup
          NewCommittedForRange(new_log, v, old_commit + 1, new_commit)

SendStartView(r) ==
    /\ rep_status[r] = ViewChange
    /\ IsPrimary(r)
    /\ LET v == View(r)
       IN \E S \in {Q \in SUBSET Replicas : Cardinality(Q) = Quorum /\ r \in Q} :
            /\ \A p \in S : dvc_msgs[v][p].sent
            /\ \E best_p \in S :
                /\ \A p \in S :
                    \/ dvc_msgs[v][best_p].last_normal_view > dvc_msgs[v][p].last_normal_view
                    \/ /\ dvc_msgs[v][best_p].last_normal_view = dvc_msgs[v][p].last_normal_view
                       /\ dvc_msgs[v][best_p].op_num >= dvc_msgs[v][p].op_num
                /\ LET best       == dvc_msgs[v][best_p]
                       new_op     == best.op_num
                       old_commit == rep_commit_number[r]
                       new_commit == CHOOSE c \in OpNums :
                                        /\ \E p \in S : dvc_msgs[v][p].commit_num = c
                                        /\ \A p \in S : dvc_msgs[v][p].commit_num <= c
                   IN IF EnableViewChangeLogSuffix
                      THEN IF new_op > 1
                           THEN \E prefix_src \in Replicas :
                                  /\ rep_status[prefix_src] # Recovering
                                  /\ rep_op_number[prefix_src] >= new_op - 1
                                  /\ FixViewChangeLogSuffix =>
                                       \/ rep_last_normal_view[prefix_src] = best.last_normal_view
                                       \/ /\ new_commit >= new_op - 1
                                          /\ rep_commit_number[prefix_src] >= new_op - 1
                                  /\ FinishStartView(r, v,
                                        SubSeq(rep_log[prefix_src], 1, new_op - 1) \o best.log,
                                        new_op, old_commit, new_commit)
                           ELSE FinishStartView(r, v, best.log, new_op, old_commit, new_commit)
                      ELSE FinishStartView(r, v, best.log, new_op, old_commit, new_commit)
    /\ UNCHANGED << rep_view_number, rep_rec_nonce, rep_disk_view,
                    rep_cp_num, rep_cp_view, client_vars,
                    prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, recovery_resp_acks, recovery_resp_logs, crash_count >>

\* Step 5: Other replica r receives STARTVIEW for view v, replaces its log,
\* updates op-number, view-number, last-normal-view, status -> Normal, sends
\* PREPAREOK if there are uncommitted operations in the new log, and executes
\* any newly committed operations.
\*
\* Paper defects (Section 4.2, step 5, p. 6):
\* - If ~FixStartViewGuard: accepts any STARTVIEW with v >= View(r) even
\*   when already Normal in View(r), allowing a duplicate or delayed StartView
\*   to overwrite newer prepared/committed entries in that view.
\* - If ~FixStartViewPrepareOk: checks rep_commit_number[r] < m.op_num instead
\*   of m.commit_num < m.op_num, skipping PrepareOk when r already knew the
\*   commit from an earlier view while the new primary does not.
ReceiveStartView(r, v) ==
    /\ rep_status[r] # Recovering
    /\ Primary(v) # r
    /\ LET m == sv_msgs[v]
       IN /\ m.sent
          /\ (EnableCheckpoints /\ FixCheckpointViewJump) => v >= rep_cp_view[r]
          /\ IF FixStartViewGuard
             THEN \/ v > View(r)
                  \/ (v = View(r) /\ rep_status[r] = ViewChange)
             ELSE \* Paper omits the status = ViewChange guard on same-view StartView
                  /\ v >= View(r)
                  \* Exclude pure no-op stuttering so traces only take meaningful steps
                  /\ \/ v > View(r)
                     \/ rep_status[r] # Normal
                     \/ rep_log[r] # m.log
                     \/ m.commit_num > rep_commit_number[r]
          /\ LET cp_ahead   == EnableCheckpoints /\ FixCheckpointViewJump
                               /\ m.op_num < rep_commit_number[r]
                 new_log    == IF cp_ahead THEN rep_app_state[r] ELSE m.log
                 new_op     == IF cp_ahead THEN rep_commit_number[r] ELSE m.op_num
                 new_commit == Max(rep_commit_number[r], m.commit_num)
                 need_pok   == IF cp_ahead
                               THEN FALSE
                               ELSE IF FixStartViewPrepareOk
                                    THEN m.commit_num < m.op_num
                                    ELSE rep_commit_number[r] < m.op_num
             IN /\ rep_status' = [rep_status EXCEPT ![r] = Normal]
                /\ rep_view_number' = [rep_view_number EXCEPT ![r] = v]
                /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = v]
                /\ rep_log' = [rep_log EXCEPT ![r] = new_log]
                /\ rep_op_number' = [rep_op_number EXCEPT ![r] = new_op]
                /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = new_commit]
                /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                      ExecuteEntries(@, new_log, rep_commit_number[r], new_commit)]
                /\ IF need_pok
                   THEN prepare_ok_msgs' = prepare_ok_msgs \cup
                          {[view |-> v, op_num |-> m.op_num, src |-> r]}
                   ELSE UNCHANGED prepare_ok_msgs
    /\ UNCHANGED << rep_peer_op_number, rep_rec_nonce, rep_disk_view,
                    rep_cp_num, rep_cp_view, client_vars,
                    prepare_msgs, commit_msgs, svc_msgs, dvc_msgs, sv_msgs,
                    get_state_msgs, new_state_msgs, recovery_msgs,
                    recovery_resp_acks, recovery_resp_logs, reply_msgs, aux_vars >>

\***************************************************************************
\* Section 4.3: Replica Recovery
\***************************************************************************

\* A replica crashes (losing all volatile state), restarts in Recovering
\* status, and sends <RECOVERY r, x> with a fresh nonce x to all other replicas.
\* Enforces Section 2.2 / 8.2's failure bound: at most f replicas simultaneously
\* failed (a replica counts as failed until recovery completes).
Crash(r) ==
    /\ crash_count < MaxCrashes
    /\ rep_status[r] # Recovering
    /\ Cardinality(RecoveringReplicas) < F
    /\ LET nonce == crash_count + 1
       IN /\ crash_count' = nonce
          /\ rep_status' = [rep_status EXCEPT ![r] = Recovering]
          /\ rep_view_number' = [rep_view_number EXCEPT ![r] = 0]
          /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = 0]
          /\ rep_op_number' = [rep_op_number EXCEPT ![r] = 0]
          /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = 0]
          /\ rep_log' = [rep_log EXCEPT ![r] = <<>>]
          /\ rep_app_state' = [rep_app_state EXCEPT ![r] = <<>>]
          /\ rep_peer_op_number' = [rep_peer_op_number EXCEPT ![r] =
                [p \in Replicas |-> 0]]
          /\ rep_rec_nonce' = [rep_rec_nonce EXCEPT ![r] = nonce]
          /\ rep_cp_num' = [rep_cp_num EXCEPT ![r] = 0]
          /\ rep_cp_view' = [rep_cp_view EXCEPT ![r] = 0]
          /\ recovery_msgs' = recovery_msgs \cup {[src |-> r, nonce |-> nonce]}
    /\ UNCHANGED << rep_disk_view, client_vars, prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_resp_acks, recovery_resp_logs, reply_msgs, committed_ops >>

\* Step 2: A Normal replica r responds to RECOVERY(src, nonce).
\* Primary sends its log, op-number, and commit-number; backups send only
\* their view-number (recorded in recovery_resp_acks). Each replica replies
\* at most once per (nonce, view).
ReceiveRecovery(r, n) ==
    /\ rep_status[r] = Normal
    /\ \E src \in Replicas \ {r} : [src |-> src, nonce |-> n] \in recovery_msgs
    /\ LET ack == [nonce |-> n, view |-> View(r), src |-> r]
       IN /\ ack \notin recovery_resp_acks
          /\ recovery_resp_acks' = recovery_resp_acks \cup {ack}
          /\ IF IsPrimary(r)
             THEN recovery_resp_logs' = [recovery_resp_logs EXCEPT ![n][View(r)] =
                    [sent       |-> TRUE,
                     log        |-> rep_log[r],
                     op_num     |-> rep_op_number[r],
                     commit_num |-> rep_commit_number[r]]]
             ELSE UNCHANGED recovery_resp_logs
    /\ UNCHANGED << rep_vars, client_vars,
                    prepare_msgs, prepare_ok_msgs, commit_msgs,
                    svc_msgs, dvc_msgs, sv_msgs, get_state_msgs, new_state_msgs,
                    recovery_msgs, reply_msgs, aux_vars >>

\* Step 3: Recovering replica r receives f+1 RECOVERYRESPONSE messages from
\* different replicas matching its nonce, including one from the primary of
\* the latest view learned among those messages. It updates its state from
\* that primary and transitions to Normal.
CompleteRecovery(r) ==
    /\ rep_status[r] = Recovering
    /\ LET n == rep_rec_nonce[r]
       IN /\ n \in CrashIds
          /\ \E S \in {Q \in SUBSET (Replicas \ {r}) : Cardinality(Q) = Quorum} :
              \E pm_v \in Views :
                LET pm_p == Primary(pm_v)
                    pm   == recovery_resp_logs[n][pm_v]
                IN /\ pm_p \in S
                   /\ pm.sent
                   /\ [nonce |-> n, view |-> pm_v, src |-> pm_p] \in recovery_resp_acks
                   /\ (FixRecoveryViewPersistence => pm_v >= rep_disk_view[r])
                   /\ \A p \in S :
                        \E v \in Views :
                            v <= pm_v /\ [nonce |-> n, view |-> v, src |-> p] \in recovery_resp_acks
                   /\ rep_status' = [rep_status EXCEPT ![r] = Normal]
                   /\ rep_view_number' = [rep_view_number EXCEPT ![r] = pm_v]
                   /\ rep_last_normal_view' = [rep_last_normal_view EXCEPT ![r] = pm_v]
                   /\ rep_log' = [rep_log EXCEPT ![r] = pm.log]
                   /\ rep_op_number' = [rep_op_number EXCEPT ![r] = pm.op_num]
                   /\ rep_commit_number' = [rep_commit_number EXCEPT ![r] = pm.commit_num]
                   /\ rep_app_state' = [rep_app_state EXCEPT ![r] =
                          ExecuteEntries(<<>>, pm.log, 0, pm.commit_num)]
                   /\ rep_rec_nonce' = [rep_rec_nonce EXCEPT ![r] = 0]
    /\ UNCHANGED << rep_peer_op_number, rep_disk_view, rep_cp_num, rep_cp_view,
                    client_vars, msg_vars, aux_vars >>

\***************************************************************************
\* Next-state relation
\***************************************************************************

Next ==
    \* Normal operation (Section 4.1)
    \/ \E r \in Replicas : \E c \in Clients : \E v \in Values : PrimaryReceiveNewRequest(r, c, v)
    \/ \E r \in Replicas : \E c \in Clients : PrimaryReceiveRetryRequest(r, c)
    \/ \E r \in Replicas : BackupReceivePrepare(r)
    \/ \E r \in Replicas : \E src \in Replicas : \E k \in 1..MaxOps : PrimaryReceivePrepareOk(r, src, k)
    \/ \E r \in Replicas : PrimaryExecuteOp(r)
    \/ \E c \in Clients : ClientReceiveReply(c)
    \/ \E r \in Replicas : PrimarySendCommit(r)
    \/ \E r \in Replicas : \E c_num \in 1..MaxOps : BackupReceiveCommit(r, c_num)
    \* State transfer & optional checkpoints (Section 5.1-5.2)
    \/ \E r \in Replicas : \E cp \in 1..MaxOps : TakeCheckpoint(r, cp)
    \/ \E r \in Replicas : \E src \in Replicas : ReceiveCheckpoint(r, src)
    \/ \E r \in Replicas : SendGetStateSameView(r)
    \/ \E r \in Replicas : \E v \in Views : SendGetStateHigherView(r, v)
    \/ \E r \in Replicas : ReceiveGetState(r)
    \/ \E r \in Replicas : \E v \in Views : \E s \in Replicas : ReceiveNewState(r, v, s)
    \* View changes (Section 4.2 & 5.3)
    \/ \E r \in Replicas : TimerStartViewChange(r)
    \/ \E r \in Replicas : \E v \in Views : ReceiveHigherViewChangeMsg(r, v)
    \/ \E r \in Replicas : SendDoViewChange(r)
    \/ \E r \in Replicas : SendStartView(r)
    \/ \E r \in Replicas : \E v \in Views : ReceiveStartView(r, v)
    \* Replica recovery (Section 4.3)
    \/ \E r \in Replicas : Crash(r)
    \/ \E r \in Replicas : \E n \in CrashIds : ReceiveRecovery(r, n)
    \/ \E r \in Replicas : CompleteRecovery(r)

\***************************************************************************
\* Type invariant & Safety invariants (Section 8)
\***************************************************************************

TypeOK ==
    /\ rep_status           \in [Replicas -> Statuses]
    /\ rep_view_number      \in [Replicas -> Views]
    /\ rep_last_normal_view \in [Replicas -> Views]
    /\ rep_op_number        \in [Replicas -> OpNums]
    /\ rep_commit_number    \in [Replicas -> OpNums]
    /\ rep_log              \in [Replicas -> Seq(LogEntry)]
    /\ \A r \in Replicas : Len(rep_log[r]) <= MaxOps
    /\ rep_app_state        \in [Replicas -> Seq(LogEntry)]
    /\ \A r \in Replicas : Len(rep_app_state[r]) <= MaxOps
    /\ rep_peer_op_number   \in [Replicas -> [Replicas -> OpNums]]
    /\ rep_rec_nonce        \in [Replicas -> Nonces]
    /\ rep_disk_view        \in [Replicas -> Views]
    /\ rep_cp_num           \in [Replicas -> OpNums]
    /\ rep_cp_view          \in [Replicas -> Views]
    /\ client_req_num       \in [Clients -> OpNums]
    /\ client_pending       \in [Clients -> Values \cup {Nil}]
    /\ client_sent          \in SUBSET Values
    /\ prepare_msgs         \in [Views -> [1..MaxOps ->
          [sent: BOOLEAN, entry: Seq(LogEntry), commit_num: OpNums]]]
    /\ \A v \in Views, k \in 1..MaxOps : Len(prepare_msgs[v][k].entry) <= 1
    /\ prepare_ok_msgs      \in SUBSET PrepareOkMsgSet
    /\ commit_msgs          \in SUBSET CommitMsgSet
    /\ svc_msgs             \in SUBSET SVCMsgSet
    /\ dvc_msgs             \in [Views -> [Replicas ->
          [sent: BOOLEAN, log: Seq(LogEntry), last_normal_view: Views,
           op_num: OpNums, commit_num: OpNums]]]
    /\ \A v \in Views, r \in Replicas : Len(dvc_msgs[v][r].log) <= MaxOps
    /\ sv_msgs              \in [Views ->
          [sent: BOOLEAN, log: Seq(LogEntry), op_num: OpNums, commit_num: OpNums]]
    /\ \A v \in Views : Len(sv_msgs[v].log) <= MaxOps
    /\ get_state_msgs       \in SUBSET GetStateMsgSet
    /\ new_state_msgs       \in [Views -> [Replicas ->
          [sent: BOOLEAN, log: Seq(LogEntry), op_num: OpNums, commit_num: OpNums]]]
    /\ \A v \in Views, s \in Replicas : Len(new_state_msgs[v][s].log) <= MaxOps
    /\ recovery_msgs        \in SUBSET RecoveryMsgSet
    /\ recovery_resp_acks   \in SUBSET RecoveryAckSet
    /\ recovery_resp_logs   \in [CrashIds -> [Views ->
          [sent: BOOLEAN, log: Seq(LogEntry), op_num: OpNums, commit_num: OpNums]]]
    /\ \A n \in CrashIds, v \in Views : Len(recovery_resp_logs[n][v].log) <= MaxOps
    /\ reply_msgs           \in SUBSET ReplyMsgSet
    /\ crash_count          \in 0..MaxCrashes
    /\ committed_ops        \in SUBSET CommittedRecordSet

\* Structural invariants
OpNumberMatchesLog ==
    \A r \in Replicas : rep_op_number[r] = Len(rep_log[r])

CommitNumberLeqOpNumber ==
    \A r \in Replicas : rep_commit_number[r] <= rep_op_number[r]

AppStateMatchesCommittedLog ==
    \A r \in Replicas :
        /\ Len(rep_app_state[r]) = rep_commit_number[r]
        /\ \A i \in 1..Min(Len(rep_app_state[r]), Len(rep_log[r])) :
                rep_app_state[r][i] = rep_log[r][i]

\* No client operation is duplicated within a replica's log (client-table safety)
NoDuplicateOpInLog ==
    \A r \in Replicas :
        \A i, j \in 1..Len(rep_log[r]) :
            i # j => rep_log[r][i].op # rep_log[r][j].op

\* Committed-prefix agreement across all replicas
CommittedLogAgreement ==
    \A r1, r2 \in Replicas :
        LET limit == Min(Min(rep_commit_number[r1], rep_commit_number[r2]),
                         Min(Len(rep_log[r1]), Len(rep_log[r2])))
        IN \A i \in 1..limit : rep_log[r1][i] = rep_log[r2][i]

\* State machine replication safety: executed application states never diverge
AppStateAgreement ==
    \A r1, r2 \in Replicas :
        \A i \in 1..Min(Len(rep_app_state[r1]), Len(rep_app_state[r2])) :
            rep_app_state[r1][i] = rep_app_state[r2][i]

\* Section 8.1 correctness condition:
\*   1. Every committed position has a unique operation and every committed
\*      operation has a unique position.
\*   2. Every committed operation survives into all subsequent views (and stays
\*      on the primary of its commit view) in the EXACT same position.
\*   3. No committed operation is ever lost from all replicas.
CommittedOpsConsistent ==
    \A c1, c2 \in committed_ops :
        /\ (c1.pos = c2.pos => c1.op = c2.op)
        /\ (c1.op = c2.op => c1.pos = c2.pos)

CommittedOpsSurviveViews ==
    \A c \in committed_ops :
        \A r \in Replicas :
            (/\ rep_status[r] = Normal
             /\ \/ rep_view_number[r] > c.view
                \/ (rep_view_number[r] = c.view /\ IsPrimary(r)))
            => (c.pos <= Len(rep_log[r]) /\ rep_log[r][c.pos].op = c.op)

CommittedOpsNotLost ==
    \A c \in committed_ops :
        \E r \in Replicas :
            c.pos <= Len(rep_log[r]) /\ rep_log[r][c.pos].op = c.op

\* Optional stronger durability invariant (holds when MaxCrashes = 0)
CommittedOpsOnQuorum ==
    \A c \in committed_ops :
        Cardinality({r \in Replicas :
            c.pos <= Len(rep_log[r]) /\ rep_log[r][c.pos].op = c.op}) >= Quorum

Safety ==
    /\ OpNumberMatchesLog
    /\ CommitNumberLeqOpNumber
    /\ AppStateMatchesCommittedLog
    /\ NoDuplicateOpInLog
    /\ CommittedLogAgreement
    /\ AppStateAgreement
    /\ CommittedOpsConsistent
    /\ CommittedOpsSurviveViews
    /\ CommittedOpsNotLost

\***************************************************************************
\* Liveness (Section 8.1 & 8.2)
\***************************************************************************

\* If a recovering replica happens to be Primary(MaxView) and the cluster
\* reaches MaxView, the paper's "start a further view change" (Section 4.3, p. 7)
\* cannot fire solely because of the finite MaxView bound.
BlockedAtMaxView ==
    /\ \E r \in Replicas :
            rep_status[r] = Recovering /\ Primary(MaxView) = r
    /\ \E p \in Replicas : rep_view_number[p] = MaxView

AllNormalSameView ==
    \/ BlockedAtMaxView
    \/ \A r1, r2 \in Replicas :
            /\ rep_status[r1] = Normal
            /\ rep_status[r2] = Normal
            /\ rep_view_number[r1] = rep_view_number[r2]

AllSameCommit ==
    \/ BlockedAtMaxView
    \/ \A r1, r2 \in Replicas :
            /\ rep_status[r1] = Normal
            /\ rep_status[r2] = Normal
            /\ rep_commit_number[r1] = rep_commit_number[r2]

\* Every view change eventually converges so all replicas are Normal in one view
ViewConvergence == []<>AllNormalSameView

\* All replicas eventually converge to the same commit-number (catches #6 stall)
CommitConvergence == []<>AllSameCommit

\* Every pending client request eventually receives a reply
RequestEventuallyReplied ==
    \A c \in Clients :
        client_pending[c] # Nil ~> (client_pending[c] = Nil \/ BlockedAtMaxView)

\* Every crashed replica eventually recovers
RecoveryCompletes ==
    \A r \in Replicas :
        rep_status[r] = Recovering ~> (rep_status[r] = Normal \/ BlockedAtMaxView)

\* Fairness on protocol progress actions (excluding non-deterministic faults:
\* new client requests, spontaneous view-change timeouts except when stuck
\* trying to elect a recovering primary, checkpoints, and crashes).
ProgressActions ==
    \/ \E r \in Replicas : \E c \in Clients : PrimaryReceiveRetryRequest(r, c)
    \/ \E r \in Replicas : BackupReceivePrepare(r)
    \/ \E r \in Replicas : \E src \in Replicas : \E k \in 1..MaxOps : PrimaryReceivePrepareOk(r, src, k)
    \/ \E r \in Replicas : PrimaryExecuteOp(r)
    \/ \E c \in Clients : ClientReceiveReply(c)
    \/ \E r \in Replicas : PrimarySendCommit(r)
    \/ \E r \in Replicas : \E c_num \in 1..MaxOps : BackupReceiveCommit(r, c_num)
    \/ \E r \in Replicas : \E src \in Replicas : ReceiveCheckpoint(r, src)
    \/ \E r \in Replicas : SendGetStateSameView(r)
    \/ \E r \in Replicas : \E v \in Views : SendGetStateHigherView(r, v)
    \/ \E r \in Replicas : ReceiveGetState(r)
    \/ \E r \in Replicas : \E v \in Views : \E s \in Replicas : ReceiveNewState(r, v, s)
    \/ \E r \in Replicas : \E v \in Views : ReceiveHigherViewChangeMsg(r, v)
    \/ \E r \in Replicas : SendDoViewChange(r)
    \/ \E r \in Replicas : SendStartView(r)
    \/ \E r \in Replicas : \E v \in Views : ReceiveStartView(r, v)
    \/ \E r \in Replicas : \E n \in CrashIds : ReceiveRecovery(r, n)
    \/ \E r \in Replicas : CompleteRecovery(r)

\* If the group is trying to enter a view whose primary is Recovering,
\* Section 4.3 (p. 7) requires a timeout to trigger a further view change.
ViewChangePastRecoveringPrimary ==
    \E r \in Replicas :
        /\ rep_status[Primary(View(r))] = Recovering
        /\ TimerStartViewChange(r)

Spec == Init /\ [][Next]_vars

LivenessSpec ==
    /\ Init
    /\ [][Next]_vars
    /\ WF_vars(ProgressActions)
    /\ WF_vars(ViewChangePastRecoveringPrimary)

=============================================================================
