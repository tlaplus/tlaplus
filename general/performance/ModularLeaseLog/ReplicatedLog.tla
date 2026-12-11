---------------------------- MODULE ReplicatedLog ----------------------------
EXTENDS ClusterDecls

IsLogEntry(e) ==
    /\ e.epoch \in 1..MaxEpoch
    /\ e.key \in Keys
    /\ e.val \in Values

LogTypeOK ==
    /\ DOMAIN log = Nodes
    /\ \A n \in Nodes :
         /\ Len(log[n]) <= MaxLogLen
         /\ \A i \in 1..Len(log[n]) : IsLogEntry(log[n][i])
    /\ commitIdx \in [Nodes -> 0..MaxLogLen]
    /\ \A n \in Nodes : commitIdx[n] <= Len(log[n])

LogInit ==
    /\ log = [n \in Nodes |-> <<>>]
    /\ commitIdx = [n \in Nodes |-> 0]

LastIdx(n) == Len(log[n])

EpochAt(n, idx) ==
    IF idx = 0 \/ idx > Len(log[n]) THEN 0 ELSE log[n][idx].epoch

LastEpoch(n) == EpochAt(n, LastIdx(n))

EntryAt(n, idx) == log[n][idx]

UpToDate(e1, i1, e2, i2) ==
    \/ e1 > e2
    \/ (e1 = e2 /\ i1 >= i2)

CandLogUpToDate(cLastEpoch, cLastIdx, voter) ==
    UpToDate(cLastEpoch, cLastIdx, LastEpoch(voter), LastIdx(voter))

CanAppendAt(n, idx, prevEpoch) ==
    IF idx = 1
    THEN TRUE
    ELSE /\ Len(log[n]) >= idx - 1
         /\ log[n][idx - 1].epoch = prevEpoch

AlreadyHasEntry(n, idx, entry) ==
    /\ Len(log[n]) >= idx
    /\ log[n][idx].epoch = entry.epoch

TruncateAndAppend(curLog, idx, entry) ==
    IF idx = 1
    THEN <<entry>>
    ELSE SubSeq(curLog, 1, idx - 1) \o <<entry>>

PrefixMatches(n1, n2, idx) ==
    \A k \in 1..idx : log[n1][k] = log[n2][k]

MinNat(a, b) == IF a <= b THEN a ELSE b

=============================================================================
