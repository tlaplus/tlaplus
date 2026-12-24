---------------------------- MODULE ClusterDecls ----------------------------
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS Nodes, Quorums, Keys, Values, MaxEpoch, MaxLogLen, Nil,
          Follower, Candidate, Leader

VARIABLES epoch, role, votedFor, leasedTo, leasedEpoch, leaseEpoch,
          log, commitIdx, applied, kv, msgs

=============================================================================
