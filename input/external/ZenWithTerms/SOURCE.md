# ZenWithTerms (Elasticsearch Zen2 cluster coordination)

- Upstream spec: https://github.com/elastic/elasticsearch-formal-models/blob/ca30663506a7e18de9d23fabbc70a369903d7c98/ZenWithTerms/tla/ZenWithTerms.tla
- Upstream model (Toolbox launch file, source of constants / invariants / constraint):
  https://github.com/elastic/elasticsearch-formal-models/blob/ca30663506a7e18de9d23fabbc70a369903d7c98/ZenWithTerms/tla/ZenWithTerms.toolbox/ZenWithTerms___model.launch
- Pinned commit: `ca30663506a7e18de9d23fabbc70a369903d7c98` (master).
- License: Apache License 2.0 (elastic/elasticsearch-formal-models `LICENSE`).

## Files

- `ZenWithTerms.tla` — root module (no vendored modules; only standard modules).
- `ZenWithTerms.cfg` — corpus config written from the Toolbox model.

## Modifications

- Protocol actions and all invariant definitions are unchanged.
- Appended to the root (after the existing `StateConstraint`):
  - `MCTerms == {0, 1, 2}`, `MCVersions == {0, 1, 2}`, `MCInitialVersions == {0}`,
    substituted in the cfg for the Nat-valued definitions `Terms`, `Versions`,
    `InitialVersions` (`Terms <- MCTerms`, ...). The Toolbox model overrode these
    with `{0,1,2}`, `{0,1,2,3}`, `{0,1,2}`; Versions and InitialVersions were
    tightened.
  - `Symmetry == Permutations(Nodes) \cup Permutations(Values)` (used as `SYMMETRY`).
- `StateConstraint` (already in the root): message bound tightened from
  `Cardinality(messages) <= 15` to `<= 8`; the per-node published-version clause
  is unchanged.
- Constants: `Nodes = {n1, n2}` (Toolbox model: `{n1, n2, n3}`), `Values = {v1, v2}`
  (as in the model), message-type constants as model values.
  Reason: with 3 nodes the state space is far beyond the 30 s single-worker
  budget even with symmetry and tight bounds (Versions {0,1,2},
  InitialVersions {0}): a 4-message bound gave > 700k distinct states after
  2 min, and fixing the initial configuration to all nodes, forbidding
  reconfiguration and limiting to <= 4 joins / <= 2 publications still gave
  > 190k distinct states after 5 min without finishing; with 2 nodes and <= 8 messages the
  model still reaches commits (incl. commits of reconfigurations, configs {n1},
  {n2}, {n1,n2}) and later-term publish requests after a commit (the P2b scenario).
- Invariants: all ten invariants of the Toolbox model (OneMasterPerTerm, LogMatching,
  SingleNodeInvariant, CommittedValuesDescendantsFromCommittedValues,
  CommittedValuesDescendantsFromInitialValue, DescendantRelationIsStrictlyOrdered,
  NewerOpsBasedOnOlderCommittedOps, CommitHasQuorumVsPreviousCommittedConfiguration,
  P2bInvariant, DescendantRelationIsTransitive).
- `CHECK_DEADLOCK FALSE` (the model had deadlock checking on; `RestartNode` is
  always enabled, so this has no effect on the baseline).
