Overview
--------
[![](https://github.com/tlaplus/tlaplus/workflows/CI/badge.svg)](https://github.com/tlaplus/tlaplus/actions?query=workflow%3ACI)
[![Maven Snapshot](https://img.shields.io/badge/maven-1.8.0--SNAPSHOT-blue)](https://central.sonatype.com/repository/maven-snapshots/org/lamport/tla2tools/)

This repository hosts the core TLA⁺ command line interface (CLI) Tools and the Toolbox integrated development environment (IDE).
Its development is managed by the [TLA⁺ Foundation](https://foundation.tlapl.us/).
See http://tlapl.us for more information about TLA⁺ itself.
For the TLA⁺ proof manager, see http://proofs.tlapl.us.

Versioned releases can be found on the [Releases](https://github.com/tlaplus/tlaplus/releases) page.
Currently, every commit to the master branch is built & uploaded to the [1.8.0 Clarke pre-release](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0).
If you want the latest fixes & features you can use that pre-release.
If you want to consume the TLA⁺ tools as a Java dependency in your software project, Maven packages are periodically published to [central.sonatype.org](https://central.sonatype.com/repository/maven-snapshots/org/lamport/tla2tools/1.8.0-SNAPSHOT/).

Use
---
The TLA⁺ tools require Java 11+ to run.

To use TLA⁺ from a graphical interface, see [the TLA⁺ VS Code extension](https://github.com/tlaplus/vscode-tlaplus/).
The Eclipse-based TLA⁺ Toolbox GUI is also available from this repository, but it is currently unmaintained.

Get `tla2tools.jar` from the [releases](https://github.com/tlaplus/tlaplus/releases) to use the tools from the command line.
The `tla2tools.jar` file contains multiple TLA⁺ tools; after adding `tla2tools.jar` to your [`CLASSPATH`](https://docs.oracle.com/javase/tutorial/essential/environment/paths.html), the tools can be used as follows:
```bash
EXPORT CLASSPATH=tla2tools.jar
java tla2sany.SANY -help  # The TLA⁺ parser
java tlc2.TLC -help       # The TLA⁺ model checker
java tlc2.REPL            # Enter the TLA⁺ REPL
java pcal.trans -help     # The PlusCal-to-TLA⁺ translator
java tla2tex.TLA -help    # The TLA⁺-to-LaTeX translator
java tla2sany.xml.XMLExporter -help # Export TLA⁺ parse tree as XML
```
Running `java -jar tla2tools.jar` is aliased to run `tlc2.TLC`.

For more information on using & consuming the TLA⁺ tools, see [`USE.md`](./USE.md).

Running the evaluation on CloudLab
----------------------------------
The mutation-testing evaluation (`scripts/run_campaign_corpus.sh`, `scripts/evaluate.py`)
can be run on a [CloudLab](https://www.cloudlab.us) cluster of one **master** and *n* **workers**.
The master builds the engine, copies the build to the workers, splits every spec's mutants into batches and
dispatches them; each worker runs a batch (campaign plus follow-up analysis: timeout re-runs, survivor state
diff with outcome projection, progress witnesses, larger-bound recheck, kill vectors) and the master collects
the results, merges them per spec and writes the report. Files: [`cloudlab/profile.py`](./cloudlab/profile.py)
(CloudLab profile), [`cloudlab/master.py`](./cloudlab/master.py) (driver, run on the master),
[`cloudlab/run_batch.py`](./cloudlab/run_batch.py) (one batch, run on a worker).

### 1. Prepare the code

The cluster evaluates a pushed branch, tag or commit of this (public) repository; the profile's default is the
`transformer-develop` branch. To pin a run to an exact commit, push a tag and set the profile's `ref` to it:

```bash
git tag eval-2027-frozen          # the commit to evaluate
git push origin eval-2027-frozen
```

### 2. Create the experiment

1. CloudLab → *Experiments* → *Create Experiment Profile*; upload `cloudlab/profile.py` (or paste it) and save.
2. *Instantiate* the profile and set the parameters:

   | parameter | default | meaning |
   |---|---|---|
   | workers | 4 | number of worker nodes *n* (the experiment has *n*+1 nodes) |
   | hwtype | `r6615` | node type for all nodes (Clemson, 32 cores, 192 GB; fallback `c6525-25g` at Utah). Use one type: timeouts are wall-clock |
   | image | Ubuntu 22.04 | disk image |
   | repo, ref | this repository, `transformer-develop` | what the master clones and evaluates (branch, tag or commit) |
   | slots | 0 | TLC processes per worker; 0 = one per core |
   | heap | 1024 | Java heap per TLC process in MB (measured need ≤ 256 MB) |
   | disk | 100 | scratch space per node at `/mydata`, GB |

   Schedule enough time: the full corpus (11,354 mutants) needs roughly 1–2 days on 10 r6615 workers; VSR is
   the longest spec. Extend the experiment in the CloudLab portal if needed.
3. Wait until all nodes are *ready*, then until setup has finished on the master (it installs Java, ant, Python
   and git, creates the user `mt` with an SSH key shared by all nodes, and clones the repository to
   `/mydata/mt/repo`):

   ```bash
   ssh <you>@<master-hostname>        # from the CloudLab experiment page
   ls /mydata/mt/.setup-done          # exists when setup is done; log: /var/log/mt-setup.log
   ```

### 3. Run

All commands run on the master as user `mt`, inside `tmux` so they survive a dropped connection:

```bash
sudo -iu mt
tmux new -s mt                      # re-attach later with: tmux attach -t mt
cd /mydata/mt/repo
RUN=eval-2027                       # any name; results go to /mydata/mt/runs/$RUN

python3 cloudlab/master.py deploy           # build the engine, copy the tree to all workers, count their cores
python3 cloudlab/master.py calibrate $RUN   # model-check every baseline once on worker hardware
python3 cloudlab/master.py plan $RUN        # enumerate all mutants and split them into batches
python3 cloudlab/master.py run $RUN         # dispatch, execute and collect (hours to days)
python3 cloudlab/master.py merge $RUN       # merge per spec, check completeness, write the report
```

- **deploy** builds `dist/mutation-tools.jar` with `scripts/build_engine.sh` and rsyncs the repository to
  `/mydata/mt/repo` on every worker. If the build fails on the node, build locally and copy the two jars
  (`tlatools/org.lamport.tlatools/dist/mutation-tools.jar`, `tla2tools.jar`) to the master, then
  `deploy --prebuilt <dir>`.
- **calibrate** prints each spec's baseline time on the worker hardware (corpus config and larger config) and
  flags specs whose baseline takes more than a third of its timeout. For flagged specs, raise `timeout_seconds`
  in `configs/corpus.json`, commit, push, `git pull` on the master and `deploy` again, before `plan`.
- **plan** writes `/mydata/mt/runs/$RUN/plan.json` and one site list per batch. Batch size per spec is
  `max(--min-batch, ceil(mutants / total slots))` (default `--min-batch 8`: every batch re-runs the spec's
  baselines, so tiny batches waste time); `--batch-size N` fixes it; `--only Spec1 Spec2` restricts the run.
- **run** keeps every worker busy with `slots` batches at a time and hands out the next batch when one finishes
  (most expensive specs first). Each finished batch is copied back to `runs/$RUN/batches/<spec>/<batch>/result/`
  immediately. Failed batches are retried twice on any worker, then marked failed. `run` can be interrupted and
  restarted at any time: finished batches are kept, unfinished ones run again. `run --retry-failed` retries
  batches that failed.
- **status** (from a second tmux window: `Ctrl-b c`) shows progress per spec, a rough ETA, and the reason for
  every failed batch:

  ```bash
  python3 cloudlab/master.py status $RUN
  ```
- **merge** writes `runs/$RUN/merged/`, a run directory in the same layout as
  `scripts/run_campaign_corpus.sh` produces (one directory per spec), checks that every planned mutant appears
  exactly once, and runs `scripts/evaluate.py report` (→ `merged/report.md`, `report.json`,
  `report.scores.csv`). With failed batches it stops; `merge --allow-partial` merges what exists and records the
  gaps in `merged/run.json`.

The remaining evaluation steps run on the master against the merged directory:

```bash
M=/mydata/mt/runs/$RUN/merged
python3 scripts/evaluate.py faults --run $M --campaigns --include-expensive   # seeded faults (P2)
python3 scripts/evaluate.py determinism $M --n 10                            # determinism check
python3 scripts/evaluate.py sample $M --n 200 --out labels.csv               # survivor sample for raters (P4)
```

### 4. Copy the results off the cluster

CloudLab experiments expire and their disks are wiped. From your own machine:

```bash
rsync -a <you>@<master-hostname>:/mydata/mt/runs/<RUN>/ results/<RUN>/
```

`runs/<RUN>/` contains `plan.json`, `state.json` (per-batch host, time, attempts), `calibration/`, every batch's
raw output under `batches/`, and the merged run under `merged/`.

### Troubleshooting

- **Setup did not finish:** read `/var/log/mt-setup.log` on the node; re-run it with
  `sudo bash /tmp/mt-setup.sh <role> <workers> <slots> <heap> <repo> <ref>` (the arguments are in the
  profile's startup command on the experiment page).
- **deploy cannot reach a worker:** test `ssh worker1.<experiment domain> hostname` as `mt`. The worker names are
  in `/mydata/mt/cluster.json` and can be edited (host names or IP addresses). The SSH key comes from
  `geni-get key`; if `/home/mt/.ssh/id_rsa` is empty on a node, re-run setup there.
- **A batch failed:** `status` prints the reason; the worker's log is in
  `runs/$RUN/batches/<spec>/<batch>/result/batch.log`, and `batch.json` lists every step with its exit code.
  Follow-up passes that fail are recorded there (`follow_up_errors`) without failing the batch.
- **A worker node died:** `run` notices when it cannot reach a worker, stops sending it batches and puts its
  batch back in the queue for the others (logged as `unreachable`). To drop the node for good, remove it from
  `workers` in `/mydata/mt/cluster.json`; restarting `run` re-runs whatever it had in progress.
- **Testing without CloudLab:** `cluster.json` accepts local workers,
  `{"host": "w1", "root": "/tmp/w1", "local": true, "slots": 2}`, which run on the current machine; use
  `--cluster <file>` with every `master.py` command.

Developing & Contributing
-------------------------
The TLA⁺ Tools and Toolbox IDE are both written in Java.
The TLA⁺ Tools source code is in [tlatools/org.lamport.tlatools](./tlatools/org.lamport.tlatools).
The Toolbox IDE is based on [Eclipse Platform](https://github.com/eclipse-platform) and is in the [toolbox](./toolbox) directory.
For instructions on building & testing these as well as setting up a development environment, see [DEVELOPING.md](DEVELOPING.md).

We welcome your contributions to this open source project!
TLA⁺ is used in safety-critical systems, so we have a contribution process in place to ensure quality is maintained; read [CONTRIBUTING.md](CONTRIBUTING.md) before beginning work.

License & Copyright
-----------------
Copyright © 199? HP Corporation  
Copyright © 2003 Microsoft Corporation  
Copyright © 2023 Linux Foundation

Licensed under the [MIT License](LICENSE).

