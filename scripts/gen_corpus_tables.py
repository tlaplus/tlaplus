#!/usr/bin/env python3
"""Generate the E6 corpus-baseline and E3 per-operator Markdown tables.

Reads a corpus manifest (for spec order + tier/domain) and a campaign run
directory (per-spec ``<name>/campaign.csv`` files produced by
``scripts/run_campaign_corpus.sh``) and prints the two Markdown tables used in
EXPERIMENTS.md.

Usage:
  scripts/gen_corpus_tables.py RUN_DIR [--corpus configs/corpus.json]
                                       [--exclude-op-specs NAME[,NAME...]]

``--exclude-op-specs`` removes the named specs from the per-operator (E3)
aggregation only (they still appear in the E6 baseline table). Use it to drop
outliers such as ``Ewd998ChanID`` whose deep INSTANCE stack yields a ~90%
evaluation-error profile that would skew per-operator error rates.
"""
import argparse
import csv
import json
import math
import os
from collections import defaultdict


def load_rows(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def counts(rows):
    killed = sum(1 for r in rows if r["outcome"] == "KILLED")
    survived = sum(1 for r in rows if r["outcome"] == "SURVIVED")
    errto = sum(1 for r in rows if r["outcome"] in ("ERROR", "TIMEOUT"))
    return killed, survived, errto


def score(killed, survived):
    denom = killed + survived
    return (100.0 * killed / denom) if denom else math.nan


def fmt_pct(p):
    return "nan%" if math.isnan(p) else f"{p:.1f}%"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run_dir")
    ap.add_argument("--corpus", default="configs/corpus.json")
    ap.add_argument("--exclude-op-specs", default="")
    args = ap.parse_args()

    with open(args.corpus) as f:
        specs = json.load(f)["specs"]
    exclude = {s for s in args.exclude_op_specs.split(",") if s}

    # ---- E6 baseline table ----
    print("| Spec | Tier | Domain | Sites | Killed | Survived | ERR·TO | Score |")
    print("|------|------|--------|-------|--------|----------|--------|-------|")
    tot = [0, 0, 0, 0]  # sites, killed, survived, errto
    per_op = defaultdict(lambda: [0, 0, 0])  # killed, survived, errto
    for s in specs:
        name = s["name"]
        csv_path = os.path.join(args.run_dir, name, "campaign.csv")
        if not os.path.isfile(csv_path):
            print(f"| {name} | {s.get('tier','')} | {s.get('domain','')} | "
                  f"MISSING | | | | |")
            continue
        rows = load_rows(csv_path)
        k, sv, e = counts(rows)
        n = len(rows)
        print(f"| {name} | {s.get('tier','')} | {s.get('domain','')} | "
              f"{n} | {k} | {sv} | {e} | {fmt_pct(score(k, sv))} |")
        tot[0] += n; tot[1] += k; tot[2] += sv; tot[3] += e
        if name not in exclude:
            for r in rows:
                op = r["operator"]
                if r["outcome"] == "KILLED":
                    per_op[op][0] += 1
                elif r["outcome"] == "SURVIVED":
                    per_op[op][1] += 1
                elif r["outcome"] in ("ERROR", "TIMEOUT"):
                    per_op[op][2] += 1
    print(f"| **Corpus** | | | {tot[0]} | {tot[1]} | {tot[2]} | {tot[3]} | "
          f"{fmt_pct(score(tot[1], tot[2]))} |")

    # ---- E3 per-operator table ----
    print()
    excl_note = f" (excluding {', '.join(sorted(exclude))})" if exclude else ""
    print(f"### Per-operator{excl_note}")
    print()
    print("| Operator | Killed | Surv | ERR·TO | Kill% |")
    print("|----------|--------|------|--------|-------|")
    def sort_key(item):
        op, (k, sv, e) = item
        sc = score(k, sv)
        # sort: real kill% desc, nan (pure-error) last, then by volume
        return (0 if not math.isnan(sc) else 1,
                -(sc if not math.isnan(sc) else 0),
                -(k + sv + e))
    for op, (k, sv, e) in sorted(per_op.items(), key=sort_key):
        print(f"| {op} | {k} | {sv} | {e} | {fmt_pct(score(k, sv))} |")


if __name__ == "__main__":
    main()
