#!/usr/bin/env python3
"""Small, dependency-free statistics helpers for the mutation-testing evaluation.

Implements exactly what the evaluation methodology (EVALUATION.md) asks for, so
results are reproducible without SciPy:

  wilson_ci            Wilson score interval for a proportion
  cohen_kappa          Cohen's kappa for two raters (+ Landis & Koch label)
  a12                  Vargha-Delaney A12 effect size (+ magnitude label)
  wilcoxon_signed_rank paired, two-sided; exact for n <= 25 without ties,
                       normal approximation (tie + continuity corrected) otherwise
  mann_whitney_u       unpaired, two-sided; exact when there are no ties and
                       n1 + n2 <= 40, normal approximation otherwise
  spearman             rank correlation; two-sided permutation p-value
                       (exact for n <= 8, seeded Monte Carlo otherwise)
  holm                 Holm-Bonferroni adjusted p-values

References: Wilson (1927); Cohen (1960); Landis & Koch (1977); Vargha & Delaney
(2000); Arcuri & Briand (ICSE 2011, STVR 2014).
"""
import itertools
import math
import random
from collections import Counter


def wilson_ci(k, n, z=1.959963984540054):
    """Wilson score interval for k successes out of n (returns (lo, hi))."""
    if n == 0:
        return (float("nan"), float("nan"))
    p = k / n
    denom = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / denom
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / denom
    return (max(0.0, centre - half), min(1.0, centre + half))


def cohen_kappa(a, b):
    """Cohen's kappa for two equal-length label sequences."""
    if len(a) != len(b) or not a:
        raise ValueError("need two non-empty label lists of equal length")
    n = len(a)
    po = sum(x == y for x, y in zip(a, b)) / n
    ca, cb = Counter(a), Counter(b)
    pe = sum(ca[c] * cb[c] for c in set(ca) | set(cb)) / (n * n)
    if pe == 1:
        return 1.0
    return (po - pe) / (1 - pe)


def landis_koch(k):
    if k < 0:
        return "poor"
    for hi, label in ((0.20, "slight"), (0.40, "fair"), (0.60, "moderate"),
                      (0.80, "substantial")):
        if k <= hi:
            return label
    return "almost perfect"


def a12(x, y):
    """Vargha-Delaney A12: probability that a value from x exceeds one from y."""
    if not x or not y:
        return float("nan")
    gt = eq = 0
    for xi in x:
        for yj in y:
            if xi > yj:
                gt += 1
            elif xi == yj:
                eq += 1
    return (gt + 0.5 * eq) / (len(x) * len(y))


def a12_magnitude(a):
    d = abs(a - 0.5)
    if d < 0.06:
        return "negligible"
    if d < 0.14:
        return "small"
    if d < 0.21:
        return "medium"
    return "large"


def _ranks(values):
    """Average ranks (1-based) with ties."""
    order = sorted(range(len(values)), key=lambda i: values[i])
    ranks = [0.0] * len(values)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and values[order[j + 1]] == values[order[i]]:
            j += 1
        avg = (i + j) / 2 + 1
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    return ranks


def _norm_sf(z):
    return 0.5 * math.erfc(z / math.sqrt(2))


def wilcoxon_signed_rank(x, y):
    """Paired two-sided Wilcoxon signed-rank test. Returns dict(W, n, p, method)."""
    d = [xi - yi for xi, yi in zip(x, y) if xi != yi]
    n = len(d)
    if n == 0:
        return {"W": 0.0, "n": 0, "p": 1.0, "method": "no non-zero differences"}
    r = _ranks([abs(v) for v in d])
    w_plus = sum(ri for ri, di in zip(r, d) if di > 0)
    ties = len(set(abs(v) for v in d)) != n
    if n <= 25 and not ties:
        # exact null distribution of W+ over integer ranks 1..n
        maxw = n * (n + 1) // 2
        counts = [0] * (maxw + 1)
        counts[0] = 1
        for k in range(1, n + 1):
            for s in range(maxw, k - 1, -1):
                counts[s] += counts[s - k]
        total = 2 ** n
        w = int(round(w_plus))
        lo = sum(counts[: w + 1]) / total
        hi = sum(counts[w:]) / total
        return {"W": w_plus, "n": n, "p": min(1.0, 2 * min(lo, hi)), "method": "exact"}
    mean = n * (n + 1) / 4
    tie_counts = Counter(r)
    var = n * (n + 1) * (2 * n + 1) / 24 - sum(t ** 3 - t for t in tie_counts.values()) / 48
    z = (abs(w_plus - mean) - 0.5) / math.sqrt(var) if var > 0 else 0.0
    return {"W": w_plus, "n": n, "p": min(1.0, 2 * _norm_sf(max(z, 0.0))), "method": "normal"}


def mann_whitney_u(x, y):
    """Unpaired two-sided Mann-Whitney U test. Returns dict(U, p, method)."""
    n1, n2 = len(x), len(y)
    if n1 == 0 or n2 == 0:
        return {"U": float("nan"), "p": float("nan"), "method": "empty sample"}
    r = _ranks(list(x) + list(y))
    r1 = sum(r[:n1])
    u1 = r1 - n1 * (n1 + 1) / 2
    ties = len(set(list(x) + list(y))) != n1 + n2
    if not ties and n1 + n2 <= 40:
        # exact distribution of U via the recursion on (n1, n2)
        from functools import lru_cache

        @lru_cache(maxsize=None)
        def cnt(a, b, u):
            if u < 0:
                return 0
            if a == 0 or b == 0:
                return 1 if u == 0 else 0
            return cnt(a - 1, b, u - b) + cnt(a, b - 1, u)

        total = math.comb(n1 + n2, n1)
        u = int(round(u1))
        lo = sum(cnt(n1, n2, k) for k in range(0, u + 1)) / total
        hi = sum(cnt(n1, n2, k) for k in range(u, n1 * n2 + 1)) / total
        return {"U": u1, "p": min(1.0, 2 * min(lo, hi)), "method": "exact"}
    n = n1 + n2
    mean = n1 * n2 / 2
    tie_counts = Counter(r)
    var = n1 * n2 / 12 * ((n + 1) - sum(t ** 3 - t for t in tie_counts.values()) / (n * (n - 1)))
    z = (abs(u1 - mean) - 0.5) / math.sqrt(var) if var > 0 else 0.0
    return {"U": u1, "p": min(1.0, 2 * _norm_sf(max(z, 0.0))), "method": "normal"}


def _pearson(a, b):
    n = len(a)
    ma, mb = sum(a) / n, sum(b) / n
    sa = math.sqrt(sum((v - ma) ** 2 for v in a))
    sb = math.sqrt(sum((v - mb) ** 2 for v in b))
    if sa == 0 or sb == 0:
        return float("nan")
    return sum((u - ma) * (v - mb) for u, v in zip(a, b)) / (sa * sb)


def spearman(x, y, permutations=20000, seed=20261102):
    """Spearman rho with a two-sided permutation p-value."""
    n = len(x)
    if n < 3:
        return {"rho": float("nan"), "n": n, "p": float("nan"), "method": "n < 3"}
    rx, ry = _ranks(list(x)), _ranks(list(y))
    rho = _pearson(rx, ry)
    if math.isnan(rho):
        return {"rho": rho, "n": n, "p": float("nan"), "method": "constant input"}
    if n <= 8:
        perms = list(itertools.permutations(ry))
        extreme = sum(1 for p in perms if abs(_pearson(rx, list(p))) >= abs(rho) - 1e-12)
        return {"rho": rho, "n": n, "p": extreme / len(perms), "method": "exact permutation"}
    rng = random.Random(seed)
    yy = list(ry)
    extreme = 0
    for _ in range(permutations):
        rng.shuffle(yy)
        if abs(_pearson(rx, yy)) >= abs(rho) - 1e-12:
            extreme += 1
    return {"rho": rho, "n": n, "p": (extreme + 1) / (permutations + 1),
            "method": f"Monte Carlo permutation ({permutations}, seed {seed})"}


def holm(pvalues):
    """Holm-Bonferroni adjusted p-values (same order as input)."""
    m = len(pvalues)
    order = sorted(range(m), key=lambda i: pvalues[i])
    adj = [0.0] * m
    running = 0.0
    for rank, i in enumerate(order):
        running = max(running, min(1.0, (m - rank) * pvalues[i]))
        adj[i] = running
    return adj
