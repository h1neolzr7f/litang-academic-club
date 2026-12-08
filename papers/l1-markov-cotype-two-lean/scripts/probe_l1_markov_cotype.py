#!/usr/bin/env python3
"""Zero-dependency stdlib-only independent numerical verifier for Metric Markov Cotype Two of l1.

Independently checks (sharing zero code with Lean 4):
1. Sharp quartic potential inequality (81 * R vs 108 * R) across random weighted finite cut spaces.
2. Sharp geometric-to-Cesaro comparison (24 * W vs 28 * W) on random reversible & non-reversible stationary chains.
3. Exact coordinatewise expected 3-sample median formula (eq:median) for T(phi(h_i)).
4. Full real l1 (C^2 <= 1944) and complex l1 (C^2 <= 3888) metric Markov cotype 2 inequalities.
"""
import hashlib
import json
import math
import random
from pathlib import Path


def phi(r: float) -> float:
    return 3.0 * r * r - 2.0 * r * r * r


def med3(a: float, b: float, c: float) -> float:
    return max(min(a, b), min(max(a, b), c))


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A, s):
    n = len(A)
    R = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    while s > 0:
        if s & 1:
            R = mat_mul(R, base)
        base = mat_mul(base, base)
        s >>= 1
    return R


def stationary_distribution(A, steps=400):
    n = len(A)
    pi = [1.0 / n] * n
    for _ in range(steps):
        nxt = [sum(pi[i] * A[i][j] for i in range(n)) for j in range(n)]
        s = sum(nxt)
        pi = [v / s for v in nxt]
    return pi


def random_chain(n, rng, reversible=True):
    if reversible:
        W = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                v = rng.uniform(0.05, 1.0)
                W[i][j] = W[j][i] = v
        deg = [sum(row) for row in W]
        tot = sum(deg)
        pi = [d / tot for d in deg]
        A = [[W[i][j] / deg[i] for j in range(n)] for i in range(n)]
        return A, pi
    else:
        A = []
        for _ in range(n):
            row = [rng.uniform(0.05, 1.0) for _ in range(n)]
            s = sum(row)
            A.append([v / s for v in row])
        pi = stationary_distribution(A)
        return A, pi


def resolvent(A, t, terms=300):
    n = len(A)
    p = 1.0 / (t + 1.0)
    q = 1.0 - p
    G = [[0.0] * n for _ in range(n)]
    P = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    coeff = p
    for _ in range(terms):
        for i in range(n):
            for j in range(n):
                G[i][j] += coeff * P[i][j]
        P = mat_mul(P, A)
        coeff *= q
    # Normalize tiny tail truncation
    for i in range(n):
        s = sum(G[i])
        G[i] = [v / s for v in G[i]]
    return G


def main():
    rng = random.Random(20261204)

    # 1. Test sharp quartic potential constant <= 81
    max_flat_ratio = 0.0
    for _ in range(500):
        m = rng.randint(2, 12)
        w = [rng.uniform(0.01, 2.0) for _ in range(m)]
        z = [float(rng.randint(0, 1)) for _ in range(m)]
        u = [rng.uniform(0.0, 1.0) for _ in range(m)]
        u2 = [rng.uniform(0.0, 1.0) for _ in range(m)]
        a = [u[k] - z[k] for k in range(m)]
        d = [u2[k] - u[k] for k in range(m)]
        l1 = sum(w[k] * abs(phi(u2[k]) - phi(u[k])) for k in range(m))
        h2_a = sum(w[k] * a[k] * a[k] for k in range(m))
        h2_d = sum(w[k] * d[k] * d[k] for k in range(m))
        inn = sum(w[k] * a[k] * d[k] for k in range(m))
        R = (2.0 * inn + h2_d) ** 2 + 2.0 * h2_a * h2_d
        if R > 1e-12:
            max_flat_ratio = max(max_flat_ratio, (l1 * l1) / R)
    assert max_flat_ratio <= 81.0 + 1e-9, f"Flat ratio exceeded 81: {max_flat_ratio}"

    # 2. Test full real l1 (C^2 <= 1944), complex l1 (C^2 <= 3888), geometric/Cesaro (<= 24), and expected median
    max_real_c2 = 0.0
    max_cplx_c2 = 0.0
    max_geom_ratio = 0.0
    max_median_err = 0.0
    trials = 60

    for idx in range(trials):
        rev = (idx % 2 == 0)
        n = rng.randint(3, 6)
        t = rng.randint(1, 5)
        dim = rng.randint(3, 8)
        A, pi = random_chain(n, rng, reversible=rev)
        G = resolvent(A, t)
        x = [[rng.uniform(-2.0, 2.0) for _ in range(dim)] for _ in range(n)]

        # Construct y_i(k) via expected 3-sample median formula
        y = [[0.0] * dim for _ in range(n)]
        for i in range(n):
            for k in range(dim):
                val = 0.0
                for j1 in range(n):
                    for j2 in range(n):
                        for j3 in range(n):
                            val += G[i][j1] * G[i][j2] * G[i][j3] * med3(x[j1][k], x[j2][k], x[j3][k])
                y[i][k] = val

        # Independently verify cut-representation T(phi(h_i))(k) == expected median
        for i in range(n):
            for k in range(dim):
                vals = sorted(set(x[j][k] for j in range(n)))
                recon = vals[0]
                for a_val, b_val in zip(vals, vals[1:]):
                    hB = sum(G[i][j] for j in range(n) if x[j][k] >= b_val)
                    recon += phi(hB) * (b_val - a_val)
                max_median_err = max(max_median_err, abs(recon - y[i][k]))

        def l1_dist(u, v):
            return sum(abs(a - b) for a, b in zip(u, v))

        approx = sum(pi[i] * l1_dist(x[i], y[i]) ** 2 for i in range(n))
        energy = sum(pi[i] * A[i][j] * l1_dist(y[i], y[j]) ** 2 for i in range(n) for j in range(n))

        def step_D(s):
            As = mat_pow(A, s)
            return sum(pi[i] * As[i][j] * l1_dist(x[i], x[j]) ** 2 for i in range(n) for j in range(n))

        W = sum(step_D(s) for s in range(1, t + 1)) / t
        G_dist = sum(pi[i] * G[i][j] * l1_dist(x[i], x[j]) ** 2 for i in range(n) for j in range(n))
        if W > 1e-12:
            max_real_c2 = max(max_real_c2, (approx + t * energy) / W)
            max_geom_ratio = max(max_geom_ratio, G_dist / W)

        # Complex l1 check (split real & imag into 2*dim real coords)
        xc = [[complex(rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0)) for _ in range(dim)] for _ in range(n)]
        yc = [[0j] * dim for _ in range(n)]
        for i in range(n):
            for k in range(dim):
                vr = sum(G[i][j1] * G[i][j2] * G[i][j3] * med3(xc[j1][k].real, xc[j2][k].real, xc[j3][k].real)
                         for j1 in range(n) for j2 in range(n) for j3 in range(n))
                vi = sum(G[i][j1] * G[i][j2] * G[i][j3] * med3(xc[j1][k].imag, xc[j2][k].imag, xc[j3][k].imag)
                         for j1 in range(n) for j2 in range(n) for j3 in range(n))
                yc[i][k] = complex(vr, vi)

        def l1c_dist(u, v):
            return sum(abs(a - b) for a, b in zip(u, v))

        approxc = sum(pi[i] * l1c_dist(xc[i], yc[i]) ** 2 for i in range(n))
        energyc = sum(pi[i] * A[i][j] * l1c_dist(yc[i], yc[j]) ** 2 for i in range(n) for j in range(n))
        Wc = sum(
            sum(pi[i] * mat_pow(A, s)[i][j] * l1c_dist(xc[i], xc[j]) ** 2 for i in range(n) for j in range(n))
            for s in range(1, t + 1)
        ) / t
        if Wc > 1e-12:
            max_cplx_c2 = max(max_cplx_c2, (approxc + t * energyc) / Wc)

    assert max_median_err < 1e-11, f"Median identity mismatch: {max_median_err}"
    assert max_geom_ratio <= 24.0 + 1e-6, f"Geometric/Cesaro exceeded 24: {max_geom_ratio}"
    assert max_real_c2 <= 1944.0, f"Real C^2 exceeded 1944: {max_real_c2}"
    assert max_cplx_c2 <= 3888.0, f"Complex C^2 exceeded 3888: {max_cplx_c2}"

    summary = {
        "ok": True,
        "flat_potential_trials": 500,
        "chain_trials": trials,
        "reversible_and_nonreversible": True,
        "max_flat_ratio_observed": round(max_flat_ratio, 6),
        "flat_bound_proven": 81.0,
        "max_geom_cesaro_ratio_observed": round(max_geom_ratio, 6),
        "geom_cesaro_bound_proven": 24.0,
        "max_real_c2_observed": round(max_real_c2, 6),
        "real_c2_bound_proven": 1944.0,
        "max_complex_c2_observed": round(max_cplx_c2, 6),
        "complex_c2_bound_proven": 3888.0,
        "max_expected_median_err": max_median_err,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
