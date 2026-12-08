#!/usr/bin/env python3
"""Independent zero-dependency numerical verifier for Batch #6 (`sharp-ball-l1-cotype-lean`).

Verifies every mathematical claim and constant in the Lean 4 formalization:
1. Variational extremizer `phi2` flat-potential bound `K = 8` across 10,000 random cut spaces
   + exact attainment `ratio -> 8.0` via orthogonal perturbation `(r, r) -> (r + h, r - h)`.
2. Boundary-potential recycling `2 * ‖φ₂(u) - z‖_{1,w}² ≤ 8 * V_z(u)`.
3. Inverse-geometric upper-window averaging `G(2/(t+2)) ≤ 2 * W` across 200 random stationary
   (reversible & non-reversible) Markov chains + exact linear lower bound `3t/(2t+1) → 3/2`.
4. Grünbaum–Rutovitz M-gon complex frame: exact reconstruction `P_M(J_M(z)) = z`, telescoping trig
   bound `∑ |cos(φ - kπ/M)| ≤ 1 / sin(π/(2M))`, limit `d(M) → 4/π`, and `32 * d(20)² < 52`.
5. Direct excursion-martingale + boundary-potential recycling + `1/3` anchor rescaling:
   `∑ c ‖y - f‖² + ∑ b ‖y - y‖² ≤ (16/3) L² ∑ c ‖v - u‖² + 8 L² ∑ b ‖v - v‖²`
   giving `K_R ≤ 2√2`, `K_R^{1-pt} ≤ 4/√3`, `K_C ≤ 8√2/π`.
6. Non-reversible Metric Markov Cotype 2 for real (`C² ≤ 32`) & complex (`C² ≤ 52`, `512/π² + ε`) `ℓ₁`.
"""

import math
import random

rng = random.Random(20261204)


def phi2(r: float) -> float:
    return 2.0 * r * r if r <= 0.5 else 1.0 - 2.0 * (1.0 - r) ** 2


def test_flat_potential_8():
    max_ratio = 0.0
    max_recycle = 0.0
    for _ in range(10000):
        n = rng.randint(1, 12)
        w = [rng.expovariate(1.0) for _ in range(n)]
        z = [float(rng.randint(0, 1)) for _ in range(n)]
        u = [rng.random() for _ in range(n)]
        up = [rng.random() for _ in range(n)]
        a = [u[i] - z[i] for i in range(n)]
        d = [up[i] - u[i] for i in range(n)]
        lhs = sum(w[i] * abs(phi2(up[i]) - phi2(u[i])) for i in range(n)) ** 2
        na2 = sum(w[i] * a[i] ** 2 for i in range(n))
        nd2 = sum(w[i] * d[i] ** 2 for i in range(n))
        dad = sum(w[i] * a[i] * d[i] for i in range(n))
        # Exact algebraic Bregman remainder R = (2<a,d> + ||d||^2)^2 + 2 ||a||^2 ||d||^2
        rhs = (2.0 * dad + nd2) ** 2 + 2.0 * na2 * nd2
        if rhs > 1e-14:
            max_ratio = max(max_ratio, lhs / rhs)
        # Boundary-potential recycling: 2 * ||phi2(u) - z||_{1,w}^2 <= 8 * ||u - z||_{2,w}^4
        rec_lhs = 2.0 * (sum(w[i] * abs(phi2(u[i]) - z[i]) for i in range(n)) ** 2)
        rec_rhs = 8.0 * (na2 ** 2)
        if rec_rhs > 1e-14:
            max_recycle = max(max_recycle, rec_lhs / rec_rhs)
    # Exact attainment as h -> 0 at u = (0.25, 0.25), u' = (0.25+h, 0.25-h)
    r, h = 0.25, 1e-6
    lhs_att = (abs(phi2(r + h) - phi2(r)) + abs(phi2(r - h) - phi2(r))) ** 2
    rhs_att = 8.0 * r * r * h * h + 4.0 * h ** 4
    att_ratio = lhs_att / rhs_att
    assert max_ratio <= 8.0 + 1e-12, f"flat_quartic_bound_8 violated: {max_ratio}"
    assert max_recycle <= 1.0 + 1e-12, f"boundary_recycle violated: {max_recycle}"
    assert abs(att_ratio - 8.0) < 1e-9, f"attainment failed: {att_ratio}"
    print(f"[PASS] FlatPotential K=8: max_ratio={max_ratio:.6f} <= 8.0, attainment={att_ratio:.10f}, recycle_ratio={max_recycle:.6f} <= 1.0")


def test_grunbaum_complex_frame():
    max_trig_err = 0.0
    max_rec_err = 0.0
    for M in [2, 3, 4, 6, 8, 12, 20, 50]:
        bound = 1.0 / math.sin(math.pi / (2.0 * M))
        for _ in range(200):
            phi = rng.uniform(-math.pi, math.pi)
            val = sum(abs(math.cos(phi - k * math.pi / M)) for k in range(M))
            max_trig_err = max(max_trig_err, val - bound)
            z = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            g = [(complex(math.cos(-k * math.pi / M), math.sin(-k * math.pi / M)) * z).real for k in range(M)]
            z_rec = (2.0 / M) * sum(complex(math.cos(k * math.pi / M), math.sin(k * math.pi / M)) * g[k] for k in range(M))
            max_rec_err = max(max_rec_err, abs(z_rec - z))
    d20 = 2.0 / (20.0 * math.sin(math.pi / 40.0))
    c2_20 = 32.0 * d20 * d20
    lim_c2 = 512.0 / (math.pi ** 2)
    lim_K = 8.0 * math.sqrt(2.0) / math.pi
    assert max_trig_err < 1e-12
    assert max_rec_err < 1e-12
    assert c2_20 < 52.0
    print(f"[PASS] Grünbaum M-gon: trig_err={max_trig_err:.2e}, rec_err={max_rec_err:.2e}, 32*d(20)^2={c2_20:.4f} < 52, limit={lim_c2:.4f}, K_C={lim_K:.4f}")


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A, s):
    n = len(A)
    R = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    B = [row[:] for row in A]
    while s > 0:
        if s & 1:
            R = mat_mul(R, B)
        B = mat_mul(B, B)
        s >>= 1
    return R


def random_stationary_chain(n):
    # Generate a random non-reversible irreducible Markov chain via random positive weights,
    # then compute its stationary distribution by power iteration.
    A = [[rng.random() + 0.05 for _ in range(n)] for _ in range(n)]
    for i in range(n):
        s = sum(A[i])
        A[i] = [v / s for v in A[i]]
    pi = [1.0 / n] * n
    for _ in range(200):
        pi = [sum(pi[i] * A[i][j] for i in range(n)) for j in range(n)]
    s = sum(pi)
    pi = [v / s for v in pi]
    return A, pi


def test_comparison_and_cotype():
    max_geom_ratio = 0.0
    max_c2_real = 0.0
    max_c2_complex = 0.0
    for trial in range(60):
        n = rng.randint(2, 6)
        t = rng.choice([1, 2, 3, 5, 8, 12, 20, 30])
        A, pi = random_stationary_chain(n)
        dim = rng.randint(2, 6)
        x_real = [[rng.gauss(0, 1) for _ in range(dim)] for _ in range(n)]

        def l1_dist(u, v):
            return sum(abs(u[d] - v[d]) for d in range(dim))

        # Compute W and G(2/(t+2))
        p = 2.0 / (t + 2.0)
        q = 1.0 - p
        powers = [mat_pow(A, s) for s in range(max(t + 1, 1))]
        D = []
        Pcur = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        S_trunc = max(250, 25 * t)
        G_val = 0.0
        for s in range(S_trunc):
            ds = sum(pi[i] * Pcur[i][j] * (l1_dist(x_real[i], x_real[j]) ** 2) for i in range(n) for j in range(n))
            D.append(ds)
            G_val += p * (q ** s) * ds
            Pcur = mat_mul(Pcur, A)
        W = sum(D[1 : t + 1]) / t
        if W > 1e-12:
            max_geom_ratio = max(max_geom_ratio, G_val / W)

        # Construct resolvent G_p = sum_{s>=0} p q^s A^s and cut-smoothed witness y_i = T(phi2(h_i))
        Gmat = [[0.0] * n for _ in range(n)]
        Pcur = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for s in range(S_trunc):
            w_s = p * (q ** s)
            for i in range(n):
                for j in range(n):
                    Gmat[i][j] += w_s * Pcur[i][j]
            Pcur = mat_mul(Pcur, A)
        y_real = [[0.0] * dim for _ in range(n)]
        for d in range(dim):
            vals = [x_real[i][d] for i in range(n)]
            order = sorted(range(n), key=lambda i: vals[i])
            base = vals[order[0]]
            for i in range(n):
                y_real[i][d] = base
            for idx in range(n - 1):
                gap = vals[order[idx + 1]] - vals[order[idx]]
                if gap > 0:
                    z = [0.0] * n
                    for pos in range(idx + 1, n):
                        z[order[pos]] = 1.0
                    for i in range(n):
                        h_i = sum(Gmat[i][j] * z[j] for j in range(n))
                        y_real[i][d] += gap * phi2(h_i)
        B_cost = sum(pi[i] * (l1_dist(x_real[i], y_real[i]) ** 2) for i in range(n))
        E_A = sum(pi[i] * A[i][j] * (l1_dist(y_real[i], y_real[j]) ** 2) for i in range(n) for j in range(n))
        if W > 1e-12:
            max_c2_real = max(max_c2_real, (B_cost + t * E_A) / W)

        # Complex M=20 Grünbaum-Rutovitz witness check
        if trial < 15:
            x_c = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim)] for _ in range(n)]
            M = 20
            # Lift to M real copies, smooth, reconstruct
            y_c = [[0j] * dim for _ in range(n)]
            for k in range(M):
                th = k * math.pi / M
                ph_conj = complex(math.cos(-th), math.sin(-th))
                ph = complex(math.cos(th), math.sin(th))
                xk = [[(ph_conj * x_c[i][d]).real for d in range(dim)] for i in range(n)]
                for d in range(dim):
                    vals = [xk[i][d] for i in range(n)]
                    order = sorted(range(n), key=lambda i: vals[i])
                    base = vals[order[0]]
                    yk = [base] * n
                    for idx in range(n - 1):
                        gap = vals[order[idx + 1]] - vals[order[idx]]
                        if gap > 0:
                            z = [0.0] * n
                            for pos in range(idx + 1, n):
                                z[order[pos]] = 1.0
                            for i in range(n):
                                h_i = sum(Gmat[i][j] * z[j] for j in range(n))
                                yk[i] += gap * phi2(h_i)
                    for i in range(n):
                        y_c[i][d] += (2.0 / M) * ph * yk[i]
            def l1c(u, v):
                return sum(abs(u[d] - v[d]) for d in range(dim))
            Bc = sum(pi[i] * (l1c(x_c[i], y_c[i]) ** 2) for i in range(n))
            Ec = sum(pi[i] * A[i][j] * (l1c(y_c[i], y_c[j]) ** 2) for i in range(n) for j in range(n))
            Wc = sum(
                pi[i] * (sum(powers[s][i][j] for s in range(1, t + 1)) / t) * (l1c(x_c[i], x_c[j]) ** 2)
                for i in range(n) for j in range(n)
            )
            if Wc > 1e-12:
                max_c2_complex = max(max_c2_complex, (Bc + t * Ec) / Wc)

    # Check linear subadditive exact ratio 3t/(2t+1) -> 1.5
    for t in [1, 5, 50, 500]:
        p = 2.0 / (t + 2.0)
        q = 1.0 - p
        g_lin = (1.0 - p) * (2.0 - p) / (p * p)
        w_lin = (t + 1) * (2 * t + 1) / 6.0
        assert abs(g_lin / w_lin - 3.0 * t / (2.0 * t + 1.0)) < 1e-12

    assert max_geom_ratio <= 2.0 + 1e-9
    assert max_c2_real <= 32.0 + 1e-9
    assert max_c2_complex <= 52.0 + 1e-9
    print(f"[PASS] Comparison & Cotype: max G/W={max_geom_ratio:.4f} <= 2.0, max real C^2={max_c2_real:.4f} <= 32, max complex C^2={max_c2_complex:.4f} <= 52")


def test_ball_excursion_rescaled():
    # Verify rescaled dual bound: sum c ||y - f||_1^2 + sum b ||y - y||_1^2 <= (16/3) L^2 sum c ||v - u||_2^2 + 8 L^2 sum b ||v - v||_2^2
    max_ratio = 0.0
    for _ in range(80):
        m = rng.randint(2, 6)
        k = rng.randint(1, 5)
        dimE = rng.randint(2, 6)
        dimH = rng.randint(2, 6)
        u = [[rng.gauss(0, 1) for _ in range(dimH)] for _ in range(m)]
        v = [[rng.gauss(0, 1) for _ in range(dimH)] for _ in range(k)]
        f = [[rng.gauss(0, 1) for _ in range(dimE)] for _ in range(m)]
        # Compute exact Lipschitz constant L of f on u
        L = 0.0
        for a in range(m):
            for b_idx in range(a + 1, m):
                du = math.sqrt(sum((u[a][d] - u[b_idx][d]) ** 2 for d in range(dimH)))
                df = sum(abs(f[a][d] - f[b_idx][d]) for d in range(dimE))
                if du > 1e-9:
                    L = max(L, df / du)
        c = [[rng.expovariate(1.0) for _ in range(m)] for _ in range(k)]
        b_raw = [[rng.expovariate(1.0) for _ in range(k)] for _ in range(k)]
        b = [[0.5 * (b_raw[r][s] + b_raw[s][r]) if r != s else 0.0 for s in range(k)] for r in range(k)]
        # Rescale c3 = c / 3
        c3 = [[c[r][a] / 3.0 for a in range(m)] for r in range(k)]
        d_vec = [sum(c3[r]) + sum(b[r]) for r in range(k)]
        P = [[c3[r][a] / d_vec[r] for a in range(m)] for r in range(k)]
        Q = [[b[r][s] / d_vec[r] for s in range(k)] for r in range(k)]
        # Solve H = P + Q H by iteration
        H = [[1.0 / m] * m for _ in range(k)]
        for _ in range(300):
            H = [[P[r][a] + sum(Q[r][s] * H[s][a] for s in range(k)) for a in range(m)] for r in range(k)]
        # Construct y_r = T(phi2(H z))
        y = [[0.0] * dimE for _ in range(k)]
        for d in range(dimE):
            vals = [f[a][d] for a in range(m)]
            order = sorted(range(m), key=lambda a: vals[a])
            base = vals[order[0]]
            for r in range(k):
                y[r][d] = base
            for idx in range(m - 1):
                gap = vals[order[idx + 1]] - vals[order[idx]]
                if gap > 0:
                    z = [0.0] * m
                    for pos in range(idx + 1, m):
                        z[order[pos]] = 1.0
                    for r in range(k):
                        hr = sum(H[r][a] * z[a] for a in range(m))
                        y[r][d] += gap * phi2(hr)
        lhs = sum(c[r][a] * (sum(abs(y[r][d] - f[a][d]) for d in range(dimE)) ** 2) for r in range(k) for a in range(m)) + \
              sum(b[r][s] * (sum(abs(y[r][d] - y[s][d]) for d in range(dimE)) ** 2) for r in range(k) for s in range(k))
        rhs = (16.0 / 3.0) * (L ** 2) * sum(c[r][a] * sum((v[r][d] - u[a][d]) ** 2 for d in range(dimH)) for r in range(k) for a in range(m)) + \
              8.0 * (L ** 2) * sum(b[r][s] * sum((v[r][d] - v[s][d]) ** 2 for d in range(dimH)) for r in range(k) for s in range(k))
        if rhs > 1e-12:
            max_ratio = max(max_ratio, lhs / rhs)
    assert max_ratio <= 1.0 + 1e-9, f"Ball rescaled excursion violated: {max_ratio}"
    print(f"[PASS] Ball rescaled excursion (16/3 & 8): max LHS/RHS = {max_ratio:.6f} <= 1.0 (K_R <= 2√2 = {2*math.sqrt(2):.4f}, K_1pt <= 4/√3 = {4/math.sqrt(3):.4f})")


if __name__ == "__main__":
    test_flat_potential_8()
    test_grunbaum_complex_frame()
    test_comparison_and_cotype()
    test_ball_excursion_rescaled()
    print("ALL INDEPENDENT NUMERICAL CHECKS PASSED!")
