"""Pure-Python (NumPy + mpmath, zero SciPy) verification suite for Robin budget
Sobolev / Green's diagonal minimax theorems.
"""
import math
import mpmath as mp
import numpy as np

mp.mp.dps = 50


def _trapz(y, x):
    return float(0.5 * np.sum((y[:-1] + y[1:]) * (x[1:] - x[:-1])))


def thm1_F_mp(a, b):
    a, b = mp.mpf(a), mp.mpf(b)
    ia, ib = 1 / a, 1 / b
    raw = (1 + ib - ia) / 2
    x_star = min(mp.mpf(1), max(mp.mpf(0), raw))
    return (x_star + ia) * (1 - x_star + ib) / (1 + ia + ib), x_star


def thm1_sup_mp(alpha, beta, M):
    f1, x1 = thm1_F_mp(mp.mpf(alpha) + M, beta)
    f2, x2 = thm1_F_mp(alpha, mp.mpf(beta) + M)
    if f1 >= f2:
        return f1, 0, x1
    return f2, 1, x2


def bisect_mp(f, lo, hi, tol=mp.mpf("1e-45"), max_iter=300):
    flo = f(lo)
    fhi = f(hi)
    if flo > 0 or fhi < 0:
        raise ValueError(f"bisect bracket invalid: f({lo})={flo}, f({hi})={fhi}")
    for _ in range(max_iter):
        mid = (lo + hi) / 2
        fmid = f(mid)
        if fmid == 0 or (hi - lo) < tol:
            return mid
        if fmid < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def thm2_inf_mp(alpha, beta, M):
    """Theorem 2 minimizer (50-digit mpmath working precision) in original
    (alpha, beta) orientation.
    Returns (S_inf, k_star_or_0_sentinel, atom_0, atom_1, I_tuple, swapped).
    """
    a, b = mp.mpf(alpha), mp.mpf(beta)
    M = mp.mpf(M)
    assert a > 0 and b > 0 and M >= 0
    swapped = False
    if a > b:
        a, b = b, a
        swapped = True
    c = b / (1 + b)
    if a + M <= c:
        at0, at1 = (mp.mpf(0), M) if swapped else (M, mp.mpf(0))
        I_ret = (mp.mpf(1), mp.mpf(1)) if swapped else (mp.mpf(0), mp.mpf(0))
        return 1 / (a + M + c), mp.mpf(0), at0, at1, I_ret, swapped

    def mass_res(k):
        l = max(mp.mpf(0), 1 / k - 1 / a)
        r = max(mp.mpf(0), 1 / k - 1 / b)
        d = 1 - l - r
        return (k ** 2) * d + max(mp.mpf(0), k - a) + max(mp.mpf(0), k - b) - M

    # Exact analytic lower endpoint where d(k_min) = 0
    k_min = c if a < c else 2 / (1 + 1 / a + 1 / b)
    if M == 0 and a >= c:
        k_star = k_min
    else:
        k_hi = max(k_min * 2, mp.mpf(1))
        while mass_res(k_hi) < 0:
            k_hi *= 2
        k_star = bisect_mp(mass_res, k_min, k_hi)
    l = max(mp.mpf(0), 1 / k_star - 1 / a)
    r = max(mp.mpf(0), 1 / k_star - 1 / b)
    at_a = max(mp.mpf(0), k_star - a)
    at_b = max(mp.mpf(0), k_star - b)
    d = 1 - l - r
    mass_calc = (k_star ** 2) * d + at_a + at_b
    assert abs(mass_calc - M) <= max(mp.mpf("1e-40"), abs(M) * mp.mpf("1e-35"))
    if swapped:
        return 1 / (2 * k_star), k_star, at_b, at_a, (r, 1 - l), swapped
    return 1 / (2 * k_star), k_star, at_a, at_b, (l, 1 - r), swapped


def fem_greens_S(V_vals, alpha, beta):
    """P1 FEM assembly on uniform mesh for S(V; alpha, beta) in float64."""
    N = len(V_vals)
    h = 1.0 / (N - 1)
    A = np.zeros((N, N), dtype=np.float64)
    gp = [-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)]
    for i in range(N - 1):
        Va, Vb = float(V_vals[i]), float(V_vals[i + 1])
        for xi in gp:
            s = 0.5 * (1.0 + xi)
            Vx = Va * (1.0 - s) + Vb * s
            phi = (1.0 - s, s)
            dphi = (-1.0 / h, 1.0 / h)
            for p in range(2):
                for q in range(2):
                    A[i + p, i + q] += 0.5 * h * (dphi[p] * dphi[q] + Vx * phi[p] * phi[q])
    A[0, 0] += float(alpha)
    A[-1, -1] += float(beta)
    invA = np.linalg.inv(A)
    diag = np.diag(invA)
    idx = int(np.argmax(diag))
    return float(diag[idx]), idx * h, diag


def test_exact_benchmarks():
    print("[1/5] Exact 50-digit benchmark & boundary-seam verification...")
    benchmarks = [
        (mp.mpf(1), mp.mpf(1), mp.mpf(1), mp.mpf(1) / 2, mp.mpf(5) / 8),
        (mp.mpf(1), mp.mpf(1), mp.mpf(6), mp.mpf(1) / 4, mp.mpf(15) / 28),
        (mp.mpf(1) / 4, mp.mpf(2), mp.mpf(1) / 4, mp.mpf(6) / 7, mp.mpf(52) / 49),
        (mp.mpf(3), mp.mpf(6), mp.mpf(2), mp.mpf(1) / 4, mp.mpf(35) / 96),
        (mp.mpf(1), mp.mpf(4), mp.mpf(4), mp.mpf(1) / 4, mp.mpf(17) / 32),
    ]
    for a, b, M, exp_inf, exp_sup in benchmarks:
        s_inf, k_s, at0, at1, _, _ = thm2_inf_mp(a, b, M)
        s_sup, _, _ = thm1_sup_mp(a, b, M)
        err_inf = abs(s_inf - exp_inf)
        err_sup = abs(s_sup - exp_sup)
        assert err_inf < mp.mpf("1e-42"), f"inf mismatch: {err_inf}"
        assert err_sup < mp.mpf("1e-45"), f"sup mismatch: {err_sup}"
        print(
            f"  (a={float(a):.3g}, b={float(b):.3g}, M={float(M):.3g}): "
            f"S_inf={mp.nstr(s_inf, 12)} (err={mp.nstr(err_inf, 3)}), "
            f"S_sup={mp.nstr(s_sup, 12)} (err={mp.nstr(err_sup, 3)}), "
            f"k={mp.nstr(k_s, 8)}, atoms=({mp.nstr(at0, 6)},{mp.nstr(at1, 6)})"
        )

    # Boundary and seam stress tests (zero mass, small stiffness, swaps, seams)
    s_z1, k_z1, at0_z1, at1_z1, _, _ = thm2_inf_mp(1, 1, 0)
    assert abs(s_z1 - mp.mpf(3) / 4) < mp.mpf("1e-45") and abs(k_z1 - mp.mpf(2) / 3) < mp.mpf("1e-45")
    assert at0_z1 == 0 and at1_z1 == 0
    s_z2, k_z2, at0_z2, at1_z2, _, _ = thm2_inf_mp(mp.mpf(1) / 4, 2, 0)
    assert abs(s_z2 - thm1_F_mp(mp.mpf(1) / 4, 2)[0]) < mp.mpf("1e-45")
    assert k_z2 == 0 and at0_z2 == 0 and at1_z2 == 0
    # Very small stiffnesses (both uniform-core and boundary-atom regimes)
    s_tiny, k_tiny, at0_tiny, at1_tiny, I_tiny, _ = thm2_inf_mp(mp.mpf("1e-9"), mp.mpf("1e-9"), 1)
    assert k_tiny > 0 and abs(at0_tiny + at1_tiny + (k_tiny ** 2) * (I_tiny[1] - I_tiny[0]) - 1) < mp.mpf("1e-40")
    s_tiny2, k_tiny2, at0_tiny2, at1_tiny2, _, _ = thm2_inf_mp(mp.mpf("1e-10"), 1, mp.mpf("1e-10"))
    assert k_tiny2 == 0 and abs(s_tiny2 - 1 / (mp.mpf("2e-10") + mp.mpf("0.5"))) < mp.mpf("1e-45")
    assert abs(at0_tiny2 - mp.mpf("1e-10")) < mp.mpf("1e-45") and at1_tiny2 == 0
    # Swapped orientation (2, 1/4, 1/4): atom should sit at x = 1!
    s_sw, k_sw, at0_sw, at1_sw, _, sw_flag = thm2_inf_mp(2, mp.mpf(1) / 4, mp.mpf(1) / 4)
    assert sw_flag and abs(s_sw - mp.mpf(6) / 7) < mp.mpf("1e-45") and at0_sw == 0 and abs(at1_sw - mp.mpf(1) / 4) < mp.mpf("1e-45")
    # Seam a + M = c at b = 2 (c = 2/3), a = 1/3, M = 1/3 -> S_inf = 3/4
    s_seam, _, _, _, _, _ = thm2_inf_mp(mp.mpf(1) / 3, 2, mp.mpf(1) / 3)
    assert abs(s_seam - mp.mpf(3) / 4) < mp.mpf("1e-42")
    # Seam k = a (a = 1, b = 2, M = 1/2 -> k = 1 <= a) and k = b (a = 1, b = 2, M = 5 -> k = 2)
    s_ka, k_ka, at0_ka, at1_ka, _, _ = thm2_inf_mp(1, 2, mp.mpf(1) / 2)
    assert abs(k_ka - 1) < mp.mpf("1e-42") and abs(at0_ka) < mp.mpf("1e-42") and abs(at1_ka) < mp.mpf("1e-42")
    s_kb, k_kb, at0_kb, at1_kb, _, _ = thm2_inf_mp(1, 2, 5)
    assert abs(k_kb - 2) < mp.mpf("1e-42") and abs(at0_kb - 1) < mp.mpf("1e-42") and abs(at1_kb) < mp.mpf("1e-42")
    # Clipping equalities: 1/a = 1 + 1/b (x_* = 0) and 1/b = 1 + 1/a (x_* = 1)
    f_c0, x_c0 = thm1_F_mp(mp.mpf(2) / 3, 2)
    f_c1, x_c1 = thm1_F_mp(2, mp.mpf(2) / 3)
    assert x_c0 == 0 and x_c1 == 1 and abs(f_c0 - mp.mpf(3) / 4) < mp.mpf("1e-45") and abs(f_c1 - mp.mpf(3) / 4) < mp.mpf("1e-45")


def test_l1_spike_convergence():
    print("[2/5] L^1_+ spike approximation to measure atoms (supremum & infimum)...")
    N = 401
    xg = np.linspace(0, 1, N)
    s_sup_exact, side, _ = thm1_sup_mp(0.25, 2.0, 0.25)
    assert side == 1
    errs_sup = []
    for eps in [0.1, 0.04, 0.01]:
        V = np.where(xg >= 1.0 - eps, 0.25 * (2.0 / eps) * (1.0 - (1.0 - xg) / eps), 0.0)
        V *= 0.25 / _trapz(V, xg)
        s_val, _, _ = fem_greens_S(V, 0.25, 2.0)
        errs_sup.append(abs(s_val - float(s_sup_exact)))
    assert errs_sup[2] < errs_sup[1] < errs_sup[0] and errs_sup[2] < 0.01

    errs_inf = []
    for eps in [0.1, 0.04, 0.01]:
        spike_l = np.where(xg <= eps, (2.0 / eps) * (1.0 - xg / eps), 0.0)
        spike_r = np.where(xg >= 1.0 - eps, (2.0 / eps) * (1.0 - (1.0 - xg) / eps), 0.0)
        spike_l /= _trapz(spike_l, xg)
        spike_r /= _trapz(spike_r, xg)
        V = 4.0 + 1.0 * spike_l + 1.0 * spike_r
        s_val, _, _ = fem_greens_S(V, 1.0, 1.0)
        errs_inf.append(abs(s_val - 0.25))
    assert errs_inf[2] < errs_inf[1] < errs_inf[0] and errs_inf[2] < 0.005
    print(f"  L^1 supremum gap errs: {[round(e, 6) for e in errs_sup]}")
    print(f"  L^1 infimum  gap errs: {[round(e, 6) for e in errs_inf]}")


def test_tent_counterexample_50d():
    print("[3/5] Concave tent counterexample (50-digit Taylor + FEM check)...")
    def eval_series(x, c0, c1, N=64):
        c = [mp.mpf(0)] * (N + 1)
        c[0], c[1] = mp.mpf(c0), mp.mpf(c1)
        for n in range(3, N + 1):
            c[n] = 4 * c[n - 3] / (n * (n - 1))
        val = sum(c[n] * (x ** n) for n in range(N + 1))
        der = sum(n * c[n] * (x ** (n - 1)) for n in range(1, N + 1))
        return val, der

    half = mp.mpf(1) / 2
    A, C = eval_series(half, 1, 0)
    B, D = eval_series(half, 0, 1)
    assert abs(A * D - B * C - 1) < mp.mpf("1e-35")
    psi0 = 1 + 2 * B * (C + D)
    psip0 = -(1 + 2 * C * (A + B))
    W = 2 * (A + B) * (C + D)

    def g_diag(x):
        phi_x, _ = eval_series(x, 1, 1)
        psi_x, _ = eval_series(x, psi0, psip0)
        return phi_x * psi_x / W

    g00 = g_diag(mp.mpf(0))
    gmid = g_diag(half)
    x_star = bisect_mp(
        lambda x: -(
            eval_series(x, 1, 1)[1] * eval_series(x, psi0, psip0)[0]
            + eval_series(x, 1, 1)[0] * eval_series(x, psi0, psip0)[1]
        ),
        mp.mpf("0.0"),
        mp.mpf("0.1"),
    )
    s_tent = g_diag(x_star)
    assert g00 > mp.mpf(1) / 2
    assert gmid < mp.mpf(1) / 2
    assert s_tent > g00 > mp.mpf(1) / 2

    # Independent P1 FEM check on [0, 1]
    xg = np.linspace(0, 1, 401)
    v_tent = 4.0 * (0.5 - np.abs(xg - 0.5))
    s_fem, _, diag_fem = fem_greens_S(v_tent, 1.0, 1.0)
    assert abs(s_fem - float(s_tent)) < 1e-4
    assert abs(float(diag_fem[0]) - float(g00)) < 1e-4
    assert abs(float(diag_fem[200]) - float(gmid)) < 1e-4
    print(
        f"  G(0,0) = {mp.nstr(g00, 18)}, G(1/2,1/2) = {mp.nstr(gmid, 18)}, "
        f"x_* = {mp.nstr(x_star, 12)}, S(tent) = {mp.nstr(s_tent, 18)} > 0.5 (FEM={s_fem:.8f})"
    )


def test_random_potentials():
    print("[4/5] Random nonnegative L^1 potentials vs exact inf and sup...")
    rng = np.random.default_rng(3605)
    N = 201
    xg = np.linspace(0, 1, N)
    for (a, b, M) in [(1.0, 1.0, 1.0), (1.0, 1.0, 6.0), (0.25, 2.0, 0.25), (1.0, 4.0, 4.0)]:
        s_inf, _, _, _, _, _ = thm2_inf_mp(a, b, M)
        s_sup, _, _ = thm1_sup_mp(a, b, M)
        vals = []
        for trial in range(15):
            if trial % 3 == 0:
                V = np.exp(-rng.uniform(1.0, 8.0) * xg) + rng.uniform(0.0, 0.5, N)
            elif trial % 3 == 1:
                V = np.maximum(0.0, np.sin(rng.uniform(1.0, 5.0) * np.pi * xg + rng.uniform(0, 3)))
            else:
                V = rng.exponential(scale=1.0, size=N)
            V *= M / _trapz(V, xg)
            s_v, _, _ = fem_greens_S(V, a, b)
            vals.append(s_v)
            assert s_v >= float(s_inf) - 2e-4, f"violated inf: {s_v} < {float(s_inf)}"
            assert s_v <= float(s_sup) + 2e-4, f"violated sup: {s_v} > {float(s_sup)}"
        print(
            f"  (a={a}, b={b}, M={M}): 15 trials in [{min(vals):.6f}, {max(vals):.6f}] "
            f"within [{float(s_inf):.6f}, {float(s_sup):.6f}]"
        )


def test_central_spike_bifurcation():
    print("[5/5] Central-spike peak bifurcation across a < 2 vs a >= 2...")
    for a in [1.0, 1.5, 2.0, 3.0]:
        c0 = 2.0 * a / (2.0 + a)
        M_c = 4.0 * a * a / (4.0 - a * a) if a < 2.0 else float("inf")
        for M in [0.5, 1.5, 5.0, 20.0]:
            x_analytic = max(0.0, 0.25 - 1.0 / (2.0 * a) + 1.0 / (2.0 * (M + c0)))
            N = 201
            A = np.zeros((N, N))
            h = 1.0 / (N - 1)
            for i in range(N - 1):
                A[i, i] += 1.0 / h
                A[i + 1, i + 1] += 1.0 / h
                A[i, i + 1] -= 1.0 / h
                A[i + 1, i] -= 1.0 / h
            A[0, 0] += a
            A[-1, -1] += a
            A[N // 2, N // 2] += M
            diag = np.diag(np.linalg.inv(A))
            idx_left = int(np.argmax(diag[: N // 2 + 1]))
            x_fem = idx_left * h
            assert abs(x_fem - x_analytic) <= h + 1e-12, f"peak mismatch a={a}, M={M}: {x_fem} vs {x_analytic}"
            assert diag[N // 2] < diag[idx_left]
        if a < 2.0:
            assert max(0.0, 0.25 - 1.0 / (2.0 * a) + 1.0 / (2.0 * (M_c + c0))) < 1e-14
            print(f"  a={a} (<2): M_c={M_c:.6f}, peaks hit endpoints for M >= M_c")
        else:
            x_lim = 0.25 - 1.0 / (2.0 * a)
            print(f"  a={a} (>=2): peaks persist in interior (x_* -> {x_lim:.6f})")


if __name__ == "__main__":
    test_exact_benchmarks()
    test_l1_spike_convergence()
    test_tent_counterexample_50d()
    test_random_potentials()
    test_central_spike_bifurcation()
    print("ALL PASS")
