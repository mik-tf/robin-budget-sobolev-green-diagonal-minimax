"""Independent exact-rational and finite-difference crosscheck for Robin budget
Sobolev minimax theorems (zero shared code with verify.py).
"""
from fractions import Fraction
import numpy as np


def free_diag_max_exact(a, b):
    ia = Fraction(1, 1) / a
    ib = Fraction(1, 1) / b
    raw = (Fraction(1, 1) + ib - ia) / 2
    x_star = min(Fraction(1, 1), max(Fraction(0, 1), raw))
    return (x_star + ia) * (Fraction(1, 1) - x_star + ib) / (Fraction(1, 1) + ia + ib)


def check_rational_benchmarks():
    cases = [
        (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 2), Fraction(5, 8)),
        (Fraction(1, 1), Fraction(1, 1), Fraction(6, 1), Fraction(2, 1), Fraction(1, 4), Fraction(15, 28)),
        (Fraction(1, 4), Fraction(2, 1), Fraction(1, 4), None, Fraction(6, 7), Fraction(52, 49)),
        (Fraction(3, 1), Fraction(6, 1), Fraction(2, 1), Fraction(2, 1), Fraction(1, 4), Fraction(35, 96)),
        (Fraction(1, 1), Fraction(4, 1), Fraction(4, 1), Fraction(2, 1), Fraction(1, 4), Fraction(17, 32)),
    ]
    for a, b, M, k, exp_inf, exp_sup in cases:
        sup_val = max(free_diag_max_exact(a + M, b), free_diag_max_exact(a, b + M))
        assert sup_val == exp_sup, f"sup mismatch: {sup_val} vs {exp_sup}"
        c = b / (Fraction(1, 1) + b)
        if k is None:
            assert a + M <= c
            inf_val = Fraction(1, 1) / (a + M + c)
        else:
            assert a + M > c
            l = max(Fraction(0, 1), Fraction(1, 1) / k - Fraction(1, 1) / a)
            r = max(Fraction(0, 1), Fraction(1, 1) / k - Fraction(1, 1) / b)
            d = Fraction(1, 1) - l - r
            assert d >= 0
            mass = k * k * d + max(Fraction(0, 1), k - a) + max(Fraction(0, 1), k - b)
            assert mass == M
            inf_val = Fraction(1, 1) / (2 * k)
        assert inf_val == exp_inf, f"inf mismatch: {inf_val} vs {exp_inf}"
        assert inf_val < sup_val
    print("crosscheck [1/3] 5/5 rational benchmarks exact: PASS")


def check_tent_rational_enclosure():
    def taylor_bounds(c0, c1, N=9):
        c = [Fraction(0, 1)] * (N + 4)
        c[0], c[1] = Fraction(c0, 1), Fraction(c1, 1)
        for n in range(3, N + 4):
            c[n] = Fraction(4, n * (n - 1)) * c[n - 3]
        half = Fraction(1, 2)
        u_lo = sum(c[n] * (half ** n) for n in range(N + 1))
        up_lo = sum(n * c[n] * (half ** (n - 1)) for n in range(1, N + 1))
        u_tail = sum(c[n] * (half ** n) for n in range(N + 1, N + 4))
        up_tail = sum(n * c[n] * (half ** (n - 1)) for n in range(N + 1, N + 4))
        return u_lo, u_lo + 2 * u_tail, up_lo, up_lo + 2 * up_tail

    A_lo, A_hi, C_lo, C_hi = taylor_bounds(1, 0)
    B_lo, B_hi, D_lo, D_hi = taylor_bounds(0, 1)
    assert A_lo * D_lo - B_hi * C_hi <= 1 <= A_hi * D_hi - B_lo * C_lo
    g00_lo = (1 + 2 * B_lo * (C_lo + D_lo)) / (2 * (A_hi + B_hi) * (C_hi + D_hi))
    g00_hi = (1 + 2 * B_hi * (C_hi + D_hi)) / (2 * (A_lo + B_lo) * (C_lo + D_lo))
    gmid_hi = (A_hi + B_hi) / (2 * (C_lo + D_lo))
    assert Fraction(509, 1000) < Fraction(509050, 1000000) < g00_lo < g00_hi < Fraction(509082, 1000000) < Fraction(510, 1000)
    assert gmid_hi < Fraction(1, 2)
    print("crosscheck [2/3] exact rational tent bounds (0.509050, 0.509082) > 0.5, gmid < 0.5: PASS")


def fd_greens_S(V_fn, alpha, beta, n_intervals=400):
    """Independent nodal trapezoidal finite-difference discretization."""
    h = 1.0 / n_intervals
    N = n_intervals + 1
    xs = np.linspace(0.0, 1.0, N)
    A = np.zeros((N, N), dtype=np.float64)
    for i in range(n_intervals):
        A[i, i] += 1.0 / h
        A[i + 1, i + 1] += 1.0 / h
        A[i, i + 1] -= 1.0 / h
        A[i + 1, i] -= 1.0 / h
    V = np.array([V_fn(float(x)) for x in xs])
    w = np.full(N, h)
    w[0] *= 0.5
    w[-1] *= 0.5
    A[np.arange(N), np.arange(N)] += w * V
    A[0, 0] += alpha
    A[-1, -1] += beta
    diag = np.diag(np.linalg.inv(A))
    return float(np.max(diag)), float(diag[0]), float(diag[N // 2])


def check_fd_crosscheck():
    s_unif, g0_u, gm_u = fd_greens_S(lambda x: 1.0, 1.0, 1.0)
    s_tent, g0_t, gm_t = fd_greens_S(lambda x: 2.0 * (1.0 - abs(2.0 * x - 1.0)), 1.0, 1.0)
    assert abs(s_unif - 0.5) < 1e-5
    assert abs(g0_t - 0.5090659) < 1e-4
    assert abs(gm_t - 0.4759358) < 1e-4
    assert s_tent > 0.5092 > s_unif
    print(f"crosscheck [3/3] finite-difference Green matrix S_unif~{s_unif:.6f}, S_tent~{s_tent:.6f}: PASS")


if __name__ == "__main__":
    check_rational_benchmarks()
    check_tent_rational_enclosure()
    check_fd_crosscheck()
    print("ALL PASS")
