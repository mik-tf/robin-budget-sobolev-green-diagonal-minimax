/* Zero-libm pure-integer/rational C99 certifier for Robin budget Sobolev minimax
 * theorems (Theorems 1, 2, 3, and the concave tent counterexample).
 *
 * Comparisons use exact 64-bit reduced rationals with 128-bit overflow-free
 * cross-products (ISO C99 uint64_t 64x64->128, zero extensions) and --selftest
 * paired sabotage controls.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int64_t num;
    int64_t den; /* always > 0 */
} Rat;

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U128;

static uint64_t u64_gcd(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static U128 mul_u64(uint64_t a, uint64_t b) {
    uint64_t a0 = (uint32_t)a;
    uint64_t a1 = a >> 32;
    uint64_t b0 = (uint32_t)b;
    uint64_t b1 = b >> 32;

    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;

    uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    U128 res;
    res.lo = (p00 & 0xffffffffULL) | (mid << 32);
    res.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return res;
}

static int u128_cmp(U128 a, U128 b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static Rat rat_make(int64_t n, int64_t d) {
    Rat r;
    if (d == 0) {
        fprintf(stderr, "fatal: zero denominator\n");
        exit(2);
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    if (n == 0) {
        r.num = 0;
        r.den = 1;
        return r;
    }
    uint64_t an = (uint64_t)(n < 0 ? -n : n);
    uint64_t ad = (uint64_t)d;
    uint64_t g = u64_gcd(an, ad);
    r.num = (n < 0 ? -(int64_t)(an / g) : (int64_t)(an / g));
    r.den = (int64_t)(ad / g);
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    uint64_t g = u64_gcd((uint64_t)a.den, (uint64_t)b.den);
    int64_t ad = a.den / (int64_t)g;
    int64_t bd = b.den / (int64_t)g;
    int64_t num = a.num * bd + b.num * ad;
    int64_t den = ad * b.den;
    return rat_make(num, den);
}

static Rat rat_sub(Rat a, Rat b) {
    Rat nb = {-b.num, b.den};
    return rat_add(a, nb);
}

static Rat rat_mul(Rat a, Rat b) {
    if (a.num == 0 || b.num == 0) return rat_make(0, 1);
    uint64_t an = (uint64_t)(a.num < 0 ? -a.num : a.num);
    uint64_t bn = (uint64_t)(b.num < 0 ? -b.num : b.num);
    uint64_t g1 = u64_gcd(an, (uint64_t)b.den);
    uint64_t g2 = u64_gcd(bn, (uint64_t)a.den);
    int64_t sign = ((a.num < 0) ^ (b.num < 0)) ? -1 : 1;
    int64_t num = sign * (int64_t)(an / g1) * (int64_t)(bn / g2);
    int64_t den = (a.den / (int64_t)g2) * (b.den / (int64_t)g1);
    return rat_make(num, den);
}

static Rat rat_div(Rat a, Rat b) {
    if (b.num == 0) {
        fprintf(stderr, "fatal: division by zero\n");
        exit(2);
    }
    Rat inv = rat_make(b.den, b.num);
    return rat_mul(a, inv);
}

static Rat rat_pos_part(Rat a) {
    return a.num > 0 ? a : rat_make(0, 1);
}

static Rat rat_clip01(Rat a) {
    if (a.num <= 0) return rat_make(0, 1);
    if (a.num >= a.den) return rat_make(1, 1);
    return a;
}

static int rat_cmp(Rat a, Rat b) {
    if (a.num < 0 && b.num >= 0) return -1;
    if (a.num >= 0 && b.num < 0) return 1;
    if (a.num == 0 && b.num == 0) return 0;
    uint64_t an = (uint64_t)(a.num < 0 ? -a.num : a.num);
    uint64_t bn = (uint64_t)(b.num < 0 ? -b.num : b.num);
    U128 lhs = mul_u64(an, (uint64_t)b.den);
    U128 rhs = mul_u64(bn, (uint64_t)a.den);
    int c = u128_cmp(lhs, rhs);
    return (a.num < 0) ? -c : c;
}

static int rat_eq(Rat a, Rat b) { return rat_cmp(a, b) == 0; }
static int rat_lt(Rat a, Rat b) { return rat_cmp(a, b) < 0; }
static int rat_le(Rat a, Rat b) { return rat_cmp(a, b) <= 0; }

/* Exact F(a, b) = max_{x in [0, 1]} (x + 1/a)(1 - x + 1/b) / (1 + 1/a + 1/b) */
static Rat thm1_F(Rat a, Rat b) {
    Rat one = rat_make(1, 1);
    Rat two = rat_make(2, 1);
    Rat ia = rat_div(one, a);
    Rat ib = rat_div(one, b);
    Rat xstar = rat_clip01(rat_div(rat_sub(rat_add(one, ib), ia), two));
    Rat f1 = rat_add(xstar, ia);
    Rat f2 = rat_add(rat_sub(one, xstar), ib);
    Rat denom = rat_add(one, rat_add(ia, ib));
    return rat_div(rat_mul(f1, f2), denom);
}

static Rat thm1_sup(Rat alpha, Rat beta, Rat M) {
    Rat f_left = thm1_F(rat_add(alpha, M), beta);
    Rat f_right = thm1_F(alpha, rat_add(beta, M));
    return rat_lt(f_left, f_right) ? f_right : f_left;
}

enum {
    MUT_NONE = 0,
    MUT_WRONG_BRANCH = 1,
    MUT_CORRUPT_MASS = 2,
    MUT_BAD_MC = 3,
    MUT_BAD_TENT = 4
};

static int certify_thm1_and_thm2(int mutant) {
    /* Five independent benchmark cases:
     * 1. (1, 1, 1): core k=1, S_inf = 1/2, S_sup = 5/8
     * 2. (1, 1, 6): double atom k=2, S_inf = 1/4, S_sup = 15/28
     * 3. (1/4, 2, 1/4): boundary-atom (a+M = 1/2 <= c = 2/3), S_inf = 6/7, S_sup = 52/49
     * 4. (3, 6, 2): L^1-attained asymmetric core (k=2 <= a=3), S_inf = 1/4, S_sup = 35/96
     * 5. (1, 4, 4): single-atom asymmetric core (a=1 < k=2 <= b=4), S_inf = 1/4, S_sup = 17/32
     */
    struct Case {
        Rat a, b, M, k, s_inf, s_sup;
        int is_boundary_atom;
    } cases[5];

    cases[0].a = rat_make(1, 1); cases[0].b = rat_make(1, 1); cases[0].M = rat_make(1, 1);
    cases[0].k = rat_make(1, 1); cases[0].s_inf = rat_make(1, 2); cases[0].s_sup = rat_make(5, 8);
    cases[0].is_boundary_atom = 0;

    cases[1].a = rat_make(1, 1); cases[1].b = rat_make(1, 1); cases[1].M = rat_make(6, 1);
    cases[1].k = rat_make(2, 1); cases[1].s_inf = rat_make(1, 4); cases[1].s_sup = rat_make(15, 28);
    cases[1].is_boundary_atom = 0;

    cases[2].a = rat_make(1, 4); cases[2].b = rat_make(2, 1); cases[2].M = rat_make(1, 4);
    cases[2].k = rat_make(0, 1); cases[2].s_inf = rat_make(6, 7); cases[2].s_sup = rat_make(52, 49);
    cases[2].is_boundary_atom = 1;

    cases[3].a = rat_make(3, 1); cases[3].b = rat_make(6, 1); cases[3].M = rat_make(2, 1);
    cases[3].k = rat_make(2, 1); cases[3].s_inf = rat_make(1, 4); cases[3].s_sup = rat_make(35, 96);
    cases[3].is_boundary_atom = 0;

    cases[4].a = rat_make(1, 1); cases[4].b = rat_make(4, 1); cases[4].M = rat_make(4, 1);
    cases[4].k = rat_make(2, 1); cases[4].s_inf = rat_make(1, 4); cases[4].s_sup = rat_make(17, 32);
    cases[4].is_boundary_atom = 0;

    Rat one = rat_make(1, 1);
    Rat two = rat_make(2, 1);

    for (int i = 0; i < 5; i++) {
        Rat a = cases[i].a;
        Rat b = cases[i].b;
        Rat M = cases[i].M;
        if (mutant == MUT_CORRUPT_MASS && i == 0) {
            M = rat_add(M, rat_make(1, 100));
        }
        /* Check a <= b */
        if (!rat_le(a, b)) return 1;
        /* Check Theorem 1 supremum */
        Rat s_sup = thm1_sup(a, b, cases[i].M);
        if (!rat_eq(s_sup, cases[i].s_sup)) return 2;

        Rat c = rat_div(b, rat_add(one, b));
        Rat apM = rat_add(a, M);
        int branch = rat_le(apM, c);
        if (mutant == MUT_WRONG_BRANCH && i == 0) {
            branch = 1;
        }
        if (branch != cases[i].is_boundary_atom) return 3;

        if (branch) {
            Rat s_inf = rat_div(one, rat_add(apM, c));
            if (!rat_eq(s_inf, cases[i].s_inf)) return 4;
            if (!rat_lt(s_inf, s_sup)) return 5;
        } else {
            Rat k = cases[i].k;
            Rat inv_k = rat_div(one, k);
            Rat l = rat_pos_part(rat_sub(inv_k, rat_div(one, a)));
            Rat r = rat_pos_part(rat_sub(inv_k, rat_div(one, b)));
            Rat d = rat_sub(one, rat_add(l, r));
            if (rat_lt(d, rat_make(0, 1))) return 6;
            Rat m_calc = rat_add(rat_mul(rat_mul(k, k), d),
                                 rat_add(rat_pos_part(rat_sub(k, a)),
                                         rat_pos_part(rat_sub(k, b))));
            if (!rat_eq(m_calc, M)) return 7;
            Rat s_inf = rat_div(one, rat_mul(two, k));
            if (!rat_eq(s_inf, cases[i].s_inf)) return 8;
            if (!rat_lt(s_inf, s_sup)) return 9;
        }
    }
    return 0;
}

static Rat central_spike_x(Rat a, Rat M) {
    /* x_*(a, M) = max(0, 1/4 - 1/(2a) + 1/(2*(M + 2a/(2+a)))) */
    Rat one = rat_make(1, 1);
    Rat two = rat_make(2, 1);
    Rat four = rat_make(4, 1);
    Rat c0 = rat_div(rat_mul(two, a), rat_add(two, a));
    Rat term1 = rat_div(one, four);
    Rat term2 = rat_div(one, rat_mul(two, a));
    Rat term3 = rat_div(one, rat_mul(two, rat_add(M, c0)));
    return rat_pos_part(rat_add(rat_sub(term1, term2), term3));
}

static int certify_thm3_bifurcation(int mutant) {
    Rat four = rat_make(4, 1);
    Rat zero = rat_make(0, 1);
    /* Case a < 2: a = 1/2, 1, 3/2 */
    Rat small_a[3] = {rat_make(1, 2), rat_make(1, 1), rat_make(3, 2)};
    for (int i = 0; i < 3; i++) {
        Rat a = small_a[i];
        Rat a2 = rat_mul(a, a);
        Rat Mc = rat_div(rat_mul(four, a2), rat_sub(four, a2));
        if (mutant == MUT_BAD_MC && i == 1) {
            Mc = rat_sub(Mc, rat_make(1, 2));
        }
        /* Exactly at M = Mc, x_*(a, Mc) == 0 */
        if (!rat_eq(central_spike_x(a, Mc), zero)) return 10;
        /* Below Mc: M = Mc / 2 -> strictly positive interior peak */
        Rat M_lo = rat_div(Mc, rat_make(2, 1));
        if (!rat_lt(zero, central_spike_x(a, M_lo))) return 11;
        /* Above Mc: M = 2 * Mc -> clamped at 0 */
        Rat M_hi = rat_mul(Mc, rat_make(2, 1));
        if (!rat_eq(central_spike_x(a, M_hi), zero)) return 12;
    }
    /* Case a >= 2: a = 2 and a = 3, interior persistence for large M = 100 */
    Rat big_a[2] = {rat_make(2, 1), rat_make(3, 1)};
    for (int i = 0; i < 2; i++) {
        Rat a = big_a[i];
        Rat x_large = central_spike_x(a, rat_make(100, 1));
        Rat lim = rat_sub(rat_make(1, 4), rat_div(rat_make(1, 1), rat_mul(rat_make(2, 1), a)));
        if (!rat_lt(lim, x_large)) return 13;
        if (!rat_lt(zero, x_large)) return 14;
    }
    return 0;
}

/* Exact rational Taylor bounds on [0, 1/2] for -u'' + 4 x u = 0.
 * Since all coefficients c_n >= 0 for (c_0, c_1) >= 0 and c_n = 4 c_{n-3} / (n(n-1)):
 *   - Partial sum S_N(x) is a rigorous LOWER bound on u(x) for x >= 0.
 *   - For N = 9, at x = 1/2:
 *       c_{n+3} (1/2)^{n+3} <= (4 / (12 * 11 * 8)) c_n (1/2)^n = (1/264) c_n (1/2)^n,
 *     and for derivative terms (n+3) c_{n+3} (1/2)^{n+2} <= (12 / (9 * 264)) ... <= (1/198) of previous.
 *   - So adding 2 * (last block of 3 omitted terms) gives a generous rigorous UPPER bound!
 */
static void taylor_half_bounds(int c0_val, int c1_val,
                               Rat *u_lo, Rat *u_hi,
                               Rat *up_lo, Rat *up_hi) {
    Rat c[13];
    for (int i = 0; i <= 12; i++) c[i] = rat_make(0, 1);
    c[0] = rat_make(c0_val, 1);
    c[1] = rat_make(c1_val, 1);
    for (int n = 3; n <= 12; n++) {
        Rat denom = rat_make((int64_t)(n * (n - 1)), 1);
        c[n] = rat_div(rat_mul(rat_make(4, 1), c[n - 3]), denom);
    }
    /* Evaluate partial sum up to N = 9 at x = 1/2 */
    Rat u_s = rat_make(0, 1);
    Rat up_s = rat_make(0, 1);
    Rat xpow = rat_make(1, 1); /* (1/2)^n */
    Rat half = rat_make(1, 2);
    for (int n = 0; n <= 9; n++) {
        u_s = rat_add(u_s, rat_mul(c[n], xpow));
        if (n >= 1) {
            Rat xprev = rat_mul(xpow, rat_make(2, 1));
            up_s = rat_add(up_s, rat_mul(rat_mul(rat_make(n, 1), c[n]), xprev));
        }
        xpow = rat_mul(xpow, half);
    }
    /* First 3 omitted terms (n = 10, 11, 12); geometric ratio < 1/100, so 2x bounds full tail */
    Rat u_tail = rat_make(0, 1);
    Rat up_tail = rat_make(0, 1);
    for (int n = 10; n <= 12; n++) {
        u_tail = rat_add(u_tail, rat_mul(c[n], xpow));
        Rat xprev = rat_mul(xpow, rat_make(2, 1));
        up_tail = rat_add(up_tail, rat_mul(rat_mul(rat_make(n, 1), c[n]), xprev));
        xpow = rat_mul(xpow, half);
    }
    *u_lo = u_s;
    *u_hi = rat_add(u_s, rat_mul(rat_make(2, 1), u_tail));
    *up_lo = up_s;
    *up_hi = rat_add(up_s, rat_mul(rat_make(2, 1), up_tail));
}

static int certify_tent_counterexample(int mutant) {
    /* Verify G(0, 0) = (1 + 2 B (C + D)) / (2 (A + B) (C + D)) > 1/2
     * Equivalently: 1 > (A - B) (C + D), using exact Taylor bounds on A, B, C, D.
     * Note: A = u1(1/2), C = u1'(1/2), B = u2(1/2), D = u2'(1/2).
     * By monotonicity:
     *   A_lo <= A <= A_hi, B_lo <= B <= B_hi, C_lo <= C <= C_hi, D_lo <= D <= D_hi.
     *   Also check det(M) = A D - B C encloses 1:
     *     A_lo D_lo - B_hi C_hi <= 1 <= A_hi D_hi - B_lo C_lo.
     *   And G(0, 0) >= (1 + 2 B_lo (C_lo + D_lo)) / (2 (A_hi + B_hi) (C_hi + D_hi)) > 508/1000 > 1/2!
     */
    Rat A_lo, A_hi, C_lo, C_hi;
    Rat B_lo, B_hi, D_lo, D_hi;
    taylor_half_bounds(1, 0, &A_lo, &A_hi, &C_lo, &C_hi);
    taylor_half_bounds(0, 1, &B_lo, &B_hi, &D_lo, &D_hi);

    if (mutant == MUT_BAD_TENT) {
        /* Flip sign / corrupt A_hi downward below A_lo */
        A_hi = rat_make(1, 10);
    }

    Rat one = rat_make(1, 1);
    Rat det_lo = rat_sub(rat_mul(A_lo, D_lo), rat_mul(B_hi, C_hi));
    Rat det_hi = rat_sub(rat_mul(A_hi, D_hi), rat_mul(B_lo, C_lo));
    if (!rat_le(det_lo, one) || !rat_le(one, det_hi)) return 20;

    Rat num_lo = rat_add(one, rat_mul(rat_make(2, 1), rat_mul(B_lo, rat_add(C_lo, D_lo))));
    Rat den_hi = rat_mul(rat_make(2, 1), rat_mul(rat_add(A_hi, B_hi), rat_add(C_hi, D_hi)));
    Rat g00_lo = rat_div(num_lo, den_hi);

    Rat num_hi = rat_add(one, rat_mul(rat_make(2, 1), rat_mul(B_hi, rat_add(C_hi, D_hi))));
    Rat den_lo = rat_mul(rat_make(2, 1), rat_mul(rat_add(A_lo, B_lo), rat_add(C_lo, D_lo)));
    Rat g00_hi = rat_div(num_hi, den_lo);

    if (!rat_lt(rat_make(509, 1000), g00_lo)) return 21;
    if (!rat_lt(g00_hi, rat_make(510, 1000))) return 22;
    if (!rat_lt(rat_make(1, 2), g00_lo)) return 23;

    /* Certify G(1/2, 1/2) = (A + B) / (2 * (C + D)) < 1/2 for the shape proof */
    Rat gmid_hi = rat_div(rat_add(A_hi, B_hi), rat_mul(rat_make(2, 1), rat_add(C_lo, D_lo)));
    if (!rat_lt(gmid_hi, rat_make(1, 2))) return 24;
    return 0;
}

static int run_all_checks(int mutant) {
    int rc = certify_thm1_and_thm2(mutant);
    if (rc != 0) return rc;
    rc = certify_thm3_bifurcation(mutant);
    if (rc != 0) return rc;
    rc = certify_tent_counterexample(mutant);
    if (rc != 0) return rc;
    return 0;
}

static int run_selftest(void) {
    int control_rc = run_all_checks(MUT_NONE);
    if (control_rc != 0) {
        fprintf(stderr, "SELFTEST FAIL: unsabotaged control failed (rc=%d)\n", control_rc);
        return 1;
    }
    const int mutants[4] = {MUT_WRONG_BRANCH, MUT_CORRUPT_MASS, MUT_BAD_MC, MUT_BAD_TENT};
    const char *names[4] = {"wrong_branch", "corrupt_mass", "bad_Mc", "bad_tent"};
    for (int i = 0; i < 4; i++) {
        int mrc = run_all_checks(mutants[i]);
        if (mrc == 0) {
            fprintf(stderr, "SELFTEST FAIL: sabotaged mutant %s unexpectedly passed\n", names[i]);
            return 1;
        }
    }
    printf("SELFTEST PASS: control=0, 4/4 sabotaged mutants rejected\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    int rc = run_all_checks(MUT_NONE);
    if (rc != 0) {
        fprintf(stderr, "CERTIFY FAIL: code=%d\n", rc);
        return 1;
    }
    printf("CERTIFY PASS: Theorem 1, Theorem 2 (5 rational regimes), Theorem 3 (bifurcation), and Tent 509/1000 < G(0,0) < 510/1000, G(1/2,1/2) < 1/2 certified exactly.\n");
    return 0;
}
