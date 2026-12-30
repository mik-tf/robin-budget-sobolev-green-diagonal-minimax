"""Draw the three publication figures of the paper into ../figures as PDF and PNG."""
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
BLUE = "#0072B2"
ORANGE = "#D55E00"
GREEN = "#009E73"
PURPLE = "#CC79A7"
GREY = "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def solve_k(a, b, M):
    if a > b:
        a, b = b, a
    c = b / (1.0 + b)
    if a + M <= c:
        return None
    def d_of_k(k):
        return 1.0 - max(0.0, 1.0 / k - 1.0 / a) - max(0.0, 1.0 / k - 1.0 / b)
    def mass_res(k):
        return (k ** 2) * d_of_k(k) + max(0.0, k - a) + max(0.0, k - b) - M
    lo = 1e-4
    while d_of_k(lo) < 0:
        lo *= 1.05
    if d_of_k(lo) > 0:
        l0, l1 = lo / 1.05, lo
        for _ in range(80):
            m = 0.5 * (l0 + l1)
            if d_of_k(m) < 0:
                l0 = m
            else:
                l1 = m
        lo = l1
    hi = max(lo * 2.0, 1.0)
    while mass_res(hi) < 0:
        hi *= 2.0
    for _ in range(100):
        m = 0.5 * (lo + hi)
        if mass_res(m) < 0:
            lo = m
        else:
            hi = m
    return 0.5 * (lo + hi)


def optimizer_diag(xs, a, b, M):
    """Exact Green's diagonal G(x, x) of the Theorem 2 minimizer."""
    c = b / (1.0 + b)
    if a + M <= c:
        ap = a + M
        return (xs + 1.0 / ap) * (1.0 - xs + 1.0 / b) / (1.0 + 1.0 / ap + 1.0 / b)
    k = solve_k(a, b, M)
    l = max(0.0, 1.0 / k - 1.0 / a)
    r = max(0.0, 1.0 / k - 1.0 / b)
    # On I = [l, 1 - r]: G(x, x) = 1 / (2k).
    # On [0, l]: G(x, x) = 1/(2k) * [1 - (1 - k(x + 1/a))^2 ... wait exact formula!]
    # Let's compute exact G(x, x) using left phi and right psi!
    # For x in [0, l]: phi(x) = k(x + 1/a) (normalized so phi(l) = 1, phi'(l) = k),
    # and psi'(l)/psi(l) = -k, so W = phi' psi - phi psi' = 2 k!
    # Wait: psi on [0, l] satisfies psi'' = 0 with psi(l) = 1, psi'(l) = -k -> psi(x) = 1 - k(x - l)!
    # Check psi(0) = 1 + kl = 1 + k(1/k - 1/a) = 2 - k/a? Wait: phi'(x)/phi(x) = 1/(x + 1/a) -> at x=l, 1/(l+1/a) = k!
    # And W = k * 1 - 1 * (-k) = 2k! So G(x, x) = phi(x) * psi(x) / (2k) = k(x + 1/a)(1 + k(l - x)) / (2k)
    # = (x + 1/a)(2 - k(x + 1/a)) / 2? Wait: l - x = 1/k - 1/a - x -> 1 + k(l - x) = 2 - k(x + 1/a)!
    # Check at x = l: k(l + 1/a) = 1, so (1/k)(2 - 1)/2 = 1/(2k)!
    # Check derivative at x = l: d/dx [ (x+1/a)(2 - k(x+1/a))/2 ] = (2 - 2k(x+1/a))/2 = 1 - k(x+1/a) -> 0 at x=l!
    # And check G(0, 0) = (1/a)(2 - k/a)/2! Wait: G(x, x) is strictly increasing concave quadratic on [0, l]!
    out = np.empty_like(xs)
    for idx, x in enumerate(xs):
        if x < l:
            t = x + 1.0 / a
            out[idx] = 0.5 * t * (2.0 - k * t)
        elif x > 1.0 - r:
            t = 1.0 - x + 1.0 / b
            out[idx] = 0.5 * t * (2.0 - k * t)
        else:
            out[idx] = 0.5 / k
    return out


def fem_greens_diag(V_vals, alpha, beta):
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
    return np.diag(np.linalg.inv(A))


def fig1_extremals():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0))
    xs = np.linspace(0.0, 1.0, 401)
    cases = [
        (0.25, 2.0, 0.25, ORANGE, "-", r"$(1/4, 2, 1/4)$: atom $M\delta_0$"),
        (1.0, 1.0, 1.0, BLUE, "-", r"$(1, 1, 1)$: pure core $V=1$"),
        (1.0, 4.0, 4.0, GREEN, "--", r"$(1, 4, 4)$: core $[0, 3/4] + \delta_0$"),
        (1.0, 1.0, 6.0, PURPLE, "-.", r"$(1, 1, 6)$: core $[0,1] + \delta_0 + \delta_1$"),
    ]
    for a, b, M, col, ls, lbl in cases:
        ax1.plot(xs, optimizer_diag(xs, a, b, M), color=col, ls=ls, lw=1.6, label=lbl)
    ax1.set(xlim=(0, 1), ylim=(0, 1.18), xlabel=r"position $x$", ylabel=r"Green's diagonal $G_{\mu_0}(x, x)$")
    ax1.legend(loc="upper right", fontsize=7.2)
    ax1.set_title("Minimizer Green's diagonals", fontsize=9.5)

    # Right panel: Phase diagram in (alpha, M) at fixed beta = 2 (c = 2/3)
    alphas = np.linspace(0.02, 2.0, 300)
    c = 2.0 / 3.0
    m_boundary = np.maximum(0.0, c - alphas)
    # Curve k = alpha (only valid for alpha >= c, since k >= alpha implies d(alpha) >= 0)
    m_k_eq_a = np.where(
        alphas >= c,
        alphas ** 2 * (1.0 - (1.0 / alphas - 0.5)),
        0.0,
    )
    # Curve k = beta = 2 (only for alpha <= 2)
    m_k_eq_b = 4.0 * (1.0 - np.maximum(0.0, 0.5 - 1.0 / alphas)) + np.maximum(0.0, 2.0 - alphas)

    ax2.fill_between(alphas, 0, m_boundary, where=(alphas <= c), color=ORANGE, alpha=0.22, lw=0)
    ax2.fill_between(alphas, m_boundary, m_k_eq_a, where=(alphas >= c), color=GREEN, alpha=0.18, lw=0)
    ax2.fill_between(alphas, np.maximum(m_boundary, m_k_eq_a), m_k_eq_b, color=BLUE, alpha=0.16, lw=0)
    ax2.fill_between(alphas, m_k_eq_b, 8.0, color=PURPLE, alpha=0.16, lw=0)

    ax2.plot(alphas[alphas <= c], m_boundary[alphas <= c], color=ORANGE, lw=1.5)
    ax2.plot(alphas[alphas >= c], m_k_eq_a[alphas >= c], color=GREEN, lw=1.5)
    ax2.plot(alphas, m_k_eq_b, color=PURPLE, lw=1.5)

    ax2.annotate(r"$M\delta_0$", (0.22, 0.20), (0.28, 1.35), color="#9A3F00", fontsize=8.4, ha="center",
                 arrowprops={"arrowstyle": "-", "color": "#9A3F00", "lw": 0.8, "shrinkA": 0, "shrinkB": 0})
    ax2.text(1.66, 0.65, r"$L^1$ attained" "\n" r"($k \leq \alpha$)", color="#00664B", fontsize=7.6, ha="center")
    ax2.text(0.95, 3.0, r"core $+ \delta_0$" "\n" r"($\alpha < k \leq \beta$)", color="#004C7A", fontsize=8.2, ha="center")
    ax2.text(0.95, 6.4, r"core $+ \delta_0 + \delta_1$ ($k > \beta$)", color="#7D3B60", fontsize=8.2, ha="center")

    ax2.set(xlim=(0.02, 2.0), ylim=(0, 8.0), xlabel=r"Robin parameter $\alpha$ ($\beta = 2$)", ylabel=r"mass budget $M$")
    ax2.set_title(r"Phase diagram ($\alpha \leq \beta = 2$)", fontsize=9.5)

    fig.tight_layout(w_pad=2.0)
    save(fig, "fig1_extremals")


def fig2_bifurcation():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0))
    Ms = np.linspace(0.01, 10.0, 500)
    curves = [
        (1.0, ORANGE, "-", r"$a = 1.0$ ($M_c = 4/3$)"),
        (1.5, PURPLE, "--", r"$a = 1.5$ ($M_c = 36/7$)"),
        (2.0, BLUE, "-", r"$a = 2.0$ ($x_{\mathrm{spk}} \to 0^+$)"),
        (3.0, GREEN, "-.", r"$a = 3.0$ ($x_{\mathrm{spk}} \to 1/12$)"),
    ]
    for a, col, ls, lbl in curves:
        c0 = 2.0 * a / (2.0 + a)
        x_peak = np.maximum(0.0, 0.25 - 0.5 / a + 0.5 / (Ms + c0))
        ax1.plot(Ms, x_peak, color=col, ls=ls, lw=1.6, label=lbl)
    ax1.plot([4.0 / 3.0, 36.0 / 7.0], [0.0, 0.0], "o", ms=4.5, color="black", zorder=5)
    ax1.set(xlim=(0, 10), ylim=(-0.015, 0.525), xlabel=r"spike mass $M$", ylabel=r"left peak location $x_{\mathrm{spk}}(a, M)$")
    ax1.legend(loc="upper right", fontsize=7.6)
    ax1.set_title("Central-spike peak trajectory", fontsize=9.5)

    # Right panel: Green's diagonal for a = 1, V = M delta_{1/2}
    xs = np.linspace(0, 1, 201)
    for M, col, ls, lbl in [
        (0.5, BLUE, "-", r"$M = 0.5 < 4/3$ (interior peaks)"),
        (4.0 / 3.0, GREEN, "--", r"$M = 4/3 = M_c$ (endpoint touch)"),
        (2.5, ORANGE, "-", r"$M = 2.5 > 4/3$ (endpoint peaks)"),
    ]:
        N = len(xs)
        h = 1.0 / (N - 1)
        A = np.zeros((N, N))
        for i in range(N - 1):
            A[i, i] += 1.0 / h
            A[i + 1, i + 1] += 1.0 / h
            A[i, i + 1] -= 1.0 / h
            A[i + 1, i] -= 1.0 / h
        A[0, 0] += 1.0
        A[-1, -1] += 1.0
        A[N // 2, N // 2] += M
        diag = np.diag(np.linalg.inv(A))
        ax2.plot(xs, diag, color=col, ls=ls, lw=1.6, label=lbl)
    ax2.set(xlim=(0, 1), ylim=(0.24, 0.86), xlabel=r"position $x$", ylabel=r"Green's diagonal $G(x, x)$")
    ax2.legend(loc="upper center", fontsize=7.4)
    ax2.set_title(r"Cusp minimum at $x=1/2$ ($a = 1$)", fontsize=9.5)

    fig.tight_layout(w_pad=2.0)
    save(fig, "fig2_bifurcation")


def fig3_tent_counterexample():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.0))
    xs = np.linspace(0.0, 1.0, 401)
    v_unif = np.ones_like(xs)
    v_tent = 4.0 * (0.5 - np.abs(xs - 0.5))

    ax1.fill_between(xs, 0, v_tent, color=ORANGE, alpha=0.14, lw=0)
    ax1.fill_between(xs, 0, v_unif, color=BLUE, alpha=0.14, lw=0)
    ax1.plot(xs, v_unif, color=BLUE, lw=1.7, label=r"uniform $V_{\mathrm{unif}}(x) = 1$")
    ax1.plot(xs, v_tent, color=ORANGE, lw=1.7, ls="--", label=r"tent $V_{\mathrm{tent}}(x) = 2(1 - |2x - 1|)$")
    ax1.set(xlim=(0, 1), ylim=(0, 2.75), xlabel=r"position $x$", ylabel=r"potential $V(x)$")
    ax1.legend(loc="upper right", fontsize=7.4)
    ax1.set_title(r"Unit-mass potentials ($\alpha=\beta=M=1$)", fontsize=9.5)

    g_unif = np.full_like(xs, 0.5)
    g_tent = fem_greens_diag(v_tent, 1.0, 1.0)
    idx_max = int(np.argmax(g_tent[:200]))
    x_pk, g_pk = xs[idx_max], g_tent[idx_max]

    ax2.plot(xs, g_unif, color=BLUE, lw=1.7, label=r"$G_{\mathrm{unif}}(x, x) \equiv 1/2$")
    ax2.plot(xs, g_tent, color=ORANGE, lw=1.7, label=r"$G_{\mathrm{tent}}(x, x)$")
    ax2.plot([x_pk, 1.0 - x_pk], [g_pk, g_pk], "o", ms=4.2, color=ORANGE, zorder=5)
    ax2.annotate(r"$S(V_{\mathrm{tent}}) \approx 0.50924$", (x_pk, g_pk), (0.14, 0.514), fontsize=8.0,
                 color="#9A3F00", arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.8, "shrinkA": 0, "shrinkB": 0})
    ax2.annotate(r"$G_{\mathrm{tent}}(1/2, 1/2) \approx 0.47594$", (0.5, g_tent[200]), (0.27, 0.466), fontsize=8.0,
                 color="#9A3F00", arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.8, "shrinkA": 0, "shrinkB": 0})
    ax2.set(xlim=(0, 1), ylim=(0.461, 0.525), xlabel=r"position $x$", ylabel=r"Green's diagonal $G(x, x)$")
    ax2.legend(loc="upper right", fontsize=7.6)
    ax2.set_title("Concave tent increases $S$", fontsize=9.5)

    fig.tight_layout(w_pad=2.0)
    save(fig, "fig3_tent_counterexample")


if __name__ == "__main__":
    fig1_extremals()
    fig2_bifurcation()
    fig3_tent_counterexample()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))
