---
title: "Where should you brace an elastic string? Minimax extremals for the Robin Sobolev constant"
description: "A plain-language introduction to the paper: given a fixed budget of elastic support along a spring-held rod, concentrating all support at the stiffer end creates the largest possible squared deflection per unit quadratic energy, while minimization concentrates at a soft end for small budgets or forms a flat uniform core with endpoint springs above threshold."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \usepackage{placeins}
  - \floatplacement{figure}{H}
header_title: "Where should you brace an elastic string?"
---

**Abstract.** Picture a taut string of unit length whose two ends are held by springs rather than clamped flat. You are given a fixed total amount of elastic backing $M$ to distribute along the string. Where should you put it to make the worst-case squared deflection per unit of quadratic energy as large as possible, or as small as possible? The research paper solves both problems completely for every choice of end springs $\alpha, \beta > 0$ and budget $M \ge 0$. Concentrating the entire budget at the stiffer end maximizes peak flexibility by leaving the weaker end unguarded. For minimization, a small budget on a very soft end concentrates at that softer end first, while above an explicit threshold the backing flattens the string's response across a core plateau at a uniform density, spilling over into end springs at still larger budgets. Along the way, a central spike splits the worst-case peak into twin shoulders that snap to the ends only when the end springs are weak, and at $\alpha = \beta = M = 1$ a nonconstant concave tent turns out to be strictly worse at bracing the string than a flat uniform backing.

**Keywords.** Sobolev inequality; Robin boundary condition; Green's function; minimax optimization; elastic string.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822549](https://doi.org/10.5281/zenodo.25822549). This text is licensed under CC BY 4.0.*

Imagine a flexible string stretched from $x = 0$ to $x = 1$. Instead of nailing the two ends down, attach each end to a spring of stiffness $\alpha$ on the left and $\beta$ on the right. Now press down on the string at some point $x$. How far does it sag for a given amount of tension and spring energy? In mathematical physics, the largest squared deflection you can get per unit of quadratic energy is the sharp Sobolev constant $S(V; \alpha, \beta)$, which equals the tallest point along the diagonal of the string's Green's function, $G_V(x, x)$. This introduction accompanies the research paper *Sharp Minimax Extremals, Uniform-Core Rigidity, and Central-Spike Bifurcation for the Robin Budget Sobolev Constant*.

# Two opposite goals with the same budget {#sec.goals}

Suppose you are handed a total amount $M$ of extra elastic backing $V(x) \ge 0$ with $\int_0^1 V(x)\,dx = M$. If you want the string to be as stiff as possible everywhere, you want to *minimize* $S$. If you want the largest possible localized squared deflection per unit quadratic energy somewhere along the string, you want to *maximize* $S$.

You might guess that putting all your backing in the middle maximizes the stiffness, or that putting it at the weaker end maximizes the deflection. Both guesses are backwards.

# Making the string as soft as possible {#sec.soft}

To maximize $S$, look at the worst-case Green's function column $G(x, \cdot)$ achieving the peak $G(x, x)$. That response profile is strictly positive, rises steadily from $0$ to its peak at $x$, and falls steadily from $x$ to $1$, so its smallest height always occurs at $0$ or $1$. Because the backing $V$ penalizes $u(x)^2$ in the energy, the best way to waste the budget $M$ is to dump all of it at one of the two ends, where the maximizing column moves the least.

Even better, if the two end springs are unequal ($\alpha < \beta$) and $M > 0$, dumping the entire budget $M$ onto the *already stiffer* end $\beta$ keeps the weaker end $\alpha$ completely unprotected. That single asymmetry creates a strictly larger maximum $S$ than reinforcing the weaker end (when $\alpha = \beta$ and $M > 0$, both endpoints tie). No ordinary function $V \in L^1_+$ can quite achieve this limit for $M > 0$, because it comes from concentrating all mass at a point, though narrow boundary spikes come arbitrarily close.

# Flattening the response to brace the string {#sec.brace}

Minimizing $S$ behaves quite differently. Because $S$ is the maximum of $G(x, x)$ over all positions $x$, moving mass at a single point need not help. Ordering the endpoints so $\alpha \le \beta$ and setting $c = \beta / (1 + \beta)$, two distinct regimes appear:

- **Small budget ($\alpha + M \le c$).** When $\alpha < c$, the left end is so soft that even an arbitrarily small positive budget goes entirely into a point spring $M\delta_0$ at $x = 0$, giving minimum $S = 1 / (\alpha + M + c)$ with no plateau.
- **Larger budget ($\alpha + M > c$).** Averaging the response over active peak locations shows that the unique minimizer levels the Green's diagonal across a core interval $I = [l, 1 - r]$ at constant height $1/(2k)$ with uniform backing $V = k^2$ (collapsing to a singleton at $M = 0$). Here $k > 0$ is fixed by the mass-balance equation $M = k^2(1 - l - r) + (k - \alpha)_+ + (k - \beta)_+$, where $l = (1/k - 1/\alpha)_+$ and $r = (1/k - 1/\beta)_+$ are the left and right gap widths (with $z_+ := \max(0, z)$ denoting the positive part). As $M$ grows, the core plateau widens while its height $1/(2k)$ falls; once $k > \alpha$ or $k > \beta$, the excess mass spills into point springs $(k - \alpha)_+$ at $x = 0$ and $(k - \beta)_+$ at $x = 1$.

At $M = 0$ the zero potential is trivially optimal; for $M > 0$, an ordinary function $V \in L^1_+$ attains the minimum if and only if the parameters lie in the core regime ($\alpha + M > c$) and $k \le \alpha$, so no point springs are needed at the ends. Figure \ref{fig:intro-extremals} illustrates the four resulting diagonal profiles alongside the full phase diagram in $(\alpha, M)$.

![Green's diagonal profiles of the minimizing structures across all four sub-regimes (left) and the corresponding phase diagram in $(\alpha, M)$ at fixed $\beta = 2$ (right).\label{fig:intro-extremals}](../figures/fig1_extremals.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side panels: the left plots four Green's diagonal curves on [0, 1] illustrating the boundary-atom, pure-core, single-atom, and double-atom regimes; the right maps those four phases in the (alpha, M) plane for beta = 2.
-->

As Figure \ref{fig:intro-extremals} confirms, the flat plateau of the Green's diagonal widens to cover the entire unit interval $[0, 1]$ once the budget reaches the double-atom threshold $k \ge \beta$, while any uncovered gap near an endpoint slopes smoothly downward toward that end.

# Why a central post splits the peak and a tent fails {#sec.tent}

What happens if you instead place all your budget as a single post $M\delta_{1/2}$ ($M > 0$) right in the middle of a symmetric string ($\alpha = \beta = a$)? A finite central spring still permits a positive midpoint deflection $1/(M + 2c_0)$ with $c_0 = 2a/(2+a)$, but it creates a sharp V-shaped dip at $x = 1/2$ and splits the softest point into two symmetric peaks on either side. When the end springs are weak ($a < 2$), increasing the central post mass pushes those twin peaks all the way to the ends at the exact threshold $M_c(a) = 4a^2 / (4 - a^2)$. When the end springs are strong ($a \ge 2$), the twin peaks never reach the ends for any finite budget.

One might also wonder whether a nonconstant symmetric concave backing, rising smoothly to a peak in the middle like a tent $V_{\mathrm{tent}}(x) = 2(1 - |2x - 1|)$, could beat the flat uniform backing at $\alpha = \beta = M = 1$. Concave densities do help in certain vibration problems [Hed21], but here the tent under-braces the ends: while it lowers the midpoint response from $0.500$ to approximately $0.47594$, it lets the shoulders near $x = 0.019$ and $x = 0.981$ reach approximately $0.50924 > 1/2$ (Figure \ref{fig:intro-tent}).

![Comparison at $\alpha = \beta = M = 1$ between the uniform backing $V_{\mathrm{unif}} = 1$ and the symmetric concave tent $V_{\mathrm{tent}}$ (left), showing that the tent drops the center response while raising the peak response near the ends above $1/2$ (right).\label{fig:intro-tent}](../figures/fig3_tent_counterexample.png){width=96%}

<!-- audio-description
Figure 2 has two panels comparing the flat uniform potential V = 1 and the triangle tent potential V_tent of unit mass at alpha = beta = 1, showing G_tent dipping to about 0.47594 at the center and peaking at about 0.50924 near both endpoints above the flat uniform level 0.500.
-->

The contrast in Figure \ref{fig:intro-tent} underlines the same physical principle as the minimax theorem: under a fixed budget, bracing the string evenly across its core beats piling extra stiffness in the middle.

# Concluding remarks {#sec.concluding}

Under a fixed total backing budget, the two extremes of the Robin Sobolev constant are governed by opposite geometric mechanisms: a single boundary atom maximizes the constant by sparing the weaker end (with both endpoints tied when $\alpha = \beta$ and $M > 0$), while minimization either concentrates at the softer end for small budgets on a very soft end ($\alpha + M \le c$ when $\alpha \le \beta$) or levels the Green's diagonal on a uniform core interval supplemented by endpoint atoms above threshold. Higher-dimensional domains, sign-changing potentials, and $L^p$ ($p \neq 2$) trace constants lie outside the scope of this work.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to K. Watanabe, Y. Kametaka, A. Nagai, K. Takemura, and H. Yamagishi, whose Green's function method for one-dimensional Sobolev constants in *Journal of Mathematical Analysis and Applications* is the starting point of the reproducing-kernel formulation on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Sharp Minimax Extremals, Uniform-Core Rigidity, and Central-Spike Bifurcation for the Robin Budget Sobolev Constant*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, the proofs, the Lean 4 project, the C99 certifier, and the verification scripts.

# References {#sec.refs .unnumbered}

- **[ACF20]** C. L. Aldana, J.-B. Caillau, P. Freitas, *Maximal determinants of Schrödinger operators on bounded intervals*, J. Éc. polytech. Math. **7** (2020), 803-829, doi:10.5802/jep.128, arXiv:1909.05786.
- **[Hed21]** J. Hedhly, *Eigenvalue ratios for vibrating string equations with concave densities*, arXiv:2111.07719 (2021).
- **[Tal76]** G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. (4) **110** (1976), 353-372, doi:10.1007/BF02418013.
- **[WKNTY08]** K. Watanabe, Y. Kametaka, A. Nagai, K. Takemura, H. Yamagishi, *The best constant of Sobolev inequality on a bounded interval*, J. Math. Anal. Appl. **340** (2008), no. 1, 699-706, doi:10.1016/j.jmaa.2007.08.054.
