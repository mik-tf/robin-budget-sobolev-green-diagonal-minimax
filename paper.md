---
title: "Sharp Minimax Extremals, Uniform-Core Rigidity, and Central-Spike Bifurcation for the Robin Budget Sobolev Constant"
description: "Exact minimax extremals for the 1D Robin Sobolev constant and Green's diagonal maximum under mass budget M: boundary atoms maximize, while minimization puts mass at a soft end for small budgets or forms a uniform core with endpoint atoms above threshold; a central spike hits the ends for a < 2 and a tent raises the constant."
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
header_title: "Robin budget Sobolev minimax"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Given Robin parameters $\alpha, \beta > 0$ and a total mass budget $M \ge 0$, we determine the exact supremum and infimum of the sharp one-dimensional Robin Sobolev constant $S(V; \alpha, \beta) = \sup_{u \neq 0} \|u\|_\infty^2 / \big(\int_0^1 (u'^2 + V u^2)\,dx + \alpha u(0)^2 + \beta u(1)^2\big) = \max_{x \in [0,1]} G_V(x,x)$ over all $V \in L^1_+(0,1)$ with $\int_0^1 V = M$, together with the extremals in the weak-$*$ closure of nonnegative Borel measures. At $M = 0$, the zero measure is the unique feasible measure for both problems. For $M > 0$, the supremum equals $\max\{F(\alpha+M, \beta), F(\alpha, \beta+M)\}$, realized uniquely by $M\delta_1$ or $M\delta_0$ when $\alpha \neq \beta$, and by $\{M\delta_0, M\delta_1\}$ when $\alpha = \beta$. For the infimum, assuming $\alpha \le \beta$ and setting $c = \beta / (1 + \beta)$, if $\alpha + M \le c$ the unique measure minimizer is $M\delta_0$ with $\inf S = 1 / (\alpha + M + c)$; if $\alpha + M > c$, then $\inf S = 1 / (2k)$ is uniquely realized by uniform density $k^2$ on a core interval $I = [l, 1 - r]$ plus endpoint atoms $(k - \alpha)_+ \delta_0 + (k - \beta)_+ \delta_1$, attained in $L^1_+$ if and only if $k \le \alpha$. For symmetric $\alpha = \beta = a$ and $M\delta_{1/2}$ with $M > 0$, $x = 1/2$ is a cusp local minimum with twin peaks reaching $\{0, 1\}$ at $M_c(a) = 4a^2/(4 - a^2)$ for $a < 2$ and remaining strictly interior for $a \ge 2$. At $\alpha = \beta = M = 1$, a nonconstant concave tent gives $G(0,0) > 0.509 > 1/2$. Algebraic, variational, and rational parts are checked in Lean 4 and zero-libm C99.

**Keywords.** Robin Sobolev constant, Green's function diagonal, potential optimization, uniform-core rigidity, measure relaxation, peak bifurcation.

**MSC 2020.** 34B27 (primary); 49R05, 35A23, 34L15 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822549](https://doi.org/10.5281/zenodo.25822549). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Problem formulation and Green's identity {#sec.setup}

Throughout this paper we work in the real Sobolev space $H^1(0,1) := H^1((0,1); \mathbb{R})$, whose elements admit a unique continuous representative on $[0,1]$. For Robin boundary parameters $\alpha, \beta > 0$ and a nonnegative finite Borel measure $\mu \in \mathcal{M}_+([0,1])$ of total mass $\mu([0,1]) = M \ge 0$, define the quadratic form on $H^1(0,1)$ by
$$Q_{\mu;\alpha,\beta}(u) := \int_0^1 u'(x)^2\,dx + \int_{[0,1]} u(x)^2\,d\mu(x) + \alpha\,u(0)^2 + \beta\,u(1)^2. \tag{1}$$
Because $\alpha, \beta > 0$, the quantity $Q_{\mu;\alpha,\beta}(u)^{1/2}$ is an equivalent norm on $H^1(0,1)$, and the continuous embedding $H^1(0,1) \hookrightarrow C([0,1])$ makes the best Robin Sobolev constant finite and strictly positive:
$$S(\mu; \alpha, \beta) := \sup_{u \in H^1(0,1) \setminus \{0\}} \frac{\|u\|_\infty^2}{Q_{\mu;\alpha,\beta}(u)} = \max_{x \in [0,1]} G_\mu(x, x), \tag{2}$$
where $G_\mu(x, y)$ is the symmetric Green's function of the Sturm-Liouville operator $-d^2/dx^2 + \mu$ on $[0,1]$ with Robin boundary conditions (any endpoint mass $\mu(\{0\})$ or $\mu(\{1\})$ adds directly to $\alpha$ or $\beta$, as made explicit in (14)-(16)). When $d\mu = V\,dx$ for a nonnegative potential $V \in L^1_+(0,1)$ with $\int_0^1 V(x)\,dx = M$, we write $S(V; \alpha, \beta)$ and $Q_{V;\alpha,\beta}$.

Sharp constants of one-dimensional Sobolev inequalities and their representation as Green's function diagonal maxima have been studied in the constant-coefficient and periodic settings by Watanabe, Kametaka, Nagai, Takemura, and Yamagishi [WKNTY08] and Yamagishi and Kametaka [YK23], alongside the whole-space sharp Sobolev rearrangement and weighted one-dimensional reduction of Talenti [Tal76]. In spectral optimization under an $L^1$ potential budget, Aldana, Caillau, and Freitas [ACF20, Theorem A] found that maximizing the regularized determinant of Dirichlet Schrödinger operators yields a constant central pulse flanked by free gaps (in the formal Dirichlet limit $\alpha, \beta \to \infty$ of our minimization problem, $M = k^2 - 2k$ and $k = 1 + \sqrt{1+M}$ reproduce the same gap length $1/k$, though the determinant objective differs from our pointwise Sobolev constant and does not capture finite Robin boundary budgets or endpoint atoms). Here we solve the pointwise-norm minimax problem with positive Robin boundary stiffnesses $\alpha, \beta > 0$: given a fixed mass budget $M \ge 0$, what are
$$\sup_{\substack{V \in L^1_+(0,1) \\ \int_0^1 V = M}} S(V; \alpha, \beta) \qquad\text{and}\qquad \inf_{\substack{V \in L^1_+(0,1) \\ \int_0^1 V = M}} S(V; \alpha, \beta), \tag{3}$$
and what are their exact measure extremals, uniqueness rigidity, and $L^1_+$ attainment thresholds?

## Main results {#sec.results}

For any positive boundary stiffnesses $a, b > 0$, the free problem ($\mu = 0$) has Green's diagonal
$$g_0(x; a, b) := \frac{(x + 1/a)(1 - x + 1/b)}{1 + 1/a + 1/b}, \qquad x \in [0, 1]. \tag{4}$$
Its maximum on $[0, 1]$ is given by the clipped-vertex formula
$$F(a, b) := \max_{x \in [0, 1]} g_0(x; a, b) = g_0\big(x_*(a, b); a, b\big), \qquad x_*(a, b) := \mathrm{clip}_{[0, 1]}\!\left(\frac{1 + 1/b - 1/a}{2}\right), \tag{5}$$
where $\mathrm{clip}_{[0, 1]}(t) := \max(0, \min(1, t))$.

```{=latex}
\begin{theorem}[Exact supremum over a fixed mass budget]\label{thm:supremum}
```

Let $\alpha, \beta > 0$ and $M \ge 0$. Let $\mathcal{M}_+(M) := \{\mu \in \mathcal{M}_+([0,1]) : \mu([0,1]) = M\}$. Then
$$\sup_{\substack{V \in L^1_+(0,1) \\ \int_0^1 V = M}} S(V; \alpha, \beta) = \max_{\mu \in \mathcal{M}_+(M)} S(\mu; \alpha, \beta) = \max\big\{ F(\alpha + M, \beta),\; F(\alpha, \beta + M) \big\}. \tag{6}$$
If $M = 0$, the zero measure is the unique maximizer. If $M > 0$ and $\alpha < \beta$, then $F(\alpha, \beta + M) > F(\alpha + M, \beta)$ and $\mu = M\delta_1$ is the unique maximizer in $\mathcal{M}_+(M)$ (symmetrically, $\mu = M\delta_0$ if $\alpha > \beta$, and $\{M\delta_0, M\delta_1\}$ are the exact two maximizers if $\alpha = \beta$, with no split mass between $\{0, 1\}$). For $M > 0$, the supremum is unattained in $L^1_+(0,1)$ and is approached arbitrarily closely by $L^1_+$ boundary spikes.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.supremum
label: PROVED
-->

In words, maximizing the Sobolev constant over a nonnegative potential budget requires placing the entire mass at the stiffer endpoint so that the weaker endpoint remains unreinforced. The dual minimization problem behaves completely differently: minimizing $S$ attempts to flatten the Green's diagonal across a core interval while matching the endpoint stiffnesses.

```{=latex}
\begin{theorem}[Exact infimum, uniform-core optimizer, and uniqueness rigidity]\label{thm:infimum}
```

Let $\alpha, \beta > 0$ and $M \ge 0$. By reflection $x \mapsto 1 - x$, assume without loss of generality that $0 < a := \alpha \le b := \beta$, and set $c := b / (1 + b) \in (0, 1)$.

1. **(Boundary-atom regime, $a + M \le c$).** The unique minimizer in $\mathcal{M}_+(M)$ is $\mu_0 = M\delta_0$, with
   $$\inf_{\substack{V \in L^1_+(0,1) \\ \int_0^1 V = M}} S(V; a, b) = \min_{\mu \in \mathcal{M}_+(M)} S(\mu; a, b) = \frac{1}{a + M + c}. \tag{7}$$
   If $M > 0$, this infimum is unattained in $L^1_+(0,1)$ and is approached by boundary spikes near $0$.
2. **(Uniform-core regime, $a + M > c$).** There exists a unique $k > 0$ satisfying $d(k) := 1 - l(k) - r(k) \ge 0$, where $l(k) := (1/k - 1/a)_+$ and $r(k) := (1/k - 1/b)_+$, such that
   $$M = k^2\,d(k) + (k - a)_+ + (k - b)_+. \tag{8}$$
   The exact infimum is
   $$\inf_{\substack{V \in L^1_+(0,1) \\ \int_0^1 V = M}} S(V; a, b) = \min_{\mu \in \mathcal{M}_+(M)} S(\mu; a, b) = \frac{1}{2k}, \tag{9}$$
   and the unique minimizer in $\mathcal{M}_+(M)$ is
   $$\mu_0 = k^2\,\mathbf{1}_I(x)\,dx + (k - a)_+\,\delta_0 + (k - b)_+\,\delta_1, \qquad I := [l(k), 1 - r(k)]. \tag{10}$$
   On $I \times I$, the optimizer's Green's function is $G_{\mu_0}(x, y) = e^{-k|x - y|}/(2k)$, giving constant diagonal $G_{\mu_0}(x, x) = 1/(2k)$ on $I$; on any nonempty left gap $[0, l(k))$ the diagonal is strictly increasing and concave quadratic, and on any nonempty right gap $(1 - r(k), 1]$ it is strictly decreasing and concave quadratic. Under the ordering $a = \min\{\alpha, \beta\} \le b = \max\{\alpha, \beta\}$, for $M > 0$ the infimum is attained in $L^1_+(0,1)$ if and only if $k \le \min\{\alpha, \beta\}$ (equivalently $M \le a^2(1 + 1/b - 1/a)$ when $a \ge c$).

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.infimum
label: PROVED
-->

Figure \ref{fig:extremals} displays the minimizer Green's diagonals and the resulting four-region phase diagram in the $(\alpha, M)$-plane across the boundary-atom regime and the three sub-regimes of the uniform-core solution ($k \le a$, $a < k \le b$, and $k > b$).

![Green's diagonal profiles of the Theorem \ref{thm:infimum} minimizers across all four sub-regimes (left) and the resulting phase diagram in $(\alpha, M)$ at fixed $\beta = 2$ (right), showing the boundary-atom phase $M\delta_0$, the $L^1$-attained core phase ($k \le \alpha$), the single-atom phase ($\alpha < k \le \beta$), and the double-atom phase ($k > \beta$).\label{fig:extremals}](figures/fig1_extremals.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side panels. Left panel: four curves of G_{mu_0}(x, x) versus position x in [0, 1]. The orange curve (1/4, 2, 1/4) decreases smoothly from 6/7 (about 0.857) at x = 0 to 3/7 (about 0.429) at x = 1; the blue curve (1, 1, 1) is constant at 0.500; the dashed green curve (1, 4, 4) is constant at 0.250 on [0, 3/4] and decreases quadratically to 3/16 = 0.1875 at x = 1; the dash-dot purple curve (1, 1, 6) is constant at 0.250 on [0, 1]. Right panel: phase diagram of mass budget M in [0, 8] against Robin parameter alpha in [0.02, 2.0] at beta = 2, divided by three boundary curves into four shaded regions: bottom-left orange region M delta_0 for alpha + M <= 2/3; bottom-right green region L^1 attained (k <= alpha); middle blue region core + delta_0 (alpha < k <= beta); upper purple region core + delta_0 + delta_1 (k > beta).
-->

To contrast the boundary maximizers of Theorem \ref{thm:supremum} and the uniform-core minimizer of Theorem \ref{thm:infimum}, we next analyze a symmetric central Dirac spike $M\delta_{1/2}$ as well as a symmetric nonconstant concave tent profile, whose concavity might superficially suggest superiority in spectral problems (compare Hedhly [Hed21] for concave vibrating strings).

```{=latex}
\begin{theorem}[Central-spike bifurcation and concave tent counterexample]\label{thm:bifurcation}
```

Let $\alpha = \beta = a > 0$ and $M > 0$.

1. For the symmetric central Dirac spike $\mu = M\delta_{1/2}$, the Green's diagonal $G_\mu(x, x)$ has a cusp local minimum at $x = 1/2$ for every $M > 0$, and attains its global maximum at the symmetric pair $x_{\mathrm{spk}}(a, M)$ and $1 - x_{\mathrm{spk}}(a, M)$, where
   $$x_{\mathrm{spk}}(a, M) = \max\!\left\{0,\; \frac{1}{4} - \frac{1}{2a} + \frac{1}{2\big(M + \frac{2a}{2 + a}\big)}\right\}. \tag{11}$$
   When $a < 2$, the peaks reach the endpoints $\{0, 1\}$ at the finite threshold
   $$M_c(a) = \frac{4a^2}{4 - a^2}, \tag{12}$$
   so $x_{\mathrm{spk}}(a, M) = 0$ for all $M \ge M_c(a)$. When $a \ge 2$, the peaks remain strictly interior in $(0, 1/2) \cup (1/2, 1)$ for every $M > 0$ and satisfy $x_{\mathrm{spk}}(a, M) \to 1/4 - 1/(2a)$ as $M \to \infty$.
2. Nonconstant concave potentials need not minimize $S$: at $a = 1$ and $M = 1$, the uniform potential $V_{\mathrm{unif}} \equiv 1$ attains the unique global minimum $S(V_{\mathrm{unif}}; 1, 1) = 1/2$, whereas the symmetric concave tent $V_{\mathrm{tent}}(x) = 2(1 - |2x - 1|)$ of equal mass $\int_0^1 V_{\mathrm{tent}} = 1$ has exactly two symmetric interior global peaks $\{x_{\mathrm{tent}}, 1 - x_{\mathrm{tent}}\}$ with $x_{\mathrm{tent}} \in (0, 1/2)$ and satisfies $S(V_{\mathrm{tent}}; 1, 1) > G_{V_{\mathrm{tent}}}(0,0) > 509/1000 > 1/2$ (and $G_{V_{\mathrm{tent}}}(1/2, 1/2) < 1/2$).

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.bifurcation
label: PROVED
-->

In Section \ref{sec.relaxation}, we establish weak-$*$ continuity of $S(\mu; \alpha, \beta)$ on $\mathcal{M}_+(M)$, density of $L^1_+$ potentials, and the Green's representation formula. Section \ref{sec.supremum} proves Theorem \ref{thm:supremum}. Section \ref{sec.infimum} develops the averaged Green-column duality argument and uniqueness rigidity proving Theorem \ref{thm:infimum}. Section \ref{sec.bifurcation} proves Theorem \ref{thm:bifurcation} by direct Wronskian propagation, rational Taylor enclosures, and a differential-inequality shape proof. Section \ref{sec.checks} summarizes the Lean 4 formalization, zero-libm C99 rational certifier, and 50-digit numerical checks.

# Measure relaxation and Green's representation {#sec.relaxation}

We first verify that relaxing $V \in L^1_+(0,1)$ with $\int_0^1 V = M$ to $\mathcal{M}_+(M)$ preserves both the supremum and the infimum and admits a Green's function characterization.

```{=latex}
\begin{lemma}[Weak-$*$ continuity and $L^1_+$ approximation]\label{lem:relaxation}
```

Let $\alpha, \beta > 0$ and $M \ge 0$.
1. The functional $\mu \mapsto S(\mu; \alpha, \beta)$ is continuous on $\mathcal{M}_+(M)$ with respect to the weak-$*$ topology on $C([0,1])^*$. In particular, $\mathcal{M}_+(M)$ is compact and $S(\cdot; \alpha, \beta)$ attains both its maximum and its minimum on $\mathcal{M}_+(M)$.
2. For every $\mu \in \mathcal{M}_+(M)$ there exists a sequence $V_n \in L^1_+(0,1)$ with $\int_0^1 V_n(x)\,dx = M$ converging weak-$*$ to $\mu$, so $\sup_{V \in L^1_+, \int V = M} S(V) = \max_{\mathcal{M}_+(M)} S$ and $\inf_{V \in L^1_+, \int V = M} S(V) = \min_{\mathcal{M}_+(M)} S$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.relaxation
label: PROVED
-->

*Proof of Lemma \ref{lem:relaxation}.* By the fundamental theorem of calculus and Cauchy-Schwarz, for every $u \in H^1(0,1)$ and $x, y \in [0,1]$,
$$|u(x) - u(y)| \le |x - y|^{1/2} \|u'\|_{L^2(0,1)}, \qquad \|u\|_\infty \le \left(1 + \frac{1}{\sqrt{\alpha}}\right) \left(\|u'\|_{L^2}^2 + \alpha u(0)^2\right)^{1/2}. \tag{13}$$
Thus the unit sphere $B_0 := \{u \in H^1(0,1) : Q_{0;\alpha,\beta}(u) = 1\}$ is equicontinuous and uniformly bounded in $C([0,1])$, so $\{u^2 : u \in B_0\}$ is relatively compact in $C([0,1])$ by the Arzelà-Ascoli theorem [Bre11]. By homogeneity, $S(\mu; \alpha, \beta) = \sup_{u \in B_0} \|u\|_\infty^2 / Q_{\mu;\alpha,\beta}(u)$, and for $u \in B_0$ we have $Q_{\mu;\alpha,\beta}(u) \ge Q_{0;\alpha,\beta}(u) = 1$ and $\|u\|_\infty^2 \le (1 + 1/\sqrt{\alpha})^2$. If $\mu_n \overset{*}{\rightharpoonup} \mu$ in $\mathcal{M}_+(M)$, then $\sup_{u \in B_0} |\int_{[0,1]} u^2\,d(\mu_n - \mu)| \to 0$ (as weak-$*$ convergence on a uniformly bounded subset of $C([0,1])$ is uniform on precompact sets), whence $|S(\mu_n; \alpha, \beta) - S(\mu; \alpha, \beta)| \le (1 + 1/\sqrt{\alpha})^2 \sup_{u \in B_0} |\int_{[0,1]} u^2\,d(\mu_n - \mu)| \to 0$. Because $\mathcal{M}_+(M)$ is weak-$*$ closed and norm-bounded in $C([0,1])^*$, it is weak-$*$ compact by the Banach-Alaoglu theorem, proving (1).

For (2), partition $[0,1]$ into $n$ disjoint Borel cells $J_{n,1} = [0, 1/n]$ and $J_{n,j} = ((j-1)/n, j/n]$ for $2 \le j \le n$, and set $V_n(x) := \sum_{j=1}^n n\,\mu(J_{n,j})\,\mathbf{1}_{J_{n,j}}(x) \in L^1_+(0,1)$. Then $\int_0^1 V_n(x)\,dx = \sum_{j=1}^n \mu(J_{n,j}) = M$, and for every $f \in C([0,1])$ with modulus of continuity $\omega_f$,
$$\left|\int_0^1 f(x) V_n(x)\,dx - \int_{[0,1]} f(x)\,d\mu(x)\right| \le \sum_{j=1}^n \sup_{x,y \in J_{n,j}} |f(x) - f(y)|\,\mu(J_{n,j}) \le M\,\omega_f(1/n) \to 0.$$
This applies for all $M \ge 0$, including singular continuous measures and endpoint atoms, establishing (2). $\square$

Next, for any $\mu \in \mathcal{M}_+(M)$, the bilinear form $B_{\mu;\alpha,\beta}(u, v) := \int_0^1 u'v'\,dx + \int_{[0,1]} uv\,d\mu + \alpha u(0)v(0) + \beta u(1)v(1)$ defines an inner product on $H^1(0,1)$ equivalent to the standard $H^1$ inner product. By the Riesz representation theorem, for each $x \in [0,1]$ there is a unique function $y \mapsto G_\mu(x, y) \in H^1(0,1)$ satisfying the reproducing equation
$$B_{\mu;\alpha,\beta}\big(G_\mu(x, \cdot), u\big) = u(x) \qquad \text{for all } u \in H^1(0,1). \tag{14}$$
Because $\|u(\cdot) - u(\cdot')\|_{L^\infty}$ is controlled by (13), the evaluation functionals $u \mapsto u(x)$ vary continuously in the dual norm of $H^1(0,1)$, so $x \mapsto G_\mu(x, \cdot)$ is continuous into $H^1(0,1)$ and $x \mapsto G_\mu(x, x)$ is continuous on $[0,1]$. Choosing $u = G_\mu(y, \cdot)$ shows symmetry $G_\mu(x, y) = G_\mu(y, x)$, and Cauchy-Schwarz gives
$$u(x)^2 = B_{\mu;\alpha,\beta}\big(G_\mu(x, \cdot), u\big)^2 \le G_\mu(x, x)\,Q_{\mu;\alpha,\beta}(u), \tag{15}$$
with equality at the nonzero vector $u = G_\mu(x, \cdot)$ (since $G_\mu(x, x) = Q_{\mu;\alpha,\beta}(G_\mu(x, \cdot)) > 0$). Taking the supremum over $x \in [0,1]$ and $u \neq 0$ establishes (2).

To obtain the Wronskian representation for an arbitrary $\mu \in \mathcal{M}_+(M)$, set $f(t) := 1 + (\alpha + \mu(\{0\}))t$ and define the Volterra operator $(K u)(t) := \int_{(0, t)} (t - s)\,u(s)\,d\mu(s)$ on $C([0,1])$, so that $\phi_\mu = f + K\phi_\mu$. Because $0 < t - s < 1$ on $(0, t)$ and the $n!$ strict orderings $0 < s_n < \dots < s_1 < t$ are disjoint in $(0, t)^n$ (while ties carry zero kernel factor), integrating against the product measure yields $\|K^n u\|_\infty \le \|u\|_\infty M^n / n!$. Hence the Neumann series $\phi_\mu = \sum_{n=0}^\infty K^n f$ converges uniformly in $C([0, 1])$, and applying the same bound to $h = K^n h$ gives uniqueness. Moreover, $\phi_\mu$ is absolutely continuous away from interior atoms of $\mu$ with right derivative $\phi_\mu'(t^+) = \alpha + \mu(\{0\}) + \int_{(0, t]} \phi_\mu(s)\,d\mu(s)$ for $0 \le t < 1$, satisfying $d\phi_\mu' = \phi_\mu\,d\mu$ as a Borel measure on the open interval $(0, 1)$ and $\phi_\mu'(0^+) = \alpha + \mu(\{0\}) > 0$. Symmetrically, $\psi_\mu$ satisfies $d\psi_\mu' = \psi_\mu\,d\mu$ on $(0, 1)$ with $\psi_\mu(1) = 1$ and $\psi_\mu'(1^-) = -(\beta + \mu(\{1\}))$. By the BV product rule on $(0, 1)$, the measure terms cancel in $d(\phi_\mu'\psi_\mu - \phi_\mu\psi_\mu')$, so the Wronskian $W_\mu := \phi_\mu'(x^+)\psi_\mu(x) - \phi_\mu(x)\psi_\mu'(x^+)$ for $x \in [0, 1)$ (equivalently the left-trace form $\phi_\mu'(x^-)\psi_\mu(x) - \phi_\mu(x)\psi_\mu'(x^-)$ for $x \in (0, 1]$, using the left trace at $x = 1$) is constant and strictly positive on $[0, 1]$. Setting
$$G_\mu(x, y) = \frac{\phi_\mu(\min(x,y))\,\psi_\mu(\max(x,y))}{W_\mu}, \tag{16}$$
direct substitution gives $g'(x^+) - g'(x^-) = \mu(\{x\})g(x) - 1$ for $x \in (0,1)$, together with the endpoint source relations $(\alpha + \mu(\{0\}))g(0) - g'(0^+) = \mathbf{1}_{\{x=0\}}$ and $g'(1^-) + (\beta + \mu(\{1\}))g(1) = \mathbf{1}_{\{x=1\}}$ for $g = G_\mu(x, \cdot)$ (homogeneous Robin conditions apply at an endpoint whenever the pole $x$ is not at that endpoint). Integration by parts then verifies (14). In particular, $G_\mu(x, y) > 0$ everywhere on $[0,1]^2$, and for every fixed $x \in [0,1]$, the column $y \mapsto G_\mu(x, y)$ is strictly increasing on $[0, x]$ and strictly decreasing on $[x, 1]$, so its minimum on $[0, 1]$ is achieved at $0$ or $1$.

# Proof of Theorem 1 {#sec.supremum}

*Proof of Theorem \ref{thm:supremum}.* By Lemma \ref{lem:relaxation}, it suffices to maximize $S(\mu; \alpha, \beta)$ over $\mu \in \mathcal{M}_+(M)$. First consider the free case $\mu = 0$ with effective boundary parameters $a, b > 0$. Here $\phi_0(x) = a x + 1$, $\psi_0(x) = b(1 - x) + 1$, and $W_0 = a + b + a b = a b (1 + 1/a + 1/b)$, so (16) gives $G_0(x, x) = g_0(x; a, b)$ as in (4). Writing $D := 1 + 1/a + 1/b > 1$ and $v := (1 + 1/b - 1/a)/2$, direct expansion yields
$$g_0(x; a, b) = \frac{D^2/4 - (x - v)^2}{D}. \tag{17}$$
Since $D > 0$, maximizing $g_0(x; a, b)$ over $x \in [0,1]$ is equivalent to minimizing $(x - v)^2$ on $[0,1]$, which occurs uniquely at $x_*(a, b) = \mathrm{clip}_{[0,1]}(v)$. This proves (5) (whose upper bound is formalized as `clipped_vertex_max` in Lean 4).

If $M = 0$, $\mathcal{M}_+(0) = \{0\}$ and (6) holds trivially. Assume $M > 0$. Let $\mu \in \mathcal{M}_+(M)$ be arbitrary and let $u = G_\mu(x, \cdot)$ attain $S(\mu; \alpha, \beta) = G_\mu(x, x)$ at $x \in \arg\max_{[0,1]} G_\mu(y, y)$. Choose $y_0 \in \arg\min_{y \in [0,1]} u(y)$. Since $y \mapsto u(y)$ is strictly positive, strictly increasing on $[0, x]$, and strictly decreasing on $[x, 1]$, we have $\arg\min_{[0,1]} u \subseteq \{0, 1\}$, and $u(y) > \min\{u(0), u(1)\}$ for every $y \in (0, 1)$. Moreover,
$$S(\mu; \alpha, \beta) = \frac{\|u\|_\infty^2}{Q_{\mu;\alpha,\beta}(u)} \le \frac{\|u\|_\infty^2}{Q_{M\delta_{y_0};\alpha,\beta}(u)} \le S(M\delta_{y_0}; \alpha, \beta), \tag{18}$$
because $\int_{[0,1]} u^2\,d\mu \ge M u(y_0)^2 = \int_{[0,1]} u^2\,d(M\delta_{y_0})$. Since $S(M\delta_0; \alpha, \beta) = F(\alpha + M, \beta)$ and $S(M\delta_1; \alpha, \beta) = F(\alpha, \beta + M)$, this already proves (6).

To classify all maximizers in $\mathcal{M}_+(M)$ for $M > 0$, suppose $\mu \in \mathcal{M}_+(M)$ achieves equality in (18). Then $\int_{[0,1]} (u(y)^2 - u(y_0)^2)\,d\mu(y) = 0$. Because $u(y)^2 > u(y_0)^2$ on $(0, 1)$, we must have $\mu((0, 1)) = 0$, so $\mathrm{supp}(\mu) \subseteq \{0, 1\}$. Suppose for contradiction that both $\mu(\{0\}) > 0$ and $\mu(\{1\}) > 0$. Equality then requires $u(0) = u(1) = u(y_0)$, which by strict monotonicity of $u$ on $[0, x]$ and $[x, 1]$ forces $x \in (0, 1)$. Furthermore, since $u(0) = u(1)$ and $\mu$ is supported on $\{0, 1\}$, shifting all mass to $0$ leaves the denominator unchanged: $Q_{M\delta_0;\alpha,\beta}(u) = Q_{\mu;\alpha,\beta}(u)$. Hence $u$ attains equality in (15) for $M\delta_0$ at the interior pole $x \in (0, 1)$:
$$u(x)^2 = \|u\|_\infty^2 = S(M\delta_0; \alpha, \beta)\,Q_{M\delta_0;\alpha,\beta}(u) \ge G_{M\delta_0}(x, x)\,Q_{M\delta_0;\alpha,\beta}(u) \ge u(x)^2,$$
so by the equality case of Cauchy-Schwarz in (15), $u$ is a positive scalar multiple of $G_{M\delta_0}(x, \cdot)$. Since $x > 0$, both $u = G_\mu(x, \cdot)$ and $G_{M\delta_0}(x, \cdot)$ satisfy homogeneous left Robin conditions with effective stiffnesses $\alpha + \mu(\{0\})$ and $\alpha + M$ respectively:
$$\alpha + \mu(\{0\}) = \frac{u'(0^+)}{u(0)} = \frac{G_{M\delta_0}(x, \cdot)'(0^+)}{G_{M\delta_0}(x, 0)} = \alpha + M,$$
contradicting $\mu(\{1\}) = M - \mu(\{0\}) > 0$. Hence any maximizer in $\mathcal{M}_+(M)$ must be either $M\delta_0$ or $M\delta_1$.

When $M > 0$ and $\alpha < \beta$, we verify that $F(\alpha, \beta + M) > F(\alpha + M, \beta)$. Let $u(y) = G_{M\delta_0}(x, y)/G_{M\delta_0}(x, x)$ be a normalized maximizer for $M\delta_0$ at $x \in \arg\max_{[0,1]} G_{M\delta_0}(y, y)$, so $\|u\|_\infty = u(x) = 1$. Consider the reflected function $\hat{u}(y) = u(1 - y)$:
$$\begin{aligned}
Q_{M\delta_1;\alpha,\beta}(\hat{u}) - Q_{M\delta_0;\alpha,\beta}(u) &= \big(\alpha u(1)^2 + (\beta + M)u(0)^2\big) - \big((\alpha + M)u(0)^2 + \beta u(1)^2\big) \\
&= (\beta - \alpha)\big(u(0)^2 - u(1)^2\big).
\end{aligned} \tag{19}$$
If $u(0) < u(1)$, then $Q_{M\delta_1;\alpha,\beta}(\hat{u}) < Q_{M\delta_0;\alpha,\beta}(u)$, so $S(M\delta_1; \alpha, \beta) > S(M\delta_0; \alpha, \beta)$. If instead $u(0) \ge u(1)$, then comparing $u$ itself gives
$$Q_{M\delta_1;\alpha,\beta}(u) - Q_{M\delta_0;\alpha,\beta}(u) = M\big(u(1)^2 - u(0)^2\big) \le 0, \tag{20}$$
with strict inequality unless $u(0) = u(1)$. If $u(0) = u(1)$, then strict column monotonicity forces $x \in (0, 1)$, so $u'(0^+) = (\alpha + M)u(0) \neq \alpha u(0)$ while any maximizer for $M\delta_1$ at $x \in (0, 1)$ must satisfy the left slope condition $w'(0^+) = \alpha w(0)$; hence $u$ is not optimal for $M\delta_1$ and $S(M\delta_1; \alpha, \beta) > 1 / Q_{M\delta_1;\alpha,\beta}(u) = S(M\delta_0; \alpha, \beta)$. Thus $F(\alpha, \beta + M) > F(\alpha + M, \beta)$ whenever $\alpha < \beta$ and $M > 0$ (and by symmetry, $F(\alpha + M, \beta) > F(\alpha, \beta + M)$ when $\alpha > \beta$, whereas both $M\delta_0$ and $M\delta_1$ are maximizers when $\alpha = \beta$).

Finally, if $V \in L^1_+(0,1)$ with $\int_0^1 V = M > 0$ attained the supremum, then $V\,dx \in \mathcal{M}_+(M)$ would be a maximizer, contradicting the fact that $V\,dx$ has no atoms while every maximizer is a single Dirac mass. $\square$

# Proof of Theorem 2 {#sec.infimum}

Throughout this section we assume $0 < a := \alpha \le b := \beta$ and $c := b / (1 + b) \in (0, 1)$.

## Boundary-atom regime ($a + M \le c$) {#sec.boundary-regime}

*Proof of Theorem \ref{thm:infimum}(1).* Let $\mu_0 = M\delta_0$, which effectively shifts $a$ to $a' = a + M \le c$. Since $1/a' \ge 1/c = 1 + 1/b$, we have $(1 + 1/b - 1/a')/2 \le 0$, so $x_*(a', b) = 0$ and
$$S(M\delta_0; a, b) = F(a + M, b) = \frac{(1/a')(1 + 1/b)}{1 + 1/a' + 1/b} = \frac{1}{a + M + c}. \tag{21}$$
Now test any competitor $\mu \in \mathcal{M}_+(M)$ with the normalized free column $u_0(x) := 1 - c x$. Because $c = b/(1 + b) \in (0, 1)$, we have $0 < 1 - c \le u_0(x) \le 1 = u_0(0) = \|u_0\|_\infty$ for all $x \in [0, 1]$, and $\int_0^1 u_0'^2\,dx + b u_0(1)^2 = c^2 + b(1 - c)^2 = c$. Hence
$$Q_{\mu;a,b}(u_0) = a u_0(0)^2 + \int_{[0,1]} u_0(x)^2\,d\mu(x) + c \le a + M + c, \tag{22}$$
with equality if and only if $u_0(x) = 1$ for $\mu$-almost every $x \in [0, 1]$. Since $u_0(x) < 1$ for all $x \in (0, 1]$, equality requires $\mathrm{supp}(\mu) \subseteq \{0\}$, hence $\mu = M\delta_0$. Therefore $S(\mu; a, b) \ge u_0(0)^2 / Q_{\mu;a,b}(u_0) \ge 1 / (a + M + c)$ for every $\mu \in \mathcal{M}_+(M)$, with equality if and only if $\mu = M\delta_0$. Since $M\delta_0$ is not absolutely continuous when $M > 0$, no $L^1_+$ potential attains the infimum. $\square$

## Uniform-core regime ($a + M > c$) {#sec.core-regime}

We first verify the existence, strict monotonicity, and explicit Green's kernel of the candidate $\mu_0$.

```{=latex}
\begin{lemma}[Mass-branch bijection and core Green's function]\label{lem:core-kernel}
```

Assume $0 < a \le b$ and $a + M > c = b/(1+b)$ with $M \ge 0$.
1. On the domain $\{k > 0 : d(k) \ge 0\}$ where $l(k) = (1/k - 1/a)_+$, $r(k) = (1/k - 1/b)_+$, and $d(k) = 1 - l(k) - r(k)$, the mass map $M_{\mathrm{branch}}(k) := k^2 d(k) + (k - a)_+ + (k - b)_+$ is continuous and strictly increasing, and admits a unique root $k > 0$ solving (8).
2. Let $\mu_0$ be given by (10) on $I = [l, 1 - r]$ with $l = l(k)$, $r = r(k)$. Then the Green's function $G_{\mu_0}(x, y)$ satisfies
   $$G_{\mu_0}(x, y) = \frac{1}{2k} e^{-k|x - y|} \qquad \text{for all } x, y \in I. \tag{23}$$
   Moreover, for every $x \in I$, $y \mapsto G_{\mu_0}(x, y)$ is affine on any nonempty gap, satisfying
   $$G_{\mu_0}(x, y) = \begin{cases} G_{\mu_0}(x, l)\,k(y + 1/a) & \text{if } l > 0 \text{ and } y \in [0, l], \\ G_{\mu_0}(x, 1 - r)\,k(1 - y + 1/b) & \text{if } r > 0 \text{ and } y \in [1 - r, 1], \end{cases} \tag{24}$$
   while on any nonempty left gap $x \in [0, l)$ ($l > 0$) the diagonal is strictly increasing concave quadratic with $G_{\mu_0}(x, x) < 1/(2k)$, and on any nonempty right gap $x \in (1 - r, 1]$ ($r > 0$) it is strictly decreasing concave quadratic with $G_{\mu_0}(x, x) < 1/(2k)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.core_kernel
label: PROVED
-->

*Proof of Lemma \ref{lem:core-kernel}.* For $0 < k_1 < k_2$ with $d(k_1) \ge 0$, since $1/k_2 < 1/k_1$, both $l$ and $r$ are nonincreasing in $k$, so $0 \le d(k_1) \le d(k_2)$, and in fact $d(k_2) > 0$ because $d(k_2) = 0$ forces $l(k_2) + r(k_2) = 1$, whence at least one of $l(k_2), r(k_2)$ is positive and strictly smaller than $l(k_1), r(k_1)$, contradicting $d(k_1) \ge 0$. Thus $k_1^2 d(k_1) < k_2^2 d(k_2)$, and $(k - a)_+ + (k - b)_+$ is nondecreasing, proving strict monotonicity (`mass_branch_strictMono`). For existence (`mass_branch_exists_unique`), set $k_{\min} = c$ if $a < c$ and $k_{\min} = 2/(1 + 1/a + 1/b)$ if $a \ge c$. In the first case $1/k_{\min} - 1/b = 1$ and $1/k_{\min} - 1/a < 0$, so $d(k_{\min}) = 0$ and $M_{\mathrm{branch}}(k_{\min}) = c - a < M$. In the second case $k_{\min} \le a \le b$ and $2/k_{\min} - 1/a - 1/b = 1$, so $d(k_{\min}) = 0$ and $M_{\mathrm{branch}}(k_{\min}) = 0 \le M$. Since $M_{\mathrm{branch}}(k) \ge k^2 \to \infty$ as $k \to \infty$, the intermediate value theorem gives a unique root $k \ge k_{\min} > 0$.

For (2), define $\phi(x)$ on $[0, 1]$ by
$$\phi(x) := \begin{cases} k(x + 1/a)\,e^{k l}, & 0 \le x < l, \\ e^{k x}, & l \le x \le 1 - r, \\ e^{k(1 - r)}\big(1 + k(x - 1 + r)\big), & 1 - r < x \le 1. \end{cases} \tag{25}$$
When $l > 0$, we have $k < a$ and $l + 1/a = 1/k$, so $\phi(l^-) = k(l + 1/a)e^{kl} = e^{kl} = \phi(l^+)$ and $\phi'(l^-) = k e^{kl} = \phi'(l^+)$, while on $[0, l)$ we have $\phi'' = 0$ and $\phi'(0^+) = k e^{kl} = a \phi(0)$ because $a(1/a) = 1$. When $l = 0$, we have $k \ge a$ and $\phi(x) = e^{kx}$ on $[0, 1 - r]$, so $\phi'(0^+) - a\phi(0) = (k - a)_+ = \mu_0(\{0\})\phi(0)$. Thus $\phi$ satisfies the measure equation $-d\phi' + \phi\,d\mu_0 = 0$ on the open interval $(0, 1)$ (on $[0, 1 - r]$ and across $1 - r$ into $(1 - r, 1]$) with endpoint atoms absorbed into the Robin boundary conditions at $0^+$ and $1^-$. Symmetrically, define $\psi(x)$ by $e^{-k x}$ on $[l, 1 - r]$, $k(1 - x + 1/b)e^{-k(1-r)}$ on $(1 - r, 1]$ (matching $C^1$ at $1 - r$ when $r > 0$), and $e^{-kl}(1 + k(l - x))$ on $[0, l)$. By construction, on $I = [l, 1 - r]$ the Wronskian is $\phi'(x)\psi(x) - \phi(x)\psi'(x) = 2k$ (including the singleton case $d(k) = 0$ by matching), and extending $\phi$ across $(1 - r, 1]$ and $\psi$ across $[0, l)$ under $-w'' + w\,d\mu_0 = 0$ on $(0, 1)$ preserves $W = 2k$. Formula (16) then yields (23) and (24). On $[0, l)$ (when $l > 0$), $G_{\mu_0}(x, x) = (x + 1/a)(2 - k(x + 1/a))/2 = \frac{1}{2k} - \frac{k}{2}(l - x)^2$, whose derivative is $k(l - x) > 0$, so the diagonal is strictly increasing and concave quadratic with $G_{\mu_0}(x, x) < G_{\mu_0}(l, l) = 1/(2k)$; symmetrically, on $(1 - r, 1]$ (when $r > 0$), $G_{\mu_0}(x, x) = \frac{1}{2k} - \frac{k}{2}(x - 1 + r)^2$ is strictly decreasing and concave quadratic with $G_{\mu_0}(x, x) < 1/(2k)$. $\square$

We now prove global optimality and uniqueness via an averaged Green-column duality argument.

*Proof of Theorem \ref{thm:infimum}(2).* Let $I = [l, 1 - r]$ and $d = d(k) = 1 - l - r$. Define the finite probability measure $\bar{\nu}$ supported on $I$ by
$$\bar{\nu} := \frac{1}{k d + 1}\left(k\,\mathbf{1}_I(x)\,dx + \frac{1}{2}\delta_l + \frac{1}{2}\delta_{1 - r}\right). \tag{26}$$
Note that even when $d = 0$ ($l = 1 - r$), $\bar{\nu}$ reduces to the unit atom $\delta_l$. For each $x \in I$, write $v_x(y) := G_{\mu_0}(x, y)$. By (14) and (23), $v_x(x) = 1/(2k)$ and $Q_{\mu_0;a,b}(v_x) = 1/(2k)$. Let $\mu \in \mathcal{M}_+(M)$ be any competitor. For every $x \in I$, by (2),
$$\begin{aligned}
S(\mu; a, b)\,Q_{\mu;a,b}(v_x) &\ge v_x(x)^2 = \frac{1}{(2k)^2}, \\
Q_{\mu;a,b}(v_x) &= \frac{1}{2k} + \int_{[0,1]} v_x(y)^2\,d(\mu - \mu_0)(y).
\end{aligned} \tag{27}$$
Integrating (27) against $d\bar{\nu}(x)$ and applying Tonelli's theorem separately to the nonnegative measures $\mu$ and $\mu_0$ for the bounded continuous kernel $v_x(y)^2$ gives
$$\int_I Q_{\mu;a,b}(v_x)\,d\bar{\nu}(x) = \frac{1}{2k} + \int_{[0,1]} \Phi(y)\,d(\mu - \mu_0)(y), \qquad \Phi(y) := \int_I G_{\mu_0}(x, y)^2\,d\bar{\nu}(x). \tag{28}$$
Let us evaluate $\Phi(y)$ explicitly. For $y \in I$, (23) gives
$$4k^2(k d + 1)\,\Phi(y) = \int_l^{1-r} e^{-2k|x - y|} k\,dx + \frac{1}{2}e^{-2k(y - l)} + \frac{1}{2}e^{-2k(1 - r - y)} = 1, \tag{29}$$
because splitting the integral at $y$ produces $\frac{1}{2}(1 - e^{-2k(y-l)}) + \frac{1}{2}(1 - e^{-2k(1-r-y)})$ (`mean_square_constant_on_core` in Lean 4). Thus $\Phi(y) = C := (4k^2(k d + 1))^{-1}$ identically on $I$. For $y \in [0, l)$ (when $l > 0$), by (24), $G_{\mu_0}(x, y) = k(y + 1/a)\,G_{\mu_0}(x, l)$ for all $x \in I$, so
$$\Phi(y) = \big(k(y + 1/a)\big)^2\,\Phi(l) < C \qquad \text{for all } y \in [0, l), \tag{30}$$
since $0 < k(y + 1/a) < k(l + 1/a) = 1$. Symmetrically, $\Phi(y) < C$ for all $y \in (1 - r, 1]$ when $r > 0$. Notice that $\mathrm{supp}(\mu_0) \subseteq I$ in all cases: $k > a$ forces $l = 0 \in I$ and $k > b$ forces $r = 0$, so $1 \in I$. Hence $\Phi \equiv C$ on $\mathrm{supp}(\mu_0)$ and $\Phi \le C$ everywhere on $[0, 1]$. Because $\mu([0, 1]) = M = \mu_0([0, 1])$,
$$\int_{[0, 1]} \Phi(y)\,d(\mu - \mu_0)(y) = \int_{[0, 1]} (\Phi(y) - C)\,d\mu(y) \le 0, \tag{31}$$
and consequently $\int_I Q_{\mu;a,b}(v_x)\,d\bar{\nu}(x) \le 1/(2k)$. Since $\bar{\nu}$ is a probability measure and $S(\mu) Q_{\mu}(v_x) \ge 1/(4k^2)$ for all $x \in I$, it follows immediately (`averaged_green_minimax`) that $S(\mu; a, b) \ge 1/(2k) = S(\mu_0; a, b)$.

To establish uniqueness rigidity, write $h := 1/(2k)$ and suppose $\mu \in \mathcal{M}_+(M)$ satisfies $S(\mu; a, b) = h$. By (27), $Q_{\mu;a,b}(v_x) \ge h$ for every $x \in I$, whereas $\int_I Q_{\mu;a,b}(v_x)\,d\bar{\nu}(x) \le h$. Therefore equality holds in (31), forcing $\mu([0,1] \setminus I) = 0$ (since $\Phi < C$ on $[0,1] \setminus I$), and $Q_{\mu;a,b}(v_x) = h$ for $\bar{\nu}$-almost every $x \in I$. In particular, the left endpoint $x = l$ carries positive $\bar{\nu}$-atom mass $\frac{1}{2(kd+1)}$ (even when $d = 0$, where $\bar{\nu}(\{l\}) = 1$), so $Q_{\mu;a,b}(v_l) = h$. Applying (15) to $v_l$ at $x = l$ gives
$$h^2 = v_l(l)^2 \le G_\mu(l, l)\,Q_{\mu;a,b}(v_l) \le S(\mu; a, b)\,h = h^2.$$
Thus $G_\mu(l, l) = h$ and Cauchy-Schwarz in (15) holds with equality, so $v_l$ is proportional to $G_\mu(l, \cdot)$ in $H^1(0,1)$ and evaluating at $l$ makes the proportionality constant equal to $1$, i.e. $v_l = G_\mu(l, \cdot)$ identically on $[0, 1]$. Subtracting the reproducing weak equations (14) for $\mu$ and $\mu_0$ at $v_l$ for any test function $\eta \in H^1(0,1)$ gives
$$\int_I v_l(y)\,\eta(y)\,d(\mu - \mu_0)(y) = B_{\mu;a,b}(v_l, \eta) - B_{\mu_0;a,b}(v_l, \eta) = \eta(l) - \eta(l) = 0. \tag{32}$$
Because $v_l(y) = h e^{-k(y - l)}$ on $I$, choosing $\eta(y) = e^{k(y - l)} p(y) \in H^1(0,1)$ for an arbitrary polynomial $p$ yields $\int_I p(y)\,d(\mu - \mu_0)(y) = 0$. By Weierstrass approximation, polynomial restrictions are uniformly dense in $C(I)$ (including the singleton case $I = \{l\}$), so $\mu = \mu_0$ as finite Borel measures on $I$, and hence on $[0, 1]$.

Finally, under the ordering $0 < a \le b$, if $M > 0$ and $k > a$, then $\mu_0(\{0\}) = k - a > 0$; since any $V\,dx$ with $V \in L^1_+$ has zero atomic mass, uniqueness in $\mathcal{M}_+(M)$ implies that no $V \in L^1_+(0,1)$ attains $1/(2k)$, while Lemma \ref{lem:relaxation}(2) gives infimum $1/(2k)$. Conversely, if $k \le a$, then $(k - a)_+ = (k - b)_+ = 0$, so $\mu_0 = k^2 \mathbf{1}_I\,dx$ belongs to $L^1_+(0,1)$. Note that $k \le a$ holds at $a \ge c$ precisely when $M \le M_{\mathrm{branch}}(a) = a^2(1 + 1/b - 1/a)$. $\square$

# Central-spike bifurcation and concave potentials {#sec.bifurcation}

We now analyze the symmetric central Dirac spike and the concave tent potential of Theorem \ref{thm:bifurcation}.

*Proof of Theorem \ref{thm:bifurcation}.* First let $\alpha = \beta = a > 0$ and $\mu = M\delta_{1/2}$ with $M > 0$. By symmetry, the left homogeneous solution is $\phi(x) = x + 1/a$ on $[0, 1/2]$, with slope jump $\phi'(1/2^+) - \phi'(1/2^-) = M \phi(1/2)$ across $x = 1/2$. On $[1/2, 1]$, $\phi$ is affine with $\phi(x) = \phi(1/2) + (1 + M(1/2 + 1/a))(x - 1/2)$, and the reflected right solution is $\psi(x) = \phi(1 - x)$. Writing $c_0 := 2a / (2 + a) = 1 / (1/2 + 1/a)$, we have $\phi(1/2) = \psi(1/2) = 1/c_0$, $\phi'(1/2^+) = 1 + M/c_0$, and $\psi'(1/2^+) = -\phi'(1/2^-) = -1$. Evaluating the Wronskian at $x = 1/2^+$ gives
$$W = \phi'(1/2^+)\psi(1/2) - \phi(1/2)\psi'(1/2^+) = \left(1 + \frac{M}{c_0}\right)\frac{1}{c_0} - \frac{1}{c_0}(-1) = \frac{M + 2c_0}{c_0^2}. \tag{33}$$
For $x \in [0, 1/2]$, $\psi(x) = \phi(1 - x) = 1/c_0 + (1 + M/c_0)(1/2 - x)$, whence (16) gives
$$\begin{aligned}
G_\mu(x, x) &= \frac{(x + 1/a)\big(1/c_0 + (1 + M/c_0)(1/2 - x)\big)}{(M + 2c_0)/c_0^2} \\
&= \frac{1 + M/c_0}{(M + 2c_0)/c_0^2}\,(x + 1/a)\left(\frac{1}{2} + \frac{1}{M + c_0} - x\right),
\end{aligned} \tag{34}$$
using the algebraic identity
$$\frac{1/c_0}{1 + M/c_0} = \frac{1}{M + c_0}. \tag{35}$$
The quadratic $(x + 1/a)(1/2 + 1/(M + c_0) - x)$ on $[0, 1/2]$ has unconstrained vertex
$$v(a, M) = \frac{1}{2}\left(\frac{1}{2} + \frac{1}{M + c_0} - \frac{1}{a}\right) = \frac{1}{4} - \frac{1}{2a} + \frac{1}{2(M + c_0)}. \tag{36}$$
Because $v(a, 0) = 1/4 - 1/(2a) + (2 + a)/(4a) = 1/2$, we have $v(a, M) < 1/2$ for all $M > 0$. Consequently, the left derivative of $G_\mu(x, x)$ at $x = 1/2^-$ is proportional to $v(a, M) - 1/2 < 0$ (explicitly $G_\mu'(1/2^-) = -M/(M + 2c_0) < 0$), so by symmetry $G_\mu'(1/2^+) = -G_\mu'(1/2^-) > 0$ and $x = 1/2$ is a strict cusp local minimum for every $M > 0$. Maximizing (34) on $[0, 1/2]$ gives the left peak $x_{\mathrm{spk}}(a, M) = \max\{0, v(a, M)\}$, which is (11). For $0 < a < 2$, $1/4 - 1/(2a) = -(2 - a)/(4a) < 0$, so $v(a, M) \le 0$ if and only if $M + c_0 \ge 2a/(2 - a)$, i.e.,
$$M \ge \frac{2a}{2 - a} - \frac{2a}{2 + a} = \frac{4a^2}{4 - a^2} = M_c(a). \tag{37}$$
For $a \ge 2$, $1/4 - 1/(2a) \ge 0$, so $v(a, M) > 1/4 - 1/(2a) \ge 0$ for all $M > 0$ (the threshold and strict inequalities from (11) are formalized as `central_spike_bifurcation` in Lean 4), and hence $x_{\mathrm{spk}}(a, M) \to 1/4 - 1/(2a)$ as $M \to \infty$.

Figure \ref{fig:bifurcation} illustrates this finite-threshold endpoint pinning for $a < 2$ versus interior peak persistence for $a \ge 2$, alongside the cusp minimum at $x = 1/2$.

![Central-spike peak trajectory $x_{\mathrm{spk}}(a, M)$ against spike mass $M$ (left), showing finite-threshold endpoint arrival at $M_c(a) = 4a^2/(4 - a^2)$ for $a < 2$ versus interior persistence for $a \ge 2$, and the Green's diagonal $G(x, x)$ at $a = 1$ across the three regimes (right).\label{fig:bifurcation}](figures/fig2_bifurcation.png){width=96%}

<!-- audio-description
Figure 2 has two side-by-side panels. Left panel: four trajectories of left peak location x_spk(a, M) against spike mass M in [0, 10]. The orange curve (a = 1.0) hits zero at the marked point M_c(1) = 4/3 and stays zero for M >= 4/3; the dashed purple curve (a = 1.5) hits zero at M_c(3/2) = 36/7; the blue curve (a = 2.0) decays smoothly toward 0^+; the dash-dot green curve (a = 3.0) decays smoothly toward 1/12. Right panel: Green's diagonal G(x, x) versus x in [0, 1] at a = 1 for M = 0.5 (blue, twin interior peaks at x = 5/28 and x = 23/28, about 0.179 and 0.821, with a central cusp at x = 1/2), M = 4/3 (dashed green, flat-slope touch at endpoints), and M = 2.5 (orange, decreasing on [0, 1/2) to the cusp at x = 1/2 and increasing symmetrically on (1/2, 1], peaking at x = 0 and x = 1).
-->

As Figure \ref{fig:bifurcation} confirms, a symmetric central Dirac spike turns the midpoint into a strict cusp local minimum for every positive mass while driving the twin diagonal peaks to the endpoints at finite threshold whenever the boundary stiffness satisfies $a < 2$.

```{=latex}
\FloatBarrier
```

For Theorem \ref{thm:bifurcation}(2), take $a = b = 1$ and $M = 1$. Theorem \ref{thm:infimum}(2) gives $k = 1$, $I = [0, 1]$, and $\min_{\int V = 1} S(V; 1, 1) = 1/2$, uniquely attained by $V_{\mathrm{unif}} \equiv 1$. Consider the nonconstant symmetric concave tent $V_{\mathrm{tent}}(x) = 2(1 - |2x - 1|)$, which equals $4x$ on $[0, 1/2]$ and satisfies $\int_0^1 V_{\mathrm{tent}} = 1$. On $[0, 1/2]$, the fundamental solutions $u_1, u_2$ of $-u'' + 4x\,u = 0$ with $(u_1(0), u_1'(0)) = (1, 0)$ and $(u_2(0), u_2'(0)) = (0, 1)$ have power series $u_j(x) = \sum_{n=0}^\infty c_{j,n} x^n$ with $c_{j,2} = 0$ and $c_{j,n} = 4 c_{j,n-3}/(n(n-1))$ for $n \ge 3$, so every Taylor coefficient is nonnegative. Writing $A = u_1(1/2)$, $B = u_2(1/2)$, $C = u_1'(1/2)$, $D = u_2'(1/2)$, the Wronskian gives $A D - B C = 1$, and the left Robin solution $\phi = u_1 + u_2$ reflects to $\psi(x) = \phi(1 - x)$. Inverting the half-interval transfer matrix on $(\phi(1/2), -\phi'(1/2)) = (A + B, -C - D)$ gives $\psi(0) = D(A + B) + B(C + D) = 1 + 2B(C + D)$ and $W = 2(A + B)(C + D)$. Thus
$$G_{V_{\mathrm{tent}}}(0, 0) = \frac{1 + 2B(C + D)}{2(A + B)(C + D)}, \qquad G_{V_{\mathrm{tent}}}(1/2, 1/2) = \frac{A + B}{2(C + D)}. \tag{38}$$
For $n \ge 10$ at $x = 1/2$, the value term at $n + 3$ is bounded by $1/(2(n+3)(n+2)) < 1/100$ times the term at $n$, and the derivative term by $1/(2n(n+2)) < 1/100$, so summing through degree $9$ and adding twice the $n = 10, 11, 12$ block provides certified rational outward bounds on $A, B, C, D$ (checked in pure integer arithmetic in `code/certify_robin_sobolev.c` and exact `Fraction` arithmetic in `code/crosscheck.py`), proving $509/1000 < G_{V_{\mathrm{tent}}}(0, 0) < 510/1000$ and $G_{V_{\mathrm{tent}}}(1/2, 1/2) < 1/2$.

To determine the exact global peak geometry on $[0, 1]$, set $g(x) := G_{V_{\mathrm{tent}}}(x, x) = \phi(x)\psi(x)/W$ and $w(x) := g'(x)$ on $[0, 1/2]$. Since $\phi'' = 4x\phi$ and $\psi'' = 4x\psi$ on $(0, 1/2)$, differentiating $w = (\phi'\psi + \phi\psi')/W$ twice gives $g'' = 8xg + 2\phi'\psi'/W$ and hence
$$w''(x) - 16x\,w(x) = 8g(x) > 0 \qquad \text{on } (0, 1/2). \tag{39}$$
At $x = 0$, $\phi'(0) = \phi(0) = 1$ and $W = \psi(0) - \psi'(0)$, so $w(0) = (\psi(0) + \psi'(0))/W = 2g(0) - 1 > 0$. By symmetry $w(1/2) = 0$, and $g(1/2) < 1/2 < g(0)$ forces $w$ to take negative values on $(0, 1/2)$. By (39), $w$ cannot attain a local maximum at any point $x_0 \in (0, 1/2)$ where $w(x_0) \ge 0$, because $w'(x_0) = 0$ implies $w''(x_0) = 16x_0 w(x_0) + 8g(x_0) > 0$. Likewise, if $w$ had two zeros $0 < z_1 < z_2 < 1/2$ (or a second interior sign change), $w$ could not be $\ge 0$ in between without a nonnegative interior maximum, nor $\le 0$ on both sides of $z_2$ without $w(z_2) = w'(z_2) = 0$ and $w''(z_2) > 0$. Therefore $w$ has a unique zero $x_{\mathrm{tent}} \in (0, 1/2)$, with $w > 0$ on $[0, x_{\mathrm{tent}})$ and $w < 0$ on $(x_{\mathrm{tent}}, 1/2)$, so $\{x_{\mathrm{tent}}, 1 - x_{\mathrm{tent}}\}$ are the exact two global maxima of $G_{V_{\mathrm{tent}}}(x, x)$ and $S(V_{\mathrm{tent}}; 1, 1) > G_{V_{\mathrm{tent}}}(0, 0) > 509/1000 > 1/2$ (numerically $x_{\mathrm{tent}} \approx 0.01923419$ and $S(V_{\mathrm{tent}}; 1, 1) \approx 0.50923787$, while $G_{V_{\mathrm{tent}}}(1/2, 1/2) \approx 0.47593577$; see Figure \ref{fig:tent}). $\square$

![Unit-mass uniform and concave tent potentials at $\alpha = \beta = M = 1$ (left) and their Green's diagonals $G(x, x)$ (right), showing that the concave tent lowers the diagonal at the midpoint to approximately $0.47594$ while raising it near the ends to $S(V_{\mathrm{tent}}) \approx 0.50924 > 1/2$.\label{fig:tent}](figures/fig3_tent_counterexample.png){width=96%}

<!-- audio-description
Figure 3 has two side-by-side panels. Left panel: potential V(x) against x in [0, 1], comparing the flat blue uniform potential V_unif = 1 and the dashed orange symmetric triangle tent V_tent rising linearly from 0 at x = 0 to 2 at x = 0.5 and falling linearly back to 0 at x = 1. Right panel: Green's diagonal G(x, x) versus x in [0, 1], showing the horizontal blue line G_unif = 0.500 and the smooth orange curve G_tent dipping to a minimum of about 0.47594 at x = 1/2 and peaking at S(V_tent) about 0.50924 near x = 0.019 and x = 0.981.
-->

Together with Theorem \ref{thm:bifurcation}(1), Figure \ref{fig:tent} demonstrates that concentrating potential mass away from the boundary can strictly weaken the Robin Sobolev constant near the ends even when it strongly suppresses the midpoint response. Section \ref{sec.checks} details the formal Lean 4 and exact rational certificates confirming these results.

# Formal verification and numerical checks {#sec.checks}

## Lean 4 formalization {#sec.lean}

The Lean 4 development in `lean/RobinSobolev/Basic.lean` compiles on Mathlib `v4.36.0` (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`), with `results/lean_build.txt` recording the `lake build`, `AxiomsCheck.lean` axiom prints, `leanchecker` kernel check, and `lean-challenge-check` signature match against the `sorry`-templated audit file `lean/Challenge.lean` (Table \ref{tab:lean}).

| Theorem | Formalized content | Paper ref. |
|:--------------------------------|:----------------------------------------|:------------------|
| `clipped_vertex_max` | Upper bound on $g_0(x; a, b)$ by value at $x_*(a, b)$ | Theorem \ref{thm:supremum}, (5) |
| `mass_branch_strictMono` | Admissibility $d(k_2) \ge 0$ and strict growth of $M_{\mathrm{branch}}$ | Lemma \ref{lem:core-kernel}(1) |
| `mass_branch_exists_unique` | Unique $k > 0$ with $d(k) \ge 0$ when $a + M > c$ | Theorem \ref{thm:infimum}(2), (8) |
| `exact_benchmark_roots` | Five rational benchmark infimum identities | Table \ref{tab:cert} |
| `mean_square_constant_on_core` | Exponential identity on $[l, r]$ ($r$ = right endpoint) | (29) |
| `averaged_green_minimax` | Lower bound assuming averaging, integrability, $\Phi$ bounds | (27)-(31) |
| `central_spike_bifurcation` | Threshold $M_c(a)$ and $a \ge 2$ bounds from formula (11) | Theorem \ref{thm:bifurcation}(1) |

: Lean 4 theorems proved in `lean/RobinSobolev/Basic.lean` and statement-matched via `lean/Challenge.lean`.\label{tab:lean}

The remaining topological and differential-equation steps (weak-$*$ compactness and cell-partition density in Lemma \ref{lem:relaxation}, general BV/Volterra Green's representation (14)-(16), endpoint-split exclusion in Theorem \ref{thm:supremum}, piecewise Sturm-Liouville ODE construction in Lemma \ref{lem:core-kernel}(2), Weierstrass uniqueness subtraction (32), central-spike Wronskian derivation (33)-(36), and the tent ODE shape proof (39)) are proved in Sections \ref{sec.relaxation} to \ref{sec.bifurcation} and documented in `PROVENANCE.md`.

## Zero-libm C99 certifier and 50-digit Python checks {#sec.num}

The standalone certifier `code/certify_robin_sobolev.c` uses pure ISO C99 integer/rational arithmetic (zero `<math.h>`, zero floating point, 128-bit overflow-free cross-products) compiled with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin` under both GCC 13.3.0 and GCC 15.2.0 (`-O0 == -O2` byte-identical output, `FMA=0`, clean `UBSan+ASan`, and 4/4 sabotaged mutants rejected under `--selftest`). Alongside it, `code/verify.py` performs 50-digit `mpmath` and piecewise-linear finite-element consistency checks, and `code/crosscheck.py` provides an independent exact-`Fraction` and finite-difference Green's matrix crosscheck (Table \ref{tab:cert}).

| Case $(\alpha, \beta, M)$ | $\inf S$ | $\sup S$ | Check result |
|:-----------------------|:---------|:---------|:------------------------------------|
| $(1, 1, 1)$ core $k=1$ | $1/2$ | $5/8$ | C99 exact; err $0.0$ |
| $(1, 1, 6)$ double atom | $1/4$ | $15/28$ | C99 exact; err $1.46\times 10^{-47}$ |
| $(1/4, 2, 1/4)$ atom | $6/7$ | $52/49$ | C99 exact; err $1.34\times 10^{-51}$ |
| $(3, 6, 2)$ core $k=2$ | $1/4$ | $35/96$ | C99 exact; err $5.84\times 10^{-47}$ |
| $(1, 4, 4)$ single atom | $1/4$ | $17/32$ | C99 exact; err $1.95\times 10^{-47}$ |
| $(1, 1, 1)$ tent | $1/2$ | $5/8$ | C99 $G(0,0) > 509/1000$; $S \approx 0.50923787$ |

: Certified rational benchmark cases and concave tent counterexample verified in `code/certify_robin_sobolev.c`, `code/verify.py`, and `code/crosscheck.py`.\label{tab:cert}

Beyond these six benchmark rows, `code/verify.py` samples boundary and seam values at $M = 0$, $a + M = c$, $k = a$, and $k = b$, as well as both clipping equalities $1/a = 1 + 1/b$ and $1/b = 1 + 1/a$, swapped orientation $\alpha > \beta$, and small stiffnesses ($10^{-9}$ and $10^{-10}$), while 60 random nonnegative $L^1$ trials stay inside $[\inf S, \sup S]$.

# Concluding remarks {#sec.concluding}

The minimax optimization of the one-dimensional Robin Sobolev constant $S(V; \alpha, \beta)$ under a fixed nonnegative potential mass budget $M \ge 0$ exhibits a complete structural duality. Concentration maximizes $S$ by leaving the weaker boundary endpoint unreinforced ($M\delta_1$ or $M\delta_0$ when $\alpha \neq \beta$, and both when $\alpha = \beta$, for $M > 0$). For minimization, setting $a := \min\{\alpha, \beta\} \le b := \max\{\alpha, \beta\}$ and $c := b/(1 + b)$, a small budget $a + M \le c$ places all mass as a boundary atom $M\delta_{\mathrm{soft}}$ at the softer endpoint, whereas for $a + M > c$ the minimizer flattens the Green's diagonal on a core interval $I$ at height $1/(2k)$ while saturating endpoint stiffnesses via $(k - \alpha)_+\delta_0 + (k - \beta)_+\delta_1$, giving $L^1_+$ attainment if and only if $k \le a$ (or $M = 0$). Separately, for symmetric stiffnesses $\alpha = \beta = a$ and a central Dirac spike $M\delta_{1/2}$ ($M > 0$), twin diagonal peaks migrate to the endpoints at $M_c(a) = 4a^2/(4 - a^2)$ when $a < 2$ but stay interior for all $M > 0$ when $a \ge 2$; and at $a = M = 1$, a symmetric nonconstant concave tent fails to minimize $S$ by raising the diagonal near both ends above $1/2$. Higher-dimensional Robin domains, sign-changing potentials, and $L^p$ ($p \neq 2$) Sobolev trace constants lie outside the scope of this paper.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/`, the zero-libm C99 certifier and pure-Python verification scripts in `code/`, their outputs and checksums in `results/`, the figures in `figures/`, and an introduction for non-specialists in `intro/`. `make check` runs the Python checks, `make c99` runs the C99 certifier, `make figures` redraws the figures, and `make lean` builds the Lean project. The code and data are archived at https://github.com/mik-tf/robin-budget-sobolev-green-diagonal-minimax (DOI: 10.5281/zenodo.25822549).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to K. Watanabe, Y. Kametaka, A. Nagai, K. Takemura, and H. Yamagishi, whose Green's function method for one-dimensional Sobolev constants in *Journal of Mathematical Analysis and Applications* [WKNTY08] is the starting point of the reproducing-kernel formulation in this paper.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[ACF20]** C. L. Aldana, J.-B. Caillau, P. Freitas, *Maximal determinants of Schrödinger operators on bounded intervals*, J. Éc. polytech. Math. **7** (2020), 803-829, doi:10.5802/jep.128, arXiv:1909.05786.
- **[Bre11]** H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer, New York, 2011, doi:10.1007/978-0-387-70914-7.
- **[Hed21]** J. Hedhly, *Eigenvalue ratios for vibrating string equations with concave densities*, arXiv:2111.07719 (2021).
- **[Tal76]** G. Talenti, *Best constant in Sobolev inequality*, Ann. Mat. Pura Appl. (4) **110** (1976), 353-372, doi:10.1007/BF02418013.
- **[WKNTY08]** K. Watanabe, Y. Kametaka, A. Nagai, K. Takemura, H. Yamagishi, *The best constant of Sobolev inequality on a bounded interval*, J. Math. Anal. Appl. **340** (2008), no. 1, 699-706, doi:10.1016/j.jmaa.2007.08.054.
- **[YK23]** H. Yamagishi, Y. Kametaka, *The best constant of the Sobolev inequality corresponding to 2M-th order differential equation with periodic boundary conditions*, Kumamoto J. Math. **36** (2023), 1-16.
