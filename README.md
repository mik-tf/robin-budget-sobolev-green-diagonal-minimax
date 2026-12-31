# Sharp Minimax Extremals, Uniform-Core Rigidity, and Central-Spike Bifurcation for the Robin Budget Sobolev Constant

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822549](https://doi.org/10.5281/zenodo.25822549))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822549.svg)](https://doi.org/10.5281/zenodo.25822549)

Given positive Robin boundary stiffnesses `alpha, beta > 0` and a nonnegative potential mass budget `M >= 0`, this paper determines the exact supremum and infimum of the sharp one-dimensional Robin Sobolev constant `S(V; alpha, beta)` (equivalently the Green's function diagonal maximum) over all `V >= 0` with `int_0^1 V = M`, together with all measure extremals and exact attainment thresholds in `L^1_+` (at `M = 0`, the zero measure is uniquely feasible; for `M > 0`, the two endpoints tie as maximizers when `alpha = beta`).

## Main results

- **Exact supremum.** `sup_{int V = M} S(V; alpha, beta) = max{F(alpha + M, beta), F(alpha, beta + M)}`, where `F(a, b)` maximizes the free Green's diagonal at the clipped vertex `x_*(a, b) = clip_{[0, 1]}((1 + 1/b - 1/a) / 2)`. In measure space, the unique maximizer places all mass `M` at the stiffer endpoint when `alpha != beta` and `M > 0` (and `{M delta_0, M delta_1}` when `alpha = beta` and `M > 0`).
- **Exact infimum and uniqueness rigidity.** Assuming `0 < a := alpha <= b := beta` and setting `c := b / (1 + b)`, if `a + M <= c` the unique measure minimizer is `M delta_0` with `inf S = 1 / (a + M + c)`. If `a + M > c`, let `k > 0` be the unique solution on `d(k) := 1 - (1/k - 1/a)_+ - (1/k - 1/b)_+ >= 0` (where `z_+ := max(0, z)`) of `M = k^2 d(k) + (k - a)_+ + (k - b)_+`. Then `inf S = 1 / (2k)` is uniquely realized by uniform density `k^2` on `I = [(1/k - 1/a)_+, 1 - (1/k - 1/b)_+]` plus endpoint atoms `(k - a)_+ delta_0 + (k - b)_+ delta_1`, attained in `L^1_+` if and only if `k <= a` (or `M = 0`).
- **Central-spike bifurcation and concave counterexample.** For symmetric `a = b` and `V = M delta_{1/2}` (`M > 0`), `x = 1/2` is a cusp local minimum with twin peaks at `x_spk(a, M)` and `1 - x_spk(a, M)` reaching `{0, 1}` at `M_c(a) = 4a^2 / (4 - a^2)` when `a < 2`, and persisting strictly inside `(0, 1)` when `a >= 2`. At `a = b = 1, M = 1`, a symmetric nonconstant concave tent gives `S(V_tent) > 0.509 > 1/2 = S(V_unif)` (numerically approximately `0.50923787`).

Higher-dimensional Robin domains, sign-changing potentials, and `L^p` (`p != 2`) Sobolev trace constants lie outside the scope of this work.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `robin-budget-sobolev-green-diagonal-minimax.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`lean/RobinSobolev/Basic.lean` and statement template `lean/Challenge.lean`) |
| `code/` | zero-libm C99 certifier, 50-digit verification, and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of C99/Python/Lean checks, boundary scan, and checksums |
| `PROVENANCE.md` | how the paper was made, lemma inventory, and priority audit |

## Verification

```
make check      # 50-digit mpmath and finite-element verification
make c99        # zero-libm C99 certifier (-O0 == -O2, FMA=0, UBSan+ASan, --selftest)
make figures    # redraws the three figures
make pdf        # compiles paper and intro PDFs with mdtexpdf
make lean       # builds the Lean 4 project on Mathlib v4.36.0
```

## Cite as

Michaël Perreault, *Sharp Minimax Extremals, Uniform-Core Rigidity, and Central-Spike Bifurcation for the Robin Budget Sobolev Constant*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
