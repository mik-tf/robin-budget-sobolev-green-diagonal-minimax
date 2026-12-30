# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

This file records how the paper was made. The numerical and C99 checks can be repeated from `code/`, and the formal Lean 4 development from `lean/`.

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | initial | Formulation, proofs, C99/Python verification, Lean 4 formalization, manuscript, and introduction |
| 2026-12-30 | r1-revisions | Addressed cross-family referee audit (endpoint-split maximizer exclusion, left-gap slope sign, single-pole Weierstrass rigidity, tent ODE shape proof, verified C99/Python/Lean fixes) |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`Gemini (Google)`, `ChatGPT (OpenAI)`), checked by an independent cross-family referee.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 1 (Weak-* compactness and cell-partition L1+ density) | new (uses cited [Bre11]) | Functional analysis (Arzela-Ascoli, Banach-Alaoglu, uniform continuity on cells) outside compact Lean target | ChatGPT (OpenAI) |
| Equations (14)-(16) (Green's representation, BV/Volterra construction, endpoint conventions) | new | General measure Sturm-Liouville Volterra existence and BV Wronskian identity | ChatGPT (OpenAI) |
| Theorem 1 (Column monotonicity reduction and split-endpoint exclusion (18)-(20)) | new | Global measure reduction and logarithmic-derivative contradiction (only `clipped_vertex_max` inequality is in Lean) | ChatGPT (OpenAI) |
| Theorem 2(1) (Boundary-atom lower bound via 1 - cx in (21)-(22)) | new | Explicit free-column energy bound and support rigidity on {0} | ChatGPT (OpenAI) |
| Lemma 2(2) (Piecewise exponential/affine ODE, Wronskian 2k, and gap concavity in (23)-(25)) | new | Piecewise distributional ODE solution and diagonal concavity on nonempty gaps | ChatGPT (OpenAI) |
| Theorem 2(2) (Averaging measure construction (26)-(31) and Weierstrass uniqueness rigidity (32)) | new | Actual Tonelli/Fubini kernel averaging, polynomial density in C(I) at pole x = l, and L1+ criterion (Lean checks only abstract `averaged_green_minimax` and `mean_square_constant_on_core`) | ChatGPT (OpenAI) |
| Theorem 3(1) (Central-spike Wronskian and peak formula (33)-(36), cusp slope) | new | Piecewise linear ODE and Wronskian derivation (Lean checks threshold/persistence given formula (11)) | ChatGPT (OpenAI) |
| Theorem 3(2) (Concave tent ODE global shape proof and Taylor remainder bound (38)) | new | Analytic differential inequality w'' - 16xw = 8g > 0 and infinite Taylor remainder beyond degree-12 rational C99 enclosure | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked where openly accessible): [ACF20] (doi:10.5802/jep.128, arXiv:1909.05786; Theorem A, Lemma 5, Proposition 7, Remark 3), [YK23] (Kumamoto J. Math. 36; Lemma 4.1, Theorem 1.2), [Hed21] (arXiv:2111.07719; Theorem 1, Lemmas 1-3), [Tal76] (doi:10.1007/BF02418013; Theorem and Lemmas 1-2), and [WKNTY08] (doi:10.1016/j.jmaa.2007.08.054; bibliographic record and abstract checked; publisher full text paywalled).
- Scope note: Scoped priority check inspecting proof bodies and intermediate estimates of the openly accessible cited works ([ACF20], [YK23], [Hed21], [Tal76]) rather than title/abstract keyword searches alone; [WKNTY08] full proof body was not openly accessible beyond its abstract, and OpenAlex rate-limited while MathSciNet/zbMATH subscription portals were not searched.
- Verdict: CLEAR (within audited sources). [Tal76] studies whole-space rearrangement; [WKNTY08] and [YK23] compute constant-coefficient/periodic Sobolev constants without potential budget optimization; [ACF20] gives the closest structural overlap (matching the Dirichlet-limit constant pulse between free gaps via regularized determinants) without finite Robin budgets, squared-column minimax duality, or central-spike bifurcation; [Hed21] studies Dirichlet string eigenvalue ratios with concave densities.

## Not done

- No human referee has examined the proof.
- The Lean 4 development formalizes the clipped-vertex upper bound, mass-branch monotonicity/existence, five benchmark infimum identities, core mean-square integral identity, abstract averaging lower bound, and central-spike algebraic bifurcation given formula (11); weak-* compactness, Sturm-Liouville ODE constructions, uniqueness rigidity, and tent ODE bounds are proved in the manuscript.