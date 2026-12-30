import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace RobinSobolev

/-- Theorem 1 (Clipped-vertex maximization bound): On `[0, 1]`, the free Green diagonal
`(x + 1/a)(1 - x + 1/b) / (1 + 1/a + 1/b)` is bounded above by its value at
`x_* = clip_{[0, 1]}((1 + 1/b - 1/a) / 2)`. -/
theorem clipped_vertex_max
    (a b x x_star : ℝ) (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx_star : x_star = max 0 (min 1 ((1 + 1 / b - 1 / a) / 2))) :
    (x + 1 / a) * (1 - x + 1 / b) / (1 + 1 / a + 1 / b) ≤
      (x_star + 1 / a) * (1 - x_star + 1 / b) / (1 + 1 / a + 1 / b) := by
  set D : ℝ := 1 + 1 / a + 1 / b
  set v : ℝ := (1 + 1 / b - 1 / a) / 2
  have hD : 0 < D := by positivity
  have hsq : (x_star - v) ^ 2 ≤ (x - v) ^ 2 := by
    rw [hx_star]
    rcases le_total v 0 with hv0 | hv0
    · have hmin : min 1 v = v := min_eq_right (le_trans hv0 zero_le_one)
      rw [hmin, max_eq_left hv0]
      nlinarith
    · rcases le_total v 1 with hv1 | hv1
      · have hmin : min 1 v = v := min_eq_right hv1
        rw [hmin, max_eq_right hv0]
        nlinarith
      · have hmin : min 1 v = 1 := min_eq_left hv1
        rw [hmin, max_eq_right zero_le_one]
        nlinarith
  have hident : ∀ t : ℝ, (t + 1 / a) * (1 - t + 1 / b) = D ^ 2 / 4 - (t - v) ^ 2 := by
    intro t
    simp only [D, v]
    ring
  rw [hident x, hident x_star]
  exact div_le_div_of_nonneg_right (by linarith) hD.le

private lemma core_width_mono
    {a b k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk12 : k₁ < k₂) :
    1 - max 0 (1 / k₁ - 1 / a) - max 0 (1 / k₁ - 1 / b) ≤
      1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b) := by
  have hinv : 1 / k₂ < 1 / k₁ := one_div_lt_one_div_of_lt hk₁ hk12
  have h1 : max 0 (1 / k₂ - 1 / a) ≤ max 0 (1 / k₁ - 1 / a) := max_le_max_left 0 (by linarith)
  have h2 : max 0 (1 / k₂ - 1 / b) ≤ max 0 (1 / k₁ - 1 / b) := max_le_max_left 0 (by linarith)
  linarith

private lemma core_width_pos_of_lt
    {a b k₁ k₂ : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hk₁ : 0 < k₁) (hk12 : k₁ < k₂)
    (hd₁ : 0 ≤ 1 - max 0 (1 / k₁ - 1 / a) - max 0 (1 / k₁ - 1 / b)) :
    0 < 1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b) := by
  have hinv : 1 / k₂ < 1 / k₁ := one_div_lt_one_div_of_lt hk₁ hk12
  by_contra hle
  push Not at hle
  have hle' := le_antisymm hle (le_trans hd₁ (core_width_mono hk₁ hk12))
  have hsum : max 0 (1 / k₂ - 1 / a) + max 0 (1 / k₂ - 1 / b) = 1 := by linarith
  rcases le_or_gt (1 / k₂ - 1 / a) 0 with ha2 | ha2
  · rw [max_eq_left ha2] at hsum
    have hmax1 : max 0 (1 / k₂ - 1 / b) = 1 := by linarith
    have hb2 : 0 < 1 / k₂ - 1 / b := by
      by_contra hnb
      push Not at hnb
      rw [max_eq_left hnb] at hmax1
      linarith
    have hb2_eq : 1 / k₂ - 1 / b = 1 := by
      rwa [max_eq_right hb2.le] at hmax1
    have hb1 : 1 < 1 / k₁ - 1 / b := by linarith
    have hmax_k1 : max 0 (1 / k₁ - 1 / b) = 1 / k₁ - 1 / b :=
      max_eq_right (by linarith)
    have h1a : 0 ≤ max 0 (1 / k₁ - 1 / a) := le_max_left _ _
    linarith
  · have ha1 : 1 / k₂ - 1 / a < 1 / k₁ - 1 / a := by linarith
    have hma : max 0 (1 / k₂ - 1 / a) < max 0 (1 / k₁ - 1 / a) := by
      rw [max_eq_right ha2.le, max_eq_right (le_of_lt (lt_trans ha2 ha1))]
      exact ha1
    have hmb : max 0 (1 / k₂ - 1 / b) ≤ max 0 (1 / k₁ - 1 / b) := max_le_max_left 0 (by linarith)
    linarith

/-- Theorem 2 (Strict monotonicity of the uniform-core mass map): For `0 < a ≤ b`
and `0 < k₁ < k₂` on the non-negative core-width domain `d(k₁) ≥ 0`, the core
width `d(k₂)` remains non-negative (weakly increasing) and total mass
`k^2 d(k) + (k - a)_+ + (k - b)_+` is strictly increasing. -/
theorem mass_branch_strictMono
    (a b k₁ k₂ : ℝ) (ha : 0 < a) (hab : a ≤ b) (hk₁ : 0 < k₁) (hk12 : k₁ < k₂)
    (hd₁ : 0 ≤ 1 - max 0 (1 / k₁ - 1 / a) - max 0 (1 / k₁ - 1 / b)) :
    0 ≤ 1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b) ∧
    k₁ ^ 2 * (1 - max 0 (1 / k₁ - 1 / a) - max 0 (1 / k₁ - 1 / b)) +
        max 0 (k₁ - a) + max 0 (k₁ - b) <
      k₂ ^ 2 * (1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b)) +
        max 0 (k₂ - a) + max 0 (k₂ - b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd_mono := core_width_mono (a := a) (b := b) hk₁ hk12
  have hd₂_pos : 0 < 1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b) :=
    core_width_pos_of_lt ha hb hk₁ hk12 hd₁
  refine ⟨hd₂_pos.le, ?_⟩
  have hsq1 : k₁ ^ 2 * (1 - max 0 (1 / k₁ - 1 / a) - max 0 (1 / k₁ - 1 / b)) ≤
      k₁ ^ 2 * (1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b)) :=
    mul_le_mul_of_nonneg_left hd_mono (sq_nonneg k₁)
  have hsq2 : k₁ ^ 2 * (1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b)) <
      k₂ ^ 2 * (1 - max 0 (1 / k₂ - 1 / a) - max 0 (1 / k₂ - 1 / b)) :=
    mul_lt_mul_of_pos_right (by nlinarith) hd₂_pos
  have ha_le : max 0 (k₁ - a) ≤ max 0 (k₂ - a) := max_le_max_left 0 (by linarith)
  have hb_le : max 0 (k₁ - b) ≤ max 0 (k₂ - b) := max_le_max_left 0 (by linarith)
  linarith

/-- Theorem 2 (Existence and uniqueness on the uniform-core regime): Whenever
`0 < a ≤ b`, `0 ≤ M`, and `b / (1 + b) < a + M`, there exists a unique `k > 0` with
`d(k) ≥ 0` solving `M = k^2 d(k) + (k - a)_+ + (k - b)_+`. -/
theorem mass_branch_exists_unique
    (a b M : ℝ) (ha : 0 < a) (hab : a ≤ b) (hM0 : 0 ≤ M) (hM : b / (1 + b) < a + M) :
    ∃! k : ℝ, 0 < k ∧
      0 ≤ 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b) ∧
      k ^ 2 * (1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)) +
        max 0 (k - a) + max 0 (k - b) = M := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let d : ℝ → ℝ := fun k => 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)
  let mass : ℝ → ℝ := fun k => k ^ 2 * d k + max 0 (k - a) + max 0 (k - b)
  let k_min : ℝ := if a < b / (1 + b) then b / (1 + b) else 2 / (1 + 1 / a + 1 / b)
  have hkmin_pos : 0 < k_min := by
    dsimp [k_min]
    split_ifs <;> positivity
  have hd_min : d k_min = 0 := by
    dsimp [k_min, d]
    split_ifs with hlt
    · have h1b : 1 / (b / (1 + b)) - 1 / b = 1 := by field_simp; ring
      have h1a : 1 / (b / (1 + b)) - 1 / a < 0 := by
        rw [sub_lt_zero, one_div_div, div_lt_div_iff₀ hb ha]
        have : a * (1 + b) < b := by
          rwa [lt_div_iff₀ (by positivity)] at hlt
        linarith
      rw [max_eq_left h1a.le, h1b, max_eq_right zero_le_one]
      ring
    · push Not at hlt
      have hka : 2 / (1 + 1 / a + 1 / b) ≤ a := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : b ≤ a * (1 + b) := by
          rwa [div_le_iff₀ (by positivity)] at hlt
        have hid : a * (1 + 1 / a + 1 / b) = (a * (1 + b) + b) / b := by field_simp; ring
        rw [hid, le_div_iff₀ hb]
        linarith
      have hkb : 2 / (1 + 1 / a + 1 / b) ≤ b := le_trans hka hab
      have h1a : 0 ≤ 1 / (2 / (1 + 1 / a + 1 / b)) - 1 / a := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) hka
      have h1b : 0 ≤ 1 / (2 / (1 + 1 / a + 1 / b)) - 1 / b := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) hkb
      rw [max_eq_right h1a, max_eq_right h1b, one_div_div]
      ring
  have hmass_min : mass k_min ≤ M := by
    dsimp [mass, k_min]
    rw [hd_min, mul_zero, zero_add]
    split_ifs with hlt
    · have hkb : b / (1 + b) - b ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (by positivity)]
        nlinarith
      have hka : 0 ≤ b / (1 + b) - a := sub_nonneg.mpr hlt.le
      rw [max_eq_right hka, max_eq_left hkb, add_zero]
      linarith
    · push Not at hlt
      have hka : 2 / (1 + 1 / a + 1 / b) ≤ a := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : b ≤ a * (1 + b) := by rwa [div_le_iff₀ (by positivity)] at hlt
        have hid : a * (1 + 1 / a + 1 / b) = (a * (1 + b) + b) / b := by field_simp; ring
        rw [hid, le_div_iff₀ hb]
        linarith
      have hkb : 2 / (1 + 1 / a + 1 / b) ≤ b := le_trans hka hab
      rw [max_eq_left (sub_nonpos.mpr hka), max_eq_left (sub_nonpos.mpr hkb)]
      linarith
  let k_max : ℝ := max k_min (max b (M + b + 1))
  have hk_minmax : k_min ≤ k_max := le_max_left _ _
  have hkb_max : b ≤ k_max := le_trans (le_max_left _ _) (le_max_right _ _)
  have hka_max : a ≤ k_max := le_trans hab hkb_max
  have hkmax_pos : 0 < k_max := lt_of_lt_of_le hkmin_pos hk_minmax
  have hd_max : d k_max = 1 := by
    dsimp [d]
    have h1a : 1 / k_max - 1 / a ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le ha hka_max)
    have h1b : 1 / k_max - 1 / b ≤ 0 := sub_nonpos.mpr (one_div_le_one_div_of_le hb hkb_max)
    rw [max_eq_left h1a, max_eq_left h1b]
    ring
  have hmass_max : M ≤ mass k_max := by
    dsimp [mass]
    rw [hd_max, mul_one]
    have hM_le : M + b + 1 ≤ k_max := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 0 ≤ k_max ^ 2 := sq_nonneg k_max
    have h2 : 0 ≤ max 0 (k_max - a) := le_max_left _ _
    have h3 : k_max - b ≤ max 0 (k_max - b) := le_max_right _ _
    linarith
  have hcont : ContinuousOn mass (Set.Icc k_min k_max) := by
    have hne : ∀ x ∈ Set.Icc k_min k_max, x ≠ 0 := fun x hx =>
      ne_of_gt (lt_of_lt_of_le hkmin_pos hx.1)
    have hinv : ContinuousOn (fun x => 1 / x) (Set.Icc k_min k_max) :=
      continuousOn_const.div continuousOn_id hne
    have hm1 : ContinuousOn (fun x => max 0 (1 / x - 1 / a)) (Set.Icc k_min k_max) :=
      continuousOn_const.sup (hinv.sub continuousOn_const)
    have hm2 : ContinuousOn (fun x => max 0 (1 / x - 1 / b)) (Set.Icc k_min k_max) :=
      continuousOn_const.sup (hinv.sub continuousOn_const)
    have hd_cont : ContinuousOn d (Set.Icc k_min k_max) :=
      (continuousOn_const.sub hm1).sub hm2
    have hsq_cont : ContinuousOn (fun x => x ^ 2) (Set.Icc k_min k_max) :=
      (continuous_pow 2).continuousOn
    have hma_cont : ContinuousOn (fun x => max 0 (x - a)) (Set.Icc k_min k_max) :=
      continuousOn_const.sup (continuousOn_id.sub continuousOn_const)
    have hmb_cont : ContinuousOn (fun x => max 0 (x - b)) (Set.Icc k_min k_max) :=
      continuousOn_const.sup (continuousOn_id.sub continuousOn_const)
    exact ((hsq_cont.mul hd_cont).add hma_cont).add hmb_cont
  obtain ⟨k, hk_mem, hmass_k⟩ :=
    intermediate_value_Icc hk_minmax hcont ⟨hmass_min, hmass_max⟩
  refine ⟨k, ⟨lt_of_lt_of_le hkmin_pos hk_mem.1, ?_, hmass_k⟩, ?_⟩
  · have : d k_min ≤ d k := by
      rcases eq_or_lt_of_le hk_mem.1 with h_eq | h_lt
      · rw [← h_eq]
      · exact core_width_mono (a := a) (b := b) hkmin_pos h_lt
    dsimp [d] at hd_min this
    linarith
  · intro k' ⟨hk'_pos, hd_k', hmass_k'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (mass_branch_strictMono a b k' k ha hab hk'_pos hlt hd_k').2
      linarith
    · have hd_k : 0 ≤ d k := by
        rcases eq_or_lt_of_le hk_mem.1 with h_eq | h_lt
        · rw [← h_eq, hd_min]
        · exact le_trans hd_min.ge (core_width_mono (a := a) (b := b) hkmin_pos h_lt)
      have := (mass_branch_strictMono a b k k' ha hab (lt_of_lt_of_le hkmin_pos hk_mem.1) hgt hd_k).2
      linarith

/-- Exact closed-form benchmark infimum identities for `(1,1,1)`, `(1,1,6)`,
`(1/4,2,1/4)`, `(3,6,2)`, and `(1,4,4)`. -/
theorem exact_benchmark_roots :
    (let k : ℝ := 1
     let a : ℝ := 1
     let b : ℝ := 1
     0 ≤ 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b) ∧
     k ^ 2 * (1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)) +
       max 0 (k - a) + max 0 (k - b) = 1 ∧ 1 / (2 * k) = (1 / 2 : ℝ)) ∧
    (let k : ℝ := 2
     let a : ℝ := 1
     let b : ℝ := 1
     0 ≤ 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b) ∧
     k ^ 2 * (1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)) +
       max 0 (k - a) + max 0 (k - b) = 6 ∧ 1 / (2 * k) = (1 / 4 : ℝ)) ∧
    ((1 / 4 : ℝ) + 1 / 4 ≤ (2 : ℝ) / (1 + 2) ∧
     1 / ((1 / 4 : ℝ) + 1 / 4 + 2 / (1 + 2)) = (6 / 7 : ℝ)) ∧
    (let k : ℝ := 2
     let a : ℝ := 3
     let b : ℝ := 6
     0 ≤ 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b) ∧
     k ^ 2 * (1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)) +
       max 0 (k - a) + max 0 (k - b) = 2 ∧ 1 / (2 * k) = (1 / 4 : ℝ)) ∧
    (let k : ℝ := 2
     let a : ℝ := 1
     let b : ℝ := 4
     0 ≤ 1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b) ∧
     k ^ 2 * (1 - max 0 (1 / k - 1 / a) - max 0 (1 / k - 1 / b)) +
       max 0 (k - a) + max 0 (k - b) = 4 ∧ 1 / (2 * k) = (1 / 4 : ℝ)) := by
  norm_num

/-- Theorem 2 (Exact constant mean-square core identity): Averaging `exp(-2k|x-y|)`
over `[l, r]` (where `r` denotes the right endpoint `1 - r(k)`) against
`k dx + (1/2)(δ_l + δ_r)` evaluates identically to `1` for every `y ∈ [l, r]`. -/
theorem mean_square_constant_on_core
    (k l r y : ℝ) (hk : 0 < k) (_hlr : l ≤ r) (hyl : l ≤ y) (hyr : y ≤ r) :
    (∫ x in l..r, Real.exp (-2 * k * |x - y|) * k) +
      (1 / 2) * Real.exp (-2 * k * (y - l)) +
      (1 / 2) * Real.exp (-2 * k * (r - y)) = 1 := by
  have hk2 : (2 : ℝ) * k ≠ 0 := by positivity
  let f : ℝ → ℝ := fun x => Real.exp (-2 * k * |x - y|) * k
  have hf_cont : Continuous f := by fun_prop
  have h_split : (∫ x in l..r, f x) = (∫ x in l..y, f x) + (∫ x in y..r, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable l y) (hf_cont.intervalIntegrable y r)).symm
  have h_left : (∫ x in l..y, f x) = (1 / 2) * (1 - Real.exp (-2 * k * (y - l))) := by
    let F₁ : ℝ → ℝ := fun x => (1 / 2) * Real.exp (2 * k * (x - y))
    have hF₁ : ∀ x ∈ Set.uIcc l y, HasDerivAt F₁ (Real.exp (2 * k * (x - y)) * k) x := by
      intro x _
      have hd : HasDerivAt (fun x => 2 * k * (x - y)) (2 * k) x := by
        simpa using ((hasDerivAt_id x).sub_const y).const_mul (2 * k)
      convert (hd.exp.const_mul (1 / 2)) using 1
      ring
    have h_eq : Set.EqOn f (fun x => Real.exp (2 * k * (x - y)) * k) (Set.Icc l y) := by
      intro x hx
      dsimp [f]
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring_nf
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le hyl])]
    have hcont1 : Continuous (fun x => Real.exp (2 * k * (x - y)) * k) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ (hcont1.intervalIntegrable l y)]
    dsimp [F₁]
    have hexp0 : Real.exp (2 * k * (y - y)) = 1 := by simp
    rw [hexp0]
    have : 2 * k * (l - y) = -2 * k * (y - l) := by ring
    rw [this]
    ring
  have h_right : (∫ x in y..r, f x) = (1 / 2) * (1 - Real.exp (-2 * k * (r - y))) := by
    let F₂ : ℝ → ℝ := fun x => -(1 / 2) * Real.exp (-2 * k * (x - y))
    have hF₂ : ∀ x ∈ Set.uIcc y r, HasDerivAt F₂ (Real.exp (-2 * k * (x - y)) * k) x := by
      intro x _
      have hd : HasDerivAt (fun x => -2 * k * (x - y)) (-2 * k) x := by
        simpa using ((hasDerivAt_id x).sub_const y).const_mul (-2 * k)
      convert (hd.exp.const_mul (-(1 / 2))) using 1
      ring
    have h_eq : Set.EqOn f (fun x => Real.exp (-2 * k * (x - y)) * k) (Set.Icc y r) := by
      intro x hx
      dsimp [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [intervalIntegral.integral_congr (by rwa [Set.uIcc_of_le hyr])]
    have hcont2 : Continuous (fun x => Real.exp (-2 * k * (x - y)) * k) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ (hcont2.intervalIntegrable y r)]
    dsimp [F₂]
    have hexp0 : Real.exp (-2 * k * (y - y)) = 1 := by simp
    rw [hexp0]
    have : -2 * k * (r - y) = -2 * k * (r - y) := rfl
    ring
  dsimp [f] at h_split
  rw [h_split, h_left, h_right]
  ring

/-- Theorem 2 (Abstract averaged variational minimax bound): If a probability measure `ν`
averages competitor quadratic forms `Q_μ(x)` to `1/(2k) + ∫ Φ d(μ - μ₀)` where
`Φ ≤ C` everywhere, `Φ = C` `μ₀`-a.e., `Φ` is `μ`- and `μ₀`-integrable, `Q_μ` is
`ν`-integrable, `μ Set.univ = μ₀ Set.univ`, and `0 < Q_μ x` with
`(1/(2k))^2 / Q_μ x ≤ S` holds `ν`-a.e., then `1/(2k) ≤ S`. -/
theorem averaged_green_minimax
    (ν μ μ₀ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.IsFiniteMeasure μ₀]
    (hmass : μ Set.univ = μ₀ Set.univ)
    (C k S : ℝ) (hk : 0 < k)
    (Φ Q_μ : ℝ → ℝ)
    (hΦ_le : ∀ y : ℝ, Φ y ≤ C)
    (hΦ_eq : ∀ᵐ y ∂μ₀, Φ y = C)
    (hΦ_int_μ : MeasureTheory.Integrable Φ μ)
    (_hΦ_int_μ₀ : MeasureTheory.Integrable Φ μ₀)
    (hQ_int : MeasureTheory.Integrable Q_μ ν)
    (hS_bound : ∀ᵐ x ∂ν, 0 < Q_μ x ∧ (1 / (2 * k)) ^ 2 / Q_μ x ≤ S)
    (hAvg : ∫ x, Q_μ x ∂ν = 1 / (2 * k) + (∫ y, Φ y ∂μ - ∫ y, Φ y ∂μ₀)) :
    1 / (2 * k) ≤ S := by
  have hΦ_diff : ∫ y, Φ y ∂μ ≤ ∫ y, Φ y ∂μ₀ := by
    have h1 : ∫ y, Φ y ∂μ ≤ ∫ _y, C ∂μ :=
      MeasureTheory.integral_mono hΦ_int_μ (MeasureTheory.integrable_const C) hΦ_le
    have h2 : ∫ _y, C ∂μ = ∫ _y, C ∂μ₀ := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def, hmass]
    have h3 : ∫ _y, C ∂μ₀ = ∫ y, Φ y ∂μ₀ :=
      (MeasureTheory.integral_congr_ae hΦ_eq).symm
    linarith
  have hQ_le : ∫ x, Q_μ x ∂ν ≤ 1 / (2 * k) := by linarith
  by_contra hS_lt
  push Not at hS_lt
  have hS_pos : 0 < S := by
    have hne : ∃ x, 0 < Q_μ x ∧ (1 / (2 * k)) ^ 2 / Q_μ x ≤ S :=
      hS_bound.exists
    rcases hne with ⟨x, hQx, hSx⟩
    have : 0 < (1 / (2 * k)) ^ 2 / Q_μ x := by positivity
    linarith
  set c : ℝ := (1 / (2 * k)) ^ 2 / S
  have hc_gt : 1 / (2 * k) < c := by
    dsimp [c]
    rw [lt_div_iff₀ hS_pos]
    have h1 : 0 < 1 / (2 * k) := by positivity
    nlinarith
  have h_ae_ge : ∀ᵐ x ∂ν, c ≤ Q_μ x := by
    filter_upwards [hS_bound] with x hx
    dsimp [c]
    rw [div_le_iff₀ hS_pos]
    have hx2 := hx.2
    have hmul : (1 / (2 * k)) ^ 2 ≤ S * Q_μ x := by
      rwa [div_le_iff₀ hx.1] at hx2
    linarith
  have hint_c : ∫ _x, c ∂ν = c := by
    simp [MeasureTheory.integral_const, smul_eq_mul]
  have hint_le : c ≤ ∫ x, Q_μ x ∂ν := by
    rw [← hint_c]
    exact MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const c) hQ_int h_ae_ge
  linarith

/-- Theorem 3 (Central-spike peak bifurcation from formula (11)): Given the
peak formula `x_star` for symmetric Robin parameters `a > 0` and `M > 0`, when
`a < 2` the left peak hits `0` at the exact finite threshold `M_c(a) = 4 a^2 / (4 - a^2)`,
whereas when `a ≥ 2` it stays strictly in `(0, 1/2)` for every `M > 0`. -/
theorem central_spike_bifurcation
    (a M x_star : ℝ) (ha : 0 < a) (hM : 0 < M)
    (hx_star : x_star = max 0 (1 / 4 - 1 / (2 * a) + 1 / (2 * (M + 2 * a / (2 + a))))) :
    (a < 2 →
      (x_star = 0 ↔ 4 * a ^ 2 / (4 - a ^ 2) ≤ M) ∧
      (0 < x_star ↔ M < 4 * a ^ 2 / (4 - a ^ 2))) ∧
    (2 ≤ a →
      1 / 4 - 1 / (2 * a) < x_star ∧ 0 < x_star ∧ x_star < 1 / 2) := by
  set expr : ℝ := 1 / 4 - 1 / (2 * a) + 1 / (2 * (M + 2 * a / (2 + a)))
  have hx_def : x_star = max 0 expr := hx_star
  have hden : 0 < M + 2 * a / (2 + a) := by positivity
  constructor
  · intro ha2
    have h4a : 0 < 4 - a ^ 2 := by nlinarith
    have hdiff : 1 / 4 - 1 / (2 * a) = -(2 - a) / (4 * a) := by field_simp; ring
    have hexpr_iff : expr ≤ 0 ↔ 4 * a ^ 2 / (4 - a ^ 2) ≤ M := by
      dsimp [expr]
      rw [hdiff, neg_div, neg_add_le_iff_le_add, add_zero, one_div_le (by positivity) (by positivity)]
      have hid : (4 * a) / (2 * (2 - a)) - 2 * a / (2 + a) = 4 * a ^ 2 / (4 - a ^ 2) := by
        field_simp; ring
      have hdiv_eq : 1 / ((2 - a) / (4 * a)) = 2 * ((4 * a) / (2 * (2 - a))) := by
        field_simp
      constructor
      · intro h
        rw [hdiv_eq] at h
        linarith
      · intro h
        rw [hdiv_eq]
        linarith
    constructor
    · rw [hx_def, max_eq_left_iff]
      exact hexpr_iff
    · rw [hx_def, lt_max_iff]
      constructor
      · intro h
        rcases h with h0 | hpos
        · linarith
        · by_contra hle
          push Not at hle
          have := hexpr_iff.mpr hle
          linarith
      · intro hlt
        right
        by_contra hle
        push Not at hle
        have := hexpr_iff.mp hle
        linarith
  · intro ha2
    have h14 : 0 ≤ 1 / 4 - 1 / (2 * a) := by
      rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hterm : 0 < 1 / (2 * (M + 2 * a / (2 + a))) := by positivity
    have hexpr_gt : 1 / 4 - 1 / (2 * a) < expr := by dsimp [expr]; linarith
    have hexpr_pos : 0 < expr := lt_of_le_of_lt h14 hexpr_gt
    have hx_eq : x_star = expr := by rw [hx_def, max_eq_right hexpr_pos.le]
    rw [hx_eq]
    refine ⟨hexpr_gt, hexpr_pos, ?_⟩
    have hlt_inv : 1 / (2 * (M + 2 * a / (2 + a))) < 1 / (2 * (2 * a / (2 + a))) := by
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have h_exact : 1 / 4 - 1 / (2 * a) + 1 / (2 * (2 * a / (2 + a))) = 1 / 2 := by
      field_simp; ring
    dsimp [expr]
    linarith

end RobinSobolev
