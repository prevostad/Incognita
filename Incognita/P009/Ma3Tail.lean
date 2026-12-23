/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.ConcaveBoundary
public import Incognita.P009.CrossingProofs
public import Incognita.P009.Ma3NormalCost
public import LMLExplore.MeasureTheory.Integral.Layercake
public import Mathlib.Data.EReal.Operations

/-! # P009, `lem:ma3-tail`: the tail of the fall of the optimal index of `MA-3`

[INC-P009, Lemma `lem:ma3-tail`], for the fall `D = max_{1 ≤ k ≤ T} (-S'_k / k - b_k / √k)` of the
index of an optimal arm, as in the paper:

* `ma3_fall_split`: (o), `D ≤ max {D_p, D_b}`, from the lower envelope (`lower_le_ma3Level`);
* `ma3_fall_plateau`: (i), the counts `k ≤ n_p`, where the envelope is the plateau
  (`min_plateau_eq_of_le`): a union bound and `lem:2b-gauss`(a), (b);
* `ma3_fall_branch`: (ii), the counts `k > n_p`: `lem:blocks` (`concave_boundary_crossing`), and
  LMLExplore's layer cake bound `lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le`.
-/

@[expose] public section

open MeasureTheory Real Set Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- The truncated positive part `(X)_+ ∧ z` of a variable `X` in `EReal`: it is at most `z`, and
above `t ≥ 0` only if `X` is. -/
lemma toReal_min_max_mem {X : EReal} {z : ℝ} (hz : 0 < z) :
    0 ≤ (min (max X 0) (z : EReal)).toReal ∧ (min (max X 0) (z : EReal)).toReal ≤ z ∧
      ∀ t : ℝ, 0 ≤ t → t < (min (max X 0) (z : EReal)).toReal → (t : EReal) < X := by
  have h0 : (0 : EReal) ≤ min (max X 0) z := le_min (le_max_right _ _) (by exact_mod_cast hz.le)
  have hz' : min (max X 0) (z : EReal) ≤ z := min_le_right _ _
  have hcoe : ((min (max X 0) (z : EReal)).toReal : EReal) = min (max X 0) z :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top z) hz')
      (ne_bot_of_le_ne_bot EReal.zero_ne_bot h0)
  refine ⟨EReal.toReal_nonneg h0, by rwa [← EReal.coe_le_coe_iff, hcoe], fun t ht h ↦ ?_⟩
  rw [← EReal.coe_lt_coe_iff, hcoe] at h
  rcases lt_max_iff.1 (h.trans_le (min_le_left _ _)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_lt.2 (by exact_mod_cast ht))

/-- The walk below the boundary: for `k ≥ 1`, `x < -S / k - √(2 v / k)` gives
`S ≤ -√(2 k v) - x k`. -/
lemma walk_le_of_lt_fall {k : ℕ} (hk : 1 ≤ k) {S v x : ℝ} (h : x < -(S / k) - √(2 * v / k)) :
    S ≤ -√(2 * k * v) - x * k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : √(2 * k * v) = √(2 * v / k) * k := by
    rw [show 2 * (k : ℝ) * v = 2 * v / k * k ^ 2 by field_simp, sqrt_mul' _ (sq_nonneg _),
      sqrt_sq hk0.le]
  have h2 : S = S / k * k := by field_simp
  rw [h1, h2]
  nlinarith

/-- (M3): for `ℓ > c` and `0 < k ≤ n_p = T / (k_M K (e^{ℓ - c} - 1))`, the lower envelope
`min {ℓ, c + log (1 + T / (k_M K k))}` is `ℓ`. -/
lemma min_plateau_eq_of_le {kM c ℓ : ℝ} {K T : ℕ} (hkM : 0 < kM) (hK : 1 ≤ K) (hℓ : c < ℓ)
    {k : ℝ} (hk : 0 < k) (hkn : k ≤ T / (kM * K * (exp (ℓ - c) - 1))) :
    min ℓ (c + log (1 + T / (kM * K * k))) = ℓ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have he : 0 < exp (ℓ - c) - 1 := by linarith [add_one_le_exp (ℓ - c)]
  refine min_eq_left ?_
  have h : exp (ℓ - c) ≤ 1 + T / (kM * K * k) := by
    rw [le_div_iff₀ (by positivity)] at hkn
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith
  have := (le_log_iff_exp_le (by positivity)).2 h
  linarith

/-- The plateau of `MA-3` is above `c_M`. -/
lemma lt_ma3Plateau (cM y : ℝ) (T : ℕ) : cM < ma3Plateau cM y T :=
  lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- **[INC-P009, Lemma `lem:ma3-tail`(o)]**: the fall `D` of the index of an optimal arm of `MA-3`
is at most `max {D_p, D_b}`, the falls of the lower envelope at the counts `k ≤ n_p` and
`n_p < k ≤ T`. It holds for every sequence `ξ`; the hypotheses on `ξ`, `c_M` and `y` are not
used. -/
@[nolint unusedArguments]
theorem ma3_fall_split {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (_hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (_hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (_hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (_hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (_hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let b : ℕ → ℝ := fun k ↦ √(2 * Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T k)
    let Λlo : ℝ → ℝ := fun n ↦ min ℓT (cM + Real.log (1 + T / (kM * K * n)))
    let np : ℝ := T / (kM * K * (Real.exp (ℓT - cM) - 1))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let term : ℕ → Ω → ℝ := fun k ω ↦ -(S k ω / k) - √(2 * Λlo k / k)
    let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T, (-(S k ω / k) - b k / √(k : ℝ))
    let Dp : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ np}, (term k ω : EReal)
    let Db : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | np < k ∧ k ≤ T}, (term k ω : EReal)
    ∀ᵐ ω ∂ℙ, (D ω : EReal) ≤ max (Dp ω) (Db ω) := by
  intro ℓT b Λlo np S term D Dp Db
  refine ae_of_all _ fun ω ↦ ?_
  have : Nonempty (Finset.Icc 1 T) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩⟩
  obtain ⟨⟨k, hk⟩, hkD⟩ :=
    exists_eq_ciSup_of_finite (f := fun k : Finset.Icc 1 T ↦ -(S k ω / k) - b k / √(k : ℝ))
  obtain ⟨hk1, hkT⟩ := Finset.mem_Icc.1 hk
  have hterm : (D ω : EReal) ≤ term k ω := by
    rw [EReal.coe_le_coe_iff]
    change (⨆ k : Finset.Icc 1 T, (-(S k ω / k) - b k / √(k : ℝ))) ≤ _
    rw [← hkD]
    simp only [term, b]
    rw [sqrt_div' _ (Nat.cast_nonneg k)]
    have h : √(2 * Λlo k) ≤ √(2 * ma3Level kM cM γ Y₀ y ϑ K T k) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left (lower_le_ma3Level hkM hγ hY₀ hϑ.1 k) zero_le_two)
    gcongr
  refine hterm.trans ?_
  rcases le_or_gt (k : ℝ) np with h | h
  · exact le_max_of_le_left (le_iSup₂ (f := fun k _ ↦ (term k ω : EReal)) k ⟨hk1, h⟩)
  · exact le_max_of_le_right (le_iSup₂ (f := fun k _ ↦ (term k ω : EReal)) k ⟨h, hkT⟩)

/-- **[INC-P009, Lemma `lem:ma3-tail`(i)]**: the fall `D_p` of the lower envelope at the counts
`k ≤ n_p`, where it is the plateau: with `b = √(2 ℓ_T)`, `F = T φ(b) / b³` and
`χ(u) = (u²/2 + u + 1) e^{-u}`, `T x² P(D_p > x) ≤ 2 F χ(b x)` and
`E[(D_p)_+ ∧ z] ≤ z n_p φ(b) / b`. -/
@[nolint unusedArguments]
theorem ma3_fall_plateau {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (_hγ : 0 ≤ γ) (_hY₀ : 0 ≤ Y₀) (_hϑ : ϑ ∈ Set.Icc 0 1)
    (_hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λlo : ℝ → ℝ := fun n ↦ min ℓT (cM + Real.log (1 + T / (kM * K * n)))
    let np : ℝ := T / (kM * K * (Real.exp (ℓT - cM) - 1))
    let bT : ℝ := √(2 * ℓT)
    let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
    let F : ℝ := T * φ bT / bT ^ 3
    let χ : ℝ → ℝ := fun u ↦ (u ^ 2 / 2 + u + 1) * Real.exp (-u)
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let term : ℕ → Ω → ℝ := fun k ω ↦ -(S k ω / k) - √(2 * Λlo k / k)
    let Dp : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ np}, (term k ω : EReal)
    ENNReal.ofReal (T * x ^ 2) * ℙ {ω | (x : EReal) < Dp ω} ≤
        ENNReal.ofReal (2 * F * χ (bT * x)) ∧
      ∫ ω, (min (max (Dp ω) 0) (z : EReal)).toReal ∂ℙ ≤ z * np * φ bT / bT := by
  intro ℓT Λlo np bT φ F χ S term Dp
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hℓT : 0 < ℓT := ma3Plateau_pos hcM y T
  have hb : 0 < bT := sqrt_pos.2 (by positivity)
  have he : 0 < exp (ℓT - cM) - 1 := by
    linarith [add_one_le_exp (ℓT - cM), lt_ma3Plateau cM y T]
  have hnp : 0 ≤ np := by positivity
  have hφ : 0 ≤ φ bT := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 bT
  -- on the plateau, the walk is below `-b √k - t k`
  have hsub : ∀ (t : ℝ) (ω : Ω), (t : EReal) < Dp ω →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ np ∧ S k ω ≤ -t * k - bT * √(k : ℝ) := by
    intro t ω h
    simp only [Dp, lt_iSup_iff] at h
    obtain ⟨k, ⟨hk1, hkn⟩, h⟩ := h
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    refine ⟨k, hk1, hkn, ?_⟩
    have h1 := walk_le_of_lt_fall hk1 (EReal.coe_lt_coe_iff.1 h)
    have h2 : Λlo k = ℓT := min_plateau_eq_of_le hkM hK1 (lt_ma3Plateau cM y T) hk0 hkn
    rw [h2, show 2 * (k : ℝ) * ℓT = 2 * ℓT * k by ring, sqrt_mul' _ hk0.le] at h1
    linarith
  constructor
  · obtain ⟨-, h2⟩ := (gauss_tail_sums hb).2 x hx T (by omega)
    have h1 : ℙ {ω | (x : EReal) < Dp ω} ≤
        ENNReal.ofReal (∑' n : ℕ, cdf (gaussianReal 0 1) (-(bT + x * √((n : ℝ) + 1)))) := by
      refine (measure_mono fun ω hω ↦ ?_ : _ ≤ ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
        ∑ i ∈ Finset.range n, ξ i ω ≤ -x * n - bT * √(n : ℝ)}).trans ?_
      · obtain ⟨k, hk1, -, h⟩ := hsub x ω hω
        exact ⟨k, hk1, h⟩
      · rw [← ofReal_measureReal (measure_ne_top _ _)]
        simpa only [neg_add'] using ENNReal.ofReal_le_ofReal
          (measureReal_exists_crossing_le_tsum hξind hξ bT hx)
    calc _ ≤ ENNReal.ofReal (T * x ^ 2) * _ := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (h2.trans_eq (by simp only [F, χ, φ]; ring))
  · -- `E[(D_p)_+ ∧ z] ≤ z P(D_p > 0)`, and a union bound over the counts `k ≤ n_p`
    have hP0 : ℙ {ω | (0 : EReal) < Dp ω} ≤ ENNReal.ofReal (np * (φ bT / bT)) := by
      calc _ ≤ ℙ (⋃ k ∈ Finset.Icc 1 ⌊np⌋₊, {ω | S k ω ≤ -(bT * √(k : ℝ))}) := by
            refine measure_mono fun ω hω ↦ ?_
            obtain ⟨k, hk1, hkn, h⟩ := hsub 0 ω (by exact_mod_cast hω)
            exact mem_iUnion₂.2 ⟨k, Finset.mem_Icc.2 ⟨hk1, Nat.le_floor hkn⟩, by
              simpa using h⟩
        _ ≤ ∑ k ∈ Finset.Icc 1 ⌊np⌋₊, ℙ {ω | S k ω ≤ -(bT * √(k : ℝ))} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 ⌊np⌋₊, ENNReal.ofReal (φ bT / bT) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
            have hs : 0 < √(k : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk1)
            rw [← ofReal_measureReal (measure_ne_top _ _),
              measureReal_sum_range_le hξind hξ hk1, neg_div, mul_div_cancel_right₀ _ hs.ne']
            exact ENNReal.ofReal_le_ofReal (cdf_neg_le_gaussianPDFReal_div hb)
        _ = ENNReal.ofReal (⌊np⌋₊ * (φ bT / bT)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ _ := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (Nat.floor_le hnp) (by positivity))
    set Y : Ω → ℝ := fun ω ↦ (min (max (Dp ω) 0) (z : EReal)).toReal
    have hY := fun ω ↦ toReal_min_max_mem (X := Dp ω) hz
    have hRHS : 0 ≤ z * np * φ bT / bT := by positivity
    by_cases hm : AEStronglyMeasurable Y ℙ
    swap
    · rw [integral_undef fun h ↦ hm h.aestronglyMeasurable]
      exact hRHS
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (hY ω).1) hm]
    refine ENNReal.toReal_le_of_le_ofReal hRHS ?_
    -- the set `{Y > 0}` need not be measurable: a measurable set that contains it
    set E := toMeasurable ℙ {ω | (0 : EReal) < Dp ω}
    calc ∫⁻ ω, ENNReal.ofReal (Y ω) ∂ℙ ≤ ∫⁻ ω, E.indicator (fun _ ↦ ENNReal.ofReal z) ω ∂ℙ := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ E
          · rw [indicator_of_mem hω]
            exact ENNReal.ofReal_le_ofReal (hY ω).2.1
          · rw [indicator_of_notMem hω, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
            by_contra h
            exact hω (subset_toMeasurable _ _
              (by exact_mod_cast (hY ω).2.2 0 le_rfl (not_le.1 h)))
      _ = ENNReal.ofReal z * ℙ {ω | (0 : EReal) < Dp ω} := by
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
      _ ≤ ENNReal.ofReal z * ENNReal.ofReal (np * (φ bT / bT)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hz.le]; congr 1; ring

/-- **[INC-P009, Lemma `lem:ma3-tail`(ii)]**: the fall `D_b` of the lower envelope at the counts
`n_p < k ≤ T`: `T x² P(D_b > x) ≤ 62 k_M K e^{-c_M}` (`lem:blocks` at the plateau) and
`E[(D_b)_+ ∧ z] ≤ 2 √(62 k_M K e^{-c_M} / T)`. -/
@[nolint unusedArguments]
theorem ma3_fall_branch {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (_hγ : 0 ≤ γ) (_hY₀ : 0 ≤ Y₀) (_hϑ : ϑ ∈ Set.Icc 0 1)
    (_hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λlo : ℝ → ℝ := fun n ↦ min ℓT (cM + Real.log (1 + T / (kM * K * n)))
    let np : ℝ := T / (kM * K * (Real.exp (ℓT - cM) - 1))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let term : ℕ → Ω → ℝ := fun k ω ↦ -(S k ω / k) - √(2 * Λlo k / k)
    let Db : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | np < k ∧ k ≤ T}, (term k ω : EReal)
    ENNReal.ofReal (T * x ^ 2) * ℙ {ω | (x : EReal) < Db ω} ≤
        ENNReal.ofReal (62 * kM * K * Real.exp (-cM)) ∧
      ∫ ω, (min (max (Db ω) 0) (z : EReal)).toReal ∂ℙ ≤
        2 * √(62 * kM * K * Real.exp (-cM) / T) := by
  intro ℓT Λlo np S term Db
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hℓ := lt_ma3Plateau cM y T
  have he : 0 < exp (ℓT - cM) - 1 := by linarith [add_one_le_exp (ℓT - cM)]
  have hnp : 0 ≤ np := by positivity
  have h1 : ∀ t : ℝ, 0 < t → ENNReal.ofReal (T * t ^ 2) * ℙ {ω | (t : EReal) < Db ω} ≤
      ENNReal.ofReal (62 * kM * K * exp (-cM)) := by
    intro t ht
    refine le_trans ?_ (concave_boundary_crossing hkM hK hcM hT hℓ hξ hξind ht)
    gcongr
    intro hω
    simp only [mem_ofPred_eq, Db, lt_iSup_iff] at hω
    obtain ⟨k, ⟨hkn, -⟩, h⟩ := hω
    have hk1 : 1 ≤ k := by exact_mod_cast hnp.trans_lt hkn
    exact ⟨k, hkn, walk_le_of_lt_fall hk1 (EReal.coe_lt_coe_iff.1 h)⟩
  refine ⟨h1 x hx, ?_⟩
  have hY := fun ω ↦ toReal_min_max_mem (X := Db ω) hz
  by_cases hm : AEStronglyMeasurable (fun ω ↦ (min (max (Db ω) 0) (z : EReal)).toReal) ℙ
  swap
  · rw [integral_undef fun h ↦ hm h.aestronglyMeasurable]
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ (hY ω).1) hm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_ofReal_le_two_mul_sqrt_of_measure_lt_le hm.aemeasurable (by positivity)
      fun t ht ↦ ?_)
  have hsub : {ω | t < (min (max (Db ω) 0) (z : EReal)).toReal} ⊆ {ω | (t : EReal) < Db ω} :=
    fun ω hω ↦ (hY ω).2.2 t ht.le hω
  refine (measure_mono hsub).trans ?_
  have hTt : 0 < T * t ^ 2 := by positivity
  rw [div_div, ENNReal.ofReal_div_of_pos hTt, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hTt).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1 t ht

end Incognita.P009
