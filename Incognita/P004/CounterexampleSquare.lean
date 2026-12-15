/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Counterexample
public import Mathlib.Analysis.SumIntegralComparisons

/-! # P004, Theorem `thm:counter`(ii): IMED misses the lower-bound constant under `y^(-2)` tails

Proof of the frozen statement `Incognita.Statements.P004.counter_square`
([INC-P004, Theorem `thm:counter`(ii)]): on `{a₁, a₂}` with `ν a₂ = δ_0`, `ν a₁ = P ∈ 𝒮` of mean
`m ∈ (0, 1)`, and `κ y^(-2) ≤ P(X ≤ -y) ≤ κ' y^(-2)` for `y ≥ y₀`, we have
`𝒦_inf(δ_0, m) = log (1/(1 - m))` and every IMED learner satisfies
`liminf_{T → ∞} E N₂(T) / log T ≥ 1 / log (1/(1 - m)) + κ / (4e)` (in eventual form).

The proof builds on the shared Steps 1–3 of `Incognita/P004/Counterexample.lean` and adds:
* `ae_eventually_pullCount_ge` ([INC-P004, Lemma `lem:explore`], almost surely in the array
  model) and its consequence in probability `tendsto_measureReal_pullCount_ge`;
* the tail-integral and harmonic/quadratic-sum bounds of Steps (5c)–(5d);
* `Incognita.P004.counter_square` (Step 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Bandits.ArrayModel
  LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P004

/-! ### Elementary tail-integral and sum bounds -/

/-- Lower tail-integral bound (Step 5c): if `P(X ≤ -y) ≥ κ y^(-2)` for `y ≥ y₀` and
`0 < y₀ ≤ v ≤ N`, then `∫ x, 1_{x ≤ -v} min (-x) N ∂P ≥ κ (1/v - 1/N)`. -/
lemma integral_indicator_min_ge {P : Measure ℝ} [IsProbabilityMeasure P]
    {κ y₀ v N : ℝ} (hy₀ : 0 < y₀) (hv : y₀ ≤ v) (hvN : v ≤ N)
    (htail : ∀ y, y₀ ≤ y → κ * y ^ (-2 : ℝ) ≤ P.real (Set.Iic (-y))) :
    κ * (1 / v - 1 / N) ≤
      ∫ x, (Set.Iic (-v)).indicator (fun x ↦ min (-x) N) x ∂P := by
  have hvpos : 0 < v := hy₀.trans_le hv
  have hNpos : 0 < N := hvpos.trans_le hvN
  set g : ℝ → ℝ := fun x ↦ max (min (-x) N - v) 0
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ le_max_right _ _
  have hg_le : ∀ x, g x ≤ N - v := fun x ↦
    max_le (sub_le_sub_right (min_le_right _ _) _) (sub_nonneg.2 hvN)
  have hg_int : Integrable g P := (integrable_const (N - v)).mono' (by fun_prop)
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  have hind_int : Integrable (fun x ↦ (Set.Iic (-v)).indicator (fun x ↦ min (-x) N) x) P := by
    refine (integrable_const N).mono'
      ((measurable_neg.min measurable_const).indicator measurableSet_Iic).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Iic (-v)
    · rw [Set.indicator_of_mem hx,
        Real.norm_of_nonneg (le_min (by linarith [Set.mem_Iic.1 hx]) hNpos.le)]
      exact min_le_right _ _
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hNpos.le
  have hpt : ∀ x, g x ≤ (Set.Iic (-v)).indicator (fun x ↦ min (-x) N) x := fun x ↦ by
    by_cases hx : x ∈ Set.Iic (-v)
    · rw [Set.indicator_of_mem hx]
      exact max_le (by linarith [Set.mem_Iic.1 hx])
        (le_min (by linarith [Set.mem_Iic.1 hx]) hNpos.le)
    · rw [Set.indicator_of_notMem hx]
      exact max_le (by linarith [min_le_left (-x) N, not_le.1 hx]) le_rfl
  have hset : ∀ t ∈ Set.Ioc 0 (N - v), {x | t ≤ g x} = Set.Iic (-(v + t)) := fun t ht ↦ by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, g, le_max_iff, not_le.2 ht.1, or_false,
      le_sub_iff_add_le, le_min_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith [ht.2]⟩⟩
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ κ * (v + t) ^ (-2 : ℝ)) (Set.Ioc 0 (N - v)) :=
    ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (ne_of_gt (by dsimp; linarith [ht.1])))).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
  have hmeas_int : IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ g x}) (Set.Ioc 0 (N - v)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (Antitone.measurable fun _ _ hst ↦
        measure_mono fun _ h ↦ hst.trans h).ennreal_toReal.aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hcalc : ∫ t in Set.Ioc 0 (N - v), κ * (v + t) ^ (-2 : ℝ) = κ * (1 / v - 1 / N) := by
    rw [← intervalIntegral.integral_of_le (sub_nonneg.2 hvN), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun y ↦ y ^ (-2 : ℝ)), add_zero, add_sub_cancel,
      integral_rpow (Or.inr ⟨by norm_num, fun h0 ↦ by
        rw [Set.uIcc_of_le hvN] at h0; linarith [h0.1]⟩)]
    have h1 : N ^ (-2 + 1 : ℝ) = 1 / N := by
      rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have h2 : v ^ (-2 + 1 : ℝ) = 1 / v := by
      rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [h1, h2]; ring
  calc κ * (1 / v - 1 / N)
      = ∫ t in Set.Ioc 0 (N - v), κ * (v + t) ^ (-2 : ℝ) := hcalc.symm
    _ ≤ ∫ t in Set.Ioc 0 (N - v), P.real {x | t ≤ g x} :=
          setIntegral_mono_on hrpow_int hmeas_int measurableSet_Ioc fun t ht ↦ by
            rw [hset t ht]; exact htail (v + t) (by linarith [ht.1])
    _ = ∫ x, g x ∂P :=
          (hg_int.integral_eq_integral_Ioc_meas_le (.of_forall hg_nn) (.of_forall hg_le)).symm
    _ ≤ ∫ x, (Set.Iic (-v)).indicator (fun x ↦ min (-x) N) x ∂P :=
          integral_mono hg_int hind_int hpt

/-- Upper tail-integral bound (Step 5d): if `P(X ≤ -y) ≤ κ' y^(-2)` for `y ≥ y₀` and
`0 < y₀ ≤ v`, then `∫ x, 1_{x ≤ -v} (-x) ∂P ≤ 2 κ' / v`. -/
lemma integral_indicator_neg_le {P : Measure ℝ} [IsProbabilityMeasure P] (hP : Integrable id P)
    {κ' y₀ v : ℝ} (hy₀ : 0 < y₀) (hv : y₀ ≤ v)
    (htail : ∀ y, y₀ ≤ y → P.real (Set.Iic (-y)) ≤ κ' * y ^ (-2 : ℝ)) :
    ∫ x, (Set.Iic (-v)).indicator (fun x ↦ -x) x ∂P ≤ 2 * κ' / v := by
  have hvpos : 0 < v := hy₀.trans_le hv
  set h : ℝ → ℝ := (Set.Iic (-v)).indicator fun x ↦ -x
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by
    dsimp only [h]
    by_cases hx : x ∈ Set.Iic (-v)
    · rw [Set.indicator_of_mem hx]; linarith [Set.mem_Iic.1 hx]
    · rw [Set.indicator_of_notMem hx]
  have hmeas_fn : Measurable fun t : ℝ ↦ P.real {x | t ≤ h x} :=
    (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h' ↦ hst.trans h').ennreal_toReal
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ h x}) (Set.Ioc 0 v) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      hmeas_fn.aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hrpow_Ioi : IntegrableOn (fun t : ℝ ↦ κ' * t ^ (-2 : ℝ)) (Set.Ioi v) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hvpos).const_mul κ'
  have hset_Ioc : ∀ t ∈ Set.Ioc 0 v, {x | t ≤ h x} = Set.Iic (-v) := fun t ht ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic, h]
    by_cases hx : x ≤ -v
    · rw [Set.indicator_of_mem hx]; exact ⟨fun _ ↦ hx, fun _ ↦ by linarith [ht.2]⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨fun h' ↦ absurd h' (not_le.2 ht.1), fun h' ↦ absurd h' hx⟩
  have hset_Ioi : ∀ t ∈ Set.Ioi v, {x | t ≤ h x} = Set.Iic (-t) := fun t ht ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic, h]
    by_cases hx : x ≤ -v
    · rw [Set.indicator_of_mem hx]; constructor <;> intro h' <;> linarith
    · rw [Set.indicator_of_notMem hx]
      exact ⟨fun h' ↦ absurd h' (not_le.2 (hvpos.trans ht)),
        fun h' ↦ absurd (by linarith [Set.mem_Ioi.1 ht]) hx⟩
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ h x}) (Set.Ioi v) := by
    refine hrpow_Ioi.mono' hmeas_fn.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg, hset_Ioi t ht]
    exact htail t (hv.trans (Set.mem_Ioi.1 ht).le)
  have hh_int : Integrable h P := hP.neg.indicator measurableSet_Iic
  rw [hh_int.integral_eq_integral_meas_le (.of_forall hh_nn),
    (Set.Ioc_union_Ioi_eq_Ioi hvpos.le).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi]
  have hpart1 : ∫ t in Set.Ioc 0 v, P.real {x | t ≤ h x} ≤ κ' / v := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hset_Ioc t ht],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hvpos.le, sub_zero]
    have hv2 : v ^ (-2 : ℝ) = (v ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le, Real.rpow_natCast]
    calc v * P.real (Set.Iic (-v)) ≤ v * (κ' * v ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (htail v hv) hvpos.le
      _ = κ' / v := by rw [hv2]; field_simp
  have hpart2 : ∫ t in Set.Ioi v, P.real {x | t ≤ h x} ≤ κ' / v :=
    calc ∫ t in Set.Ioi v, P.real {x | t ≤ h x}
        ≤ ∫ t in Set.Ioi v, κ' * t ^ (-2 : ℝ) :=
            setIntegral_mono_on hint_Ioi hrpow_Ioi measurableSet_Ioi fun t ht ↦ by
              rw [hset_Ioi t ht]; exact htail t (hv.trans (Set.mem_Ioi.1 ht).le)
      _ = κ' * ∫ t in Set.Ioi v, t ^ (-2 : ℝ) := integral_const_mul _ _
      _ = κ' * (-v ^ (-2 + 1 : ℝ) / (-2 + 1)) := by
            rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hvpos]
      _ = κ' / v := by rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

/-! ### Lemma `lem:explore`: a point mass is explored logarithmically often -/

section Explore

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
  [Nonempty α] [StandardBorelSpace α]

/-- Deterministic pathwise core of [INC-P004, Lemma `lem:explore`] (Steps 1–3): on a two-arm
array-model run where IMED minimizes the index, arm `a₂` rewards are `0`, and empirical means of
arm `a₁` from sample size `S₀` onwards are at most `m' ∈ (0, 1)`, if `N₂(T) < T / 2` and
`S₀ + 1 ≤ T / 2`, then `log (T / 2 - 1) ≤ N₂(T) log (1 / (1 - m')) + log N₂(T)`. -/
lemma log_sub_le_pullCount_of_empMean_le {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (hα : ∀ a, a = a₁ ∨ a = a₂)
    {alg : Algorithm Unit α ℝ} {ω : ProbSpace α ℝ}
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (hzero2 : ∀ l, ω.2 l a₂ = 0) {m' : ℝ} (hm'0 : 0 < m') (hm'1 : m' < 1) {S₀ T : ℕ}
    (hS₀T : S₀ + 1 ≤ T / 2) (hT4 : 4 ≤ T)
    (hmean : ∀ s, S₀ ≤ s → (∑ l ∈ range s, ω.2 l a₁) / (s : ℝ) ≤ m')
    (hN2_lt : (pullCount (action alg) a₂ T ω : ℝ) < (T : ℝ) / 2) :
    Real.log ((T : ℝ) / 2 - 1) ≤
      (pullCount (action alg) a₂ T ω : ℝ) * Real.log (1 / (1 - m')) +
        Real.log (pullCount (action alg) a₂ T ω : ℝ) := by
  have : Fintype α := Fintype.ofFinite α
  have huniv : (Finset.univ : Finset α) = {a₁, a₂} := by ext a; simp [hα a]
  have hcard : Fintype.card α = 2 := by rw [Fintype.card, huniv, Finset.card_pair h12]
  have hsumT : pullCount (action alg) a₁ T ω + pullCount (action alg) a₂ T ω = T := by
    have := sum_pullCount (A := action alg) (t := T) (ω := ω)
    rwa [huniv, Finset.sum_pair h12] at this
  have hN1_gt : (T : ℝ) / 2 < (pullCount (action alg) a₁ T ω : ℝ) := by
    have : (pullCount (action alg) a₁ T ω : ℝ) + (pullCount (action alg) a₂ T ω : ℝ) = (T : ℝ) := by
      exact_mod_cast hsumT
    linarith
  have hN1_ge2 : 2 ≤ pullCount (action alg) a₁ T ω := by
    have : (4 : ℝ) ≤ T := by exact_mod_cast hT4
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (pullCount (action alg) a₁ T ω : ℝ))
  have hinit1 : pullCount (action alg) a₁ 2 ω = 1 := hcard ▸ pullCount_card_eq_one hω a₁
  have hinit2 : pullCount (action alg) a₂ 2 ω = 1 := hcard ▸ pullCount_card_eq_one hω a₂
  set S := (Ico 2 T).filter fun t ↦ action alg t ω = a₁
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hno : ∀ t, 2 ≤ t → t < T → action alg t ω ≠ a₁ := fun t h1 h2 hA ↦
      notMem_empty t (hempty ▸ mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, hA⟩)
    have hconst : ∀ k, 2 + k ≤ T → pullCount (action alg) a₁ (2 + k) ω = 1 := fun k ↦ by
      induction k with
      | zero => intro _; simpa using hinit1
      | succ k ih =>
        intro hk
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pullCount_add_one,
          ite_eq_right (hno _ (by omega) (by omega))]
        exact ih (by omega)
    have hT1 := hconst (T - 2) (by omega)
    rw [Nat.add_sub_of_le (by omega : 2 ≤ T)] at hT1; omega
  set ℓ := S.max' hS
  have hℓS : ℓ ∈ S := Finset.max'_mem S hS
  have hℓ_range : 2 ≤ ℓ ∧ ℓ < T := mem_Ico.1 (mem_filter.1 hℓS).1
  have hAℓ : action alg ℓ ω = a₁ := (mem_filter.1 hℓS).2
  have hno_after : ∀ t, ℓ + 1 ≤ t → t < T → action alg t ω ≠ a₁ := fun t h1 h2 hA ↦
    not_le.2 (show ℓ < t by omega)
      (Finset.le_max' S t (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, h2⟩, hA⟩))
  have hN1_after : ∀ k, ℓ + 1 + k ≤ T →
      pullCount (action alg) a₁ (ℓ + 1 + k) ω = pullCount (action alg) a₁ (ℓ + 1) ω := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [show ℓ + 1 + (k + 1) = (ℓ + 1 + k) + 1 by omega, pullCount_add_one,
        ite_eq_right (hno_after _ (by omega) (by omega))]
      exact ih (by omega)
  have hN1_eq : pullCount (action alg) a₁ T ω = pullCount (action alg) a₁ ℓ ω + 1 := by
    have h1 := hN1_after (T - (ℓ + 1)) (by omega)
    rwa [Nat.add_sub_of_le (by omega : ℓ + 1 ≤ T), pullCount_add_one, ite_eq_left hAℓ] at h1
  have hN1ℓ_pos : 1 ≤ pullCount (action alg) a₁ ℓ ω := hinit1 ▸ pullCount_mono a₁ hℓ_range.1 ω
  have hN2ℓ_pos : 1 ≤ pullCount (action alg) a₂ ℓ ω := hinit2 ▸ pullCount_mono a₂ hℓ_range.1 ω
  have hN2ℓ_le : pullCount (action alg) a₂ ℓ ω ≤ pullCount (action alg) a₂ T ω :=
    pullCount_mono a₂ hℓ_range.2.le ω
  have hN1ℓ_ge_real : (T : ℝ) / 2 - 1 ≤ (pullCount (action alg) a₁ ℓ ω : ℝ) := by
    have : (pullCount (action alg) a₁ T ω : ℝ) = (pullCount (action alg) a₁ ℓ ω : ℝ) + 1 := by
      exact_mod_cast hN1_eq
    linarith
  have hN1ℓ_ge_S0 : S₀ ≤ pullCount (action alg) a₁ ℓ ω := by
    have hTdiv : (T / 2 : ℕ) ≤ pullCount (action alg) a₁ T ω := by
      have : (2 : ℝ) * ((T / 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.mul_div_le T 2
      exact_mod_cast (by linarith : ((T / 2 : ℕ) : ℝ) ≤ (pullCount (action alg) a₁ T ω : ℝ))
    omega
  have hm2 : empMean' ℓ (hist alg ω ℓ) a₂ = 0 := by rw [empMean'_hist_eq]; simp [hzero2]
  have hbest_le : imedBestMean ℓ (hist alg ω ℓ) ≤ m' :=
    ciSup_le fun a ↦ by
      rcases hα a with rfl | rfl
      · rw [empMean'_hist_eq]; exact hmean _ hN1ℓ_ge_S0
      · rw [hm2]; exact hm'0.le
  have hlog_nn : 0 ≤ Real.log (1 / (1 - m')) :=
    Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  have hD2_le : imedDiv ℓ (hist alg ω ℓ) a₂ ≤ ENNReal.ofReal (Real.log (1 / (1 - m'))) := by
    rw [imedDiv]
    by_cases hlead : empMean' ℓ (hist alg ω ℓ) a₂ = imedBestMean ℓ (hist alg ω ℓ)
    · rw [ite_eq_left hlead]; exact bot_le
    · rw [ite_eq_right hlead,
        imedKinf_hist_eq_dInf alg ω hN2ℓ_pos (fun l _ ↦ by rw [hzero2 l]; exact zero_le_one)]
      set n₂ := pullCount (action alg) a₂ ℓ ω
      have hPhat2 : ((n₂ : ℝ≥0∞)⁻¹ • ∑ l ∈ range n₂, Measure.dirac (ω.2 l a₂)) =
          Measure.dirac 0 := by
        have hsum : (∑ l ∈ range n₂, Measure.dirac (ω.2 l a₂)) = (n₂ : ℝ≥0∞) • Measure.dirac 0 := by
          simp [hzero2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
        rw [hsum, smul_smul, ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),
          one_smul]
      rw [hPhat2]
      exact (kinf_mono (dirac_mem_semiBoundedLaws zero_le_one) hbest_le).trans_eq
        (kinf_dirac_zero hm'0.le hm'1)
  have hI1_ge : ((Real.log (pullCount (action alg) a₁ ℓ ω : ℝ) : ℝ) : EReal) ≤
      imedIndex ℓ (hist alg ω ℓ) a₁ := by
    have hne : pullCount' ℓ (hist alg ω ℓ) a₁ ≠ 0 := by rw [← pullCount_action_eq]; omega
    rw [imedIndex, ite_eq_right hne, ← pullCount_action_eq]
    simpa using add_le_add (EReal.coe_ennreal_nonneg
      ((pullCount (action alg) a₁ ℓ ω : ℝ≥0∞) * imedDiv ℓ (hist alg ω ℓ) a₁)) le_rfl
  have hI2_le : imedIndex ℓ (hist alg ω ℓ) a₂ ≤
      (((pullCount (action alg) a₂ T ω : ℝ) * Real.log (1 / (1 - m')) +
          Real.log (pullCount (action alg) a₂ T ω : ℝ) : ℝ) : EReal) := by
    have hne : pullCount' ℓ (hist alg ω ℓ) a₂ ≠ 0 := by rw [← pullCount_action_eq]; omega
    rw [imedIndex, ite_eq_right hne, ← pullCount_action_eq, EReal.coe_add]
    refine add_le_add ?_ (EReal.coe_le_coe_iff.2 (Real.log_le_log (by exact_mod_cast hN2ℓ_pos)
      (by exact_mod_cast hN2ℓ_le)))
    have hmul : ((pullCount (action alg) a₂ ℓ ω : ℝ≥0∞) * imedDiv ℓ (hist alg ω ℓ) a₂) ≤
        ENNReal.ofReal ((pullCount (action alg) a₂ T ω : ℝ) * Real.log (1 / (1 - m'))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul' (by exact_mod_cast hN2ℓ_le) hD2_le
    calc (((pullCount (action alg) a₂ ℓ ω : ℝ≥0∞) * imedDiv ℓ (hist alg ω ℓ) a₂ : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal ((pullCount (action alg) a₂ T ω : ℝ) *
            Real.log (1 / (1 - m'))) : ℝ≥0∞) : EReal) := by exact_mod_cast hmul
      _ = (((pullCount (action alg) a₂ T ω : ℝ) * Real.log (1 / (1 - m')) : ℝ) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]
  have hlog_ineq :=
    EReal.coe_le_coe_iff.1 ((hI1_ge.trans (by simpa [hAℓ] using hω ℓ a₂)).trans hI2_le)
  have : (4 : ℝ) ≤ T := by exact_mod_cast hT4
  exact (Real.log_le_log (by linarith) hN1ℓ_ge_real).trans hlog_ineq

/-- [INC-P004, Lemma `lem:explore`], almost surely in the array model: in the setting of Theorem
`thm:counter`, with `m = m(ν a₁) ∈ (0, 1)`, `d⋆ = log (1 / (1 - m))` and `0 < ε < 1`, along almost
every run of an IMED learner in `arrayMeasure ν`, eventually `N₂(T) ≥ (1 - ε) log T / d⋆`. The
paper's Steps 1–4, with a fixed upper threshold `m' ∈ (m, 1)` of the empirical means of arm `a₁`
(from the strong law of large numbers) instead of the running supremum `m̄_T`.
-/
lemma ae_eventually_pullCount_ge {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (h1 : ν a₁ ∈ semiBoundedLaws) (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = Measure.dirac 0) {alg : Algorithm Unit α ℝ} (halg : IsIMED alg)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ω : ProbSpace α ℝ ∂(arrayMeasure ν),
      ∀ᶠ T : ℕ in atTop, (1 - ε) * Real.log T / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) ≤
        (pullCount (action alg) a₂ T ω : ℝ) := by
  have : Fintype α := Fintype.ofFinite α
  set m := ∫ x, id x ∂(ν a₁)
  set dStar := Real.log (1 / (1 - m))
  have hdStar_pos : 0 < dStar := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  -- Choose `m' ∈ (m, 1)` with `(1 - ε) * log (1 / (1 - m')) < dStar`
  have hcont_inv : ContinuousAt (fun x : ℝ ↦ 1 / (1 - x)) m :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
  have hcont : ContinuousAt (fun x : ℝ ↦ (1 - ε) * Real.log (1 / (1 - x))) m :=
    continuousAt_const.mul (hcont_inv.log (one_div_pos.2 (by linarith)).ne')
  obtain ⟨δ, hδpos, hδball⟩ := Metric.continuousAt_iff.1 hcont
    (dStar - (1 - ε) * dStar) (by nlinarith)
  set m' := min ((m + 1) / 2) (m + δ / 2)
  have hm_lt_m' : m < m' := lt_min (by linarith) (by linarith)
  have hm'0 : 0 < m' := hm0.trans hm_lt_m'
  have hm'1 : m' < 1 := (min_le_left _ _).trans_lt (by linarith)
  set d' := Real.log (1 / (1 - m'))
  have hd'_pos : 0 < d' := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  have hd'_lt : (1 - ε) * d' < dStar := by
    have hdist : dist m' m < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hm_lt_m')]
      linarith [min_le_right ((m + 1) / 2) (m + δ / 2)]
    have := hδball hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).2]
  -- Strong law of large numbers for arm `a₁` rewards
  have hSLLN : ∀ᵐ ω : ProbSpace α ℝ ∂(arrayMeasure ν),
      Tendsto (fun s : ℕ ↦ (∑ l ∈ range s, ω.2 l a₁) / (s : ℝ)) atTop (𝓝 m) := by
    have hX0_law := hasLaw_snd_apply_arrayMeasure ν 0 a₁
    have hint0 : Integrable (fun ω : ProbSpace α ℝ ↦ ω.2 0 a₁) (arrayMeasure ν) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hX0_law.aemeasurable).1
        (hX0_law.map_eq ▸ h1.2.2)
    have hindep : Pairwise
        (Function.onFun (· ⟂ᵢ[arrayMeasure ν] ·) fun l (ω : ProbSpace α ℝ) ↦ ω.2 l a₁) :=
      fun _ _ hij ↦ (iIndepFun_snd_apply_prod_streamMeasure
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).indepFun
        (i := (_, a₁)) (j := (_, a₁)) (by simp [hij])
    have hident : ∀ l, IdentDistrib (fun ω : ProbSpace α ℝ ↦ ω.2 l a₁)
        (fun ω : ProbSpace α ℝ ↦ ω.2 0 a₁) (arrayMeasure ν) (arrayMeasure ν) := fun l ↦
      (hasLaw_snd_apply_arrayMeasure ν l a₁).identDistrib hX0_law
    have hmean0 : ∫ ω : ProbSpace α ℝ, ω.2 0 a₁ ∂(arrayMeasure ν) = m := by
      have := integral_map hX0_law.aemeasurable measurable_id.aestronglyMeasurable
      rw [hX0_law.map_eq] at this
      exact this.symm
    simpa [hmean0] using strong_law_ae_real
      (fun l (ω : ProbSpace α ℝ) ↦ ω.2 l a₁) hint0 hindep hident
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log_div : ∀ᶠ T : ℕ in atTop, (1 - ε) * Real.log T / dStar ≤ (T : ℝ) / 2 := by
    have h0 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h1ε : 0 < 1 - ε := by linarith
    have hpos : (0 : ℝ) < dStar / (2 * (1 - ε)) := by positivity
    filter_upwards [h0.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with T hT hT1
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have h1 := (div_lt_iff₀ hTpos).1 hT
    rw [div_le_iff₀ hdStar_pos]
    have h2 : dStar / (2 * (1 - ε)) * (T : ℝ) * (1 - ε) = (T : ℝ) / 2 * dStar := by field_simp
    nlinarith
  have hev_log_sq : ∀ᶠ T : ℕ in atTop, (1 - ε) * Real.log T / dStar ≤ (Real.log T) ^ 2 := by
    filter_upwards [hlogT.eventually_ge_atTop (max 1 ((1 - ε) / dStar))] with T hT
    rw [sq, show (1 - ε) * Real.log T / dStar = (1 - ε) / dStar * Real.log T by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hT)
      (by linarith [le_trans (le_max_left _ _) hT])
  have hev_main : ∀ᶠ T : ℕ in atTop,
      (1 - ε) * Real.log T / dStar ≤
        (Real.log ((T : ℝ) / 2 - 1) - 2 * Real.log (Real.log T)) / d' := by
    have h1 : Tendsto (fun T : ℕ ↦ Real.log ((T : ℝ) / 2 - 1) / Real.log T) atTop (𝓝 1) := by
      have hsub : Tendsto (fun T : ℕ ↦ (1 / 2 : ℝ) - 1 / (T : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
        convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) using 1
        simp
      have hnum : Tendsto (fun T : ℕ ↦ Real.log (1 / 2 - 1 / (T : ℝ)))
          atTop (𝓝 (Real.log (1 / 2))) :=
        (Real.continuousAt_log (by norm_num)).tendsto.comp hsub
      have hcongr : (fun T : ℕ ↦ Real.log ((T : ℝ) / 2 - 1) / Real.log T) =ᶠ[atTop]
          fun T : ℕ ↦ 1 + Real.log (1 / 2 - 1 / (T : ℝ)) / Real.log T := by
        filter_upwards [eventually_ge_atTop 4] with T hT
        have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
        have hlogpos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
        have hpos2 : 0 < 1 / 2 - 1 / (T : ℝ) := by
          have : 1 / (T : ℝ) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT)
          linarith
        rw [show (T : ℝ) / 2 - 1 = (T : ℝ) * (1 / 2 - 1 / (T : ℝ)) by field_simp,
          Real.log_mul hTpos.ne' hpos2.ne', add_div, div_self hlogpos.ne']
      simpa using (tendsto_const_nhds.add (hnum.div_atTop hlogT)).congr' hcongr.symm
    have h2 : Tendsto (fun T : ℕ ↦ 2 * Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogT).const_mul 2
    have hlim : Tendsto (fun T : ℕ ↦
        (Real.log ((T : ℝ) / 2 - 1) - 2 * Real.log (Real.log T)) / Real.log T) atTop (𝓝 1) := by
      simpa [sub_div] using h1.sub h2
    filter_upwards [hlim.eventually (lt_mem_nhds ((div_lt_one hdStar_pos).2 hd'_lt)),
      eventually_ge_atTop 4] with T hT hT4
    have hlogpos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
    have hT' := (lt_div_iff₀ hlogpos).1 hT
    rw [div_le_div_iff₀ hdStar_pos hd'_pos]
    have heq : (1 - ε) * d' / dStar * Real.log T * dStar = (1 - ε) * Real.log T * d' := by
      field_simp
    nlinarith
  have hcard : Fintype.card α = 2 := by
    have huniv : (Finset.univ : Finset α) = {a₁, a₂} := by ext a; simp [hα a]
    rw [Fintype.card, huniv, Finset.card_pair h12]
  filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_eq_zero_of_dirac_zero h2, hSLLN]
    with ω hω hzero2 hlim
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hm_lt_m'))
  filter_upwards [eventually_ge_atTop (max 4 (2 * (S₀ + 1))), hev_log_div, hev_log_sq, hev_main]
    with T hT hdiv hsq hmain
  have hT4 : 4 ≤ T := le_trans (le_max_left _ _) hT
  have hS₀T : S₀ + 1 ≤ T / 2 := by
    have : 2 * (S₀ + 1) ≤ T := le_trans (le_max_right _ _) hT; omega
  by_cases hbig : min ((T : ℝ) / 2) ((Real.log T) ^ 2) ≤ (pullCount (action alg) a₂ T ω : ℝ)
  · exact (le_min hdiv hsq).trans hbig
  · push Not at hbig
    have hlt_half : (pullCount (action alg) a₂ T ω : ℝ) < (T : ℝ) / 2 := by
      by_contra hge; exact not_lt.2 ((min_le_left _ _).trans (not_lt.1 hge)) hbig
    have hlt_sq : (pullCount (action alg) a₂ T ω : ℝ) < (Real.log T) ^ 2 := by
      by_contra hge; exact not_lt.2 ((min_le_right _ _).trans (not_lt.1 hge)) hbig
    have hN2_pos : (0 : ℝ) < (pullCount (action alg) a₂ T ω : ℝ) := by
      have hinit2 : pullCount (action alg) a₂ 2 ω = 1 := hcard ▸ pullCount_card_eq_one hω a₂
      exact_mod_cast (hinit2 ▸ pullCount_mono a₂ (by omega) ω : 1 ≤ pullCount (action alg) a₂ T ω)
    have hlogN2 : Real.log (pullCount (action alg) a₂ T ω : ℝ) ≤ 2 * Real.log (Real.log T) := by
      calc Real.log (pullCount (action alg) a₂ T ω : ℝ)
          ≤ Real.log ((Real.log T) ^ 2) := Real.log_le_log hN2_pos hlt_sq.le
        _ = 2 * Real.log (Real.log T) := by rw [Real.log_pow]; norm_num
    have hcore := log_sub_le_pullCount_of_empMean_le h12 hα hω hzero2 hm'0 hm'1 hS₀T hT4
      (fun s hs ↦ (hS₀ s hs).le) hlt_half
    exact hmain.trans ((div_le_iff₀ hd'_pos).2 (by linarith))

/-- [INC-P004, Lemma `lem:explore`] In the setting of Theorem `thm:counter`, with
`m = m(ν a₁) ∈ (0, 1)`, `d⋆ = log (1 / (1 - m))`, and `0 < ε < 1`, the probability under
`arrayMeasure ν` that `N₂(T) ≥ (1 - ε) log T / d⋆` tends to `1` as `T → ∞`: dominated convergence
from `ae_eventually_pullCount_ge`. -/
lemma tendsto_measureReal_pullCount_ge {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (h1 : ν a₁ ∈ semiBoundedLaws) (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = Measure.dirac 0) {alg : Algorithm Unit α ℝ} (halg : IsIMED alg)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun T : ℕ ↦ (arrayMeasure ν).real
        {ω : ProbSpace α ℝ |
          (1 - ε) * Real.log T / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) ≤
            (pullCount (action alg) a₂ T ω : ℝ)})
      atTop (𝓝 1) := by
  have hae_ev := ae_eventually_pullCount_ge h12 hα h1 hm0 hm1 h2 halg hε0 hε1
  set m := ∫ x, id x ∂(ν a₁)
  set dStar := Real.log (1 / (1 - m))
  set G : ℕ → Set (ProbSpace α ℝ) := fun T ↦
    {ω | (1 - ε) * Real.log T / dStar ≤ (pullCount (action alg) a₂ T ω : ℝ)}
  have hG_meas : ∀ T, MeasurableSet (G T) := fun T ↦
    measurableSet_le measurable_const
      (measurable_from_top.comp (measurable_pullCount (measurable_action alg) a₂ T))
  have hEq : (fun T : ℕ ↦ (arrayMeasure ν).real (G T)) =
      fun T : ℕ ↦ ∫ ω, (G T).indicator (fun _ ↦ (1 : ℝ)) ω ∂(arrayMeasure ν) := by
    ext T; simpa using (integral_indicator_const (1 : ℝ) (μ := arrayMeasure ν) (hG_meas T)).symm
  rw [hEq]
  suffices Tendsto (fun T : ℕ ↦ ∫ ω, (G T).indicator (fun _ ↦ (1 : ℝ)) ω ∂(arrayMeasure ν))
      atTop (𝓝 (∫ _ : ProbSpace α ℝ, (1 : ℝ) ∂(arrayMeasure ν))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (.of_forall fun T ↦ (measurable_const.indicator (hG_meas T)).aestronglyMeasurable)
    (.of_forall fun T ↦ .of_forall fun ω ↦ by by_cases hω : ω ∈ G T <;> simp [Set.indicator, hω])
    (integrable_const 1) ?_
  filter_upwards [hae_ev] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hω] with T hT
  exact (Set.indicator_of_mem (show ω ∈ G T from hT) (fun _ ↦ (1 : ℝ))).symm

end Explore

/-! ### Theorem `thm:counter`(ii) (`counter_square`) -/

/-- [INC-P004, Theorem `thm:counter`(ii)] On `{a₁, a₂}` with `ν a₂ = δ_0`, `ν a₁ = P ∈ 𝒮` of mean
`m ∈ (0, 1)`, and two-sided `y^(-2)` lower tail `κ y^(-2) ≤ P(X ≤ -y) ≤ κ' y^(-2)` for `y ≥ y₀`,
we have `𝒦_inf(δ_0, m) = log (1 / (1 - m))` and every IMED learner satisfies
`liminf_{T → ∞} E N₂(T) / log T ≥ 1 / log (1 / (1 - m)) + κ / (4 e)` (in eventual form). -/
theorem counter_square {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {κ κ' y₀ : ℝ} (hκ : 0 < κ) (hκκ' : κ ≤ κ') (hy₀ : 0 < y₀)
    (htail : ∀ y, y₀ ≤ y → κ * y ^ (-2 : ℝ) ≤ (ν a₁).real (Set.Iic (-y)) ∧
      (ν a₁).real (Set.Iic (-y)) ≤ κ' * y ^ (-2 : ℝ)) :
    LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
        (MeasureTheory.Measure.dirac 0) (∫ x, id x ∂(ν a₁)) =
      ENNReal.ofReal (Real.log (1 / (1 - ∫ x, id x ∂(ν a₁)))) ∧
    ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsIMED alg →
      ∀ c : ℝ, c < 1 / Real.log (1 / (1 - ∫ x, id x ∂(ν a₁))) + κ / (4 * Real.exp 1) →
        ∀ᶠ T : ℕ in Filter.atTop, c * Real.log T ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  refine ⟨kinf_dirac_zero hm0.le hm1, fun alg halg c hc ↦ ?_⟩
  have : Fintype α := Fintype.ofFinite α
  have : DiscreteMeasurableSpace α := inferInstance
  have : StandardBorelSpace α := inferInstance
  have : Nonempty α := ⟨a₁⟩
  have h1_prob : IsProbabilityMeasure (ν a₁) := h1.1
  have hκ'_pos : 0 < κ' := hκ.trans_le hκκ'
  set m := ∫ x, id x ∂(ν a₁)
  set dStar := Real.log (1 / (1 - m))
  have hdStar_pos : 0 < dStar := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  set L := 1 / dStar + κ / (4 * Real.exp 1)
  have hLc : 0 < L - c := by linarith
  set ε := min (1 / 2 : ℝ) ((L - c) * dStar / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1ε : 0 < 1 - ε := by linarith
  have hc_lt : c < (1 - ε) / dStar + κ / (4 * Real.exp 1) := by
    have hdiv : ε / dStar ≤ (L - c) / 2 :=
      (div_le_iff₀ hdStar_pos).2 (by linarith [min_le_right (1 / 2 : ℝ) ((L - c) * dStar / 2)])
    have hsub : (1 - ε) / dStar + κ / (4 * Real.exp 1) = L - ε / dStar := by simp only [L]; ring
    linarith
  set μ := arrayMeasure ν
  set a : ℕ → ℝ := fun T ↦ (1 - ε) * Real.log T / dStar
  set m₀ : ℕ → ℕ := fun T ↦ ⌈2 * Real.exp 1 * a T⌉₊
  set C₁ := 2 * Real.exp 1 * (1 - ε) / dStar
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha_tendsto : Tendsto a atTop atTop :=
    (hlogT.const_mul_atTop h1ε).atTop_div_const hdStar_pos
  have hG_tendsto : Tendsto (fun T : ℕ ↦ μ.real
      {ω : ProbSpace α ℝ | a T ≤ (pullCount (action alg) a₂ T ω : ℝ)}) atTop (𝓝 1) :=
    tendsto_measureReal_pullCount_ge h12 hα h1 hm0 hm1 h2 halg hε0 hε1
  have hlog_div_T : Tendsto (fun T : ℕ ↦ Real.log T / (T : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  -- Eventual growth bounds on `T`, `a T`, `m₀ T`, and `g = T / 4`
  have hev_lin : ∀ {r₁ r₂ r₃ : ℝ}, 0 < r₃ →
      ∀ᶠ T : ℕ in atTop, r₁ * Real.log T + r₂ ≤ r₃ * (T : ℝ) := by
    intro r₁ r₂ r₃ hr₃
    have hlim : Tendsto (fun T : ℕ ↦ (r₁ * Real.log T + r₂) / (T : ℝ)) atTop (𝓝 0) := by
      simpa [add_div, mul_div_assoc] using
        (hlog_div_T.const_mul r₁).add
          ((tendsto_const_nhds (x := r₂)).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (gt_mem_nhds hr₃), eventually_ge_atTop 1] with T hT hT1
    exact ((div_lt_iff₀ (by exact_mod_cast (show 0 < T by omega))).1 hT).le
  have hev_m0_ge : ∀ᶠ T : ℕ in atTop, max 2 y₀ ≤ 2 * Real.exp 1 * a T :=
    (ha_tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.exp 1)).eventually_ge_atTop _
  have hev_m0_lt_g : ∀ᶠ T : ℕ in atTop, m₀ T < T / 4 := by
    filter_upwards [hev_lin (r₁ := C₁) (r₂ := 2) (r₃ := 1 / 8) (by norm_num), eventually_ge_atTop 8]
      with T hT hT8
    have hm0_le : (m₀ T : ℝ) < C₁ * Real.log T + 1 := by
      rw [show C₁ * Real.log T = 2 * Real.exp 1 * a T by simp only [a, C₁]; ring]
      have hlog_nn := Real.log_nonneg (show (1 : ℝ) ≤ T by exact_mod_cast (show 1 ≤ T by omega))
      exact Nat.ceil_lt_add_one (by dsimp only [a]; positivity)
    have hg8 : (T : ℝ) / 8 ≤ (T / 4 : ℕ) := by
      have : (T : ℝ) ≤ 8 * ((T / 4 : ℕ) : ℝ) := by exact_mod_cast (show T ≤ 8 * (T / 4) by omega)
      linarith
    exact_mod_cast (show (m₀ T : ℝ) < (T / 4 : ℕ) by linarith)
  have hev_rhs : ∀ᶠ T : ℕ in atTop,
      c * Real.log T ≤
        a T * μ.real {ω | a T ≤ (pullCount (action alg) a₂ T ω : ℝ)} +
          κ / (4 * Real.exp 1) * (Real.log ((T : ℝ) / 8 / (C₁ * Real.log T + 1)) - 1 / 2) -
          8 * κ' ^ 2 := by
    have hlogC : Tendsto (fun T : ℕ ↦ Real.log (C₁ * Real.log T + 1) / Real.log T) atTop (𝓝 0) := by
      have harg : Tendsto (fun T : ℕ ↦ C₁ * Real.log T + 1) atTop atTop :=
        (hlogT.const_mul_atTop hC₁_pos).atTop_add tendsto_const_nhds
      have hcomp : Tendsto (fun T : ℕ ↦ Real.log (C₁ * Real.log T + 1) / (C₁ * Real.log T + 1))
          atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp harg
      have hratio : Tendsto (fun T : ℕ ↦ (C₁ * Real.log T + 1) / Real.log T) atTop (𝓝 C₁) := by
        have h1 : Tendsto (fun T : ℕ ↦ C₁ + 1 / Real.log T) atTop (𝓝 C₁) := by
          convert (tendsto_const_nhds (x := C₁)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlogT) using 1
          simp
        refine h1.congr' ?_
        filter_upwards [hlogT.eventually_gt_atTop 0] with T hT
        rw [add_div, mul_div_cancel_right₀ _ hT.ne']
      refine (by simpa using hcomp.mul hratio : Tendsto (fun T : ℕ ↦
          Real.log (C₁ * Real.log T + 1) / (C₁ * Real.log T + 1) *
            ((C₁ * Real.log T + 1) / Real.log T)) atTop (𝓝 0)).congr' ?_
      filter_upwards [hlogT.eventually_gt_atTop 0] with T hT
      have : 0 < C₁ * Real.log T + 1 := by positivity
      field_simp
    have hterm2 : Tendsto (fun T : ℕ ↦
        (Real.log ((T : ℝ) / 8 / (C₁ * Real.log T + 1)) - 1 / 2) / Real.log T) atTop (𝓝 1) := by
      have hlim' : Tendsto (fun T : ℕ ↦ 1 - Real.log 8 / Real.log T -
          Real.log (C₁ * Real.log T + 1) / Real.log T - (1 / 2) / Real.log T) atTop (𝓝 1) := by
        simpa using (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogT)).sub hlogC).sub
          (tendsto_const_nhds.div_atTop hlogT))
      refine hlim'.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hlogT.eventually_gt_atTop 0] with T hT hlogpos
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
      have hCpos : 0 < C₁ * Real.log T + 1 := by positivity
      rw [Real.log_div (by positivity) hCpos.ne', Real.log_div hTpos.ne' (by norm_num)]
      field_simp
    have htotal : Tendsto (fun T : ℕ ↦
        (1 - ε) / dStar * μ.real {ω | a T ≤ (pullCount (action alg) a₂ T ω : ℝ)} +
          κ / (4 * Real.exp 1) *
            ((Real.log ((T : ℝ) / 8 / (C₁ * Real.log T + 1)) - 1 / 2) / Real.log T) -
          (8 * κ' ^ 2) / Real.log T) atTop (𝓝 ((1 - ε) / dStar + κ / (4 * Real.exp 1))) := by
      have h1 := hG_tendsto.const_mul ((1 - ε) / dStar)
      have h2 := hterm2.const_mul (κ / (4 * Real.exp 1))
      have h3 : Tendsto (fun T : ℕ ↦ (8 * κ' ^ 2) / Real.log T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogT
      simpa only [mul_one, sub_zero] using (h1.add h2).sub h3
    filter_upwards [htotal.eventually (lt_mem_nhds hc_lt), hlogT.eventually_gt_atTop 0]
      with T hT hlogpos
    refine (mul_le_mul_of_nonneg_right hT.le hlogpos.le).trans_eq ?_
    simp only [a]; field_simp
  -- Main eventual bound
  filter_upwards [eventually_ge_atTop 8,
    hev_lin (r₁ := c) (r₂ := 1 / 8) (r₃ := 1 / 8) (by norm_num),
    hev_lin (r₁ := 2 * (1 - ε) / dStar) (r₂ := 0) (r₃ := 1 / 2) (by norm_num),
    hev_m0_ge, hev_m0_lt_g, hev_rhs] with T hT8 hcase1_bnd h2a_bnd hm0_ge hm0_lt_g hrhs_bnd
  rw [integral_pullCount_eq_arrayMeasure alg ν a₂ T]
  rcases dichotomy_pullCount_half h12 hα alg ν T with hcase1 | hcase2
  · linarith
  · set h := T / 2
    set g := T / 4
    set m0 := m₀ T
    set n := g - m0
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hlogpos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
    have ha_nn : 0 ≤ a T := by dsimp only [a]; positivity
    have h2a_le : 2 * a T ≤ (T : ℝ) / 2 := by
      have : 2 * (1 - ε) / dStar * Real.log T + 0 = 2 * a T := by simp only [a]; ring
      linarith
    have hm0_2 : 2 ≤ m0 := by
      have : (2 : ℝ) ≤ (m0 : ℝ) := (le_trans (le_max_left _ _) hm0_ge).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hm0_y0 : y₀ ≤ (m0 : ℝ) := (le_trans (le_max_right _ _) hm0_ge).trans (Nat.le_ceil _)
    have hm0_ge_2ea : 2 * Real.exp 1 * a T ≤ (m0 : ℝ) := Nat.le_ceil _
    have hm0_lt_C : (m0 : ℝ) < C₁ * Real.log T + 1 := by
      rw [show C₁ * Real.log T = 2 * Real.exp 1 * a T by simp only [a, C₁]; ring]
      exact Nat.ceil_lt_add_one (by positivity)
    set G : Set (ProbSpace α ℝ) := {ω | a T ≤ (pullCount (action alg) a₂ T ω : ℝ)}
    set A : ℕ → Set (ProbSpace α ℝ) := fun m ↦ {ω | m + 1 ≤ pullCount (action alg) a₁ h ω}
    set B : ℕ → Set (ProbSpace α ℝ) := fun m ↦ {ω | ω.2 m a₁ ≤ -(m : ℝ)}
    set V : ℕ → ProbSpace α ℝ → ℝ := fun m ω ↦
      (A m ∩ B m).indicator (fun ω ↦ min (-ω.2 m a₁ / Real.exp 1) ((T : ℝ) / 2)) ω
    set U : ℕ → ProbSpace α ℝ → ℝ := fun m ω ↦ max (V m ω - a T) 0
    have hG_meas : MeasurableSet G :=
      measurableSet_le measurable_const
        (measurable_from_top.comp (measurable_pullCount (measurable_action alg) a₂ T))
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
      measurableSet_le measurable_const (measurable_pullCount (measurable_action alg) a₁ h)
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
      measurableSet_le (by fun_prop) measurable_const
    have hV_nn : ∀ m ω, 0 ≤ V m ω := fun m ω ↦ by
      dsimp only [V]
      by_cases hω : ω ∈ A m ∩ B m
      · rw [Set.indicator_of_mem hω]
        have hpos : 0 ≤ -ω.2 m a₁ := by
          linarith [show ω.2 m a₁ ≤ -(m : ℝ) from hω.2, Nat.cast_nonneg (α := ℝ) m]
        exact le_min (div_nonneg hpos (Real.exp_pos 1).le) (by positivity)
      · rw [Set.indicator_of_notMem hω]
    have hV_le_T : ∀ m ω, V m ω ≤ (T : ℝ) / 2 := fun m ω ↦ by
      dsimp only [V]
      by_cases hω : ω ∈ A m ∩ B m
      · rw [Set.indicator_of_mem hω]; exact min_le_right _ _
      · rw [Set.indicator_of_notMem hω]; positivity
    have hU_int : ∀ m, Integrable (U m) μ := fun m ↦
      (integrable_const ((T : ℝ) / 2)).mono'
        ((((((by fun_prop : Measurable fun ω : ProbSpace α ℝ ↦ -ω.2 m a₁).div_const _).min
          measurable_const).indicator ((hA_meas m).inter (hB_meas m))).sub measurable_const).max
          measurable_const).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hV_le_T m ω]) (by positivity))
    have hmin_int : ∀ j m, Integrable (fun ω ↦ min (U j ω) (U m ω)) μ := fun j m ↦
      (hU_int j).inf (hU_int m)
    have hpc2_int : Integrable (fun ω : ProbSpace α ℝ ↦ (pullCount (action alg) a₂ T ω : ℝ)) μ :=
      (integrable_const (T : ℝ)).mono'
        (measurable_from_top.comp
          (measurable_pullCount (measurable_action alg) a₂ T)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast pullCount_le a₂ T ω)
    have hνS : ∀ b, ν b ∈ semiBoundedLaws := fun b ↦ by
      rcases hα b with rfl | rfl
      · exact h1
      · rw [h2]; exact dirac_mem_semiBoundedLaws zero_le_one
    -- Steps (5a)–(5b): pathwise split and Lemma `lem:pairs`
    have h_ae : ∀ᵐ ω ∂μ,
        a T * G.indicator (fun _ ↦ (1 : ℝ)) ω +
          ((∑ k ∈ range n, U (m0 + k) ω) -
            ∑ k ∈ range n, ∑ j ∈ range k, min (U (m0 + j) ω) (U (m0 + k) ω)) ≤
          (pullCount (action alg) a₂ T ω : ℝ) := by
      filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_le_one_arrayMeasure hνS,
        ae_rewards_eq_zero_of_dirac_zero h2] with ω hω hle1 hzero2
      have hV_le_N2 : ∀ m, V m ω ≤ (pullCount (action alg) a₂ T ω : ℝ) := fun m ↦ by
        dsimp only [V]
        by_cases hωAB : ω ∈ A m ∩ B m
        · rw [Set.indicator_of_mem hωAB]
          exact min_div_exp_le_pullCount_of_jump h12 hα hω (fun l ↦ hle1 l a₁) hzero2
            hωAB.1 (by linarith [show ω.2 m a₁ ≤ -(m : ℝ) from hωAB.2])
        · rw [Set.indicator_of_notMem hωAB]; exact Nat.cast_nonneg _
      have hpairs := sum_sub_sum_min_le_fold_max (fun k ↦ U (m0 + k) ω) n
        (fun _ _ ↦ le_max_right _ _)
      have hsplit : a T * G.indicator (fun _ ↦ (1 : ℝ)) ω +
          (range n).fold max 0 (fun k ↦ U (m0 + k) ω) ≤ (pullCount (action alg) a₂ T ω : ℝ) := by
        by_cases hωG : ω ∈ G
        · rw [Set.indicator_of_mem hωG, mul_one]
          have hN2_ge : a T ≤ (pullCount (action alg) a₂ T ω : ℝ) := hωG
          have hfold : (range n).fold max 0 (fun k ↦ U (m0 + k) ω) ≤
              (pullCount (action alg) a₂ T ω : ℝ) - a T :=
            (Finset.fold_max_le _).2 ⟨sub_nonneg.2 hN2_ge, fun k _ ↦
              max_le (sub_le_sub_right (hV_le_N2 _) _) (sub_nonneg.2 hN2_ge)⟩
          linarith
        · rw [Set.indicator_of_notMem hωG, mul_zero, zero_add]
          have hN2_lt : (pullCount (action alg) a₂ T ω : ℝ) < a T := not_le.1 hωG
          exact ((Finset.fold_max_le 0).2 ⟨le_rfl, fun k _ ↦
            max_le (by linarith [hV_le_N2 (m0 + k)]) le_rfl⟩).trans (Nat.cast_nonneg _)
      linarith
    have hint_G : Integrable (fun ω ↦ a T * G.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hG_meas).const_mul _
    have hint_Usum : Integrable (fun ω ↦ ∑ k ∈ range n, U (m0 + k) ω) μ :=
      integrable_finsetSum _ fun k _ ↦ hU_int (m0 + k)
    have hint_minsum : Integrable
        (fun ω ↦ ∑ k ∈ range n, ∑ j ∈ range k, min (U (m0 + j) ω) (U (m0 + k) ω)) μ :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hmin_int (m0 + j) (m0 + k)
    have hE_ge : a T * μ.real G +
        ((∑ k ∈ range n, ∫ ω, U (m0 + k) ω ∂μ) -
          ∑ k ∈ range n, ∑ j ∈ range k, ∫ ω, min (U (m0 + j) ω) (U (m0 + k) ω) ∂μ) ≤
        ∫ ω, (pullCount (action alg) a₂ T ω : ℝ) ∂μ := by
      have hint_sub : Integrable (fun ω ↦ (∑ k ∈ range n, U (m0 + k) ω) -
          ∑ k ∈ range n, ∑ j ∈ range k, min (U (m0 + j) ω) (U (m0 + k) ω)) μ :=
        hint_Usum.sub hint_minsum
      have hint_lhs : Integrable (fun ω ↦ a T * G.indicator (fun _ ↦ (1 : ℝ)) ω +
          ((∑ k ∈ range n, U (m0 + k) ω) -
            ∑ k ∈ range n, ∑ j ∈ range k, min (U (m0 + j) ω) (U (m0 + k) ω))) μ :=
        hint_G.add hint_sub
      have h1 := integral_mono_ae hint_lhs hpc2_int h_ae
      have hIntG : ∫ ω, a T * G.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = a T * μ.real G := by
        rw [integral_const_mul, integral_indicator_const (1 : ℝ) hG_meas, smul_eq_mul, mul_one]
      rw [integral_add hint_G hint_sub, hIntG,
        integral_sub hint_Usum hint_minsum, integral_finsetSum _ fun k _ ↦ hU_int (m0 + k),
        integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hmin_int (m0 + j) (m0 + k),
        Finset.sum_congr rfl fun k _ ↦
          integral_finsetSum _ fun j _ ↦ hmin_int (m0 + j) (m0 + k)] at h1
      exact h1
    -- Step (5c): single-term lower bound
    have hsingle : ∀ k ∈ range n,
        κ / (4 * Real.exp 1) * (1 / ((m0 + k : ℕ) : ℝ) - 2 / (T : ℝ)) ≤
          ∫ ω, U (m0 + k) ω ∂μ := fun k hk ↦ by
      set m := m0 + k
      have hm_lt_g : m < g := by have := mem_range.1 hk; omega
      have hm_ge_m0 : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m0 ≤ m by omega)
      have hm_le_T2 : (m : ℝ) ≤ (T : ℝ) / 2 := by
        have : (2 : ℝ) * (m : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 2 * m ≤ T by omega)
        linarith
      set f₁ : ProbSpace α ℝ → ℝ := (A m).indicator fun _ ↦ (1 : ℝ)
      set φ₂ : ℝ → ℝ := (Set.Iic (-(m : ℝ))).indicator fun x ↦ min (-x) ((T : ℝ) / 2)
      set f₂ : ProbSpace α ℝ → ℝ := φ₂ ∘ fun ω ↦ ω.2 m a₁
      have hf₁_meas : Measurable f₁ := measurable_const.indicator (hA_meas m)
      have hφ₂_meas : Measurable φ₂ :=
        (measurable_neg.min measurable_const).indicator measurableSet_Iic
      have hf₂_meas : Measurable f₂ := hφ₂_meas.comp (by fun_prop)
      have hpt_U : ∀ ω, (1 / (2 * Real.exp 1)) * (f₁ ω * f₂ ω) ≤ U m ω := fun ω ↦ by
        by_cases hωAB : ω ∈ A m ∩ B m
        · have hB : ω.2 m a₁ ∈ Set.Iic (-(m : ℝ)) := hωAB.2
          rw [show f₁ ω = 1 from Set.indicator_of_mem hωAB.1 _,
            show f₂ ω = min (-ω.2 m a₁) ((T : ℝ) / 2) by
              simp [f₂, φ₂, Set.indicator_of_mem hB], one_mul]
          have hV_eq : V m ω = min (-ω.2 m a₁ / Real.exp 1) ((T : ℝ) / 2) :=
            Set.indicator_of_mem hωAB _
          have h2a_V : 2 * a T ≤ V m ω := by
            rw [hV_eq]; refine le_min ?_ h2a_le
            rw [le_div_iff₀ (Real.exp_pos 1)]; linarith [Set.mem_Iic.1 hB]
          have hmin_e : min (-ω.2 m a₁) ((T : ℝ) / 2) / Real.exp 1 ≤ V m ω := by
            rw [hV_eq]
            exact le_min (div_le_div_of_nonneg_right (min_le_left _ _) (Real.exp_pos 1).le)
              ((div_le_div_of_nonneg_right (min_le_right _ _) (Real.exp_pos 1).le).trans
                (div_le_self (by positivity) (Real.one_le_exp zero_le_one)))
          have hU_ge : V m ω / 2 ≤ U m ω :=
            (by linarith : V m ω / 2 ≤ V m ω - a T).trans (le_max_left _ _)
          calc (1 / (2 * Real.exp 1)) * min (-ω.2 m a₁) ((T : ℝ) / 2)
              = (min (-ω.2 m a₁) ((T : ℝ) / 2) / Real.exp 1) / 2 := by ring
            _ ≤ V m ω / 2 := by linarith
            _ ≤ U m ω := hU_ge
        · rcases not_and_or.1 hωAB with h1 | h2
          · rw [show f₁ ω = 0 from Set.indicator_of_notMem h1 _, zero_mul, mul_zero]
            exact le_max_right _ _
          · have hB : ω.2 m a₁ ∉ Set.Iic (-(m : ℝ)) := h2
            rw [show f₂ ω = 0 by simp [f₂, φ₂, Set.indicator_of_notMem hB], mul_zero, mul_zero]
            exact le_max_right _ _
      have hf₂_nn : ∀ ω, 0 ≤ f₂ ω := fun ω ↦ by
        dsimp only [f₂, φ₂, Function.comp]
        by_cases hB : ω.2 m a₁ ∈ Set.Iic (-(m : ℝ))
        · rw [Set.indicator_of_mem hB]
          exact le_min (by linarith [Set.mem_Iic.1 hB, Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        · rw [Set.indicator_of_notMem hB]
      have hf_prod_int : Integrable (fun ω ↦ (1 / (2 * Real.exp 1)) * (f₁ ω * f₂ ω)) μ := by
        refine (integrable_const ((1 / (2 * Real.exp 1)) * ((T : ℝ) / 2))).mono'
          (measurable_const.mul (hf₁_meas.mul hf₂_meas)).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        have hf₁_nn : 0 ≤ f₁ ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
        have hf₁_le : f₁ ω ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        have hf₂_le : f₂ ω ≤ (T : ℝ) / 2 := by
          dsimp only [f₂, φ₂, Function.comp]
          by_cases hB : ω.2 m a₁ ∈ Set.Iic (-(m : ℝ))
          · rw [Set.indicator_of_mem hB]; exact min_le_right _ _
          · rw [Set.indicator_of_notMem hB]; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hf₁_nn (hf₂_nn ω)))]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hf₂_nn ω]) (by positivity)
      have hind_f : f₁ ⟂ᵢ[μ] f₂ :=
        (indepFun_snd_apply_pullCount_ge alg ν a₁ m h).symm.comp measurable_id hφ₂_meas
      have hInt_f₁ : (1 / 2 : ℝ) ≤ ∫ ω, f₁ ω ∂μ := by
        have hEq1 : ∫ ω, f₁ ω ∂μ = μ.real (A m) := by
          simpa [f₁] using integral_indicator_const (1 : ℝ) (μ := μ) (hA_meas m)
        rw [hEq1]
        exact hcase2 m hm_lt_g
      have hInt_f₂ : κ * (1 / (m : ℝ) - 2 / (T : ℝ)) ≤ ∫ ω, f₂ ω ∂μ := by
        have hlaw := hasLaw_snd_apply_arrayMeasure ν m a₁
        have heq : ∫ ω, f₂ ω ∂μ = ∫ x, φ₂ x ∂(ν a₁) := by
          symm; rw [← hlaw.map_eq]
          exact integral_map hlaw.aemeasurable hφ₂_meas.aestronglyMeasurable
        rw [heq, show 2 / (T : ℝ) = 1 / ((T : ℝ) / 2) by ring]
        exact integral_indicator_min_ge hy₀ (hm0_y0.trans hm_ge_m0) hm_le_T2
          fun y hy ↦ (htail y hy).1
      calc κ / (4 * Real.exp 1) * (1 / (m : ℝ) - 2 / (T : ℝ))
          = (1 / (2 * Real.exp 1)) * ((1 / 2) * (κ * (1 / (m : ℝ) - 2 / (T : ℝ)))) := by ring
        _ ≤ (1 / (2 * Real.exp 1)) * ((∫ ω, f₁ ω ∂μ) * ∫ ω, f₂ ω ∂μ) :=
              mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hInt_f₂ (by norm_num)).trans
                (mul_le_mul_of_nonneg_right hInt_f₁ (integral_nonneg hf₂_nn))) (by positivity)
        _ = ∫ ω, (1 / (2 * Real.exp 1)) * (f₁ ω * f₂ ω) ∂μ := by
              rw [integral_const_mul, hind_f.integral_fun_mul_eq_mul_integral
                hf₁_meas.aestronglyMeasurable hf₂_meas.aestronglyMeasurable]
        _ ≤ ∫ ω, U m ω ∂μ := integral_mono hf_prod_int (hU_int m) hpt_U
    have hsum_single : κ / (4 * Real.exp 1) *
        (Real.log ((T : ℝ) / 8 / (C₁ * Real.log T + 1)) - 1 / 2) ≤
        ∑ k ∈ range n, ∫ ω, U (m0 + k) ω ∂μ := by
      have h1 : κ / (4 * Real.exp 1) *
          ((∑ k ∈ range n, 1 / ((m0 + k : ℕ) : ℝ)) - ∑ _k ∈ range n, (2 / (T : ℝ))) ≤
          ∑ k ∈ range n, ∫ ω, U (m0 + k) ω ∂μ := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum hsingle
      have hharm : Real.log ((g : ℝ) / (m0 : ℝ)) ≤ ∑ k ∈ range n, 1 / ((m0 + k : ℕ) : ℝ) := by
        rw [← Finset.sum_Ico_eq_sum_range (fun m ↦ 1 / (m : ℝ)) m0 g]
        have hm0_pos : (0 : ℝ) < m0 := by exact_mod_cast (show 0 < m0 by omega)
        have hanti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (m0 : ℝ) (g : ℝ)) :=
          fun x hx y _ hxy ↦ inv_anti₀ (hm0_pos.trans_le hx.1) hxy
        calc Real.log ((g : ℝ) / (m0 : ℝ))
            = ∫ x in (m0 : ℝ)..(g : ℝ), x⁻¹ :=
              (integral_inv (by
                rw [Set.uIcc_of_le (by exact_mod_cast hm0_lt_g.le)]
                exact fun h ↦ by linarith [h.1])).symm
          _ ≤ ∑ m ∈ Ico m0 g, (m : ℝ)⁻¹ := hanti.integral_le_sum_Ico hm0_lt_g.le
          _ = ∑ m ∈ Ico m0 g, 1 / (m : ℝ) := Finset.sum_congr rfl fun _ _ ↦ (one_div _).symm
      have hconst_sum : ∑ _k ∈ range n, (2 / (T : ℝ)) ≤ 1 / 2 := by
        simp only [Finset.sum_const, card_range, nsmul_eq_mul]
        have hn_le : (n : ℝ) ≤ (T : ℝ) / 4 := by
          have : (4 : ℝ) * (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 4 * n ≤ T by omega)
          linarith
        calc (n : ℝ) * (2 / (T : ℝ)) ≤ ((T : ℝ) / 4) * (2 / (T : ℝ)) :=
              mul_le_mul_of_nonneg_right hn_le (by positivity)
          _ = 1 / 2 := by field_simp; ring
      have hlog_ge :
          Real.log ((T : ℝ) / 8 / (C₁ * Real.log T + 1)) ≤ Real.log ((g : ℝ) / (m0 : ℝ)) := by
        have hg8 : (T : ℝ) / 8 ≤ (g : ℝ) := by
          have : (T : ℝ) ≤ 8 * (g : ℝ) := by exact_mod_cast (show T ≤ 8 * g by omega)
          linarith
        have hm0_pos : (0 : ℝ) < m0 := by exact_mod_cast (show 0 < m0 by omega)
        exact Real.log_le_log (by positivity) (div_le_div₀ (by positivity) hg8 hm0_pos hm0_lt_C.le)
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h1
    -- Step (5d): pair-term upper bound
    have hpair : ∀ k ∈ range n, ∀ j ∈ range k,
        ∫ ω, min (U (m0 + j) ω) (U (m0 + k) ω) ∂μ ≤
          (2 * κ' / ((m0 + j : ℕ) : ℝ)) * (κ' / ((m0 + k : ℕ) : ℝ) ^ 2) := fun k _ j hj ↦ by
      set mj := m0 + j; set mk := m0 + k
      have hne : mj ≠ mk := by have := mem_range.1 hj; omega
      have hmj_y0 : y₀ ≤ (mj : ℝ) := hm0_y0.trans (by exact_mod_cast (show m0 ≤ mj by omega))
      have hmk_y0 : y₀ ≤ (mk : ℝ) := hm0_y0.trans (by exact_mod_cast (show m0 ≤ mk by omega))
      set ψ₁ : ℝ → ℝ := (Set.Iic (-(mj : ℝ))).indicator fun x ↦ -x
      set ψ₂ : ℝ → ℝ := (Set.Iic (-(mk : ℝ))).indicator fun _ ↦ (1 : ℝ)
      set g₁ : ProbSpace α ℝ → ℝ := ψ₁ ∘ fun ω ↦ ω.2 mj a₁
      set g₂ : ProbSpace α ℝ → ℝ := ψ₂ ∘ fun ω ↦ ω.2 mk a₁
      have hψ₁_meas : Measurable ψ₁ := measurable_neg.indicator measurableSet_Iic
      have hψ₂_meas : Measurable ψ₂ := measurable_const.indicator measurableSet_Iic
      have hg₁_meas : Measurable g₁ := hψ₁_meas.comp (by fun_prop)
      have hg₂_meas : Measurable g₂ := hψ₂_meas.comp (by fun_prop)
      have hg₁_int : Integrable g₁ μ := by
        have hlaw := hasLaw_snd_apply_arrayMeasure ν mj a₁
        exact (integrable_map_measure hψ₁_meas.aestronglyMeasurable hlaw.aemeasurable).1
          (hlaw.map_eq ▸ h1.2.2.neg.indicator measurableSet_Iic)
      have hg_prod_int : Integrable (fun ω ↦ g₁ ω * g₂ ω) μ :=
        hg₁_int.mono (hg₁_meas.mul hg₂_meas).aestronglyMeasurable (.of_forall fun ω ↦ by
          have hg₂_le : |g₂ ω| ≤ 1 := by
            dsimp only [g₂, ψ₂, Function.comp]
            by_cases hB : ω.2 mk a₁ ∈ Set.Iic (-(mk : ℝ)) <;> simp [Set.indicator, hB]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) hg₂_le)
      have hpt_min : ∀ ω, min (U mj ω) (U mk ω) ≤ g₁ ω * g₂ ω := fun ω ↦ by
        by_cases hBmk : ω ∈ B mk
        · have hBmk' : ω.2 mk a₁ ∈ Set.Iic (-(mk : ℝ)) := hBmk
          rw [show g₂ ω = 1 by simp [g₂, ψ₂, Set.indicator_of_mem hBmk'], mul_one]
          refine ((min_le_left _ _).trans (max_le (sub_le_self _ ha_nn) (hV_nn mj ω))).trans ?_
          dsimp only [V]
          by_cases hAB : ω ∈ A mj ∩ B mj
          · have hBmj' : ω.2 mj a₁ ∈ Set.Iic (-(mj : ℝ)) := hAB.2
            rw [Set.indicator_of_mem hAB,
              show g₁ ω = -ω.2 mj a₁ by simp [g₁, ψ₁, Set.indicator_of_mem hBmj']]
            have hnn : 0 ≤ -ω.2 mj a₁ := by
              linarith [show ω.2 mj a₁ ≤ -(mj : ℝ) from hAB.2, Nat.cast_nonneg (α := ℝ) mj]
            exact (min_le_left _ _).trans (div_le_self hnn (Real.one_le_exp zero_le_one))
          · rw [Set.indicator_of_notMem hAB]
            by_cases hBmj : ω ∈ B mj
            · have hBmj' : ω.2 mj a₁ ∈ Set.Iic (-(mj : ℝ)) := hBmj
              rw [show g₁ ω = -ω.2 mj a₁ by simp [g₁, ψ₁, Set.indicator_of_mem hBmj']]
              linarith [show ω.2 mj a₁ ≤ -(mj : ℝ) from hBmj, Nat.cast_nonneg (α := ℝ) mj]
            · have hBmj' : ω.2 mj a₁ ∉ Set.Iic (-(mj : ℝ)) := hBmj
              rw [show g₁ ω = 0 by simp [g₁, ψ₁, Set.indicator_of_notMem hBmj']]
        · have hBmk' : ω.2 mk a₁ ∉ Set.Iic (-(mk : ℝ)) := hBmk
          have hV0 : V mk ω = 0 := Set.indicator_of_notMem (s := A mk ∩ B mk) (fun h' ↦ hBmk h'.2) _
          have hU0 : U mk ω = 0 := by simp [U, hV0, ha_nn]
          rw [hU0, min_eq_right (le_max_right _ _),
            show g₂ ω = 0 by simp [g₂, ψ₂, Set.indicator_of_notMem hBmk'], mul_zero]
      have hind_g : g₁ ⟂ᵢ[μ] g₂ :=
        ((iIndepFun_snd_apply_prod_streamMeasure
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).indepFun
          (i := (mj, a₁)) (j := (mk, a₁)) (by simp [hne])).comp hψ₁_meas hψ₂_meas
      have hInt_g₁ : ∫ ω, g₁ ω ∂μ ≤ 2 * κ' / (mj : ℝ) := by
        have hlaw := hasLaw_snd_apply_arrayMeasure ν mj a₁
        have heq : ∫ ω, g₁ ω ∂μ = ∫ x, ψ₁ x ∂(ν a₁) := by
          symm; rw [← hlaw.map_eq]
          exact integral_map hlaw.aemeasurable hψ₁_meas.aestronglyMeasurable
        rw [heq]
        exact integral_indicator_neg_le h1.2.2 hy₀ hmj_y0 fun y hy ↦ (htail y hy).2
      have hInt_g₂ : ∫ ω, g₂ ω ∂μ ≤ κ' / (mk : ℝ) ^ 2 := by
        have hlaw := hasLaw_snd_apply_arrayMeasure ν mk a₁
        have heq : ∫ ω, g₂ ω ∂μ = ∫ x, ψ₂ x ∂(ν a₁) := by
          symm; rw [← hlaw.map_eq]
          exact integral_map hlaw.aemeasurable hψ₂_meas.aestronglyMeasurable
        rw [heq, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
        have hmk_pos : (0 : ℝ) < mk := by exact_mod_cast (show 0 < mk by omega)
        have hpow : (mk : ℝ) ^ (-2 : ℝ) = ((mk : ℝ) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hmk_pos.le,
            Real.rpow_natCast]
        have hle := (htail mk hmk_y0).2; rwa [hpow, ← div_eq_mul_inv] at hle
      have hg₂_nn : 0 ≤ ∫ ω, g₂ ω ∂μ :=
        integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      calc ∫ ω, min (U mj ω) (U mk ω) ∂μ
          ≤ ∫ ω, g₁ ω * g₂ ω ∂μ := integral_mono (hmin_int mj mk) hg_prod_int hpt_min
        _ = (∫ ω, g₁ ω ∂μ) * ∫ ω, g₂ ω ∂μ :=
            hind_g.integral_fun_mul_eq_mul_integral
              hg₁_meas.aestronglyMeasurable hg₂_meas.aestronglyMeasurable
        _ ≤ (2 * κ' / (mj : ℝ)) * (κ' / (mk : ℝ) ^ 2) :=
            mul_le_mul hInt_g₁ hInt_g₂ hg₂_nn (by positivity)
    have hsum_pairs : ∑ k ∈ range n, ∑ j ∈ range k, ∫ ω, min (U (m0 + j) ω) (U (m0 + k) ω) ∂μ ≤
        8 * κ' ^ 2 := by
      set F : ℕ → ℕ → ℝ := fun j k ↦
        (2 * κ' / ((m0 + j : ℕ) : ℝ)) * (κ' / ((m0 + k : ℕ) : ℝ) ^ 2)
      have hswap : ∑ k ∈ range n, ∑ j ∈ range k, F j k =
          ∑ j ∈ range n, ∑ k ∈ Ico (j + 1) n, F j k := by
        calc _ = ∑ k ∈ range n, ∑ j ∈ range n, if j < k then F j k else 0 :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [← Finset.sum_filter]; congr 1; ext j
                have := mem_range.1 hk; simp; omega
          _ = ∑ j ∈ range n, ∑ k ∈ range n, if j < k then F j k else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter]; congr 1; ext k; simp; omega
      have hinner : ∀ j ∈ range n,
          ∑ k ∈ Ico (j + 1) n, F j k ≤ 4 * κ' ^ 2 * (((m0 + j : ℕ) : ℝ) ^ 2)⁻¹ := fun j _ ↦ by
        dsimp only [F]
        rw [← Finset.mul_sum]
        have hshift : ∑ k ∈ Ico (j + 1) n, (κ' / ((m0 + k : ℕ) : ℝ) ^ 2) =
            κ' * ∑ l ∈ Ioo (m0 + j) (m0 + n), ((l : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum, ← Finset.Ico_add_one_left_eq_Ioo]
          exact Finset.sum_bij (fun k _ ↦ m0 + k)
            (fun k hk ↦ mem_Ico.2 ⟨by have := mem_Ico.1 hk; omega, by have := mem_Ico.1 hk; omega⟩)
            (fun _ _ _ _ heq ↦ by omega)
            (fun l hl ↦ ⟨l - m0, mem_Ico.2 ⟨by have := mem_Ico.1 hl; omega,
              by have := mem_Ico.1 hl; omega⟩, by have := mem_Ico.1 hl; omega⟩)
            (fun _ _ ↦ by simp [div_eq_mul_inv])
        rw [hshift]
        have htail_sq : ∑ l ∈ Ioo (m0 + j) (m0 + n), ((l : ℝ) ^ 2)⁻¹ ≤ 2 / ((m0 + j : ℕ) : ℝ) :=
          (sum_Ioo_inv_sq_le (m0 + j) (m0 + n)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail_sq hκ'_pos.le)
          (by positivity : 0 ≤ 2 * κ' / ((m0 + j : ℕ) : ℝ))
        exact hmul.trans_eq (by ring)
      have houter : ∑ j ∈ range n, 4 * κ' ^ 2 * (((m0 + j : ℕ) : ℝ) ^ 2)⁻¹ ≤ 8 * κ' ^ 2 := by
        have hIoo : Ico m0 g = Ioo (m0 - 1) g := by
          rw [← Finset.Ico_add_one_left_eq_Ioo, Nat.sub_add_cancel (by omega)]
        rw [← Finset.mul_sum, ← Finset.sum_Ico_eq_sum_range (fun l ↦ ((l : ℝ) ^ 2)⁻¹) m0 g, hIoo]
        have hsq : ∑ l ∈ Ioo (m0 - 1) g, ((l : ℝ) ^ 2)⁻¹ ≤ 2 :=
          (sum_Ioo_inv_sq_le (m0 - 1) g).trans
            (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (m0 - 1)]))
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
      exact (Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ hpair k hk j hj).trans
        (hswap ▸ (Finset.sum_le_sum hinner).trans houter)
    linarith

end Incognita.P004
