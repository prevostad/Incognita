/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.LowerBound
public import Incognita.P004.UpperBound
public import Incognita.StochasticBandits.UCB

/-! # P004, Corollary `cor:optimal`: asymptotic optimality of IMED on `ℳ_r`

Proofs of the four remaining frozen statements of [INC-P004, Corollary `cor:optimal`]:

* `Incognita.P004.imed_limsup` (`cor:optimal`(a)): under the assumptions of Theorem `thm:main`,
  `limsup_{T → ∞} E N_i(T) / log T ≤ 1 / 𝒦_inf(ν_i, m⋆)` (eventual form);
* `Incognita.P004.imed_isConsistent` (`cor:optimal`(b)): for `r ≥ 2`, IMED is consistent and
  uniformly fast convergent on `ℳ_r`;
* `Incognita.P004.imed_tendsto_pullCount` (`cor:optimal`(b)): for `r ≥ 2`, `ν ∈ ℳ_r^α` and a
  suboptimal arm `i`, `E N_i(T) / log T → 1 / 𝒦_inf(ν_i, m⋆)` and
  `𝒦_inf(ν_i, m⋆) = 𝒦_inf(ν_i, m⋆; ℳ_r)`;
* `Incognita.P004.imed_tendsto_regret` (`cor:optimal`(b)): for `r ≥ 2` and `ν ∈ ℳ_r^α`,
  `E R_T / log T → ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits LMLExplore.Bandits
  Incognita.StochasticBandits

open scoped Topology ENNReal

namespace Incognita.P004

/-- Monotonicity of the moment classes `𝒮_r` in the exponent `r ≥ 0`: `|x|^s ≤ 1 + |x|^r` for
`0 ≤ s ≤ r`, so `𝒮_r ⊆ 𝒮_s`. -/
lemma semiBoundedMomentLaws_anti {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    semiBoundedMomentLaws r ⊆ semiBoundedMomentLaws s := by
  intro P ⟨hPS, hPr⟩
  have := hPS.1
  refine ⟨hPS, ((integrable_const (1 : ℝ)).add hPr).mono'
    (measurable_abs.pow_const s).aestronglyMeasurable (.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases le_or_gt |x| 1 with hx | hx
  · exact (Real.rpow_le_one (abs_nonneg x) hx hs).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le hx.le hsr).trans (le_add_of_nonneg_left zero_le_one)

/-- [INC-P004, Corollary `cor:optimal`(a)] Let `ν ∈ 𝒮^α` be an instance with `m⋆ < 1`, `j` an
optimal arm with `ν_j ∈ 𝒮_2` and `i` a suboptimal arm (the assumptions of Theorem `thm:main`).
Then IMED, with any tie rule, satisfies `limsup_{T → ∞} E N_i(T) / log T ≤ 1 / 𝒦_inf(ν_i, m⋆)`,
in eventual form: for every `c > 1 / 𝒦_inf(ν_i, m⋆)`, eventually `E N_i(T) ≤ c log T`. -/
theorem imed_limsup {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg)
    {c : ℝ} (hc : 1 / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
      (⨆ a, ∫ x, id x ∂(ν a))).toReal < c) :
    ∀ᶠ T : ℕ in Filter.atTop,
      ∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤ c * Real.log T := by
  set mStar := ⨆ a, ∫ x, id x ∂(ν a)
  set Kval := (dInf semiBoundedLaws (ν i) mStar).toReal
  have hmc := main_constants hν hm hj hj2 hi
  have hKpos : 0 < Kval := ENNReal.toReal_pos hmc.1.ne' hmc.2.1.ne
  have hcpos : 0 < c := (one_div_pos.2 hKpos).trans hc
  have h1m : 0 < 1 - mStar := by linarith
  have hinv_lt : 1 / c < Kval := (div_lt_iff₀ hKpos).1 hc |> fun h ↦ by
    rw [div_lt_iff₀ hcpos]; linarith
  set δ := (1 - mStar) * (Kval - 1 / c) / 4
  have hδ : 0 < δ := by positivity
  have hδK : δ < (1 - mStar) * Kval / 2 := by
    have : 0 < 1 / c := one_div_pos.2 hcpos
    dsimp only [δ]
    nlinarith
  set den := Kval - 2 * δ / (1 - mStar)
  have hden_eq : den = (Kval + 1 / c) / 2 := by
    simp only [den, δ]; field_simp; ring
  have hden_gt : 1 / c < den := by rw [hden_eq]; linarith
  have hden_pos : 0 < den := (one_div_pos.2 hcpos).trans hden_gt
  have ha_lt : 1 / den < c := by
    rw [div_lt_iff₀ hden_pos]
    have := (div_lt_iff₀ hcpos).1 hden_gt
    linarith
  set C := 1 + 1 / (1 - Real.exp (-chernoffRate (ν i) mStar (Kval - δ / (1 - mStar)))) +
    (devFunctional (ν j) (mStar - δ)).toReal
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ T : ℕ in atTop, C / (c - 1 / den) ≤ Real.log T :=
    hlog.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 1, hev] with T hT hCT
  have hbound := imed_pullCount_le hν hm hj hj2 hi hδ hδK halg hT
  have hmul : C ≤ Real.log T * (c - 1 / den) := (div_le_iff₀ (by linarith)).1 hCT
  have hdiv : Real.log T / den = 1 / den * Real.log T := by ring
  linarith

/-- [INC-P004, Corollary `cor:optimal`(b), consistency] Let `r ≥ 2`. IMED, with any tie rule, is
consistent and uniformly fast convergent on `ℳ_r`. -/
theorem imed_isConsistent {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    LMLExplore.Bandits.IsConsistent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Incognita.StochasticBandits.semiBoundedMomentLaws r \
            {MeasureTheory.Measure.dirac 1}) ∧
      Incognita.StochasticBandits.IsUniformlyFastConvergent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Incognita.StochasticBandits.semiBoundedMomentLaws r \
            {MeasureTheory.Measure.dirac 1}) := by
  have : Fintype α := Fintype.ofFinite α
  have hufc : IsUniformlyFastConvergent alg
      (productClass fun _ : α ↦ semiBoundedMomentLaws r \ {Measure.dirac 1}) := by
    intro ν hν _ i hi p hp _
    have hνS : ν ∈ productClass fun _ : α ↦ semiBoundedLaws :=
      fun a ↦ semiBoundedMomentLaws_subset r (hν a).1
    have hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1 := best_mean_lt_one hr hν
    let j := Bandits.bestArm ν
    have hj : Bandits.gap ν j = 0 := Bandits.gap_bestArm
    have hj2 : ν j ∈ semiBoundedMomentLaws 2 :=
      semiBoundedMomentLaws_anti (by norm_num) hr (hν j).1
    set c := 1 / (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal + 1
    have hlim := imed_limsup hνS hm hj hj2 hi halg (c := c) (by linarith)
    have hlog : Tendsto (fun T : ℕ ↦ Real.log T / (T : ℝ) ^ p) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun T : ℕ ↦ c * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
      simpa using hlog.const_mul c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards with T
      exact div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
    · filter_upwards [eventually_ge_atTop 1, hlim] with T hT hle
      have hTp : 0 < (T : ℝ) ^ p := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < T)) p
      calc (∫ ω, (pullCount IT.action i T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
            (T : ℝ) ^ p ≤ c * Real.log T / (T : ℝ) ^ p :=
            div_le_div_of_nonneg_right hle hTp.le
        _ = c * (Real.log T / (T : ℝ) ^ p) := by ring
  exact ⟨hufc.isConsistent, hufc⟩

/-- [INC-P004, Corollary `cor:optimal`(b), the limit] Let `r ≥ 2`, `ν ∈ ℳ_r^α` and `i` a
suboptimal arm. Then IMED, with any tie rule, satisfies
`lim_{T → ∞} E N_i(T) / log T = 1 / 𝒦_inf(ν_i, m⋆)`, and
`𝒦_inf(ν_i, m⋆) = 𝒦_inf(ν_i, m⋆; ℳ_r)`. -/
theorem imed_tendsto_pullCount {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    {i : α} (hi : 0 < Bandits.gap ν i)
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    Filter.Tendsto (fun T : ℕ ↦ (∫ ω, (Learning.pullCount Learning.IT.action i T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (1 / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a))).toReal)) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
          (⨆ a, ∫ x, id x ∂(ν a)) =
        LMLExplore.Bandits.dInf
          (Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
          (ν i) (⨆ a, ∫ x, id x ∂(ν a)) := by
  have : Fintype α := Fintype.ofFinite α
  have hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1 := best_mean_lt_one hr hν
  have heq : dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a)) =
      dInf (semiBoundedMomentLaws r \ {Measure.dirac 1}) (ν i) (⨆ a, ∫ x, id x ∂(ν a)) :=
    (kinf_moment_class (by linarith) (hν i) hm).symm
  refine ⟨?_, heq⟩
  have hνS : ν ∈ productClass fun _ : α ↦ semiBoundedLaws :=
    fun a ↦ semiBoundedMomentLaws_subset r (hν a).1
  let j := Bandits.bestArm ν
  have hj : Bandits.gap ν j = 0 := Bandits.gap_bestArm
  have hj2 : ν j ∈ semiBoundedMomentLaws 2 :=
    semiBoundedMomentLaws_anti (by norm_num) hr (hν j).1
  set L := 1 / (dInf semiBoundedLaws (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlow := ufc_lower_bound_pullCount (imed_isConsistent hr halg).2 hν i
      (c := (a + L) / 2) (by rw [← heq]; linarith)
    filter_upwards [eventually_ge_atTop 2, hlow] with T hT hle
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [lt_div_iff₀ hlog]
    nlinarith
  · have hup := imed_limsup hνS hm hj hj2 hi halg (c := (L + b) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop 2, hup] with T hT hle
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [div_lt_iff₀ hlog]
    nlinarith

/-- [INC-P004, Corollary `cor:optimal`(b), the regret] Let `r ≥ 2` and `ν ∈ ℳ_r^α`. Then IMED,
with any tie rule, satisfies
`lim_{T → ∞} R_T / log T = ∑_{i : Δ_i > 0} Δ_i / 𝒦_inf(ν_i, m⋆)`. -/
theorem imed_tendsto_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {r : ℝ} (hr : 2 ≤ r)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedMomentLaws r \ {MeasureTheory.Measure.dirac 1})
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsIMED alg) :
    Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop
        (nhds (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < Bandits.gap ν i),
          Bandits.gap ν i / (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            (ν i) (⨆ a, ∫ x, id x ∂(ν a))).toReal)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  have hsum : (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω ∂P) / Real.log T) =
      fun T : ℕ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < gap ν i),
        gap ν i * ((∫ ω, (pullCount IT.action i T ω : ℝ) ∂P) / Real.log T) := by
    ext T
    rw [integral_regret_eq_sum_gap_mul_integral_pullCount
      (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action, Finset.sum_div]
    simp_rw [mul_div_assoc]
    symm
    refine Finset.sum_subset (filter_subset _ _) fun i _ hi ↦ ?_
    have h0 : gap ν i = 0 := le_antisymm (not_lt.1 (by simpa using hi)) gap_nonneg
    simp [h0]
  rw [hsum]
  refine tendsto_finsetSum _ fun i hi ↦ ?_
  have hlim := (imed_tendsto_pullCount hr hν (mem_filter.1 hi).2 halg).1.const_mul (gap ν i)
  simpa only [mul_one_div] using hlim

end Incognita.P004
