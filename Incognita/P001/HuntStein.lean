/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ActTranslate
public import Incognita.P001.Actions
public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P001.RiskSemicontinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # P001, `lem:g-avg`: Hunt–Stein averaging over translations

The proof of the frozen statement `Incognita.Statements.P001.huntStein_average`, following the
paper's three steps. Write `λ_C = (2C)⁻¹ Leb|_{[-C, C]}` (a probability for `C > 0`) and
`T_c = 𝒯_c Q`, so that `Q̄_C = ∫ T_c λ_C(dc)`.

* Step 1, the average: `Q̄_C = λ_C.bind T` is a mixture of limit policies, so `act_mixture`
  (`lem:g-act`(iv)) and `r(𝒯_c Q, h) = r(Q, h - c𝟙)` (`lem:g-act`(i)) give the limit policy and
  its risk, at most `sup_h r(Q, h)`.
* Step 2, almost invariance: `𝒯_a Q̄_C = λ_C.bind (c ↦ T_{a+c})` (`translate_bind`,
  `translate_translate`), so for a bounded continuous `φ` and `g(c) = E_{T_c} φ`,
  `E_{𝒯_a Q̄_C} φ - E_{Q̄_C} φ = (2C)⁻¹ (∫_{a-C}^{a+C} g - ∫_{-C}^{C} g)`, at most `‖φ‖ |a| / C`
  in absolute value (`abs_integral_translate_average_sub_le`).
* Step 3, limit points: they exist since `𝒲` is compact (`limitPolicies_convex_compact`); a limit
  point is in `𝒲` (`isClosed_setOf_isLimitPolicy`), `𝒯_a` is weakly continuous
  (`tendsto_integral_translate`), so Step 2 gives `E_{𝒯_a Q̄} φ = E_{Q̄} φ` for every bounded
  continuous `φ`, hence `𝒯_a Q̄ = Q̄`; and `r(Q̄, h) = lim r(Q̄_{C_n}, h) ≤ V` by the continuity of
  the risk on `𝒲` (`lem:g-cont`).

## Main statements

* `Incognita.P001.huntStein_average` [INC-P001, Lemma `lem:g-avg`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Average

variable {α : Type*} [Fintype α]

/-- The normalized Lebesgue measure `(2C)⁻¹ Leb|_{[-C, C]}` is a probability for `C > 0`. -/
lemma isProbabilityMeasure_uniform_Icc {C : ℝ} (hC : 0 < C) :
    IsProbabilityMeasure (ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C)) := by
  constructor
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1 / (2 * C) * (C - -C) = 1 by field_simp; ring, ENNReal.ofReal_one]

/-- `c ↦ 𝒯_c Q` is measurable, for a finite `Q`. -/
lemma measurable_translate (Q : Measure (Omega α)) [SFinite Q] :
    Measurable fun c : ℝ ↦ translate α c Q :=
  Measure.measurable_of_measurable_coe _ fun _ hA ↦ measurable_translate_apply Q hA

/-- The average `Q̄_C` is the mixture of the translates `𝒯_c Q` under `(2C)⁻¹ Leb|_{[-C, C]}`. -/
lemma average_eq_bind {Q : Measure (Omega α)} [SFinite Q] (C : ℝ) :
    ENNReal.ofReal (1 / (2 * C)) •
        (volume.restrict (Set.Icc (-C) C)).bind (fun c ↦ translate α c Q) =
      (ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C)).bind
        (fun c ↦ translate α c Q) :=
  (Measure.bind_smul _ _ (measurable_translate Q).aemeasurable).symm

variable [Nontrivial α] [DecidableEq α]

/-- `E_{λ_C.bind (c ↦ 𝒯_{b+c} Q)} φ = (2C)⁻¹ ∫_{-C}^{C} E_{𝒯_{b+c} Q} φ dc` for a bounded continuous
`φ` and a limit policy `Q`. -/
lemma integral_average_translate {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {C : ℝ}
    (hC : 0 < C) (b : ℝ) (φ : BoundedContinuousFunction (Omega α) ℝ) :
    ∫ ω, φ ω ∂(ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C)).bind
        (fun c ↦ translate α (b + c) Q) =
      (2 * C)⁻¹ * ∫ c in -C..C, ∫ ω, φ ω ∂translate α (b + c) Q := by
  have := hQ.isProbabilityMeasure
  have := isProbabilityMeasure_uniform_Icc hC
  have hm : Measurable fun c : ℝ ↦ translate α (b + c) Q :=
    (measurable_translate Q).comp (measurable_const_add b)
  have hprob : ∀ c, IsProbabilityMeasure (translate α (b + c) Q) := fun c ↦
    (isLimitPolicy_translate hQ (b + c)).isProbabilityMeasure
  have : IsProbabilityMeasure ((ENNReal.ofReal (1 / (2 * C)) •
      volume.restrict (Set.Icc (-C) C)).bind (fun c ↦ translate α (b + c) Q)) :=
    (act_mixture _ (fun c ↦ isLimitPolicy_translate hQ (b + c))
      (fun _ hA ↦ (measurable_translate_apply Q hA).comp (measurable_const_add b)) _).1
      |>.isProbabilityMeasure
  rw [Measure.integral_bind hm.aemeasurable (φ.integrable _), integral_smul_measure,
    intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div]

/-- Step 2 of [INC-P001, Lemma `lem:g-avg`]: for a bounded continuous `φ`,
`|E_{𝒯_a Q̄_C} φ - E_{Q̄_C} φ| ≤ ‖φ‖ |a| / C`. -/
lemma abs_integral_translate_average_sub_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    {C : ℝ} (hC : 0 < C) (a : ℝ) (φ : BoundedContinuousFunction (Omega α) ℝ) :
    |∫ ω, φ ω ∂translate α a
        ((ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C)).bind
          (fun c ↦ translate α c Q)) -
      ∫ ω, φ ω ∂(ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C)).bind
          (fun c ↦ translate α c Q)| ≤ ‖φ‖ * |a| / C := by
  have := hQ.isProbabilityMeasure
  set g : ℝ → ℝ := fun c ↦ ∫ ω, φ ω ∂translate α c Q with hg
  have hgm : StronglyMeasurable g :=
    StronglyMeasurable.integral_kernel (κ := ⟨fun c ↦ translate α c Q, measurable_translate Q⟩)
      φ.continuous.measurable.stronglyMeasurable
  have hgb : ∀ c, ‖g c‖ ≤ ‖φ‖ := fun c ↦ by
    have := (isLimitPolicy_translate hQ c).isProbabilityMeasure
    exact BoundedContinuousFunction.norm_integral_le_norm (μ := translate α c Q) φ
  have hgi : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦
    (intervalIntegrable_const (c := ‖φ‖)).mono_fun hgm.aestronglyMeasurable
      (ae_of_all _ fun c ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg φ)] using hgb c)
  rw [translate_bind a _ _ fun _ hA ↦ measurable_translate_apply Q hA]
  simp_rw [translate_translate]
  have h0 := integral_average_translate hQ hC 0 φ
  simp only [zero_add] at h0
  rw [integral_average_translate hQ hC a φ, h0, ← mul_sub,
    intervalIntegral.integral_comp_add_left (fun c ↦ ∫ ω, φ ω ∂translate α c Q) a,
    intervalIntegral.integral_interval_sub_interval_comm' (hgi _ _) (hgi _ _) (hgi _ _),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * C)⁻¹)]
  have h1 : |∫ c in C..a + C, g c| ≤ ‖φ‖ * |a| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := C) (b := a + C)
        fun c _ ↦ hgb c
  have h2 : |∫ c in -C..a + -C, g c| ≤ ‖φ‖ * |a| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := -C) (b := a + -C)
        fun c _ ↦ hgb c
  calc (2 * C)⁻¹ * |(∫ c in C..a + C, g c) - ∫ c in -C..a + -C, g c|
      ≤ (2 * C)⁻¹ * (‖φ‖ * |a| + ‖φ‖ * |a|) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = ‖φ‖ * |a| / C := by field_simp; ring

end Average

-- The frozen statement's `⨆` in `ℝ≥0∞` is elaborated without Mathlib's
-- `CompleteLattice.toCompletePartialOrder` (not imported there): erased here too, so that the
-- `SupSet` instance, hence the type, is the same term.
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- [INC-P001, Lemma `lem:g-avg`] Let `Q` be a limit policy, `V := sup_h r(Q, h) ∈ [0, ∞]` and,
for `C > 0`, `Q̄_C := (2C)⁻¹ ∫_{-C}^{C} 𝒯_c Q dc`. Then `Q̄_C` is a limit policy and
`r(Q̄_C, h) = (2C)⁻¹ ∫_{-C}^{C} r(Q, h - c𝟙) dc ≤ V`. Moreover `(Q̄_C)_{C > 0}` has weak limit
points as `C → ∞`, and every such limit point `Q̄` satisfies `𝒯_a Q̄ = Q̄` for every `a ∈ ℝ` and
`sup_h r(Q̄, h) ≤ V`. -/
theorem huntStein_average
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (Qb : ℝ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQb : ∀ C : ℝ, Qb C = ENNReal.ofReal (1 / (2 * C)) •
      (MeasureTheory.volume.restrict (Set.Icc (-C) C)).bind
        fun c ↦ Incognita.StochasticBandits.LimitGame.translate α c Q) :
    (∀ C : ℝ, 0 < C →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qb C) ∧
      ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.risk α (Qb C) h =
          ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C,
            Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c) ∧
        ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C,
            Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c) ≤
          ⨆ h', Incognita.StochasticBandits.LimitGame.risk α Q h') ∧
    (∃ (Cs : ℕ → ℝ)
      (Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Filter.Tendsto Cs Filter.atTop Filter.atTop ∧
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Qb (Cs n))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Q' : MeasureTheory.Measure _)))) ∧
    ∀ (Cs : ℕ → ℝ)
      (Q' : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Filter.Tendsto Cs Filter.atTop Filter.atTop →
      (∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Qb (Cs n))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Q' : MeasureTheory.Measure _)))) →
      (∀ a : ℝ, Incognita.StochasticBandits.LimitGame.translate α a
        (Q' : MeasureTheory.Measure _) = Q') ∧
      (⨆ h, Incognita.StochasticBandits.LimitGame.risk α (Q' : MeasureTheory.Measure _) h) ≤
        ⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h := by
  have := hQ.isProbabilityMeasure
  set V := ⨆ h', risk α Q h'
  -- Step 1: the average is a mixture of limit policies.
  have step1 : ∀ C : ℝ, 0 < C → IsLimitPolicy α (Qb C) ∧ ∀ h : α → ℝ,
      risk α (Qb C) h = ENNReal.ofReal (1 / (2 * C)) *
          ∫⁻ c in Set.Icc (-C) C, risk α Q (h - fun _ ↦ c) ∧
        ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C, risk α Q (h - fun _ ↦ c) ≤ V := by
    intro C hC
    have := isProbabilityMeasure_uniform_Icc hC
    have hmix := act_mixture (fun c ↦ translate α c Q) (fun c ↦ isLimitPolicy_translate hQ c)
      (fun _ hA ↦ measurable_translate_apply Q hA)
      (ENNReal.ofReal (1 / (2 * C)) • volume.restrict (Set.Icc (-C) C))
    rw [hQb, average_eq_bind]
    refine ⟨hmix.1, fun h ↦ ⟨?_, ?_⟩⟩
    · rw [hmix.2, lintegral_smul_measure, smul_eq_mul]
      simp_rw [risk_translate]
    · calc ENNReal.ofReal (1 / (2 * C)) * ∫⁻ c in Set.Icc (-C) C, risk α Q (h - fun _ ↦ c)
          ≤ ENNReal.ofReal (1 / (2 * C)) * ∫⁻ _ in Set.Icc (-C) C, V := by
            gcongr with c
            exact le_iSup (risk α Q) _
        _ = V := by
            rw [setLIntegral_const, Real.volume_Icc, ← mul_assoc, mul_comm _ V, mul_assoc,
              ← ENNReal.ofReal_mul (by positivity),
              show 1 / (2 * C) * (C - -C) = 1 by field_simp; ring, ENNReal.ofReal_one, mul_one]
  -- The averages as probability measures, for `C > 0`.
  have hprob : ∀ C : ℝ, 0 < C → IsProbabilityMeasure (Qb C) := fun C hC ↦
    (step1 C hC).1.isProbabilityMeasure
  -- Step 3: a limit point along `C_n → ∞` is invariant and has risk at most `V`.
  have step3 : ∀ (Cs : ℕ → ℝ) (Q' : ProbabilityMeasure (Omega α)), Tendsto Cs atTop atTop →
      (∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(Qb (Cs n))) atTop (𝓝 (∫ ω, φ ω ∂(Q' : Measure _)))) →
      (∀ a : ℝ, translate α a (Q' : Measure _) = Q') ∧ (⨆ h, risk α (Q' : Measure _) h) ≤ V := by
    intro Cs Q' hCs hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hCs.eventually_gt_atTop 0)
    let Ps : ℕ → ProbabilityMeasure (Omega α) := fun n ↦
      ⟨Qb (Cs (n + N)), hprob _ (hN _ (Nat.le_add_left N n))⟩
    have hPs : ∀ n, IsLimitPolicy α (Ps n : Measure _) := fun n ↦
      (step1 _ (hN _ (Nat.le_add_left N n))).1
    have hCs' : Tendsto (fun n ↦ Cs (n + N)) atTop atTop := hCs.comp (tendsto_add_atTop_nat N)
    have hPlim : Tendsto Ps atTop (𝓝 Q') :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦
        (hlim φ).comp (tendsto_add_atTop_nat N)
    have hQ' : IsLimitPolicy α (Q' : Measure _) :=
      isClosed_setOf_isLimitPolicy.mem_of_tendsto hPlim (Eventually.of_forall hPs)
    refine ⟨fun a ↦ ?_, iSup_le fun h ↦ ?_⟩
    · have := (isLimitPolicy_translate hQ' a).isProbabilityMeasure
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      have h1 := tendsto_integral_translate a Ps Q' hPs hPlim φ
      have h2 : Tendsto (fun n ↦ ∫ ω, φ ω ∂translate α a (Ps n : Measure _) -
          ∫ ω, φ ω ∂(Ps n : Measure _)) atTop (𝓝 0) := by
        have hbd : Tendsto (fun n ↦ ‖φ‖ * |a| / Cs (n + N)) atTop (𝓝 0) :=
          hCs'.const_div_atTop _
        refine squeeze_zero_norm (fun n ↦ ?_) hbd
        have hC := hN _ (Nat.le_add_left N n)
        simp only [Ps, hQb, average_eq_bind, Real.norm_eq_abs]
        exact abs_integral_translate_average_sub_le hQ hC a φ
      have h3 := h1.sub h2
      simp only [sub_sub_cancel, sub_zero] at h3
      exact tendsto_nhds_unique h3
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPlim φ)
    · refine le_of_tendsto' ((continuousOn_risk_left h).continuousWithinAt hQ' |>.tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hPlim, Eventually.of_forall hPs⟩)) fun n ↦ ?_
      have hC := hN _ (Nat.le_add_left N n)
      change risk α (Qb (Cs (n + N))) h ≤ V
      rw [((step1 _ hC).2 h).1]
      exact ((step1 _ hC).2 h).2
  refine ⟨step1, ?_, step3⟩
  -- Step 3: limit points exist, since `𝒲` is compact.
  let Ps : ℕ → ProbabilityMeasure (Omega α) := fun n ↦
    ⟨Qb (n + 1), hprob _ (by positivity)⟩
  obtain ⟨Q', -, ψ, hψ, hlim⟩ := (limitPolicies_convex_compact (α := α)).2.tendsto_subseq
    (x := Ps) fun n ↦ (step1 _ (by positivity)).1
  refine ⟨fun n ↦ (ψ n : ℝ) + 1, Q', ?_, fun φ ↦ ?_⟩
  · exact tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim φ

end Incognita.P001
