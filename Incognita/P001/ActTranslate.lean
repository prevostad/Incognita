/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Translate
public import Incognita.P001.VitaliWeak
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity

/-! # P001, `lem:g-act`(i): the translations of the limit game

The proof of the frozen statement `Incognita.Statements.P001.act_translate`. That `𝒯_c` maps the
limit policies to limit policies is `Incognita.P001.isLimitPolicy_translate` (Girsanov), and
`r(𝒯_c Q, h) = r(Q, h - c𝟙)` and `𝒯_0 Q = Q` are `LimitGame.risk_translate` and
`LimitGame.translate_zero`. The other claims:

* `𝒯_a 𝒯_c = 𝒯_{a+c}` (`translate_translate`): the densities multiply,
  `ℓ_{-c𝟙} · (ℓ_{-a𝟙} ∘ Φ_c) = ℓ_{-(a+c)𝟙}`, and `Φ_a ∘ Φ_c = Φ_{a+c}`; so `𝒯_c` is a bijection
  of `𝒲` with inverse `𝒯_{-c}`;
* linearity and mixtures: `withDensity` and `map` commute with sums, scalars and `Measure.bind`
  (`translate_bind`);
* `c ↦ 𝒯_c Q(A)` is measurable: a lower integral of a jointly measurable function
  (`measurable_translate_apply`);
* weak continuity on `𝒲`: `∫ φ d(𝒯_c Q) = E_Q[ℓ_{-c𝟙} φ ∘ Φ_c]` (`integral_translate`), and the
  Vitali lemma `Incognita.P001.vitali_weak` (`lem:g-V`) applies since `E_Q[ℓ_{-c𝟙}²] ≤ e^{K c²}`
  on `𝒲` (`lintegral_sq_likelihood_le`, from `likelihood_moment`, `lem:g-like`(b)).

## Main statements

* `Incognita.P001.act_translate` [INC-P001, Lemma `lem:g-act`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

lemma measurable_ofReal_likelihood (h : α → ℝ) :
    Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihood α h ω) :=
  ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold likelihood; fun_prop))

/-- `𝒯_c Q(A) = ∫ 1_A(Φ_c ω) ℓ_{-c𝟙}(ω) Q(dω)`. -/
lemma translate_apply (c : ℝ) (Q : Measure (Omega α)) {A : Set (Omega α)} (hA : MeasurableSet A) :
    translate α c Q A = ∫⁻ ω, (shiftMap α c ⁻¹' A).indicator
      (fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω)) ω ∂Q := by
  rw [translate, Measure.map_apply (measurable_shiftMap α c) hA,
    withDensity_apply _ (measurable_shiftMap α c hA),
    lintegral_indicator (measurable_shiftMap α c hA)]

/-- `c ↦ 𝒯_c Q(A)` is measurable for a measurable `A`. -/
lemma measurable_translate_apply (Q : Measure (Omega α)) [SFinite Q] {A : Set (Omega α)}
    (hA : MeasurableSet A) : Measurable fun c ↦ translate α c Q A := by
  simp_rw [translate_apply _ _ hA]
  have hΦ : Measurable fun p : ℝ × Omega α ↦ shiftMap α p.1 p.2 :=
    Continuous.measurable (by unfold shiftMap; fun_prop)
  have hl : Measurable fun p : ℝ × Omega α ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -p.1) p.2) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold likelihood; fun_prop))
  exact (hl.indicator (hΦ hA)).lintegral_prod_right'

omit [Fintype α] in
lemma shiftMap_comp (a c : ℝ) : shiftMap α a ∘ shiftMap α c = shiftMap α (a + c) := by
  funext ω
  refine Prod.ext ?_ rfl
  ext t k
  simp only [Function.comp_apply, shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The densities multiply: `ℓ_{-c𝟙}(ω) ℓ_{-a𝟙}(Φ_c ω) = ℓ_{-(a+c)𝟙}(ω)`. -/
lemma likelihood_mul_likelihood_shiftMap (a c : ℝ) (ω : Omega α) :
    ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω) *
        ENNReal.ofReal (likelihood α (fun _ ↦ -a) (shiftMap α c ω)) =
      ENNReal.ofReal (likelihood α (fun _ ↦ -(a + c)) ω) := by
  simp only [likelihood]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [shiftMap, ContinuousMap.add_apply, ContinuousMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `𝒯_a 𝒯_c Q = 𝒯_{a+c} Q`. -/
lemma translate_translate (a c : ℝ) (Q : Measure (Omega α)) :
    translate α a (translate α c Q) = translate α (a + c) Q := by
  rw [translate, translate,
    ← map_withDensity_comp (measurable_shiftMap α c) (measurable_ofReal_likelihood _),
    ← withDensity_mul _ (measurable_ofReal_likelihood _)
      ((measurable_ofReal_likelihood _).comp (measurable_shiftMap α c)),
    Measure.map_map (measurable_shiftMap α a) (measurable_shiftMap α c), shiftMap_comp, translate]
  congr 2
  funext ω
  exact likelihood_mul_likelihood_shiftMap a c ω

/-- `𝒯_c` commutes with the mixtures `∫ Q_θ λ(dθ)` of a measurable family. -/
lemma translate_bind (c : ℝ) {Θ : Type*} [MeasurableSpace Θ] (Qθ : Θ → Measure (Omega α))
    (lam : Measure Θ) (hQθ : ∀ A, MeasurableSet A → Measurable fun θ ↦ Qθ θ A) :
    translate α c (lam.bind Qθ) = lam.bind fun θ ↦ translate α c (Qθ θ) := by
  have hm : Measurable Qθ := Measure.measurable_of_measurable_coe _ hQθ
  have hg : ∀ A, MeasurableSet A → Measurable ((shiftMap α c ⁻¹' A).indicator
      fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω)) := fun A hA ↦
    (measurable_ofReal_likelihood _).indicator (measurable_shiftMap α c hA)
  have hm' : Measurable fun θ ↦ translate α c (Qθ θ) :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      simp_rw [translate_apply c _ hA]
      exact (Measure.measurable_lintegral (hg A hA)).comp hm
  ext A hA
  rw [Measure.bind_apply hA hm'.aemeasurable, translate_apply c _ hA,
    Measure.lintegral_bind hm.aemeasurable (hg A hA).aemeasurable]
  simp_rw [translate_apply c _ hA]

/-- `∫ φ d(𝒯_c Q) = E_Q[ℓ_{-c𝟙} φ ∘ Φ_c]` for a continuous `φ`. -/
lemma integral_translate (c : ℝ) (Q : Measure (Omega α)) {φ : Omega α → ℝ} (hφ : Continuous φ) :
    ∫ ω, φ ω ∂translate α c Q =
      ∫ ω, likelihood α (fun _ ↦ -c) ω * φ (shiftMap α c ω) ∂Q := by
  rw [translate, integral_map (measurable_shiftMap α c).aemeasurable hφ.aestronglyMeasurable]
  have hl : Measurable fun ω ↦ (likelihood α (fun _ ↦ -c) ω).toNNReal :=
    (Continuous.measurable (by unfold likelihood; fun_prop)).real_toNNReal
  rw [show (fun ω ↦ ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω)) =
      fun ω ↦ ((likelihood α (fun _ ↦ -c) ω).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hl]
  congr 1
  funext ω
  have hpos : 0 ≤ likelihood α (fun _ ↦ -c) ω := Real.exp_nonneg _
  rw [NNReal.smul_def, Real.coe_toNNReal _ hpos, smul_eq_mul]

variable [Nontrivial α] [DecidableEq α]

/-- `E_Q[ℓ_h²] ≤ e^{|h|²}` on `𝒲`, as a lower integral (`likelihood_moment` with `p = 2`). -/
lemma lintegral_sq_likelihood_le {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (likelihood α h ω ^ 2) ∂Q ≤
      ENNReal.ofReal (Real.exp (∑ k, h k ^ 2)) := by
  have hm := likelihood_moment hQ h (p := 2) (by norm_num)
  simp only [Real.rpow_two] at hm
  rw [← ofReal_integral_eq_lintegral_ofReal hm.1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hm.2.trans (le_of_eq (by congr 1; ring)))

/-- `𝒯_c` is weakly continuous on `𝒲`, along sequences. -/
lemma tendsto_integral_translate (c : ℝ) (Qs : ℕ → ProbabilityMeasure (Omega α))
    (Q : ProbabilityMeasure (Omega α)) (hQs : ∀ n, IsLimitPolicy α (Qs n : Measure _))
    (hlim : Filter.Tendsto Qs Filter.atTop (nhds Q)) (φ : BoundedContinuousFunction (Omega α) ℝ) :
    Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂translate α c (Qs n : Measure _)) Filter.atTop
      (nhds (∫ ω, φ ω ∂translate α c (Q : Measure _))) := by
  set f : ℝ × Omega α → ℝ := fun p ↦ likelihood α (fun _ ↦ -c) p.2 * φ (shiftMap α c p.2)
  have hS : Continuous (shiftMap α c) := by unfold shiftMap; fun_prop
  have hf : Continuous f :=
    (by unfold likelihood; fun_prop : Continuous fun p : ℝ × Omega α ↦
      likelihood α (fun _ ↦ -c) p.2).mul (φ.continuous.comp (hS.comp continuous_snd))
  have hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (f (0, ω) ^ 2) ∂(Qs n : Measure _) ≤
      ENNReal.ofReal (‖φ‖ ^ 2) * ENNReal.ofReal (Real.exp (∑ _k : α, (-c) ^ 2)) := fun n ↦
    calc ∫⁻ ω, ENNReal.ofReal (f (0, ω) ^ 2) ∂(Qs n : Measure _)
        ≤ ∫⁻ ω, ENNReal.ofReal (‖φ‖ ^ 2) *
            ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω ^ 2) ∂(Qs n : Measure _) :=
          lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : φ (shiftMap α c ω) ^ 2 ≤ ‖φ‖ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (φ.norm_coe_le_norm _) 2
            simp only [f, mul_pow]
            nlinarith [sq_nonneg (likelihood α (fun _ ↦ -c) ω)]
      _ = ENNReal.ofReal (‖φ‖ ^ 2) *
            ∫⁻ ω, ENNReal.ofReal (likelihood α (fun _ ↦ -c) ω ^ 2) ∂(Qs n : Measure _) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Continuous.measurable (by unfold likelihood; fun_prop)))
      _ ≤ _ := by gcongr; exact lintegral_sq_likelihood_le (hQs n) _
  have hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (f ((fun _ : ℕ ↦ (0 : ℝ)) n, ω) ^ 2)
      ∂(Qs n : Measure _)) < ⊤ :=
    (iSup_le hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have := (vitali_weak hf tendsto_const_nhds hlim hbound).2
  simp_rw [integral_translate c _ φ.continuous]
  exact this

end Helpers

/-- [INC-P001, Lemma `lem:g-act`(i)] For `c ∈ ℝ` and a limit policy `Q`: `𝒯_c Q` is a limit
policy and `r(𝒯_c Q, h) = r(Q, h - c𝟙)`; `𝒯_a 𝒯_c Q = 𝒯_{a+c} Q` and `𝒯_0 Q = Q`, so `𝒯_c` is a
bijection of `𝒲`; `𝒯_c` is linear and commutes with mixtures, and is weakly continuous on `𝒲`
(along sequences); `c ↦ 𝒯_c Q(A)` is Borel for every Borel `A`. -/
theorem act_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] (c : ℝ) :
    (∀ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Incognita.StochasticBandits.LimitGame.translate α c Q) ∧
        (∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
            (Incognita.StochasticBandits.LimitGame.translate α c Q) h =
          Incognita.StochasticBandits.LimitGame.risk α Q (h - fun _ ↦ c)) ∧
        (∀ a : ℝ, Incognita.StochasticBandits.LimitGame.translate α a
            (Incognita.StochasticBandits.LimitGame.translate α c Q) =
          Incognita.StochasticBandits.LimitGame.translate α (a + c) Q) ∧
        Incognita.StochasticBandits.LimitGame.translate α 0 Q = Q ∧
        ∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
          Measurable fun c' : ℝ ↦ Incognita.StochasticBandits.LimitGame.translate α c' Q A) ∧
    Set.BijOn (Incognita.StochasticBandits.LimitGame.translate α c)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q}
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q} ∧
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1,
        Incognita.StochasticBandits.LimitGame.translate α c
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') =
          ENNReal.ofReal l • Incognita.StochasticBandits.LimitGame.translate α c Q +
            ENNReal.ofReal (1 - l) • Incognita.StochasticBandits.LimitGame.translate α c Q') ∧
    (∀ {Θ : Type*} [MeasurableSpace Θ]
      (Qθ : Θ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
      (lam : MeasureTheory.Measure Θ), MeasureTheory.IsProbabilityMeasure lam →
      (∀ θ, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Qθ θ)) →
      (∀ A : Set (Incognita.StochasticBandits.LimitGame.Omega α), MeasurableSet A →
        Measurable fun θ ↦ Qθ θ A) →
      Incognita.StochasticBandits.LimitGame.translate α c (lam.bind Qθ) =
        lam.bind fun θ ↦ Incognita.StochasticBandits.LimitGame.translate α c (Qθ θ)) ∧
    ∀ (Qs : ℕ → MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α))
      (Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
      (∀ n, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
        (Qs n : MeasureTheory.Measure _)) →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
      Filter.Tendsto Qs Filter.atTop (nhds Q) →
      ∀ φ : BoundedContinuousFunction (Incognita.StochasticBandits.LimitGame.Omega α) ℝ,
        Filter.Tendsto (fun n ↦ ∫ ω, φ ω ∂(Incognita.StochasticBandits.LimitGame.translate α c
            (Qs n : MeasureTheory.Measure _))) Filter.atTop
          (nhds (∫ ω, φ ω ∂(Incognita.StochasticBandits.LimitGame.translate α c
            (Q : MeasureTheory.Measure _)))) := by
  refine ⟨fun Q hQ ↦ ⟨isLimitPolicy_translate hQ c, risk_translate α c Q,
      fun a ↦ translate_translate a c Q, translate_zero α Q, fun A hA ↦ ?_⟩,
    ⟨fun Q hQ ↦ isLimitPolicy_translate hQ c, fun Q _ Q' _ hQQ' ↦ ?_,
      fun Q hQ ↦ ⟨translate α (-c) Q, isLimitPolicy_translate hQ (-c), ?_⟩⟩,
    fun Q Q' _ _ l _ ↦ ?_, fun Qθ lam _ _ hQθ ↦ translate_bind c Qθ lam hQθ,
    fun Qs Q hQs _ hlim φ ↦ tendsto_integral_translate c Qs Q hQs hlim φ⟩
  · have := hQ.isProbabilityMeasure
    exact measurable_translate_apply Q hA
  · have := congrArg (translate α (-c)) hQQ'
    simpa only [translate_translate, neg_add_cancel, translate_zero] using this
  · simp only [translate_translate, add_neg_cancel, translate_zero]
  · simp only [translate, withDensity_add_measure, withDensity_smul_measure,
      Measure.map_add _ _ (measurable_shiftMap α c)]
    rw [Measure.map_smul, Measure.map_smul]
    all_goals exact (measurable_shiftMap α c).aemeasurable

end Incognita.P001
