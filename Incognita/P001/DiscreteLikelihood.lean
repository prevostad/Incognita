/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForTauCeti.Probability.BrownianMotion.CameronMartin
public import Incognita.P001.DiscreteIsLimitPolicy
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-! # P001, `lem:g-disc`(c): change of measure for discrete policies

The proof of the frozen statement `Incognita.Statements.P001.discrete_likelihood`, following
Step 3 of the paper's proof of `lem:g-disc`.

* Under `P.map Y = 𝕎^{⊗α}` (`map_Y_eq_pi_wienerMeasure`), the Cameron–Martin formula for a drift
  stopped at fixed times `o : α → ℝ≥0` (`TauCeti.map_add_mul_min_wienerMeasure` and
  `TauCeti.pi_withDensity`) gives the density `exp(∑_k h_k y_k(o_k) - ½ ∑_k h_k² o_k)` for the
  stopped drifted paths (`map_add_mul_min_Y`, `integral_comp_stop_drift`).
* By induction on the cell `n ≤ m` (`integral_obsFrom_drift`), using the Markov property
  `indepFun_restart_alloc` at `t_n` under `ℙ_h` and `ℙ_0` together with the Cameron–Martin formula
  on cell `n`, `𝔼_h[Ψ(U, X|_{[0, t_n]})] = 𝔼_0[L_n Ψ(U, X|_{[0, t_n]})]` for every bounded
  measurable `Ψ`.
* At `n = m`, this is the first claim; since `τ` is a measurable function of `(U, X)`
  (`exists_measurable_alloc`), testing indicators gives the image law `ℓ_h · Q^π` and
  `r(π, h) = r(Q^π, h)`.

## Main statements

* `Incognita.P001.discrete_likelihood` [INC-P001, Lemma `lem:g-disc`(c)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section CameronMartin

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- Under a strong model, the law of `Y` is the product of Wiener measures `𝕎^{⊗α}`. -/
lemma map_Y_eq_pi_wienerMeasure (hM : IsStrongModel α P U Y) :
    P.map Y = Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := by
  have := hM.isProbabilityMeasure
  have hY : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hM.measurable_Y
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hY k).aemeasurable).1 hM.iIndep]
  congr with k : 1
  exact (hM.brownian k).map_eq_wienerMeasure

omit [Fintype α] in
private lemma measurable_add_mul_min_pi (h : α → ℝ) (o : α → ℝ≥0) :
    Measurable fun y : α → C(ℝ≥0, ℝ) ↦ fun k ↦
      (⟨fun t ↦ y k t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
  measurable_pi_continuousMap_of_eval fun k t ↦
    ((continuous_eval_const t).measurable.comp (measurable_pi_apply k)).add_const _

private lemma measurable_exp_cell (h : α → ℝ) (o : α → ℝ≥0) :
    Measurable fun y : α → C(ℝ≥0, ℝ) ↦
      ENNReal.ofReal (Real.exp (∑ k, h k * y k (o k) - (∑ k, h k ^ 2 * (o k : ℝ)) / 2)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      ((continuous_eval_const (o k)).measurable.comp (measurable_pi_apply k))).sub_const _))

/-- **Cameron–Martin for `α` arms**: under `P.map Y = 𝕎^{⊗α}`, the paths with drift `h_k` stopped
at `o_k` have the density `exp(∑_k h_k y_k(o_k) - ½ ∑_k h_k² o_k)` with respect to `P.map Y`. -/
lemma map_add_mul_min_Y (hM : IsStrongModel α P U Y) (h : α → ℝ) (o : α → ℝ≥0) :
    (P.map Y).map (fun y k ↦
        (⟨fun t ↦ y k t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ))) =
      (P.map Y).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (∑ k, h k * y k (o k) - (∑ k, h k ^ 2 * (o k : ℝ)) / 2)) := by
  rw [map_Y_eq_pi_wienerMeasure hM]
  have hm : ∀ k, Measurable fun y : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ y t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ)) := fun k ↦
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (continuous_eval_const t).measurable.add_const _
  rw [Measure.pi_map_pi fun k ↦ (hm k).aemeasurable]
  simp_rw [TauCeti.map_add_mul_min_wienerMeasure]
  have hfm : ∀ k, Measurable fun y : C(ℝ≥0, ℝ) ↦
      ENNReal.ofReal (Real.exp (h k * y (o k) - h k ^ 2 * (o k : ℝ) / 2)) := fun k ↦
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_eval_const (o k)).measurable.const_mul _).sub_const _))
  have hsf : ∀ k, SigmaFinite (TauCeti.wienerMeasure.withDensity fun y : C(ℝ≥0, ℝ) ↦
      ENNReal.ofReal (Real.exp (h k * y (o k) - h k ^ 2 * (o k : ℝ) / 2))) := fun k ↦ by
    rw [← TauCeti.map_add_mul_min_wienerMeasure]
    have : IsProbabilityMeasure (TauCeti.wienerMeasure.map fun y : C(ℝ≥0, ℝ) ↦
        (⟨fun t ↦ y t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩ : C(ℝ≥0, ℝ))) :=
      ⟨by rw [Measure.map_apply (hm k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    infer_instance
  rw [TauCeti.pi_withDensity (fun _ : α ↦ TauCeti.wienerMeasure) hfm]
  congr with y
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.sum_sub_distrib, Finset.sum_div]

/-- The exponential cell density has `lintegral` equal to `1`. -/
lemma lintegral_exp_cell_eq_one (hM : IsStrongModel α P U Y) (h : α → ℝ) (o : α → ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal
      (Real.exp (∑ k, h k * Y ω k (o k) - (∑ k, h k ^ 2 * (o k : ℝ)) / 2)) ∂P = 1 := by
  have hPr := hM.isProbabilityMeasure
  have h1 := congrArg (fun μ ↦ μ Set.univ) (map_add_mul_min_Y hM h o)
  rw [Measure.map_apply (measurable_add_mul_min_pi h o) MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply hM.measurable_Y MeasurableSet.univ, Set.preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_map (measurable_exp_cell h o) hM.measurable_Y] at h1
  exact h1.symm

/-- **Change of measure on stopped paths**: for any measurable `G`, integrating `G` on the drifted
paths stopped at `o` is integrating `Λ(o, Y) * G(Y stopped at o)` under `P`. -/
lemma integral_comp_stop_drift (hM : IsStrongModel α P U Y) (h : α → ℝ) (o : α → ℝ≥0)
    {G : (α → C(ℝ≥0, ℝ)) → ℝ} (hG : Measurable G) :
    ∫ ω, G (fun k ↦ (⟨fun t ↦ drift α h (Y ω) k (min t (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ))) ∂P =
      ∫ ω, Real.exp (∑ k, h k * Y ω k (o k) - (∑ k, h k ^ 2 * (o k : ℝ)) / 2) *
        G (fun k ↦ (⟨fun t ↦ Y ω k (min t (o k)), by fun_prop⟩ : C(ℝ≥0, ℝ))) ∂P := by
  set stop : (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) :=
    fun y k ↦ ⟨fun t ↦ y k (min t (o k)), by fun_prop⟩
  set add : (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) :=
    fun y k ↦ ⟨fun t ↦ y k t + h k * ((min t (o k) : ℝ≥0) : ℝ), by fun_prop⟩
  have hstop : Measurable stop := measurable_stopPaths.comp (measurable_const.prodMk measurable_id)
  have hadd : Measurable add := measurable_add_mul_min_pi h o
  have hden := measurable_exp_cell h o
  have hcomp : ∀ y, stop (drift α h y) = stop (add y) := fun y ↦ by
    ext k t
    simp only [stop, drift, add, ContinuousMap.coe_mk, min_eq_left (min_le_right t (o k))]; ring
  have heq : (fun ω ↦ G (stop (drift α h (Y ω)))) = fun ω ↦ (G ∘ stop ∘ add) (Y ω) := by
    ext ω; exact congrArg G (hcomp (Y ω))
  rw [heq, ← integral_map hM.measurable_Y.aemeasurable
    (hG.comp (hstop.comp hadd)).aestronglyMeasurable]
  change ∫ y, (G ∘ stop) (add y) ∂(P.map Y) = _
  rw [← integral_map (f := G ∘ stop) hadd.aemeasurable (hG.comp hstop).aestronglyMeasurable,
    map_add_mul_min_Y hM h o,
    integral_withDensity_eq_integral_toReal_smul hden (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_map hM.measurable_Y.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Function.comp_apply, stop]
  · exact ((ENNReal.measurable_toReal.comp hden).mul (hG.comp hstop)).aestronglyMeasurable

end CameronMartin

section Induction

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **Step 3 induction** [INC-P001, Lemma `lem:g-disc`(c)]: for every `n ≤ m` and every bounded
measurable `Ψ`, `𝔼_h[Ψ(U, X|_{[0, t_n]})] = 𝔼_0[L_n Ψ(U, X|_{[0, t_n]})]`, where `L_n` is the
likelihood computed on `X` and `τ` stopped at `t_n`. -/
lemma integral_obsFrom_drift (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (h : α → ℝ) :
    ∀ n ≤ π.grid.m, ∀ Ψ : ℝ × C(I, α → ℝ) → ℝ, Measurable Ψ → (∃ C, ∀ z, |Ψ z| ≤ C) →
      ∫ ω, Ψ (U ω, π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) n) ∂P =
        ∫ ω, Real.exp (∑ k, h k * π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n 1 k -
            (∑ k, h k ^ 2 * π.allocFrom (π.props (U ω) (Y ω)) n 1 k) / 2) *
          Ψ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n) ∂P := by
  have hPr := hM.isProbabilityMeasure
  intro n hn
  induction n with
  | zero =>
    intro Ψ _ _
    have h0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := ae_all_iff.2 fun k ↦ by
      filter_upwards [(hM.brownian k).eval_zero_ae_eq_zero] with ω hω; simpa using hω
    refine integral_congr_ae ?_
    filter_upwards [h0] with ω hω
    have hobs_h : π.obsFrom (drift α h (Y ω)) (π.props (U ω) (drift α h (Y ω))) 0 = 0 := by
      ext s k; simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, drift, hω k]
    have hobs_0 : π.obsFrom (Y ω) (π.props (U ω) (Y ω)) 0 = 0 := by
      ext s k; simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, hω k]
    simp [hobs_h, hobs_0, DiscretePolicy.allocFrom]
  | succ n ih =>
    intro Ψ hΨ ⟨C, hC⟩
    have hn' : n < π.grid.m := hn
    set Δ : ℝ := π.grid.time (n + 1) - π.grid.time n
    have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (time_mono _ (Nat.le_succ n))
    set B : ℝ × C(I, α → ℝ) → α → ℝ≥0 := fun v k ↦ Real.toNNReal (Δ * π.rule ⟨n, hn'⟩ v k)
    have hB : Measurable B := Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
      (measurable_const.mul ((measurable_pi_apply k).comp (π.measurable_rule ⟨n, hn'⟩)))
    set F : (ℝ × C(I, α → ℝ)) → (α → C(ℝ≥0, ℝ)) → ℝ × C(I, α → ℝ) := fun v w ↦
      (v.1, ⟨fun s k ↦ v.2 s k + w k (Real.toNNReal (π.grid.cellTime n s * π.rule ⟨n, hn'⟩ v k)),
        continuous_pi fun k ↦ ((continuous_apply k).comp v.2.continuous).add
          ((w k).continuous.comp (continuous_real_toNNReal.comp
            (((continuous_cellTime _ n).comp continuous_subtypeVal).mul continuous_const)))⟩)
    have hF : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ F p.1 p.2 := by
      refine measurable_fst.fst.prodMk (ContinuousMap.measurable_iff_eval.2 fun s ↦
        Measurable.of_eval fun k ↦ ?_)
      have h1 : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ p.1.2 s k :=
        (measurable_pi_apply k).comp ((continuous_eval_const s).measurable.comp
          (measurable_snd.comp measurable_fst))
      have h2 : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          Real.toNNReal (π.grid.cellTime n s * π.rule ⟨n, hn'⟩ p.1 k) :=
        measurable_real_toNNReal.comp (measurable_const.mul
          ((measurable_pi_apply k).comp ((π.measurable_rule ⟨n, hn'⟩).comp measurable_fst)))
      have hp : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          (p.2 k, Real.toNNReal (π.grid.cellTime n s * π.rule ⟨n, hn'⟩ p.1 k)) :=
        ((measurable_pi_apply (a := k)).comp measurable_snd).prodMk h2
      exact h1.add (continuous_eval.measurable.comp hp)
    have hF_step : ∀ u y, (u, π.obsFrom y (π.props u y) (n + 1)) =
        F (u, π.obsFrom y (π.props u y) n) (fun k ↦ restartPath
          (Real.toNNReal (π.allocFrom (π.props u y) n (π.grid.time n) k)) (y k)) := fun u y ↦ by
      ext s k
      · rfl
      · simp only [F, ContinuousMap.coe_mk]
        rw [obsFrom_succ_eq π u y n s k, props_of_lt π u y hn']
    have hF_stop : ∀ v w, F v (fun k ↦ ⟨fun t ↦ w k (min t (B v k)), by fun_prop⟩) = F v w := by
      intro v w; ext s k
      · rfl
      · simp only [F, B, ContinuousMap.coe_mk]; congr 2
        exact min_eq_left (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right
          (cellTime_le π.grid n s) ((LMLExplore.mem_simplex_iff.1 (π.rule_mem ⟨n, hn'⟩ v)).1 k)))
    -- Step A: freeze `(U, obsFrom n)` under `ℙ_h`
    set Zh : Ω → α → C(ℝ≥0, ℝ) := fun ω ↦ drift α h (Y ω)
    have hZh : Measurable Zh := measurable_drift hM h
    have hqh : Measurable fun ω ↦ π.props (U ω) (Zh ω) :=
      (π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hZh)
    set Hh : Ω → ℝ × C(I, α → ℝ) := fun ω ↦ (U ω, π.obsFrom (Zh ω) (π.props (U ω) (Zh ω)) n)
    set Rh : Ω → α → C(ℝ≥0, ℝ) := fun ω k ↦ restartPath
      (Real.toNNReal (π.allocFrom (π.props (U ω) (Zh ω)) n (π.grid.time n) k)) (Zh ω k)
    have hHh : Measurable Hh :=
      hM.measurable_U.prodMk ((π.measurable_obsFrom n).comp (hZh.prodMk hqh))
    have hRh : Measurable Rh := measurable_restartPaths.comp
      ((Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
        ((π.measurable_allocFrom_apply n _ k).comp hqh)).prodMk hZh)
    obtain ⟨hind_h, hlaw_h⟩ := indepFun_restart_alloc hM π h n hn'.le
    set Φ : ℝ × C(I, α → ℝ) → ℝ := fun v ↦ ∫ ω', Ψ (F v (Zh ω')) ∂P
    have hstep1 : ∫ ω, Ψ (U ω, π.obsFrom (Zh ω) (π.props (U ω) (Zh ω)) (n + 1)) ∂P =
        ∫ ω, Φ (Hh ω) ∂P := by
      have heq : (fun ω ↦ Ψ (U ω, π.obsFrom (Zh ω) (π.props (U ω) (Zh ω)) (n + 1))) =
          fun ω ↦ Ψ (F (Hh ω) (Rh ω)) := by ext ω; rw [hF_step]
      rw [heq, integral_comp_of_indepFun hHh hRh hind_h (H := fun p ↦ Ψ (F p.1 p.2))
        (hΨ.comp hF) (fun p ↦ hC (F p.1 p.2)), hlaw_h]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_map hZh.aemeasurable
        ((hΨ.comp hF).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    -- Step B: Cameron–Martin on cell `n`, then apply the induction hypothesis to `Φ`
    have hΦ_meas : Measurable Φ :=
      ((hΨ.comp hF).comp (measurable_fst.prodMk (hZh.comp measurable_snd))).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have hΦ_bdd : ∀ v, |Φ v| ≤ C := fun v ↦ by
      have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω' ↦ Ψ (F v (Zh ω')))
        (C := C) (ae_of_all _ fun ω' ↦ by simpa [Real.norm_eq_abs] using hC (F v (Zh ω')))
      simpa [Real.norm_eq_abs] using h
    have hΦ_cm : ∀ v, Φ v = ∫ ω', Real.exp (∑ k, h k * Y ω' k (B v k) -
        (∑ k, h k ^ 2 * (B v k : ℝ)) / 2) * Ψ (F v (Y ω')) ∂P := fun v ↦ by
      have hG : Measurable fun w : α → C(ℝ≥0, ℝ) ↦ Ψ (F v w) :=
        (hΨ.comp hF).comp (measurable_const.prodMk measurable_id)
      have hcm := integral_comp_stop_drift hM h (B v) hG
      simpa only [hF_stop] using hcm
    -- Step C: unfreeze under `ℙ_0` using `L_n` as a function of `H_0`
    obtain ⟨An, hAn, hAn_eq⟩ := exists_measurable_allocFrom π hn'.le
    set Lfn : ℝ × C(I, α → ℝ) → ℝ := fun v ↦
      Real.exp (∑ k, h k * v.2 1 k - (∑ k, h k ^ 2 * An v 1 k) / 2)
    have hLfn : Measurable Lfn := Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).comp
        ((continuous_eval_const (1 : I)).measurable.comp measurable_snd))).sub
        ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ((measurable_pi_apply k).comp
          ((continuous_eval_const (1 : I)).measurable.comp hAn))).div_const 2))
    set H0 : Ω → ℝ × C(I, α → ℝ) := fun ω ↦ (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n)
    set R0 : Ω → α → C(ℝ≥0, ℝ) := fun ω k ↦ restartPath
      (Real.toNNReal (π.allocFrom (π.props (U ω) (Y ω)) n (π.grid.time n) k)) (Y ω k)
    have hq0 : Measurable fun ω ↦ π.props (U ω) (Y ω) :=
      (π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hM.measurable_Y)
    have hH0 : Measurable H0 :=
      hM.measurable_U.prodMk ((π.measurable_obsFrom n).comp (hM.measurable_Y.prodMk hq0))
    have hR0 : Measurable R0 := measurable_restartPaths.comp
      ((Measurable.of_eval fun k ↦ measurable_real_toNNReal.comp
        ((π.measurable_allocFrom_apply n _ k).comp hq0)).prodMk hM.measurable_Y)
    have hbase0 := indepFun_restart_alloc hM π 0 n hn'.le
    simp only [drift_zero] at hbase0
    have hL_eq : ∀ ω, Real.exp (∑ k, h k * π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n 1 k -
        (∑ k, h k ^ 2 * π.allocFrom (π.props (U ω) (Y ω)) n 1 k) / 2) = Lfn (H0 ω) := fun ω ↦ by
      simp only [Lfn, H0]; congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show π.allocFrom (π.props (U ω) (Y ω)) n 1 k =
        An (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n) 1 k from
        congrFun (hAn_eq (U ω) (Y ω) 1) k]
    have hL_int : Integrable (fun ω ↦ Lfn (H0 ω)) P := by
      have h1 := ih hn'.le (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩
      simp only [integral_const, probReal_univ, one_smul, mul_one, hL_eq] at h1
      by_contra hnot; rw [integral_undef hnot] at h1; norm_num at h1
    set Λ : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → ℝ := fun p ↦
      Real.exp (∑ k, h k * p.2 k (B p.1 k) - (∑ k, h k ^ 2 * (B p.1 k : ℝ)) / 2)
    have hΛm : Measurable Λ := by
      refine Real.measurable_exp.comp ((Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ?_).sub ((Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_subtypeVal.comp
          (((measurable_pi_apply (a := k)).comp hB).comp measurable_fst))).div_const 2))
      have hp : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦ (p.2 k, B p.1 k) :=
        ((measurable_pi_apply (a := k)).comp measurable_snd).prodMk
          (((measurable_pi_apply (a := k)).comp hB).comp measurable_fst)
      exact continuous_eval.measurable.comp hp
    set M : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) → ℝ := fun p ↦ Lfn p.1 * Λ p * Ψ (F p.1 p.2)
    have hMm : Measurable M := ((hLfn.comp measurable_fst).mul hΛm).mul (hΨ.comp hF)
    have hprod0 : P.map (fun ω ↦ (H0 ω, R0 ω)) = (P.map H0).prod (P.map Y) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hH0.aemeasurable hR0.aemeasurable).1 hbase0.1,
        hbase0.2]
    have hM_int : Integrable M ((P.map H0).prod (P.map Y)) := by
      refine ⟨hMm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∀ p, ‖M p‖ₑ ≤
          ENNReal.ofReal |C| * (ENNReal.ofReal (Lfn p.1) * ENNReal.ofReal (Λ p)) := fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (abs_nonneg C)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 ≤ Lfn p.1 * Λ p := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        rw [abs_mul, abs_of_nonneg hpos, mul_comm |C|]
        exact mul_le_mul_of_nonneg_left ((hC (F p.1 p.2)).trans (le_abs_self C)) hpos
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      have hfm : Measurable fun p : (ℝ × C(I, α → ℝ)) × (α → C(ℝ≥0, ℝ)) ↦
          ENNReal.ofReal (Lfn p.1) * ENNReal.ofReal (Λ p) :=
        (ENNReal.measurable_ofReal.comp (hLfn.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp hΛm)
      rw [lintegral_const_mul _ hfm, lintegral_prod _ hfm.aemeasurable]
      have hinner : ∀ v, ∫⁻ w, ENNReal.ofReal (Lfn v) * ENNReal.ofReal (Λ (v, w)) ∂(P.map Y) =
          ENNReal.ofReal (Lfn v) := fun v ↦ by
        have hm_w : Measurable fun w ↦ ENNReal.ofReal (Λ (v, w)) :=
          ENNReal.measurable_ofReal.comp (hΛm.comp (measurable_const.prodMk measurable_id))
        rw [lintegral_const_mul _ hm_w, lintegral_map hm_w hM.measurable_Y,
          lintegral_exp_cell_eq_one hM h (B v), mul_one]
      simp_rw [hinner]
      have hLfn_m : Measurable fun x ↦ ENNReal.ofReal (Lfn x) :=
        ENNReal.measurable_ofReal.comp hLfn
      rw [lintegral_map hLfn_m hH0,
        ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hstep1, ih hn'.le Φ hΦ_meas ⟨C, hΦ_bdd⟩]
    have hstep2 : ∫ ω, Real.exp (∑ k, h k * π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n 1 k -
          (∑ k, h k ^ 2 * π.allocFrom (π.props (U ω) (Y ω)) n 1 k) / 2) * Φ (H0 ω) ∂P =
        ∫ v, (∫ w, M (v, w) ∂(P.map Y)) ∂(P.map H0) := by
      have hinner_eq : ∀ v, Lfn v * Φ v = ∫ w, M (v, w) ∂(P.map Y) := fun v ↦ by
        rw [hΦ_cm v, ← integral_const_mul, integral_map (f := fun w ↦ M (v, w))
          hM.measurable_Y.aemeasurable
          (hMm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [M, Λ, mul_assoc])
      simp_rw [hL_eq]
      rw [← integral_map (f := fun v ↦ Lfn v * Φ v) hH0.aemeasurable
        (hLfn.mul hΦ_meas).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ hinner_eq)
    rw [hstep2, ← integral_prod M hM_int, ← hprod0,
      integral_map (hH0.prodMk hR0).aemeasurable hMm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [M, Λ, ← hL_eq ω]
    rw [← hF_step (U ω) (Y ω)]
    congr 1; rw [← Real.exp_add]; congr 1
    have hcell1 : π.grid.cellTime n 1 = Δ :=
      cellTime_of_ge π.grid (by rw [← time_m π.grid]; exact time_mono π.grid hn)
    have hobs_add : ∀ k, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) (n + 1) 1 k =
        π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n 1 k + R0 ω k (B (H0 ω) k) := fun k ↦ by
      rw [obsFrom_succ_eq π (U ω) (Y ω) n 1 k, show ((1 : I) : ℝ) = 1 from rfl, hcell1,
        props_of_lt π (U ω) (Y ω) hn']
    have halloc_add : ∀ k, π.allocFrom (π.props (U ω) (Y ω)) (n + 1) 1 k =
        π.allocFrom (π.props (U ω) (Y ω)) n 1 k + (B (H0 ω) k : ℝ) := fun k ↦ by
      rw [allocFrom_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcell1,
        props_of_lt π (U ω) (Y ω) hn', Real.coe_toNNReal _ (mul_nonneg hΔ0
          ((LMLExplore.mem_simplex_iff.1 (π.rule_mem ⟨n, hn'⟩ (H0 ω))).1 k))]
    simp_rw [hobs_add, halloc_add, mul_add, Finset.sum_add_distrib]; ring

end Induction

/-- [INC-P001, Lemma `lem:g-disc`(c)] For every discrete policy `π`, every `h ∈ ℝ^K` and every
bounded measurable `Ψ` on `[0, 1] × C([0, 1], ℝ^K)`, `𝔼_h[Ψ(U, X)] = 𝔼_0[ℓ_h(X, τ) Ψ(U, X)]`. In
particular the law of `(X, τ)` under `ℙ_h` is `ℓ_h · Q^π`, and `r(π, h) = r(Q^π, h)`.

The proof follows Step 3 of the paper's proof: induction over the cells using the Markov property
`indepFun_restart_alloc` and Cameron–Martin (`TauCeti.map_add_mul_min_wienerMeasure` and
`TauCeti.pi_withDensity`), then indicators via `exists_measurable_alloc` for the law and the risk.
The hypothesis `[Nontrivial α]` is not used (`nolint unusedArguments`: the signature is fixed by
the frozen statement). -/
@[nolint unusedArguments]
theorem discrete_likelihood
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (h : α → ℝ) :
    (∀ Ψ : ℝ × C(unitInterval, α → ℝ) → ℝ, Measurable Ψ → (∃ C, ∀ z, |Ψ z| ≤ C) →
      ∫ ω, Ψ (U ω, π.obs (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) ∂P =
        ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h (π.run (U ω) (Y ω)) *
          Ψ (U ω, π.obs (U ω) (Y ω)) ∂P) ∧
    P.map (fun ω ↦ π.run (U ω) (Incognita.StochasticBandits.LimitGame.drift α h (Y ω))) =
      (π.law P U Y).withDensity
        (fun ω ↦ ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω)) ∧
    π.risk P U Y h = Incognita.StochasticBandits.LimitGame.risk α (π.law P U Y) h := by
  have hPr := hM.isProbabilityMeasure
  have h1 : ∀ Ψ : ℝ × C(I, α → ℝ) → ℝ, Measurable Ψ → (∃ C, ∀ z, |Ψ z| ≤ C) →
      ∫ ω, Ψ (U ω, π.obs (U ω) (drift α h (Y ω))) ∂P =
        ∫ ω, likelihood α h (π.run (U ω) (Y ω)) * Ψ (U ω, π.obs (U ω) (Y ω)) ∂P :=
    fun Ψ hΨ hC ↦ integral_obsFrom_drift hM π h π.grid.m le_rfl Ψ hΨ hC
  have hrun0 : Measurable fun ω ↦ π.run (U ω) (Y ω) :=
    π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hrunh : Measurable fun ω ↦ π.run (U ω) (drift α h (Y ω)) :=
    π.measurable_run.comp (hM.measurable_U.prodMk (measurable_drift hM h))
  have hlik_m' : Measurable (likelihood α h) :=
    Continuous.measurable (by unfold likelihood; fun_prop)
  have hlik_m : Measurable fun z : Omega α ↦ ENNReal.ofReal (likelihood α h z) :=
    ENNReal.measurable_ofReal.comp hlik_m'
  have hlik_int : Integrable (fun ω ↦ likelihood α h (π.run (U ω) (Y ω))) P := by
    have hone := h1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩
    simp only [integral_const, probReal_univ, one_smul, mul_one] at hone
    by_contra hnot; rw [integral_undef hnot] at hone; norm_num at hone
  have h2 : P.map (fun ω ↦ π.run (U ω) (drift α h (Y ω))) =
      (π.law P U Y).withDensity (fun z ↦ ENNReal.ofReal (likelihood α h z)) := by
    obtain ⟨A_alloc, hA_alloc, hA_eq⟩ := exists_measurable_alloc π
    ext A hA
    set Ψ : ℝ × C(I, α → ℝ) → ℝ := fun z ↦ A.indicator (fun _ ↦ 1) (z.2, A_alloc z)
    have hΨ_eq : ∀ u y, Ψ (u, π.obs u y) = A.indicator (fun _ ↦ 1) (π.run u y) := fun u y ↦ by
      simp only [Ψ, DiscretePolicy.run, hA_eq u y]
    have heq := congrArg ENNReal.ofReal (h1 Ψ
      ((measurable_const.indicator hA).comp (measurable_snd.prodMk hA_alloc))
      ⟨1, fun z ↦ by by_cases hz : (z.2, A_alloc z) ∈ A <;> simp [Ψ, hz]⟩)
    simp_rw [hΨ_eq] at heq
    have hint_lhs : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ))
        (π.run (U ω) (drift α h (Y ω)))) P :=
      Integrable.of_bound ((measurable_const.indicator hA).comp hrunh).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by by_cases hω : π.run (U ω) (drift α h (Y ω)) ∈ A <;> simp [hω])
    have hint_rhs : Integrable (fun ω ↦ likelihood α h (π.run (U ω) (Y ω)) *
        A.indicator (fun _ ↦ (1 : ℝ)) (π.run (U ω) (Y ω))) P := by
      refine hlik_int.mono' ((hlik_m'.comp hrun0).mul
        ((measurable_const.indicator hA).comp hrun0)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hnn : 0 ≤ likelihood α h (π.run (U ω) (Y ω)) := Real.exp_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      by_cases hω : π.run (U ω) (Y ω) ∈ A <;> simp [hω, hnn]
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun ω ↦ by
          by_cases hω : π.run (U ω) (drift α h (Y ω)) ∈ A <;> simp [hω]),
        ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun ω ↦
          mul_nonneg (Real.exp_pos _).le (by
            by_cases hω : π.run (U ω) (Y ω) ∈ A <;> simp [hω]))] at heq
    rw [Measure.map_apply hrunh hA, withDensity_apply _ hA, ← lintegral_indicator hA,
      DiscretePolicy.law, lintegral_map (hlik_m.indicator hA) hrun0]
    have hlhs : P ((fun ω ↦ π.run (U ω) (drift α h (Y ω))) ⁻¹' A) =
        ∫⁻ ω, ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ))
          (π.run (U ω) (drift α h (Y ω)))) ∂P := by
      rw [← lintegral_indicator_one (hrunh hA)]
      exact lintegral_congr fun ω ↦ by
        by_cases hω : π.run (U ω) (drift α h (Y ω)) ∈ A <;> simp [hω]
    rw [hlhs, heq]
    exact lintegral_congr fun ω ↦ by by_cases hω : π.run (U ω) (Y ω) ∈ A <;> simp [hω]
  refine ⟨h1, h2, ?_⟩
  have hloss_m : Measurable fun z : Omega α ↦ ENNReal.ofReal (loss α h z) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold loss; fun_prop))
  unfold DiscretePolicy.risk LimitGame.risk
  rw [← lintegral_map hloss_m hrunh, h2, lintegral_withDensity_eq_lintegral_mul _ hlik_m hloss_m]
  exact lintegral_congr fun z ↦ by
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (show 0 ≤ likelihood α h z from Real.exp_nonneg _)]

end Incognita.P001
