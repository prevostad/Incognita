/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInfEmpirical
public import Incognita.P005.FiniteSupport
public import Incognita.P005.MixtureDualSet
public import Incognita.P005.Regularity
public import Incognita.P005.WeakDuality
public import LMLExplore.Data.EReal.BigOperators
public import LMLExplore.EValues.TestSupermartingale.IID
public import LMLExplore.Probability.Martingale.ExactVille

/-! # P005, `thm:deviation`(i): anytime upper deviation of the empirical `𝒦` at the mean

Proof of the frozen statement `Incognita.Statements.P005.kinf_upper_deviation` ([INC-P005,
Theorem `thm:deviation`(i)]), following Steps 1 and 2 of the paper's proof. With `m = m(P)`,
`σ = σ(P)` and `Y_i = (X_i - m)/σ`:

* Step 1, `isEVar_dualBet`: for `λ ∈ Λ`, `h_λ(Y_i)` is a nonnegative variable of mean at most `1`
  (`τ_{m,σ} P ∈ 𝒢`, `map_normalise_sigma_mem`, and `integral_kurtDualIntegrand_le_one`); for
  `λ ∉ Λ` the bet is the constant `1`, so that every member of the family is an e-variable. The
  products are test supermartingales on the canonical space `ℕ → ℝ` (LMLExplore's
  `IsEVar.isTestSupermartingale_prod_piLT`), and so is their mixture `W_n` over the uniform law `π`
  on `Λ` (`ProbabilityTheory.isTestSupermartingale_lintegral`); Ville's inequality
  (`IsTestSupermartingale.measure_exists_le_le`) bounds `ℙ(∃ n, W_n ≥ e^x)` by `e^{-x}`.
* Step 2, `ofReal_exp_le_lintegral_dualBet`: `n 𝒦(P̂_n, m) ≤ n 𝒦_𝒢(τ_{m,σ} P̂_n)`
  (`kinf_le_normalisedKinf`), which is at most `log max_Λ ∏_i h_λ(Y_i)` (`lem:finite` through
  `isGreatest_empirical`), and `lem:mixbound` (`mixture_dual_set`) bounds that by
  `log W_n + 1 + 2 log (n + 1)`.

As in P004's `kinf_time_uniform`, the supermartingale argument runs on the canonical space with
the law `P^ℕ` of the sequence (Mathlib's `ProbabilityTheory.iIndepFun.hasLaw_infinitePi`).
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

open scoped Classical in
/-- [INC-P005, proof of Theorem `thm:deviation`(i), Step 1] For `P ∈ 𝓗_κ` and `λ ∈ Λ`, the bet
`x ↦ h_λ((x - m(P))/σ(P))` is nonnegative with mean at most `1` under `P` (its image law
`τ_{m,σ} P` is in `𝒢`); for `λ ∉ Λ` the bet is the constant `1`. Each is an e-variable. -/
lemma isEVar_dualBet {κ : ℝ} {P : Measure ℝ} (hP : P ∈ kurtosisLaws κ) (lam : ℝ × ℝ) :
    ProbabilityTheory.IsEVar (fun x ↦ if lam ∈ kurtDualSet κ then
      ENNReal.ofReal (kurtDualIntegrand κ lam
        ((x - ∫ y, id y ∂P) / √(ProbabilityTheory.variance id P)))
      else 1) {P} := by
  have := hP.1
  have hτ : Measurable fun x : ℝ ↦ (x - ∫ y, id y ∂P) / √(ProbabilityTheory.variance id P) := by
    fun_prop
  have hh := (continuous_kurtDualIntegrand κ lam).measurable
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · split_ifs
    · exact (hh.comp hτ).ennreal_ofReal
    · exact measurable_const
  rw [Set.mem_singleton_iff.1 hQ]
  split_ifs with hlam
  · have hmem := map_normalise_sigma_mem hP rfl
    rw [← lintegral_map (f := fun y ↦ ENNReal.ofReal (kurtDualIntegrand κ lam y)) hh.ennreal_ofReal
      hτ, ← ofReal_integral_eq_lintegral_ofReal (integrable_kurtDualIntegrand hmem lam)
      (ae_of_all _ fun y ↦ hlam.2 y)]
    exact ENNReal.ofReal_le_one.2 (integral_kurtDualIntegrand_le_one hmem hlam.1)
  · simp

open scoped Classical in
/-- [INC-P005, proof of Theorem `thm:deviation`(i), Step 2] For `σ > 0`, `n ≥ 1` points `z_l`
and a real `x`: if `n 𝒦(P̂_z, m) ≥ x + 1 + 2 log (n + 1)`, then the mixture over the uniform law
`π` on `Λ` of `∏_{i < n} h_λ((z_i - m)/σ)` is at least `e^x`. By `lem:repr` and `lem:strict`(a)
(`kinf_le_normalisedKinf`, at `c = m`, `s = σ`), `lem:finite` (`isGreatest_empirical`) and
`lem:mixbound` (`mixture_dual_set`):
`n 𝒦(P̂_z, m) ≤ n 𝒦_𝒢(τ_{m,σ} P̂_z) ≤ log ∏_i h_{λ⋆}(y_i)`, and
`log ∏_i h_{λ⋆}(y_i) ≤ log ∫ ∏_i h_λ(y_i) dπ + 1 + 2 log (n + 1)`, with `y_i = (z_i - m)/σ`. -/
lemma ofReal_exp_le_lintegral_dualBet {κ : ℝ} (hκ : 1 < κ) {m σ : ℝ} (hσ : 0 < σ) {n : ℕ}
    (hn : 1 ≤ n) {z : ℕ → ℝ} {x : ℝ}
    (hx : ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (z l)) m) :
    ENNReal.ofReal (Real.exp x) ≤ ∫⁻ lam, ∏ i : Fin n, (if lam ∈ kurtDualSet κ then
      ENNReal.ofReal (kurtDualIntegrand κ lam ((z i - m) / σ)) else 1)
        ∂((volume (kurtDualSet κ))⁻¹ • volume.restrict (kurtDualSet κ)) := by
  set Λ := kurtDualSet κ with hΛ
  set y : Fin n → ℝ := fun i ↦ (z i - m) / σ with hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- `𝒦(P̂_z, m) ≤ 𝒦_𝒢(P̂_y)`
  have hprob := isProbabilityMeasure_empirical hn fun i : Fin n ↦ z i
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (z l)) n] at hprob
  have h1 := kinf_le_normalisedKinf hκ ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (z l))
    (le_refl m) hσ
  rw [Incognita.P004.map_empirical (by fun_prop) n z,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac ((z l - m) / σ)) n] at h1
  -- the maximiser of `M` and the mixture bound
  obtain ⟨lamS, hlamS, hmax, hmix⟩ :=
    mixture_dual_set hκ hn y (fun lam ↦ ∏ i, kurtDualIntegrand κ lam (y i)) fun _ ↦ rfl
  set Mhat := ∏ i, kurtDualIntegrand κ lamS (y i) with hMhat
  have hM1 : 1 ≤ Mhat := by
    have h0 := isMaxOn_iff.1 hmax 0 (zero_mem_kurtDualSet κ)
    have e0 : ∏ i, kurtDualIntegrand κ 0 (y i) = 1 := by simp [kurtDualIntegrand]
    exact le_trans e0.ge h0
  -- `𝒦_𝒢(P̂_y) ≤ n⁻¹ log M(λ⋆)`
  have h2 : normalisedKinf κ ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (y i)) ≤
      ENNReal.ofReal ((n : ℝ)⁻¹ * Real.log Mhat) := by
    obtain ⟨⟨lam, hlam, heq⟩, -⟩ := isGreatest_empirical hκ hn y
    have hle : ∑ i, (((n : ℝ)⁻¹ : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam (y i) then
          ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥) ≤
        (((n : ℝ)⁻¹ * Real.log Mhat : ℝ) : EReal) := by
      by_cases hpos : ∀ i, 0 < kurtDualIntegrand κ lam (y i)
      · simp only [hpos, ite_true, ← EReal.coe_mul]
        rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, ← Finset.mul_sum,
          ← Real.log_prod fun i _ ↦ (hpos i).ne']
        refine mul_le_mul_of_nonneg_left (Real.log_le_log
          (Finset.prod_pos fun i _ ↦ hpos i) (isMaxOn_iff.1 hmax lam hlam)) (inv_nonneg.2 hn0.le)
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        rw [not_not.1 fun h ↦ EReal.sum_ne_bot.1 h i (Finset.mem_univ i)
          (by simp [hi.not_gt, EReal.coe_mul_bot_of_pos (inv_pos.2 hn0)])]
        exact bot_le
    rw [← EReal.toENNReal_coe (x := normalisedKinf κ _), ← heq, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal hle
  -- `x + 1 + 2 log (n + 1) ≤ log M(λ⋆)`
  have h3 : x + 1 + 2 * Real.log ((n : ℝ) + 1) ≤ Real.log Mhat := by
    have h : ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
        (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹ * Real.log Mhat) :=
      hx.trans (by gcongr; exact h1.trans h2)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc,
      mul_inv_cancel₀ hn0.ne', one_mul] at h
    exact (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hM1)).1 h
  have h4 : Real.exp x ≤ Mhat / (Real.exp 1 * ((n : ℝ) + 1) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp x * (Real.exp 1 * ((n : ℝ) + 1) ^ 2)
        = Real.exp (x + 1 + 2 * Real.log ((n : ℝ) + 1)) := by
          rw [Real.exp_add, Real.exp_add, mul_comm 2, Real.exp_mul,
            Real.exp_log (by positivity)]
          norm_cast
          ring
      _ ≤ Real.exp (Real.log Mhat) := Real.exp_le_exp.2 h3
      _ = Mhat := Real.exp_log (by linarith)
  have h5 := h4.trans hmix
  -- from the real mixture to the mixture of the bets
  have hΛmeas : MeasurableSet Λ := (isClosed_kurtDualSet κ).measurableSet
  calc ENNReal.ofReal (Real.exp x)
      ≤ ENNReal.ofReal (∫ lam, ∏ i, kurtDualIntegrand κ lam (y i)
          ∂((volume Λ)⁻¹ • volume.restrict Λ)) := ENNReal.ofReal_le_ofReal h5
    _ ≤ ‖∫ lam, ∏ i, kurtDualIntegrand κ lam (y i) ∂((volume Λ)⁻¹ • volume.restrict Λ)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ lam, ‖∏ i, kurtDualIntegrand κ lam (y i)‖ₑ ∂((volume Λ)⁻¹ • volume.restrict Λ) :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
        refine lintegral_mono_ae (Measure.ae_smul_measure (ae_restrict_of_forall_mem hΛmeas
          fun lam hlam ↦ ?_) _)
        rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ hlam.2 (y i)),
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hlam.2 (y i)]
        simp [hlam, hy]

open scoped Classical in
/-- [INC-P005, Theorem `thm:deviation`(i)] Let `κ > 1`, `P ∈ 𝓗_κ`, let `X_1, X_2, …` be independent
with law `P`, and `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`. For every `x ≥ 0`,
`ℙ(∃ n ≥ 1 : n 𝒦(P̂_n, m(P)) ≥ x + 1 + 2 log (n + 1)) ≤ e^{-x}`, and consequently
`ℙ(n 𝒦(P̂_n, m(P)) ≥ x) ≤ e (n + 1)² e^{-x}` for every `n ≥ 1` and `x ∈ ℝ`.

Proof (the paper's): on the canonical space `ℕ → ℝ` with the law `P^ℕ` of the sequence, the
products of the bets of `isEVar_dualBet` are test supermartingales (LMLExplore's
`ProbabilityTheory.IsEVar.isTestSupermartingale_prod_piLT`), and so is their mixture over the
uniform law `π` on `Λ` (`ProbabilityTheory.isTestSupermartingale_lintegral`), which starts at `1`.
On the event the mixture reaches `e^x` (`ofReal_exp_le_lintegral_dualBet`), so Ville's inequality
(`ProbabilityTheory.IsTestSupermartingale.measure_exists_le_le`) bounds its probability by
`e^{-x}`. The consequence is the first claim at `x - 1 - 2 log (n + 1)`, the bound being at least
`1` when that number is negative. -/
theorem kinf_upper_deviation {κ : ℝ} (hκ : 1 < κ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) :
    (∀ x : ℝ, 0 ≤ x →
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)} ≤
        ENNReal.ofReal (Real.exp (-x))) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
        ℙ {ω | ENNReal.ofReal x ≤
          (n : ENNReal) * LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
            (∫ y, id y ∂P)} ≤
          ENNReal.ofReal (Real.exp 1 * ((n : ℝ) + 1) ^ 2 * Real.exp (-x)) := by
  have : IsProbabilityMeasure P := hP.1
  set m := ∫ y, id y ∂P with hm
  set σ := √(ProbabilityTheory.variance id P) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hP.2.2.1
  set Λ := kurtDualSet κ with hΛ
  set π : Measure (ℝ × ℝ) := (volume Λ)⁻¹ • volume.restrict Λ with hπ
  -- `π` is a probability measure
  obtain ⟨hcpt, -, -, hint, -⟩ := dual_set hκ
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hΛmeas : MeasurableSet Λ := hcpt.isClosed.measurableSet
  have hΛpos : volume Λ ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hint).ne'
  have hΛfin : volume Λ ≠ ⊤ := hcpt.measure_lt_top.ne
  have : IsProbabilityMeasure π := ⟨by
    rw [hπ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hΛpos hΛfin]⟩
  -- the law `P^ℕ` of the sequence
  set Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  have hY : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) Q ℙ :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  -- the bets and their products
  set e : ℝ × ℝ → ℝ → ℝ≥0∞ := fun lam x ↦ if lam ∈ Λ then
    ENNReal.ofReal (kurtDualIntegrand κ lam ((x - m) / σ)) else 1 with he
  have hW (lam : ℝ × ℝ) : ProbabilityTheory.IsTestSupermartingale
      (fun n y ↦ ∏ i : Fin n, e lam (y i)) Filtration.piLT {Q} :=
    ((isEVar_dualBet hP lam).isTestSupermartingale_prod_piLT
      (fun _ h ↦ h ▸ inferInstance)).anti_set
      (Set.singleton_subset_iff.2 (ProbabilityTheory.infinitePi_mem_iidNull rfl))
  have hM := ProbabilityTheory.isTestSupermartingale_lintegral (π := π)
    (fun _ h ↦ h ▸ inferInstance) ?_ hW
  swap
  · intro n
    refine Finset.measurable_prod _ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact hΛmeas.preimage measurable_fst
    · have h2 : Measurable[(inferInstance : MeasurableSpace (ℝ × ℝ)).prod (Filtration.piLT n)]
          fun p : (ℝ × ℝ) × (ℕ → ℝ) ↦ p.2 i :=
        (Filtration.measurable_piLT_apply i.isLt).comp measurable_snd
      have h1 : Measurable[(inferInstance : MeasurableSpace (ℝ × ℝ)).prod (Filtration.piLT n)]
          fun p : (ℝ × ℝ) × (ℕ → ℝ) ↦ p.1 := measurable_fst
      have hc : Continuous fun q : (ℝ × ℝ) × ℝ ↦ kurtDualIntegrand κ q.1 q.2 := by
        unfold kurtDualIntegrand kurtQuartic
        fun_prop
      exact (hc.measurable.comp (h1.prodMk ((h2.sub_const m).div_const σ))).ennreal_ofReal
  -- the first claim, by Ville's inequality at the level `e^x`
  have hfirst : ∀ x : ℝ, 0 ≤ x →
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
            ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) m} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
    intro x _
    set C := ENNReal.ofReal (Real.exp x) with hC
    have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos x)).ne'
    have hville := hM.measure_exists_le_le (Set.mem_singleton Q) hC0
    have hM0 : (∫⁻ y, (∫⁻ lam, ∏ i : Fin 0, e lam (y i) ∂π) ∂Q) / C =
        ENNReal.ofReal (Real.exp (-x)) := by
      simp only [Finset.univ_eq_empty, prod_empty, lintegral_const, measure_univ, one_mul,
        one_div, hC]
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos x), ← Real.exp_neg]
    rw [hM0] at hville
    set A := {y : ℕ → ℝ | ∃ n, C ≤ ∫⁻ lam, ∏ i : Fin n, e lam (y i) ∂π} with hA
    have hAm : MeasurableSet A := by
      rw [hA, Set.ofPred_exists]
      exact MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const (hM.measurable n)
    have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧
        ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
          (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (kurtosisLaws κ)
            ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) m} ⊆
        (fun ω i ↦ X i ω) ⁻¹' A := by
      intro ω hω
      obtain ⟨n, hn, hxn⟩ := hω
      exact ⟨n, ofReal_exp_le_lintegral_dualBet (z := fun l ↦ X l ω) hκ hσ hn hxn⟩
    calc _ ≤ ℙ ((fun ω i ↦ X i ω) ⁻¹' A) := measure_mono hsub
      _ = Q A := by
          rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hAm]
      _ ≤ _ := hville
  refine ⟨hfirst, fun n hn x ↦ ?_⟩
  -- the consequence at a fixed `n`
  set x' := x - 1 - 2 * Real.log ((n : ℝ) + 1) with hx'
  have hexp : Real.exp 1 * ((n : ℝ) + 1) ^ 2 * Real.exp (-x) = Real.exp (-x') := by
    rw [hx', show -(x - 1 - 2 * Real.log ((n : ℝ) + 1)) = -x + 1 + 2 * Real.log ((n : ℝ) + 1) by
      ring, Real.exp_add, Real.exp_add, mul_comm 2, Real.exp_mul, Real.exp_log (by positivity)]
    norm_cast
    ring
  rw [hexp]
  rcases lt_or_ge x' 0 with hneg | hpos
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  · refine le_trans (measure_mono ?_) (hfirst x' hpos)
    intro ω hω
    refine ⟨n, hn, ?_⟩
    rw [hx', show x - 1 - 2 * Real.log ((n : ℝ) + 1) + 1 + 2 * Real.log ((n : ℝ) + 1) = x by
      ring]
    exact hω

end Incognita.P005
