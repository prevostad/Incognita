/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.FiniteDuality

/-! # P005, after `prop:dual` and `lem:finite`: the weights of the optimal alternatives

Proof of the frozen statement `Incognita.Statements.P005.optimal_law_weights` ([INC-P005,
Proposition `prop:dual`, the paragraph "Structure of the optimal alternatives"; Lemma `lem:finite`,
the weights in the text that follows it]): it is the equality case of weak duality (`lem:weak`).

* `eq_withDensity_kurtDualIntegrand`: if `Q ∈ 𝒢`, `λ ∈ Λ`, `h_λ > 0` `R`-almost everywhere and
  `KL(R, Q) ≤ E_R log h_λ(Y)`, then `R = h_λ · Q`. By the variational formula,
  `E_R log h_λ - (∫ h_λ dQ - 1) ≤ KL(R, Q)`, and `∫ h_λ dQ ≤ 1`, so both are equalities, and the
  equality case of the variational formula (TauCeti's
  `integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff`) gives the density.
* `optimal_law_weights`: at a maximiser `λ⋆` and for an optimal `Q`, `KL(R, Q) = Φ(λ⋆)` by
  `finite_duality`. So `p_i = R({y_i}) = h_{λ⋆}(y_i) Q({y_i})`, and `∫ h_{λ⋆} dQ = R(E) = 0` on the
  complement `E` of `{y_1, …, y_k}`, where `h_{λ⋆}` is then zero `Q`-almost everywhere.
-/

@[expose] public section

open MeasureTheory InformationTheory Set

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- **Equality case of weak duality** [INC-P005, Lemma `lem:weak`]: let `R` be a law, `Q ∈ 𝒢` with
`KL(R, Q) < ∞`, and `λ ∈ Λ` with `h_λ > 0` `R`-almost everywhere and `log h_λ` `R`-integrable. If
`KL(R, Q) ≤ E_R log h_λ(Y)`, then `R` has the density `h_λ` with respect to `Q`. -/
lemma eq_withDensity_kurtDualIntegrand {κ : ℝ} {R : Measure ℝ} [IsProbabilityMeasure R]
    {Q : Measure ℝ} (hQ : Q ∈ normalisedKurtosisLaws κ) (hRQ : klDiv R Q ≠ ∞) {lam : ℝ × ℝ}
    (hlam : lam ∈ kurtDualSet κ) (hpos : ∀ᵐ y ∂R, 0 < kurtDualIntegrand κ lam y)
    (hint : Integrable (fun y ↦ Real.log (kurtDualIntegrand κ lam y)) R)
    (hle : (klDiv R Q).toReal ≤ ∫ y, Real.log (kurtDualIntegrand κ lam y) ∂R) :
    R = Q.withDensity fun y ↦ ENNReal.ofReal (kurtDualIntegrand κ lam y) := by
  have := hQ.1
  set H := kurtDualIntegrand κ lam with hH
  have hHi : Integrable H Q := integrable_kurtDualIntegrand hQ lam
  have hind : ({y | 0 < H y}.indicator fun y ↦ Real.exp (Real.log (H y))) = H := by
    funext y
    by_cases hy : 0 < H y
    · rw [indicator_of_mem (s := {y | 0 < H y}) hy, Real.exp_log hy]
    · rw [indicator_of_notMem (s := {y | 0 < H y}) hy]
      exact le_antisymm (hlam.2 y) (not_lt.1 hy)
  have hie : Integrable ({y | 0 < H y}.indicator fun y ↦ Real.exp (Real.log (H y))) Q := by
    rwa [hind]
  have hDV := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := R) (ν := Q) (s := {y | 0 < H y}) hpos hint hie
  have hiff := TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
    (μ := R) (ν := Q) (s := {y | 0 < H y}) hpos hint hie hRQ
  rw [hind] at hDV hiff
  refine hiff.1 (le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hRQ).1 hDV) ?_)
  have h1 : ∫ y, (H y - 1) ∂Q ≤ 0 := by
    rw [integral_sub hHi (integrable_const 1), integral_const, probReal_univ, one_smul]
    linarith [integral_kurtDualIntegrand_le_one hQ hlam.1]
  linarith

/-- [INC-P005, Proposition `prop:dual`, the paragraph "Structure of the optimal alternatives" that
follows it; Lemma `lem:finite`, the weights in the text that follows it] Let `κ > 1`,
`R = ∑_{i=1}^k p_i δ_{y_i}` with distinct `y_i` and `p_i > 0`, `Φ(λ) := ∑_i p_i log h_λ(y_i)`, and
let `λ⋆` be any maximiser of `Φ` over `Λ`. Then `h_{λ⋆}(y_i) > 0` for every `i`, and every law
`Q ∈ 𝒢` that attains `𝒦_𝒢(R)` has the masses `Q({y_i}) = p_i / h_{λ⋆}(y_i)` and gives no mass to
the complement of `{y_1, …, y_k} ∪ {u | h_{λ⋆}(u) = 0}`. -/
theorem optimal_law_weights {κ : ℝ} (hκ : 1 < κ) {k : ℕ}
    (y : Fin k → ℝ) (hy : Function.Injective y) (p : Fin k → ℝ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) (R : MeasureTheory.Measure ℝ)
    (hR : R = ∑ i, ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac (y i))
    (Φ : ℝ × ℝ → EReal)
    (hΦ : ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
      (if 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i) then
        ((Real.log (Incognita.StochasticBandits.kurtDualIntegrand κ lam (y i)) : ℝ) : EReal)
      else ⊥))
    {lamStar : ℝ × ℝ} (hlam : lamStar ∈ Incognita.StochasticBandits.kurtDualSet κ)
    (hmax : IsMaxOn Φ (Incognita.StochasticBandits.kurtDualSet κ) lamStar) :
    (∀ i, 0 < Incognita.StochasticBandits.kurtDualIntegrand κ lamStar (y i)) ∧
      ∀ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
        InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R →
          (∀ i, Q {y i} = ENNReal.ofReal
            (p i / Incognita.StochasticBandits.kurtDualIntegrand κ lamStar (y i))) ∧
          Q (Set.range y ∪
            {u : ℝ | Incognita.StochasticBandits.kurtDualIntegrand κ lamStar u = 0})ᶜ = 0 := by
  have hpos := pos_of_isMaxOn hp hΦ hmax
  refine ⟨hpos, fun Q hQ hKL ↦ ?_⟩
  set H := kurtDualIntegrand κ lamStar with hH
  have hHm : Measurable H := (continuous_kurtDualIntegrand κ lamStar).measurable
  have hprob : IsProbabilityMeasure R :=
    hR ▸ LMLExplore.isProbabilityMeasure_sum_smul_dirac (fun i ↦ (hp i).le) hp1 y
  have hint (f : ℝ → ℝ) : Integrable f R :=
    hR ▸ integrable_finsetSum_measure.2 fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  have hsupp : R (range y)ᶜ = 0 := by
    rw [hR]
    simp
  -- `KL(R, Q) = Φ(λ⋆) = E_R log h_{λ⋆}`
  have hval : ((klDiv R Q : ℝ≥0∞) : EReal) = ((∑ i, p i * Real.log (H (y i)) : ℝ) : EReal) := by
    rw [hKL, ← phi_eq_coe hΦ hpos]
    refine (finite_duality hκ y hy p hp hp1 R hR Φ hΦ).1.unique ⟨mem_image_of_mem Φ hlam, ?_⟩
    rintro _ ⟨lam, hl, rfl⟩
    exact hmax hl
  have hE : ∫ x, Real.log (H x) ∂R = ∑ i, p i * Real.log (H (y i)) := by
    rw [hR]
    exact LMLExplore.integral_sum_smul_dirac (fun i ↦ (hp i).le)
      (Real.measurable_log.comp hHm).stronglyMeasurable
  have hfin : klDiv R Q ≠ ∞ := fun h ↦ by
    rw [h, EReal.coe_ennreal_top] at hval
    exact EReal.coe_ne_top _ hval.symm
  have hdens : R = Q.withDensity fun x ↦ ENNReal.ofReal (H x) := by
    refine eq_withDensity_kurtDualIntegrand hQ hfin hlam ?_ (hint _) ?_
    · refine measure_mono_null ?_ hsupp
      intro x hx hxy
      obtain ⟨i, rfl⟩ := hxy
      exact hx (hpos i)
    · rw [hE, ← EReal.coe_le_coe_iff, ← hval, EReal.coe_ennreal_toReal hfin]
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- `p_i = R({y_i}) = h_{λ⋆}(y_i) Q({y_i})`
    have hRi : R {y i} = ENNReal.ofReal (p i) := by
      rw [hR, sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hy.ne hj]
      · simp
    have h : ENNReal.ofReal (p i) = ENNReal.ofReal (H (y i)) * Q {y i} := by
      rw [← hRi, hdens, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
    rw [ENNReal.ofReal_div_of_pos (hpos i), h, mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (hpos i)).ne' ENNReal.ofReal_ne_top]
  · -- `h_{λ⋆} = 0` `Q`-almost everywhere outside the data
    have h0 : ∫⁻ x in (range y)ᶜ, ENNReal.ofReal (H x) ∂Q = 0 := by
      rw [← withDensity_apply _ (finite_range y).measurableSet.compl, ← hdens, hsupp]
    rw [setLIntegral_eq_zero_iff (finite_range y).measurableSet.compl hHm.ennreal_ofReal] at h0
    refine measure_mono_null ?_ h0
    intro x hx hx'
    rw [mem_compl_iff, mem_union, not_or] at hx
    exact hx.2 (le_antisymm (ENNReal.ofReal_eq_zero.1 (hx' hx.1)) (hlam.2 x))

end Incognita.P005
