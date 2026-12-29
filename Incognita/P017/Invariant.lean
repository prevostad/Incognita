/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourInvariant
public import Incognita.P001.FourMinimax
public import Incognita.P017.SelfSimilar
public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:invariant`: invariant policies suffice

The proofs of the frozen statements `Incognita.Statements.P017.invariant_policy`,
`Incognita.Statements.P017.invariant_minimax` and `Incognita.Statements.P017.invariant_scaled`
[INC-P017, Lemma `lem:invariant`].

* (i) The set of the policies with `r_u(Q, h) ≤ V √u` is stable by the translations, which have a
  common fixed point in it (`exists_translate_invariant`, the Markov–Kakutani step of the proof of
  [INC-P017, Proposition `prop:selfsimilar`]), in place of the averages of the paper.
* (ii) The minimax theorem is that of [INC-P001, Proposition `prop:four`(a)], over all the policies
  and the finitely supported priors `Π` on `ℝ^K`. The prior `Π` is then centred and averaged over
  the permutations of the arms. Its image `ρ` is one of the priors of (ii), and the integral of the
  risk of an invariant policy `Q` against `ρ` is the integral against `Π` of the risk of the average
  of the relabellings of `Q`, so `B_K(Π) ≤ b(ρ)` (`exists_bayesValue_le_invariantBayesValue`).
* (iii) is the change of unit of [INC-P017, Lemma `lem:scaling`], as in the paper.

## Main statements

* `Incognita.P017.invariant_policy`, `Incognita.P017.invariant_minimax`,
  `Incognita.P017.invariant_scaled` [INC-P017, Lemma `lem:invariant`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The risk of an invariant policy does not change when a constant is added to the means. -/
lemma risk_add_const {Q : Measure (Omega α)} (hQ : IsInvariantPolicy α Q) (h : α → ℝ) (c : ℝ) :
    risk α Q (h + fun _ ↦ c) = risk α Q h := by
  conv_rhs => rw [← hQ.translate_eq (-c), risk_translate]
  congr 1
  funext k
  simp

/-- `Q^{[t]} ∈ 𝒲^inv` for `Q ∈ 𝒲^inv` and `t ∈ (0, 1]`. -/
lemma isInvariantPolicy_rescaleUnit [Nontrivial α] {Q : Measure (Omega α)}
    (hQ : IsInvariantPolicy α Q) {t : I} (ht : 0 < t) :
    IsInvariantPolicy α (rescaleUnit α t Q) := by
  refine ⟨isLimitPolicy_rescaleUnit hQ.isLimitPolicy ht, fun c ↦ ?_⟩
  have hs : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.2 (unitInterval.coe_pos.2 ht)).ne'
  have h := ((scaling_translate (α := α) ht).2 Q (c / √(t : ℝ)) hQ.isLimitPolicy).1
  rw [div_mul_cancel₀ _ hs, hQ.translate_eq] at h
  exact h.symm

/-- **Centring and averaging a prior.** For every finitely supported prior `Π` on `ℝ^K` there is a
finitely supported exchangeable probability `ρ` on `S` with `B_K(Π) ≤ b(ρ)`: the average over the
permutations `r` of the arms of the images of `Π` by `g ↦ (g_{r(k)} - K⁻¹ ∑_j g_j)_k`. -/
lemma exists_bayesValue_le_invariantBayesValue [Nontrivial α] (p : Measure (α → ℝ))
    [IsProbabilityMeasure p] (hp : ∃ s : Finset (α → ℝ), p (↑s)ᶜ = 0) :
    ∃ ρ : Measure (α → ℝ), IsProbabilityMeasure ρ ∧ (∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0) ∧
      IsExchangeablePrior ρ ∧ bayesValue α p ≤ invariantBayesValue α ρ := by
  classical
  obtain ⟨s, hs⟩ := hp
  let : MeasurableSpace (Equiv.Perm α) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
  set n : ℝ≥0∞ := (Fintype.card (Equiv.Perm α) : ℝ≥0∞) with hn
  have hn0 : n ≠ 0 := by simp [hn]
  have hntop : n ≠ ⊤ := ENNReal.natCast_ne_top _
  let T : Equiv.Perm α → (α → ℝ) → α → ℝ := fun r g k ↦
    g (r k) + -((Fintype.card α : ℝ)⁻¹ * ∑ j, g j)
  have hT : ∀ r, Measurable (T r) := fun r ↦ by fun_prop
  let ρ : Measure (α → ℝ) := n⁻¹ • ∑ r, p.map (T r)
  have hρ : ∀ A, MeasurableSet A → ρ A = n⁻¹ * ∑ r, p (T r ⁻¹' A) := fun A hA ↦ by
    simp only [ρ, smul_apply, sum_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ Measure.map_apply (hT r) hA
  refine ⟨ρ, ⟨?_⟩, ⟨Finset.univ.biUnion fun r ↦ s.image (T r), ?_⟩, ⟨?_, ?_⟩,
    le_iInf₂ fun Q hQ ↦ ?_⟩
  · rw [hρ _ MeasurableSet.univ]
    simp [← hn, ENNReal.inv_mul_cancel hn0 hntop]
  · rw [hρ _ (Finset.measurableSet _).compl, Finset.sum_eq_zero, mul_zero]
    refine fun r _ ↦ measure_mono_null ?_ hs
    intro g hg hgs
    refine hg ?_
    simp only [Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨r, Finset.mem_coe.2 (Finset.mem_univ r), Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hgs))⟩
  · refine Measure.ae_smul_measure (ae_iff.2 ?_) _
    rw [sum_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ae_iff.1 ((ae_map_iff (hT r).aemeasurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)).2 (ae_of_all _ fun g ↦ ?_))
    have hc : (Fintype.card α : ℝ) ≠ 0 := by simp
    simp only [T, Finset.sum_add_distrib, Equiv.sum_comp r g, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_neg, mul_inv_cancel_left₀ hc, add_neg_cancel]
  · refine ProbabilityTheory.mem_exchangeableLaws.2 fun e ↦ Measure.ext fun A hA ↦ ?_
    have he : Measurable fun (g : α → ℝ) k ↦ g (e k) := by fun_prop
    rw [Measure.map_apply he hA, hρ _ (he hA), hρ _ hA]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight e) _ _ fun r ↦ rfl
  · -- the average of the relabellings of `Q`
    let lam : Measure (Equiv.Perm α) := n⁻¹ • Measure.count
    have hlam : IsProbabilityMeasure lam :=
      ⟨by simp [lam, Measure.count_univ, ← hn, ENNReal.inv_mul_cancel hn0 hntop]⟩
    have := hQ.isLimitPolicy.isProbabilityMeasure
    have hmix := Incognita.P001.act_mixture (fun r : Equiv.Perm α ↦ relabel α r.symm Q)
      (fun r ↦ Incognita.P001.isLimitPolicy_relabel hQ.isLimitPolicy _)
      (fun _ _ ↦ measurable_from_top) lam
    refine (iInf₂_le (f := fun (Q : Measure (Omega α)) (_ : IsLimitPolicy α Q) ↦
      ∫⁻ h, risk α Q h ∂p) _ hmix.1).trans (le_of_eq ?_)
    have hm := Incognita.P001.measurable_risk Q
    have hperm : ∀ r : Equiv.Perm α, Measurable fun g : α → ℝ ↦ risk α Q (g ∘ r) := fun r ↦
      hm.comp (by fun_prop)
    simp_rw [hmix.2, risk_relabel, Equiv.symm_symm, lam, ρ, lintegral_smul_measure,
      lintegral_count, tsum_fintype, smul_eq_mul]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun r _ ↦ hperm r),
      lintegral_finsetSum _ fun r _ ↦ hperm r, lintegral_finsetSum_measure]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lintegral_map hm (hT r)]
    exact lintegral_congr fun g ↦ (risk_add_const hQ (g ∘ r) _).symm

end Helpers

/-- [INC-P017, Lemma `lem:invariant`(i)] Let `V ≥ 0`, and let `Q ∈ 𝒲` satisfy `r_u(Q, h) ≤ V √u` for
all `u ∈ (0, 1]` and `h ∈ ℝ^K`. Then there is `Q̄ ∈ 𝒲^inv` with the same property. -/
theorem invariant_policy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {V : NNReal}
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q)
    (hV : ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
      Incognita.StochasticBandits.LimitGame.riskAt Q h u ≤ V * ENNReal.ofReal (Real.sqrt (u : ℝ))) :
    ∃ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q' ∧
      ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.riskAt Q' h u ≤
          V * ENNReal.ofReal (Real.sqrt (u : ℝ)) := by
  obtain ⟨Q', ⟨hQ', hV', -⟩, hinv⟩ := exists_translate_invariant hQ hV
  exact ⟨Q', ⟨hQ', hinv⟩, hV'⟩

/-- [INC-P017, Lemma `lem:invariant`(ii)] `V_K = sup_ρ b(ρ)` over the finitely supported
exchangeable probabilities `ρ` on `S = {g | ∑_k g_k = 0}`. -/
theorem invariant_minimax
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (ρ : MeasureTheory.Measure (α → ℝ)) (_ : MeasureTheory.IsProbabilityMeasure ρ)
        (_ : ∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0)
        (_ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ),
        Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ := by
  refine le_antisymm ?_ (iSup_le fun ρ ↦ iSup_le fun hρ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_)
  · rw [Incognita.P001.four_minimax]
    refine iSup_le fun p ↦ iSup_le fun hp ↦ iSup_le fun hs ↦ ?_
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_bayesValue_le_invariantBayesValue p hs
    exact le_iSup_of_le ρ (le_iSup_of_le h1 (le_iSup_of_le h2 (le_iSup_of_le h3 h4)))
  · obtain ⟨Q, hQ, hinv, hV⟩ :=
      Incognita.P001.exists_translate_invariant_le_value (α := α)
    refine (iInf₂_le (f := fun (Q : Measure (Omega α)) (_ : IsInvariantPolicy α Q) ↦
      ∫⁻ g, risk α Q g ∂ρ) Q ⟨hQ, hinv⟩).trans ?_
    calc ∫⁻ g, risk α Q g ∂ρ ≤ ∫⁻ _, value α ∂ρ :=
          lintegral_mono fun g ↦ (le_iSup (risk α Q) g).trans hV
      _ = value α := by simp

/-- [INC-P017, Lemma `lem:invariant`(iii)] For `t ∈ (0, 1]` and a finitely supported exchangeable
probability `ρ` on `S`, `∫ r_t(Q, g) ρ_t(dg) ≥ √t b(ρ)` for every `Q ∈ 𝒲^inv`. The proof uses none
of the hypotheses on `ρ` (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem invariant_scaled
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {t : unitInterval} (ht : 0 < t)
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsProbabilityMeasure ρ]
    (_hfin : ∃ F : Finset (α → ℝ), ρ (↑F)ᶜ = 0)
    (_hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q) :
    ENNReal.ofReal (Real.sqrt (t : ℝ)) *
        Incognita.StochasticBandits.LimitGame.invariantBayesValue α ρ ≤
      ∫⁻ g, Incognita.StochasticBandits.LimitGame.riskAt Q g t
        ∂Incognita.StochasticBandits.LimitGame.scaledPrior (t : ℝ) ρ := by
  have hs : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.2 (unitInterval.coe_pos.2 ht)).ne'
  have hQt := isInvariantPolicy_rescaleUnit hQ ht
  have := hQt.isLimitPolicy.isProbabilityMeasure
  have hms : Measurable fun g : α → ℝ ↦ risk α (rescaleUnit α t Q) (√(t : ℝ) • g) :=
    (Incognita.P001.measurable_risk (rescaleUnit α t Q)).comp (by fun_prop)
  simp_rw [riskAt_eq_mul_risk_rescaleUnit ht]
  rw [lintegral_const_mul _ hms, scaledPrior, lintegral_map hms (by fun_prop)]
  simp only [smul_smul, mul_inv_cancel₀ hs, one_smul]
  gcongr
  exact iInf₂_le (f := fun (Q : Measure (Omega α)) (_ : IsInvariantPolicy α Q) ↦
    ∫⁻ g, risk α Q g ∂ρ) _ hQt

end Incognita.P017
