/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.RelationsP012
public import Incognita.P012.BernoulliBoundary

/-! # P012: finitely many confusing instances, and only one

Proofs of three frozen statements on sentences of the paper outside its labelled results, each with
exactly the type of `Incognita.Statements.P012.<name>`:

* `structuredConstant_lt_top_of_finite` (after `prop:lower`): `C(θ) < ∞` when `Λ(θ)` is finite;
* `single_confusing_bound` (after `thm:fluct`): one confusing instance `λ` that differs from `θ` on
  the arm `b` only gives `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x Δ_b(θ) / KL(θ_b, λ_b)`, which is `x C(θ)`
  when `Λ(θ) = {λ}`;
* `twoBernoulli_batchEndConstant` (the abstract): `κ(θ) > x C(θ)` on a class of two Bernoulli
  instances with two arms and full support, where `C(θ) > 0`.

The last two share `structuredConstant_eq_div_klDiv`, the value of `C(θ)` when `Λ(θ) = {λ}`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

/-- [INC-P012, Proposition `prop:lower`, the finiteness of `C(θ)` in the text after it] If `Λ(θ)` is
finite, then `C(θ) < ∞`, for a class `Θ` that may be infinite: this is
`BatchedBandits.Relations.structuredConstant_lt_top_of_finite_confusing`. -/
theorem structuredConstant_lt_top_of_finite {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    Incognita.BatchedBandits.structuredConstant Θ θ < ⊤ :=
  Relations.structuredConstant_lt_top_of_finite_confusing hΘ hθ hfin

/-- **`C(θ)` for one confusing instance** [INC-P012, Theorem `thm:fluct`, the paragraph
"Interpretation" after it]: if `Λ(θ) = {λ}` and `λ` differs from `θ` on the arm `b` only, with
`KL(θ_b, λ_b) < ∞`, then `C(θ) = Δ_b(θ) / KL(θ_b, λ_b)`. The program has one constraint,
`η_b KL(θ_b, λ_b) ≥ 1`. -/
lemma structuredConstant_eq_div_klDiv {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    {Θ : Set (Kernel α ℝ)} {θ l : Kernel α ℝ} [IsFiniteKernel θ] {b : α}
    [IsFiniteMeasure (l b)] (h : confusing Θ θ = {l}) (hlb : l b ≠ θ b)
    (hlc : ∀ c, c ≠ b → l c = θ c) (hkl : klDiv (θ b) (l b) ≠ ∞) :
    structuredConstant Θ θ = ENNReal.ofReal (gap θ b) / klDiv (θ b) (l b) := by
  classical
  have h0 : klDiv (θ b) (l b) ≠ 0 := fun h0 ↦ hlb (klDiv_eq_zero_iff.1 h0).symm
  refine le_antisymm ?_ (div_klDiv_le_structuredConstant (h ▸ rfl) hlc)
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hkl), mul_comm]
  -- the weight `1` on the arm `b`, at the level `KL(θ_b, λ_b)`
  refine (mul_structuredConstant_le_sum (N := Pi.single b 1) hkl fun l' hl' ↦ ?_).trans_eq ?_
  · obtain rfl : l' = l := by rwa [h] at hl'
    simp [Pi.single_apply]
  · simp [Pi.single_apply]

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Interpretation" after it] Let `λ ∈ Λ(θ)` differ
from `θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. On every grid with ratio limit `x ≥ 1`, every
learner batched on it and consistent at its batch ends on `Θ` satisfies
`liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x Δ_b(θ) / KL(θ_b, λ_b)`, and this bound is `x C(θ)` when
`Λ(θ) = {λ}`. The learner is consistent on `{θ, λ}`, where `θ` has finitely many confusing
instances: this is `regret_lower_of_finite_confusing` on that class. -/
theorem single_confusing_bound {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) ≤
      Filter.liminf (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ c, Bandits.gap θ c *
            ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    (Incognita.BatchedBandits.confusing Θ θ = {l} →
      ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b) =
        ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ) := by
  have := ((hΘ.1 hl.1.1).1 b).1
  rw [ENNReal.ofReal_mul (by linarith), mul_div_assoc]
  refine ⟨?_, fun h ↦ by rw [structuredConstant_eq_div_klDiv h hlb hlc hkl]⟩
  have hsub : ({θ, l} : Set (Kernel α ℝ)) ⊆ Θ := Set.pair_subset hθ hl.1.1
  have hS : IsStructuredClass {θ, l} := ⟨hsub.trans hΘ.1, fun ν hν ↦ hΘ.2 ν (hsub hν)⟩
  have hl' : l ∈ confusing {θ, l} θ :=
    mem_confusing_of hS (Or.inl rfl) (Or.inr rfl) hl.1.2 (bestArm_ne_of_mem_confusing hl)
  exact (mul_le_mul_right (div_klDiv_le_structuredConstant hl' hlc) _).trans
    (regret_lower_of_finite_confusing hS g hx hg alg hb (hc.mono hsub) θ (Or.inl rfl)
      ((Set.toFinite {θ, l}).subset fun _ h ↦ h.1.1))

/-- [INC-P012, Corollary `cor:twofull`, the claim of the abstract on every class of two Bernoulli
instances with two arms and full support] Let `Θ = {θ, λ}` with `θ` and `λ` Bernoulli instances with
two arms and means in `(0, 1)`. If `C(θ) > 0`, then `x C(θ) < κ(θ)` on every grid with ratio limit
`x > 1`. Since `C(θ) > 0`, `Λ(θ) = {λ}`; `λ` differs from `θ` on the arm `b ≠ a⋆(θ)` only, where the
two laws are mutually absolutely continuous, and `regret_limsup_bhattacharyya` bounds the constant
of every learner below by one number, larger than `x Δ_b(θ) / KL(θ_b, λ_b) = x C(θ)`. -/
theorem twoBernoulli_batchEndConstant
    {θ l : ProbabilityTheory.Kernel Bool ℝ} [ProbabilityTheory.IsMarkovKernel θ]
    (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass Bool)
    (hl : l ∈ Incognita.BatchedBandits.bernoulliClass Bool)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} (hΘ : Θ = {θ, l})
    (hC : 0 < Incognita.BatchedBandits.structuredConstant Θ θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ <
      Incognita.BatchedBandits.batchEndConstant Θ g θ := by
  have hsub : Θ ⊆ bernoulliClass Bool := hΘ ▸ Set.pair_subset hθ hl
  have hS : IsStructuredClass Θ := isStructuredClass_of_subset_bernoulliClass hsub
  have hmem : θ ∈ Θ := hΘ ▸ Or.inl rfl
  -- `λ` is the only confusing instance
  have hmeml (l' : Kernel Bool ℝ) (h : l' ∈ confusing Θ θ) : l' = l := by
    have h1 := h.1.1
    rw [hΘ] at h1
    exact h1.resolve_left fun h2 ↦ not_mem_confusing_self Θ θ (h2 ▸ h)
  obtain ⟨l', hl'⟩ : (confusing Θ θ).Nonempty := Set.ne_empty_iff_nonempty.1 fun h ↦
    hC.ne' (structuredConstant_eq_zero_of_confusing_eq_empty h)
  have hconf : l ∈ confusing Θ θ := hmeml l' hl' ▸ hl'
  have hsing : confusing Θ θ = {l} :=
    Set.Subset.antisymm hmeml (Set.singleton_subset_iff.2 hconf)
  -- the two instances differ on the arm `b ≠ a⋆(θ)` only
  obtain ⟨b, hb⟩ : ∃ b, b ≠ bestArm θ := exists_ne _
  have hlc (c : Bool) (hc : c ≠ b) : l c = θ c := by
    obtain rfl : c = bestArm θ := by
      rw [Bool.eq_not_of_ne hc, Bool.eq_not_of_ne hb, Bool.not_not]
    exact hconf.1.2
  have hlb : l b ≠ θ b := fun h ↦ by
    have hlθ : l = θ := by
      ext c : 1
      by_cases hc : c = b
      · rw [hc, h]
      · exact hlc c hc
    exact not_mem_confusing_self Θ θ (hlθ ▸ hconf)
  have := ((hS.1 hconf.1.1).1 b).1
  -- Bernoulli laws with means in `(0, 1)` have finite divergences
  have hfin {ν ν' : Kernel Bool ℝ} (hν : ν ∈ bernoulliClass Bool)
      (hν' : ν' ∈ bernoulliClass Bool) : klDiv (ν b) (ν' b) ≠ ∞ := by
    obtain ⟨p, hp, -, rfl⟩ := hν'
    rw [klDiv_bernoulliBandit_eq_klBer hν]
    exact LMLExplore.klBer_ne_top (hp b)
  have hkl := hfin hθ hl
  have hlt := ((two_mul_chernoffCoeff_half_le_klDiv hS hx hmem hconf hlb hlc hkl).2.2.2
    (klDiv_ne_top_iff.1 hkl).1 (klDiv_ne_top_iff.1 (hfin hl hθ)).1).2
  rw [structuredConstant_eq_div_klDiv hsing hlb hlc hkl, ← mul_div_assoc,
    ← ENNReal.ofReal_mul (by linarith)]
  exact hlt.trans_le (le_iInf₂ fun alg h ↦
    regret_limsup_bhattacharyya hS g hx hg alg h.1 h.2 θ hmem hconf hlb hlc hkl)

end Incognita.P012
