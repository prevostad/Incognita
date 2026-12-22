/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Checks

/-! # P012, Lemmas `lem:boundary` and `lem:path`: the boundary constant

Proofs of the frozen statements of [INC-P012, Lemmas `lem:boundary` and `lem:path`], each with
exactly the type of `Incognita.Statements.P012.<name>`:

* `boundary_le_structured` (`lem:boundary`(i)): `C_∂(θ) ≤ C(θ)`. A weight feasible for `C(θ)`
  with an infinite weight on a sub-optimal arm costs `∞`; otherwise its finite part (with weight
  `0` on `a⋆(θ)`, which meets no constraint) is feasible for `C_∂(θ)`, through the confusing
  instance `λ⁺` of Definition `def:boundary`(b) and `δ → 0`.
* `boundary_of_finite` (`lem:boundary`(ii)): a finite class has no alternative at the boundary.
  The paper extracts a pair `(λ⁻, λ⁺)` that occurs for infinitely many `δ = 1/n`; here a single
  `δ > 0` below every positive divergence `KL(λ⁰_b, ρ_b)`, `ρ ∈ Θ`, forces `λ⁻ = λ⁰ = λ⁺`.
* `boundary_eq_structured_of_path` (`lem:path`): `C_∂(θ) = C(θ)` when every confusing instance is
  dominated by an alternative at the boundary.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter Topology
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

/-- Under Assumption `ass:class`, an instance `λ ∈ Θ` that gives `a⋆(θ)` the law of `θ` and has
another optimal arm is confusing for `θ` [INC-P012, Definition `def:gl`]. -/
lemma mem_confusing_of {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]
    {Θ : Set (Kernel α ℝ)} (hΘ : IsStructuredClass Θ) {θ l : Kernel α ℝ} (hθ : θ ∈ Θ)
    (hl : l ∈ Θ) (hla : l (bestArm θ) = θ (bestArm θ)) (hne : bestArm l ≠ bestArm θ) :
    l ∈ confusing Θ θ := by
  obtain ⟨a, ha⟩ := hΘ.2 θ hθ
  obtain ⟨c, hc⟩ := hΘ.2 l hl
  have hab : bestArm θ = a := bestArm_eq_of_forall_gap_pos ha
  have hlc : bestArm l = c := bestArm_eq_of_forall_gap_pos hc
  rw [confusing, StochasticBandits.mem_alt_iff_of_unique ha]
  exact ⟨⟨hl, hla⟩, hc a fun h ↦ hne (hlc.trans (h.symm.trans hab.symm))⟩

/-- [INC-P012, Lemma `lem:boundary`(i)] Under Assumption `ass:class`, `C_∂(θ) ≤ C(θ)` for every
`θ ∈ Θ`. -/
theorem boundary_le_structured {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.boundaryConstant Θ θ ≤
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  classical
  obtain ⟨a, ha⟩ := hΘ.2 θ hθ
  have hab : bestArm θ = a := bestArm_eq_of_forall_gap_pos ha
  refine le_iInf₂ fun W hW ↦ ?_
  -- an infinite weight on a sub-optimal arm costs `∞`
  by_cases htop : ∃ b ≠ bestArm θ, W b = ∞
  · obtain ⟨b, hb, hWb⟩ := htop
    have hg : 0 < gap θ b := ha b (hab ▸ hb)
    calc boundaryConstant Θ θ ≤ ⊤ := le_top
      _ = W b * ENNReal.ofReal (gap θ b) := by
          rw [hWb, ENNReal.top_mul (by simpa using hg)]
      _ ≤ ∑ c, W c * ENNReal.ofReal (gap θ c) :=
          Finset.single_le_sum (f := fun c ↦ W c * ENNReal.ofReal (gap θ c))
            (fun _ _ ↦ zero_le) (Finset.mem_univ b)
  push Not at htop
  -- the finite part of `W`, with weight `0` on `a⋆(θ)`
  set η : α → ℝ≥0 := fun b ↦ if b = bestArm θ then 0 else (W b).toNNReal with hη
  have hηW : ∀ b ≠ bestArm θ, (η b : ℝ≥0∞) = W b := fun b hb ↦ by
    simp [hη, hb, ENNReal.coe_toNNReal (htop b hb)]
  have hη_le : ∀ b, (η b : ℝ≥0∞) ≤ W b := fun b ↦ by
    by_cases hb : b = bestArm θ
    · simp [hη, hb]
    · exact (hηW b hb).le
  have := (hΘ.1 hθ).1 (bestArm θ)
  have : IsProbabilityMeasure (θ (bestArm θ)) := this.1
  refine le_trans (iInf₂_le η ?_)
    (Finset.sum_le_sum fun b _ ↦ mul_le_mul_left (hη_le b) _)
  -- feasibility of `η` for `C_∂(θ)`
  intro l0 hl0
  obtain ⟨-, -, -, hδ⟩ := hl0
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set T : ℝ≥0 := ∑ b, η b
  set δ : ℝ := ε / (T + 1)
  have hδpos : 0 < δ := by positivity
  obtain ⟨_lm, -, lp, hlp, -, hlpa, -, hlpne, hρ⟩ := hδ δ hδpos
  have hconf : lp ∈ confusing Θ θ := mem_confusing_of hΘ hθ hlp hlpa hlpne
  have hδT : ENNReal.ofReal δ * T ≤ ε := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hδpos.le, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT : (0 : ℝ) ≤ T := T.property
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hε0 : (0 : ℝ) ≤ ε := ε.property
    nlinarith
  calc (1 : ℝ≥0∞) ≤ ∑ b, W b * klDiv (θ b) (lp b) := hW lp hconf
    _ = ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (lp b) := Finset.sum_congr rfl fun b _ ↦ by
        by_cases hb : b = bestArm θ
        · rw [hb, hlpa, klDiv_self, mul_zero, mul_zero]
        · rw [hηW b hb]
    _ ≤ ∑ b, (η b : ℝ≥0∞) * (klDiv (θ b) (l0 b) + ENNReal.ofReal δ) :=
        Finset.sum_le_sum fun b _ ↦ by gcongr; exact (hρ lp (by simp) b).2
    _ = ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) + ENNReal.ofReal δ * T := by
        rw [show ((T : ℝ≥0) : ℝ≥0∞) = ∑ b, (η b : ℝ≥0∞) by simp [T], Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_add, mul_comm (ENNReal.ofReal δ)]
    _ ≤ ∑ b, (η b : ℝ≥0∞) * klDiv (θ b) (l0 b) + ε := by gcongr

/-- [INC-P012, Lemma `lem:boundary`(ii)] Under Assumption `ass:class`, a finite class has no
alternative at the boundary, and `C_∂(θ) = 0`. Instead of the paper's extraction of a pair
`(λ⁻, λ⁺)` that occurs for infinitely many `δ = 1/n`, a single `δ > 0` below every positive
divergence `KL(λ⁰_b, ρ_b)` (`ρ ∈ Θ`, finitely many) forces `λ⁻ = λ⁰ = λ⁺`, against
`a⋆(λ⁻) ≠ a⋆(λ⁺)`. The hypothesis `θ ∈ Θ` is not used; it is named `_hθ`. -/
theorem boundary_of_finite {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) (hfin : Θ.Finite)
    {θ : ProbabilityTheory.Kernel α ℝ} (_hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.boundaryAlternatives Θ θ = ∅ ∧
      Incognita.BatchedBandits.boundaryConstant Θ θ = 0 := by
  have hBd : boundaryAlternatives Θ θ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun l0 hl0 ↦ ?_
    obtain ⟨hl0M, -, -, hδ⟩ := hl0
    have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal tendsto_id).mono_left nhdsWithin_le_nhds
    -- for small `δ`, a divergence at most `δ` vanishes
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ∈ Θ, ∀ b,
        klDiv (l0 b) (ρ b) ≤ ENNReal.ofReal δ → klDiv (l0 b) (ρ b) = 0 := by
      refine (hfin.eventually_all).2 fun ρ _ ↦ Filter.eventually_all.2 fun b ↦ ?_
      rcases eq_or_ne (klDiv (l0 b) (ρ b)) 0 with h | h
      · exact Eventually.of_forall fun _ _ ↦ h
      · filter_upwards [hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h))] with δ hδ' hle
        exact absurd hle (not_le.2 hδ')
    obtain ⟨δ, hδev, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨lm, hlm, lp, hlp, -, -, hlmb, hlpb, hρ⟩ := hδ δ hδpos
    have heq : ∀ ρ ∈ Θ, ρ ∈ ({lm, lp} : Set (Kernel α ℝ)) → ∀ b, ρ b = l0 b := by
      intro ρ hρΘ hρ' b
      have := (hl0M b).1
      have := ((hΘ.1 hρΘ).1 b).1
      exact ((klDiv_eq_zero_iff.1 (hδev ρ hρΘ b (hρ ρ hρ' b).1))).symm
    have hlmlp : lm = lp := Kernel.ext fun b ↦
      (heq lm hlm (by simp) b).trans (heq lp hlp (by simp) b).symm
    exact hlpb (hlmlp ▸ hlmb)
  exact ⟨hBd, boundaryConstant_eq_zero_of_eq_empty hBd⟩

/-- [INC-P012, Lemma `lem:path`] Under Assumption `ass:class`, if every confusing instance `λ` of
`θ ∈ Θ` has an alternative at the boundary `λ⁰` with `KL(θ_b, λ⁰_b) ≤ KL(θ_b, λ_b)` for every arm
`b`, then `C_∂(θ) = C(θ)`: a finite weight feasible for `C_∂(θ)` is feasible for `C(θ)`, and
`lem:boundary`(i) gives the other inequality. -/
theorem boundary_eq_structured_of_path {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hpath : ∀ l ∈ Incognita.BatchedBandits.confusing Θ θ,
      ∃ l0 ∈ Incognita.BatchedBandits.boundaryAlternatives Θ θ,
        ∀ b, InformationTheory.klDiv (θ b) (l0 b) ≤ InformationTheory.klDiv (θ b) (l b)) :
    Incognita.BatchedBandits.boundaryConstant Θ θ =
      Incognita.BatchedBandits.structuredConstant Θ θ := by
  refine le_antisymm (boundary_le_structured hΘ hθ) (le_iInf₂ fun η hη ↦ ?_)
  refine iInf₂_le (fun b ↦ (η b : ℝ≥0∞)) fun l hl ↦ ?_
  obtain ⟨l0, hl0, hle⟩ := hpath l hl
  exact (hη l0 hl0).trans (Finset.sum_le_sum fun b _ ↦ by dsimp only; gcongr; exact hle b)

end Incognita.P012
