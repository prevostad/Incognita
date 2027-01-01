/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:exact`(iii): the cost of exactness on a fragile class

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:exact`(iii), second claim] Let `F` be a class with a logarithmic box,
`K ≥ 2` and `x ∈ [1, ∞)`. Let `F` be fragile, with the laws `Q, P⁻, P⁺, P_i` of `F` and the law `G`
of Definition `def:fragile`. Let `Π = (π^g)_g` be a learner of `𝓜_1` such that
`limsup_ℓ E_{ν,π^g}[N_a(t_ℓ)] / log t_ℓ ≤ x² / 𝒦_a` for every grid `g` with limit `x` and long
batches, every `i` and every instance `ν` with one arm `a` of law `P_i` and `K - 1` arms of law `Q`.
Then, for every function `f` with `log f(t) = o(log t)`, there are a grid `g` with limit `x` and
long batches, an instance `ν` of elements of `F` and a sub-optimal arm `c` such that
`E_{ν,π^g}[N_c(t_ℓ)] ≥ f(t_ℓ)` for infinitely many `ℓ`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The claim is about the laws `P_i` and `Q` of the definition of a fragile class. So the data of
  `IsFragile F` are written here as variables, with the same conditions; the `P_i` are indexed
  from `0`.
* In the instances of the hypothesis on `Π`, `m⋆ = m(Q)` and `a` is the only sub-optimal arm:
  `𝒦_a` is `dInf F (P i) m(Q)`.
* `f` is a function on the rounds, positive since the paper takes its logarithm.
* The logarithmic box is a hypothesis of the whole theorem; it does not appear in the claim. -/
theorem Incognita.Statements.P019.exact_fragile_growth {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {x : ℝ} (hx : 1 ≤ x) {Q Pm Pp G : Measure ℝ} {P : ℕ → Measure ℝ} (hQ : Q ∈ F) (hPm : Pm ∈ F)
    (hPp : Pp ∈ F) (hmQ : Pm[id] < Q[id]) (hQp : Q[id] < Pp[id]) (hG : IsProbabilityMeasure G)
    (hGm : klDiv G Pm ≠ ⊤) (hGp : klDiv G Pp ≠ ⊤)
    (hP : ∀ i, P i ∈ F ∧ (P i)[id] < Q[id] ∧ LMLExplore.Bandits.dInf F (P i) Q[id] ≠ ⊤)
    (hlim : Tendsto (fun i ↦ LMLExplore.Bandits.dInf F (P i) Q[id]) atTop (nhds ⊤))
    (hm : limsup (fun i ↦ klDiv (P i) Pm / LMLExplore.Bandits.dInf F (P i) Q[id]) atTop ≤ 1)
    (hp : limsup (fun i ↦ klDiv (P i) Pp / LMLExplore.Bandits.dInf F (P i) Q[id]) atTop ≤ 1)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (1 : ℕ∞) π)
    (hbound : ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) → g.HasLongBatches →
      ∀ (i : ℕ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α), ν a = P i → (∀ b ≠ a, ν b = Q) →
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
            ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (P i) Q[id])⁻¹)
    (f : ℕ → ℝ) (hf : ∀ t, 1 ≤ t → 0 < f t)
    (hflog : (fun t : ℕ ↦ Real.log (f t)) =o[atTop] fun t : ℕ ↦ Real.log t) :
    ∃ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) ∧ g.HasLongBatches ∧
      ∃ (ν : Kernel α ℝ) (_ : IsMarkovKernel ν), ν ∈ productClass (fun _ ↦ F) ∧
        ∃ c : α, 0 < gap ν c ∧ ∃ᶠ ℓ in atTop, f (g.t ℓ) ≤
          ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν)) := by
  sorry
