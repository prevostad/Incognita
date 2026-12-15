/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:virtual`: the full postponement `Π^(∞)` replays the original learner

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:virtual`(i)–(ii), the full postponement `Π^(∞)`] Let `Π` be a
deterministic learner of `𝓜_0`. Then (i) the full postponement `Π^(∞)` is a deterministic learner
of `𝓜_1`; (ii) for every grid `g`, every instance `ν` and every `k ≥ 1`, the law of `Φ_k(H_(t_k))`
under `P_(ν, π^(∞),g)` is the law of `H_(t_k)` under `P_(ν, π^g)`, and, for every arm `c`,
`N_c(t_k)` takes the same value on `H_(t_k)` and on `Φ_k(H_(t_k))`, `P_(ν, π^(∞),g)`-almost surely.

Differences of form with the paper: those of `Incognita.Statements.P011.virtual`, with the
variant of known batch ends: the full postponement is
`Incognita.BatchedBandits.fullPostponement π hdet` (on the grid `g`, the postponed learner of `π g`
on `g` itself, with the window ends `T_k = t (k + 1)`: the paper's `g̃ = g`), and `Φ_k` is
`Incognita.BatchedBandits.Postponed.virtual (π g) (hdet g) g T k`; `𝓜_1` is `InfoModel 1`. -/
theorem Incognita.Statements.P011.virtual_full {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ((∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (n : ℕ),
        Measurable (Incognita.BatchedBandits.Postponed.action (π g) (hdet g) g
          (fun j ↦ g.t (j + 1)) n)) ∧
      (∀ g, (Incognita.BatchedBandits.fullPostponement π hdet g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (1 : ℕ∞)
        (Incognita.BatchedBandits.fullPostponement π hdet)) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
      (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ), 1 ≤ k →
      (Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
          (Learning.Environment.bandit ν)).map
          (fun ω ↦ Incognita.BatchedBandits.Postponed.virtual (π g) (hdet g) g
            (fun j ↦ g.t (j + 1)) k (Learning.IT.hist (g.t k) ω)) =
        (Learning.trajMeasure (π g) (Learning.Environment.bandit ν)).map
          (Learning.IT.hist (g.t k)) ∧
      ∀ c : α, ∀ᵐ ω ∂(Learning.trajMeasure (Incognita.BatchedBandits.fullPostponement π hdet g)
          (Learning.Environment.bandit ν)),
        Learning.pullCount' _ (Learning.IT.hist (g.t k) ω) c =
          Learning.pullCount' _
            (Incognita.BatchedBandits.Postponed.virtual (π g) (hdet g) g
              (fun j ↦ g.t (j + 1)) k (Learning.IT.hist (g.t k) ω)) c := by
  sorry
