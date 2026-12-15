/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Postponed

/-! # P011, `lem:virtual`: the postponement `Π^y` replays the original learner

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Lemma `lem:virtual`(i)–(ii), the postponement `Π^y`] Let `y ∈ (1, ∞)` and `Π` a
deterministic learner of `𝓜_0`. Then (i) the postponement `Π^y` is a deterministic learner of
`𝓜_0`; (ii) for every grid `g`, every instance `ν` and every `k ≥ 1`, the law of `Φ_k(H_(t̃_k))`
under `P_(ν, π^(y),g)` is the law of `H_(t̃_k)` under `P_(ν, π^g̃)`, and, for every arm `c`,
`N_c(t̃_k)` takes the same value on `H_(t̃_k)` and on `Φ_k(H_(t̃_k))`,
`P_(ν, π^(y),g)`-almost surely.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.batch_actions`
(arms, grids, learners, deterministic learners, rounds from `0`, histories, instances), and:
* The postponement is `Incognita.BatchedBandits.postponement π hdet hy` (Definition
  `def:postponed`): on the grid `g`, the postponed learner of `π g̃` on the thinned grid
  `g̃ = g.thin hy`, with the window ends `T_k = ⌈t̃_k ^ y⌉₊`; `Φ_k` is
  `Incognita.BatchedBandits.Postponed.virtual (π g̃) (hdet g̃) g̃ T k`.
* "`Π^y` is a deterministic learner" (its kernels are Dirac masses of measurable functions) is
  written as three claims: the action function `Postponed.action … n` of every round is measurable,
  each `postponement π hdet hy g` is `IsDeterministic`, and the family is in `InfoModel 0`. The
  measurability is the content of "learner": the definition plays the Dirac mass at this action
  when it is measurable (module docstring of `Incognita.BatchedBandits.Postponed`).
* "The law of `Φ_k(H_(t̃_k))`" is the image measure of the trajectory law under
  `ω ↦ Φ_k (IT.hist (t̃_k) ω)`, where `IT.hist m ω` is the history of the rounds `0, …, m - 1`
  (the paper's `H_m`); `N_c(t̃_k)` of a history of `t̃_k` rounds is LML's `pullCount'` (the number
  of its rounds with the action `c`).
* "For every instance `ν`" binds a Markov kernel `ν : Kernel α ℝ` (no restriction to `𝒫`, as in
  the paper).
* The full postponement `Π^(∞)` (the last sentences of (i) and (ii)) is the frozen statement
  `Incognita.Statements.P011.virtual_full`.
* The hypothesis `hK` (`K ≥ 2` arms) is the setting of the paper (Definition `def:instance`). -/
theorem Incognita.Statements.P011.virtual {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {y : ℝ} (hy : 1 < y)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ g, (π g).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ((∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (n : ℕ),
        Measurable (Incognita.BatchedBandits.Postponed.action (π (g.thin hy)) (hdet _)
          (g.thin hy) (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) n)) ∧
      (∀ g, (Incognita.BatchedBandits.postponement π hdet hy g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (Incognita.BatchedBandits.postponement π hdet hy)) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
      (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν] (k : ℕ), 1 ≤ k →
      (Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
          (Learning.Environment.bandit ν)).map
          (fun ω ↦ Incognita.BatchedBandits.Postponed.virtual (π (g.thin hy)) (hdet _) (g.thin hy)
            (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) k (Learning.IT.hist ((g.thin hy).t k) ω)) =
        (Learning.trajMeasure (π (g.thin hy)) (Learning.Environment.bandit ν)).map
          (Learning.IT.hist ((g.thin hy).t k)) ∧
      ∀ c : α, ∀ᵐ ω ∂(Learning.trajMeasure (Incognita.BatchedBandits.postponement π hdet hy g)
          (Learning.Environment.bandit ν)),
        Learning.pullCount' _ (Learning.IT.hist ((g.thin hy).t k) ω) c =
          Learning.pullCount' _
            (Incognita.BatchedBandits.Postponed.virtual (π (g.thin hy)) (hdet _) (g.thin hy)
              (fun j ↦ ⌈((g.thin hy).t j : ℝ) ^ y⌉₊) k (Learning.IT.hist ((g.thin hy).t k) ω))
            c := by
  sorry
