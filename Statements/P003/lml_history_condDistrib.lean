/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Mathlib.Probability.HasCondDistrib

/-! # P003, lem:lml-history (first paragraph): conditional laws determine the online law

[INC-P003, Lemma (lem:lml-history), first paragraph]. Let `σ` be a bandit algorithm and
`ν ∈ 𝒫^K`. If `(A_t, Y_t)_{t ≥ 1}` is a sequence of random variables with values in `[K] × ℝ`
such that, for every `t ≥ 1`, the conditional law of `A_t` given `H_{t-1} := (A_i, Y_i)_{i < t}`
is `σ̄_t(H_{t-1})` and the conditional law of `Y_t` given `(H_{t-1}, A_t)` is `ν̄_{A_t}`, then for
every `T ∈ ℕ`, the law of `H_T` is `ι_T # Q^T_{σ,ν}`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`,
Modelling Decisions 2, 7 and 8):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* rounds are `0`-indexed: the paper's `t ≥ 1` is `t : ℕ` and `H_{t-1}` is
  `fun i : Fin t ↦ (A i ω, Y i ω)`;
* in the Lean setting, `ν ∈ unitBandits α` is already a Markov kernel into `ℝ` (concentrated on
  `[0, 1]`), and a bandit algorithm `σ` is already an LML `Algorithm Unit α ℝ` acting on real-valued
  histories via `pairsHist`; therefore no reward-clamping map `c` or inclusion `ι_T` is needed, and
  `ι_T # Q^T_{σ,ν}` is `onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s` (which does not
  depend on the source data `s`);
* conditional laws are expressed with Mathlib's `HasCondDistrib` (which also carries a.e.
  measurability of `A t` and `Y t`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

namespace Incognita.Statements.P003

/-- [INC-P003, lem:lml-history, first paragraph] If `(A_t, Y_t)_{t ≥ 0}` has conditional law
`σ_t(H_t)` for `A_t` given `H_t = (A_i, Y_i)_{i < t}` and `ν_{A_t}` for `Y_t` given `(H_t, A_t)`,
then for every `T` the law of `H_T` equals `Q^T_{σ,ν}`
(`onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s`). -/
theorem lml_history_condDistrib {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (σ : Algorithm Unit α ℝ) {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hA : ∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
      ((σ.policy t).comap (fun h ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const)) P)
    (hY : ∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
      (ν.prodMkLeft (Fin t → α × ℝ)) P) :
    ∀ (T : ℕ) (s : Source α),
      P.map (fun ω (i : Fin T) ↦ (A i ω, Y i ω)) =
        onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s := by
  sorry

end Incognita.Statements.P003
