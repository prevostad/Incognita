/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli

/-! # P002, lem:kl-lower: a lower bound on the binary divergence

[INC-P002, Lemma (lem:kl-lower)]. For all `p, p̃ ∈ [0,1]`, `kl(p, p̃) ≥ p log (1/p̃) - log 2`.

Differences of form with the paper: `kl` is LMLExplore's binary relative entropy
`LMLExplore.klBer` (in `ℝ≥0∞`). The right-hand side is read with the conventions of the paper
(def:laws and the remark after cite:GMS19-11: `0 · ∞ = 0`, `log (1/0) = ∞`): when `p̃ = 0 < p` it
is `∞`; otherwise it is the real `p log (1/p̃) - log 2` (with `p log (1/0) = 0` when `p = 0`),
and `kl(p, p̃) ≥ s` for a real `s` is `ENNReal.ofReal s ≤ kl(p, p̃)` (equivalent, since
`kl ≥ 0`).
-/

@[expose] public section

open scoped ENNReal

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:kl-lower`] `kl(p, p̃) ≥ p log (1/p̃) - log 2` for `p, p̃ ∈ [0,1]`, with
the right-hand side `∞` when `p̃ = 0 < p`. -/
theorem kl_lower {p p' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    (if p' = 0 ∧ 0 < p then ∞ else ENNReal.ofReal (p * Real.log (1 / p') - Real.log 2)) ≤
      LMLExplore.klBer p p' := by
  sorry

end Incognita.Statements.P002
