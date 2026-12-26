/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:noise`: (i)-(iii), evidence and noise

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:noise`(i)-(iii)] For every `ℓ ≥ 1`:
(i) for every `u ∈ ℝ^α` and all arms `b ≠ c`,
`D_ℓ(u) ≥ W_ℓ + ½ H_ℓ(b, c) (μ̂_b(t_ℓ) - μ̂_c(t_ℓ) - (u_b - u_c))²`;
(ii) if `u_c = max_b u_b`, then `I_ℓ(c) ≤ D_ℓ(u)`. In particular `I_ℓ(c) ≤ Z_ℓ` for an optimal arm
`c`, and `I_{ℓ-1}(b_ℓ) ≤ Z_ℓ` if `ℓ ≥ 2`;
(iii) for every arm `c` and every `τ > 0`, `I_ℓ(c) ≤ (1 + τ) Z_ℓ + ½ (1 + 1/τ) N_c(t_ℓ) Δ_c²`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The lemma holds for every sequence of actions and rewards, so it is stated for every outcome
  `ω'`, without the learner, the law of the rewards or the limit of the ratios.
* The instance is any `μ : α → ℝ`. The claim on the optimal arms in (ii) is the first one for
  `u = μ`; it is written out. -/
theorem Incognita.Statements.P015.noise_evidence {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ) (ω' : ℕ → Round Unit α ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ (u : α → ℝ) (b c : α), b ≠ c →
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') +
        1 / 2 * NAP.effSize g ℓ (IT.hist (g.t ℓ) ω') b c *
          (HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) b -
            HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) c - (u b - u c)) ^ 2 ≤
      NAP.information g ℓ (IT.hist (g.t ℓ) ω') u) ∧
    ((∀ (u : α → ℝ) (c : α), u c = ⨆ i, u i →
        NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') u) ∧
      (∀ c, μ c = ⨆ i, μ i →
        NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) ∧
      (2 ≤ ℓ → NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω')
          (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)) ∧
    ∀ (c : α) (τ : ℝ), 0 < τ → NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤
      (1 + τ) * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
        1 / 2 * (1 + 1 / τ) * pullCount IT.action c (g.t ℓ) ω' * ((⨆ i, μ i) - μ c) ^ 2 := by
  sorry
