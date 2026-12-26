/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:spring`: three springs in series

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:spring`] Under Assumption `ass:schedule`, let `ℓ` be large and
`c ≠ b_{ℓ-1}`. For every outcome:
(i) if the plan of degree `β'` of `c` is not capped at `t_{ℓ-1}`,
`I_ℓ(c) + β W_ℓ ≥ (1 + ω) x² log t_ℓ - o(log t_ℓ)`;
(ii) if the plan of degree `1/2` of `c` is not capped at `t_{ℓ-1}`,
`I_ℓ(c) + ½ W_ℓ ≥ ½ x log t_ℓ - o(log t_ℓ)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The plans at `t_{ℓ-1}` have the pair `(b', w')`: degree `b'` and level `(1 + w') x_{ℓ-1}` in (i),
  degree and level `1/2` in (ii). "Capped at `t_{ℓ-1}`" is `NAP.IsPlanCapped` at the index `ℓ - 1`,
  which is about `s = t_ℓ / 2`. -/
theorem Incognita.Statements.P015.plan_springs {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        ∀ c, c ≠ NAP.leader e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') →
          (¬ NAP.IsPlanCapped e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') c b'
              ((1 + w') * g.ratio (ℓ - 1)) →
            (1 + w) * x ^ 2 * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                b * NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω')) ∧
          (¬ NAP.IsPlanCapped e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') c (1 / 2) (1 / 2) →
            1 / 2 * x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                1 / 2 * NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω')) := by
  sorry
