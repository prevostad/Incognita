/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:service`: the targets are served

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:service`] Under Assumption `ass:schedule`, for `ℓ` large and every arm
`a ≠ b_ℓ`, `T_ℓ(a, t_{ℓ+1}/2) ≤ N_a(t_{ℓ+1}) ≤ max(N_a(t_ℓ), T_ℓ(a, 2 t_{ℓ+1})) + 1`, and the
leader satisfies `N_{b_ℓ}(t_{ℓ+1}) ≥ t_{ℓ+1}/2`.

Conventions common to the lemmas of the upper bound (the others refer to this list; those of the
arms, the grid and the instances are in `Incognita.Statements.P015.path_cost_lower`):
* Assumption `ass:schedule`: Gaussian rewards (`ρ = gaussianReal 0 1`, means in `[0, 1]`), a grid
  with `x_ℓ → x > 1`, and the scheduled learner `nap e g β ω`, where `e` is the fixed order of the
  arms and the sequences satisfy `NAP.IsSchedule x β ω`. `[Nonempty α]` follows from `hK`.
* The pairs of Definition `def:rank-constants`: `(b, w)` is the pair used at `t_ℓ` and `(b', w')`
  the one used at `t_{ℓ-1}`. "For `ℓ` large" is `∃ ℓ₀, ∀ ℓ ≥ ℓ₀`, and `o(log t_ℓ)` is `δ_ℓ log t_ℓ`
  with `δ_ℓ → 0`. As in the paper, `ℓ₀` and `δ` depend only on the grid, `K` and the two pairs:
  they are chosen before the order, the sequences (any ones with these pairs at `ℓ` and `ℓ - 1`),
  the instance, the arms and the outcome. One `δ` serves all the bounds of a lemma. At `ℓ = 1` the
  index `ℓ - 1 = 0` is not a rank of the paper; this does not matter, since `ℓ₀` can be increased.
* "For every outcome" is "for almost every run" `ω'` of the learner: the space of all sequences
  also contains some that do not follow its rule.
* The statistics at `t_ℓ` are functions of the history `IT.hist (g.t ℓ) ω'` of the rounds before
  `t_ℓ`: `b_ℓ` is `NAP.leader`, `W_ℓ` is `NAP.dispersion`, `I_ℓ` is `NAP.evidence`, `D_ℓ(u)` is
  `NAP.information`, and `Z_ℓ` is `NAP.information` at `μ`. `R_ℓ` is `NAP.ceiling g w ℓ` and `γ` is
  `NAP.driftRate x b w`. `Δ_c` is `(⨆ i, μ i) - μ c`, and `log Δ_c^{-2}` is `log (1 / Δ_c²)`. -/
theorem Incognita.Statements.P015.targets_served {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (∀ a, a ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') →
          NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (g.t (ℓ + 1) / 2) ≤
            pullCount IT.action a (g.t (ℓ + 1)) ω' ∧
          (pullCount IT.action a (g.t (ℓ + 1)) ω' : ℝ) ≤
            max (pullCount IT.action a (g.t ℓ) ω' : ℝ)
              (NAP.target e g b w ℓ (IT.hist (g.t ℓ) ω') a (2 * g.t (ℓ + 1))) + 1) ∧
        (g.t (ℓ + 1) : ℝ) / 2 ≤
          pullCount IT.action (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) (g.t (ℓ + 1)) ω' := by
  sorry
