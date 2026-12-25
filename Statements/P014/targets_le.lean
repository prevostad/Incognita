/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:targets`: the targets of a sub-optimal arm

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:targets`] In the setting of Assumption `ass:level`, let `a` be a
sub-optimal arm and, for `ℓ ≥ 1`, let `E_ℓ` be the event that `b_ℓ ≠ a` and
`|K̂_ℓ(a) - 𝒦_a| > ω_ℓ 𝒦_a / 4`. Let `i ≥ i₀ + 3` and `u` a round of batch `i + 1`. If `b_i ≠ a`,
then `n_{i,a}(u) ≤ lev_u / 𝒦_a + 2 X^(1/3) lev_u^(2/3) / 𝒦_a + 3 + U_{i+1} 1(E_i ∪ E_{i-1})`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`; the statistics at `t_i` and the
target are written as in `Incognita.Statements.P014.count_decomposition`.
* The claim holds almost surely, for all `i` and `u` at once. `u` is the paper's round, numbered
  from `1`: batch `i + 1` is `t_i < u ≤ t_{i+1}`.
* `m⋆` and `𝒦_a` are `ms` and `Ka`, with their defining equations.
* `E_i ∪ E_{i-1}` is the set of the `ω'` such that `E_ℓ` holds for some `ℓ ∈ {i - 1, i}`. The
  divergence `K̂_ℓ(a)` is in `ℝ≥0∞`; when it is `+∞` the distance to `𝒦_a < ∞` is infinite, and this
  case of `E_ℓ` is written apart. -/
theorem Incognita.Statements.P014.targets_le {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀)
    {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)),
      ∀ i, i₀ + 3 ≤ i → ∀ u, g.t i < u → u ≤ g.t (i + 1) →
        TwoAhead.leader e g U i (IT.hist (g.t i) ω) ≠ a →
          (TwoAhead.target e g lev U i (IT.hist (g.t i) ω) u a : ℝ) ≤
            lev u / Ka + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / Ka + 3 +
              {ω' | ∃ ℓ ∈ ({i - 1, i} : Set ℕ),
                TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω') ≠ a ∧
                  (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω') a = ⊤ ∨
                    TwoAhead.margin g lev ℓ * Ka / 4 <
                      |(TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω') a).toReal - Ka|)}.indicator
                (fun _ ↦ (U (i + 1) : ℝ)) ω := by
  sorry
