/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.BoundaryTilts
public import Incognita.P000.Witnesses
public import Incognita.TransferBandits.PriorGame
public import Incognita.TransferBandits.SizeRules

/-! # Joint satisfiability of the lemmas of P000 on the tilted measure

The continuation of `Incognita.P000.Witnesses` for the frozen statements of P000 that use the
tilted measure `𝐐^G_ℓ` of [INC-P000, Definition `def:Q`]: `change_of_measure_stack` (`lem:com`) and
`typical_values` (`lem:typ`). Their hypotheses are those of `two_batches_ahead` (the grid `𝖦_2` and
HY with the default parameters, batched and consistent there), of `boundary_tilts_mix` (the
example instance, its sub-optimal arm, the boundary tilt `exampleTilt` and `s = 1/2`), a
realization of the learner on the reward stacks, and the objects of `def:Q` given by their
defining equations.

## Main definitions

* `hyGeoTwoStrategy`: HY with the default parameters on `𝖦_2`, realized on the reward stacks as a
  strategy of P003's prior game (`Incognita.TransferBandits.PriorStrategy`); being deterministic,
  it ignores the randomization.

## Main statements

* `hyGeoTwoStrategy_realizes`: it realizes `hyGeoTwo` round by round.
* `measurable_tilt`: the map defining `𝐐` is measurable, for every strategy (a check that
  `Measure.map` in the hypothesis `hQ` is the image measure).
* `tilted_measure_satisfiable`: the hypotheses of `Incognita.Statements.P000.typical_values`, which
  contain those of `Incognita.Statements.P000.change_of_measure_stack`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006 Incognita.TransferBandits

/-- HY with the default parameters on `𝖦_2` (`hyGeoTwo`), realized on the reward stacks: at the
round `r` it plays `HY.next` at the history of the pairs (arm, reward) of the rounds `< r`, and,
being deterministic, ignores the randomization. -/
noncomputable def hyGeoTwoStrategy : PriorStrategy Bool where
  act r x := HY.next 1 2 geoTwo.hyOmega geoTwo.hyTheta geoTwo.hyGamma geoTwo r (pairsHist x.2)
  measurable_act r :=
    (HY.measurable_next _ _ _ _ _ _ r).comp ((measurable_pairsHist r).comp measurable_snd)

/-- `hyGeoTwoStrategy` realizes `hyGeoTwo`: the action of the round `r` is a constant function of
the coordinate `U_r`, whose image of the uniform law is the Dirac mass at HY's choice, the policy
of `hyGeoTwo`. -/
lemma hyGeoTwoStrategy_realizes (r : ℕ) (h : Fin r → Bool × ℝ) :
    ∃ f : unitInterval → Bool,
      (∀ u : ℕ → unitInterval, hyGeoTwoStrategy.act r (u, h) = f (u r)) ∧
      (volume : Measure unitInterval).map f = hyGeoTwo.policy r (pairsHist h, ()) := by
  refine ⟨fun _ ↦ HY.next 1 2 geoTwo.hyOmega geoTwo.hyTheta geoTwo.hyGamma geoTwo r
    (pairsHist h), fun _ ↦ rfl, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  simp [hyGeoTwo, hy, hyAlg, Algorithm.deterministic, Kernel.deterministic_apply]

/-- The hypotheses of `Incognita.Statements.P000.typical_values` hold together, and so do those of
`Incognita.Statements.P000.change_of_measure_stack`, which are among them: the grid `𝖦_2`, HY with
the default parameters (batched, and consistent on `𝒫` there), its realization
`hyGeoTwoStrategy`, the example instance `(Ber(0.7), Ber(0.5))` and its sub-optimal arm `false`,
the boundary tilt `exampleTilt`, `s = 1/2`, `ℓ = 2`, `𝐐`, `𝓛_1`, `𝓛_2` given by their defining
equations, `D = max D₀ 1` for the constant `D₀` of `Incognita.P000.boundary_tilts_mix` (proved),
and `ε_H = 1`. -/
lemma tilted_measure_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (σ : PriorStrategy Bool)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool) (G : Measure ℝ) (s : ℝ) (ℓ : ℕ)
      (Q : Measure (SourceSpace Bool)) (S₁ S₂ : Measure ℝ → SourceSpace Bool → ℝ) (D εH : ℝ),
      2 ≤ Fintype.card Bool ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧
      (∀ (r : ℕ) (h : Fin r → Bool × ℝ), ∃ f : unitInterval → Bool,
        (∀ u : ℕ → unitInterval, σ.act r (u, h) = f (u r)) ∧
        (volume : Measure unitInterval).map f = alg.policy r (pairsHist h, ())) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ G ∈ unitLaws ∧
      ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) ∧
      (∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
        G = (ν a).withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) ∧
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 ≤ ℓ ∧
      Q = ((sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ G)).map
        (fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
          if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
          else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a))) ∧
      (∀ ρ ω, S₁ ρ ω = ∑ j ∈ Finset.range (σ.counts (g.t (ℓ - 1)) ω a),
        Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal) ∧
      (∀ ρ ω, S₂ ρ ω =
        ∑ j ∈ Finset.Ico (σ.counts (g.t (ℓ - 1)) ω a) (σ.counts (g.t ℓ) ω a),
          Real.log (G.rnDeriv ρ (ω.2 a j)).toReal) ∧
      0 < D ∧
      (∀ ρ : Measure ℝ,
        (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
          ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
        (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
        (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))) ∧
      0 < εH := by
  obtain ⟨D₀, hD₀⟩ := (boundary_tilts_mix two_le_card_bool exampleBandit example_instance.1
    example_instance.2.2 exampleTilt exampleTilt_isBoundaryTilt.1 exampleTilt_isBoundaryTilt.2.1
    exampleTilt_isBoundaryTilt.2.2 (s := 1 / 2) (by norm_num)).2.1
  have hwide : ∀ l : ℝ, Set.Icc l (l + D₀) ⊆ Set.Icc l (l + max D₀ 1) := fun l ↦
    Set.Icc_subset_Icc le_rfl (by linarith [le_max_left D₀ 1])
  refine ⟨geoTwo, hyGeoTwo, hyGeoTwoStrategy, exampleBandit, inferInstance, false, exampleTilt,
    1 / 2, 2, _, _, _, max D₀ 1, 1, two_le_card_bool, isBatched_hyAlg _ _ _ _ _ _,
    hyGeoTwo_isConsistent, hyGeoTwoStrategy_realizes, example_instance.1, example_instance.2.2,
    exampleTilt_isBoundaryTilt.1, exampleTilt_isBoundaryTilt.2.1, exampleTilt_isBoundaryTilt.2.2,
    by norm_num, le_rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    lt_max_of_lt_right one_pos, fun ρ hρ ↦ ?_, one_pos⟩
  obtain ⟨-, -, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩ := hD₀ ρ hρ
  exact ⟨⟨l₁, hl₁.mono fun _ hy ↦ hwide l₁ hy⟩, ⟨l₂, hl₂.mono fun _ hy ↦ hwide l₂ hy⟩⟩

/-- **Check** for `Incognita.Statements.P000.change_of_measure_stack` and `typical_values`: the
map of their hypothesis `hQ`, which replaces the stack of `a` from the index `N_a(t_n)` on by the
sequence `Y`, is measurable, for every strategy `σ`, every arm and every rank. So `𝐐` is the image
measure of `P_ν ⊗ G^⊗ℕ` (Mathlib's `Measure.map` of a map that is not a.e.-measurable is a junk
value), hence a probability measure when `G` is one. -/
lemma measurable_tilt {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (σ : PriorStrategy α) (a : α) (n : ℕ) :
    Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a fun k ↦
      if k < σ.counts n p.1 a then p.1.2 a k else p.2 (k - σ.counts n p.1 a)) := by
  have hN : Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ σ.counts n p.1 a :=
    ((measurable_pi_apply a).comp (σ.measurable_state n).fst).comp measurable_fst
  have hX : ∀ c k, Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ p.1.2 c k := fun c k ↦
    (measurable_pi_apply k).comp ((measurable_pi_apply c).comp measurable_fst.snd)
  refine measurable_fst.fst.prodMk (measurable_pi_iff.2 fun c ↦ measurable_pi_iff.2 fun k ↦ ?_)
  by_cases hc : c = a
  · subst hc
    simp only [Function.update_self]
    have : Measurable fun q : ℕ × (SourceSpace α × (ℕ → ℝ)) ↦
        if k < q.1 then q.2.1.2 c k else q.2.2 (k - q.1) :=
      measurable_from_prod_countable_right fun m ↦ by
        dsimp only
        split_ifs
        · exact hX c k
        · exact (measurable_pi_apply _).comp measurable_snd
    exact this.comp (hN.prodMk measurable_id)
  · simp only [Function.update_of_ne hc]
    exact hX c k

/-- `Incognita.Statements.P000.change_of_measure_stack`: `tilted_measure_satisfiable` (its
hypotheses are those of `typical_values` without `D` and `ε_H`). -/
alias change_of_measure_stack_satisfiable := tilted_measure_satisfiable

/-- `Incognita.Statements.P000.typical_values`: `tilted_measure_satisfiable`. -/
alias typical_values_satisfiable := tilted_measure_satisfiable

end Incognita.P000
