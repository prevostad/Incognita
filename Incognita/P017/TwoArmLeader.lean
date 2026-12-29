/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DenseRefine
public import Incognita.P001.EmbedGaussian
public import Incognita.P001.LimitPoliciesCompact

/-! # Two arms: a limit policy that follows the leader

With two arms, there is a limit policy on `[0, 1]` that pulls only the arm with the larger reward
(the myopic policy of [INC-P017, Proposition `prop:known-average`], on `[0, 1]`). It is the witness
of the statements on the spiders of [INC-P017, Lemmas `lem:spider` and `lem:optspider`].

The paper builds it from the stochastic integrals `∫ 1(M > 0) dM`. Here it is a limit of the
discrete policies of [INC-P001, Definition `def:g-pol`] that pull, on each cell of the grid
`(j/N)_j`, the arm that leads at the beginning of the cell: they are limit policies, `𝒲` is compact,
and the property passes to the limit because its negation is, for given times, an open condition.

## Main statements

* `exists_leader_discretePolicy`: the discrete policies.
* `exists_isLimitPolicy_leader`: the limit policy; while an arm is behind, its rewards and its clock
  are constant.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

/-- The discrete policy on the grid `(j/N)_j` that pulls, on each cell, the arm that leads at its
beginning (the arm `1` in case of equality): if the arm `k` is behind during `[a', b]`, its rewards
and its clock are constant on `[a, b]`, when `a' + 1/N ≤ a`. -/
lemma exists_leader_discretePolicy {N : ℕ} (hN : 0 < N) :
    ∃ π : DiscretePolicy (Fin 2), ∀ (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) (k k' : Fin 2), k ≠ k' →
      ∀ a' a b : I, (a' : ℝ) + 1 / N ≤ a → a ≤ b →
        (∀ s ∈ Set.Icc a' b, (π.run u y).1 s k < (π.run u y).1 s k') →
        (π.run u y).1 a k = (π.run u y).1 b k ∧ (π.run u y).2 a k = (π.run u y).2 b k := by
  classical
  have hev : ∀ j : Fin 2, Measurable fun z : ℝ × C(I, Fin 2 → ℝ) ↦ z.2 1 j := fun j ↦
    (measurable_pi_apply j).comp ((continuous_eval_const (1 : I)).measurable.comp measurable_snd)
  let π : DiscretePolicy (Fin 2) :=
    { grid := TimeGrid.uniform N hN
      rule := fun _ z ↦ if z.2 1 1 < z.2 1 0 then Pi.single 0 1 else Pi.single 1 1
      measurable_rule := fun _ ↦
        Measurable.ite (measurableSet_lt (hev 1) (hev 0)) measurable_const measurable_const
      rule_mem := fun _ z ↦ by split_ifs <;> exact LMLExplore.single_mem_simplex _ }
  have hm : π.grid.m = N := rfl
  have htime : ∀ j ≤ N, π.grid.time j = j / N := fun j hj ↦ by
    rw [time_eq π.grid hj]; rfl
  refine ⟨π, fun u y k k' hkk a' a b haa hab hlead ↦ ?_⟩
  have halloc : (π.run u y).2 a k = (π.run u y).2 b k := by
    change π.allocFrom (π.props u y) π.grid.m a k = π.allocFrom (π.props u y) π.grid.m b k
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.1 hj
    have ht := htime j hj'.le
    have hts : π.grid.time (j + 1) = π.grid.time j + 1 / N := by
      rw [ht, htime _ hj']; push_cast; ring
    rcases lt_or_ge (b : ℝ) (π.grid.time j) with h1 | h1
    · rw [cellTime_of_le _ h1.le, cellTime_of_le _ ((Subtype.coe_le_coe.2 hab).trans h1.le)]
    rcases lt_or_ge (π.grid.time j) a' with h2 | h2
    · have h3 : π.grid.time (j + 1) ≤ a := by rw [hts]; linarith
      rw [cellTime_of_ge _ h3, cellTime_of_ge _ (h3.trans (Subtype.coe_le_coe.2 hab))]
    -- the decision time `t_j` is in `[a', b]`: the arm `k` is behind, and is not pulled
    suffices h : π.props u y j k = 0 by rw [h, mul_zero, mul_zero]
    have htj : (π.grid.t ⟨j, Nat.lt_succ_of_lt hj'⟩ : ℝ) = π.grid.time j :=
      (time_eq π.grid hj'.le).symm
    have hobs : π.obsFrom y (π.props u y) j 1 =
        (π.run u y).1 (π.grid.t ⟨j, Nat.lt_succ_of_lt hj'⟩) := by
      rw [obsFrom_eq_stop π y (π.props u y) hj'.le le_rfl]
      exact congrArg (fun s ↦ π.obsFrom y (π.props u y) N s) (min_eq_right unitInterval.le_one')
    have hl := hlead (π.grid.t ⟨j, Nat.lt_succ_of_lt hj'⟩)
      ⟨Subtype.coe_le_coe.1 (h2.trans_eq htj.symm), Subtype.coe_le_coe.1 (htj.trans_le h1)⟩
    rw [← hobs] at hl
    rw [props_of_lt π u y hj']
    change (if π.obsFrom y (π.props u y) j 1 1 < π.obsFrom y (π.props u y) j 1 0
      then Pi.single 0 1 else Pi.single 1 1 : Fin 2 → ℝ) k = 0
    fin_cases k <;> fin_cases k' <;> simp_all [not_lt_of_gt]
  refine ⟨?_, halloc⟩
  change y k (Real.toNNReal ((π.run u y).2 a k)) = y k (Real.toNNReal ((π.run u y).2 b k))
  rw [halloc]

/-- **A limit policy that follows the leader**, for two arms: almost surely, on every interval
`[a, b]` on which the arm `k` is behind the other arm, the rewards and the clock of `k` are
constant. -/
lemma exists_isLimitPolicy_leader :
    ∃ Q : Measure (Omega (Fin 2)), IsLimitPolicy (Fin 2) Q ∧
      ∀ᵐ p ∂Q, ∀ k k' : Fin 2, k ≠ k' → ∀ a b : I, a ≤ b →
        (∀ s ∈ Set.Icc a b, p.1 s k < p.1 s k') → p.1 a k = p.1 b k ∧ p.2 a k = p.2 b k := by
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel (Fin 2)
  have := hM.isProbabilityMeasure
  choose π hπ using fun n : ℕ ↦ exists_leader_discretePolicy n.succ_pos
  have hrun : ∀ n, Measurable fun ω ↦ (π n).run (U ω) (Y ω) := fun n ↦
    (π n).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  let Qs : ℕ → ProbabilityMeasure (Omega (Fin 2)) := fun n ↦
    ⟨(π n).law P U Y, by rw [DiscretePolicy.law]; infer_instance⟩
  obtain ⟨Q, hQ, φ, hφ, hlim⟩ :=
    (limitPolicies_convex_compact (α := Fin 2)).2.tendsto_subseq (x := Qs) fun n ↦
      discrete_isLimitPolicy P U Y hM (π n)
  refine ⟨Q, hQ, ?_⟩
  -- the bad event at given times `a' < a ≤ b` is open, and is null for `n` large
  have hbad : ∀ (k k' : Fin 2), k ≠ k' → ∀ a' a b : I, a' < a → a ≤ b →
      ∀ᵐ p ∂(Q : Measure (Omega (Fin 2))), (∀ s ∈ Set.Icc a' b, p.1 s k < p.1 s k') →
        p.1 a k = p.1 b k ∧ p.2 a k = p.2 b k := fun k k' hkk a' a b haa hab ↦ by
    have hopen : IsOpen {p : Omega (Fin 2) | (∀ s ∈ Set.Icc a' b, p.1 s k < p.1 s k') ∧
        (p.1 a k ≠ p.1 b k ∨ p.2 a k ≠ p.2 b k)} := by
      have hU : IsOpen {x : Fin 2 → ℝ | x k < x k'} := isOpen_lt (by fun_prop) (by fun_prop)
      have h1 : IsOpen {p : Omega (Fin 2) | p.1 a k ≠ p.1 b k} :=
        isOpen_ne_fun (by fun_prop) (by fun_prop)
      have h2 : IsOpen {p : Omega (Fin 2) | p.2 a k ≠ p.2 b k} :=
        isOpen_ne_fun (by fun_prop) (by fun_prop)
      exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).preimage
        continuous_fst).inter (h1.union h2)
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
    have hzero : ∀ᶠ n in atTop, ((Qs ∘ φ) n : Measure (Omega (Fin 2)))
        {p | (∀ s ∈ Set.Icc a' b, p.1 s k < p.1 s k') ∧
          (p.1 a k ≠ p.1 b k ∨ p.2 a k ≠ p.2 b k)} = 0 := by
      have hpos : 0 < (a : ℝ) - a' := sub_pos.2 (Subtype.coe_lt_coe.2 haa)
      obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hpos
      filter_upwards [eventually_ge_atTop n₀] with n hn
      change (P.map fun ω ↦ (π (φ n)).run (U ω) (Y ω)) _ = 0
      rw [Measure.map_apply (hrun _) hopen.measurableSet]
      refine measure_mono_null (fun ω hω ↦ ?_) measure_empty
      have h1 : 1 / ((φ n).succ : ℝ) ≤ 1 / ((n₀ : ℝ) + 1) := by
        rw [Nat.cast_succ]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ (hn.trans (hφ.id_le n)))
      have h2 := hπ (φ n) (U ω) (Y ω) k k' hkk a' a b (by linarith) hab hω.1
      exact hω.2.elim (fun h ↦ h h2.1) fun h ↦ h h2.2
    rw [liminf_congr hzero, liminf_const] at hle
    have hnull := le_antisymm hle bot_le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with p hp hlead
    by_contra h
    exact hp ⟨hlead, by tauto⟩
  -- countably many times, then all times by continuity
  have hall : ∀ᵐ p ∂(Q : Measure (Omega (Fin 2))), ∀ k k' : Fin 2, k ≠ k' → ∀ i j l : ℕ,
      TopologicalSpace.denseSeq I i < TopologicalSpace.denseSeq I j →
      TopologicalSpace.denseSeq I j ≤ TopologicalSpace.denseSeq I l →
      (∀ s ∈ Set.Icc (TopologicalSpace.denseSeq I i) (TopologicalSpace.denseSeq I l),
        p.1 s k < p.1 s k') →
      p.1 (TopologicalSpace.denseSeq I j) k = p.1 (TopologicalSpace.denseSeq I l) k ∧
        p.2 (TopologicalSpace.denseSeq I j) k = p.2 (TopologicalSpace.denseSeq I l) k := by
    simp only [ae_all_iff]
    exact fun k k' hkk i j l hij hjl ↦ hbad k k' hkk _ _ _ hij hjl
  filter_upwards [hall] with p hp k k' hkk a b hab hlead
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨rfl, rfl⟩
  -- the paths of `k` are constant on the dense times of `(a, b)`
  set d := TopologicalSpace.denseSeq I
  have hd : Dense (Set.range d) := TopologicalSpace.denseRange_denseSeq I
  have hconst : ∀ j l : ℕ, d j ∈ Set.Ioo a b → d l ∈ Set.Ioo a b →
      p.1 (d j) k = p.1 (d l) k ∧ p.2 (d j) k = p.2 (d l) k := fun j l hj hl ↦ by
    wlog hjl : d j ≤ d l generalizing j l
    · exact (this l j hl hj (le_of_not_ge hjl)).imp Eq.symm Eq.symm
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_between hj.1
    exact hp k k' hkk i j l hi.2 hjl fun s hs ↦
      hlead s ⟨hi.1.le.trans hs.1, hs.2.trans hl.2.le⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hd.exists_between hlt
  have hcl : ∀ f : I → ℝ, Continuous f → (∀ j, d j ∈ Set.Ioo a b → f (d j) = f (d m)) →
      f a = f b := fun f hf h ↦ by
    have hsub : Set.Icc a b ⊆ {s | f s = f (d m)} := by
      rw [← closure_Ioo hlt.ne]
      refine closure_minimal ((hd.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal ?_
        (isClosed_eq hf continuous_const))) (isClosed_eq hf continuous_const)
      rintro _ ⟨hs, j, rfl⟩
      exact h j hs
    exact (hsub (Set.left_mem_Icc.2 hab)).trans (hsub (Set.right_mem_Icc.2 hab)).symm
  exact ⟨hcl (fun s ↦ p.1 s k) (by fun_prop) fun j hj ↦ (hconst j m hj hm).1,
    hcl (fun s ↦ p.2 s k) (by fun_prop) fun j hj ↦ (hconst j m hj hm).2⟩

end Incognita.P017
