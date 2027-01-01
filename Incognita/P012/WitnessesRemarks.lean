/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.TwoFull
public import Incognita.P012.WitnessesClasses
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # P012: joint satisfiability of the statements on the text after the corollaries

The lemma `<name>_satisfiable` gives explicit objects satisfying all the hypotheses of
`Incognita.Statements.P012.<name>` at once (AGENTS.md §6.4), for the claims made in the text that
follows Corollaries `cor:linear`, `cor:two`, `cor:twofull` and `cor:unimodal`, Theorem `thm:fluct`
and Proposition `prop:lower`, and in the abstract (entries SC1 to SC9 of
`papers/P012-finite-classes-linear-factor/statement-corrections.md`). The grids are doubly
exponential (ratio limit `x = 2`) and the margin is `ε = 1/2`. A non-neighbour of the optimal arm
needs three arms: the graph is the path `0 - 1 - 2` and the instance is
`(Ber(1/4), Ber(1/2), Ber(3/4))`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits Incognita.P000

open scoped unitInterval

namespace Incognita.P012

/-! ### The irregular linear instance -/

/-- After `cor:linear`, the allocation: `q = 2/5` in the unit interval, the exponent `s = 1` (the
`σ` of the statement), and the sequences `ϑ_n = μ(θ)` and `ρ_n = 1/(n + 1)`; `φ`, `D` and `Θ` are
given by their defining equations. -/
lemma linear_irregular_allocation_satisfiable :
    ∃ (q : I) (s : ℝ) (v : ℕ → Bool → ℝ) (ρ : ℕ → ℝ), (q : ℝ) = 2 / 5 ∧ 0 < s ∧
      Tendsto v atTop (nhds (meanVec (twoArmInstance q))) ∧ Tendsto ρ atTop (nhds 0) ∧
      (∀ n, 0 < ρ n) ∧ ∀ n, |v n true - 1 / 2| ≤ 1 / 2 * ρ n := by
  refine ⟨⟨2 / 5, by norm_num, by norm_num⟩, 1, fun _ ↦ meanVec (twoArmInstance _),
    fun n ↦ 1 / ((n : ℝ) + 1), rfl, one_pos, tendsto_const_nhds,
    tendsto_one_div_add_atTop_nhds_zero_nat, fun n ↦ by positivity, fun n ↦ ?_⟩
  have h : (0 : ℝ) ≤ 1 / 2 * (1 / ((n : ℝ) + 1)) := by positivity
  simpa [meanVec_twoArmInstance] using h

/-- After `cor:linear`, the learner: `q = 2/5`, an order of the arms, `ε = 1/2` and the grid `𝖣_2`
with `x = 2`; `φ`, `D` and `Θ` are given by their defining equations. -/
lemma linear_irregular_bsp_satisfiable :
    ∃ (q : I) (_ : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ) (g : Grid (Fintype.card Bool)) (x : ℝ),
      (q : ℝ) = 2 / 5 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) :=
  ⟨⟨2 / 5, by norm_num, by norm_num⟩, orderBool, 1 / 2, dExpTwo, 2, rfl, by norm_num, by norm_num,
    tendsto_ratio_dExpTwo⟩

/-! ### The optimal batch-end constant of the classes of two instances -/

/-- After `cor:twofull`: `q = 1/4`, `r = 3/4` and the grid `𝖣_2` with `x = 2`; `Θ_{q,r}`, `Bh_{q,r}`
and `Ch⋆_{q,r}` are given by their defining equations. -/
lemma twoFull_batchEndConstant_satisfiable :
    ∃ (q r : I) (g : Grid (Fintype.card Bool)) (x : ℝ), 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧
      1 / 2 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) :=
  ⟨oneQuarter, threeQuarters, dExpTwo, 2, by norm_num, oneQuarter_lt_half, half_lt_threeQuarters,
    threeQuarters_lt_one, by norm_num, tendsto_ratio_dExpTwo⟩

/-- After `cor:two`: `p = 3/4`, the grid `𝖣_2` with `x = 2 ≥ 1`, and `δ = 1`; `Θ_p` and `k_p` are
given by their defining equations. -/
lemma twoInstance_batchEndConstant_satisfiable :
    ∃ (p : I) (g : Grid (Fintype.card Bool)) (x δ : ℝ), 1 / 2 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 1 ≤ x ∧
      Tendsto g.ratio atTop (nhds x) ∧ 0 < δ :=
  ⟨threeQuarters, dExpTwo, 2, 1, half_lt_threeQuarters, threeQuarters_lt_one, by norm_num,
    tendsto_ratio_dExpTwo, one_pos⟩

/-- After `cor:twofull`, the limits: `q = 1/4` and `r = 3/4`; `Bh_{q,r}` and `Ch⋆_{q,r}` are given
by their defining equations. -/
lemma twoFull_bounds_tendsto_satisfiable :
    ∃ q r : I, 0 < (q : ℝ) ∧ (q : ℝ) < 1 / 2 ∧ 1 / 2 < (r : ℝ) ∧ (r : ℝ) < 1 :=
  twoFull_constants_satisfiable

/-! ### The two regimes of the bound of `thm:fluct` -/

/-- After `thm:fluct`, the two regimes: the class `Θ_B`, `θ = (Ber(1/2), Ber(1/4))`,
`λ = (Ber(1/2), Ber(3/4))` and the arm `2`. The equality assumed in the case (a) is a hypothesis of
that case only; `Incognita.Statements.P012.twoInstance_bhattacharyya` gives a pair satisfying it. -/
lemma bhattacharyya_bound_regimes_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ l : Kernel Bool ℝ) (b : Bool), IsStructuredClass Θ ∧
      θ ∈ Θ ∧ l ∈ confusing Θ θ ∧ l b ≠ θ b ∧ (∀ c, c ≠ b → l c = θ c) ∧
      klDiv (θ b) (l b) ≠ ⊤ := by
  obtain ⟨Θ, -, θ, l, b, h1, -, h2⟩ := two_mul_chernoffCoeff_half_le_klDiv_satisfiable
  exact ⟨Θ, θ, l, b, h1, h2⟩

/-- After `thm:fluct`, the class `Θ_p`: `p = 3/4`; `Θ_p` is given by its defining equation. -/
lemma twoInstance_bhattacharyya_satisfiable : ∃ p : I, 1 / 2 < (p : ℝ) ∧ (p : ℝ) < 1 :=
  ⟨threeQuarters, half_lt_threeQuarters, threeQuarters_lt_one⟩

/-! ### One confusing instance, and finitely many -/

/-- In the class `Θ_{1/4,3/4}`, the only confusing instance of `(Ber(1/2), Ber(1/4))` is
`(Ber(1/2), Ber(3/4))`. -/
lemma confusing_oneQuarter_threeQuarters :
    confusing {twoArmInstance oneQuarter, twoArmInstance threeQuarters}
      (twoArmInstance oneQuarter) = {twoArmInstance threeQuarters} := by
  refine Set.Subset.antisymm (fun l hl ↦ ?_) (Set.singleton_subset_iff.2
    (twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half half_lt_threeQuarters (Or.inr rfl)))
  rcases hl.1.1 with rfl | h
  · exact absurd hl (not_mem_confusing_self _ _)
  · exact h

/-- After `prop:lower`: the class `Θ_{1/4,3/4}` and `θ = (Ber(1/2), Ber(1/4))`, whose set of
confusing instances is finite and not empty. -/
lemma structuredConstant_lt_top_of_finite_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (θ : Kernel Bool ℝ), IsStructuredClass Θ ∧ θ ∈ Θ ∧
      (confusing Θ θ).Finite ∧ (confusing Θ θ).Nonempty := by
  refine ⟨_, twoArmInstance oneQuarter, (twoFull_setting (q := oneQuarter) (r := threeQuarters)
    (by norm_num) oneQuarter_lt_half half_lt_threeQuarters threeQuarters_lt_one).1, Or.inl rfl, ?_⟩
  rw [confusing_oneQuarter_threeQuarters]
  exact ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩

/-- The abstract: `θ = (Ber(1/2), Ber(1/4))` and `λ = (Ber(1/2), Ber(3/4))`, with `C(θ) > 0`, and
the grid `𝖣_2` with `x = 2`; `Θ` is given by its defining equation. -/
lemma twoBernoulli_batchEndConstant_satisfiable :
    ∃ (θ l : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (g : Grid (Fintype.card Bool)) (x : ℝ),
      θ ∈ bernoulliClass Bool ∧ l ∈ bernoulliClass Bool ∧ 0 < structuredConstant {θ, l} θ ∧
      1 < x ∧ Tendsto g.ratio atTop (nhds x) := by
  refine ⟨twoArmInstance oneQuarter, twoArmInstance threeQuarters, inferInstance, dExpTwo, 2,
    twoArmInstance_oneQuarter_mem,
    twoArmInstance_mem_bernoulliClass_of_half_lt half_lt_threeQuarters threeQuarters_lt_one, ?_,
    by norm_num, tendsto_ratio_dExpTwo⟩
  rw [(twoFull_constants (q := oneQuarter) (r := threeQuarters) (by norm_num) oneQuarter_lt_half
    half_lt_threeQuarters threeQuarters_lt_one rfl rfl rfl).2.1]
  exact ENNReal.div_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    (LMLExplore.klBer_ne_top ⟨by norm_num, threeQuarters_lt_one⟩)

/-- After `thm:fluct`, the interpretation: the class `Θ_{1/4,3/4}`, the grid `𝖣_2` with `x = 2`, HY,
`θ = (Ber(1/2), Ber(1/4))` and `λ = (Ber(1/2), Ber(3/4))`, which differs from `θ` on the arm `false`
only. The hypothesis of the last claim, that `λ` is the only confusing instance, also holds. -/
lemma single_confusing_bound_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (g : Grid (Fintype.card Bool)) (x : ℝ)
      (alg : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ)
      (l : Kernel Bool ℝ) (b : Bool), IsStructuredClass Θ ∧ 1 ≤ x ∧
      Tendsto g.ratio atTop (nhds x) ∧ IsBatched alg g ∧ IsConsistentAtBatchEnds alg g Θ ∧
      θ ∈ Θ ∧ l ∈ confusing Θ θ ∧ l b ≠ θ b ∧ (∀ c, c ≠ b → l c = θ c) ∧
      klDiv (θ b) (l b) ≠ ⊤ ∧ confusing Θ θ = {l} := by
  obtain ⟨hS, hl, hne, -, -⟩ := twoFull_setting (q := oneQuarter) (r := threeQuarters)
    (by norm_num) oneQuarter_lt_half half_lt_threeQuarters threeQuarters_lt_one
  refine ⟨_, dExpTwo, 2, hyDExpTwo, twoArmInstance oneQuarter, inferInstance,
    twoArmInstance threeQuarters, false, hS, by norm_num, tendsto_ratio_dExpTwo,
    hyDExpTwo_isBatched, hyDExpTwo_isConsistent hS.1, Or.inl rfl, hl, hne, fun c hc ↦ ?_,
    klDiv_twoArmInstance_ne_top _ (by norm_num) threeQuarters_lt_one false,
    confusing_oneQuarter_threeQuarters⟩
  obtain rfl : c = true := by simpa using hc
  exact twoArmInstance_true _ _

/-! ### A non-neighbour of the optimal arm of a unimodal instance -/

/-- The means `(1/4, 1/2, 3/4)` on three arms. -/
noncomputable abbrev pathMeans : Fin 3 → I :=
  ![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨3 / 4, by norm_num, by norm_num⟩]

/-- `(Ber(1/4), Ber(1/2), Ber(3/4))` is unimodal on the path `0 - 1 - 2`, with optimal arm `2`. -/
lemma bernoulliBandit_pathMeans_mem :
    LMLExplore.Bandits.bernoulliBandit pathMeans ∈ unimodalClass (SimpleGraph.pathGraph 3) ∧
      bestArm (LMLExplore.Bandits.bernoulliBandit pathMeans) = 2 := by
  obtain ⟨hB, hbest⟩ := mem_bernoulliClass_and_bestArm_eq (p := pathMeans) (a := 2)
    (fun b ↦ by fin_cases b <;> norm_num [pathMeans])
    (fun b hb ↦ by fin_cases b <;> first | exact absurd rfl hb | norm_num [pathMeans])
  have hm (b : Fin 3) : meanVec (LMLExplore.Bandits.bernoulliBandit pathMeans) b = pathMeans b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit pathMeans b
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 ∧
      meanVec (LMLExplore.Bandits.bernoulliBandit pathMeans) 1 <
        meanVec (LMLExplore.Bandits.bernoulliBandit pathMeans) 2 := by
    refine ⟨by simp [SimpleGraph.pathGraph_adj], ?_⟩
    rw [hm, hm]
    norm_num [pathMeans]
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 ∧
      meanVec (LMLExplore.Bandits.bernoulliBandit pathMeans) 0 <
        meanVec (LMLExplore.Bandits.bernoulliBandit pathMeans) 1 := by
    refine ⟨by simp [SimpleGraph.pathGraph_adj], ?_⟩
    rw [hm, hm]
    norm_num [pathMeans]
  refine ⟨⟨hB, fun c hc ↦ ?_⟩, hbest⟩
  rw [hbest] at hc ⊢
  fin_cases c
  · exact .head h01 (.single h12)
  · exact .single h12
  · exact absurd rfl hc

/-- After `cor:unimodal`: the path `0 - 1 - 2`, an order of the arms, `ε = 1/2`, the doubly
exponential grid `t_ℓ = 3^{2^{ℓ-1}}` with `x = 2`, the instance `(Ber(1/4), Ber(1/2), Ber(3/4))`,
whose optimal arm is `2`, and the arm `b = 0`. -/
lemma unimodal_bsp_nonneighbour_count_satisfiable :
    ∃ (G : SimpleGraph (Fin 3)) (_ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) (ε : ℝ)
      (g : Grid (Fintype.card (Fin 3))) (x : ℝ) (θ : Kernel (Fin 3) ℝ) (_ : IsMarkovKernel θ)
      (b : Fin 3), ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧ Tendsto g.ratio atTop (nhds x) ∧
      θ ∈ unimodalClass G ∧ b ≠ bestArm θ ∧ ¬ G.Adj (bestArm θ) b := by
  obtain ⟨hU, hbest⟩ := bernoulliBandit_pathMeans_mem
  refine ⟨SimpleGraph.pathGraph 3, (Fintype.equivFin _).symm, 1 / 2,
    Grid.doublyExp 3 (by simp), 2, LMLExplore.Bandits.bernoulliBandit pathMeans, inferInstance, 0,
    by norm_num, by norm_num, ?_, hU, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun _ hℓ ↦
      (Grid.ratio_doublyExp hℓ).symm⟩)
  · rw [hbest]
    decide
  · rw [hbest]
    simp [SimpleGraph.pathGraph_adj]

end Incognita.P012
