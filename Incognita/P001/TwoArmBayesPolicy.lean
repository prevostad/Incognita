/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmLatticeRisk

/-! # P001, `lem:K2-dp`: the Bayes policy, and the recursion computes a Bayes risk

The Bayes policy of [INC-P001, Lemma `lem:K2-dp`] exists in the class `Π_ε`
(`exists_isLatticePolicy`): for any Borel decisions `D a b : ℝ → {1, 2}` at the lattice points,
there is a policy of `Π_ε` that pulls the arm `D a b (Ū)` at `(aε, bε)`. The observed path does not
show the allocation, so the policy recomputes its lattice point from its earlier decisions: the
number `A_i` of blocks given to arm `1` before `t_i` follows the recursion
`A_{i+1} = A_i + 1{D(A_i, i + 1 - A_i)(w_i(A_i)) = 1}` (`exists_latticeState`), where `w_i(a)` is
the value of `Ū` at `t_i` if the allocation is `(aε, (i + 1 - a)ε)`. The same recursion, read with
`w_i(a) = z_i`, gives the point as a function of the statistics `z_i = Ū(τ(t_i))`, as the
definition of `Π_ε` asks.

## Main statements

* `Incognita.P001.exists_isLatticePolicy`: the policies of `Π_ε` with given decisions.
* `Incognita.P001.twoArm_bayes_recursion` [INC-P001, Lemma `lem:K2-dp`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.TwoArm

/-- **The lattice point as a function of the data**: the recursion
`A_0 = A_1 = 1`, `A_{i+1} = A_i + 1{D(A_i, i + 1 - A_i)(w_i(A_i)) = 1}`, `i ≥ 1`, defines Borel
functions of `w`; `A_i` only reads `w_j(A_j)`, `1 ≤ j < i`. -/
lemma exists_latticeState (D : ℕ → ℕ → ℝ → Fin 2) (hD : ∀ a b, Measurable (D a b)) :
    ∃ A : ℕ → (ℕ → ℕ → ℝ) → ℕ, (∀ i, Measurable (A i)) ∧ (∀ w, A 1 w = 1) ∧
      (∀ i, 1 ≤ i → ∀ w, A (i + 1) w =
        A i w + if D (A i w) (i + 1 - A i w) (w i (A i w)) = 0 then 1 else 0) ∧
      ∀ i w w', (∀ j, 1 ≤ j → j < i → w j (A j w) = w' j (A j w)) → A i w = A i w' := by
  set A : ℕ → (ℕ → ℕ → ℝ) → ℕ := fun i w ↦ Nat.rec 1 (fun i a ↦
    a + if i = 0 then 0 else if D a (i + 1 - a) (w i a) = 0 then 1 else 0) i with hA
  have hsucc : ∀ i w, A (i + 1) w = A i w + if i = 0 then 0 else
    if D (A i w) (i + 1 - A i w) (w i (A i w)) = 0 then 1 else 0 := fun i w ↦ rfl
  refine ⟨A, fun i ↦ ?_, fun w ↦ rfl, fun i hi w ↦ ?_, fun i ↦ ?_⟩
  · induction i with
    | zero => exact measurable_const
    | succ i ih =>
      have hg : Measurable fun p : (ℕ → ℕ → ℝ) × ℕ ↦
          p.2 + if i = 0 then 0 else if D p.2 (i + 1 - p.2) (p.1 i p.2) = 0 then 1 else 0 := by
        refine measurable_from_prod_countable_left fun a ↦ ?_
        refine measurable_const.add ?_
        split_ifs with hi
        · exact measurable_const
        · refine Measurable.ite ?_ measurable_const measurable_const
          exact ((hD a (i + 1 - a)).comp ((measurable_pi_apply a).comp (measurable_pi_apply i)))
            (measurableSet_singleton 0)
      exact hg.comp (measurable_id.prodMk ih)
  · rw [hsucc, ite_eq_right (by omega)]
  · induction i with
    | zero => intro w w' _; rfl
    | succ i ih =>
      intro w w' h
      have he := ih w w' fun j h1 hj ↦ h j h1 (by omega)
      rw [hsucc, hsucc, ← he]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · rw [h i hi (by omega)]

/-- The grid `0, 2/n, 3/n, …, 1` of the class `Π_ε`, `ε = 1/n`. -/
lemma exists_latticeGrid {n : ℕ} (hn : 2 ≤ n) : ∃ g : TimeGrid, g.m + 1 = n ∧
    ∀ i, (g.t i : ℝ) = if (i : ℕ) = 0 then 0 else ((i : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := by positivity
  refine ⟨{
    m := n - 1
    t := fun i ↦ ⟨if (i : ℕ) = 0 then 0 else ((i : ℝ) + 1) / n, ?_⟩
    t_zero := by ext; simp
    t_last := ?_
    strictMono := ?_ }, by simp only; omega, fun i ↦ rfl⟩
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ n)
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, (div_le_one hn').2 hi⟩
  · ext
    have h1 : n - 1 ≠ 0 := by omega
    have h2 : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
    simp [h1, h2, hn'.ne']
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    rw [← Subtype.coe_lt_coe]
    simp only [show (j : ℕ) ≠ 0 by omega, ite_false]
    split_ifs with h
    · positivity
    · gcongr

/-- **A batched policy from its decisions**: for a grid `g` and Borel rules `F i` with values in the
simplex, reading only `x_1, …, x_i`, there is a batched policy on `g` whose proportions are `F i`
applied to the values `x_j = X(t_j)` of its observed path. -/
lemma exists_batched_of_rules (g : TimeGrid) (F : ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → ℝ)
    (hFm : ∀ i, Measurable (F i)) (hFs : ∀ i x, F i x ∈ LMLExplore.simplex (Fin 2))
    (hFc : ∀ i x x', (∀ j, 1 ≤ j → j ≤ i → x j = x' j) → F i x = F i x') :
    ∃ π : DiscretePolicy (Fin 2), π.grid = g ∧ π.IsBatched ∧ ∀ u y i, i < π.grid.m →
      π.props u y i = F i fun j k ↦
        y k (Real.toNNReal (π.allocFrom (π.props u y) π.grid.m (π.grid.time j) k)) := by
  refine ⟨{ grid := g
            rule := fun i z ↦ F i fun j ↦ z.2 (g.t ⟨min j g.m, by omega⟩)
            measurable_rule := fun i ↦ (hFm i).comp (Measurable.of_eval fun j ↦
              (ContinuousMap.measurable_eval _).comp measurable_snd)
            rule_mem := fun i z ↦ hFs _ _ }, rfl, fun i ↦ ?_, fun u y i hi ↦ ?_⟩
  · refine ⟨fun p ↦ F i fun j ↦ if h : 1 ≤ j ∧ j ≤ i then p.2 ⟨j - 1, by omega⟩ else 0,
      (hFm i).comp (Measurable.of_eval fun j ↦ ?_), fun u x ↦ hFc i _ _ fun j h1 hj ↦ ?_⟩
    · split_ifs with h
      · exact (measurable_pi_apply _).comp measurable_snd
      · exact measurable_const
    · have hi : (i : ℕ) < g.m := i.isLt
      have hidx : (⟨min j g.m, by omega⟩ : Fin (g.m + 1)) = ⟨j - 1 + 1, by omega⟩ :=
        Fin.ext (by simp only; omega)
      simp only [h1, hj, and_self, ↓reduceDIte, hidx]
  · rw [props_of_lt _ u y hi]
    refine hFc i _ _ fun j h1 hj ↦ ?_
    ext k
    simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
    rw [allocFrom_of_le _ _ hi.le (time_mono _ hj)]
    rfl

/-- **The policies of `Π_ε` with given decisions**: for Borel decisions `D a b` at the lattice
points, there is a policy of `Π_ε` that pulls at each visit of `(aε, bε)`, `a + b < n`, the arm
`D a b (Ū(aε, bε))`. -/
lemma exists_isLatticePolicy {n : ℕ} (hn : 2 ≤ n) (D : ℕ → ℕ → ℝ → Fin 2)
    (hD : ∀ a b, Measurable (D a b)) :
    ∃ π : DiscretePolicy (Fin 2), IsLatticePolicy n π ∧
      ∀ u y, ∀ i : Fin π.grid.m, 1 ≤ (i : ℕ) → ∀ a b : ℕ,
        π.alloc u y (π.grid.t i.castSucc) = ![(a : ℝ) / n, (b : ℝ) / n] →
          π.props u y i = Pi.single (D a b (decisionStat π u y i.castSucc)) 1 := by
  obtain ⟨A, hAm, hA1, hAs, hAc⟩ := exists_latticeState D hD
  obtain ⟨g, hgm, hgt⟩ := exists_latticeGrid hn
  have hn' : (0 : ℝ) < n := by positivity
  -- `Ū` at `t_i` from the values `x` of the observed path, if the allocation is `(aε, (i+1-a)ε)`
  set W : (ℕ → Fin 2 → ℝ) → ℕ → ℕ → ℝ := fun x i a ↦
    (x i 0 * ((i + 1 - a : ℕ) : ℝ) - x i 1 * a) / (a + ((i + 1 - a : ℕ) : ℝ)) with hW
  have hWm : Measurable W := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun a ↦ ?_
    have h : ∀ k : Fin 2, Measurable fun x : ℕ → Fin 2 → ℝ ↦ x i k := fun k ↦
      (measurable_pi_apply k).comp (measurable_pi_apply i)
    exact (((h 0).mul_const _).sub ((h 1).mul_const _)).div_const _
  -- the decision at `t_i`, for the values `w` of the statistic
  set dec : ℕ → (ℕ → ℕ → ℝ) → Fin 2 := fun i w ↦
    D (A i w) (i + 1 - A i w) (w i (A i w)) with hdec
  have hdecm : ∀ i, Measurable (dec i) := fun i ↦ by
    have hg : Measurable fun p : (ℕ → ℕ → ℝ) × ℕ ↦ D p.2 (i + 1 - p.2) (p.1 i p.2) :=
      measurable_from_prod_countable_left fun a ↦
        (hD a (i + 1 - a)).comp ((measurable_pi_apply a).comp (measurable_pi_apply i))
    exact hg.comp (measurable_id.prodMk (hAm i))
  have hdecc : ∀ i, 1 ≤ i → ∀ w w', (∀ j, 1 ≤ j → j ≤ i → w j (A j w) = w' j (A j w)) →
      dec i w = dec i w' := fun i hi w w' h ↦ by
    have he := hAc i w w' fun j h1 hj ↦ h j h1 hj.le
    simp only [hdec, ← he, h i hi le_rfl]
  -- the rule, from the values of the observed path at the decision times
  set F : ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 → ℝ := fun i x ↦
    if i = 0 then fun _ ↦ 1 / 2 else Pi.single (dec i (W x)) 1 with hF
  have hFm : ∀ i, Measurable (F i) := fun i ↦ by
    simp only [hF]
    split_ifs
    · exact measurable_const
    · exact (measurable_of_finite fun k : Fin 2 ↦ (Pi.single k 1 : Fin 2 → ℝ)).comp
        ((hdecm i).comp hWm)
  have hFc : ∀ i x x', (∀ j, 1 ≤ j → j ≤ i → x j = x' j) → F i x = F i x' := fun i x x' h ↦ by
    simp only [hF]
    split_ifs with hi
    · rfl
    · rw [hdecc i (by omega) (W x) (W x') fun j h1 hj ↦ by simp only [hW, h j h1 hj]]
  obtain ⟨π, rfl, hbat, hprops⟩ := exists_batched_of_rules g F hFm (fun i x ↦ by
    simp only [hF, LMLExplore.mem_simplex_iff]
    split_ifs
    · exact ⟨fun _ ↦ by norm_num, by simp⟩
    · exact ⟨fun a ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩) hFc
  have htime : ∀ i, 1 ≤ i → i ≤ π.grid.m → π.grid.time i = ((i : ℝ) + 1) / n := fun i h1 hi ↦ by
    rw [time_eq _ hi]
    rw [hgt]
    simp [show i ≠ 0 by omega]
  -- the values of the observed path at the decision times
  set X : ℝ → (Fin 2 → C(ℝ≥0, ℝ)) → ℕ → Fin 2 → ℝ := fun u y j k ↦
    y k (Real.toNNReal (π.allocFrom (π.props u y) π.grid.m (π.grid.time j) k)) with hX
  have hp0 : ∀ u y, π.props u y 0 = fun _ ↦ 1 / 2 := fun u y ↦ by
    rw [hprops u y 0 (by omega)]
    simp [hF]
  have hpi : ∀ u y i, 1 ≤ i → i < π.grid.m →
      π.props u y i = Pi.single (dec i (W (X u y))) 1 := fun u y i h1 hi ↦ by
    rw [hprops u y i hi]
    simp only [hF, show i ≠ 0 by omega, ↓reduceIte, hX]
  -- the recomputed point is the allocation
  have halloc : ∀ u y i, 1 ≤ i → i ≤ π.grid.m → A i (W (X u y)) ≤ i ∧ 1 ≤ A i (W (X u y)) ∧
      π.allocFrom (π.props u y) π.grid.m (π.grid.time i) =
        ![(A i (W (X u y)) : ℝ) / n, ((i + 1 - A i (W (X u y)) : ℕ) : ℝ) / n] := by
    intro u y i h1
    induction i, h1 using Nat.le_induction with
    | base =>
      intro hi
      refine ⟨(hA1 _).le, (hA1 _).ge, ?_⟩
      ext k
      rw [allocFrom_time_of_balanced π.grid π rfl _ hi fun j hj ↦ by
        rw [Nat.lt_one_iff.1 hj, hp0], htime 1 le_rfl hi, hA1]
      fin_cases k <;> simp <;> ring
    | succ i h1 ih =>
      intro hi
      obtain ⟨hle, hge, he⟩ := ih (by omega)
      have hstep := hAs i h1 (W (X u y))
      have hal : π.allocFrom (π.props u y) π.grid.m (π.grid.time (i + 1)) =
          π.allocFrom (π.props u y) π.grid.m (π.grid.time i) +
            (1 / n : ℝ) • Pi.single (dec i (W (X u y))) 1 := by
        rw [allocFrom_eq_of_mem_cell π _ hi (time_mono _ i.le_succ) le_rfl,
          allocFrom_of_le π _ (Nat.le_of_succ_le hi) le_rfl, htime _ (by omega) hi,
          htime i h1 (by omega), hpi u y i h1 hi]
        congr 2
        push_cast
        ring
      rw [hal, he]
      set a := A i (W (X u y)) with ha
      by_cases hd : dec i (W (X u y)) = 0
      · rw [ite_eq_left hd] at hstep
        rw [hstep, hd]
        refine ⟨by omega, by omega, ?_⟩
        rw [show i + 1 + 1 - (a + 1) = i + 1 - a by omega]
        ext k; fin_cases k <;> simp; ring
      · rw [ite_eq_right hd] at hstep
        rw [hstep, Fin.eq_one_of_ne_zero _ hd]
        refine ⟨by omega, by omega, ?_⟩
        rw [show i + 1 + 1 - (a + 0) = i + 1 - a + 1 by omega]
        ext k; fin_cases k <;> simp; ring
  -- hence the recomputed statistic is `Ū`
  have hstat : ∀ u y i, 1 ≤ i → ∀ hi : i ≤ π.grid.m,
      decisionStat π u y ⟨i, by omega⟩ = W (X u y) i (A i (W (X u y))) := by
    intro u y i h1 hi
    obtain ⟨hle, hge, he⟩ := halloc u y i h1 hi
    have hx : ∀ k, X u y i k = y k (Real.toNNReal (![(A i (W (X u y)) : ℝ) / n,
        ((i + 1 - A i (W (X u y)) : ℕ) : ℝ) / n] k)) := fun k ↦ by rw [← he]
    rw [decisionStat_eq u y hi he]
    simp only [hW]
    rw [hx 0, hx 1]
    generalize A i (W (X u y)) = a at hle hge
    generalize i + 1 - a = b
    have ha' : (0 : ℝ) < a := by exact_mod_cast hge
    have e : ∀ c : ℕ, Real.toNNReal ((c : ℝ) / n) = (c : ℝ≥0) / n := fun c ↦ by
      rw [Real.toNNReal_div' (Nat.cast_nonneg _)]; simp
    rw [statU_zero _ _ (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
      positivity)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast, e]
    field_simp
  refine ⟨π, ⟨hbat, hgm, hgt, ?_⟩, ?_⟩
  · -- the decisions are functions of the statistics
    refine ⟨fun i p ↦ dec i fun j _ ↦ if h : 1 ≤ j ∧ j ≤ i then p.2 ⟨j - 1, by omega⟩ else 0,
      fun i ↦ (hdecm i).comp (Measurable.of_eval fun j ↦ Measurable.of_eval fun _ ↦ ?_),
      fun u y ↦ ⟨hp0 u y, fun i h1 ↦ ?_⟩⟩
    · split_ifs with h
      · exact (measurable_pi_apply _).comp measurable_snd
      · exact measurable_const
    · have hi := i.isLt
      rw [hpi u y i h1 hi]
      congr 1
      refine hdecc i h1 _ _ fun j hj1 hj ↦ ?_
      simp only [hj1, hj, and_self, ↓reduceDIte]
      rw [← hstat u y j hj1 (by omega)]
      congr 1
      exact Fin.ext (by simp only; omega)
  · -- the decision at `(aε, bε)`
    intro u y i h1 a b hab
    have hi := i.isLt
    obtain ⟨hle, hge, he⟩ := halloc u y i h1 hi.le
    have hab' : π.allocFrom (π.props u y) π.grid.m (π.grid.time i) =
        ![(a : ℝ) / n, (b : ℝ) / n] := by
      rw [← hab, ← grid_time_castSucc]
      rfl
    obtain ⟨h2, h3⟩ := latticePoint_inj (by omega) (he.symm.trans hab')
    rw [hpi u y i h1 hi, show decisionStat π u y i.castSucc = _ from hstat u y i h1 hi.le]
    rw [h2] at h3
    simp only [hdec, h2, h3]

/-- [INC-P001, Lemma `lem:K2-dp`] Let `d > 0` and `n ≥ 3`, `ε = 1/n`. For every common mean `m`, the
minimum over `Π_ε` of the Bayes risk `½[r(π, (m + d, m - d)) + r(π, (m - d, m + d))]` is `B_ε(d)`,
and it is attained by the policy that pulls arm `1` at the lattice point `(iε, jε)` and the value
`u` of `Ū` iff the first term of the minimum of the recursion is at most the second one.

The proof follows the paper: the lattice path does not depend on `m` (Step 1, `latticeRun_congr`),
the change of measure to `v = 0` (Step 2, `measure_latticeStep_eq`) and the backward induction
(Step 3, `bayesRiskEps_le_latticeCost`), for each value of the randomization, which is then averaged
(`bayesRiskEps_le_risk`); the Bayes policy exists by `exists_isLatticePolicy`. -/
theorem twoArm_bayes_recursion
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (d : ℝ) (hd : 0 < d) (n : ℕ) (hn : 3 ≤ n) :
    (∀ m : ℝ,
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2))
          (_ : Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π),
          (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 =
        ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.bayesRiskEps d n)) ∧
    (∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2),
      Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π ∧
        Incognita.StochasticBandits.TwoArm.IsBayesLatticePolicy d n π) ∧
    ∀ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2),
      Incognita.StochasticBandits.TwoArm.IsLatticePolicy n π →
        Incognita.StochasticBandits.TwoArm.IsBayesLatticePolicy d n π → ∀ m : ℝ,
          (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 =
            ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.bayesRiskEps d n) := by
  have hex : ∃ π : DiscretePolicy (Fin 2), IsLatticePolicy n π ∧ IsBayesLatticePolicy d n π := by
    obtain ⟨π, hπ, hdec⟩ := exists_isLatticePolicy (n := n) (by omega)
      (fun a b w ↦ if bayesStep1 d n a b w ≤ bayesStep2 d n a b w then 0 else 1) fun a b ↦
        Measurable.ite (measurableSet_le (continuous_bayesStep1 hd.le n a b).measurable
          (continuous_bayesStep2 hd.le n a b).measurable) measurable_const measurable_const
    refine ⟨π, hπ, fun u y i h1 a b hab ↦ ?_⟩
    rw [hdec u y i h1 a b hab]
    split_ifs with h
    · simp [h]
    · simp [h, Pi.single_left_inj one_ne_zero]
  refine ⟨fun m ↦ le_antisymm ?_ (le_iInf₂ fun π hπ ↦
    (bayesRiskEps_le_risk hP hπ (by omega) m hd.le).1), hex, fun π hπ hB m ↦
      (bayesRiskEps_le_risk hP hπ (by omega) m hd.le).2 hB⟩
  obtain ⟨π, hπ, hB⟩ := hex
  exact iInf₂_le_of_le π hπ ((bayesRiskEps_le_risk hP hπ (by omega) m hd.le).2 hB).le

end Incognita.P001
