/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.BatchedBandits.StructuredClass

/-! # The learner FEML (forced exploration, maximum likelihood)

The learner `FEML(w, ε)` of [INC-P012, Definition `def:feml`, Algorithm 1] for a finite class `Θ`
of instances, as a deterministic LML algorithm on a grid `g`: it plays round robin in the first
batch; at a later round it pulls the first arm whose count is below `(1 + ε) w_b lev(t)`, if there
is one (a forced pull), and otherwise the optimal arm of the maximum-likelihood instance of the
last batch end.

**Rounds are numbered from `0`** (LML, [INC-P006]): the paper's round `t` is the round `n = t - 1`,
whose policy sees the history `h` of the rounds `0, …, n - 1`. The paper's `N_b(t - 1)` is
`pullCount' n h b`, the batch `b(t)` of the paper's round `t` is `g.batchOf (t - 1)`, and the
rewards up to `t_ℓ` are those of the rounds `< t ℓ`.

**Orders.** "`Θ` finite and ordered" is an enumeration `eΘ : Fin M ≃ Θ`, and the order of the arms
an enumeration `e : Fin K ≃ α`; "the first element that maximises" is `firstArgmax`.

## Main definitions

* `Grid.explorationLevel g t`: the exploration level `lev(t)` [Definition `def:mle`], at the
  paper's round `t`.
* `FEML.armDensity Θ θ b`: the density `f_{θ,b}` of `θ_b` with respect to `∑_{θ' ∈ Θ} θ'_b`.
* `FEML.likelihood Θ θ h r`: the likelihood of `θ` on the rounds `< r` of the history `h`.
* `FEML.mle eΘ h r`: the first instance of `Θ` that maximises the likelihood.
* `FEML.IsUnderexplored w ε g n h b`: the condition `N_b(t - 1) < (1 + ε) w_b lev(t)`.
* `FEML.next`, `feml`: the arm pulled at a round, and the learner `FEML(w, ε)`.

## Main statements

* `FEML.measurable_next`: the arm pulled is a measurable function of the history.
* `FEML.next_of_lt`, `FEML.next_of_exists`, `FEML.next_of_forall_not`: the three cases of the rule.
* `FEML.likelihood_le_mle`: `FEML.mle` maximises the likelihood.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped NNReal

namespace Incognita.BatchedBandits

variable {K : ℕ}

/-- The **exploration level** `lev(t) = max_{t_1 < u ≤ t} (log u)² / log t_{b(u) - 1}` at the
paper's round `t > t_1` [INC-P012, Definition `def:mle`]. The batch `b(u)` of the paper's round `u`
is `g.batchOf (u - 1)`. The supremum is that of a finite family of reals, a maximum when
`t_1 < t`; for `t ≤ t_1`, where the paper does not define it, the value is `0`. -/
noncomputable def Grid.explorationLevel (g : Grid K) (t : ℕ) : ℝ :=
  ⨆ u : Finset.Ioc (g.t 1) t, Real.log (u : ℕ) ^ 2 / Real.log (g.t (g.batchOf ((u : ℕ) - 1) - 1))

/-- **Known case**: in the first batch the exploration level is `0`. -/
lemma Grid.explorationLevel_of_le (g : Grid K) {t : ℕ} (ht : t ≤ g.t 1) :
    g.explorationLevel t = 0 := by
  have : IsEmpty (Finset.Ioc (g.t 1) t) := by
    rw [Finset.Ioc_eq_empty_of_le ht]
    exact Finset.isEmpty_coe_sort.2 rfl
  exact Real.iSup_of_isEmpty _

namespace FEML

variable {α : Type*} [MeasurableSpace α] {n M : ℕ}

/-- The density `f_{θ,b}` of `θ_b` with respect to the measure `∑_{θ' ∈ Θ} θ'_b`, the sum of the
laws of the arm `b` over the class [INC-P012, Definition `def:mle`]: Mathlib's Radon–Nikodym
derivative, as a real number (it is finite almost everywhere). -/
noncomputable def armDensity (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) (b : α) (y : ℝ) : ℝ :=
  ((θ b).rnDeriv (Measure.sum fun θ' : Θ ↦ (θ' : Kernel α ℝ) b) y).toReal

/-- **Known case**: in a class with one instance the density is `1` almost everywhere. -/
lemma armDensity_singleton (θ : Kernel α ℝ) [IsMarkovKernel θ] (b : α) :
    ∀ᵐ y ∂(θ b), armDensity {θ} θ b y = 1 := by
  have h : (Measure.sum fun θ' : ({θ} : Set (Kernel α ℝ)) ↦ (θ' : Kernel α ℝ) b) = θ b := by
    rw [Measure.sum_fintype, Fintype.sum_unique]
    rfl
  filter_upwards [Measure.rnDeriv_self (θ b)] with y hy
  rw [armDensity, h, hy, ENNReal.toReal_one]

/-- The **likelihood** `Lik_r(θ) = ∏_{u ≤ r} f_{θ,A_u}(Y_u)` of the instance `θ` at the cutoff `r`
(a batch end) [INC-P012, Definition `def:mle`]: the product over the rounds `i < r` of the history
`h` (the paper's rounds `1, …, r`). -/
noncomputable def likelihood (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) (h : Hist Unit α ℝ n)
    (r : ℕ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r), armDensity Θ θ (h i).action (h i).feedback

/-- **Known case**: with no observation the likelihood is `1`. -/
lemma likelihood_zero (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) (h : Hist Unit α ℝ n) :
    likelihood Θ θ h 0 = 1 := by
  simp [likelihood]

/-- The **maximum-likelihood instance** at the cutoff `r` [INC-P012, Definition `def:mle`]: the
first element of `Θ`, in the order of the enumeration `eΘ`, that maximises the likelihood. The
paper's `θ̂_ℓ` is the value at `r = t_ℓ`. -/
noncomputable def mle {Θ : Set (Kernel α ℝ)} [Nonempty Θ] (eΘ : Fin M ≃ Θ) (h : Hist Unit α ℝ n)
    (r : ℕ) : Θ :=
  firstArgmax eΘ fun θ ↦ likelihood Θ θ h r

/-- The maximum-likelihood instance maximises the likelihood over `Θ`. -/
lemma likelihood_le_mle {Θ : Set (Kernel α ℝ)} [Nonempty Θ] (eΘ : Fin M ≃ Θ)
    (h : Hist Unit α ℝ n) (r : ℕ) {θ : Kernel α ℝ} (hθ : θ ∈ Θ) :
    likelihood Θ θ h r ≤ likelihood Θ (mle eΘ h r) h r :=
  firstArgmax_spec eΘ (fun θ : Θ ↦ likelihood Θ θ h r) ⟨θ, hθ⟩

variable [DecidableEq α]

/-- The arm `b` is **below its exploration target** at the round `n` (the paper's round
`t = n + 1`) after the history `h`: `N_b(t - 1) < (1 + ε) w_b lev(t)`
[INC-P012, Definition `def:feml`]. -/
def IsUnderexplored (w : α → ℝ≥0) (ε : ℝ) (g : Grid K) (n : ℕ) (h : Hist Unit α ℝ n) (b : α) :
    Prop :=
  (pullCount' n h b : ℝ) < (1 + ε) * w b * g.explorationLevel (n + 1)

omit [MeasurableSpace α] in
/-- **Exclusion**: under the zero allocation no arm is ever below its target, so FEML never makes a
forced pull. -/
lemma not_isUnderexplored_zero (ε : ℝ) (g : Grid K) (h : Hist Unit α ℝ n) (b : α) :
    ¬ IsUnderexplored 0 ε g n h b := by
  simp [IsUnderexplored]

variable [Fintype α] [Nonempty α] {Θ : Set (Kernel α ℝ)} [Nonempty Θ]

open Classical in
/-- The arm pulled by `FEML(w, ε)` on the grid `g` at the round `n` (the paper's `t = n + 1`), from
the history `h` of the rounds `0, …, n - 1` [INC-P012, Definition `def:feml`, Algorithm 1]:
* batch 1 (`n < t 1`): the arm of rank `(n mod K) + 1` (`roundRobinArm e n`);
* batch `ℓ + 1`, `ℓ = g.batchOf n - 1 ≥ 1`: the first arm `b` with
  `N_b(t - 1) < (1 + ε) w_b lev(t)` if there is one (a **forced** pull), and otherwise the optimal
  arm `a⋆(θ̂_ℓ)` of the maximum-likelihood instance at `t_ℓ` (an **exploitation** pull).
The first arm satisfying a condition is the first maximiser of its indicator. -/
noncomputable def next (eΘ : Fin M ≃ Θ) (e : Fin K ≃ α) (w : α → ℝ≥0) (ε : ℝ) (g : Grid K) (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if n < g.t 1 then roundRobinArm e n
  else if ∃ b, IsUnderexplored w ε g n h b then
    firstArgmax e fun b ↦ if IsUnderexplored w ε g n h b then 1 else 0
  else bestArm (mle eΘ h (g.t (g.batchOf n - 1)) : Kernel α ℝ)

variable (eΘ : Fin M ≃ Θ) (e : Fin K ≃ α) (w : α → ℝ≥0) (ε : ℝ) (g : Grid K)

/-- **Known case**: in the first batch FEML plays round robin. -/
lemma next_of_lt (hn : n < g.t 1) (h : Hist Unit α ℝ n) :
    next eΘ e w ε g n h = roundRobinArm e n := by
  simp [next, hn]

/-- **Known case** (forced pull): after the first batch, if some arm is below its target, FEML
pulls an arm below its target, and every arm before it in the order `e` is at its target. -/
lemma next_of_exists (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hb : ∃ b, IsUnderexplored w ε g n h b) :
    IsUnderexplored w ε g n h (next eΘ e w ε g n h) ∧
      ∀ j < e.symm (next eΘ e w ε g n h), ¬ IsUnderexplored w ε g n h (e j) := by
  classical
  obtain ⟨b, hb'⟩ := hb
  have hnext : next eΘ e w ε g n h =
      firstArgmax e fun b ↦ if IsUnderexplored w ε g n h b then (1 : ℝ) else 0 := by
    simp only [next, not_lt.mpr hn, ite_false, show ∃ b, IsUnderexplored w ε g n h b from ⟨b, hb'⟩,
      ite_true]
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hnext.symm
  have hU : IsUnderexplored w ε g n h (next eΘ e w ε g n h) := by
    by_contra hne
    have := h1 (e.symm b)
    simp only [Equiv.apply_symm_apply, hb', hne, ite_true, ite_false] at this
    linarith
  refine ⟨hU, fun j hj hne ↦ ?_⟩
  have := h2 j hj
  simp [hU, hne] at this

/-- **Known case** (exploitation pull): after the first batch, if every arm is at its target, FEML
pulls the optimal arm of the maximum-likelihood instance of the last batch end. -/
lemma next_of_forall_not (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hb : ∀ b, ¬ IsUnderexplored w ε g n h b) :
    next eΘ e w ε g n h = bestArm (mle eΘ h (g.t (g.batchOf n - 1)) : Kernel α ℝ) := by
  simp [next, not_lt.mpr hn, hb]

/-! ### Measurability -/

variable [MeasurableSingletonClass α]

omit [DecidableEq α] [Fintype α] [Nonempty α] [Nonempty Θ] [MeasurableSingletonClass α] in
lemma measurable_armDensity (θ : Kernel α ℝ) (b : α) : Measurable (armDensity Θ θ b) := by
  unfold armDensity
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [DecidableEq α] [Fintype α] [Nonempty α] [Nonempty Θ] in
lemma measurable_likelihood [Countable α] (θ : Kernel α ℝ) (r : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ likelihood Θ θ h r := by
  unfold likelihood
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  exact (measurable_from_prod_countable_right (f := fun p : α × ℝ ↦ armDensity Θ θ p.1 p.2)
    fun b ↦ measurable_armDensity θ b).comp
      ((Round.measurable_action.comp (measurable_pi_apply i)).prodMk
        (Round.measurable_feedback.comp (measurable_pi_apply i)))

omit [DecidableEq α] in
lemma measurable_bestArm_mle (r : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ bestArm (mle eΘ h r : Kernel α ℝ) := by
  let _ : MeasurableSpace Θ := ⊤
  have : Countable Θ := eΘ.symm.injective.countable
  exact (measurable_from_top (f := fun θ : Θ ↦ bestArm (θ : Kernel α ℝ))).comp
    (measurable_firstArgmax eΘ fun θ ↦ measurable_likelihood (θ : Kernel α ℝ) r)

omit [Fintype α] [Nonempty α] in
lemma measurableSet_isUnderexplored (n : ℕ) (b : α) :
    MeasurableSet {h : Hist Unit α ℝ n | IsUnderexplored w ε g n h b} :=
  measurableSet_lt (measurable_from_nat.comp (measurable_pullCount' n b)) measurable_const

/-- The arm pulled by FEML is a measurable function of the history. -/
lemma measurable_next (n : ℕ) : Measurable (next eΘ e w ε g n) := by
  classical
  unfold next
  refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite ?_ ?_
    (measurable_bestArm_mle eΘ _))
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b ↦ measurableSet_isUnderexplored w ε g n b
  · exact measurable_firstArgmax e fun b ↦
      Measurable.ite (measurableSet_isUnderexplored w ε g n b) measurable_const measurable_const

end FEML

/-- The learner **`FEML(w, ε)`** on the grid `g` [INC-P012, Definition `def:feml`]: the
deterministic LML algorithm whose action at the round `n` is `FEML.next eΘ e w ε g n h` for the
history `h` of the rounds `0, …, n - 1`. Its parameters are the finite class `Θ` with its order
`eΘ`, the order `e` of the arms, an allocation `w` and a margin `ε`; the paper takes `w` covering
and `ε > 0` (hypotheses of the statements). The paper's learner for imposed grids is the family
`g ↦ feml eΘ e w ε g`; it has no parameter `x`. -/
noncomputable def feml {α : Type*} [MeasurableSpace α] [DecidableEq α] [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} [Nonempty Θ] {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin K ≃ α) (w : α → ℝ≥0) (ε : ℝ) (g : Grid K) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ FEML.next eΘ e w ε g n x.1)
    fun n ↦ (FEML.measurable_next eΘ e w ε g n).comp measurable_fst

end Incognita.BatchedBandits
