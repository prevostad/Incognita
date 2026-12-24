/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.BatchedBandits.HY.KInf
public import Incognita.BatchedBandits.HY.InfoModel
public import Incognita.BatchedBandits.KInf.Dual
public import LMLExplore.SequentialLearning.EmpiricalLaw

/-! # The best sampled arm and the empirical divergence at a batch end

Two statistics of a history at a cutoff `r` (a batch end), shared by the learners `TwoAhead` and
`Prepare` of [INC-P014, Definitions `def:algo` and `def:prepare`]. The count `N_c(t_ℓ)` and the
empirical mean of `c` at `t_ℓ` are P000's `HY.count h r c` and `HY.pseudoMean 0 h r c`.

## Main definitions

* `bestSampled e h r U`: the arm with the largest empirical mean among the arms with at least `U`
  pulls, or among all the arms if there is none; the first one, in the order `e`, in case of ties.
* `empKinf h r c μ`: the divergence `𝒦_inf(ν̂_c, μ)` of the empirical law of `c`, with the value
  `+∞` for `μ ≥ 1`.

## Main statements

* `bestSampled_spec`, `bestSampled_of_forall_lt`: the two cases of `bestSampled`.
* `empKinf_eq_dInf`: for rewards in `[0, 1]`, `empKinf` is LMLExplore's `dInf` over the laws on
  `[0, 1]`, at LMLExplore's empirical law of the rewards of `c`.
* `measurable_bestSampled`, `measurable_empKinf`, `bestSampled_congr`, `empKinf_congr`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.BatchedBandits

variable {α : Type*} [DecidableEq α] {K n : ℕ}

/-! ### The best sampled arm -/

section BestSampled

variable [Nonempty α]

open Classical in
/-- The **best sampled arm** at the cutoff `r`, for a net size `U` [INC-P014, Definition `def:algo`,
(a), and Definition `def:prepare`, (a)]: the arm with the largest empirical mean among the arms with
at least `U` pulls in the rounds `< r`, or among all the arms if there is none; in case of ties, the
first one in the order `e`. When some arm has `U` pulls, the other arms get a score below all the
empirical means, so that they are never chosen (`bestSampled_spec`). P012's `BSP.leader` is the case
of the threshold `⌈U_ℓ / 2⌉` at the cutoff `t_ℓ` (`Incognita.P014.leader_eq_bestSampled`). -/
noncomputable def bestSampled (e : Fin K ≃ α) (h : Hist Unit α ℝ n) (r U : ℕ) : α :=
  if ∃ c, U ≤ HY.count h r c then
    firstArgmax e fun c ↦ if U ≤ HY.count h r c
      then HY.pseudoMean 0 h r c else (⨅ b, HY.pseudoMean 0 h r b) - 1
  else firstArgmax e (HY.pseudoMean 0 h r)

/-- If some arm has at least `U` pulls, the best sampled arm has at least `U` pulls, it maximises
the empirical mean over the arms with at least `U` pulls, and every such arm before it in the order
`e` has a smaller empirical mean. -/
lemma bestSampled_spec [Finite α] (e : Fin K ≃ α) (h : Hist Unit α ℝ n) (r U : ℕ)
    (hW : ∃ c, U ≤ HY.count h r c) :
    U ≤ HY.count h r (bestSampled e h r U) ∧
      (∀ c, U ≤ HY.count h r c →
        HY.pseudoMean 0 h r c ≤ HY.pseudoMean 0 h r (bestSampled e h r U)) ∧
      ∀ j < e.symm (bestSampled e h r U), U ≤ HY.count h r (e j) →
        HY.pseudoMean 0 h r (e j) < HY.pseudoMean 0 h r (bestSampled e h r U) := by
  classical
  have hdef := (ite_eq_left hW).symm.trans (show _ = bestSampled e h r U from rfl)
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hdef
  have hinf (c : α) : (⨅ b, HY.pseudoMean 0 h r b) ≤ HY.pseudoMean 0 h r c :=
    ciInf_le (Set.finite_range _).bddBelow c
  have hL : U ≤ HY.count h r (bestSampled e h r U) := by
    by_contra hne
    obtain ⟨c, hc⟩ := hW
    have := h1 (e.symm c)
    simp only [Equiv.apply_symm_apply, hc, hne, ite_true, ite_false] at this
    linarith [hinf c]
  refine ⟨hL, fun c hc ↦ ?_, fun j hj hjW ↦ ?_⟩
  · simpa [hc, hL] using h1 (e.symm c)
  · simpa [hjW, hL] using h2 j hj

/-- If no arm has `U` pulls, the best sampled arm is the first maximiser of the empirical means. -/
lemma bestSampled_of_forall_lt (e : Fin K ≃ α) (h : Hist Unit α ℝ n) (r U : ℕ)
    (hW : ∀ c, HY.count h r c < U) :
    bestSampled e h r U = firstArgmax e (HY.pseudoMean 0 h r) := by
  simp [bestSampled, hW]

/-- `bestSampled` at the cutoff `r` reads only the actions and the rewards of the rounds `< r`. -/
lemma bestSampled_congr (e : Fin K ≃ α) {h h' : Hist Unit α ℝ n} {r : ℕ}
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < r → (h i).feedback = (h' i).feedback) (U : ℕ) :
    bestSampled e h r U = bestSampled e h' r U := by
  have h1 : HY.count h r = HY.count h' r := funext fun c ↦ HY.count_congr ha r c
  have h2 : HY.pseudoMean 0 h r = HY.pseudoMean 0 h' r :=
    funext fun c ↦ HY.pseudoMean_congr ha hy le_rfl 0 c
  unfold bestSampled
  rw [h1, h2]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

lemma measurable_bestSampled [Finite α] (e : Fin K ≃ α) (r U : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ bestSampled e h r U := by
  have hS (c : α) : MeasurableSet {h : Hist Unit α ℝ n | U ≤ HY.count h r c} :=
    measurableSet_le measurable_const (HY.measurable_count r c)
  unfold bestSampled
  refine Measurable.ite ?_ ?_ (measurable_firstArgmax e fun c ↦ HY.measurable_pseudoMean 0 r c)
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion hS
  · exact measurable_firstArgmax e fun c ↦ Measurable.ite (hS c) (HY.measurable_pseudoMean 0 r c)
      ((Measurable.iInf fun b ↦ HY.measurable_pseudoMean 0 r b).sub_const 1)

end BestSampled

/-! ### The empirical divergence -/

/-- The **empirical divergence** `𝒦_inf(ν̂_c, μ)` [INC-P014, Definitions `def:kinf` and `def:algo`]:
`ν̂_c` is the empirical law of the rewards of the arm `c` in the rounds `< r` of the history. It is
written with the dual formula (P000's `HY.pseudoKinf` without pseudo-count) for `μ < 1`, which makes
it a measurable function of the history and of `μ`, and it is `+∞` for `μ ≥ 1`, since no law on
`[0, 1]` has a mean larger than `1`. For rewards in `[0, 1]` and `μ ≥ 0` it is the paper's infimum
(`empKinf_eq_dInf`). At `μ = 1` it differs from `HY.pseudoKinf`, whose value is `0` if the empirical
mean is `1`. The closest notion is P004's `Incognita.StochasticBandits.imedKinf`, which has no
cutoff: for rewards at most `1` it is `empKinf` at the cutoff `n`, for every level
(`Incognita.P014.empKinf_eq_imedKinf`). -/
noncomputable def empKinf (h : Hist Unit α ℝ n) (r : ℕ) (c : α) (μ : ℝ) : ℝ≥0∞ :=
  if μ < 1 then HY.pseudoKinf 0 h r c μ else ⊤

/-- **Known case**: the divergence is `+∞` for a level `μ ≥ 1`. -/
lemma empKinf_of_one_le (h : Hist Unit α ℝ n) (r : ℕ) (c : α) {μ : ℝ} (hμ : 1 ≤ μ) :
    empKinf h r c μ = ⊤ := by
  simp [empKinf, not_lt.mpr hμ]

/-- **Known case** (link with the paper's definition): for rewards in `[0, 1]`, a level `μ ≥ 0` and
an arm pulled in the rounds `< r`, `empKinf` is the infimum `LMLExplore.Bandits.dInf unitLaws` at
LMLExplore's empirical law of the rewards of `c` in the rounds `< r`. -/
lemma empKinf_eq_dInf {h : Hist Unit α ℝ n} (hy : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1) {r : ℕ}
    {c : α} (hc : 1 ≤ HY.count h r c) {μ : ℝ} (hμ0 : 0 ≤ μ) :
    empKinf h r c μ = LMLExplore.Bandits.dInf unitLaws
      (LMLExplore.empiricalLaw {i : Fin n | (i : ℕ) < r} (fun i ↦ (h i).action)
        (fun i ↦ (h i).feedback) c) μ := by
  set u : Finset (Fin n) := {i : Fin n | (i : ℕ) < r}
  have hcard : #{i ∈ u | (h i).action = c} = HY.count h r c := by
    simp [u, HY.count, Finset.filter_filter]
  have hne : #{i ∈ u | (h i).action = c} ≠ 0 := by omega
  have hsum (f : ℝ → ℝ) : ∑ i ∈ u with (h i).action = c, f (h i).feedback =
      ∑ i, HY.ind h r c i * f (h i).feedback := by
    simp [u, HY.ind, Finset.filter_filter, Finset.sum_filter]
  have hP : LMLExplore.empiricalLaw u (fun i ↦ (h i).action) (fun i ↦ (h i).feedback) c ∈
      unitLaws := by
    refine ⟨LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero hne, ?_⟩
    rw [ae_iff, LMLExplore.empiricalLaw_apply hne (s := {x | ¬ x ∈ Set.Icc (0 : ℝ) 1})
      measurableSet_Icc.compl]
    simp only [hy _, not_true_eq_false, and_false, Set.mem_ofPred_eq, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  rcases le_or_gt 1 μ with hμ | hμ
  · rw [empKinf_of_one_le h r c hμ, dInf_unitLaws_eq_top_of_one_le _ hμ]
  rw [empKinf, ite_eq_left hμ, HY.pseudoKinf_eq_iSup_real hμ hμ0 fun i ↦ (hy i).2,
    dInf_unitLaws_eq_iSup_dual hP hμ]
  refine iSup_congr fun q ↦ ?_
  have hF : HY.pseudoLogMean 0 h r c q μ = ∫ x, Real.log (1 - q * (x - μ))
      ∂(LMLExplore.empiricalLaw u (fun i ↦ (h i).action) (fun i ↦ (h i).feedback) c) := by
    rw [LMLExplore.integral_empiricalLaw hne (Measurable.stronglyMeasurable (by fun_prop)),
      hsum fun x ↦ Real.log (1 - q * (x - μ)), hcard, HY.pseudoLogMean, zero_mul, add_zero,
      add_zero, smul_eq_mul, div_eq_inv_mul]
  by_cases hq : 0 ≤ q ∧ q * (1 - μ) < 1
  · simp [hq, hF]
  · simp [hq]

/-- `empKinf` at the cutoff `r` reads only the actions and the rewards of the rounds `< r`. -/
lemma empKinf_congr {h h' : Hist Unit α ℝ n} {r : ℕ} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < r → (h i).feedback = (h' i).feedback) (c : α) (μ : ℝ) :
    empKinf h r c μ = empKinf h' r c μ := by
  simp only [empKinf, HY.pseudoKinf_congr ha hy le_rfl]

lemma measurable_empKinf [MeasurableSpace α] [MeasurableSingletonClass α] (r : ℕ) (c : α)
    {μ : Hist Unit α ℝ n → ℝ} (hμ : Measurable μ) :
    Measurable fun h ↦ empKinf h r c (μ h) :=
  Measurable.ite (measurableSet_lt hμ measurable_const) (HY.measurable_pseudoKinf 0 r c hμ)
    measurable_const

end Incognita.BatchedBandits
