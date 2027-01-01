/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.SecondOrderIndices
public import LMLExplore.Bandits.KLUCB

/-! # Index policies with the optimal first-order constant

The indices of three published policies whose number of pulls of a sub-optimal arm is asymptotically
`log T / 𝒦_inf`, in three models [INC-P019, Corollary `cor:families`]:

* KL-UCB for a one-parameter exponential family [CGMMS13, Algorithm 2 and Theorem 1];
* the policy of [CHK18, (13)] for Gaussian laws with unknown means and variances;
* KL_inf-UCB of [AJK21, Algorithm 1] for laws with a bounded moment of order `1 + ε`.

A learner that follows one of them, with any tie rule, is an `IsIndexPolicy` for the index
(`SecondOrderIndices.lean`). IMED [HT15], for bounded rewards, is `IsIMED` (`IMED.lean`).

Conventions: at the Lean round `n` (rounds from `0`) the policy sees the history `h` of `n` rounds.
So `n` is the number of rounds played, `N_a = pullCount' n h a`, and the empirical mean is
`empMean' n h a`. An arm that must be pulled first has the index `⊤`.

## Main definitions

* `kinfIndex F g n h a`: `sup {μ : N_a 𝒦_F(P̂_a, μ) ≤ g(n, N_a)}`, for a class `F` and a level `g`.
* `expFamilyIndex ρ ℓ n h a`: the upper confidence level of the exponential family of `ρ` at the
  empirical mean, for the budget `ℓ(n) / N_a`.
* `chkIndex n h a`: `X̄_a + S_a √(n^{2 / (N_a - 2)} - 1)`, and `⊤` if `N_a < 3`.

## Main statements (checks, AGENTS.md §6.4)

* `klucbKurtIndex_eq_kinfIndex` (known case: P005's index is `kinfIndex` for the class `𝓗_κ`);
  `kinfIndex_eq_top_iff`.
* `klucbFamIndex_eq_expFamilyIndex` (known case: the index of LMLExplore's `klucbFam`);
  `expFamilyIndex_gaussianReal` (known case: for a Gaussian family of variance `1`, the Gaussian
  index `gaussianIndex`); `anytimeLevel_neg_three` (the level `log t + 3 log log t` of [CGMMS13]).
* `variance_empiricalLaw_hist` (known case: the variance in `chkIndex` is the mean of the squared
  deviations); `chkIndex_eq_top_iff`.
* `measurable_expFamilyIndex`, `measurable_chkIndex`: so `isIndexPolicy_indexAlgorithm` gives a
  learner that follows the index.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*} [DecidableEq α]

/-! ### The index of KL_inf-UCB for a class of laws -/

/-- The **index of KL_inf-UCB** [AJK21, Algorithm 1] for the class of laws `F` and the level `g`, at
the round `n`, after the history `h`: `⊤` if the arm `a` has not been pulled, and otherwise
`sup {μ ∈ ℝ : N_a 𝒦_F(P̂_a, μ) ≤ g(n, N_a)}` in `EReal` (`sup ∅ = ⊥`). Here
`N_a = pullCount' n h a`, `P̂_a` is LMLExplore's `empiricalLaw` of the rewards of `a` in `h`, and
`𝒦_F = dInf F`. The product is computed in `ℝ≥0∞` and compared with `ofReal g`. This is P005's
`klucbKurtIndex` for a general class.

[AJK21] defines `𝒦_F(P, μ)` with the laws of mean at least `μ`, and `dInf` with those of mean larger
than `μ`. The supremum is the same if the infimum of [AJK21] is attained, as for the laws with a
bounded moment of order `1 + ε`: both are the largest mean of a law `Q ∈ F` with
`N_a KL(P̂_a, Q) ≤ g(n, N_a)`, which is the form (5) of the index in [AJK21]. -/
noncomputable def kinfIndex (F : Set (Measure ℝ)) (g : ℕ → ℕ → ℝ) (n : ℕ) (h : Hist Unit α ℝ n)
    (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else
    sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (pullCount' n h a : ℝ≥0∞) *
      LMLExplore.Bandits.dInf F
        (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ ≤
      ENNReal.ofReal (g n (pullCount' n h a))})

/-- **Known case**: the index of `KL-UCB-Kurt` [INC-P005, (`eq:index`)] is the index of KL_inf-UCB
for the laws with kurtosis at most `κ`. -/
lemma klucbKurtIndex_eq_kinfIndex (κ : ℝ) :
    klucbKurtIndex (α := α) κ = kinfIndex (kurtosisLaws κ) klucbKurtThreshold := rfl

/-- If the means of the laws of `F` are at most `M`, so is the index of a pulled arm. -/
lemma kinfIndex_le {F : Set (Measure ℝ)} {M : ℝ} (hF : ∀ Q ∈ F, Q[id] ≤ M) {g : ℕ → ℕ → ℝ}
    {n : ℕ} {h : Hist Unit α ℝ n} {a : α} (ha : pullCount' n h a ≠ 0) :
    kinfIndex F g n h a ≤ M := by
  simp only [kinfIndex, ha, ↓reduceIte, sSup_le_iff, Set.forall_mem_image, Set.mem_ofPred_eq,
    EReal.coe_le_coe_iff]
  intro μ hμ
  by_contra! hlt
  have htop : LMLExplore.Bandits.dInf F (LMLExplore.empiricalLaw Finset.univ
      (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ = ∞ :=
    top_le_iff.1 (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ hm ↦
      absurd (hm.trans_le (hF Q hQ)) (not_lt.2 hlt.le))
  rw [htop, ENNReal.mul_top (by exact_mod_cast ha), top_le_iff] at hμ
  exact ENNReal.ofReal_ne_top hμ

/-- If the means of the laws of `F` are bounded above, an arm has the index `⊤` if and only if it
has not been pulled: every arm is pulled once first. -/
lemma kinfIndex_eq_top_iff {F : Set (Measure ℝ)} {M : ℝ} (hF : ∀ Q ∈ F, Q[id] ≤ M)
    {g : ℕ → ℕ → ℝ} {n : ℕ} {h : Hist Unit α ℝ n} {a : α} :
    kinfIndex F g n h a = ⊤ ↔ pullCount' n h a = 0 := by
  refine ⟨fun H ↦ ?_, fun H ↦ by simp [kinfIndex, H]⟩
  by_contra ha
  exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (kinfIndex_le hF ha) H

/-! ### The index of KL-UCB for an exponential family, with a general level -/

/-- The **index of KL-UCB for the exponential family of `ρ`** with the level `ℓ`
[CGMMS13, Algorithm 2 and (12)], at the round `n`, after the history `h`: `⊤` if the arm `a` has not
been pulled, and otherwise LMLExplore's upper confidence level `U(μ̂_a, ℓ(n) / N_a)` of the family:
the supremum of `μ̂_a` and of the means `q ≥ μ̂_a` of the family with `d(μ̂_a, q) ≤ ℓ(n) / N_a`. The
divergence `d` is extended to the empirical means that are not means of the family
(`Measure.expFamilyRate`), as for a Bernoulli arm whose rewards are all `0`.

LMLExplore's `klucbFamIndex` is the case `ℓ(n) = log (1 + (n + 1) log² (n + 1))`
(`klucbFamIndex_eq_expFamilyIndex`); [CGMMS13] uses `log t + 3 log log t`
(`anytimeLevel_neg_three`). -/
noncomputable def expFamilyIndex (ρ : Measure ℝ) (ℓ : ℕ → ℝ) (n : ℕ) (h : Hist Unit α ℝ n)
    (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else
    ρ.expFamilyUpper id (empMean' n h a) (ENNReal.ofReal (ℓ n / pullCount' n h a))

/-- **Known case**: with the level `log (1 + (n + 1) log² (n + 1))`, it is the index of LMLExplore's
KL-UCB for the family of `ρ` on every arm. -/
lemma klucbFamIndex_eq_expFamilyIndex (ρ : Measure ℝ) :
    LMLExplore.Bandits.klucbFamIndex (α := α) (fun _ ↦ ρ) =
      expFamilyIndex ρ fun n ↦ Real.log (1 + (n + 1) * Real.log (n + 1) ^ 2) := by
  ext n h a
  rw [LMLExplore.Bandits.klucbFamIndex_def, expFamilyIndex]

/-- **Known case**: for the Gaussian laws of variance `1` and a nonnegative level, it is the
Gaussian index `μ̂_a + √(2 ℓ(n) / N_a)`. -/
lemma expFamilyIndex_gaussianReal (m : ℝ) {ℓ : ℕ → ℝ} (hℓ : ∀ n, 0 ≤ ℓ n) :
    expFamilyIndex (α := α) (gaussianReal m 1) ℓ = gaussianIndex fun n _ ↦ ℓ n := by
  ext n h a
  by_cases h0 : pullCount' n h a = 0
  · simp [expFamilyIndex, gaussianIndex, h0]
  · simp only [expFamilyIndex, gaussianIndex, h0, ↓reduceIte]
    rw [LMLExplore.expFamilyUpper_ofReal_gaussianReal m one_ne_zero _
      (div_nonneg (hℓ n) (Nat.cast_nonneg _))]
    congr 3
    rw [NNReal.coe_one, mul_one, mul_div_assoc]

/-- **Known case**: for `t ≥ 3`, the anytime level of P009 with `β = -3` and `κ = ℓ_min = 0` is the
level `f(t) = log t + 3 log log t` of [CGMMS13, Theorem 1]; for `t < 3` it is `f(3)`, as there. -/
lemma anytimeLevel_neg_three {t : ℕ} (ht : 3 ≤ t) :
    anytimeLevel (-3) 0 0 t = Real.log t + 3 * Real.log (Real.log t) := by
  have h3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_three.le.trans h3
  rw [anytimeLevel_of_three_le ht, max_eq_right]
  · ring
  · linarith [Real.log_nonneg h1]

@[fun_prop]
lemma measurable_expFamilyIndex [MeasurableSpace α] [MeasurableSingletonClass α] (ρ : Measure ℝ)
    (ℓ : ℕ → ℝ) (n : ℕ) : Measurable (expFamilyIndex (α := α) ρ ℓ n) := by
  refine Measurable.of_eval fun a ↦ ?_
  simp_rw [expFamilyIndex]
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact (measurableSet_singleton 0).preimage (measurable_pullCount' n a)

/-! ### The index for Gaussian laws with unknown means and variances -/

/-- The **index of Cowan, Honda and Katehakis** for Gaussian laws with unknown means and variances
[CHK18, (13)], at the round `n`, after the history `h`: `⊤` if the arm `a` has been pulled at most
twice, and otherwise `X̄_a + S_a √(n^{2 / (N_a - 2)} - 1)`, where `X̄_a` is the empirical mean and
`S_a² = (1 / N_a) ∑ (X - X̄_a)²` the variance of the empirical law of the rewards of `a`
(`variance_empiricalLaw_hist`). The value `⊤` makes the policy pull every arm three times first, in
an order given by the tie rule: these are the first `3 K` rounds of the policy. -/
noncomputable def chkIndex (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a < 3 then ⊤ else
    ((empMean' n h a +
      √Var[id; LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action)
        (fun s ↦ (h s).feedback) a] *
      √((n : ℝ) ^ (2 / ((pullCount' n h a : ℝ) - 2)) - 1) : ℝ) : EReal)

/-- An arm has the index `⊤` if and only if it has been pulled at most twice. -/
lemma chkIndex_eq_top_iff {n : ℕ} {h : Hist Unit α ℝ n} {a : α} :
    chkIndex n h a = ⊤ ↔ pullCount' n h a < 3 := by
  by_cases h0 : pullCount' n h a < 3
  · simp [chkIndex, h0]
  · simp only [chkIndex, h0, ↓reduceIte, iff_false]
    exact EReal.coe_ne_top _

/-- **Known case**: the variance of the empirical law of a pulled arm is the estimator `S_a²` of
[CHK18, Section 1], the mean of the squared deviations from the empirical mean. -/
lemma variance_empiricalLaw_hist {n : ℕ} {h : Hist Unit α ℝ n} {a : α}
    (ha : pullCount' n h a ≠ 0) :
    Var[id; LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action)
        (fun s ↦ (h s).feedback) a] =
      (∑ s, if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) /
        pullCount' n h a := by
  have hmean : (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action)
      (fun s ↦ (h s).feedback) a)[id] = empMean' n h a := by
    rw [LMLExplore.integral_empiricalLaw ha stronglyMeasurable_id, empMean', sumRewards',
      Finset.sum_filter, smul_eq_mul, div_eq_inv_mul]
    rfl
  rw [variance_eq_integral measurable_id.aemeasurable, hmean,
    LMLExplore.integral_empiricalLaw ha (by fun_prop), Finset.sum_filter, smul_eq_mul,
    div_eq_inv_mul]
  rfl

lemma measurable_chkIndex [MeasurableSpace α] [MeasurableSingletonClass α] (n : ℕ) :
    Measurable (chkIndex (α := α) n) := by
  refine Measurable.of_eval fun a ↦ ?_
  have hN : Measurable fun h : Hist Unit α ℝ n ↦ (pullCount' n h a : ℝ) :=
    measurable_from_nat.comp (measurable_pullCount' n a)
  have hV : Measurable fun h : Hist Unit α ℝ n ↦
      (∑ s, if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) /
        pullCount' n h a := by
    refine (Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ ?_ measurable_const).div hN
    · exact (measurableSet_singleton a).preimage
        (Round.measurable_action.comp (measurable_pi_apply s))
    · exact ((Round.measurable_feedback.comp (measurable_pi_apply s)).sub
        (measurable_empMean' n a)).pow_const 2
  have heq : (fun h : Hist Unit α ℝ n ↦ chkIndex n h a) = fun h ↦
      if pullCount' n h a < 3 then ⊤ else ((empMean' n h a +
        √((∑ s, if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) /
          pullCount' n h a) *
        √((n : ℝ) ^ (2 / ((pullCount' n h a : ℝ) - 2)) - 1) : ℝ) : EReal) := by
    funext h
    rw [chkIndex]
    split_ifs with h0
    · rfl
    · rw [variance_empiricalLaw_hist (by omega)]
  rw [heq]
  refine Measurable.ite (measurableSet_lt (measurable_pullCount' n a) measurable_const)
    measurable_const (Measurable.coe_real_ereal ((measurable_empMean' n a).add (hV.sqrt.mul ?_)))
  exact ((measurable_const.pow (measurable_const.div (hN.sub_const 2))).sub_const 1).sqrt

end Incognita.StochasticBandits
