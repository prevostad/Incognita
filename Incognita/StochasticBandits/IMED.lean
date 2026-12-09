/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.StochasticBandits.SemiBounded
public import LMLExplore.Bandits.IndexAlgorithm
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic
public import LeanMachineLearning.SequentialLearning.SumRewards
public import Mathlib.Probability.ProductMeasure

/-! # IMED on semi-bounded rewards

The learner `IMED` of [INC-P004, Definition `def:imed`] ([HT15, Algorithm 1], with the convention
that the divergence term of an empirical leader is `0`), and the two functionals of its regret
bound: the rate of a suboptimal arm [INC-P004, Definition `def:rate`] and the deviation functional
of the optimal arm [INC-P004, Definition `def:dev`].

Conventions of the roadmap StochasticBandits: a learner is an LML `Algorithm Unit α ℝ`; at the round
`n` (rounds from `0`) its policy sees the history `h` of the rounds `0, …, n - 1`, so the paper's
`N_a(t)` is `pullCount' n h a` and its `m̂_a(t)` is `empMean' n h a`.

## Main definitions

* `imedProd n h a λ μ`: `∏ (1 - λ (x - μ))` over the rewards `x` of the arm `a` in `h`.
* `imedKinf n h a μ`: the divergence `𝒦_inf(ν̂_a(t), μ)` of the empirical law of `a`, by the
  empirical dual formula of [INC-P004, Lemma `lem:dualfacts`(c)]: `+∞` for `μ ≥ 1`, and for
  `μ < 1` the supremum over the rational `λ ∈ [0, 1/(1-μ)]` of `log (imedProd …) / N_a(t)`.
* `imedBestMean n h`: `m̂⋆(t) = max_a m̂_a(t)`; `imedDiv n h a`: `D_a(t)`, `0` for an empirical
  leader; `imedIndex n h a`: `I_a(t) = N_a(t) D_a(t) + log N_a(t)` in `EReal`, and `⊥` for an
  arm not yet pulled.
* `IsIMED alg`: after every history, the policy of `alg` is concentrated on the arms of minimal
  index (IMED with some tie rule); `imed`: the instance with LML's `argmax` of `-I` as tie rule.
* `dualObjective P μ λ`: `L(λ) = E_P log (1 - λ (X - μ)) ∈ [-∞, ∞)`, in `EReal`.
* `dualMaximiser P μ`: `λ⋆(P, μ)`, a maximiser of `L` on `[0, 1/(1-μ)]`, chosen once and for all.
* `chernoffRate P μ u`: `Λ̃(P, μ, u) = sup_{η ∈ [-1,0]} (η u - log E_P[(1 - λ⋆ (X - μ))^η])`.
* `devWeight μ s x`: `w_s(x; μ) = s exp(s 𝒦_inf(P̂[x_{1:s}], μ)) 1{x̄_s ≤ μ}` in `ℝ≥0∞`.
* `devFunctional P μ`: `Γ(P, μ) = E[sup_{s ≥ 1} w_s(X; μ)]` for an i.i.d. sequence `X` of law `P`.

## Main statements (the checks of AGENTS.md §6.4)

* `isIMED_imed` (witness: `imed` is IMED); `not_isIMED_const` (exclusion: with two arms, the
  learner that always pulls `b` is not IMED).
* `imedIndex_eq_bot_iff` (an arm not yet pulled has the index `-∞`, so every arm is pulled once
  before any is pulled twice: the first `K` rounds of Algorithm 1); `imedIndex_of_leader` (known
  case: the index of an empirical leader is `log N_a(t)`); `imedKinf_of_one_le` (known case:
  `𝒦_inf(·, μ) = ∞` for `μ ≥ 1`, [INC-P004, Lemma `lem:dualfacts`(b)]).
* `imedKinf_eq_zero_of_forall_mem` (known case: `𝒦_inf(ν̂, μ) = 0` when every reward lies in
  `[μ, 1]`); `imedKinf_single_zero` (known case: one reward `0` gives the classical
  `𝒦_inf(δ_0, μ) = log (1/(1-μ))` for `μ ∈ [0, 1)`); `imedKinf_pos_example` (exclusion: one
  reward `0` at the level `1/2` gives a positive divergence).
* `imedKinf_eq_pseudoKinf` (relation to an existing notion: for `μ < 1` and rewards at most `1`,
  `imedKinf` is Incognita's `HY.pseudoKinf` with the weight `w₀ = 0`).
* `dualObjective_zero` (known case: `L(0) = 0`); `dualObjective_dirac_zero` (known case:
  `L(λ) = log (1 + λ μ)` for `δ_0`); `dualMaximiser_dirac_zero` (known case:
  `λ⋆(δ_0, μ) = 1/(1-μ)` for `μ ∈ (0, 1)`); `chernoffRate_nonneg` (known case: `Λ̃ ≥ 0`).
* `devWeight_of_lt` (known case: `w_s(x; μ) = 0` when `x̄_s > μ`); `devFunctional_dirac_of_lt`
  (known case: `Γ(δ_x, μ) = 0` for `x > μ`); `devFunctional_dirac_zero` (known case:
  `Γ(δ_0, μ) = ∞` for `μ ≥ 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*}

/-! ### The index of IMED -/

section Index

variable [DecidableEq α]

/-- `∏ (1 - λ (x - μ))` over the rewards `x` of the arm `a` in the history `h` of the rounds
`0, …, n - 1`: the product of the empirical dual formula [INC-P004, Lemma `lem:dualfacts`(c)]. -/
noncomputable def imedProd (n : ℕ) (h : Hist Unit α ℝ n) (a : α) (lam μ : ℝ) : ℝ :=
  ∏ s : Fin n, if (h s).action = a then 1 - lam * ((h s).feedback - μ) else 1

/-- The divergence `𝒦_inf(ν̂_a(t), μ)` of the empirical law `ν̂_a(t)` of the rewards of the arm `a`
in the history `h` [INC-P004, Definitions `def:kinf` and `def:imed`], written with the empirical
dual formula of [INC-P004, Lemma `lem:dualfacts`(b)–(c)]: `+∞` if `μ ≥ 1`, and, if `μ < 1`, the
supremum over the rational `λ ∈ [0, 1/(1-μ)]` of `log (∏ (1 - λ (x - μ))) / N_a(t)`.

For rewards `x ≤ 1` the product is a nonnegative polynomial in `λ` on `[0, 1/(1-μ)]`, so its
supremum over the rational points is its maximum, and, the value at `λ = 0` being `0`, truncating
the logarithm at `0` (`ENNReal.ofReal`, and `Real.log 0 = 0`) changes nothing: this is
`(1/N) log max_λ ∏ (1 - λ (x - μ))`, which [INC-P004, Lemma `lem:dualfacts`(c)] identifies with
`𝒦_inf(ν̂_a(t), μ)`. The rational supremum makes the index a measurable function of the history by
construction, as a learner requires [INC-P004, Definition `def:run`]. For `μ < 1` and rewards at
most `1` it is Incognita's `HY.pseudoKinf` with the weight `w₀ = 0` (`imedKinf_eq_pseudoKinf`).

On a history where the arm `a` has a reward above `1`, the value is a junk value: the paper's primal
`𝒦_inf(ν̂_a(t), μ)` is `+∞` there (`ν̂_a(t)` is absolutely continuous with respect to no law of
`𝒮`), whereas some factor of the product is negative for large `λ`. Such histories are null under
every bandit with arms in `𝒮`, so `IsIMED` is unaffected on the runs the paper considers. -/
noncomputable def imedKinf (n : ℕ) (h : Hist Unit α ℝ n) (a : α) (μ : ℝ) : ℝ≥0∞ :=
  if μ < 1 then
    ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) * (1 - μ) ≤ 1 then
      ENNReal.ofReal (Real.log (imedProd n h a q μ) / pullCount' n h a) else 0
  else ⊤

/-- The best empirical mean `m̂⋆(t) = max_a m̂_a(t)` [INC-P004, Definition `def:imed`]. -/
noncomputable def imedBestMean (n : ℕ) (h : Hist Unit α ℝ n) : ℝ :=
  ⨆ b, empMean' n h b

/-- The divergence term `D_a(t)` of IMED [INC-P004, Definition `def:imed`]: `0` if `a` is an
empirical leader (`m̂_a(t) = m̂⋆(t)`), and `𝒦_inf(ν̂_a(t), m̂⋆(t))` otherwise. -/
noncomputable def imedDiv (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : ℝ≥0∞ :=
  if empMean' n h a = imedBestMean n h then 0 else imedKinf n h a (imedBestMean n h)

/-- The **index of IMED** [INC-P004, (`eq:index`)] at the round `n`, after the history `h`:
`I_a(t) = N_a(t) D_a(t) + log N_a(t) ∈ [0, ∞]` (in `EReal`, with `N · ∞ = ∞` for `N ≥ 1`), and `⊥`
if the arm `a` has not been pulled, so that the arms not yet pulled are pulled first: these are the
first `K` rounds of [INC-P004, Algorithm 1], in an order given by the tie rule. -/
noncomputable def imedIndex (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊥ else
    (((pullCount' n h a : ℝ≥0∞) * imedDiv n h a : ℝ≥0∞) : EReal) +
      ((Real.log (pullCount' n h a) : ℝ) : EReal)

/-- An arm has the index `⊥` if and only if it has not been pulled. -/
lemma imedIndex_eq_bot_iff {n : ℕ} {h : Hist Unit α ℝ n} {a : α} :
    imedIndex n h a = ⊥ ↔ pullCount' n h a = 0 := by
  by_cases h0 : pullCount' n h a = 0
  · simp [imedIndex, h0]
  · simp only [imedIndex, h0, ite_false, iff_false, EReal.add_eq_bot_iff, not_or]
    exact ⟨EReal.coe_ennreal_ne_bot _, EReal.coe_ne_bot _⟩

/-- **Known case** [INC-P004, Definition `def:imed`, and the remark of Section `sec:upper-ht15`]:
the index of an empirical leader that has been pulled is `log N_a(t)`. -/
lemma imedIndex_of_leader {n : ℕ} {h : Hist Unit α ℝ n} {a : α} (ha : pullCount' n h a ≠ 0)
    (hlead : empMean' n h a = imedBestMean n h) :
    imedIndex n h a = ((Real.log (pullCount' n h a) : ℝ) : EReal) := by
  simp [imedIndex, ha, imedDiv, hlead]

/-- **Known case** [INC-P004, Lemma `lem:dualfacts`(b)]: `𝒦_inf(ν̂, μ) = +∞` for `μ ≥ 1`. -/
lemma imedKinf_of_one_le {n : ℕ} {h : Hist Unit α ℝ n} {a : α} {μ : ℝ} (hμ : 1 ≤ μ) :
    imedKinf n h a μ = ⊤ := by
  simp [imedKinf, not_lt.mpr hμ]

/-- **Known case** [INC-P004, Lemma `lem:dualfacts`(b), zero at or above the mean]: if `μ < 1` and
every reward of the arm `a` in the history lies in `[μ, 1]`, then `𝒦_inf(ν̂_a, μ) = 0`. -/
lemma imedKinf_eq_zero_of_forall_mem {n : ℕ} {h : Hist Unit α ℝ n} {a : α} {μ : ℝ} (hμ : μ < 1)
    (hx : ∀ s, (h s).action = a → (h s).feedback ∈ Set.Icc μ 1) : imedKinf n h a μ = 0 := by
  simp only [imedKinf, hμ, ↓reduceIte, ENNReal.iSup_eq_zero]
  intro q
  split_ifs with hq
  · rw [ENNReal.ofReal_eq_zero]
    refine div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ?_ ?_) (Nat.cast_nonneg _)
    · exact Finset.prod_nonneg fun s _ ↦ by
        split_ifs with hs
        · have h1 := (hx s hs).2
          nlinarith [hq.1, hq.2]
        · exact zero_le_one
    · exact Finset.prod_le_one₀ (fun s _ ↦ by
          split_ifs with hs
          · have h1 := (hx s hs).2
            nlinarith [hq.1, hq.2]
          · exact zero_le_one) fun s _ ↦ by
        split_ifs with hs
        · have h0 := (hx s hs).1
          nlinarith [hq.1]
        · exact le_rfl
  · rfl

/-- **Exclusion**: the empirical divergence is not trivially `0`: one reward `0` of the arm `a` and
the level `μ = 1/2` give `𝒦_inf(δ_0, 1/2) ≥ log 2 > 0` (the dual variable `λ = 2`). -/
lemma imedKinf_pos_example (a : α) :
    0 < imedKinf 1 (fun _ ↦ ((), a, 0)) a (1 / 2) := by
  have hpull : pullCount' 1 (fun _ : Fin 1 ↦ (((), a, 0) : Unit × α × ℝ)) a = 1 := by
    simp [pullCount']
  have hprod : imedProd 1 (fun _ ↦ ((), a, 0)) a ((2 : ℚ) : ℝ) (1 / 2) = 2 := by
    simp [imedProd]
    norm_num
  simp only [imedKinf, show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte]
  refine lt_of_lt_of_le ?_ (le_iSup _ (2 : ℚ))
  split_ifs with hq
  · rw [hprod, hpull]
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · exact absurd ⟨by norm_num, by norm_num⟩ hq

/-- **Known case** [INC-P004, Lemma `lem:dualfacts`(d)]: for one reward `0` of the arm `a` and a
level `μ ∈ [0, 1)`, the empirical divergence is `𝒦_inf(δ_0, μ) = log (1/(1-μ))`, the maximum of
`log (1 + λ μ)` over `λ ∈ [0, 1/(1-μ)]` being reached at `λ = 1/(1-μ)`, which the rational `λ`
approach. -/
lemma imedKinf_single_zero (a : α) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    imedKinf 1 (fun _ ↦ ((), a, 0)) a μ = ENNReal.ofReal (Real.log (1 / (1 - μ))) := by
  have hpull : pullCount' 1 (fun _ : Fin 1 ↦ (((), a, 0) : Unit × α × ℝ)) a = 1 := by
    simp [pullCount']
  have hprod : ∀ lam : ℝ, imedProd 1 (fun _ ↦ ((), a, 0)) a lam μ = 1 + lam * μ := by
    intro lam
    simp [imedProd]
  have h1μ : 0 < 1 - μ := by linarith
  set f : ℝ → ℝ≥0∞ := fun lam ↦ ENNReal.ofReal (Real.log (1 + lam * μ)) with hf
  have hfbar : f (1 / (1 - μ)) = ENNReal.ofReal (Real.log (1 / (1 - μ))) := by
    simp only [hf]
    congr 2
    field_simp
    ring
  simp only [imedKinf, hμ1, ↓reduceIte, hpull, Nat.cast_one, div_one, hprod]
  refine le_antisymm (iSup_le fun q ↦ ?_) ?_
  · split_ifs with hq
    · refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by nlinarith [hq.1]) ?_)
      rw [le_div_iff₀ h1μ]
      nlinarith [hq.1, hq.2]
    · exact bot_le
  · rw [← hfbar]
    refine le_of_forall_lt fun r hr ↦ ?_
    have hcont : ContinuousAt f (1 / (1 - μ)) := by
      refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.log ?_ ?_)
      · fun_prop
      · have : 0 ≤ 1 / (1 - μ) * μ := mul_nonneg (by positivity) hμ0
        linarith
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (lt_mem_nhds hr))
    have hbar_pos : 0 < 1 / (1 - μ) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show max 0 (1 / (1 - μ) - ε) < 1 / (1 - μ) from max_lt hbar_pos (by linarith))
    have hq0 : 0 ≤ (q : ℝ) := le_trans (le_max_left _ _) hq1.le
    have hqε : 1 / (1 - μ) - ε < q := lt_of_le_of_lt (le_max_right _ _) hq1
    refine lt_of_lt_of_le ?_ (le_iSup _ q)
    have hq1μ : (q : ℝ) * (1 - μ) ≤ 1 := ((lt_div_iff₀ h1μ).mp hq2).le
    simp only [hq0, hq1μ, and_self, ↓reduceIte]
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Relation to an existing notion**: for `μ < 1` and rewards of the arm `a` at most `1`,
`imedKinf` is Incognita's `HY.pseudoKinf` [INC-P000, Definition `def:kinf`] with the weight
`w₀ = 0` and the cutoff `n` (no frozen batch statistics): the same empirical dual formula, with the
sum of the logarithms for the logarithm of the product and the strict range `λ (1 - μ) < 1`. The
closed endpoint `λ (1 - μ) = 1` adds nothing: if the product is positive there, it is the limit of
the values at the rational `λ` below it; if it is `0`, the value there is `0`. -/
lemma imedKinf_eq_pseudoKinf {n : ℕ} {h : Hist Unit α ℝ n} {a : α} {μ : ℝ}
    (hμ : μ < 1) (hx : ∀ s, (h s).action = a → (h s).feedback ≤ 1) :
    imedKinf n h a μ = BatchedBandits.HY.pseudoKinf 0 h n a μ := by
  have h1μ : 0 < 1 - μ := by linarith
  have hcount : BatchedBandits.HY.count h n a = pullCount' n h a := by
    simp only [BatchedBandits.HY.count, pullCount', Finset.card_filter, Fin.is_lt, true_and]
  have hfac : ∀ lam : ℝ, 0 ≤ lam → ∀ s, (h s).action = a →
      1 - lam * (1 - μ) ≤ 1 - lam * ((h s).feedback - μ) := fun lam hl s hs ↦ by
    have := hx s hs
    nlinarith
  have hlog : ∀ lam : ℝ, 0 ≤ lam → lam * (1 - μ) < 1 →
      Real.log (imedProd n h a lam μ) / pullCount' n h a =
        BatchedBandits.HY.pseudoLogMean 0 h n a lam μ := by
    intro lam hl0 hl1
    rw [BatchedBandits.HY.pseudoLogMean, imedProd, Real.log_prod, zero_mul, add_zero, add_zero,
      hcount]
    · congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : (h s).action = a <;> simp [BatchedBandits.HY.ind, hs]
    · intro s _
      split_ifs with hs
      · exact (show 0 < 1 - lam * ((h s).feedback - μ) by linarith [hfac lam hl0 s hs]).ne'
      · exact one_ne_zero
  have hcont : Continuous fun lam : ℝ ↦ imedProd n h a lam μ := by
    unfold imedProd
    exact continuous_finsetProd _ fun s _ ↦ by split_ifs <;> fun_prop
  simp only [imedKinf, BatchedBandits.HY.pseudoKinf, hμ, ↓reduceIte]
  refine le_antisymm (iSup_le fun q ↦ ?_) (iSup_mono fun q ↦ ?_)
  · split_ifs with hq
    · rcases hq.2.lt_or_eq with hlt | heq
      · refine le_of_eq_of_le ?_ (le_iSup _ q)
        simp only [hq.1, hlt, and_self, ↓reduceIte, hlog _ hq.1 hlt]
      · have hP0 : 0 ≤ imedProd n h a q μ := Finset.prod_nonneg fun s _ ↦ by
          split_ifs with hs
          · linarith [hfac q hq.1 s hs]
          · exact zero_le_one
        rcases hP0.lt_or_eq with hP | hP
        · refine le_of_forall_lt fun r hr ↦ ?_
          have hc : ContinuousAt (fun lam : ℝ ↦
              ENNReal.ofReal (Real.log (imedProd n h a lam μ) / pullCount' n h a)) q :=
            ENNReal.continuous_ofReal.continuousAt.comp
              (((hcont.continuousAt).log hP.ne').div_const _)
          obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds hr))
          have hq0 : 0 < (q : ℝ) := by
            by_contra hneg
            have : (q : ℝ) = 0 := le_antisymm (not_lt.mp hneg) hq.1
            rw [this, zero_mul] at heq
            exact zero_ne_one heq
          obtain ⟨q', hq'1, hq'2⟩ := exists_rat_btwn
            (show max 0 ((q : ℝ) - ε) < q from max_lt hq0 (by linarith))
          have hq'0 : 0 ≤ (q' : ℝ) := le_trans (le_max_left _ _) hq'1.le
          have hq'ε : (q : ℝ) - ε < q' := lt_of_le_of_lt (le_max_right _ _) hq'1
          have hq'lt : (q' : ℝ) * (1 - μ) < 1 := by
            linarith [mul_lt_mul_of_pos_right hq'2 h1μ]
          refine lt_of_lt_of_le ?_ (le_iSup _ q')
          simp only [hq'0, hq'lt, and_self, ↓reduceIte, ← hlog _ hq'0 hq'lt]
          refine hball ?_
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        · rw [← hP]
          simp
    · exact bot_le
  · split_ifs with h1 h2
    · rw [hlog _ h1.1 h1.2]
    · exact absurd ⟨h1.1, h1.2.le⟩ h2
    all_goals exact bot_le

/-- The learner **IMED with some tie rule** [INC-P004, Definition `def:imed`]: at every round `n`,
after every history `h`, its policy gives mass `1` to the set of the arms of minimal index
`imedIndex n h`. The tie rule is the policy itself (it may randomise; the paper's uniform seed `U`
is LML's randomisation of the policy). As in `IsHoeffdingUCB`, the condition is imposed after every
history. -/
def IsIMED [MeasurableSpace α] (alg : Algorithm Unit α ℝ) : Prop :=
  ∀ (n : ℕ) (x : Hist Unit α ℝ n × Unit),
    alg.policy n x {a | ∀ b, imedIndex n x.1 a ≤ imedIndex n x.1 b} = 1

/-! ### Measurability of the index -/

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ}

lemma measurable_imedProd (a : α) (lam : ℝ) :
    Measurable fun p : Hist Unit α ℝ n × ℝ ↦ imedProd n p.1 a lam p.2 := by
  unfold imedProd
  refine Finset.measurable_prod _ fun s _ ↦ Measurable.ite ?_ ?_ measurable_const
  · have hs : Measurable fun h : Hist Unit α ℝ n ↦ h s := measurable_pi_apply s
    exact (measurableSet_singleton a).preimage
      ((Round.measurable_action.comp hs).comp measurable_fst)
  · have hs : Measurable fun h : Hist Unit α ℝ n ↦ h s := measurable_pi_apply s
    have hf : Measurable fun p : Hist Unit α ℝ n × ℝ ↦ (p.1 s).feedback :=
      (Round.measurable_feedback.comp hs).comp measurable_fst
    exact measurable_const.sub (measurable_const.mul (hf.sub measurable_snd))

lemma measurable_imedKinf_prod (a : α) :
    Measurable fun p : Hist Unit α ℝ n × ℝ ↦ imedKinf n p.1 a p.2 := by
  unfold imedKinf
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) ?_ measurable_const
  refine Measurable.iSup fun q ↦ Measurable.ite ?_ ?_ measurable_const
  · by_cases hq : 0 ≤ (q : ℝ)
    · simp only [hq, true_and]
      exact measurableSet_le (measurable_const.mul (measurable_const.sub measurable_snd))
        measurable_const
    · simp [hq]
  · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
    · exact Real.measurable_log.comp (measurable_imedProd a q)
    · exact measurable_from_nat.comp ((measurable_pullCount' n a).comp measurable_fst)

lemma measurable_imedBestMean [Countable α] :
    Measurable fun h : Hist Unit α ℝ n ↦ imedBestMean n h :=
  Measurable.iSup fun b ↦ measurable_empMean' n b

lemma measurable_imedDiv [Countable α] (a : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ imedDiv n h a := by
  unfold imedDiv
  refine Measurable.ite (measurableSet_eq_fun (measurable_empMean' n a) measurable_imedBestMean)
    measurable_const ?_
  exact (measurable_imedKinf_prod a).comp (measurable_id.prodMk measurable_imedBestMean)

lemma measurable_imedIndex [Countable α] (a : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ imedIndex n h a := by
  unfold imedIndex
  refine Measurable.ite ((measurableSet_singleton 0).preimage (measurable_pullCount' n a))
    measurable_const (Measurable.add ?_ ?_)
  · exact measurable_coe_ennreal_ereal.comp
      ((measurable_from_nat.comp (measurable_pullCount' n a)).mul (measurable_imedDiv a))
  · exact measurable_coe_real_ereal.comp
      (Real.measurable_log.comp (measurable_from_nat.comp (measurable_pullCount' n a)))

end Measurability

/-- **IMED with the tie rule of LML's `argmax`** [INC-P004, Definition `def:imed`]: LMLExplore's
index policy with the index `-I_a(t)`, so that it pulls an arm of minimal `I_a(t)`. -/
noncomputable def imed [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Algorithm Unit α ℝ :=
  LMLExplore.Bandits.indexAlgorithm (fun n x a ↦ -imedIndex n x.1 a)
    fun _ ↦ (Measurable.of_eval fun a ↦ (measurable_imedIndex a).neg).comp measurable_fst

/-- **Witness**: `imed` is IMED. -/
lemma isIMED_imed [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsIMED (imed (α := α)) := by
  intro n x
  rw [imed, LMLExplore.Bandits.indexAlgorithm_policy, Kernel.deterministic_apply]
  refine Measure.dirac_apply_of_mem fun b ↦ ?_
  exact EReal.neg_le_neg_iff.mp
    (isMaxOn_iff.mp (isMaxOn_argmax fun a ↦ -imedIndex n x.1 a) b (Set.mem_univ b))

/-- **Exclusion**: with at least two arms, the learner that always pulls `b` is not IMED: after one
pull of `b`, another arm has the index `-∞`, smaller than that of `b`. -/
lemma not_isIMED_const [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α] (b : α) :
    ¬ IsIMED (Algorithm.const (Measure.dirac b) : Algorithm Unit α ℝ) := by
  intro h
  obtain ⟨c, hcb⟩ := exists_ne b
  let hist : Hist Unit α ℝ 1 := fun _ ↦ ((), b, 0)
  have hb1 : pullCount' 1 hist b = 1 := by simp [pullCount', hist]
  have hc0 : pullCount' 1 hist c = 0 := by simp [pullCount', hist, Ne.symm hcb]
  have hnot : b ∉ {a | ∀ b', imedIndex 1 hist a ≤ imedIndex 1 hist b'} := by
    intro hmem
    have hle := hmem c
    rw [imedIndex_eq_bot_iff.mpr hc0, le_bot_iff, imedIndex_eq_bot_iff, hb1] at hle
    exact one_ne_zero hle
  have := h 1 (hist, ())
  simp only [Algorithm.const, Kernel.const_apply] at this
  rw [Measure.dirac_apply, Set.indicator_of_notMem hnot] at this
  exact zero_ne_one this

end Index

/-! ### The rate of a suboptimal arm -/

/-- The dual function `L(λ) = E_P log (1 - λ (X - μ))` of [INC-P004, (`eq:dual`) and Lemma
`lem:optimizer`], with values in `[-∞, ∞)`: the integral of the positive part of the logarithm minus
the integral of its negative part, in `EReal`, the logarithm of a nonpositive number counting as
`-∞` (the paper's `log 0 = -∞`; for `P ∈ 𝒮` and `λ ∈ [0, 1/(1-μ)]` the argument is nonnegative
`P`-almost surely). -/
noncomputable def dualObjective (P : Measure ℝ) (μ lam : ℝ) : EReal :=
  ((∫⁻ x, ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ x, (if 1 - lam * (x - μ) ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) ∂P : ℝ≥0∞) : EReal)

/-- **Known case**: `L(0) = 0`. -/
lemma dualObjective_zero (P : Measure ℝ) (μ : ℝ) : dualObjective P μ 0 = 0 := by
  simp [dualObjective]

open Classical in
/-- The **dual maximiser** `λ⋆(P, μ)` of [INC-P004, Definition `def:rate`]: a maximiser of the dual
function `L` (`dualObjective P μ`) on `[0, 1/(1-μ)]`, fixed once and for all (`Classical.choose`),
and `0` if there is none. [INC-P004, Lemma `lem:optimizer`] shows that a maximiser exists for
`P ∈ 𝒮` and `m(P) < μ < 1`, the only case the paper uses. -/
noncomputable def dualMaximiser (P : Measure ℝ) (μ : ℝ) : ℝ :=
  if h : ∃ lam ∈ Set.Icc 0 (1 / (1 - μ)),
      ∀ lam' ∈ Set.Icc 0 (1 / (1 - μ)), dualObjective P μ lam' ≤ dualObjective P μ lam then
    h.choose
  else 0

/-- **Known case**: for `P = δ_0`, `μ ≥ 0` and `λ ≥ 0`, `L(λ) = log (1 + λ μ)`. -/
lemma dualObjective_dirac_zero {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) :
    dualObjective (Measure.dirac 0) μ lam =
      ((ENNReal.ofReal (Real.log (1 + lam * μ)) : ℝ≥0∞) : EReal) := by
  have hpos : 1 ≤ 1 + lam * μ := le_add_of_nonneg_right (mul_nonneg hlam hμ)
  have h0 : 1 - lam * (0 - μ) = 1 + lam * μ := by ring
  have hneg : ENNReal.ofReal (-Real.log (1 + lam * μ)) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (by linarith [Real.log_nonneg hpos])
  have hle : ¬ 1 + lam * μ ≤ 0 := by linarith
  rw [dualObjective, lintegral_dirac, lintegral_dirac, h0]
  simp only [hle, ↓reduceIte, hneg, EReal.coe_ennreal_zero, sub_zero]

/-- **Known case**: for `P = δ_0` and `μ ∈ (0, 1)`, the dual function `L(λ) = log (1 + λ μ)` is
strictly increasing, so the dual maximiser is the right end `λ⋆(δ_0, μ) = 1/(1-μ)` of the
interval. -/
lemma dualMaximiser_dirac_zero {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    dualMaximiser (Measure.dirac 0) μ = 1 / (1 - μ) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hmem : 1 / (1 - μ) ∈ Set.Icc (0 : ℝ) (1 / (1 - μ)) := ⟨by positivity, le_rfl⟩
  have hex : ∃ lam ∈ Set.Icc 0 (1 / (1 - μ)), ∀ lam' ∈ Set.Icc 0 (1 / (1 - μ)),
      dualObjective (Measure.dirac 0) μ lam' ≤ dualObjective (Measure.dirac 0) μ lam := by
    refine ⟨_, hmem, fun lam' hl' ↦ ?_⟩
    rw [dualObjective_dirac_zero hμ0.le hl'.1, dualObjective_dirac_zero hμ0.le hmem.1,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by nlinarith [hl'.1]) ?_)
    nlinarith [hl'.2]
  simp only [dualMaximiser, hex, ↓reduceDIte]
  obtain ⟨hc, hmax⟩ := hex.choose_spec
  refine le_antisymm hc.2 ?_
  have h := hmax _ hmem
  rw [dualObjective_dirac_zero hμ0.le hmem.1, dualObjective_dirac_zero hμ0.le hc.1,
    EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by nlinarith [hc.1])),
    Real.log_le_log_iff (by positivity) (by nlinarith [hc.1])] at h
  exact le_of_mul_le_mul_right (by linarith) hμ0

/-- The **rate of a suboptimal arm** `Λ̃(P, μ, u)` of [INC-P004, Definition `def:rate`]:
`sup_{η ∈ [-1, 0]} (η u - log E_P[(1 - λ⋆(P, μ) (X - μ))^η])`, in `ℝ`, the supremum over the
subtype `Set.Icc (-1) 0`.

The power is `Real.rpow`: its base is nonnegative `P`-almost surely for `P ∈ 𝒮` and positive
`P`-almost surely at a maximiser ([INC-P004, Lemma `lem:optimizer`(b)]), where the expectation is
at most `1` and finite, and the supremum is bounded above (Jensen's inequality, with
[INC-P004, Lemma `lem:optimizer`(c)]); these are the cases where it is the paper's rate. -/
noncomputable def chernoffRate (P : Measure ℝ) (μ u : ℝ) : ℝ :=
  ⨆ η : Set.Icc (-1 : ℝ) 0,
    ((η : ℝ) * u - Real.log (∫ x, (1 - dualMaximiser P μ * (x - μ)) ^ (η : ℝ) ∂P))

/-- **Known case**: the rate is nonnegative, the value `η = 0` of the supremum being
`0 - log E_P[1] = 0` for a probability measure `P` (in `ℝ`, a supremum that is not bounded above is
`0` too). -/
lemma chernoffRate_nonneg (P : Measure ℝ) [IsProbabilityMeasure P] (μ u : ℝ) :
    0 ≤ chernoffRate P μ u := by
  unfold chernoffRate
  by_cases hb : BddAbove (Set.range fun η : Set.Icc (-1 : ℝ) 0 ↦
      ((η : ℝ) * u - Real.log (∫ x, (1 - dualMaximiser P μ * (x - μ)) ^ (η : ℝ) ∂P)))
  · refine le_trans ?_ (le_ciSup hb ⟨0, by norm_num, le_rfl⟩)
    simp
  · rw [Real.iSup_of_not_bddAbove hb]

/-! ### The deviation functional of the optimal arm -/

/-- The weight `w_s(x; μ) = s exp(s 𝒦_inf(P̂[x_{1:s}], μ)) 1{x̄_s ≤ μ}` of [INC-P004, Definition
`def:dev`], in `ℝ≥0∞`, for a sequence `x : ℕ → ℝ` indexed from `0` (the paper's `x_1, …, x_s` are
`x 0, …, x (s - 1)`): the empirical law `P̂[x_{1:s}]` is `s⁻¹ ∑_{l < s} δ_{x_l}`, `𝒦_inf` is
LMLExplore's `dInf semiBoundedLaws` (the paper's `𝒦_inf(·, ·) = 𝒦_inf(·, ·; 𝒮)`), `exp(+∞) = +∞`,
and `0 · ∞ = 0` through the indicator. -/
noncomputable def devWeight (μ : ℝ) (s : ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  if (∑ l ∈ Finset.range s, x l) / s ≤ μ then
    (s : ℝ≥0∞) *
      (if LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) μ = ∞ then ∞
        else ENNReal.ofReal (Real.exp (s * (LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) μ).toReal)))
  else 0

/-- **Known case**: `w_s(x; μ) = 0` when the empirical mean `x̄_s` exceeds `μ`. -/
lemma devWeight_of_lt {μ : ℝ} {s : ℕ} {x : ℕ → ℝ} (h : μ < (∑ l ∈ Finset.range s, x l) / s) :
    devWeight μ s x = 0 := by
  simp [devWeight, not_le.mpr h]

/-- The **deviation functional** `Γ(P, μ) = E[sup_{s ≥ 1} w_s(X; μ)] ∈ [0, ∞]` of
[INC-P004, Definition `def:dev`], for an i.i.d. sequence `X = (X_0, X_1, …)` of law `P`: the lower
Lebesgue integral of `sup_s w_{s+1}` against Mathlib's product measure `Measure.infinitePi`. The
paper notes that `w_s` is Borel ([INC-P004, Lemma `lem:dualfacts`(c)]), and for a measurable
function the lower integral is the integral. -/
noncomputable def devFunctional (P : Measure ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ s : ℕ, devWeight μ (s + 1) x ∂(Measure.infinitePi fun _ : ℕ ↦ P)

/-- **Known case**: `Γ(δ_x, μ) = 0` for `x > μ`: every empirical mean is `x > μ`, so every weight
is `0`. -/
lemma devFunctional_dirac_of_lt {μ x : ℝ} (hx : μ < x) :
    devFunctional (Measure.dirac x) μ = 0 := by
  rw [devFunctional, Measure.infinitePi_dirac (fun _ : ℕ ↦ x), lintegral_dirac,
    ENNReal.iSup_eq_zero]
  intro s
  refine devWeight_of_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
  exact hx

/-- **Known case**: `Γ(δ_0, μ) = ∞` for `μ ≥ 0`: every empirical mean is `0 ≤ μ`, and the weight
`w_s = s exp(s 𝒦_inf(δ_0, μ))` is at least `s`. -/
lemma devFunctional_dirac_zero {μ : ℝ} (hμ : 0 ≤ μ) :
    devFunctional (Measure.dirac 0) μ = ∞ := by
  rw [devFunctional, Measure.infinitePi_dirac (fun _ : ℕ ↦ (0 : ℝ)), lintegral_dirac]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨s, hs⟩ := ENNReal.exists_nat_gt (ENNReal.coe_ne_top (r := r))
  refine hs.le.trans (le_trans ?_ (le_iSup _ s))
  refine le_trans (Nat.cast_le.mpr (Nat.le_succ s)) ?_
  have hmean : (∑ l ∈ Finset.range (s + 1), (fun _ : ℕ ↦ (0 : ℝ)) l) / ((s + 1 : ℕ) : ℝ) ≤ μ := by
    simpa using hμ
  rw [devWeight]
  simp only [hmean, ↓reduceIte]
  refine le_mul_of_one_le_right' ?_
  split_ifs
  · exact le_top
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))

end Incognita.StochasticBandits
