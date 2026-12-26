/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Events
public import Incognita.ForLML.Probability.SubGaussianMaximal
public import Incognita.P012.BSP.Consistent
public import Incognita.P015.ConfirmLearner

/-! # A consistent learner with the constant `x²` at one instance

The witness of the hypotheses of Theorem `thm:price` of P015: a batched learner for two Gaussian
arms, on the grid `t_ℓ = 16 ^ 2 ^ (ℓ - 1)` (`x = 2`), that is consistent on all the instances with
means in `[0, 1]` (`isConsistentAtBatchEnds_priceAlg`) and has
`limsup_ℓ E_μ[N_a(t_ℓ)] / log t_ℓ ≤ 2 x² / Δ_a² = 32` at the instance `μ = (0, 1/2)`, where `a` is
the arm `false` (`eventually_integral_div_log_lt`).

**The rule.** Write `L = log t_ℓ` and `L' = log t_{ℓ+1}` (`Grid.logEnd`). At `t_ℓ` the
data *look like* `(0, 1/2)` if the empirical mean of `false` is at most `L ^ (-1/4)` and that of
`true` at least `1/2 - L ^ (-1/4)`. In batch `ℓ + 1` the learner
* raises the count of `false` to `32 L'` if the data look like `(0, 1/2)`;
* otherwise raises to `L' ^ 2` the count of `false` if it is below `L ^ 2`, and that of the arm with
  the smaller empirical mean if it is not;
and pulls the other arm the rest of the time.

**The analysis.** From some rank on, on almost every run, `false` has at least `32 L` pulls at `t_ℓ`
and `true` at least `L ^ 2` (`ae_goodRank`). An empirical mean deviates by `y`, at a random count of
at least `n`, with a probability of at most `exp (-n y² / 2)`, without a union bound over the count
(`measureReal_deviation_le`).
* Under `(0, 1/2)` the data do not look like it with a probability of at most `2 exp (-16 √L)`,
  which makes the cost `L' ^ 2` of the other cases bounded (`sq_mul_compl_looksSet_le`).
* If `false` is optimal, the data look like `(0, 1/2)` with a probability
  `O(t_ℓ⁻⁴) = O(1 / t_{ℓ+2})` (`exists_looksSet_le`). This pays for the batches `ℓ + 1` and `ℓ + 2`,
  played before the count of `false` is above `L ^ 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P015

/-! ### Deviations at a random count -/

/-- For Gaussian rewards of variance `1` and any learner, the empirical mean of `c` at `t` is above
(`s = 1`) or below (`s = -1`) its mean by at least `y` while `c` has at least `n` pulls with a
probability of at most `exp (-n y² / 2)`: Ville's inequality on the stack of rewards of `c`. -/
lemma measureReal_deviation_le {α : Type*} [Countable α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ) (μ : α → ℝ) (c : α) (t : ℕ)
    {s n y : ℝ} (hs : s ^ 2 = 1) (hn : 0 < n) (hy : 0 ≤ y) :
    (trajMeasure alg (Environment.bandit (gaussianBandit μ 1))).real
      {ω | n ≤ pullCount IT.action c t ω ∧
        y ≤ s * (empMean IT.action IT.feedback c t ω - μ c)} ≤ Real.exp (-(n * y ^ 2 / 2)) := by
  set P := trajMeasure alg (Environment.bandit (gaussianBandit μ 1))
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (gaussianBandit μ 1))
  have hind := (iIndepFun_rewardByCount_add_one_action hseq c).comp (fun _ x ↦ x - μ c)
    fun _ ↦ by fun_prop
  have hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ rewardByCount IT.action IT.feedback c (i + 1) ω - μ c)
      1 (P.prod (streamMeasure (gaussianBandit μ 1))) := fun i ↦ by
    have h1 := hasLaw_rewardByCount_add_one hseq c i
    have h2 := hasSubgaussianMGF_gaussianBandit μ 1 c
    rw [integral_id_gaussianBandit, ← h1.map_eq] at h2
    exact h2.of_map h1.aemeasurable
  have hville := measure_exists_le_mul_sum_sub_le_of_iIndepFun hind hsub (s * y) (n * y ^ 2 / 2)
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [← mul_one (P _), ← measure_univ (μ := streamMeasure (gaussianBandit μ 1)),
    ← Measure.prod_prod]
  refine (measure_mono ?_).trans hville
  rintro ⟨ω, z⟩ ⟨⟨h1, h2⟩, -⟩
  refine ⟨pullCount IT.action c t ω, ?_⟩
  have hN : (0 : ℝ) < pullCount IT.action c t ω := hn.trans_le h1
  have h3 := HY.pseudoMean_zero_history_eq (O := IT.obs) (A := IT.action) (R := IT.feedback) t c
    (ω, z)
  rw [HY.pseudoMean, HY.sum_ind_mul_feedback_history le_rfl, HY.count_history le_rfl, add_zero,
    eq_div_iff hN.ne'] at h3
  have h4 : ∑ k ∈ Finset.range (pullCount IT.action c t ω),
      (rewardByCount IT.action IT.feedback c (k + 1) (ω, z) - μ c) =
        pullCount IT.action c t ω * (empMean IT.action IT.feedback c t ω - μ c) := by
    rw [Finset.sum_sub_distrib, ← h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, empMean,
      sumRewards]
    ring
  simp only [Function.comp_apply, h4, NNReal.coe_one, mul_pow, hs]
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hy hN.le),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]

/-! ### The learner -/

/-- The tolerance `L ^ (-1/4)`. -/
noncomputable def tol (L : ℝ) : ℝ := (√√L)⁻¹

/-- The empirical means `m` **look like** the instance `(0, 1/2)`, at an end `t` with
`L = log t`. -/
def LooksLike (L : ℝ) (m : Bool → ℝ) : Prop := m false ≤ tol L ∧ 1 / 2 - tol L ≤ m true

open Classical in
/-- The arm whose count is raised in the next batch, for the counts `N` and the empirical
means `m`. -/
noncomputable def priceArm (L : ℝ) (N : Bool → ℕ) (m : Bool → ℝ) : Bool :=
  if LooksLike L m ∨ (N false : ℝ) < L ^ 2 ∨ m false < m true then false else true

open Classical in
/-- The count to which `priceArm` is raised in a batch that ends at `t'`, with `L' = log t'`. -/
noncomputable def priceQuota (L L' : ℝ) (m : Bool → ℝ) : ℕ :=
  if LooksLike L m then ⌈32 * L'⌉₊ else ⌈L' ^ 2⌉₊

/-- The arm pulled at the round `n` of batch `ℓ + 1`, `ℓ = batchOf n - 1`. -/
noncomputable def priceNext (n : ℕ) (h : Hist Unit Bool ℝ n) : Bool :=
  let ℓ := dexpSixteen.batchOf n - 1
  let m := HY.pseudoMean 0 h (dexpSixteen.t ℓ)
  let b := priceArm (dexpSixteen.logEnd ℓ) (HY.count h (dexpSixteen.t ℓ)) m
  if pullCount' n h b < priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) m then b
  else !b

lemma measurable_priceNext (n : ℕ) : Measurable (priceNext n) := by
  classical
  set ℓ := dexpSixteen.batchOf n - 1
  have hm : ∀ b, Measurable fun h : Hist Unit Bool ℝ n ↦ HY.pseudoMean 0 h (dexpSixteen.t ℓ) b :=
    fun b ↦ HY.measurable_pseudoMean 0 _ b
  have hl : MeasurableSet {h : Hist Unit Bool ℝ n |
      LooksLike (dexpSixteen.logEnd ℓ) (HY.pseudoMean 0 h (dexpSixteen.t ℓ))} :=
    (measurableSet_le (hm false) measurable_const).inter
      (measurableSet_le measurable_const (hm true))
  have hN : Measurable fun h : Hist Unit Bool ℝ n ↦ (HY.count h (dexpSixteen.t ℓ) false : ℝ) :=
    measurable_from_nat.comp (HY.measurable_count _ false)
  have hb : Measurable fun h : Hist Unit Bool ℝ n ↦ priceArm (dexpSixteen.logEnd ℓ)
      (HY.count h (dexpSixteen.t ℓ)) (HY.pseudoMean 0 h (dexpSixteen.t ℓ)) :=
    Measurable.ite (hl.union ((measurableSet_lt hN measurable_const).union
      (measurableSet_lt (hm false) (hm true)))) measurable_const measurable_const
  have hq : Measurable fun h : Hist Unit Bool ℝ n ↦
      priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1))
        (HY.pseudoMean 0 h (dexpSixteen.t ℓ)) :=
    Measurable.ite hl measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt
    (HY.measurable_comp_arm (fun b ↦ HY.measurable_pullCount'_nat b) hb) hq) hb
      (measurable_from_top.comp hb)

/-- The learner of the module docstring. -/
noncomputable def priceAlg : Algorithm Unit Bool ℝ :=
  Algorithm.deterministic (fun n x ↦ priceNext n x.1)
    fun n ↦ (measurable_priceNext n).comp measurable_fst

lemma isBatched_priceAlg : IsBatched priceAlg dexpSixteen := by
  intro n h h' ha hy
  have h1 : HY.count h (dexpSixteen.t (dexpSixteen.batchOf n - 1)) =
      HY.count h' (dexpSixteen.t (dexpSixteen.batchOf n - 1)) :=
    funext fun c ↦ HY.count_congr ha _ c
  have h2 : HY.pseudoMean 0 h (dexpSixteen.t (dexpSixteen.batchOf n - 1)) =
      HY.pseudoMean 0 h' (dexpSixteen.t (dexpSixteen.batchOf n - 1)) :=
    funext fun c ↦ HY.pseudoMean_congr ha hy le_rfl 0 c
  have h3 : priceNext n h = priceNext n h' := by
    simp only [priceNext, h1, h2, HY.pullCount'_congr ha]
  simp [priceAlg, Kernel.deterministic_apply, h3]

/-! ### The counts, for every outcome -/

/-- The count of `c` at `t_ℓ`. -/
noncomputable abbrev cnt (c : Bool) (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : ℝ :=
  pullCount IT.action c (dexpSixteen.t ℓ) ω

/-- The empirical means at `t_ℓ`. -/
noncomputable abbrev emp (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) (c : Bool) : ℝ :=
  empMean IT.action IT.feedback c (dexpSixteen.t ℓ) ω

/-- The arm raised in batch `ℓ + 1` of a run. -/
noncomputable abbrev armAt (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : Bool :=
  priceArm (dexpSixteen.logEnd ℓ) (fun c ↦ pullCount IT.action c (dexpSixteen.t ℓ) ω) (emp ℓ ω)

/-- The law of the run of the learner on the Gaussian instance with the means `μ`. -/
noncomputable abbrev priceLaw (μ : Bool → ℝ) : Measure (ℕ → Round Unit Bool ℝ) :=
  trajMeasure priceAlg (Environment.bandit (gaussianBandit μ 1))

/-- What the rule gives for the counts at `t_{ℓ+1}`: the raised arm reaches its quota and does not
exceed it, unless it already did at `t_ℓ`; the other arm has half of the pulls. -/
lemma ae_counts (μ : Bool → ℝ) : ∀ᵐ ω ∂(priceLaw μ), ∀ ℓ,
    2 * priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω) ≤
        dexpSixteen.t (ℓ + 1) →
      (priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω) : ℝ) ≤
        cnt (armAt ℓ ω) (ℓ + 1) ω ∧
      cnt (armAt ℓ ω) (ℓ + 1) ω ≤
        max (cnt (armAt ℓ ω) ℓ ω)
          (priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω)) ∧
      (dexpSixteen.t (ℓ + 1) : ℝ) ≤ 2 * cnt (!(armAt ℓ ω)) (ℓ + 1) ω := by
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure priceAlg
    (Environment.bandit (gaussianBandit μ 1))).action_ae_all_eq_deterministic] with ω hω ℓ hQ
  have hrule : ∀ n, dexpSixteen.t ℓ ≤ n → n < dexpSixteen.t (ℓ + 1) → IT.action n ω =
      if pullCount IT.action (armAt ℓ ω) n ω <
          priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω)
        then armAt ℓ ω else !(armAt ℓ ω) := by
    intro n h1 h2
    have hN : HY.count (history IT.obs IT.action IT.feedback n ω) (dexpSixteen.t ℓ) =
        fun c ↦ pullCount IT.action c (dexpSixteen.t ℓ) ω := funext fun c ↦ HY.count_history h1 c
    have hm : HY.pseudoMean 0 (history IT.obs IT.action IT.feedback n ω) (dexpSixteen.t ℓ) =
        emp ℓ ω := funext fun c ↦ by
      rw [HY.pseudoMean, HY.sum_ind_mul_feedback_history h1, HY.count_history h1, add_zero]
      rfl
    rw [hω n]
    simp only [priceNext, (dexpSixteen.batchOf_eq_iff).mpr ⟨h1, h2⟩, Nat.add_sub_cancel, hN, hm,
      ← pullCount_eq_pullCount']
  have h8 := eight_mul_t_le ℓ
  obtain ⟨h1, h2⟩ := pullCount_raise (dexpSixteen.strictMono.monotone (Nat.le_add_right ℓ 1)) hrule
  have h3 := pullCount_add_not (A := IT.action) (armAt ℓ ω) (dexpSixteen.t (ℓ + 1)) ω
  have h4 := pullCount_le (A := IT.action) (armAt ℓ ω) (dexpSixteen.t ℓ) ω
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (by omega : _ ≤ pullCount IT.action (armAt ℓ ω) (dexpSixteen.t (ℓ + 1)) ω)
  · exact_mod_cast h1
  · exact_mod_cast (by omega :
      _ ≤ 2 * pullCount IT.action (!(armAt ℓ ω)) (dexpSixteen.t (ℓ + 1)) ω)

/-- The ranks from which the quotas are ordered and small. -/
lemma eventually_large : ∀ᶠ ℓ in atTop, 1 ≤ ℓ ∧ 32 ≤ dexpSixteen.logEnd ℓ ∧
    2 * (dexpSixteen.logEnd ℓ ^ 2 + 1) ≤ dexpSixteen.t ℓ := by
  have h1 := ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num : (0 : ℝ) < 1 / 4)).and
    (eventually_ge_atTop (4 : ℝ))
  filter_upwards [eventually_ge_atTop 1, dexpSixteen.tendsto_logEnd_atTop.eventually_ge_atTop 32,
    (tendsto_natCast_atTop_atTop.comp dexpSixteen.strictMono.tendsto_atTop).eventually h1]
    with ℓ h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  obtain ⟨h3, h4⟩ := h3
  simp only [Function.comp_apply, id, Real.norm_eq_abs, abs_pow, sq_abs] at h3 h4
  rw [abs_of_nonneg (by linarith)] at h3
  rw [Grid.logEnd]
  linarith

/-- The facts on the counts that the analysis uses, for a rank `ℓ` such that `ℓ + 1` is large. -/
structure GoodRank (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : Prop where
  /-- `false` has at least `32 L'` pulls. -/
  le_false : 32 * dexpSixteen.logEnd (ℓ + 1) ≤ cnt false (ℓ + 1) ω
  /-- `true` has at least `L' ^ 2` pulls. -/
  le_true : dexpSixteen.logEnd (ℓ + 1) ^ 2 ≤ cnt true (ℓ + 1) ω
  /-- `false` has fewer than `L' ^ 2` pulls only after data that look like `(0, 1/2)`. -/
  looksLike : cnt false (ℓ + 1) ω < dexpSixteen.logEnd (ℓ + 1) ^ 2 →
    LooksLike (dexpSixteen.logEnd ℓ) (emp ℓ ω)
  /-- The new pulls of `false`, after data that look like `(0, 1/2)`. -/
  false_le_of_looksLike : LooksLike (dexpSixteen.logEnd ℓ) (emp ℓ ω) →
    cnt false (ℓ + 1) ω ≤ max (cnt false ℓ ω) (32 * dexpSixteen.logEnd (ℓ + 1) + 1)
  /-- The new pulls of the raised arm. -/
  arm_le : cnt (armAt ℓ ω) (ℓ + 1) ω ≤ cnt (armAt ℓ ω) ℓ ω + (dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1)

lemma ae_goodRank (μ : Bool → ℝ) : ∀ᵐ ω ∂(priceLaw μ), ∀ ℓ, 32 ≤ dexpSixteen.logEnd (ℓ + 1) →
    2 * (dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1) ≤ dexpSixteen.t (ℓ + 1) → GoodRank ℓ ω := by
  filter_upwards [ae_counts μ] with ω hω ℓ hL ht
  have hLq : 32 * dexpSixteen.logEnd (ℓ + 1) ≤ dexpSixteen.logEnd (ℓ + 1) ^ 2 := by nlinarith
  have hc1 := Nat.le_ceil (32 * dexpSixteen.logEnd (ℓ + 1))
  have hc2 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 32 * dexpSixteen.logEnd (ℓ + 1))).le
  have hc3 := Nat.le_ceil (dexpSixteen.logEnd (ℓ + 1) ^ 2)
  have hc4 := (Nat.ceil_lt_add_one (sq_nonneg (dexpSixteen.logEnd (ℓ + 1)))).le
  have hQ : (priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω) : ℝ) ≤
      dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1 := by
    unfold priceQuota
    split_ifs <;> linarith
  obtain ⟨h1, h2, h3⟩ := hω ℓ (by
    have : (2 : ℝ) * priceQuota (dexpSixteen.logEnd ℓ) (dexpSixteen.logEnd (ℓ + 1)) (emp ℓ ω) ≤
        dexpSixteen.t (ℓ + 1) := by
      linarith
    exact_mod_cast this)
  have h0 : (0 : ℝ) ≤ cnt (armAt ℓ ω) ℓ ω := Nat.cast_nonneg _
  have harm : cnt (armAt ℓ ω) (ℓ + 1) ω ≤
      cnt (armAt ℓ ω) ℓ ω + (dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1) :=
    h2.trans (max_le (by nlinarith) (by linarith))
  by_cases hl : LooksLike (dexpSixteen.logEnd ℓ) (emp ℓ ω)
  · have hb : armAt ℓ ω = false := ite_eq_left (Or.inl hl)
    rw [priceQuota, ite_eq_left hl, hb] at h1 h2
    rw [hb, Bool.not_false] at h3
    exact ⟨by linarith, by linarith, fun _ ↦ hl,
      fun _ ↦ h2.trans (max_le_max le_rfl hc2), harm⟩
  · rw [priceQuota, ite_eq_right hl] at h1
    have h4 : dexpSixteen.logEnd (ℓ + 1) ^ 2 ≤ cnt false (ℓ + 1) ω ∧
        dexpSixteen.logEnd (ℓ + 1) ^ 2 ≤ cnt true (ℓ + 1) ω := by
      cases hb : armAt ℓ ω <;> rw [hb] at h1 h3 <;>
        simp only [Bool.not_false, Bool.not_true] at h3 <;> constructor <;> linarith
    exact ⟨by linarith [h4.1], h4.2, fun h ↦ absurd h4.1 (not_le.mpr h), fun h ↦ absurd h hl, harm⟩

/-! ### The probabilities of the errors -/

/-- The arm `c` looks at least as good as the other one, although both have at least `L ^ 2`
pulls. -/
def wrongSet (c : Bool) (ℓ : ℕ) : Set (ℕ → Round Unit Bool ℝ) :=
  {ω | dexpSixteen.logEnd ℓ ^ 2 ≤ cnt c ℓ ω ∧ dexpSixteen.logEnd ℓ ^ 2 ≤ cnt (!c) ℓ ω ∧
    emp ℓ ω (!c) ≤ emp ℓ ω c}

/-- The data at `t_ℓ` look like `(0, 1/2)`. -/
def looksSet (ℓ : ℕ) : Set (ℕ → Round Unit Bool ℝ) :=
  {ω | LooksLike (dexpSixteen.logEnd ℓ) (emp ℓ ω)}

lemma integrable_cnt (μ : Bool → ℝ) (c : Bool) (ℓ : ℕ) : Integrable (cnt c ℓ) (priceLaw μ) :=
  integrable_pullCount (fun n ↦ IT.measurable_action n) c _

/-- A wrong order of the empirical means costs a bounded number of pulls. -/
lemma t_mul_wrongSet_le {μ : Bool → ℝ} {c : Bool} (hc : μ c < μ !c) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    dexpSixteen.t (ℓ + 1) * (priceLaw μ).real (wrongSet c ℓ) ≤
      2 * Real.exp (8 / (μ (!c) - μ c) ^ 2) := by
  set y := μ (!c) - μ c with hy
  have hy0 : 0 < y := sub_pos.mpr hc
  have hL : 0 < dexpSixteen.logEnd ℓ := dexpSixteen.logEnd_pos hℓ
  have h1 := measureReal_deviation_le priceAlg μ c (dexpSixteen.t ℓ) (s := 1) (by norm_num)
    (pow_pos hL 2) (by positivity : 0 ≤ y / 2)
  have h2 := measureReal_deviation_le priceAlg μ (!c) (dexpSixteen.t ℓ) (s := -1) (by norm_num)
    (pow_pos hL 2) (by positivity : 0 ≤ y / 2)
  have h3 : (priceLaw μ).real (wrongSet c ℓ) ≤
      2 * Real.exp (-(dexpSixteen.logEnd ℓ ^ 2 * (y / 2) ^ 2 / 2)) := by
    rw [two_mul]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))
    rintro ω ⟨h3, h4, h5⟩
    rcases le_total (y / 2) (emp ℓ ω c - μ c) with h | h
    · exact Or.inl ⟨h3, by simpa using h⟩
    · exact Or.inr ⟨h4, by simp only [emp] at h h5 ⊢; linarith⟩
  calc _ ≤ Real.exp (2 * dexpSixteen.logEnd ℓ) *
          (2 * Real.exp (-(dexpSixteen.logEnd ℓ ^ 2 * (y / 2) ^ 2 / 2))) := by
        rw [← show dexpSixteen.logEnd (ℓ + 1) = 2 * dexpSixteen.logEnd ℓ from log_t_succ hℓ,
          dexpSixteen.exp_logEnd (by omega)]
        gcongr
    _ = 2 * Real.exp (2 * dexpSixteen.logEnd ℓ +
          -(dexpSixteen.logEnd ℓ ^ 2 * (y / 2) ^ 2 / 2)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        gcongr
        have h6 : 8 / y ^ 2 -
            (2 * dexpSixteen.logEnd ℓ + -(dexpSixteen.logEnd ℓ ^ 2 * (y / 2) ^ 2 / 2)) =
              (y * dexpSixteen.logEnd ℓ - 8 / y) ^ 2 / 8 := by field_simp; ring
        have : 0 ≤ (y * dexpSixteen.logEnd ℓ - 8 / y) ^ 2 / 8 := by positivity
        linarith

lemma tendsto_tol : Tendsto (fun ℓ ↦ tol (dexpSixteen.logEnd ℓ)) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp dexpSixteen.tendsto_logEnd_atTop))

/-- When `false` is optimal, data that look like `(0, 1/2)` cost a bounded number of pulls, even
over the next two batches: `t_{ℓ+2} = exp (4 L)`. -/
lemma exists_looksSet_le {μ : Bool → ℝ} (h : μ true < μ false) :
    ∃ C, ∀ᶠ ℓ in atTop,
      Real.exp (4 * dexpSixteen.logEnd ℓ) * (priceLaw μ).real (looksSet ℓ) ≤ C := by
  have hgood : ∀ᶠ ℓ in atTop, 32 ≤ dexpSixteen.logEnd ℓ ∧
      ∀ᵐ ω ∂(priceLaw μ), 32 * dexpSixteen.logEnd ℓ ≤ cnt false ℓ ω ∧
        dexpSixteen.logEnd ℓ ^ 2 ≤ cnt true ℓ ω := by
    filter_upwards [eventually_large] with ℓ ⟨h1, h2, h3⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    refine ⟨h2, ?_⟩
    filter_upwards [ae_goodRank μ] with ω hω
    exact ⟨(hω k h2 h3).le_false, (hω k h2 h3).le_true⟩
  rcases lt_or_ge (1 / 2) (μ false) with hf | hf
  · -- the empirical mean of `false` is below its mean by at least `1/2`
    refine ⟨1, ?_⟩
    filter_upwards [hgood, tendsto_tol.eventually_le_const (sub_pos.mpr hf)] with ℓ ⟨h1, h2⟩ h3
    have h4 := measureReal_deviation_le priceAlg μ false (dexpSixteen.t ℓ) (s := -1) (by norm_num)
      (by linarith : 0 < 32 * dexpSixteen.logEnd ℓ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h5 : (priceLaw μ).real (looksSet ℓ) ≤ Real.exp (-(4 * dexpSixteen.logEnd ℓ)) := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans (h4.trans_eq ?_)
      · filter_upwards [h2] with ω h6 h7
        refine ⟨h6.1, ?_⟩
        have := h7.1
        simp only [emp] at this
        linarith
      · congr 1; ring
    calc _ ≤ Real.exp (4 * dexpSixteen.logEnd ℓ) * Real.exp (-(4 * dexpSixteen.logEnd ℓ)) := by
          gcongr
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · -- the empirical mean of `true` is above its mean by at least `y`
    set y := (1 / 2 - μ true) / 2 with hy
    have hy0 : 0 < y := by linarith
    refine ⟨Real.exp (8 / y ^ 2), ?_⟩
    filter_upwards [hgood, tendsto_tol.eventually_le_const hy0] with ℓ ⟨h1, h2⟩ h3
    have h4 := measureReal_deviation_le priceAlg μ true (dexpSixteen.t ℓ) (s := 1) (by norm_num)
      (by positivity : 0 < dexpSixteen.logEnd ℓ ^ 2) hy0.le
    have h5 : (priceLaw μ).real (looksSet ℓ) ≤
        Real.exp (-(dexpSixteen.logEnd ℓ ^ 2 * y ^ 2 / 2)) := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans h4
      filter_upwards [h2] with ω h6 h7
      refine ⟨h6.2, ?_⟩
      have := h7.2
      simp only [emp] at this
      linarith
    calc _ ≤ Real.exp (4 * dexpSixteen.logEnd ℓ) *
            Real.exp (-(dexpSixteen.logEnd ℓ ^ 2 * y ^ 2 / 2)) := by
          gcongr
      _ = Real.exp (4 * dexpSixteen.logEnd ℓ + -(dexpSixteen.logEnd ℓ ^ 2 * y ^ 2 / 2)) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := by
        gcongr
        have h6 : 8 / y ^ 2 - (4 * dexpSixteen.logEnd ℓ + -(dexpSixteen.logEnd ℓ ^ 2 * y ^ 2 / 2)) =
            (y * dexpSixteen.logEnd ℓ - 4 / y) ^ 2 / 2 := by field_simp; ring
        have : 0 ≤ (y * dexpSixteen.logEnd ℓ - 4 / y) ^ 2 / 2 := by positivity
        linarith

/-! ### Consistency -/

/-- One step of the recursions on the expected counts. The events need not be measurable. -/
lemma integral_le_add_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {E F : Set Ω} {v p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ᵐ ω ∂P, Y ω ≤ X ω + v + (E.indicator (fun _ ↦ p) ω + F.indicator (fun _ ↦ q) ω)) :
    ∫ ω, Y ω ∂P ≤ ∫ ω, X ω ∂P + v + (p * P.real E + q * P.real F) := by
  have h1 := Incognita.P012.integral_le_of_ae_le_sum_indicator (hY.sub hX) (c := v) (s := {0})
    (v := fun _ ↦ p) (w := fun _ ↦ q) (F := fun _ ↦ E) (W := fun _ ↦ F) (fun _ ↦ hp) (fun _ ↦ hq)
    (by filter_upwards [h] with ω hω
        simp only [Finset.sum_singleton, Pi.sub_apply]
        linarith)
  simp only [Finset.sum_singleton, Pi.sub_apply] at h1
  rw [integral_sub hY hX] at h1
  linarith

/-- A sequence that grows by at most `2 L_{ℓ+1}² + C` at each rank is `O(L_ℓ²) = o(t_ℓ ^ p)`. -/
lemma tendsto_div_rpow_of_step {u : ℕ → ℝ} (hu : ∀ ℓ, 0 ≤ u ℓ) {C : ℝ}
    (h : ∀ᶠ ℓ in atTop, u (ℓ + 1) ≤ u ℓ + 2 * dexpSixteen.logEnd (ℓ + 1) ^ 2 + C)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ℓ ↦ u ℓ / (dexpSixteen.t ℓ : ℝ) ^ p) atTop (nhds 0) := by
  obtain ⟨ℓ₀, h0⟩ := eventually_atTop.mp (h.and eventually_large)
  set B := max (u ℓ₀) (8 + |C|)
  have hB : ∀ ℓ, ℓ₀ ≤ ℓ → u ℓ ≤ B * dexpSixteen.logEnd ℓ ^ 2 := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base =>
      have h1 := (h0 ℓ₀ le_rfl).2.2.1
      have h2 := le_max_left (u ℓ₀) (8 + |C|)
      have h3 : (1 : ℝ) ≤ dexpSixteen.logEnd ℓ₀ ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [hu ℓ₀]
    | succ ℓ hℓ ih =>
      obtain ⟨h1, h2, h3, -⟩ := h0 ℓ hℓ
      have h4 : (1 : ℝ) ≤ dexpSixteen.logEnd ℓ ^ 2 := one_le_pow₀ (by linarith)
      have h5 : dexpSixteen.logEnd (ℓ + 1) ^ 2 = 4 * dexpSixteen.logEnd ℓ ^ 2 := by
        rw [show dexpSixteen.logEnd (ℓ + 1) = 2 * dexpSixteen.logEnd ℓ from log_t_succ h2]; ring
      have h6 := mul_le_mul_of_nonneg_right (le_max_right (u ℓ₀) (8 + |C|))
        (sq_nonneg (dexpSixteen.logEnd ℓ))
      rw [h5] at h1 ⊢
      nlinarith [le_abs_self C, abs_nonneg C]
  have hlim : Tendsto (fun ℓ ↦ B * (dexpSixteen.logEnd ℓ ^ 2 / (dexpSixteen.t ℓ : ℝ) ^ p)) atTop
      (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 2 hp).tendsto_div_nhds_zero
    have h2 := (h1.comp (tendsto_natCast_atTop_atTop.comp
      dexpSixteen.strictMono.tendsto_atTop)).const_mul B
    rw [mul_zero] at h2
    exact h2.congr fun ℓ ↦ by simp [Grid.logEnd]
  refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ div_nonneg (hu ℓ) (by positivity)) ?_ hlim
  filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ
  rw [← mul_div_assoc]
  gcongr
  exact hB ℓ hℓ

/-- At a rank where the data do not look like `(0, 1/2)`, neither at `t_ℓ` nor at the previous end,
the raised arm is the one with the smaller empirical mean, and both arms have at least `L ^ 2`
pulls. -/
lemma armAt_cases {ℓ : ℕ} {ω : ℕ → Round Unit Bool ℝ} (h : GoodRank ℓ ω) :
    ω ∈ looksSet (ℓ + 1) ∨
      (armAt (ℓ + 1) ω = false ∧ ω ∈ looksSet ℓ) ∨ ω ∈ wrongSet (!(armAt (ℓ + 1) ω)) (ℓ + 1) := by
  by_cases h1 : LooksLike (dexpSixteen.logEnd (ℓ + 1)) (emp (ℓ + 1) ω)
  · exact Or.inl h1
  by_cases h2 : cnt false (ℓ + 1) ω < dexpSixteen.logEnd (ℓ + 1) ^ 2
  · exact Or.inr (Or.inl ⟨ite_eq_left (Or.inr (Or.inl h2)), h.looksLike h2⟩)
  refine Or.inr (Or.inr ?_)
  by_cases h3 : emp (ℓ + 1) ω false < emp (ℓ + 1) ω true
  · have hb : armAt (ℓ + 1) ω = false := ite_eq_left (Or.inr (Or.inr h3))
    rw [hb]
    exact ⟨h.le_true, not_lt.mp h2, h3.le⟩
  · have hb : armAt (ℓ + 1) ω = true := ite_eq_right (by
      rintro (h4 | h4 | h4)
      exacts [h1 h4, h2 h4, h3 h4])
    rw [hb]
    exact ⟨not_lt.mp h2, h.le_true, not_lt.mp h3⟩

lemma cnt_le_t (c : Bool) (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : cnt c ℓ ω ≤ dexpSixteen.t ℓ :=
  Nat.cast_le.mpr (pullCount_le _ _ _)

lemma cnt_nonneg (c : Bool) (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : 0 ≤ cnt c ℓ ω :=
  Nat.cast_nonneg _

/-- The step of the recursion on the expected count of a sub-optimal arm. -/
lemma exists_integral_cnt_succ_le {μ : Bool → ℝ} {c : Bool} (hc : μ c < μ !c) :
    ∃ C, ∀ᶠ ℓ in atTop, ∫ ω, cnt c (ℓ + 1) ω ∂(priceLaw μ) ≤
      ∫ ω, cnt c ℓ ω ∂(priceLaw μ) + 2 * dexpSixteen.logEnd (ℓ + 1) ^ 2 + C := by
  have hlarge := (tendsto_add_atTop_nat 1).eventually eventually_large
  cases c with
  | false =>
    refine ⟨2 * Real.exp (8 / (μ (!false) - μ false) ^ 2), ?_⟩
    filter_upwards [eventually_large, hlarge] with ℓ ⟨h1, h1', h1''⟩ ⟨_, h2, h3⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    refine (integral_le_add_indicator (integrable_cnt μ false (k + 1))
      (integrable_cnt μ false (k + 1 + 1)) (E := wrongSet false (k + 1)) (F := ∅)
      (v := 2 * dexpSixteen.logEnd (k + 1 + 1) ^ 2)
      (Nat.cast_nonneg (dexpSixteen.t (k + 1 + 1))) le_rfl ?_).trans ?_
    · filter_upwards [ae_goodRank μ] with ω hω
      have hg := hω (k + 1) h2 h3
      have h0 := cnt_nonneg false (k + 1) ω
      have hi := Set.indicator_nonneg (s := wrongSet false (k + 1))
        (f := fun _ ↦ (dexpSixteen.t (k + 1 + 1) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) ω
      rw [Set.indicator_empty, add_zero]
      by_cases hl : LooksLike (dexpSixteen.logEnd (k + 1)) (emp (k + 1) ω)
      · have := (hg.false_le_of_looksLike hl).trans (max_le_add_of_nonneg h0 (by linarith))
        nlinarith
      cases hb : armAt (k + 1) ω with
      | false => have h4 := hg.arm_le; rw [hb] at h4; nlinarith
      | true =>
        rcases armAt_cases (hω k h1' h1'') with h | h | h
        · exact absurd h hl
        · simp [hb] at h
        · rw [hb, Bool.not_true] at h
          rw [Set.indicator_of_mem h]
          nlinarith [cnt_le_t false (k + 1 + 1) ω]
    · have h4 := t_mul_wrongSet_le hc h1
      rw [zero_mul, add_zero]
      linarith
  | true =>
    obtain ⟨C, hC⟩ := exists_looksSet_le hc
    refine ⟨2 * Real.exp (8 / (μ (!true) - μ true) ^ 2) + (C + C), ?_⟩
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually (hC.and eventually_large), hC,
      eventually_large, hlarge] with ℓ ⟨h6, h7, _, _⟩ h8 ⟨h1, h1', h1''⟩ ⟨_, h2, h3⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.add_sub_cancel] at h6 h7
    refine (integral_le_add_indicator (integrable_cnt μ true (k + 1))
      (integrable_cnt μ true (k + 1 + 1)) (E := wrongSet true (k + 1))
      (F := looksSet (k + 1) ∪ looksSet k) (v := 2 * dexpSixteen.logEnd (k + 1 + 1) ^ 2)
      (Nat.cast_nonneg (dexpSixteen.t (k + 1 + 1))) (Nat.cast_nonneg (dexpSixteen.t (k + 1 + 1)))
      ?_).trans ?_
    · filter_upwards [ae_goodRank μ] with ω hω
      have h0 := cnt_nonneg true (k + 1) ω
      have hi1 := Set.indicator_nonneg (s := wrongSet true (k + 1))
        (f := fun _ ↦ (dexpSixteen.t (k + 1 + 1) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) ω
      have hi2 := Set.indicator_nonneg (s := looksSet (k + 1) ∪ looksSet k)
        (f := fun _ ↦ (dexpSixteen.t (k + 1 + 1) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) ω
      have h5 := cnt_le_t true (k + 1 + 1) ω
      cases hb : armAt (k + 1) ω with
      | true => have h4 := (hω (k + 1) h2 h3).arm_le; rw [hb] at h4; nlinarith
      | false =>
        have h : ω ∈ looksSet (k + 1) ∪ looksSet k ∨ ω ∈ wrongSet true (k + 1) := by
          rcases armAt_cases (hω k h1' h1'') with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h.2)
          · rw [hb, Bool.not_false] at h
            exact Or.inr h
        rcases h with h | h
        · rw [Set.indicator_of_mem h]
          nlinarith
        · rw [Set.indicator_of_mem h]
          nlinarith
    · have h4 := t_mul_wrongSet_le hc h1
      have hs : dexpSixteen.logEnd (k + 1 + 1) = 2 * dexpSixteen.logEnd (k + 1) := log_t_succ h1
      have hs' : dexpSixteen.logEnd (k + 1) = 2 * dexpSixteen.logEnd k := log_t_succ h7
      have h5 : (dexpSixteen.t (k + 1 + 1) : ℝ) = Real.exp (4 * dexpSixteen.logEnd k) := by
        rw [← dexpSixteen.exp_logEnd (by omega), hs, hs']
        ring_nf
      have h9 : (dexpSixteen.t (k + 1 + 1) : ℝ) ≤ Real.exp (4 * dexpSixteen.logEnd (k + 1)) := by
        rw [← dexpSixteen.exp_logEnd (by omega), hs]
        exact Real.exp_le_exp.mpr (by linarith)
      have h10 : dexpSixteen.t (k + 1 + 1) *
          (priceLaw μ).real (looksSet (k + 1) ∪ looksSet k) ≤ C + C := by
        refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (Nat.cast_nonneg _)).trans ?_
        rw [mul_add]
        refine add_le_add ((mul_le_mul_of_nonneg_right h9 measureReal_nonneg).trans h8) ?_
        rw [h5]
        exact h6
      linarith

/-- The learner is consistent on the Gaussian instances with means in `[0, 1]`. -/
theorem isConsistentAtBatchEnds_priceAlg : IsConsistentAtBatchEnds priceAlg dexpSixteen
    (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) := by
  rintro _ ⟨μ, hμ, rfl⟩ _ c hc p hp
  rw [gap_meanBandit fun b ↦ by simp] at hc
  obtain ⟨-, h1⟩ := iSup_eq_not (sub_pos.mp hc)
  obtain ⟨C, hC⟩ := exists_integral_cnt_succ_le h1
  simpa only [meanBandit_gaussianReal] using tendsto_div_rpow_of_step
    (fun ℓ ↦ integral_nonneg fun ω ↦ cnt_nonneg c ℓ ω) hC hp

/-! ### The constant at the instance `(0, 1/2)` -/

/-- Under the instance `(0, 1/2)`, the data that do not look like it cost a bounded number of
pulls. -/
lemma sq_mul_compl_looksSet_le {μ : Bool → ℝ} (h0 : μ false = 0) (h1 : μ true = 1 / 2) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hL : 32 ≤ dexpSixteen.logEnd ℓ) (hcnt : ∀ᵐ ω ∂(priceLaw μ),
      32 * dexpSixteen.logEnd ℓ ≤ cnt false ℓ ω ∧ dexpSixteen.logEnd ℓ ^ 2 ≤ cnt true ℓ ω) :
    (dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1) * (priceLaw μ).real (looksSet ℓ)ᶜ ≤ 194 := by
  set y := √(dexpSixteen.logEnd ℓ) with hy
  have hy2 : y ^ 2 = dexpSixteen.logEnd ℓ := Real.sq_sqrt (by linarith)
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have htol : tol (dexpSixteen.logEnd ℓ) ^ 2 = y⁻¹ := by
    rw [tol, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have htol0 : 0 ≤ tol (dexpSixteen.logEnd ℓ) := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h2 := measureReal_deviation_le priceAlg μ false (dexpSixteen.t ℓ) (s := 1) (by norm_num)
    (by linarith : 0 < 32 * dexpSixteen.logEnd ℓ) htol0
  have h3 := measureReal_deviation_le priceAlg μ true (dexpSixteen.t ℓ) (s := -1) (by norm_num)
    (by positivity : 0 < dexpSixteen.logEnd ℓ ^ 2) htol0
  have e1 : 32 * dexpSixteen.logEnd ℓ * tol (dexpSixteen.logEnd ℓ) ^ 2 / 2 = 16 * y := by
    rw [htol, ← hy2]; field_simp; ring
  have e2 : 16 * y ≤ dexpSixteen.logEnd ℓ ^ 2 * tol (dexpSixteen.logEnd ℓ) ^ 2 / 2 := by
    have : dexpSixteen.logEnd ℓ ^ 2 * tol (dexpSixteen.logEnd ℓ) ^ 2 / 2 = y * y ^ 2 / 2 := by
      rw [htol, ← hy2]; field_simp
    rw [this, hy2]
    nlinarith
  have h4 : (priceLaw μ).real (looksSet ℓ)ᶜ ≤ 2 * Real.exp (-(16 * y)) := by
    rw [two_mul]
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
      ((measureReal_union_le _ _).trans (add_le_add (h2.trans_eq (by rw [e1]))
        (h3.trans (Real.exp_le_exp.mpr (neg_le_neg e2)))))
    filter_upwards [hcnt] with ω h5 h6
    by_cases h7 : emp ℓ ω false ≤ tol (dexpSixteen.logEnd ℓ)
    · have h8 : ¬ 1 / 2 - tol (dexpSixteen.logEnd ℓ) ≤ emp ℓ ω true := fun h ↦ h6 ⟨h7, h⟩
      refine Or.inr ⟨h5.2, ?_⟩
      rw [h1]
      simp only [emp] at h8
      linarith
    · refine Or.inl ⟨h5.1, ?_⟩
      rw [h0]
      simp only [emp] at h7
      linarith
  have h5 : dexpSixteen.logEnd ℓ ^ 2 ≤ 24 * Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy0.le 4
    rw [← hy2, ← pow_mul]
    norm_num [Nat.factorial] at this ⊢
    linarith
  have h6 : Real.exp y * Real.exp (-(16 * y)) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h7 : Real.exp (-(16 * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h8 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(16 * y))).le
  calc _ ≤ (dexpSixteen.logEnd (ℓ + 1) ^ 2 + 1) * (2 * Real.exp (-(16 * y))) := by gcongr
    _ = 8 * (dexpSixteen.logEnd ℓ ^ 2 * Real.exp (-(16 * y))) + 2 * Real.exp (-(16 * y)) := by
      rw [show dexpSixteen.logEnd (ℓ + 1) = 2 * dexpSixteen.logEnd ℓ from log_t_succ hℓ]; ring
    _ ≤ 194 := by linarith

/-- The excess of the count of `false` at `t_ℓ` over `32 L + 1`. -/
noncomputable def excess (ℓ : ℕ) (ω : ℕ → Round Unit Bool ℝ) : ℝ :=
  max (cnt false ℓ ω - (32 * dexpSixteen.logEnd ℓ + 1)) 0

lemma integrable_excess (μ : Bool → ℝ) (ℓ : ℕ) : Integrable (excess ℓ) (priceLaw μ) :=
  ((integrable_cnt μ false ℓ).sub (integrable_const _)).pos_part

/-- Under the instance `(0, 1/2)`, the expected excess grows by a bounded number at each rank. -/
lemma exists_integral_excess_succ_le {μ : Bool → ℝ} (h0 : μ false = 0) (h1 : μ true = 1 / 2) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ ℓ in atTop,
      ∫ ω, excess (ℓ + 1) ω ∂(priceLaw μ) ≤ ∫ ω, excess ℓ ω ∂(priceLaw μ) + C := by
  have hc : μ false < μ !false := by rw [Bool.not_false, h0, h1]; norm_num
  refine ⟨194 + 2 * Real.exp (8 / (μ (!false) - μ false) ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_large, (tendsto_add_atTop_nat 1).eventually eventually_large]
    with ℓ ⟨h2, h2', h2''⟩ ⟨_, h3, h3'⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h2
  refine (integral_le_add_indicator (integrable_excess μ (k + 1)) (integrable_excess μ _)
    (E := (looksSet (k + 1))ᶜ) (F := wrongSet false (k + 1)) (v := 0)
    (by positivity : 0 ≤ dexpSixteen.logEnd (k + 1 + 1) ^ 2 + 1)
    (Nat.cast_nonneg (dexpSixteen.t (k + 1 + 1))) ?_).trans ?_
  · filter_upwards [ae_goodRank μ] with ω hω
    have hg := hω (k + 1) h3 h3'
    have hi1 := Set.indicator_nonneg (s := (looksSet (k + 1))ᶜ)
      (f := fun _ ↦ dexpSixteen.logEnd (k + 1 + 1) ^ 2 + 1) (fun _ _ ↦ by positivity) ω
    have hi2 := Set.indicator_nonneg (s := wrongSet false (k + 1))
      (f := fun _ ↦ (dexpSixteen.t (k + 1 + 1) : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) ω
    have hLL : dexpSixteen.logEnd (k + 1 + 1) = 2 * dexpSixteen.logEnd (k + 1) := log_t_succ h2
    have hw0 : 0 ≤ excess (k + 1) ω := le_max_right _ _
    have hw1 : cnt false (k + 1) ω - (32 * dexpSixteen.logEnd (k + 1) + 1) ≤ excess (k + 1) ω :=
      le_max_left _ _
    refine max_le ?_ (by linarith)
    by_cases hl : ω ∈ looksSet (k + 1)
    · rcases le_max_iff.mp (hg.false_le_of_looksLike hl) with h5 | h5 <;> linarith
    rw [Set.indicator_of_mem (Set.mem_compl hl)]
    cases hb : armAt (k + 1) ω with
    | false => have h4 := hg.arm_le; rw [hb] at h4; linarith
    | true =>
      rcases armAt_cases (hω k h2' h2'') with h | h | h
      · exact absurd h hl
      · simp [hb] at h
      · rw [hb, Bool.not_true] at h
        rw [Set.indicator_of_mem h]
        nlinarith [cnt_le_t false (k + 1 + 1) ω]
  · have h4 := t_mul_wrongSet_le hc h2
    have h5 := sq_mul_compl_looksSet_le h0 h1 h2 h2' (by
      filter_upwards [ae_goodRank μ] with ω hω
      exact ⟨(hω k h2' h2'').le_false, (hω k h2' h2'').le_true⟩)
    linarith

/-- **The constant of the learner**: at the instance `(0, 1/2)`, where `Δ = 1/2` and `x = 2`, the
upper limit of `E[N_false(t_ℓ)] / log t_ℓ` is at most `32 = 2 x² / Δ²`. -/
theorem eventually_integral_div_log_lt {μ : Bool → ℝ} (h0 : μ false = 0) (h1 : μ true = 1 / 2)
    {b : ℝ} (hb : 32 < b) : ∀ᶠ ℓ in atTop,
      (∫ ω, cnt false ℓ ω ∂(priceLaw μ)) / dexpSixteen.logEnd ℓ < b := by
  obtain ⟨C, hC, hev⟩ := exists_integral_excess_succ_le h0 h1
  obtain ⟨ℓ₀, hstep⟩ := eventually_atTop.mp hev
  have hbound : ∀ ℓ, ℓ₀ ≤ ℓ →
      ∫ ω, excess ℓ ω ∂(priceLaw μ) ≤ ∫ ω, excess ℓ₀ ω ∂(priceLaw μ) + C * ℓ := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base => linarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) ℓ₀)]
    | succ ℓ hℓ ih => push_cast; linarith [hstep ℓ hℓ]
  set D := ∫ ω, excess ℓ₀ ω ∂(priceLaw μ) + 1
  -- the excess is `O(ℓ) = o(2 ^ ℓ)`, and `2 ^ ℓ ≤ L`
  have hlim : Tendsto (fun ℓ : ℕ ↦ D * ((ℓ : ℝ) ^ 0 / 2 ^ ℓ) + C * ((ℓ : ℝ) ^ 1 / 2 ^ ℓ)) atTop
      (nhds 0) := by
    have h2 := (tendsto_pow_const_div_const_pow_of_one_lt 0 (one_lt_two (α := ℝ))).const_mul D
    have h3 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).const_mul C
    simpa only [mul_zero, add_zero] using h2.add h3
  filter_upwards [eventually_ge_atTop ℓ₀, eventually_ge_atTop 1,
    hlim.eventually_lt_const (sub_pos.mpr hb)] with ℓ h2 h3 h4
  have hL : 2 ^ ℓ ≤ dexpSixteen.logEnd ℓ := (log_t_bounds h3).1
  have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hle : ∫ ω, cnt false ℓ ω ∂(priceLaw μ) ≤ 32 * dexpSixteen.logEnd ℓ + (D + C * ℓ) := by
    have h5 : ∫ ω, cnt false ℓ ω ∂(priceLaw μ) ≤
        ∫ ω, (excess ℓ ω + (32 * dexpSixteen.logEnd ℓ + 1)) ∂(priceLaw μ) :=
      integral_mono (integrable_cnt μ false ℓ)
        ((integrable_excess μ ℓ).add (integrable_const _)) fun ω ↦ by
          have : cnt false ℓ ω - (32 * dexpSixteen.logEnd ℓ + 1) ≤ excess ℓ ω := le_max_left _ _
          linarith
    rw [integral_add (integrable_excess μ ℓ) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h5
    linarith [hbound ℓ h2]
  have h6 : D + C * ℓ < (b - 32) * 2 ^ ℓ := by
    have h7 := mul_lt_mul_of_pos_right h4 hp
    have h8 : (D * ((ℓ : ℝ) ^ 0 / 2 ^ ℓ) + C * ((ℓ : ℝ) ^ 1 / 2 ^ ℓ)) * 2 ^ ℓ = D + C * ℓ := by
      field_simp
    rwa [h8] at h7
  rw [div_lt_iff₀ (hp.trans_le hL)]
  nlinarith [mul_le_mul_of_nonneg_left hL (sub_pos.mpr hb).le]

end Incognita.P015
