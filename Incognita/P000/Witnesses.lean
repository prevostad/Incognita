/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.Witnesses
public import Incognita.P000.UpperBound
public import Incognita.P000.Tools
public import Incognita.BatchedBandits.HY.Ranks.XOne
public import Incognita.BatchedBandits.HY.Run
public import Incognita.BatchedBandits.HY.XSup
public import Incognita.BatchedBandits.StackEvents
public import LMLExplore.Bandits.AsymptoticOptimality
public import LMLExplore.SequentialLearning.Environments.OfSeq
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # Joint satisfiability of the hypotheses of the frozen statements of P000

For each frozen statement `Incognita.Statements.P000.<name>`, the lemma
`Incognita.P000.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. The arms are `Bool` (two arms, `K = 2`); the instance is the Bernoulli instance
`(Ber(0.7), Ber(0.5))` of `Incognita.P006.example_instance` (arm `false` is sub-optimal); the grid
is the sequential grid `𝖲_2`, whose ratios tend to `x = 1`.

The lower bounds assume a batched learner consistent on `𝒫`. The witness is LMLExplore's KL-UCB
`klucb`, consistent on the bandits with rewards in `[0, 1]` (`KLUCB.isConsistent`), hence at the
batch ends of every grid; on `𝖲_2` it is batched (`klucb_isBatched_sequential_two`): its first
batch is the rounds `0` and `1`, and at the round `1` the only arm of index `⊤` is the arm not
pulled at the round `0`, so KL-UCB ignores the reward of the round `0` there.

The lemmas of the tools appendix (`lem:primal` to `lem:chain`) are witnessed by Dirac laws on
`[0, 1]`, small constants, and, for the i.i.d. sequences, the coordinates of the infinite product
`infinitePi (fun _ ↦ ν)` on `ℕ → ℝ` (`iid_coord`).

No witness is given with a limit `x > 1`: it would need a batched learner consistent on `𝒫` on a
grid with `x > 1`, which is what Theorem `thm:upper` provides (HY). Theorem `thm:lower`(ii) is
contained in the statements of Theorem `thm:main`(a), which hold for every `x ≥ 1`
(`lower_limsup`, `lower_liminf`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

open scoped unitInterval

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006

/-- The sequential grid `𝖲_2` for two arms. -/
noncomputable abbrev seqTwo : Grid (Fintype.card Bool) := Grid.sequential 2 max_two_card_bool_le

/-- The ratios of `𝖲_2` tend to `1`. -/
lemma tendsto_ratio_seqTwo : Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) :=
  Grid.tendsto_ratio_sequential _

/-- The Bernoulli family generating KL-UCB has finite upper confidence levels, so the KL-UCB index
of an arm is `⊤` exactly when the arm has not been pulled. -/
lemma klucbIndex_eq_top_iff {n : ℕ} (h : Hist Unit Bool ℝ n) (a : Bool) :
    klucbFamIndex (fun _ ↦ Ber((1 : ℝ), 0, unitInterval.sigmoid 0)) n h a = ⊤ ↔
      pullCount' n h a = 0 :=
  klucbFamIndex_eq_top_iff fun _ _ _ _ ↦ Measure.expFamilyUpper_ne_top_of_bddAbove
    (by rw [LMLExplore.expFamilyMeans_bernoulliMeasure_sigmoid]; exact bddAbove_Ioo)

lemma pullCount'_one_eq_zero_iff (h : Hist Unit Bool ℝ 1) (a : Bool) :
    pullCount' 1 h a = 0 ↔ (h 0).action ≠ a := by
  simp [pullCount', Finset.filter_eq_empty_iff]

/-- At the round `1`, KL-UCB pulls the arm not pulled at the round `0`. -/
lemma klucb_argmax_one (h : Hist Unit Bool ℝ 1) :
    argmax (fun a ↦ klucbFamIndex (fun _ ↦ Ber((1 : ℝ), 0, unitInterval.sigmoid 0)) 1 h a) =
      !(h 0).action := by
  set f := fun a ↦ klucbFamIndex (fun _ ↦ Ber((1 : ℝ), 0, unitInterval.sigmoid 0)) 1 h a
  have htop : f (!(h 0).action) = ⊤ :=
    (klucbIndex_eq_top_iff h _).mpr
      ((pullCount'_one_eq_zero_iff h _).mpr (by cases (h 0).action <;> simp))
  have hmax : f (argmax f) = ⊤ := by
    rw [argmax_spec f]
    exact top_le_iff.mp (htop ▸ Function.le_max f _)
  have hne := (pullCount'_one_eq_zero_iff h _).mp ((klucbIndex_eq_top_iff h _).mp hmax)
  revert hne
  cases (h 0).action <;> cases argmax f <;> simp

/-- KL-UCB ignores the rewards at the round `1`. -/
lemma klucb_seesRewardsUpTo_one :
    SeesRewardsUpTo (klucb : Algorithm Unit Bool ℝ) 1 0 := by
  intro h h' ha _
  simp only [klucb_def, klucbFam_def, indexAlgorithm_policy, Kernel.deterministic_apply]
  rw [klucb_argmax_one h, klucb_argmax_one h', ha 0]

/-- KL-UCB ignores the rewards at the round `0` (there is no history). -/
lemma klucb_seesRewardsUpTo_zero :
    SeesRewardsUpTo (klucb : Algorithm Unit Bool ℝ) 0 0 := by
  intro h h' _ _
  rw [show h = h' from funext fun i ↦ Fin.elim0 i]

/-- **KL-UCB is batched on `𝖲_2`** (two arms): in the first batch (the rounds `0` and `1`) it
ignores the rewards, and afterwards every round is a batch on its own. -/
lemma klucb_isBatched_sequential_two : IsBatched (klucb : Algorithm Unit Bool ℝ) seqTwo := by
  intro n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [Grid.sequential_batchOf_of_lt hn, show 1 - 1 = 0 from rfl, seqTwo, Grid.t_zero]
    interval_cases n
    · exact klucb_seesRewardsUpTo_zero
    · exact klucb_seesRewardsUpTo_one
  · rw [Grid.sequential_batchOf hn, Grid.sequential_t (by omega),
      show 2 + (n - 2 + 2 - 1) - 1 = n by omega]
    exact seesRewardsUpTo_self _ n

/-- KL-UCB is consistent at the batch ends of every grid on `𝒫`. -/
lemma klucb_isConsistentAtBatchEnds {K : ℕ} (g : Grid K) :
    IsConsistentAtBatchEnds (klucb : Algorithm Unit Bool ℝ) g (unitBandits Bool) :=
  (KLUCB.isConsistent.mono fun _ hν a ↦ (hν.1 a).2).isConsistentAtBatchEnds g

/-- The example Bernoulli instance `(Ber(0.7), Ber(0.5))`. -/
noncomputable abbrev exampleBandit : Kernel Bool ℝ :=
  bernoulliBandit (fun b : Bool ↦ if b then (⟨7 / 10, by norm_num, by norm_num⟩ : I)
    else ⟨1 / 2, by norm_num, by norm_num⟩)

/-! ### The lower bounds -/

/-- The hypotheses shared by the lower bounds: two arms, the grid `𝖲_2` with limit `x = 1`,
KL-UCB (batched on `𝖲_2` and consistent on `𝒫`), the Bernoulli instance `(Ber(0.7), Ber(0.5))` in
`𝒫` and its sub-optimal arm `false`. -/
lemma lower_hypotheses :
    2 ≤ Fintype.card Bool ∧ (1 : ℝ) ≤ 1 ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      IsBatched (klucb : Algorithm Unit Bool ℝ) seqTwo ∧
      IsConsistentAtBatchEnds (klucb : Algorithm Unit Bool ℝ) seqTwo (unitBandits Bool) ∧
      exampleBandit ∈ unitBandits Bool ∧ 0 < gap exampleBandit false :=
  ⟨two_le_card_bool, le_rfl, tendsto_ratio_seqTwo, klucb_isBatched_sequential_two,
    klucb_isConsistentAtBatchEnds _, example_instance.1, example_instance.2.2⟩

/-- `Incognita.Statements.P000.one_batch_ahead`: the grid `𝖲_2`, KL-UCB, the example instance and
its sub-optimal arm. -/
lemma one_batch_ahead_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨seqTwo, klucb, exampleBandit, inferInstance, false, two_le_card_bool,
    klucb_isBatched_sequential_two, klucb_isConsistentAtBatchEnds _, example_instance.1,
    example_instance.2.2⟩

/-- `Incognita.Statements.P000.lower_liminf_every_grid`: `one_batch_ahead_satisfiable` (the two
statements have the same hypotheses, none on the ratios of the grid). -/
alias lower_liminf_every_grid_satisfiable := one_batch_ahead_satisfiable

/-- `Incognita.Statements.P000.lower_liminf_of_tendsto_ratio_one`: the grid `𝖲_2` (ratios
`→ 1`), KL-UCB, the example instance and its sub-optimal arm. -/
lemma lower_liminf_of_tendsto_ratio_one_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds 1) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨seqTwo, klucb, exampleBandit, inferInstance, false, two_le_card_bool,
    tendsto_ratio_seqTwo, klucb_isBatched_sequential_two, klucb_isConsistentAtBatchEnds _,
    example_instance.1, example_instance.2.2⟩

/-- `Incognita.Statements.P000.lower_limsup`: `x = 1`, the grid `𝖲_2`, KL-UCB, the example instance
and its sub-optimal arm. -/
lemma lower_limsup_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨seqTwo, 1, klucb, exampleBandit, inferInstance, false, lower_hypotheses⟩

/-- `Incognita.Statements.P000.lower_liminf`: as for `lower_limsup`, with `x = 1` for the
alternative `x = 1 ∨ E[N_a(t_ℓ)] = O(log t_ℓ)`. -/
lemma lower_liminf_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      0 < gap ν a ∧ (x = 1 ∨ Asymptotics.IsBigO Filter.atTop
        (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)))
        (fun ℓ ↦ Real.log (g.t ℓ))) :=
  ⟨seqTwo, 1, klucb, exampleBandit, inferInstance, false, two_le_card_bool,
    le_rfl, tendsto_ratio_seqTwo, klucb_isBatched_sequential_two,
    klucb_isConsistentAtBatchEnds _, example_instance.1, example_instance.2.2,
    Or.inl rfl⟩

/-- `Incognita.Statements.P000.lower_regret_liminf`: `x = 1` (for the alternative of `hlog`), the
grid `𝖲_2`, KL-UCB and the example instance. -/
lemma lower_regret_liminf_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      (x = 1 ∨ ∀ c, 0 < gap ν c → Asymptotics.IsBigO Filter.atTop
        (fun ℓ ↦ ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)))
        (fun ℓ ↦ Real.log (g.t ℓ))) :=
  ⟨seqTwo, 1, klucb, exampleBandit, inferInstance, two_le_card_bool, le_rfl,
    tendsto_ratio_seqTwo, klucb_isBatched_sequential_two, klucb_isConsistentAtBatchEnds _,
    example_instance.1, Or.inl rfl⟩

/-- `Incognita.Statements.P000.lower_regret_limsup`: `x = 1`, the grid `𝖲_2`, KL-UCB and the
example instance (which has a sub-optimal arm, so the constant `C_1` is a non-empty sum). -/
lemma lower_regret_limsup_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      ∃ a, 0 < gap ν a :=
  ⟨seqTwo, 1, klucb, exampleBandit, inferInstance, two_le_card_bool, le_rfl,
    tendsto_ratio_seqTwo, klucb_isBatched_sequential_two, klucb_isConsistentAtBatchEnds _,
    example_instance.1, false, example_instance.2.2⟩

/-! ### HY -/

/-- `Incognita.Statements.P000.hy_infoModel_zero`: two arms and the default parameters `w₀ = 1`,
`β = 2`. -/
lemma hy_infoModel_zero_satisfiable :
    ∃ w₀ β : ℝ, 2 ≤ Fintype.card Bool ∧ Nonempty Bool ∧ 0 ≤ w₀ ∧ 2 ≤ β :=
  ⟨1, 2, two_le_card_bool, inferInstance, zero_le_one, le_rfl⟩

/-- `Incognita.Statements.P000.hy_isConsistent`: the grid `𝖲_2` with `x = 1` and the default
parameters `w₀ = 1`, `β = 2`. -/
lemma hy_isConsistent_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x w₀ β : ℝ), 2 ≤ Fintype.card Bool ∧ Nonempty Bool ∧
      1 ≤ x ∧ Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ 0 ≤ w₀ ∧ 2 ≤ β :=
  ⟨seqTwo, 1, 1, 2, two_le_card_bool, inferInstance, le_rfl, tendsto_ratio_seqTwo, zero_le_one,
    le_rfl⟩

/-- `Incognita.Statements.P000.hy_tendsto_count`: the grid `𝖲_2` with `x = 1`, the default
parameters, the example instance and its sub-optimal arm. -/
lemma hy_tendsto_count_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x w₀ β : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (a : Bool), 2 ≤ Fintype.card Bool ∧ Nonempty Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ 0 ≤ w₀ ∧ 2 ≤ β ∧ ν ∈ unitBandits Bool ∧
      0 < gap ν a :=
  ⟨seqTwo, 1, 1, 2, exampleBandit, inferInstance, false, two_le_card_bool, inferInstance, le_rfl,
    tendsto_ratio_seqTwo, zero_le_one, le_rfl, example_instance.1, example_instance.2.2⟩

/-- `Incognita.Statements.P000.hy_tendsto_regret`: the grid `𝖲_2` with `x = 1`, the default
parameters and the example instance (which has a sub-optimal arm). -/
lemma hy_tendsto_regret_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x w₀ β : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν),
      2 ≤ Fintype.card Bool ∧ Nonempty Bool ∧ 1 ≤ x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ 0 ≤ w₀ ∧ 2 ≤ β ∧ ν ∈ unitBandits Bool ∧
      ∃ a, 0 < gap ν a :=
  ⟨seqTwo, 1, 1, 2, exampleBandit, inferInstance, two_le_card_bool, inferInstance, le_rfl,
    tendsto_ratio_seqTwo, zero_le_one, le_rfl, example_instance.1, false, example_instance.2.2⟩

/-! ### The tools (`lem:primal` to `lem:chain`) -/

/-- The coordinates of `infinitePi (fun _ ↦ ν)` are independent with law `ν`. -/
lemma iid_coord (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ ν) ∧
      ∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) ν (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩⟩

lemma dirac_zero_mem_unitLaws : Measure.dirac (0 : ℝ) ∈ unitLaws :=
  dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩

/-- `Incognita.Statements.P000.kinf_eq_iInf_klDiv` and `kinf_properties`: `G = δ_0`, `μ = 0`. -/
lemma kinf_eq_iInf_klDiv_satisfiable :
    Measure.dirac (0 : ℝ) ∈ unitLaws ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 :=
  ⟨dirac_zero_mem_unitLaws, le_rfl, zero_lt_one⟩

/-- `Incognita.Statements.P000.pseudo_observation`: `G = δ_0`, `N = 1`, `w₀ = 1`. -/
lemma pseudo_observation_satisfiable :
    Measure.dirac (0 : ℝ) ∈ unitLaws ∧ 1 ≤ 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨dirac_zero_mem_unitLaws, le_rfl, zero_le_one⟩

/-- `Incognita.Statements.P000.hoeffding`, `kinf_lower_deviation`, `kinf_upper_deviation`: the
coordinates of `infinitePi (fun _ ↦ δ_0)`, with `μ = 0`, `ε' = 1` and `N = n = 1`. -/
lemma hoeffding_satisfiable :
    Measure.dirac (0 : ℝ) ∈ unitLaws ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 0) ∧
      (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (Measure.dirac 0)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 0)) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ 1 ≤ 1 :=
  ⟨dirac_zero_mem_unitLaws, (iid_coord _).1, (iid_coord _).2, le_rfl, zero_lt_one, zero_lt_one,
    le_rfl⟩

/-- `Incognita.Statements.P000.dual_grid`: `n = 1`, `z = 2`, `r = 0`, `y = 0`. -/
lemma dual_grid_satisfiable :
    1 ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧
      ∀ i < 1, (fun _ : ℕ ↦ (0 : ℝ)) i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_rfl, le_rfl, le_rfl, zero_lt_one, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- `Incognita.Statements.P000.single_gain`: the coordinates of `infinitePi (fun _ ↦ δ_1)`
(mean `1`), `r = 0`, `η = 0`, `n = 1`. -/
lemma single_gain_satisfiable :
    Measure.dirac (1 : ℝ) ∈ unitLaws ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 1) ∧
      (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (Measure.dirac 1)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 1)) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < ∫ x, x ∂(Measure.dirac 1) ∧ (0 : ℝ) ≤ 0 ∧
      2 * 0 * 0 ≤ (∫ x, x ∂(Measure.dirac (1 : ℝ))) - 0 ∧ 1 ≤ 1 := by
  refine ⟨dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩, (iid_coord _).1, (iid_coord _).2, le_rfl, ?_,
    le_rfl, ?_, le_rfl⟩ <;> simp

/-- `Incognita.Statements.P000.pair_gain`: the coordinates of `infinitePi (fun _ ↦ δ_0)`,
`r = q = θ = η = 0` (`Φ = 1`, `Ψ = 1`), `n = n' = 1`. -/
lemma pair_gain_satisfiable :
    Measure.dirac (0 : ℝ) ∈ unitLaws ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 0) ∧
      (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (Measure.dirac 0)
        (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 0)) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧
      Real.exp (2 * 0 * Real.log (1 / (1 - 0))) *
        ∫ y, Real.exp (0 * (y - 0)) ∂(Measure.dirac (0 : ℝ)) ≤ 1 ∧
      Real.exp (2 * 0 * Real.log (1 / (1 - 0))) *
        ∫ y, (1 - y) * Real.exp (0 * (y - 0)) ∂(Measure.dirac (0 : ℝ)) ≤ 1 - 0 ∧
      1 ≤ 1 ∧ 1 ≤ 1 := by
  refine ⟨dirac_zero_mem_unitLaws, (iid_coord _).1, (iid_coord _).2, le_rfl, zero_lt_one, le_rfl,
    le_rfl, ?_, ?_, le_rfl, le_rfl⟩ <;> simp

/-- `Incognita.Statements.P000.exists_good_tilt`: `ν = δ_0` (mean `0`), `m⋆ = 1/2`. -/
lemma exists_good_tilt_satisfiable :
    Measure.dirac (0 : ℝ) ∈ unitLaws ∧ ∫ x, x ∂(Measure.dirac (0 : ℝ)) < 1 / 2 ∧
      (1 / 2 : ℝ) < 1 := by
  refine ⟨dirac_zero_mem_unitLaws, ?_, by norm_num⟩
  simp

/-- `Incognita.Statements.P000.sums_grid`, `exists_seq_tendsto_zero` and `distinct_counts`: the
grid `𝖲_2`, `ε̄ = 1`, `f = 0`; the constant sequence of actions has `N(t_1) = t_1 ≥ 1`, the
hypothesis of `distinct_counts`(i). -/
lemma exists_seq_tendsto_zero_satisfiable :
    (0 : ℝ) < 1 ∧ (∀ ε ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) ε) ∧
      1 ≤ Learning.pullCount (fun _ (_ : Unit) ↦ ()) () (seqTwo.t 1) () := by
  refine ⟨zero_lt_one, fun _ _ ↦ le_rfl, ?_⟩
  simp only [Learning.pullCount, Finset.filter_true, Finset.card_range]
  exact seqTwo.two_le_t_one.trans' one_le_two

/-- `Incognita.Statements.P000.sums_integral`, `sums_counting`: the hypotheses of their items
hold for `f = g = 0`, `c = p = β = 1`, `i₀ = j = 0`, `λ = v = 0`. -/
lemma sums_satisfiable :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) x) ∧
      AntitoneOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) ∧ (0 : ℝ) < 1 ∧ (0 : ℤ) ≤ 0 ∧
      MonotoneOn (fun _ : ℤ ↦ (0 : ℝ)) (Set.Icc (0 - 1) 0) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, zero_lt_one, le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩

/-- `Incognita.Statements.P000.chain`: `Y = 0`, `δ' = 0`, `D_max = 1`, `w = 0`, `D = 1`,
`S = {0}`. -/
lemma chain_satisfiable :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ Monotone (fun _ : ℤ ↦ (0 : ℝ)) ∧
      ({0} : Finset ℤ).Nonempty ∧ (∀ j ∈ ({0} : Finset ℤ), (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
      ∀ j ∈ ({0} : Finset ℤ), (0 : ℝ) ≤ (fun _ : ℤ ↦ (0 : ℝ)) (j + 1) * 1 :=
  ⟨le_rfl, zero_lt_one, zero_lt_one, fun _ _ _ ↦ le_rfl, Finset.singleton_nonempty 0,
    fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ ↦ by simp⟩

/-! ### The grid lemmas of the upper bound (`lem:growth`, `lem:sparse`, `lem:H`, `lem:sumC`) -/

/-- The doubly exponential grid `𝖣_2` for two arms: `t_ℓ = 2^(2^(ℓ-1))` for `ℓ ≥ 1`, every
ratio `x_ℓ` (`ℓ ≥ 2`) is `2`. -/
noncomputable abbrev dExpTwo : Grid (Fintype.card Bool) := Grid.doublyExp 2 max_two_card_bool_le

/-- `Incognita.Statements.P000.log_t_le_of_growth`: the grid `𝖣_2` (every ratio `x_j = 2`, so
`β₀ = 1`), `k₀ = 1`, `n = 2`, `S = {2}` (so `h' = 1` and no batch of `(1, 2]` is outside `S`),
`W' = 0`. -/
lemma log_t_le_of_growth_satisfiable :
    1 ≤ 1 ∧ 1 ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (∀ j : ℕ, 1 < j → dExpTwo.ratio j ≤ 1 + 1) ∧
      ∑ j ∈ (Finset.Ioc 1 2).filter (· ∉ ({2} : Finset ℕ)),
          ((dExpTwo.t j : ℝ) - dExpTwo.t (j - 1)) ≤ 0 ∧
      ((Finset.Ioc 1 2).filter (· ∈ ({2} : Finset ℕ))).card = 1 := by
  refine ⟨le_rfl, one_le_two, zero_le_one, fun j hj ↦ ?_, ?_, by decide⟩
  · rw [Grid.ratio_doublyExp (by omega)]
    norm_num
  · have : (Finset.Ioc 1 2).filter (· ∉ ({2} : Finset ℕ)) = ∅ := by decide
    rw [this, Finset.sum_empty]

/-- `Incognita.Statements.P000.activated_sparse` has no hypothesis but the grid; the hypotheses
inside its two claims hold for `k = 1` and `f = 0`. -/
lemma activated_sparse_satisfiable :
    1 ≤ 1 ∧ ∀ y : ℝ, 1 ≤ y → 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) y :=
  ⟨le_rfl, fun _ _ ↦ le_rfl⟩

/-- `Incognita.Statements.P000.levels_tendsto`: the grid `𝖲_2`, whose ratios tend to `x = 1`. -/
lemma levels_tendsto_satisfiable :
    (1 : ℝ) ≤ 1 ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) :=
  ⟨le_rfl, tendsto_ratio_seqTwo⟩

/-- `Incognita.Statements.P000.sum_batch_pi_le`: `ε = η₀ = C₀ = 1`. -/
lemma sum_batch_pi_le_satisfiable : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨zero_lt_one, zero_lt_one, zero_le_one⟩

/-! ### The deterministic properties of HY (`lem:imedround`, `lem:service`, `lem:W`) -/

/-- For all parameters and every grid for two arms, HY has a run on rewards in `[0, 1]`: almost
every trajectory of `hyAlg` on the Bernoulli instance `(Ber(0.7), Ber(0.5))` is one
(`hyAlg_ae_action_eq`, `ae_feedback_mem_Icc`). -/
lemma exists_hy_run (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ) (g : Grid (Fintype.card Bool)) :
    ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ n, IT.action n ω = HY.next w₀ β ωs θ γ g n (history IT.obs IT.action IT.feedback n ω) := by
  have hν := example_instance.1
  have := isMarkovKernel_of_mem_unitBandits hν
  exact ((ae_feedback_mem_Icc (alg := hyAlg w₀ β ωs θ γ g) hν).and
    (hyAlg_ae_action_eq w₀ β ωs θ γ g _)).exists

/-- The parameters `w₀ = 1`, `β = 2`, `ω_ℓ = 1`, `γ_ℓ = 1/2` and a sequence `ϑ` with values in
`(0, 1]` satisfy the conditions of Definition `def:hy`, and HY has a run with them on every grid for
two arms. -/
lemma hy_params_run_satisfiable (θ : ℕ → ℝ) (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (g : Grid (Fintype.card Bool)) :
    2 ≤ Fintype.card Bool ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 / 2 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) θ (fun _ ↦ 1 / 2) g n
          (history IT.obs IT.action IT.feedback n ω) := by
  refine ⟨by simp, zero_le_one, le_rfl, fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ ↦ le_rfl, hθ,
    fun _ _ ↦ ⟨by norm_num, le_rfl⟩, exists_hy_run _ _ _ _ _ _⟩

/-- `Incognita.Statements.P000.imed_round`: the parameters and runs of
`hy_params_run_satisfiable` with `ϑ_ℓ = 1`, on the grid `𝖲_2`, and the batch `ℓ = 1`. -/
lemma imed_round_satisfiable :
    (2 ≤ Fintype.card Bool ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 / 2 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) seqTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧ 1 ≤ 1 :=
  ⟨hy_params_run_satisfiable _ (fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩) _, le_rfl⟩

/-- On the doubly exponential grid `𝖣_2` with `ϑ_1 = 1/2`, batch `2` is activated:
`s_1 = ⌊2^(3/2)⌋ < 4 = t_2`. -/
lemma imedEnd_dExpTwo_lt : dExpTwo.imedEnd (fun _ ↦ 1 / 2) 1 < dExpTwo.t (1 + 1) := by
  rw [Grid.imedEnd, Grid.doublyExp_t le_rfl, Grid.doublyExp_t (by norm_num)]
  refine (Nat.floor_lt (by positivity)).mpr ?_
  have : (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) < (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-- `Incognita.Statements.P000.paced_service`: the parameters and runs of
`hy_params_run_satisfiable` with `ϑ_ℓ = 1/2`, on the grid `𝖣_2`, and the batch `ℓ = 1`, whose
next batch is activated (`imedEnd_dExpTwo_lt`). The leader, threshold and targets `L`, `thr`,
`tgt` are given by their defining equations, so any run defines them. -/
lemma paced_service_satisfiable :
    (2 ≤ Fintype.card Bool ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 / 2 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 / 2 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) dExpTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧
      1 ≤ 1 ∧ dExpTwo.imedEnd (fun _ ↦ 1 / 2) 1 < dExpTwo.t (1 + 1) :=
  ⟨hy_params_run_satisfiable _ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) _, le_rfl,
    imedEnd_dExpTwo_lt⟩

/-- On every grid, the three conditions that define the rank `ℓ_W` [INC-P000, Definition
`def:water`] hold for every large `j'`, with the default `ϑ`, for every `β` and number of arms
`K`: `t_(j'-1) → ∞`; `U_(j') + K ≤ L_(j'-1)^β + 1 + K ≤ t_(j'-1)`; and
`s_(j'-1) - t_(j'-1) ≥ (K + 1) t_(j'-1)` (`Grid.eventually_mul_t_le_imedEnd_sub`) with
`s ≤ t^(1+ϑ)`. -/
lemma exists_water_rank {K : ℕ} (g : Grid K) (β : ℝ) :
    ∃ j, 2 ≤ j ∧ ∀ j' : ℕ, j ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + K ≤ g.t (j' - 1) ∧
      (K : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1 := by
  have ht : Filter.Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (Real.exp (Real.exp 1)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (g.tendsto_logEnd_atTop.eventually
    (eventually_mul_rpow_add_one_le_exp ((K : ℝ) + 1) β one_pos))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (g.eventually_mul_t_le_imedEnd_sub (K + 1))
  refine ⟨N₁ + N₂ + N₃ + 2, by omega, fun j' hj' ↦ ⟨hN₁ _ (by omega), ?_, ?_⟩⟩
  · -- `U_(j') ≤ L^β + 1` and `(K + 1)(L^β + 1) ≤ e^L = t`
    have h1 : (g.netSize β j' : ℝ) ≤ g.logEnd (j' - 1) ^ β + 1 := by
      have := g.netSize_succ_le β (ℓ := j' - 1) (by omega)
      rwa [show j' - 1 + 1 = j' by omega] at this
    have h2 := hN₂ (j' - 1) (by omega)
    rw [one_mul, g.exp_logEnd (by omega)] at h2
    have h3 : 0 ≤ g.logEnd (j' - 1) ^ β := Real.rpow_nonneg (g.logEnd_nonneg _) β
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  · -- `(K + 1) t ≤ s - t` and `s ≤ t^(1+ϑ)`
    have h1 := hN₃ (j' - 1) (by omega)
    set t := g.t (j' - 1) with htdef
    have hs : (g.imedEnd g.hyTheta (j' - 1) : ℝ) ≤ (t : ℝ) ^ (1 + g.hyTheta (j' - 1)) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have ht2 : 2 ≤ t := g.two_le_t (ℓ := j' - 1) (by omega)
    have hu : t ≤ (K + 1) * t := Nat.le_mul_of_pos_left t (by omega)
    have h1' : ((K + 1) * t : ℕ) + t ≤ g.imedEnd g.hyTheta (j' - 1) := by
      generalize (K + 1) * t = u at h1 hu ⊢
      omega
    have h1'' : ((K : ℝ) + 1) * t + t ≤ g.imedEnd g.hyTheta (j' - 1) := by exact_mod_cast h1'
    have ht1 : (1 : ℝ) ≤ t := by
      have := g.two_le_t (ℓ := j' - 1) (by omega)
      exact_mod_cast (show 1 ≤ t by omega)
    linarith

/-- `Incognita.Statements.P000.water_level_lift`: the parameters and runs of
`hy_params_run_satisfiable` with the default `ϑ`, on the grid `𝖲_2`, and a batch `j ≥ ℓ_W`
(`Grid.exists_water_rank`). -/
lemma water_level_lift_satisfiable :
    (2 ≤ Fintype.card Bool ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → seqTwo.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 / 2 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) seqTwo.hyTheta (fun _ ↦ 1 / 2) seqTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧
      ∃ j, 2 ≤ j ∧ ∀ j' : ℕ, j ≤ j' → Real.exp (Real.exp 1) ≤ (seqTwo.t (j' - 1) : ℝ) ∧
        (seqTwo.netSize 2 j' : ℝ) + Fintype.card Bool ≤ seqTwo.t (j' - 1) ∧
        (Fintype.card Bool : ℝ) * seqTwo.t (j' - 1) ≤
          (seqTwo.t (j' - 1) : ℝ) ^ (1 + seqTwo.hyTheta (j' - 1)) - seqTwo.t (j' - 1) - 1 :=
  ⟨hy_params_run_satisfiable _ (fun ℓ _ ↦ seqTwo.hyTheta_mem ℓ) _,
    exists_water_rank seqTwo 2⟩

/-- The setting of the appendix "Upper bound when `x = 1`" holds jointly: the grid `𝖲_2` (ratios
`→ 1`), `w₀ = 1`, `β = 2`, the default margins `ω^dy` (in `(0, 1]`, non-increasing, `→ 0`), and HY
with the default `ϑ`, `γ` has a run on rewards in `[0, 1]`. -/
lemma hy_x_one_setting_satisfiable :
    2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
          (history IT.obs IT.action IT.feedback n ω) :=
  ⟨by simp, tendsto_ratio_seqTwo, zero_le_one, le_rfl, fun ℓ _ ↦ seqTwo.hyOmega_mem ℓ,
    fun _ _ hℓ hℓℓ' ↦ seqTwo.hyOmega_anti hℓ hℓℓ', seqTwo.tendsto_hyOmega,
    exists_hy_run _ _ _ _ _ _⟩

/-- `Incognita.Statements.P000.low_batches_mass`: the setting of `hy_x_one_setting_satisfiable`
and a rank `lW ≥ 2` from which the three conditions of `ℓ_W` hold (`exists_water_rank`). -/
lemma low_batches_mass_satisfiable :
    (2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧
      ∃ lW, 2 ≤ lW ∧ ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (seqTwo.t (j' - 1) : ℝ) ∧
        (seqTwo.netSize 2 j' : ℝ) + Fintype.card Bool ≤ seqTwo.t (j' - 1) ∧
        (Fintype.card Bool : ℝ) * seqTwo.t (j' - 1) ≤
          (seqTwo.t (j' - 1) : ℝ) ^ (1 + seqTwo.hyTheta (j' - 1)) - seqTwo.t (j' - 1) - 1 :=
  ⟨hy_x_one_setting_satisfiable, exists_water_rank seqTwo 2⟩

/-- `Incognita.Statements.P000.many_high_batches`: the setting of `hy_x_one_setting_satisfiable`
(its outer hypotheses: two arms, the grid `𝖲_2`, `β = 2`; its inner ones: `w₀ = 1`, the default
margins and a run of HY) and `g = 1/2`. -/
lemma many_high_batches_satisfiable :
    (2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
          (history IT.obs IT.action IT.feedback n ω)) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 :=
  ⟨hy_x_one_setting_satisfiable, by norm_num, by norm_num⟩

/-! ### Two batches ahead (`lem:twobatches`)

The hypothesis `liminf_ℓ B_ℓ / t_ℓ > 0` excludes `𝖲_2`; the witness is the geometric grid `𝖦_2`
(`B_ℓ / t_ℓ = 1/2` for `ℓ ≥ 2`, ratios `→ 1`) with HY, batched on every grid and consistent on `𝒫`
there (`Incognita.P000.hy_isConsistent`), whose counts are logarithmic
(`Incognita.P000.hy_tendsto_count`). -/

/-- The geometric grid `𝖦_2` for two arms. -/
noncomputable abbrev geoTwo : Grid (Fintype.card Bool) := Grid.geometric 2 max_two_card_bool_le

/-- On `𝖦_2`, `B_ℓ / t_ℓ = 1/2 > 1/4` for `ℓ ≥ 2`. -/
lemma geoTwo_batch :
    ∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop,
      b < ((geoTwo.t ℓ : ℝ) - geoTwo.t (ℓ - 1)) / geoTwo.t ℓ := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  rw [Grid.geometric_t (by omega), Grid.geometric_t (by omega),
    show k + 2 - 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  push_cast
  rw [lt_div_iff₀ (by positivity), pow_succ]
  nlinarith

/-- HY with the default parameters on `𝖦_2`, as an algorithm on two arms. -/
noncomputable abbrev hyGeoTwo : Algorithm Unit Bool ℝ := hy 1 2 geoTwo

lemma hyGeoTwo_isConsistent :
    IsConsistentAtBatchEnds hyGeoTwo geoTwo (unitBandits Bool) :=
  Incognita.P000.hy_isConsistent two_le_card_bool geoTwo le_rfl (Grid.tendsto_ratio_geometric _)
    zero_le_one le_rfl

/-- The counts of the sub-optimal arm of the example instance under HY on `𝖦_2` are
`O(log t_(ℓ+1))`. -/
lemma hyGeoTwo_log :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ℓ in Filter.atTop,
      (∫ ω, (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ)
          ∂(trajMeasure hyGeoTwo (Environment.bandit exampleBandit))) ≤
        C * Real.log (geoTwo.t (ℓ + 1)) := by
  have hT := Incognita.P000.hy_tendsto_count two_le_card_bool geoTwo le_rfl
    (Grid.tendsto_ratio_geometric _) zero_le_one le_rfl exampleBandit example_instance.1
    example_instance.2.2
  set L := (1 : ℝ) ^ 2 / (dInf unitLaws (exampleBandit false)
    (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal
  refine ⟨|L| + 1, by positivity, ?_⟩
  filter_upwards [hT.eventually (ge_mem_nhds (lt_add_one L)), Filter.eventually_ge_atTop 1]
    with ℓ hℓ h1
  have hpos : 0 < Real.log (geoTwo.t ℓ) := geoTwo.logEnd_pos h1
  have hmono : Real.log (geoTwo.t ℓ) ≤ Real.log (geoTwo.t (ℓ + 1)) :=
    geoTwo.logEnd_monotone (Nat.le_succ ℓ)
  rw [div_le_iff₀ hpos] at hℓ
  calc _ ≤ (L + 1) * Real.log (geoTwo.t ℓ) := hℓ
    _ ≤ (|L| + 1) * Real.log (geoTwo.t ℓ) := by gcongr; exact le_abs_self L
    _ ≤ (|L| + 1) * Real.log (geoTwo.t (ℓ + 1)) := by gcongr

/-- `Incognita.Statements.P000.two_batches_ahead`: the grid `𝖦_2`, HY with the default
parameters, the example instance and its sub-optimal arm. -/
lemma two_batches_ahead_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      (∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop, b < ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / g.t ℓ) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
        (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) ≤
          C * Real.log (g.t (ℓ + 1)) :=
  ⟨geoTwo, hyGeoTwo, exampleBandit, inferInstance, false, two_le_card_bool, geoTwo_batch,
    isBatched_hyAlg _ _ _ _ _ _, hyGeoTwo_isConsistent, example_instance.1, example_instance.2.2,
    hyGeoTwo_log.imp fun _ h ↦ h.2⟩

/-- Under HY on `𝖦_2` and the example instance, the pulls of the sub-optimal arm in batch `ℓ` are
tight at the scale `log t_(ℓ+1)`: by Markov's inequality, their probability of exceeding
`C log t_(ℓ+1)` is at most `C₀ / C` with `C₀` the constant of `hyGeoTwo_log`. -/
lemma hyGeoTwo_tight :
    ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
      (trajMeasure hyGeoTwo (Environment.bandit exampleBandit)).real
        {ω | C * Real.log (geoTwo.t (ℓ + 1)) <
          (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ) -
            pullCount IT.action false (geoTwo.t (ℓ - 1)) ω} ≤ η := by
  intro η hη
  obtain ⟨M, hM, hlog⟩ := hyGeoTwo_log
  refine ⟨M / η, ?_⟩
  filter_upwards [hlog] with ℓ hℓ
  set P := trajMeasure hyGeoTwo (Environment.bandit exampleBandit)
  have hlogpos : 0 < Real.log (geoTwo.t (ℓ + 1)) := geoTwo.logEnd_pos (by omega)
  have hD : 0 < M / η * Real.log (geoTwo.t (ℓ + 1)) := by positivity
  have hsub : {ω : ℕ → Round Unit Bool ℝ | M / η * Real.log (geoTwo.t (ℓ + 1)) <
      (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ) -
        pullCount IT.action false (geoTwo.t (ℓ - 1)) ω} ⊆
      {ω | M / η * Real.log (geoTwo.t (ℓ + 1)) ≤ (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ)} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have : (0 : ℝ) ≤ pullCount IT.action false (geoTwo.t (ℓ - 1)) ω := Nat.cast_nonneg _
      linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω ↦ (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ))
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (integrable_pullCount IT.measurable_action false _) (M / η * Real.log (geoTwo.t (ℓ + 1)))
  have hle : P.real {ω | M / η * Real.log (geoTwo.t (ℓ + 1)) ≤
      (pullCount IT.action false (geoTwo.t ℓ) ω : ℝ)} ≤ η := by
    rw [← mul_le_mul_iff_of_pos_left hD]
    calc _ ≤ _ := hmk
      _ ≤ M * Real.log (geoTwo.t (ℓ + 1)) := hℓ
      _ = M / η * Real.log (geoTwo.t (ℓ + 1)) * η := by field_simp
  exact (measureReal_mono (μ := P) hsub).trans hle

/-- `Incognita.Statements.P000.two_batches_ahead_tight`: as for `two_batches_ahead`, with the
tightness of `hyGeoTwo_tight`. -/
lemma two_batches_ahead_tight_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      (∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop, b < ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / g.t ℓ) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
        (trajMeasure alg (Environment.bandit ν)).real
          {ω | C * Real.log (g.t (ℓ + 1)) <
            (pullCount IT.action a (g.t ℓ) ω : ℝ) - pullCount IT.action a (g.t (ℓ - 1)) ω} ≤ η :=
  ⟨geoTwo, hyGeoTwo, exampleBandit, inferInstance, false, two_le_card_bool, geoTwo_batch,
    isBatched_hyAlg _ _ _ _ _ _, hyGeoTwo_isConsistent, example_instance.1, example_instance.2.2,
    hyGeoTwo_tight⟩

/-- `Incognita.Statements.P000.boundary_tilts_kl`: the example instance and its sub-optimal arm. -/
lemma boundary_tilts_kl_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ ν ∈ unitBandits Bool ∧
      0 < gap ν a :=
  ⟨exampleBandit, false, two_le_card_bool, example_instance.1, example_instance.2.2⟩

/-- The mixture `G = (3/5) Ber(1/2) + (2/5) δ_1` of the sub-optimal arm of the example instance with
a Dirac mass at `1`. -/
noncomputable abbrev exampleTilt : Measure ℝ :=
  (1 - (2 / 5 : NNReal)) • exampleBandit false + (2 / 5 : NNReal) • Measure.dirac (1 : ℝ)

/-- `exampleTilt` is a boundary tilt of the arm `false` of the example instance: a law on
`[0, 1]` of mean `7/10 = m⋆`, equal to `h ν_false + (2/5) δ_1` with the constant density
`h = 3/5 ∈ [e^(-1), e]`. -/
lemma exampleTilt_isBoundaryTilt :
    exampleTilt ∈ unitLaws ∧ ∫ x, x ∂exampleTilt = ⨆ b, ∫ y, id y ∂(exampleBandit b) ∧
      ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
        exampleTilt = (exampleBandit false).withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂(exampleBandit false),
          ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C) := by
  have hP : exampleBandit false ∈ unitLaws := example_instance.1.1 false
  have hu : (2 / 5 : NNReal) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h35 : (((1 - (2 / 5 : NNReal) : NNReal) : ℝ)) = 3 / 5 := by
    rw [NNReal.coe_sub hu]; push_cast; norm_num
  refine ⟨smul_add_smul_dirac_one_mem_unitLaws hP hu, ?_,
    fun _ ↦ ((1 - (2 / 5 : NNReal) : NNReal) : ENNReal), ((2 / 5 : NNReal) : ENNReal), 1,
    measurable_const, ?_,
    ae_of_all _ fun _ ↦ ⟨?_, ?_⟩⟩
  · have hmean := integral_id_smul_add_smul_dirac_one hP hu
    have hsup := iSup_bernoulliBandit_bool example_means.1
    change ∫ x, id x ∂exampleTilt = _
    rw [hmean, hsup, integral_id_bernoulliBandit]
    norm_num
  · rw [withDensity_const]
    simp only [exampleTilt, ENNReal.smul_def]
  · rw [← ENNReal.ofReal_coe_nnreal, h35]
    exact ENNReal.ofReal_le_ofReal (Real.exp_neg_one_lt_half.le.trans (by norm_num))
  · rw [← ENNReal.ofReal_coe_nnreal, h35]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 1])

/-- `Incognita.Statements.P000.boundary_tilts_mix`: the example instance, its sub-optimal arm,
the boundary tilt `exampleTilt` and `s = 1/2`. -/
lemma boundary_tilts_mix_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (a : Bool) (G : Measure ℝ) (s : ℝ), 2 ≤ Fintype.card Bool ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ G ∈ unitLaws ∧
      ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) ∧
      (∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
        G = (ν a).withDensity h + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) ∧
      s ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨exampleBandit, false, exampleTilt, 1 / 2, two_le_card_bool, example_instance.1,
    example_instance.2.2, exampleTilt_isBoundaryTilt.1, exampleTilt_isBoundaryTilt.2.1,
    exampleTilt_isBoundaryTilt.2.2, by norm_num, by norm_num⟩

/-! ### The constants and the propositions of the upper bounds

`lem:constA`, `lem:constC`, `prop:dyA`, `prop:fixedC`. The tilts of Lemma `lem:theta` exist for
every sub-optimal arm of an instance of `𝒫` (`Incognita.P000.exists_good_tilt`, proved), and the
constants of Definitions `def:constA`, `def:constC` built from them are positive. -/

section Constants

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ}

/-- On `𝒫`, a sub-optimal arm has a mean below `m⋆`. -/
lemma integral_lt_iSup_of_gap_pos {c : α} (hc : 0 < gap ν c) :
    ∫ x, x ∂(ν c) < ⨆ b, ∫ y, id y ∂(ν b) := by
  have h : gap ν c = (⨆ b, ∫ y, id y ∂(ν b)) - ∫ x, x ∂(ν c) := rfl
  linarith

/-- The tilt of Lemma `lem:theta`(i) for a sub-optimal arm, with positive `c_θ` and `ε_θ`
(Lemma `lem:theta`(ii)). -/
lemma exists_tilt_of_gap_pos (hν : ν ∈ unitBandits α) {ms : ℝ}
    (hms : ms = ⨆ b, ∫ y, id y ∂(ν b)) {c : α} (hc : 0 < gap ν c) :
    ∃ θ : ℝ, (0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν c) < 1 - ms) ∧
      0 < 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν c)))
        (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν c))) ∧
      0 < min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν c)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν c))) / (6 * θ))
        ((1 - ms) * (1 - Real.exp (-(1 / 2 * min
          (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν c)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν c))) / 2)))) := by
  subst hms
  have hgt := Incognita.P000.exists_good_tilt (hν.1 c) (integral_lt_iSup_of_gap_pos hc) hν.2
  obtain ⟨θ, hθ, hΦ, hΨ⟩ := hgt.1
  obtain ⟨hc', hε', -⟩ := hgt.2 θ _ _ hθ hΦ hΨ rfl rfl
  exact ⟨θ, ⟨hθ, hΦ, hΨ⟩, hc', hε'⟩

/-- On `𝒫`, `m⋆ < 1`. -/
lemma iSup_lt_one (hν : ν ∈ unitBandits α) : (⨆ b, ∫ y, id y ∂(ν b)) < 1 := hν.2

/-- On `𝒫`, `d_a = 𝒦_inf(ν_a, m⋆) > 0` for a sub-optimal arm `a` ([INC-P006, Proposition
`prop:kinf`(v)]). -/
lemma toReal_dInf_pos [Finite α] [MeasurableSingletonClass α] (hν : ν ∈ unitBandits α) {a : α}
    (ha : 0 < gap ν a) :
    0 < (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal := by
  obtain ⟨h0, h1, -, htop⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  exact ENNReal.toReal_pos (h0.trans_le h1).ne' htop

end Constants

/-- The smallest positive gap of the example instance is `Δ = 1/5`: the gap of the arm `false`
(the arm `true` is optimal). -/
lemma example_min_gap :
    (∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = 1 / 5) ∧
      ∀ c, 0 < gap exampleBandit c → 1 / 5 ≤ gap exampleBandit c := by
  have hf : gap exampleBandit false = 1 / 5 := by
    rw [gap_bernoulliBandit_bool_false example_means.1]
    norm_num
  refine ⟨⟨false, hf ▸ by norm_num, hf⟩, fun c hc ↦ ?_⟩
  cases c
  · exact hf.ge
  · exact absurd example_instance.2.1 hc.ne'

/-- `Incognita.Statements.P000.constants_xsup`: the example instance, its sub-optimal arm `false`
and optimal arm `true`, `Δ = 1/5`, tilts of Lemma `lem:theta` for the sub-optimal arms, and
`ε = ε̄ > 0` (any probability space, for instance `Unit` with the Dirac mass). -/
lemma constants_xsup_satisfiable :
    ∃ θ : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ exampleBandit ∈ unitBandits Bool ∧
      0 < gap exampleBandit false ∧ gap exampleBandit true = 0 ∧
      ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = 1 / 5) ∧
        ∀ c, 0 < gap exampleBandit c → 1 / 5 ≤ gap exampleBandit c) ∧
      (∀ c, 0 < gap exampleBandit c → 0 < θ c ∧
        ∫ y, Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c) < 1 ∧
        ∫ y, (1 - y) * Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
          ∂(exampleBandit c) < 1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) ∧
      0 < min (min ((1 / 5 : ℝ) / 5) ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / 2))
        (⨅ c : {c : Bool // 0 < gap exampleBandit c},
          min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ c *
              (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) /
              (6 * θ c))
          ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
            (Real.log (1 / ∫ y, Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
              ∂(exampleBandit c)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) /
              2))))) := by
  have hν := example_instance.1
  choose! θ hθ hpos using fun c (hc : 0 < gap exampleBandit c) ↦
    exists_tilt_of_gap_pos hν rfl hc
  refine ⟨θ, two_le_card_bool, hν, example_instance.2.2, example_instance.2.1, example_min_gap,
    hθ, lt_min (lt_min (by norm_num) (by linarith [iSup_lt_one hν])) ?_⟩
  have : Nonempty {c : Bool // 0 < gap exampleBandit c} := ⟨⟨false, example_instance.2.2⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite (f := fun c : {c : Bool // 0 < gap exampleBandit c} ↦
    min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ c *
        (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c)))
      (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
        Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) /
        (6 * θ c))
    ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
      (Real.log (1 / ∫ y, Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
        ∂(exampleBandit c)))
      (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
        Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) / 2)))))
  rw [← hc]
  exact (hpos c c.property).2

/-- The tilt of the sub-optimal arm `false` of the example instance and the positivity of `ε₀`
(Definition `def:constC`), with `Δ = 1/5`. -/
lemma example_constC :
    ∃ θ : ℝ, (0 < θ ∧
        ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false) < 1 ∧
        ∫ y, (1 - y) * Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
          ∂(exampleBandit false) < 1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) ∧
      0 < min (min ((1 / 5 : ℝ) / 5)
        (min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ *
            (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false)))
          (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
            Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
            (6 * θ))
        ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
          (Real.log (1 / ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
            ∂(exampleBandit false)))
          (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
            Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
            2))))))
        ((dInf unitLaws (exampleBandit false) (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal /
          (4 * ((2 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) /
            (1 - ⨆ b, ∫ y, id y ∂(exampleBandit b))))) := by
  have hν := example_instance.1
  obtain ⟨θ, hθ, -, hε⟩ := exists_tilt_of_gap_pos hν rfl example_instance.2.2
  have h1 := iSup_lt_one hν
  have hda := toReal_dInf_pos hν example_instance.2.2
  refine ⟨θ, hθ, lt_min (lt_min (by norm_num) hε) (div_pos hda ?_)⟩
  exact mul_pos (by norm_num) (div_pos (by linarith) (by linarith))

/-- `Incognita.Statements.P000.constants_xone`: the grid `𝖲_2` (ratios `→ 1`), `w₀ = 1`, the
example instance and its sub-optimal arm `false`, `Δ = 1/5`, a tilt of Lemma `lem:theta` for
`ν_false`, and `ε = ε₀ > 0` (`example_constC`). -/
lemma constants_xone_satisfiable :
    2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧ (0 : ℝ) ≤ 1 ∧
      exampleBandit ∈ unitBandits Bool ∧ 0 < gap exampleBandit false ∧
      ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = 1 / 5) ∧
        ∀ c, 0 < gap exampleBandit c → 1 / 5 ≤ gap exampleBandit c) ∧
      ∃ θ : ℝ, (0 < θ ∧
          ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
            ∂(exampleBandit false) < 1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) ∧
        0 < min (min ((1 / 5 : ℝ) / 5)
          (min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ *
              (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
              (6 * θ))
          ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
            (Real.log (1 / ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
              ∂(exampleBandit false)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
              2))))))
          ((dInf unitLaws (exampleBandit false) (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal /
            (4 * ((2 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) /
              (1 - ⨆ b, ∫ y, id y ∂(exampleBandit b))))) :=
  ⟨two_le_card_bool, tendsto_ratio_seqTwo, zero_le_one, example_instance.1, example_instance.2.2,
    example_min_gap, example_constC⟩

/-- `Incognita.Statements.P000.fixed_accuracy_upper`: the setting of
`hy_x_one_setting_satisfiable` (the grid `𝖲_2`, `w₀ = 1`, `β = 2`, the default margins), the
example instance and its sub-optimal arm `false`, `Δ = 1/5`, and a tilt of Lemma `lem:theta` for
`ν_false` (`example_constC`, which also gives `ε₀ > 0`). -/
lemma fixed_accuracy_upper_satisfiable :
    2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
      Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
      exampleBandit ∈ unitBandits Bool ∧ 0 < gap exampleBandit false ∧
      ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = 1 / 5) ∧
        ∀ c, 0 < gap exampleBandit c → 1 / 5 ≤ gap exampleBandit c) ∧
      ∃ θ : ℝ, (0 < θ ∧
          ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
            ∂(exampleBandit false) < 1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) ∧
        0 < min (min ((1 / 5 : ℝ) / 5)
          (min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ *
              (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
              (6 * θ))
          ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
            (Real.log (1 / ∫ y, Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
              ∂(exampleBandit false)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit false))) /
              2))))))
          ((dInf unitLaws (exampleBandit false) (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal /
            (4 * ((2 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) /
              (1 - ⨆ b, ∫ y, id y ∂(exampleBandit b))))) :=
  ⟨two_le_card_bool, tendsto_ratio_seqTwo, zero_le_one, le_rfl, fun ℓ _ ↦ seqTwo.hyOmega_mem ℓ,
    fun _ _ hℓ hℓℓ' ↦ seqTwo.hyOmega_anti hℓ hℓℓ', seqTwo.tendsto_hyOmega, example_instance.1,
    example_instance.2.2, example_min_gap, example_constC⟩

/-- The ratios of `𝖣_2` tend to `x = 2`. -/
lemma tendsto_ratio_dExpTwo : Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) :=
  tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun _ hℓ ↦
    (Grid.ratio_doublyExp hℓ).symm⟩)

/-- `Incognita.Statements.P000.dyadic_upper`: the doubly exponential grid `𝖣_2` (`x = 2`),
`w₀ = 1`, `β = 2`, `ϑ_ℓ = 1/(ℓ + 1)` and `γ_ℓ = 1/(2(ℓ + 1))` (in their ranges, tending to `0`),
the example instance and its sub-optimal arm `false`. -/
lemma dyadic_upper_satisfiable :
    2 ≤ Fintype.card Bool ∧ (1 : ℝ) < 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun ℓ : ℕ ↦ 1 / 2 * (1 / ((ℓ : ℝ) + 1))) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ 1 / 2 * (1 / ((ℓ : ℝ) + 1))) Filter.atTop (nhds 0) ∧
      exampleBandit ∈ unitBandits Bool ∧ 0 < gap exampleBandit false := by
  have hmem : ∀ ℓ : ℕ, 1 / ((ℓ : ℝ) + 1) ∈ Set.Ioc (0 : ℝ) 1 := fun ℓ ↦
    ⟨by positivity, (div_le_one (by positivity)).mpr
      (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)])⟩
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨two_le_card_bool, one_lt_two, tendsto_ratio_dExpTwo, zero_le_one, le_rfl,
    fun ℓ _ ↦ hmem ℓ, fun ℓ _ ↦ ⟨by have := (hmem ℓ).1; positivity, ?_⟩, hlim, ?_,
    example_instance.1, example_instance.2.2⟩
  · have := (hmem ℓ).2
    linarith
  · simpa using hlim.const_mul (1 / 2 : ℝ)

/-- `Incognita.Statements.P000.ranks_xsup`: its hypotheses are those of the setting of the appendix
"Upper bound when `x > 1`" (`dyadic_upper_satisfiable`: the grid `𝖣_2`, `x = 2`, `w₀ = 1`,
`β = 2`, `ϑ_ℓ = 1/(ℓ + 1)`, `γ_ℓ = 1/(2(ℓ + 1))`) and those of the constants
(`constants_xsup_satisfiable`: the example instance, `Δ = 1/5`, tilts of Lemma `lem:theta`), which
share only the instance and its sub-optimal arm `false`. -/
lemma ranks_xsup_satisfiable :
    (2 ≤ Fintype.card Bool ∧ (1 : ℝ) < 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → (fun ℓ : ℕ ↦ 1 / 2 * (1 / ((ℓ : ℝ) + 1))) ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ 1 / ((ℓ : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ 1 / 2 * (1 / ((ℓ : ℝ) + 1))) Filter.atTop (nhds 0) ∧
      exampleBandit ∈ unitBandits Bool ∧ 0 < gap exampleBandit false) ∧
    (∃ θ : Bool → ℝ, 2 ≤ Fintype.card Bool ∧ exampleBandit ∈ unitBandits Bool ∧
      0 < gap exampleBandit false ∧ gap exampleBandit true = 0 ∧
      ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = 1 / 5) ∧
        ∀ c, 0 < gap exampleBandit c → 1 / 5 ≤ gap exampleBandit c) ∧
      (∀ c, 0 < gap exampleBandit c → 0 < θ c ∧
        ∫ y, Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c) < 1 ∧
        ∫ y, (1 - y) * Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
          ∂(exampleBandit c) < 1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) ∧
      0 < min (min ((1 / 5 : ℝ) / 5) ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / 2))
        (⨅ c : {c : Bool // 0 < gap exampleBandit c},
          min (1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ c *
              (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) /
              (6 * θ c))
          ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) * (1 - Real.exp (-(1 / 2 * min
            (Real.log (1 / ∫ y, Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b)))
              ∂(exampleBandit c)))
            (Real.log ((1 - ⨆ b, ∫ y, id y ∂(exampleBandit b)) / ∫ y, (1 - y) *
              Real.exp (θ c * (y - ⨆ b, ∫ y, id y ∂(exampleBandit b))) ∂(exampleBandit c))) /
              2)))))) :=
  ⟨dyadic_upper_satisfiable, constants_xsup_satisfiable⟩

/-! ### The run lemmas of the upper bounds (`lem:structA`, `lem:thrA`, `lem:highC`)

For `x > 1` the statements hold for every rank `lA` with the property of `ℓ_A`
[INC-P000, Definition `def:ranksA`]; the witness takes the setting of `dyadic_upper_satisfiable`
with the default `ϑ` and `γ` (in their ranges and tending to `0` on every grid), the example
instance with tilts of Lemma `lem:theta`, and a rank `lA` given by `exists_rankA`: (R1)–(R3) hold
from some rank on. -/

@[deprecated (since := "2026-12-08")]
alias tendsto_hyTheta := Incognita.BatchedBandits.Grid.tendsto_hyTheta

/-- **The rank `ℓ_A` exists** for the default `ϑ` and `γ`: on a grid with `x_ℓ → x > 1`, for `K ≥ 1`
arms, every `β`, `η > 0` and `C`, the conditions (R1)–(R3) of [INC-P000, Definition `def:ranksA`]
(with `η` for `η_g` and `C` for `w₀ κ(m⋆ + ε̄)`) hold at every `ℓ' ≥ lA - 3` for some `lA ≥ 5`:
(R1) as `t_ℓ → ∞` and `x_ℓ → x < 2x`, (R2) by `Grid.eventually_two_le_imedEnd_and_le_t_sub_imedEnd`,
(R3) by `Grid.eventually_threshold_ge`. -/
lemma exists_rankA {K : ℕ} (hK : 1 ≤ K) (g : Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (β : ℝ) {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∃ lA : ℕ, 5 ≤ lA ∧ ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      (g.imedEnd g.hyTheta (ℓ' - 1) < g.t ℓ' ∧
        (K : ℝ) * ((g.netSize β ℓ' : ℝ) + K) ≤ (g.t ℓ' : ℝ) - g.imedEnd g.hyTheta (ℓ' - 1) ∧
        2 * ((K : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd g.hyTheta (ℓ' - 1) : ℝ) * Real.log (g.imedEnd g.hyTheta (ℓ' - 1)) ∧
        (K : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      (1 + η) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * η) * ((1 - g.hyGamma ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') - C) := by
  have ht : Filter.Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  obtain ⟨N₁, h₁⟩ := Filter.eventually_atTop.mp ((g.tendsto_logEnd_atTop.eventually_ge_atTop 1).and
    (ht.eventually_ge_atTop (Real.exp (Real.exp 1))))
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.mp (g.eventually_ratio_le hg (by linarith : x < 2 * x))
  obtain ⟨N₃, h₃⟩ := Filter.eventually_atTop.mp
    (g.eventually_two_le_imedEnd_and_le_t_sub_imedEnd hx hg β K)
  obtain ⟨N₄, h₄⟩ := Filter.eventually_atTop.mp
    (g.eventually_threshold_ge (by linarith) hg g.tendsto_hyGamma hη C)
  refine ⟨N₁ + N₂ + N₃ + N₄ + 5, by omega, fun ℓ' hℓ' ↦ ?_⟩
  obtain ⟨hl1, he⟩ := h₁ (ℓ' - 1) (by omega)
  obtain ⟨-, hslog, hlong⟩ := h₃ (ℓ' - 1) (by omega)
  rw [show ℓ' - 1 + 1 = ℓ' by omega] at hslog hlong
  have hpos : 1 ≤ K * (g.netSize β ℓ' + K) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hst : g.imedEnd g.hyTheta (ℓ' - 1) < g.t ℓ' := by omega
  refine ⟨⟨hl1, he, h₂ ℓ' (by omega)⟩, ⟨hst, ?_, ?_, ?_⟩, h₄ ℓ' (by omega)⟩
  · have h : ((K * (g.netSize β ℓ' + K) : ℕ) : ℝ) ≤
        ((g.t ℓ' - g.imedEnd g.hyTheta (ℓ' - 1) : ℕ) : ℝ) := by exact_mod_cast hlong
    rw [Nat.cast_sub hst.le] at h
    push_cast at h
    exact h
  · push_cast [Nat.cast_sub hK] at hslog
    exact hslog
  · have h : K * g.netSize β ℓ' ≤ g.t ℓ' :=
      calc K * g.netSize β ℓ' ≤ K * (g.netSize β ℓ' + K) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ ≤ g.t ℓ' - g.imedEnd g.hyTheta (ℓ' - 1) := hlong
        _ ≤ g.t ℓ' := Nat.sub_le _ _
    exact_mod_cast h

section Constants

variable {α : Type*} [MeasurableSpace α] [Finite α] {ν : Kernel α ℝ}

/-- The largest accuracy `ε̄` of [INC-P000, Definition `def:constA`] is positive when the
accuracies `ε_(θ,c)` of the sub-optimal arms are, `Δ > 0`, `m⋆ < 1` and some arm is
sub-optimal. -/
lemma epsBar_pos {ms Δ : ℝ} (hm1 : ms < 1) (hΔ0 : 0 < Δ) (hne : ∃ c, 0 < gap ν c) {εθ : α → ℝ}
    (hεθ : ∀ c, 0 < gap ν c → 0 < εθ c) :
    0 < min (min (Δ / 5) ((1 - ms) / 2)) (⨅ c : {c : α // 0 < gap ν c}, εθ c) := by
  obtain ⟨c₀, hc₀⟩ := hne
  have : Nonempty {c : α // 0 < gap ν c} := ⟨⟨c₀, hc₀⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite (f := fun c : {c : α // 0 < gap ν c} ↦ εθ c)
  rw [← hc]
  exact lt_min (lt_min (by linarith) (by linarith)) (hεθ c c.property)

/-- The gain `η_g` of [INC-P000, Definition `def:constA`] is positive for `ν ∈ 𝒫`, `Δ` the gap of a
sub-optimal arm, `ε̄ ∈ (0, min(Δ/5, (1 - m⋆)/2)]` and positive constants `c_(θ,c)` at the
sub-optimal arms. -/
lemma etaG_pos (hν : ν ∈ unitBandits α) {ms Δ εb : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : ∃ c, 0 < gap ν c ∧ gap ν c = Δ) {cθ : α → ℝ} (hcθ : ∀ c, 0 < gap ν c → 0 < cθ c)
    (hεb : 0 < εb) (hεbΔ : εb ≤ Δ / 5) (hεbm : εb ≤ (1 - ms) / 2) :
    0 < min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))) := by
  obtain ⟨c₀, hc₀, hΔc⟩ := hΔ
  have hmc : (0 : ℝ) ≤ ∫ x, x ∂(ν c₀) := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₀)).1
  have hgap : gap ν c₀ = ms - ∫ x, x ∂(ν c₀) := by rw [hms]; rfl
  have hm1 : ms < 1 := hms ▸ hν.2
  have hκ : 0 < Real.log (1 / (1 - (ms + εb))) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  refine lt_min (lt_min one_pos (div_pos (by linarith) (by linarith))) ?_
  have : Nonempty {c : α // 0 < gap ν c} := ⟨⟨c₀, hc₀⟩⟩
  obtain ⟨c, hc⟩ := exists_eq_ciInf_of_finite
    (f := fun c : {c : α // 0 < gap ν c} ↦ cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
  rw [← hc]
  exact div_pos (hcθ c c.property) (by positivity)

end Constants

/-- The hypotheses of `Incognita.Statements.P000.threshold_xsup` and
`Incognita.Statements.P000.batch_structure_xsup` hold together: the grid `𝖣_2` (`x = 2`), `w₀ = 1`,
`β = 2`, the margins `ω_ℓ = 1`, the default `ϑ` and `γ` (in their ranges, tending to `0`), the
example instance with `m⋆ = ⨆ m_b`, `Δ = 1/5` and tilts of Lemma `lem:theta` for its sub-optimal
arm, the constants `c_θ`, `ε_θ`, `ε̄`, `η_g` given by their formulas, a rank `lA` with the property
of `ℓ_A` (`exists_rankA`, with `η_g > 0`: `etaG_pos`) and a run of HY (`exists_hy_run`). The batch
`ℓ = lA` satisfies `ℓ ≥ lA - 3` and `ℓ ≥ lA - 4`; the leader, the threshold and the targets are
given by their defining equations, so any run defines them. -/
lemma run_xsup_satisfiable :
    2 ≤ Fintype.card Bool ∧ (1 : ℝ) < 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      Filter.Tendsto dExpTwo.hyTheta Filter.atTop (nhds 0) ∧
      Filter.Tendsto dExpTwo.hyGamma Filter.atTop (nhds 0) ∧
      exampleBandit ∈ unitBandits Bool ∧
      ∃ (ms Δ : ℝ) (θc cθ εθ : Bool → ℝ) (εb ηg : ℝ) (lA : ℕ),
        ms = ⨆ b, ∫ y, id y ∂(exampleBandit b) ∧
        ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = Δ) ∧
          ∀ c, 0 < gap exampleBandit c → Δ ≤ gap exampleBandit c) ∧
        (∀ c, 0 < gap exampleBandit c → 0 < θc c ∧
          ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c) < 1 - ms) ∧
        (∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))) ∧
        (∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))) ∧
        εb = min (min (Δ / 5) ((1 - ms) / 2))
          (⨅ c : {c : Bool // 0 < gap exampleBandit c}, εθ c) ∧
        ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
          (⨅ c : {c : Bool // 0 < gap exampleBandit c},
            cθ c / (2 * Real.log (1 / (1 - (ms + εb))))) ∧
        5 ≤ lA ∧
        (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
          (1 ≤ Real.log (dExpTwo.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (dExpTwo.t (ℓ' - 1) : ℝ) ∧
            dExpTwo.ratio ℓ' ≤ 2 * 2) ∧
          (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) < dExpTwo.t ℓ' ∧
            (Fintype.card Bool : ℝ) * ((dExpTwo.netSize 2 ℓ' : ℝ) + Fintype.card Bool) ≤
              (dExpTwo.t ℓ' : ℝ) - dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) ∧
            2 * ((Fintype.card Bool : ℝ) - 1) * dExpTwo.netSize 2 ℓ' ≤
              (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) : ℝ) *
                Real.log (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1)) ∧
            (Fintype.card Bool : ℝ) * dExpTwo.netSize 2 ℓ' ≤ dExpTwo.t ℓ') ∧
          (1 + ηg) * Real.log (dExpTwo.t (ℓ' + 2)) ≤
            (1 + 2 * ηg) * ((1 - dExpTwo.hyGamma ℓ') * dExpTwo.ratio (ℓ' - 1) ^ 2 *
              Real.log (dExpTwo.t ℓ') - 1 * Real.log (1 / (1 - (ms + εb))))) ∧
        lA - 3 ≤ lA ∧ lA - 4 ≤ lA ∧
        ∃ ω : ℕ → Unit × Bool × ℝ, (∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) ∧
          ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo n
            (history IT.obs IT.action IT.feedback n ω) := by
  have hν := example_instance.1
  have hm1 : (⨆ b, ∫ y, id y ∂(exampleBandit b)) < 1 := iSup_lt_one hν
  choose! θc hθc hpos using fun c (hc : 0 < gap exampleBandit c) ↦
    exists_tilt_of_gap_pos hν rfl hc
  set ms := ⨆ b, ∫ y, id y ∂(exampleBandit b) with hms
  set cθ : Bool → ℝ := fun c ↦ 1 / 2 * min
    (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))
    (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c))) with hcθ
  set εθ : Bool → ℝ := fun c ↦ min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))
    with hεθ
  set εb := min (min ((1 / 5 : ℝ) / 5) ((1 - ms) / 2))
    (⨅ c : {c : Bool // 0 < gap exampleBandit c}, εθ c) with hεb
  set ηg := min (min 1 ((1 / 5 - εb) / (2 * (ms - 1 / 5 + εb))))
    (⨅ c : {c : Bool // 0 < gap exampleBandit c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
    with hηg
  have hΔ := example_min_gap
  have hεb0 : 0 < εb :=
    epsBar_pos hm1 (by norm_num) ⟨false, example_instance.2.2⟩ fun c hc ↦ (hpos c hc).2
  have hηg0 : 0 < ηg :=
    etaG_pos hν rfl hΔ.1 (fun c hc ↦ (hpos c hc).1) hεb0
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨lA, hlA5, hlA⟩ := exists_rankA (K := Fintype.card Bool) (by simp) dExpTwo one_lt_two
    tendsto_ratio_dExpTwo 2 hηg0 (1 * Real.log (1 / (1 - (ms + εb))))
  refine ⟨two_le_card_bool, one_lt_two, tendsto_ratio_dExpTwo, zero_le_one, le_rfl,
    fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ ↦ le_rfl, fun ℓ _ ↦ dExpTwo.hyTheta_mem ℓ,
    fun ℓ _ ↦ dExpTwo.hyGamma_mem ℓ, dExpTwo.tendsto_hyTheta, dExpTwo.tendsto_hyGamma, hν,
    ms, 1 / 5, θc, cθ, εθ, εb, ηg, lA, rfl, hΔ, hθc, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, hlA5, hlA,
    by omega, by omega, exists_hy_run _ _ _ _ _ _⟩

/-- `Incognita.Statements.P000.threshold_xsup`: `run_xsup_satisfiable`, with the batch `ℓ = lA`. -/
alias threshold_xsup_satisfiable := run_xsup_satisfiable

/-- `Incognita.Statements.P000.batch_structure_xsup`: `run_xsup_satisfiable`, with the batch
`ℓ = lA`. -/
alias batch_structure_xsup_satisfiable := run_xsup_satisfiable

/-- `Incognita.Statements.P000.high_batch_evidence`: its hypotheses are the setting of the appendix
"Upper bound when `x = 1`" and a run of HY (`hy_x_one_setting_satisfiable`); the batch, the levels
and the arm are quantified in its conclusion. -/
alias high_batch_evidence_satisfiable := hy_x_one_setting_satisfiable

/-! ### The lemmas with events on the stacks when `x > 1`

`lem:leaderA`, `lem:countsA`, `lem:goodA`, `lem:decompA`: the Dirac instance and the constant
stacks `X c k = m_c`, whose empirical laws are the laws of the arms (`stacks_xsup_satisfiable`). -/

/-- The means `7/10` (arm `true`) and `1/2` (arm `false`) of the Dirac instance. -/
noncomputable abbrev diracMean (b : Bool) : ℝ := if b then 7 / 10 else 1 / 2

/-- The Dirac instance `(δ_(7/10), δ_(1/2))`. -/
noncomputable abbrev diracBandit : Kernel Bool ℝ :=
  Kernel.deterministic diracMean (measurable_of_countable _)

/-- The mean of the arm `b` of the Dirac instance is `m_b`. -/
lemma integral_diracBandit (b : Bool) : ∫ y, id y ∂(diracBandit b) = diracMean b := by
  rw [Kernel.deterministic_apply, integral_dirac, id]

/-- The largest mean of the Dirac instance is `m⋆ = 7/10`. -/
lemma iSup_diracBandit : (⨆ b, ∫ y, id y ∂(diracBandit b)) = 7 / 10 := by
  simp_rw [integral_diracBandit]
  refine le_antisymm (ciSup_le fun b ↦ by cases b <;> norm_num [diracMean]) ?_
  exact (le_ciSup (Set.finite_range diracMean).bddAbove true).trans_eq' (by simp [diracMean])

/-- The Dirac instance is in `𝒫`. -/
lemma diracBandit_mem : diracBandit ∈ unitBandits Bool := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · rw [Kernel.deterministic_apply]
    exact dirac_mem_unitLaws (by cases b <;> norm_num [diracMean])
  · have := iSup_diracBandit
    simp only [id] at this ⊢
    rw [this]
    norm_num

/-- The gaps of the Dirac instance: `Δ_b = 7/10 - m_b`. -/
lemma gap_diracBandit (b : Bool) : gap diracBandit b = 7 / 10 - diracMean b := by
  rw [show gap diracBandit b = (⨆ b', ∫ y, id y ∂(diracBandit b')) - ∫ y, id y ∂(diracBandit b)
    from rfl, iSup_diracBandit, integral_diracBandit]

/-- The smallest positive gap of the Dirac instance is `Δ = 1/5` (arm `false`). -/
lemma dirac_min_gap : (∃ c, 0 < gap diracBandit c ∧ gap diracBandit c = 1 / 5) ∧
    ∀ c, 0 < gap diracBandit c → 1 / 5 ≤ gap diracBandit c := by
  simp only [gap_diracBandit]
  refine ⟨⟨false, by norm_num [diracMean]⟩, fun c hc ↦ ?_⟩
  cases c
  · norm_num [diracMean]
  · norm_num [diracMean] at hc

/-- The empirical law of `n ≥ 1` copies of `y` is `δ_y`. -/
lemma inv_smul_sum_dirac_const {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ((n : ENNReal)⁻¹ • ∑ _i ∈ Finset.range n, Measure.dirac y) = Measure.dirac y := by
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast (show n ≠ 0 by omega)) (ENNReal.natCast_ne_top n),
    one_smul]

/-- The mean of `n ≥ 1` copies of `y` is `y`. -/
lemma sum_const_div {n : ℕ} (hn : 1 ≤ n) (y : ℝ) : (∑ _i ∈ Finset.range n, y) / n = y := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]

/-- The constant stacks `X c k = m_c` of the Dirac instance are in the good event `𝒢_ℓ(ε)` of
[INC-P000, Definition `def:evA`] when `3ε < 1/5`, the levels `z_(ℓ-1)`, `z_ℓ` and the count
threshold are positive, and `D ≤ 𝒦_inf(δ_(1/2), 7/10 - 2ε)`. -/
lemma const_mem_good {ms ε D u : ℝ} (hms : ms = 7 / 10) (U z : ℕ → ℝ) (ℓ : ℕ) (hε : 0 ≤ ε)
    (hε15 : 3 * ε < 1 / 5) (hz1 : 0 < z (ℓ - 1)) (hz : 0 < z ℓ) (hu : 0 < u)
    (hD : D ≤ (dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal) :
    (fun c (_ : ℕ) ↦ diracMean c) ∈
      EvA.good diracBandit true false ms (ms - 1 / 5) ε D u U z ℓ := by
  subst hms
  have hacc : ∀ U', (fun c (_ : ℕ) ↦ diracMean c) ∈ EvA.accurate diracBandit ε U' :=
    fun _ c n hn _ ↦ by rwa [sum_const_div hn, integral_diracBandit, sub_self, abs_zero]
  have hrej : ∀ z' U', 0 < z' →
      (fun c (_ : ℕ) ↦ diracMean c) ∉ EvA.rejectedOpt true (7 / 10 - 1 / 5 + ε) z' U' := by
    rintro z' U' hz' ⟨n, hn, -, hle⟩
    rw [inv_smul_sum_dirac_const hn] at hle
    have h0 : dInf unitLaws (Measure.dirac (diracMean true)) (7 / 10 - 1 / 5 + ε) = 0 :=
      le_antisymm ((dInf_le (dirac_mem_unitLaws (by norm_num [diracMean]))
        (by rw [integral_dirac]; norm_num [diracMean]; linarith)).trans
          (InformationTheory.klDiv_self _).le) zero_le
    rw [h0, mul_zero] at hle
    exact (ENNReal.ofReal_pos.2 hz').ne' (le_antisymm hle zero_le)
  have hcl : ∀ z' U', (fun c (_ : ℕ) ↦ diracMean c) ∉ EvA.climbs diracBandit (7 / 10) ε z' U' := by
    rintro z' U' ⟨c, hc, n, n', hn, hnn', -, -, hm⟩
    rw [sum_const_div (hn.trans hnn')] at hm
    rw [integral_diracBandit] at hc
    cases c
    · norm_num [diracMean] at hm
      linarith
    · norm_num [diracMean] at hc
  have hemp : ∀ n : ℕ, u ≤ n → ((n : ENNReal)⁻¹ • ∑ _i ∈ Finset.range n,
      Measure.dirac (diracMean false)) = diracBandit false := fun n hn ↦ by
    rw [inv_smul_sum_dirac_const (by exact_mod_cast (hu.trans_le hn)), Kernel.deterministic_apply]
  simp only [EvA.good, Set.mem_inter_iff, Set.mem_compl_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hacc _, hacc _⟩, hacc _⟩, hrej _ _ hz1⟩, hrej _ _ hz⟩, hcl _ _⟩, hcl _ _⟩, ?_⟩, ?_⟩
  · rintro ⟨N, hN, hlt⟩
    rw [hemp N hN] at hlt
    exact absurd hlt (not_lt.2 ((ENNReal.ofReal_le_ofReal hD).trans ENNReal.ofReal_toReal_le))
  · rintro ⟨n, hn, hlt⟩
    rw [hemp n hn] at hlt
    exact absurd hlt (not_lt.2 le_self_add)

/-- The hypotheses of `Incognita.Statements.P000.leader_xsup`, `counts_xsup`, `good_batch_xsup` and
`decomposition_xsup` hold together, with the good event: the setting of `run_xsup_satisfiable`
(the grid `𝖣_2`, `w₀ = 1`, `β = 2`, `ω_ℓ = 1`, the default `ϑ` and `γ`) with the Dirac instance
(`a⋆ = true`, `a = false`, `Δ = 1/5`, tilts of Lemma `lem:theta`), a rank `lA` (`exists_rankA`),
`ε = min(ε̄, d_a/(16c⋆))` (so `D_ε ≥ 7d_a/8 > 0` and the margin `ω = 1` suffices:
`dInf_shift_bounds_of_gap_pos`), `ε' = ε̄`, a rank `l1` from which (T1)–(T4) hold (the lemmas of
Lemma `lem:ranksA`, Step 4), the batch `ℓ = l1`, the constant stacks `X c k = m_c`, which lie in
`𝒢_ℓ(ε)` (`const_mem_good`; it contains the events of `leader_xsup` and `counts_xsup`), and a
run of HY whose rewards are read on them. The levels `z`, `D_ε` and the threshold are given by
their defining equations; in `decomposition_xsup`, `i₀ = j = ℓ` and `ε_i = ε` satisfy (b). -/
lemma stacks_xsup_satisfiable :
    2 ≤ Fintype.card Bool ∧ (1 : ℝ) < 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      Filter.Tendsto dExpTwo.hyTheta Filter.atTop (nhds 0) ∧
      Filter.Tendsto dExpTwo.hyGamma Filter.atTop (nhds 0) ∧
      diracBandit ∈ unitBandits Bool ∧ gap diracBandit true = 0 ∧ 0 < gap diracBandit false ∧
      (∀ c (k : ℕ), (fun c (_ : ℕ) ↦ diracMean c) c k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ (ms Δ : ℝ) (θc cθ εθ : Bool → ℝ) (εb ηg : ℝ) (lA l1 : ℕ) (ε ε' : ℝ),
        ms = ⨆ b, ∫ y, id y ∂(diracBandit b) ∧
        ((∃ c, 0 < gap diracBandit c ∧ gap diracBandit c = Δ) ∧
          ∀ c, 0 < gap diracBandit c → Δ ≤ gap diracBandit c) ∧
        (∀ c, 0 < gap diracBandit c → 0 < θc c ∧
          ∫ y, Real.exp (θc c * (y - ms)) ∂(diracBandit c) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(diracBandit c) < 1 - ms) ∧
        (∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(diracBandit c)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(diracBandit c)))) ∧
        (∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))) ∧
        εb = min (min (Δ / 5) ((1 - ms) / 2))
          (⨅ c : {c : Bool // 0 < gap diracBandit c}, εθ c) ∧
        ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
          (⨅ c : {c : Bool // 0 < gap diracBandit c},
            cθ c / (2 * Real.log (1 / (1 - (ms + εb))))) ∧
        5 ≤ lA ∧
        (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
          (1 ≤ Real.log (dExpTwo.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (dExpTwo.t (ℓ' - 1) : ℝ) ∧
            dExpTwo.ratio ℓ' ≤ 2 * 2) ∧
          (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) < dExpTwo.t ℓ' ∧
            (Fintype.card Bool : ℝ) * ((dExpTwo.netSize 2 ℓ' : ℝ) + Fintype.card Bool) ≤
              (dExpTwo.t ℓ' : ℝ) - dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) ∧
            2 * ((Fintype.card Bool : ℝ) - 1) * dExpTwo.netSize 2 ℓ' ≤
              (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) : ℝ) *
                Real.log (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1)) ∧
            (Fintype.card Bool : ℝ) * dExpTwo.netSize 2 ℓ' ≤ dExpTwo.t ℓ') ∧
          (1 + ηg) * Real.log (dExpTwo.t (ℓ' + 2)) ≤
            (1 + 2 * ηg) * ((1 - dExpTwo.hyGamma ℓ') * dExpTwo.ratio (ℓ' - 1) ^ 2 *
              Real.log (dExpTwo.t ℓ') - 1 * Real.log (1 / (1 - (ms + εb))))) ∧
        0 < ε ∧ ε ≤ εb ∧ 0 < ε' ∧ ε' ≤ εb ∧
        0 < (dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε ∧
        lA + 3 ≤ l1 ∧
        (∀ ℓ' : ℕ, l1 ≤ ℓ' →
          1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (dExpTwo.t (ℓ' - 2)) ^ ((2 : ℝ) - 1) ∧
          2 * (2 * 2) ^ 3 ≤ ((dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε) *
            Real.log (dExpTwo.t (ℓ' - 1)) ^ ((2 : ℝ) - 1) ∧
          2 * 1 ≤ min ε ε' * dExpTwo.netSize 2 (ℓ' - 2) ∧
          1 * Real.log (1 / (1 - (ms + εb))) ≤
            ε * Real.log (dExpTwo.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
          (Fintype.card Bool : ℝ) + 1 + 8 * (2 * 2) ^ 2 * Real.log (dExpTwo.t (ℓ' + 1)) / ε' ^ 2 ≤
            dExpTwo.netSize 2 (ℓ' + 1)) ∧
        lA ≤ l1 ∧ 2 * 1 ≤ ε * dExpTwo.netSize 2 l1 ∧
        (dInf unitLaws (diracBandit false) (ms + ε)).toReal + 2 * ε ≤
          (1 + (fun _ : ℕ ↦ (1 : ℝ)) (l1 - 1)) *
            ((dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε) ∧
        (fun c (_ : ℕ) ↦ diracMean c) ∈ EvA.good diracBandit true false ms (ms - Δ) ε
          ((dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε)
          (Real.log (dExpTwo.t (l1 - 2)) / Real.log (1 / (1 - (ms + ε))))
          (fun k ↦ (dExpTwo.netSize 2 k : ℝ))
          (fun k ↦ (1 - dExpTwo.hyGamma (k - 1)) * dExpTwo.ratio (k - 2) ^ 2 *
            Real.log (dExpTwo.t (k - 1)) - 1 * Real.log (1 / (1 - (ms + εb)))) l1 ∧
        ∃ ω : ℕ → Unit × Bool × ℝ,
          (∀ n, IT.feedback n ω = (fun c (_ : ℕ) ↦ diracMean c) (IT.action n ω)
            (pullCount IT.action (IT.action n ω) n ω)) ∧
          ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo n
            (history IT.obs IT.action IT.feedback n ω) := by
  have hν := diracBandit_mem
  have hms7 := iSup_diracBandit
  have hm1 : (⨆ b, ∫ y, id y ∂(diracBandit b)) < 1 := iSup_lt_one hν
  have hgapf : gap diracBandit false = 1 / 5 := by rw [gap_diracBandit]; norm_num [diracMean]
  have hgapt : gap diracBandit true = 0 := by rw [gap_diracBandit]; norm_num [diracMean]
  have hgf : 0 < gap diracBandit false := by rw [hgapf]; norm_num
  choose! θc hθc hpos using fun c (hc : 0 < gap diracBandit c) ↦ exists_tilt_of_gap_pos hν rfl hc
  set ms := ⨆ b, ∫ y, id y ∂(diracBandit b) with hms
  set cθ : Bool → ℝ := fun c ↦ 1 / 2 * min
    (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(diracBandit c)))
    (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(diracBandit c))) with hcθ
  set εθ : Bool → ℝ := fun c ↦ min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))
    with hεθ
  set εb := min (min ((1 / 5 : ℝ) / 5) ((1 - ms) / 2))
    (⨅ c : {c : Bool // 0 < gap diracBandit c}, εθ c) with hεb
  set ηg := min (min 1 ((1 / 5 - εb) / (2 * (ms - 1 / 5 + εb))))
    (⨅ c : {c : Bool // 0 < gap diracBandit c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
    with hηg
  have hεb0 : 0 < εb := epsBar_pos hm1 (by norm_num) ⟨false, hgf⟩ fun c hc ↦ (hpos c hc).2
  have hεbΔ : εb ≤ 1 / 5 / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hεb1 : εb ≤ (1 - ms) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηg0 : 0 < ηg := etaG_pos hν rfl dirac_min_gap.1 (fun c hc ↦ (hpos c hc).1) hεb0 hεbΔ hεb1
  obtain ⟨lA, hlA5, hlA⟩ := exists_rankA (K := Fintype.card Bool) (by simp) dExpTwo one_lt_two
    tendsto_ratio_dExpTwo 2 hηg0 (1 * Real.log (1 / (1 - (ms + εb))))
  -- the accuracy `ε`, small enough for the margin `ω = 1`
  have hda := toReal_dInf_pos hν hgf
  have hcs : 0 < (2 - ms) / (1 - ms) := div_pos (by linarith) (by linarith)
  set ε := min εb (1 * (dInf unitLaws (diracBandit false) ms).toReal / (16 * ((2 - ms) / (1 - ms))))
    with hεdef
  have hε0 : 0 < ε := lt_min hεb0 (by positivity)
  have hεεb : ε ≤ εb := min_le_left _ _
  obtain ⟨-, h78, -, -, hmarg⟩ := dInf_shift_bounds_of_gap_pos hν hgf one_pos le_rfl hε0
    (by rw [← hms]; linarith) (min_le_right _ _)
  rw [← hms] at h78 hmarg hda
  have hD0 : 0 < (dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε := by linarith
  have hκ : ∀ e, 0 ≤ e → e ≤ εb → 0 < Real.log (1 / (1 - (ms + e))) := fun e he he' ↦
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  -- the rank `l1` of (T1)–(T4)
  have e1 := (Filter.tendsto_sub_atTop_nat 2).eventually
    (dExpTwo.eventually_le_mul_logEnd_rpow one_lt_two (hκ ε hε0.le hεεb) 1)
  have e2 := (Filter.tendsto_sub_atTop_nat 1).eventually
    (dExpTwo.eventually_le_mul_logEnd_rpow one_lt_two hD0 (2 * (2 * 2) ^ 3))
  have e3 := (Filter.tendsto_sub_atTop_nat 2).eventually
    (dExpTwo.eventually_le_netSize two_pos (2 * 1 / min ε εb))
  have e4 := (Filter.tendsto_sub_atTop_nat 2).eventually (dExpTwo.eventually_le_mul_logEnd
    (div_pos hε0 (hκ εb hεb0.le le_rfl)) (1 * Real.log (1 / (1 - (ms + εb)))))
  have e5 := dExpTwo.eventually_add_mul_logEnd_le_netSize tendsto_ratio_dExpTwo one_lt_two
    (C := 8 * (2 * 2) ^ 2 / εb ^ 2) (by positivity) (Fintype.card Bool)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and e5))))
  have hT : ∀ ℓ' : ℕ, N + lA + 3 ≤ ℓ' →
      1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (dExpTwo.t (ℓ' - 2)) ^ ((2 : ℝ) - 1) ∧
      2 * (2 * 2) ^ 3 ≤ ((dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε) *
        Real.log (dExpTwo.t (ℓ' - 1)) ^ ((2 : ℝ) - 1) ∧
      2 * 1 ≤ min ε εb * dExpTwo.netSize 2 (ℓ' - 2) ∧
      1 * Real.log (1 / (1 - (ms + εb))) ≤
        ε * Real.log (dExpTwo.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
      (Fintype.card Bool : ℝ) + 1 + 8 * (2 * 2) ^ 2 * Real.log (dExpTwo.t (ℓ' + 1)) / εb ^ 2 ≤
        dExpTwo.netSize 2 (ℓ' + 1) := by
    intro ℓ' hℓ'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN ℓ' (by omega)
    have hm : 0 < min ε εb := lt_min hε0 hεb0
    refine ⟨h1, h2, ?_, ?_, ?_⟩
    · rwa [div_le_iff₀' hm] at h3
    · rw [mul_div_right_comm]
      exact h4
    · rw [mul_div_right_comm]
      exact h5
  -- the levels `z_k` are positive from `lA + 1` on, by (R3) and (R1)
  have hz : ∀ k, lA + 1 ≤ k → 0 < (1 - dExpTwo.hyGamma (k - 1)) * dExpTwo.ratio (k - 2) ^ 2 *
      Real.log (dExpTwo.t (k - 1)) - 1 * Real.log (1 / (1 - (ms + εb))) := by
    intro k hk
    have h3 := (hlA (k - 1) (by omega)).2.2
    have h1 := (hlA (k + 2) (by omega)).1.1
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 - 1 = k - 2 by omega] at h3
    rw [show k + 2 - 1 = k + 1 by omega] at h1
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  set l1 := N + lA + 3 with hl1
  have hu : 0 < Real.log (dExpTwo.t (l1 - 2)) / Real.log (1 / (1 - (ms + ε))) := by
    have h1 := (hlA (l1 - 1) (by omega)).1.1
    rw [show l1 - 1 - 1 = l1 - 2 by omega] at h1
    exact div_pos (by linarith) (hκ ε hε0.le hεεb)
  have hw : 2 * 1 ≤ ε * dExpTwo.netSize 2 l1 := by
    have h := (hT (l1 + 2) (by omega)).2.2.1
    rw [show l1 + 2 - 2 = l1 by omega] at h
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hgood := const_mem_good (D := (dInf unitLaws (diracBandit false) (ms - 2 * ε)).toReal - ε)
    hms7 (fun k ↦ (dExpTwo.netSize 2 k : ℝ))
    (fun k ↦ (1 - dExpTwo.hyGamma (k - 1)) * dExpTwo.ratio (k - 2) ^ 2 *
      Real.log (dExpTwo.t (k - 1)) - 1 * Real.log (1 / (1 - (ms + εb)))) l1 hε0.le
    (by linarith) (hz _ (by omega)) (hz _ (by omega)) hu (by linarith)
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω : ℕ → Unit × Bool × ℝ,
      (∀ n, IT.feedback n ω = diracMean (IT.action n ω)) ∧
      ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo n
        (history IT.obs IT.action IT.feedback n ω) :=
    ((IT.isAlgEnvSeq_trajMeasure (hyAlg 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo)
      (Environment.ofSeq (fun _ ↦ ()) (fun _ ↦ diracMean) fun _ ↦ measurable_of_countable _)
      ).feedback_ofSeq_ae_all_eq.and (hyAlg_ae_action_eq _ _ _ _ _ _ _)).exists
  refine ⟨two_le_card_bool, one_lt_two, tendsto_ratio_dExpTwo, zero_le_one, le_rfl,
    fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ ↦ le_rfl, fun ℓ _ ↦ dExpTwo.hyTheta_mem ℓ,
    fun ℓ _ ↦ dExpTwo.hyGamma_mem ℓ, dExpTwo.tendsto_hyTheta, dExpTwo.tendsto_hyGamma, hν, hgapt,
    hgf, fun c _ ↦ by cases c <;> norm_num [diracMean], ms, 1 / 5, θc, cθ, εθ, εb, ηg, lA, l1, ε,
    εb, rfl, hgapf ▸ dirac_min_gap, hθc, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, hlA5, hlA, hε0, hεεb,
    hεb0, le_rfl, hD0, by omega, fun ℓ' hℓ' ↦ hT ℓ' hℓ', by omega, hw, by linarith, hgood, ω,
    hω1, hω2⟩

/-- `Incognita.Statements.P000.leader_xsup`: `stacks_xsup_satisfiable`, with the batch `ℓ = l1`
(`ℓ ≥ lA`, `2 w₀ ≤ ε U_ℓ`) and the events of the lemma (components of the good event). -/
alias leader_xsup_satisfiable := stacks_xsup_satisfiable

/-- `Incognita.Statements.P000.counts_xsup`: `stacks_xsup_satisfiable`. -/
alias counts_xsup_satisfiable := stacks_xsup_satisfiable

/-- `Incognita.Statements.P000.good_batch_xsup`: `stacks_xsup_satisfiable`. -/
alias good_batch_xsup_satisfiable := stacks_xsup_satisfiable

/-- `Incognita.Statements.P000.decomposition_xsup`: `stacks_xsup_satisfiable`; its items are
satisfied with `ℓ = l1` in (a) and `i₀ = j = l1`, `ε_i = ε` in (b). -/
alias decomposition_xsup_satisfiable := stacks_xsup_satisfiable

end Incognita.P000
