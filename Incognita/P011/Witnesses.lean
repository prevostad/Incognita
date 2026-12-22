/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.InfoModel
public import Incognita.P000.UpperBound
public import Incognita.P000.Witnesses
public import Incognita.BatchedBandits.Profile
public import Incognita.BatchedBandits.Thinned
public import Incognita.P011.Approach
public import Incognita.P011.HYLevels

/-! # Joint satisfiability of the hypotheses of the frozen statements of P011

For each frozen statement `Incognita.Statements.P011.<name>`, the lemma
`Incognita.P011.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once.

The arms are `Bool` (two arms, `K = 2`); the instance is the Bernoulli instance
`(Ber(0.7), Ber(0.5))` of `Incognita.P006.example_instance` (`Incognita.P000.exampleBandit`; arm
`false` is sub-optimal); the ratio limit is `x = 2`. The learner of the doubly anytime model that
satisfies (H1)–(H2) of Theorem `thm:main` on every grid of `𝒢_2` is HY with its default parameters
(`hyFamily`): it is in `𝓜_0` (`Incognita.P000.hy_infoModel_zero`), consistent at the batch ends of
every convergent grid (`Incognita.P000.hy_isConsistent`), and its counts at the batch ends divided
by `log t_ℓ` converge (`Incognita.P000.hy_tendsto_count`), hence are bounded above. This is the
explicit instance of the paper (Example `ex:instance`, with `x = 2` instead of `3/2`).

The profile of the lemmas on profiles is `t ↦ c log t`, which does not depend on the grid
(`isProfile_const`); its ratio at the batch ends is `c` (`log t_ℓ > 0` for `ℓ ≥ 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits Incognita.P006 Incognita.P000

/-- HY with its default parameters (`w₀ = 1`, `β = 2`), run on each grid. -/
noncomputable abbrev hyFamily : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ :=
  fun g ↦ hy 1 2 g

/-- The logarithms `log t_ℓ` of the batch ends of a grid are positive for `ℓ ≥ 1`. -/
lemma eventually_log_t_pos {K : ℕ} (g : Grid K) :
    ∀ᶠ ℓ in atTop, 0 < Real.log (g.t ℓ) :=
  eventually_atTop.2 ⟨1, fun _ hℓ ↦ g.logEnd_pos hℓ⟩

/-- (H1) for HY: on every grid with ratio limit `x ≥ 1`, it is consistent at the batch ends. -/
lemma hyFamily_isConsistent {x : ℝ} (hx : 1 ≤ x) (g : Grid (Fintype.card Bool))
    (hg : Tendsto g.ratio atTop (nhds x)) :
    IsConsistentAtBatchEnds (hyFamily g) g (unitBandits Bool) :=
  Incognita.P000.hy_isConsistent two_le_card_bool g hx hg zero_le_one le_rfl

/-- (H2) for HY: on every grid with ratio limit `x ≥ 1`, its counts of a sub-optimal arm at the
batch ends, divided by `log t_ℓ`, are eventually bounded above (they converge). -/
lemma hyFamily_bounded {x : ℝ} (hx : 1 ≤ x) (g : Grid (Fintype.card Bool))
    (hg : Tendsto g.ratio atTop (nhds x)) (ν : Kernel Bool ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits Bool) {a : Bool} (ha : 0 < gap ν a) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop,
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (hyFamily g) (Environment.bandit ν))) / Real.log (g.t ℓ) ≤ C :=
  ⟨_, (Incognita.P000.hy_tendsto_count two_le_card_bool g hx hg zero_le_one le_rfl ν hν
    ha).eventually (eventually_le_nhds (lt_add_one _))⟩

/-! ### Theorem `thm:main` -/

/-- `Incognita.Statements.P011.main_lower`: `x = 2`, HY with its default parameters, the example
instance and its sub-optimal arm `false`. -/
lemma main_lower_satisfiable :
    ∃ (x : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 < x ∧
      InfoModel (0 : ℕ∞) π ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      (∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (nhds x) →
        IsConsistentAtBatchEnds (π g) g (unitBandits Bool)) ∧
      (∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (nhds x) →
        ∃ C : ℝ, ∀ᶠ ℓ in atTop,
          (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ) ≤ C) :=
  ⟨2, hyFamily, exampleBandit, inferInstance, false, two_le_card_bool, one_lt_two,
    Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl, example_instance.1,
    example_instance.2.2, fun g hg ↦ hyFamily_isConsistent one_le_two g hg,
    fun g hg ↦ hyFamily_bounded one_le_two g hg _ example_instance.1 example_instance.2.2⟩

/-- `Incognita.Statements.P011.main_exists_grid` has the hypotheses of `main_lower`. -/
alias main_exists_grid_satisfiable := main_lower_satisfiable

/-- `Incognita.Statements.P011.main_regret_lower`: `x = 2`, HY with its default parameters, the
example instance and its sub-optimal arm `false`; (H2) for every sub-optimal arm. -/
lemma main_regret_lower_satisfiable :
    ∃ (x : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 < x ∧
      InfoModel (0 : ℕ∞) π ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      (∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (nhds x) →
        IsConsistentAtBatchEnds (π g) g (unitBandits Bool)) ∧
      (∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (nhds x) → ∀ c : Bool,
        0 < gap ν c → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
          (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ) ≤ C) :=
  ⟨2, hyFamily, exampleBandit, inferInstance, false, two_le_card_bool, one_lt_two,
    Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl, example_instance.1,
    example_instance.2.2, fun g hg ↦ hyFamily_isConsistent one_le_two g hg,
    fun g hg _ hc ↦ hyFamily_bounded one_le_two g hg _ example_instance.1 hc⟩

/-- `Incognita.Statements.P011.main_regret_exists_grid` has the hypotheses of
`main_regret_lower`. -/
alias main_regret_exists_grid_satisfiable := main_regret_lower_satisfiable

/-! ### Corollaries `cor:answer` and `cor:hy` -/

/-- `Incognita.Statements.P011.no_learner_both_levels`: two arms and `x = 2`. -/
lemma no_learner_both_levels_satisfiable : ∃ x : ℝ, 2 ≤ Fintype.card Bool ∧ 1 < x :=
  ⟨2, two_le_card_bool, one_lt_two⟩

/-- `Incognita.Statements.P011.hy_levels`: two arms, `x = 2`, the example instance and its
sub-optimal arm `false`. -/
lemma hy_levels_satisfiable :
    ∃ (x : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      Nonempty Bool ∧ 1 < x ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨2, exampleBandit, inferInstance, false, two_le_card_bool, inferInstance, one_lt_two,
    example_instance.1, example_instance.2.2⟩

/-- `Incognita.Statements.P011.hy_exists_grid` has the hypotheses of `hy_levels`. -/
alias hy_exists_grid_satisfiable := hy_levels_satisfiable

/-! ### The lemmas of Appendix B -/

/-- `Incognita.Statements.P011.prefix_profile`: HY with its default parameters, the example
instance and the arm `false`. -/
lemma prefix_profile_satisfiable :
    ∃ (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (_ : Bool), 2 ≤ Fintype.card Bool ∧ InfoModel (0 : ℕ∞) π ∧
      ν ∈ unitBandits Bool :=
  ⟨hyFamily, exampleBandit, inferInstance, false, two_le_card_bool,
    Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl, example_instance.1⟩

/-- The prefix `(2)` for two arms. -/
def prefixTwo : GridPrefix (Fintype.card Bool) where
  len := 1
  t := fun _ ↦ 2
  one_le_len := le_rfl
  le_t_one := max_two_card_bool_le
  lt_succ := fun _ hj hj1 ↦ absurd hj1 (by omega)

/-- `Incognita.Statements.P011.exact_continuation`: `x = 2` and the prefix `(2)`. -/
lemma exact_continuation_satisfiable :
    ∃ (x : ℝ) (_ : GridPrefix (Fintype.card Bool)), 1 < x :=
  ⟨2, prefixTwo, one_lt_two⟩

/-- The profile `t ↦ c log t`, for `c ≥ 0`: it does not depend on the grid. -/
lemma isProfile_mul_log {K : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsProfile (fun (_ : Grid K) (t : ℕ) ↦ c * Real.log t) :=
  isProfile_const (fun _ ht ↦ mul_nonneg hc (Real.log_nonneg (by exact_mod_cast ht)))
    fun _ ha _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (Nat.lt_of_lt_of_le zero_lt_one ha)) (by exact_mod_cast hab)) hc

/-- On every grid, the ratio of the profile `t ↦ c log t` at the batch ends is eventually `c`, so
its `liminf` at the ends is at least every `c' < c`. -/
lemma eventually_lt_mul_log_div {K : ℕ} (g : Grid K) {c c' : ℝ} (hc' : c' < c) :
    ∀ᶠ ℓ in atTop, c' < c * Real.log (g.t ℓ) / Real.log (g.t ℓ) := by
  filter_upwards [eventually_log_t_pos g] with ℓ hℓ
  rwa [mul_div_assoc, div_self hℓ.ne', mul_one]

/-- `Incognita.Statements.P011.trivial_level`: two arms, `x = 1`, `γ = 1`, the profile `log t`
and the sequential grid `𝖲_2`, whose ratios tend to `1`. -/
lemma trivial_level_satisfiable :
    ∃ (x γ : ℝ) (φ : Grid (Fintype.card Bool) → ℕ → ℝ) (g : Grid (Fintype.card Bool)),
      1 ≤ x ∧ 0 < γ ∧ IsProfile φ ∧ Tendsto g.ratio atTop (nhds x) ∧
      ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ) :=
  ⟨1, 1, fun _ t ↦ 1 * Real.log t, seqTwo, le_rfl, zero_lt_one, isProfile_mul_log zero_le_one,
    tendsto_ratio_seqTwo, fun _ hc ↦ eventually_lt_mul_log_div seqTwo (by simpa using hc)⟩

/-- `Incognita.Statements.P011.diagonal`: two arms, `x = 2`, `γ = 1` and the profile `4 log t`,
whose ratio at the batch ends of every grid is `4 = x² γ`. -/
lemma diagonal_satisfiable :
    ∃ (x γ : ℝ) (φ : Grid (Fintype.card Bool) → ℕ → ℝ), 1 < x ∧ 0 < γ ∧ IsProfile φ ∧
      ∀ g : Grid (Fintype.card Bool), Tendsto g.ratio atTop (nhds x) →
        ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ) :=
  ⟨2, 1, fun _ t ↦ 4 * Real.log t, one_lt_two, zero_lt_one, isProfile_mul_log (by norm_num),
    fun g _ _ hc ↦ eventually_lt_mul_log_div g (by norm_num at hc ⊢; linarith)⟩

/-! ### Section 4.1: Theorems `thm:approach`, `thm:m1` and Corollary `cor:infimum` -/

/-- `Incognita.Statements.P011.approach`: two arms, `x = 2` and `η = 1`. -/
lemma approach_satisfiable : ∃ x η : ℝ, 2 ≤ Fintype.card Bool ∧ 1 < x ∧ 0 < η :=
  ⟨2, 1, two_le_card_bool, one_lt_two, one_pos⟩

/-- `Incognita.Statements.P011.m1_levels`: two arms. -/
lemma m1_levels_satisfiable : 2 ≤ Fintype.card Bool := two_le_card_bool

/-- `Incognita.Statements.P011.infimum`: two arms, `x = 2`, the example instance and its
sub-optimal arm `false`. -/
lemma infimum_satisfiable :
    ∃ (x : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      1 < x ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨2, exampleBandit, inferInstance, false, two_le_card_bool, one_lt_two, example_instance.1,
    example_instance.2.2⟩

/-! ### Appendix C: Lemmas `lem:batchfn` and `lem:thinned` -/

/-- The learner `firstRewardAlg true false g` (`Incognita.BatchedBandits.firstRewardAlg`) is
deterministic: it is an `Algorithm.deterministic`. -/
lemma firstRewardAlg_isDeterministic {K : ℕ} (g : Grid K) :
    (firstRewardAlg true false g : Algorithm Unit Bool ℝ).IsDeterministic := by
  unfold firstRewardAlg
  infer_instance

/-- `Incognita.Statements.P011.batch_actions`: the sequential grid `𝖲_2` and the deterministic
learner `firstRewardAlg true false 𝖲_2`, batched on it, which uses the rewards. -/
lemma batch_actions_satisfiable :
    ∃ (κ : Grid (Fintype.card Bool)) (π : Algorithm Unit Bool ℝ) (_ : ℕ),
      2 ≤ Fintype.card Bool ∧ π.IsDeterministic ∧ IsBatched π κ :=
  ⟨seqTwo, firstRewardAlg true false seqTwo, 0, two_le_card_bool,
    firstRewardAlg_isDeterministic seqTwo,
    isBatched_firstRewardAlg true false seqTwo⟩

/-- `Incognita.Statements.P011.batch_actions_model`: the deterministic family
`κ ↦ firstRewardAlg true false κ`, in `𝓜_0`. -/
lemma batch_actions_model_satisfiable :
    ∃ π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ, 2 ≤ Fintype.card Bool ∧
      (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π :=
  ⟨fun κ ↦ firstRewardAlg true false κ, two_le_card_bool, firstRewardAlg_isDeterministic,
    infoModel_firstRewardAlg true false⟩

/-- `Incognita.Statements.P011.thinned_grid`: `y = 2` and the sequential grid `𝖲_2`. -/
lemma thinned_grid_satisfiable : ∃ (y : ℝ) (_ : Grid (Fintype.card Bool)), 1 < y :=
  ⟨2, seqTwo, one_lt_two⟩

/-- `Incognita.Statements.P011.thinned_ends_lt`: `y = 2`, the grid `𝖲_2` twice, and the round
`t = 3`. -/
lemma thinned_ends_lt_satisfiable :
    ∃ (y : ℝ) (g g' : Grid (Fintype.card Bool)) (t : ℕ), 1 < y ∧
      Set.range g.t ∩ Set.Iio t = Set.range g'.t ∩ Set.Iio t :=
  ⟨2, seqTwo, seqTwo, 3, one_lt_two, rfl⟩

/-- The ratios of the doubly exponential grid tend to `2` (they are all `2` from `ℓ = 2` on). -/
lemma tendsto_ratio_doublyExp {K s : ℕ} (hs : max 2 K ≤ s) :
    Tendsto (Grid.doublyExp s hs).ratio atTop (nhds 2) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨2, fun _ hℓ ↦ (Grid.ratio_doublyExp hℓ).symm⟩)

/-- `Incognita.Statements.P011.thinned_eventually_eq`: `y = 3 / 2`, `x = 2` and the doubly
exponential grid `t ℓ = 2 ^ 2 ^ (ℓ - 1)`, whose ratios tend to `2`. -/
lemma thinned_eventually_eq_satisfiable :
    ∃ (x y : ℝ) (g : Grid (Fintype.card Bool)), 1 < y ∧ y < x ∧
      Tendsto g.ratio atTop (nhds x) :=
  ⟨2, 3 / 2, Grid.doublyExp 2 max_two_card_bool_le, by norm_num, by norm_num,
    tendsto_ratio_doublyExp _⟩

/-! ### Appendix C: the postponed learner -/

/-- `Incognita.Statements.P011.virtual`: `y = 2` and the deterministic family
`κ ↦ firstRewardAlg true false κ`, in `𝓜_0`. -/
lemma virtual_satisfiable :
    ∃ (y : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ), 2 ≤ Fintype.card Bool ∧
      1 < y ∧ (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π :=
  ⟨2, fun κ ↦ firstRewardAlg true false κ, two_le_card_bool, one_lt_two,
    firstRewardAlg_isDeterministic, infoModel_firstRewardAlg true false⟩

/-- `Incognita.Statements.P011.virtual_full` has the hypotheses of `batch_actions_model`. -/
alias virtual_full_satisfiable := batch_actions_model_satisfiable

/-- `Incognita.Statements.P011.window`: `y = 2`, the family `κ ↦ firstRewardAlg true false κ` and
`k = 1` (the grid, the history `v` and the arm `c` are arbitrary). -/
lemma window_satisfiable :
    ∃ (y : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (k : ℕ),
      2 ≤ Fintype.card Bool ∧ 1 < y ∧ (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π ∧
      1 ≤ k :=
  ⟨2, fun κ ↦ firstRewardAlg true false κ, 1, two_le_card_bool, one_lt_two,
    firstRewardAlg_isDeterministic, infoModel_firstRewardAlg true false, le_rfl⟩

/-- `Incognita.Statements.P011.window_full`: the family `κ ↦ firstRewardAlg true false κ` and
`k = 1`. -/
lemma window_full_satisfiable :
    ∃ (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (k : ℕ), 2 ≤ Fintype.card Bool ∧
      (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π ∧ 1 ≤ k :=
  ⟨fun κ ↦ firstRewardAlg true false κ, 1, two_le_card_bool, firstRewardAlg_isDeterministic,
    infoModel_firstRewardAlg true false, le_rfl⟩

/-- With `t̃_1 = 2` (two arms), `L_1 = 1 + log 2` satisfies `L_1⁴ ≥ K + 1 = 3` and
`L_1 ^ (2K + 4) = L_1⁸ ≤ 1022`. -/
lemma one_add_log_two_bounds :
    (Fintype.card Bool : ℝ) + 1 ≤ (1 + Real.log 2) ^ 4 ∧
      (1 + Real.log 2) ^ (2 * Fintype.card Bool + 4) ≤ 1022 := by
  have h1 : (3 / 2 : ℝ) ≤ 1 + Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : 1 + Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
  rw [Fintype.card_bool]
  refine ⟨?_, ?_⟩
  · calc ((2 : ℕ) : ℝ) + 1 ≤ (3 / 2) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 4
  · calc (1 + Real.log 2) ^ (2 * 2 + 4) ≤ 2 ^ (2 * 2 + 4) :=
          pow_le_pow_left₀ (by linarith) h2 _
      _ ≤ 1022 := by norm_num

/-- The first end of the thinned grid of `𝖲_2` is `2`. -/
lemma thin_seqTwo_t_one {y : ℝ} (hy : 1 < y) : (seqTwo.thin hy).t 1 = 2 := by
  rw [Grid.thin_t, Grid.thinSeq_one]
  change (Grid.sequential 2 max_two_card_bool_le).t 1 = 2
  rw [Grid.sequential_t le_rfl]

/-- `2 ^ 10 = 1024` for the real power. -/
lemma two_rpow_ten : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
  rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- `Incognita.Statements.P011.postpone`: `y = 10`, the family `κ ↦ firstRewardAlg true false κ`,
the grid `𝖲_2` and `k = 1`, at which the hypotheses of (c) hold too: `t̃_1 = 2`, `T_1 = 2 ^ 10`,
`Δ_1 = 1022 ≥ L_1⁸` and `L_1⁴ ≥ 3` (`ν` and `c` are arbitrary). -/
lemma postpone_satisfiable :
    ∃ (y : ℝ) (hy : 1 < y) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ)
      (g : Grid (Fintype.card Bool)) (k : ℕ), 2 ≤ Fintype.card Bool ∧
      (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π ∧ 1 ≤ k ∧
      (Fintype.card Bool : ℝ) + 1 ≤ (1 + Real.log ((g.thin hy).t k)) ^ 4 ∧
      (1 + Real.log ((g.thin hy).t k)) ^ (2 * Fintype.card Bool + 4) ≤
        ((⌈((g.thin hy).t k : ℝ) ^ y⌉₊ - (g.thin hy).t k : ℕ) : ℝ) := by
  refine ⟨10, by norm_num, fun κ ↦ firstRewardAlg true false κ, seqTwo, 1, two_le_card_bool,
    firstRewardAlg_isDeterministic, infoModel_firstRewardAlg true false, le_rfl, ?_⟩
  rw [thin_seqTwo_t_one]
  have hT : ⌈((2 : ℕ) : ℝ) ^ (10 : ℝ)⌉₊ = 1024 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hT]
  refine ⟨by exact_mod_cast one_add_log_two_bounds.1, ?_⟩
  exact_mod_cast one_add_log_two_bounds.2.trans (by norm_num)

/-- `Incognita.Statements.P011.postpone_full`: the family `κ ↦ firstRewardAlg true false κ`, the
grid `g = 𝖲_2` thinned with exponent `10` (`t_1 = 2`, `t_2 ≥ 2 ^ 10`) and `k = 1`, at which the
hypotheses of (c) hold too (`Δ_1 = t_2 - 2 ≥ 1022 ≥ L_1⁸`, `L_1⁴ ≥ 3`). -/
lemma postpone_full_satisfiable :
    ∃ (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (g : Grid (Fintype.card Bool))
      (k : ℕ), 2 ≤ Fintype.card Bool ∧ (∀ κ, (π κ).IsDeterministic) ∧ InfoModel (0 : ℕ∞) π ∧
      1 ≤ k ∧ (Fintype.card Bool : ℝ) + 1 ≤ (1 + Real.log (g.t k)) ^ 4 ∧
      (1 + Real.log (g.t k)) ^ (2 * Fintype.card Bool + 4) ≤ ((g.t (k + 1) - g.t k : ℕ) : ℝ) := by
  have hy : (1 : ℝ) < 10 := by norm_num
  refine ⟨fun κ ↦ firstRewardAlg true false κ, seqTwo.thin hy, 1, two_le_card_bool,
    firstRewardAlg_isDeterministic, infoModel_firstRewardAlg true false, le_rfl, ?_⟩
  have h2' : (1024 : ℝ) ≤ (seqTwo.thin hy).t 2 := by
    have h := seqTwo.rpow_le_thinSeq_succ_succ 10 0
    have h1 : ((seqTwo.thinSeq 10 1 : ℕ) : ℝ) = 2 := by
      rw [← Grid.thin_t _ hy, thin_seqTwo_t_one]
      norm_num
    rw [h1, two_rpow_ten] at h
    exact h
  rw [thin_seqTwo_t_one]
  refine ⟨by exact_mod_cast one_add_log_two_bounds.1, ?_⟩
  refine one_add_log_two_bounds.2.trans ?_
  have h2'' : 2 ≤ (seqTwo.thin hy).t 2 := by
    have : (2 : ℝ) ≤ ((seqTwo.thin hy).t 2 : ℝ) := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub h2'']
  push_cast
  linarith

/-- HY with its default parameters is deterministic on every grid (an `Algorithm.deterministic`):
the case `α = Bool` of `Incognita.P011.isDeterministic_hy`. -/
lemma hyFamily_isDeterministic (g : Grid (Fintype.card Bool)) : (hyFamily g).IsDeterministic :=
  isDeterministic_hy g

/-- The doubly exponential grid `t ℓ = 2 ^ 2 ^ (ℓ - 1)` for two arms. -/
noncomputable abbrev dexpTwo : Grid (Fintype.card Bool) := Grid.doublyExp 2 max_two_card_bool_le

/-- `log ⌈t_k ^ 2⌉ / log t_k = 2` for `k ≥ 1` on every grid: `⌈t_k ^ 2⌉ = t_k ^ 2` and
`log t_k > 0`. -/
lemma tendsto_log_ceil_sq_div {K : ℕ} (g : Grid K) :
    Tendsto (fun k : ℕ ↦ Real.log (⌈(g.t k : ℝ) ^ (2 : ℝ)⌉₊ : ℕ) / Real.log (g.t k)) atTop
      (nhds 2) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hpos : 0 < Real.log (g.t k) := g.logEnd_pos hk
  dsimp only
  rw [Real.rpow_two, show ((g.t k : ℝ) ^ 2) = ((g.t k ^ 2 : ℕ) : ℝ) by push_cast; ring,
    Nat.ceil_natCast, Nat.cast_pow, Real.log_pow]
  field_simp
  norm_num

/-- `Incognita.Statements.P011.limits`: `y = 2`, HY with its default parameters, the doubly
exponential grid `t ℓ = 2 ^ 2 ^ (ℓ - 1)` (its own thinned grid for `y = 2`, with ratios `2`),
`x = ρ = 2`, the example instance, its sub-optimal arm `false` and `γ = 1 / 𝒦_inf(ν_false, m⋆)`:
the hypotheses on `e_c` are the limit at the ends of HY (`Incognita.P000.hy_tendsto_count`) and its
`limsup` (`Incognita.P011.hy_levels`). -/
lemma limits_satisfiable :
    ∃ (y : ℝ) (hy : 1 < y) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ)
      (g : Grid (Fintype.card Bool)) (x ρ : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (c : Bool) (γ : ℝ), 2 ≤ Fintype.card Bool ∧ (∀ κ, (π κ).IsDeterministic) ∧
      InfoModel (0 : ℕ∞) π ∧ 1 < x ∧ 1 < ρ ∧ Tendsto (g.thin hy).ratio atTop (nhds x) ∧
      Tendsto (fun k : ℕ ↦ Real.log (⌈((g.thin hy).t k : ℝ) ^ y⌉₊ : ℕ) /
        Real.log ((g.thin hy).t k)) atTop (nhds ρ) ∧ 0 < γ ∧
      Tendsto (fun k ↦ (∫ ω, (pullCount IT.action c ((g.thin hy).t k) ω : ℝ)
          ∂(trajMeasure (π (g.thin hy)) (Environment.bandit ν))) /
          Real.log ((g.thin hy).t k)) atTop (nhds (x ^ 2 * γ)) ∧
      (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in atTop,
        (∫ ω, (pullCount IT.action c t ω : ℝ)
          ∂(trajMeasure (π (g.thin hy)) (Environment.bandit ν))) / Real.log t < c') := by
  have hthin : dexpTwo.thin one_lt_two = dexpTwo := Grid.thin_doublyExp one_lt_two le_rfl
  have hK := toReal_dInf_pos example_instance.1 example_instance.2.2
  refine ⟨2, one_lt_two, hyFamily, dexpTwo, 2, 2, exampleBandit, inferInstance, false,
    (LMLExplore.Bandits.dInf unitLaws (exampleBandit false)
      (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal⁻¹,
    two_le_card_bool, hyFamily_isDeterministic,
    Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl, one_lt_two, one_lt_two,
    ?_, ?_, inv_pos.2 hK, ?_, ?_⟩ <;> rw [hthin]
  · exact tendsto_ratio_doublyExp _
  · exact tendsto_log_ceil_sq_div dexpTwo
  · rw [← div_eq_mul_inv]
    exact Incognita.P000.hy_tendsto_count two_le_card_bool dexpTwo one_le_two
      (tendsto_ratio_doublyExp _) zero_le_one le_rfl exampleBandit example_instance.1
      example_instance.2.2
  · rw [← div_eq_mul_inv]
    exact ((Incognita.P011.hy_levels two_le_card_bool one_lt_two exampleBandit
      example_instance.1 example_instance.2.2).2 dexpTwo (tendsto_ratio_doublyExp _)).2.1

/-- `Incognita.Statements.P011.limits_full`: HY with its default parameters, the doubly
exponential grid `t ℓ = 2 ^ 2 ^ (ℓ - 1)` (`log t_(k+1) / log t_k = 2`), `x = ρ = 2`, the example
instance, its sub-optimal arm `false` and `γ = 1 / 𝒦_inf(ν_false, m⋆)`. -/
lemma limits_full_satisfiable :
    ∃ (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ)
      (g : Grid (Fintype.card Bool)) (x ρ : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν)
      (c : Bool) (γ : ℝ), 2 ≤ Fintype.card Bool ∧ (∀ κ, (π κ).IsDeterministic) ∧
      InfoModel (0 : ℕ∞) π ∧ 1 < x ∧ 1 < ρ ∧ Tendsto g.ratio atTop (nhds x) ∧
      Tendsto (fun k : ℕ ↦ Real.log (g.t (k + 1)) / Real.log (g.t k)) atTop (nhds ρ) ∧
      0 < γ ∧
      Tendsto (fun k ↦ (∫ ω, (pullCount IT.action c (g.t k) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t k)) atTop
        (nhds (x ^ 2 * γ)) ∧
      (∀ c' > x ^ 2 * γ, ∀ᶠ t : ℕ in atTop,
        (∫ ω, (pullCount IT.action c t ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log t < c') := by
  have hK := toReal_dInf_pos example_instance.1 example_instance.2.2
  refine ⟨hyFamily, dexpTwo, 2, 2, exampleBandit, inferInstance, false,
    (LMLExplore.Bandits.dInf unitLaws (exampleBandit false)
      (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal⁻¹,
    two_le_card_bool, hyFamily_isDeterministic,
    Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl, one_lt_two, one_lt_two,
    tendsto_ratio_doublyExp _, ?_, inv_pos.2 hK, ?_, ?_⟩
  · refine ((tendsto_ratio_doublyExp max_two_card_bool_le).comp (tendsto_add_atTop_nat 1)).congr'
      (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    rw [Function.comp_apply, dexpTwo.ratio_of_two_le (show 2 ≤ k + 1 by omega)]
    simp [Grid.logEnd]
  · rw [← div_eq_mul_inv]
    exact Incognita.P000.hy_tendsto_count two_le_card_bool dexpTwo one_le_two
      (tendsto_ratio_doublyExp _) zero_le_one le_rfl exampleBandit example_instance.1
      example_instance.2.2
  · rw [← div_eq_mul_inv]
    exact ((Incognita.P011.hy_levels two_le_card_bool one_lt_two exampleBandit
      example_instance.1 example_instance.2.2).2 dexpTwo (tendsto_ratio_doublyExp _)).2.1

end Incognita.P011
