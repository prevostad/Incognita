/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.Plan
public import Incognita.BatchedBandits.Prepare
public import Incognita.BatchedBandits.TiltedMeasure
public import Incognita.P000.BoundaryTilts
public import Incognita.P011.Witnesses
public import Incognita.P014.Checks
public import Incognita.P014.FactorialGrid
public import Incognita.P014.LevelFits

/-! # Joint satisfiability of the hypotheses of the frozen statements of P014

For each frozen statement `Incognita.Statements.P014.<name>`, the lemma
`Incognita.P014.<name>_satisfiable` exhibits an explicit instance that satisfies all its hypotheses
at once.

The arms are `Bool`; the instance is `Incognita.P000.exampleBandit`, `(Ber(0.7), Ber(0.5))`, whose
arm `false` is sub-optimal. The learner is HY with its default parameters
(`Incognita.P011.hyFamily`), batched on every grid, consistent and with logarithmic counts on every
grid whose ratios converge. For the statements on ratios that tend to infinity, the grid is the
example of the paper, `t_1 = 3` and `t_{ℓ+1} = t_ℓ ^ (ℓ + 1)` (`factorialGrid`). For the lower
bounds on the price of information, `X = 1`: the ratios of the grids of `𝒢_1` tend to `1`, so HY is
consistent on all of them (`hyFamily_price`). For Corollary `cor:logbatch` the grid is built from
its equations (`exists_logBatchGrid`), and for Theorem `thm:groups` it has a batch of one round
before each long batch (`shortBatchGrid`). For the lemmas on `TwoAhead` the levels are those of
`TA₃` on the doubly exponential grid (`explicit_bound_satisfiable`), with `t_1 = 512` where every
batch must be long (`dexpWide`). For the lemmas on `Prepare` the learner is `Prepare` itself on the
doubly exponential grid (`prepare_leader_rare_satisfiable`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P014

open Incognita.BatchedBandits Incognita.P006 Incognita.P000 Incognita.P011

/-- HY is batched on every grid. -/
lemma isBatched_hyFamily (g : Grid (Fintype.card Bool)) : IsBatched (hyFamily g) g :=
  isBatched_hyAlg _ _ _ _ _ _

/-- On a grid with ratio limit `x ≥ 1`, the expected count of HY at `t_{ℓ+1}` is `O(log t_m)`, for
every rank `m = r ℓ ≥ ℓ + 1`. -/
lemma hyFamily_count_succ_le {x : ℝ} (hx : 1 ≤ x) {g : Grid (Fintype.card Bool)}
    (hg : Tendsto g.ratio atTop (nhds x)) {r : ℕ → ℕ} (hr : ∀ ℓ, ℓ + 1 ≤ r ℓ) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop,
      ∫ ω, (pullCount IT.action false (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure (hyFamily g) (Environment.bandit exampleBandit)) ≤
          C * Real.log (g.t (r ℓ)) := by
  obtain ⟨C, hC⟩ := hyFamily_bounded hx g hg exampleBandit example_instance.1 example_instance.2.2
  refine ⟨max C 0, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hC] with ℓ hℓ
  have hpos : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (by omega)
  rw [div_le_iff₀ hpos] at hℓ
  calc _ ≤ C * Real.log (g.t (ℓ + 1)) := hℓ
    _ ≤ max C 0 * Real.log (g.t (ℓ + 1)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (g.logEnd_nonneg _)
    _ ≤ max C 0 * Real.log (g.t (r ℓ)) :=
      mul_le_mul_of_nonneg_left (g.logEnd_monotone (hr ℓ)) (le_max_right _ _)

/-- `Incognita.Statements.P014.skip_short_batches`: the sequential grid `𝖲_2` (`t_ℓ = ℓ + 1`), HY,
the example instance and its sub-optimal arm `false`, all the ranks `ℓ ≥ 1`, and `q_ℓ = ℓ + 2`: the
batch `ℓ + 2` of one round is skipped. -/
lemma skip_short_batches_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool) (I : Set ℕ) (q : ℕ → ℕ), 2 ≤ Fintype.card Bool ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      0 < gap ν a ∧ I.Infinite ∧ (∀ ℓ ∈ I, 1 ≤ ℓ) ∧ (∀ ℓ ∈ I, ℓ + 1 ≤ q ℓ) ∧
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
        (g.t (q ℓ) : ℝ) - g.t (ℓ + 1) ≤ C * Real.log (g.t (q ℓ + 1))) ∧
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
        ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (q ℓ + 1)) := by
  obtain ⟨C, hC⟩ := hyFamily_count_succ_le le_rfl tendsto_ratio_seqTwo (r := fun ℓ ↦ ℓ + 2 + 1)
    fun ℓ ↦ by omega
  refine ⟨seqTwo, hyFamily seqTwo, exampleBandit, inferInstance, false, Set.Ici 1,
    fun ℓ ↦ ℓ + 2, two_le_card_bool, isBatched_hyFamily _,
    hyFamily_isConsistent le_rfl _ tendsto_ratio_seqTwo, example_instance.1, example_instance.2.2,
    Set.Ici_infinite 1, fun _ h ↦ h, fun ℓ _ ↦ Nat.le_succ (ℓ + 1), ⟨1, ?_⟩, C,
    hC.mono fun _ h _ ↦ h⟩
  filter_upwards [((Grid.tendsto_logEnd_atTop seqTwo).comp
    (tendsto_add_atTop_nat 3)).eventually_ge_atTop 1] with ℓ hℓ _
  have h1 : (seqTwo.t (ℓ + 2) : ℝ) - seqTwo.t (ℓ + 1) = 1 := by
    rw [Grid.sequential_t (by omega), Grid.sequential_t (by omega),
      show 2 + (ℓ + 2) - 1 = (2 + (ℓ + 1) - 1) + 1 by omega]
    push_cast
    ring
  rw [h1, one_mul]
  exact hℓ

/-- `Incognita.Statements.P014.critical_batch_lengths`: two arms and `C = 1`. -/
lemma critical_batch_lengths_satisfiable : ∃ C : ℝ, 2 ≤ Fintype.card Bool ∧ 0 < C :=
  ⟨1, two_le_card_bool, one_pos⟩

/-- `Incognita.Statements.P014.dichotomy_lower`: the doubly exponential grid
`t_ℓ = 2 ^ 2 ^ (ℓ - 1)`, HY, the example instance and its sub-optimal arm `false`, and all the ranks
`ℓ ≥ 1`. -/
lemma dichotomy_lower_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool) (J : Set ℕ), 2 ≤ Fintype.card Bool ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      J.Infinite ∧ (∀ ℓ ∈ J, 1 ≤ ℓ) ∧
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J →
        ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2)) := by
  obtain ⟨C, hC⟩ := hyFamily_count_succ_le one_le_two
    (tendsto_ratio_doublyExp max_two_card_bool_le) (r := fun ℓ ↦ ℓ + 2) fun ℓ ↦ by omega
  exact ⟨dexpTwo, hyFamily dexpTwo, exampleBandit, inferInstance, false, Set.Ici 1,
    two_le_card_bool, isBatched_hyFamily _, hyFamily_isConsistent one_le_two _
    (tendsto_ratio_doublyExp _), example_instance.1, example_instance.2.2, Set.Ici_infinite 1,
    fun _ h ↦ h, C, hC.mono fun _ h _ ↦ h⟩

/-- On the doubly exponential grid, `ψ_ℓ = log t_{ℓ+1}` with the full speed is a plan that fits the
grid from rank `1`. -/
lemma dexpTwo_plan :
    IsPlan (fun ℓ ↦ Real.log (dexpTwo.t (ℓ + 1))) dexpTwo.fullSpeed ∧
      dexpTwo.PlanFits (fun ℓ ↦ Real.log (dexpTwo.t (ℓ + 1))) dexpTwo.fullSpeed 1 := by
  refine ⟨⟨fun _ _ _ _ h ↦ dexpTwo.logEnd_monotone (Nat.add_le_add_right h 1),
      dexpTwo.monotone_fullSpeed.monotoneOn _, fun ℓ _ ↦ dexpTwo.logEnd_pos (by omega),
      fun ℓ _ ↦ dexpTwo.one_le_fullSpeed ℓ⟩,
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_, dexpTwo.tendsto_fullSpeed⟩⟩
  refine tendsto_atTop_mono (fun ℓ ↦ ?_)
    (Grid.planFits_two_doublyExp max_two_card_bool_le).tendsto_length_div
  have h1 : (dexpTwo.t (ℓ - 1) : ℝ) ≤ dexpTwo.t ℓ := by
    exact_mod_cast dexpTwo.strictMono.monotone (Nat.sub_le ℓ 1)
  exact div_le_div_of_nonneg_left (by linarith) (dexpTwo.logEnd_pos (by omega))
    (dexpTwo.logEnd_monotone (Nat.le_succ (ℓ + 1)))

/-- `Incognita.Statements.P014.dichotomy_upper`: the doubly exponential grid and the plan
`ψ_ℓ = log t_{ℓ+1}` with the full speed, for which every end is hurried: the second maximum of the
bound is not empty for `ℓ ≥ 2`. -/
lemma dichotomy_upper_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ψ γ : ℕ → ℝ), 2 ≤ Fintype.card Bool ∧ IsPlan ψ γ ∧
      g.PlanFits ψ γ 1 ∧ ∀ ℓ, g.IsHurried ψ ℓ :=
  ⟨dexpTwo, _, _, two_le_card_bool, dexpTwo_plan.1, dexpTwo_plan.2, dexpTwo.isHurried_one⟩

/-- On the doubly exponential grid, with the plan `ψ_ℓ = log t_{ℓ+1}` at full speed, the maximum in
the bound of [INC-P014, Theorem `thm:dichotomy`(ii)] is `O(t_ℓ ^ p)` for every `p > 0`. -/
lemma dexpTwo_maximum_le (k : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop, max (Real.log (dexpTwo.t (ℓ + 1)) / k)
      (sSup ((fun j ↦ 2 * dexpTwo.fullSpeed j * Real.log (dexpTwo.t (j + 1))) ''
        {j | 2 ≤ j ∧ j ≤ ℓ ∧ dexpTwo.IsHurried (fun ℓ ↦ Real.log (dexpTwo.t (ℓ + 1))) (j - 1)})) ≤
      C * (dexpTwo.t ℓ : ℝ) ^ p := by
  refine ⟨2 * |k⁻¹| + 8, ?_⟩
  have hsq := ((isLittleO_log_rpow_rpow_atTop 2 hp).comp_tendsto (tendsto_natCast_atTop_atTop.comp
    dexpTwo.strictMono.tendsto_atTop)).bound one_pos
  filter_upwards [hsq, dexpTwo.tendsto_logEnd_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with ℓ h1 hL hℓ
  unfold Grid.logEnd at hL
  have hk := abs_nonneg k⁻¹
  have hsucc : Real.log (dexpTwo.t (ℓ + 1)) = 2 * Real.log (dexpTwo.t ℓ) := by
    have h2 := Grid.logEnd_doublyExp (hs := max_two_card_bool_le) (show 1 ≤ ℓ + 1 by omega)
    have h3 := Grid.logEnd_doublyExp (hs := max_two_card_bool_le) hℓ
    unfold Grid.logEnd at h2 h3
    rw [h2, h3, show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega, pow_succ]
    ring
  have hpow : Real.log (dexpTwo.t ℓ) ^ 2 ≤ (dexpTwo.t ℓ : ℝ) ^ p := by
    have h2 : (0 : ℝ) ≤ (dexpTwo.t ℓ : ℝ) ^ p := by positivity
    simpa [abs_of_nonneg h2] using h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (by positivity))
  refine max_le ?_ (Real.sSup_le ?_ (by positivity))
  · rw [hsucc, div_eq_mul_inv]
    nlinarith [le_abs_self k⁻¹, mul_nonneg hk (sub_nonneg.2 hL), sq_nonneg (Real.log (dexpTwo.t ℓ)),
      mul_nonneg (mul_nonneg hk (sub_nonneg.2 hL)) (zero_le_one.trans hL),
      mul_nonneg (sub_nonneg.2 (le_abs_self k⁻¹)) (zero_le_one.trans hL)]
  · rintro _ ⟨j, ⟨h2, h3, -⟩, rfl⟩
    have h4 : dexpTwo.fullSpeed j ≤ 1 + Real.log (dexpTwo.t ℓ) :=
      add_le_add_right (dexpTwo.logEnd_monotone (by omega)) 1
    have h5 : Real.log (dexpTwo.t (j + 1)) ≤ 2 * Real.log (dexpTwo.t ℓ) :=
      hsucc ▸ dexpTwo.logEnd_monotone (Nat.add_le_add_right h3 1)
    have h6 := mul_le_mul h4 h5 (dexpTwo.logEnd_nonneg _) (by linarith)
    have h7 : 0 ≤ |k⁻¹| * Real.log (dexpTwo.t ℓ) ^ 2 := by positivity
    dsimp only
    nlinarith

/-- `Incognita.Statements.P014.dichotomy_upper_prepare`: the grid and the plan of
`dichotomy_upper_satisfiable`, and an order of the two arms. The condition of the second claim, on
the growth of the maximum, holds too. -/
lemma dichotomy_upper_prepare_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)) (ψ γ : ℕ → ℝ),
      2 ≤ Fintype.card Bool ∧ IsPlan ψ γ ∧ g.PlanFits ψ γ 1 ∧
      ∀ (ν : Kernel Bool ℝ) [IsMarkovKernel ν], ν ∈ unitBandits Bool → ∀ a : Bool, 0 < gap ν a →
        ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
          max (ψ ℓ / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
            (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
              {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) ≤ C * (g.t ℓ : ℝ) ^ p :=
  ⟨(Fintype.equivFin Bool).symm, dexpTwo, fun ℓ ↦ Real.log (dexpTwo.t (ℓ + 1)), dexpTwo.fullSpeed,
    two_le_card_bool, dexpTwo_plan.1, dexpTwo_plan.2,
    fun _ _ _ _ _ _ hp ↦ dexpTwo_maximum_le _ hp⟩

/-! ### Ratios that tend to infinity -/

/-- The example of the paper after Corollary `cor:infinite`, for two arms: `t_1 = 3` and
`t_{ℓ+1} = t_ℓ ^ (ℓ + 1)`, that is `t_ℓ = 3 ^ ℓ!` for `ℓ ≥ 1`. -/
def factorialGrid : Grid (Fintype.card Bool) where
  t ℓ := if ℓ = 0 then 0 else 3 ^ Nat.factorial ℓ
  t_zero := rfl
  strictMono := strictMono_nat_of_lt_succ fun ℓ ↦ by
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · simp only [show ℓ ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ite_false]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.factorial_lt hℓ |>.mpr (by omega))
  le_t_one := by simp

lemma factorialGrid_t {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : factorialGrid.t ℓ = 3 ^ Nat.factorial ℓ := by
  simp [factorialGrid, show ℓ ≠ 0 by omega]

/-- The recursion of the paper, `t_{ℓ+1} = t_ℓ ^ (ℓ + 1)`. -/
lemma factorialGrid_t_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    factorialGrid.t (ℓ + 1) = factorialGrid.t ℓ ^ (ℓ + 1) := by
  rw [factorialGrid_t hℓ, factorialGrid_t (by omega), ← pow_mul, Nat.factorial_succ, mul_comm]

lemma log_factorialGrid_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (factorialGrid.t (ℓ + 1)) = (ℓ + 1) * Real.log (factorialGrid.t ℓ) :=
  log_t_succ_of_pow (fun _ ↦ factorialGrid_t_succ) hℓ

/-- `log t_ℓ ≥ ℓ` on `factorialGrid`. -/
lemma le_log_factorialGrid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (ℓ : ℝ) ≤ Real.log (factorialGrid.t ℓ) :=
  le_log_t_of_pow (factorialGrid_t le_rfl).ge (fun _ ↦ factorialGrid_t_succ) hℓ

/-- `log t_{ℓ+2} ≤ 6 (log t_ℓ) ^ 3` on `factorialGrid`. -/
lemma log_factorialGrid_add_two_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (factorialGrid.t (ℓ + 2)) ≤ 6 * Real.log (factorialGrid.t ℓ) ^ 3 :=
  log_t_add_two_le_of_pow (factorialGrid_t le_rfl).ge (fun _ ↦ factorialGrid_t_succ) hℓ

/-- The grid of the paper's example satisfies the hypotheses of Corollary `cor:infinite`
(`infinite_ratio_hypotheses_of_pow`). -/
lemma factorialGrid_spec :
    Tendsto factorialGrid.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((factorialGrid.t ℓ : ℝ) - factorialGrid.t (ℓ - 1)) /
        Real.log (factorialGrid.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (factorialGrid.t (ℓ + 2))) /
        Real.log (factorialGrid.t ℓ)) atTop (nhds 0) :=
  infinite_ratio_hypotheses_of_pow (factorialGrid_t le_rfl).ge fun _ ↦ factorialGrid_t_succ

/-- `Incognita.Statements.P014.infinite_ratio_lower`: two arms and `factorialGrid`. The learners are
quantified in the conclusion of the statement; a consistent learner batched on such a grid is given
by `Incognita.Statements.P014.infinite_ratio_upper`. -/
lemma infinite_ratio_lower_satisfiable :
    ∃ g : Grid (Fintype.card Bool), 2 ≤ Fintype.card Bool ∧ Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) :=
  ⟨factorialGrid, two_le_card_bool, factorialGrid_spec⟩

/-- `Incognita.Statements.P014.infinite_ratio_upper`: two arms, `factorialGrid` and `ϑ_ℓ = ℓ`. -/
lemma infinite_ratio_upper_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ϑ : ℕ → ℝ), 2 ≤ Fintype.card Bool ∧
      Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) ∧
      Tendsto ϑ atTop atTop :=
  ⟨factorialGrid, fun ℓ ↦ ℓ, two_le_card_bool, factorialGrid_spec.1, factorialGrid_spec.2.1,
    factorialGrid_spec.2.2, tendsto_natCast_atTop_atTop⟩

/-- `Incognita.Statements.P014.infinite_ratio_parity` has the hypotheses of
`infinite_ratio_lower`. -/
alias infinite_ratio_parity_satisfiable := infinite_ratio_lower_satisfiable

/-- `Incognita.Statements.P014.infinite_ratio_example`: two arms. For them, `factorialGrid` is the
grid of the conclusion (`factorialGrid_t_succ`, `factorialGrid_spec`). -/
lemma infinite_ratio_example_satisfiable : ∃ K : ℕ, 2 ≤ K := ⟨2, le_rfl⟩

/-! ### Corollary `cor:liminf` -/

/-- `Incognita.Statements.P014.liminf_attained`: two arms, `x = 2` and the doubly exponential
grid. -/
lemma liminf_attained_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ), 2 ≤ Fintype.card Bool ∧ 1 < x ∧
      Tendsto g.ratio atTop (nhds x) :=
  ⟨dexpTwo, 2, two_le_card_bool, one_lt_two, tendsto_ratio_doublyExp _⟩

/-- `Incognita.Statements.P014.liminf_lower`: `x = 2`, the doubly exponential grid, HY, the example
instance and its sub-optimal arm `false`. The counts are `O(log t_ℓ)`, the hypothesis of the second
claim. -/
lemma liminf_lower_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (x : ℝ) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 < x ∧
      Tendsto g.ratio atTop (nhds x) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) := by
  have hg := tendsto_ratio_doublyExp max_two_card_bool_le
  obtain ⟨C, hC⟩ := hyFamily_bounded one_le_two dexpTwo hg exampleBandit example_instance.1
    example_instance.2.2
  refine ⟨dexpTwo, 2, hyFamily dexpTwo, exampleBandit, inferInstance, false, two_le_card_bool,
    one_lt_two, hg, isBatched_hyFamily _, hyFamily_isConsistent one_le_two _ hg,
    example_instance.1, example_instance.2.2, C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with ℓ h1 h2
  have hpos : 0 < Real.log (dexpTwo.t ℓ) := dexpTwo.logEnd_pos h2
  rwa [div_le_iff₀ hpos] at h1

/-! ### Lemmas `lem:change` and `lem:typical` -/

/-- Replacing the law of one arm of a Markov kernel by a probability measure gives a Markov
kernel. -/
lemma isMarkovKernel_update {α : Type*} [Countable α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    IsMarkovKernel (Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a Q)) := by
  refine ⟨fun c ↦ ?_⟩
  change IsProbabilityMeasure (Function.update (fun c ↦ ν c) a Q c)
  by_cases hc : c = a
  · subst hc
    simpa using ‹IsProbabilityMeasure Q›
  · rw [Function.update_of_ne hc]
    infer_instance

/-- The hypotheses of `Incognita.Statements.P014.likelihood_ratio_typical` hold together, and so do
those of `Incognita.Statements.P014.change_of_measure`: the doubly exponential grid, HY, the example
instance and its sub-optimal arm `false`, the boundary tilt `Incognita.P000.exampleTilt`, `s = 1/2`,
`ℓ = 1`, `q = 3`, `ρ = ρ⁺`, the kernels and `Λ` given by their equations, `D = max D₀ 1` for the
constant `D₀` of `Incognita.P000.boundary_tilts_mix`, and `ε = z = 1`. -/
lemma tilt_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool) (G : Measure ℝ) (s : ℝ) (ℓ q : ℕ) (νG : Kernel Bool ℝ)
      (_ : IsMarkovKernel νG) (ρ : Measure ℝ) (νρ : Kernel Bool ℝ) (_ : IsMarkovKernel νρ)
      (Λ : (ℕ → Round Unit Bool ℝ) → EReal) (D ε z : ℝ), 2 ≤ Fintype.card Bool ∧ IsBatched alg g ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ G ∈ unitLaws ∧ ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) ∧
      (∃ (f : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable f ∧
        G = (ν a).withDensity f + cG • Measure.dirac 1 ∧
        ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ f y ∧ f y ≤ ENNReal.ofReal (Real.exp C)) ∧
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ ℓ ∧ ℓ < q ∧
      νG = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G) ∧
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) ∧
      νρ = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ) ∧
      (Λ = fun ω ↦
        logLikelihoodRatio IT.action IT.feedback
          (Function.update (fun _ _ ↦ 1) a fun y ↦ ((ν a).rnDeriv ρ y).toNNReal)
          (Finset.range (g.t ℓ)) ω +
        logLikelihoodRatio IT.action IT.feedback
          (Function.update (fun _ _ ↦ 1) a fun y ↦ (G.rnDeriv ρ y).toNNReal)
          (Finset.Ico (g.t ℓ) (g.t q)) ω) ∧
      0 < D ∧ (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧ 0 < ε ∧ 0 ≤ z := by
  have hG := exampleTilt_isBoundaryTilt
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨D₀, hD₀⟩ := (boundary_tilts_mix two_le_card_bool exampleBandit example_instance.1
    example_instance.2.2 exampleTilt hG.1 hG.2.1 hG.2.2 hs).2.1
  obtain ⟨-, -, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩ := hD₀ _ (Or.inr rfl)
  have hwide (l : ℝ) : Set.Icc l (l + D₀) ⊆ Set.Icc l (l + max D₀ 1) :=
    Set.Icc_subset_Icc le_rfl (by linarith [le_max_left D₀ 1])
  have hP : IsProbabilityMeasure exampleTilt := hG.1.1
  have hρ : IsProbabilityMeasure (ENNReal.ofReal (1 - 1 / 2) • exampleTilt +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) := by
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact ⟨dexpTwo, hyFamily dexpTwo, exampleBandit, inferInstance, false, exampleTilt, 1 / 2, 1, 3,
    _, isMarkovKernel_update _ _ _, _, _, isMarkovKernel_update _ _ _, _, max D₀ 1, 1, 1,
    two_le_card_bool, isBatched_hyFamily _, example_instance.1, example_instance.2.2, hG.1, hG.2.1,
    hG.2.2, hs, le_rfl, by norm_num, rfl, Or.inr rfl, rfl, rfl, lt_max_of_lt_right one_pos,
    ⟨l₁, hl₁.mono fun _ hy ↦ hwide l₁ hy⟩, ⟨l₂, hl₂.mono fun _ hy ↦ hwide l₂ hy⟩, one_pos,
    zero_le_one⟩

/-- `Incognita.Statements.P014.change_of_measure`: `tilt_satisfiable` (its hypotheses are among
those of that lemma). -/
alias change_of_measure_satisfiable := tilt_satisfiable

/-- `Incognita.Statements.P014.likelihood_ratio_typical`: `tilt_satisfiable`. -/
alias likelihood_ratio_typical_satisfiable := tilt_satisfiable

/-! ### Theorems `thm:main` and `thm:conv`, Lemma `lem:member` -/

/-- The ratios of the doubly exponential grid are at most `2` from some rank on. -/
lemma dexpTwo_ratio_le : ∃ X : ℝ, ∀ᶠ ℓ in atTop, dexpTwo.ratio ℓ ≤ X :=
  ⟨3, (tendsto_ratio_doublyExp max_two_card_bool_le).eventually_le_const (by norm_num)⟩

/-- The counts of HY on the doubly exponential grid are `O(log t_ℓ)`. -/
lemma hyFamily_count_le_dexpTwo (a : Bool) (ha : 0 < gap exampleBandit a) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (dexpTwo.t ℓ) ω : ℝ)
      ∂(trajMeasure (hyFamily dexpTwo) (Environment.bandit exampleBandit)) ≤
        C * Real.log (dexpTwo.t ℓ) := by
  obtain ⟨C, hC⟩ := hyFamily_bounded one_le_two dexpTwo
    (tendsto_ratio_doublyExp max_two_card_bool_le) exampleBandit example_instance.1 ha
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with ℓ h1 h2
  exact (div_le_iff₀ (dexpTwo.logEnd_pos h2)).mp h1

/-- `Incognita.Statements.P014.main_lower`: the doubly exponential grid, HY, the example instance
and its sub-optimal arm `false`. -/
lemma main_lower_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) :=
  ⟨dexpTwo, hyFamily dexpTwo, exampleBandit, inferInstance, false, two_le_card_bool,
    dexpTwo_ratio_le, isBatched_hyFamily _, hyFamily_isConsistent one_le_two _
    (tendsto_ratio_doublyExp _), example_instance.1, example_instance.2.2,
    hyFamily_count_le_dexpTwo false example_instance.2.2⟩

/-- `Incognita.Statements.P014.main_regret_lower`: the setting of `main_lower_satisfiable`, in which
there is a sub-optimal arm. -/
lemma main_regret_lower_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      (∃ a : Bool, 0 < gap ν a) ∧
      ∀ a : Bool, 0 < gap ν a → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
        ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
          C * Real.log (g.t ℓ) :=
  ⟨dexpTwo, hyFamily dexpTwo, exampleBandit, inferInstance, two_le_card_bool,
    dexpTwo_ratio_le, isBatched_hyFamily _, hyFamily_isConsistent one_le_two _
    (tendsto_ratio_doublyExp _), example_instance.1, ⟨false, example_instance.2.2⟩,
    hyFamily_count_le_dexpTwo⟩

/-- `Incognita.Statements.P014.main_upper`: two arms, an order of them and the doubly exponential
grid. -/
lemma main_upper_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)),
      2 ≤ Fintype.card Bool ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop :=
  ⟨(Fintype.equivFin Bool).symm, dexpTwo, two_le_card_bool, dexpTwo_ratio_le,
    (doublyExp_mem_gridClass max_two_card_bool_le).2⟩

/-- `Incognita.Statements.P014.main_regret_upper` has the hypotheses of `main_upper`. -/
alias main_regret_upper_satisfiable := main_upper_satisfiable

/-- `Incognita.Statements.P014.convergent_uninformed`: two arms, an order of them, `x = 2` and the
doubly exponential grid. -/
lemma convergent_uninformed_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)) (x : ℝ),
      2 ≤ Fintype.card Bool ∧ 1 ≤ x ∧ Tendsto g.ratio atTop (nhds x) :=
  ⟨(Fintype.equivFin Bool).symm, dexpTwo, 2, two_le_card_bool, one_le_two,
    tendsto_ratio_doublyExp _⟩

/-- `Incognita.Statements.P014.learners_infoModel`: two arms and an order of them. -/
lemma learners_infoModel_satisfiable :
    ∃ _ : Fin (Fintype.card Bool) ≃ Bool, 2 ≤ Fintype.card Bool :=
  ⟨(Fintype.equivFin Bool).symm, two_le_card_bool⟩

/-! ### The price of information -/

/-- The ratios of a grid of `𝒢_1` tend to `1`. -/
lemma tendsto_ratio_of_mem_gridClass_one {K : ℕ} {g : Grid K} (hg : g ∈ gridClass K 1) :
    Tendsto g.ratio atTop (nhds 1) := by
  refine tendsto_order.2 ⟨fun c hc ↦ .of_forall fun ℓ ↦ hc.trans_le (g.one_le_ratio ℓ),
    fun c hc ↦ ?_⟩
  have h := eventually_lt_of_limsup_lt (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 hc))
  exact h.mono fun _ h ↦ EReal.coe_lt_coe_iff.1 h

/-- HY is in every model `𝓜_k`, consistent at the batch ends of every grid of `𝒢_1`, and its factor
over `𝒢_1` is finite for the example instance. -/
lemma hyFamily_price :
    (∀ k : ℕ, InfoModel (k : ℕ∞) hyFamily) ∧
      (∀ g ∈ gridClass (Fintype.card Bool) 1,
        IsConsistentAtBatchEnds (hyFamily g) g (unitBandits Bool)) ∧
      priceFactor hyFamily exampleBandit false 1 < ⊤ := by
  refine ⟨fun k ↦ (Incognita.P000.hy_infoModel_zero two_le_card_bool zero_le_one le_rfl).mono
    zero_le, fun g hg ↦ hyFamily_isConsistent le_rfl g (tendsto_ratio_of_mem_gridClass_one hg),
    ?_⟩
  set D := (LMLExplore.Bandits.dInf unitLaws (exampleBandit false)
    (⨆ b, ∫ y, id y ∂(exampleBandit b))).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  refine lt_of_le_of_lt (iSup₂_le fun g hg ↦ ?_) (ENNReal.ofReal_lt_top (r := D * (1 / D + 1)))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have h := Incognita.P000.hy_tendsto_count two_le_card_bool g le_rfl
    (tendsto_ratio_of_mem_gridClass_one hg) zero_le_one le_rfl exampleBandit example_instance.1
    example_instance.2.2
  rw [one_pow] at h
  filter_upwards [h.eventually_le_const (lt_add_one _), eventually_ge_atTop 1] with ℓ h1 h2
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) hD0
  exact div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (g.logEnd_pos h2) (g.logEnd_monotone (by omega))

/-- `Incognita.Statements.P014.price_lower`: `X = 1`, every `k`, HY, the example instance and its
sub-optimal arm `false`. The condition `ϱ_{ν,a}(Π, X) < ∞` of `adapt_lower` holds too. -/
lemma price_lower_satisfiable :
    ∃ (X : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧
      (∀ k : ℕ, InfoModel (k : ℕ∞) π) ∧
      (∀ g ∈ gridClass (Fintype.card Bool) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits Bool)) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ priceFactor π ν a X < ⊤ :=
  ⟨1, hyFamily, exampleBandit, inferInstance, false, two_le_card_bool, le_rfl, hyFamily_price.1,
    hyFamily_price.2.1, example_instance.1, example_instance.2.2, hyFamily_price.2.2⟩

/-- `Incognita.Statements.P014.price_regret_lower`: `price_lower_satisfiable`. -/
alias price_regret_lower_satisfiable := price_lower_satisfiable

/-- `Incognita.Statements.P014.adapt_lower`: `price_lower_satisfiable`, for `k ≤ 1` and for
`k = 2`. -/
alias adapt_lower_satisfiable := price_lower_satisfiable

/-- `Incognita.Statements.P014.price_attained`: two arms, an order of them and `X = 2`. -/
lemma price_attained_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (X : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ X :=
  ⟨(Fintype.equivFin Bool).symm, 2, two_le_card_bool, one_le_two⟩

/-- `Incognita.Statements.P014.price_regret_attained`: moreover, the example instance. -/
lemma price_regret_attained_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (X : ℝ) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν),
      2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧ ν ∈ unitBandits Bool ∧ ∃ a : Bool, 0 < gap ν a :=
  ⟨(Fintype.equivFin Bool).symm, 2, exampleBandit, inferInstance, two_le_card_bool, one_le_two,
    example_instance.1, false, example_instance.2.2⟩

/-- `Incognita.Statements.P014.adapt_upper`: two arms and `X₀ = 2`. -/
lemma adapt_upper_satisfiable : ∃ X₀ : ℝ, 2 ≤ Fintype.card Bool ∧ 1 < X₀ :=
  ⟨2, two_le_card_bool, one_lt_two⟩

/-- `Incognita.Statements.P014.three_ends_necessary`: the example instance and its sub-optimal arm
`false`. The learners are quantified in the conclusion of the statement; that learners consistent on
all the grids of `⋃_{X ≥ 1} 𝒢_X` exist is a part of `Incognita.Statements.P014.adapt_upper` and of
`Incognita.Statements.P014.three_ends_sufficient`. -/
lemma three_ends_necessary_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨exampleBandit, inferInstance, false, two_le_card_bool, example_instance.1,
    example_instance.2.2⟩

/-- `Incognita.Statements.P014.three_ends_sufficient`: two arms and an order of them. -/
alias three_ends_sufficient_satisfiable := learners_infoModel_satisfiable

/-! ### Batches of any length -/

/-- `Incognita.Statements.P014.benchmark_properties`: the doubly exponential grid, the example
instance and the window `ϑ_ℓ = log t_ℓ`. -/
lemma benchmark_properties_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (ϑ : ℕ → ℝ),
      2 ≤ Fintype.card Bool ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ ν ∈ unitBandits Bool ∧
      (∃ a : Bool, 0 < gap ν a) ∧ g.IsWindow ϑ :=
  ⟨dexpTwo, exampleBandit, inferInstance, dexpTwo.logEnd, two_le_card_bool, dexpTwo_ratio_le,
    example_instance.1, ⟨false, example_instance.2.2⟩, dexpTwo.isWindow_logEnd⟩

/-- `Incognita.Statements.P014.allgrids_lower`: the setting of `main_lower_satisfiable`, in which
the regret of HY is `O(log t_ℓ)`, and the constant window `1`. -/
lemma allgrids_lower_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (w : ℝ), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      (∃ a : Bool, 0 < gap ν a) ∧
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) ∧ 0 < w := by
  refine ⟨dexpTwo, hyFamily dexpTwo, exampleBandit, inferInstance, 1, two_le_card_bool,
    dexpTwo_ratio_le, isBatched_hyFamily _, hyFamily_isConsistent one_le_two _
    (tendsto_ratio_doublyExp _), example_instance.1, ⟨false, example_instance.2.2⟩, ?_, one_pos⟩
  have h (c : Bool) : ∃ C : ℝ, ∀ᶠ ℓ in atTop, gap exampleBandit c *
      ∫ ω, (pullCount IT.action c (dexpTwo.t ℓ) ω : ℝ)
        ∂(trajMeasure (hyFamily dexpTwo) (Environment.bandit exampleBandit)) ≤
          C * Real.log (dexpTwo.t ℓ) := by
    rcases (gap_nonneg (ν := exampleBandit) (a := c)).eq_or_lt with h0 | h0
    · exact ⟨0, .of_forall fun ℓ ↦ by simp [← h0]⟩
    · obtain ⟨C, hC⟩ := hyFamily_count_le_dexpTwo c h0
      refine ⟨gap exampleBandit c * C, hC.mono fun ℓ hℓ ↦ ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hℓ h0.le
  choose C hC using h
  refine ⟨∑ c, C c, (eventually_all.2 hC).mono fun ℓ hℓ ↦ ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ ↦ hℓ c

/-- `Incognita.Statements.P014.allgrids_upper`: the doubly exponential grid and the window
`ϑ_ℓ = log t_ℓ`. -/
lemma allgrids_upper_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ϑ : ℕ → ℝ), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ g.IsWindow ϑ ∧ Tendsto ϑ atTop atTop :=
  ⟨dexpTwo, dexpTwo.logEnd, two_le_card_bool, dexpTwo_ratio_le, dexpTwo.isWindow_logEnd,
    dexpTwo.tendsto_logEnd_atTop⟩

/-- `Incognita.Statements.P014.subgrid_properties`: `allgrids_upper_satisfiable`. -/
alias subgrid_properties_satisfiable := allgrids_upper_satisfiable

/-- One batch of the grid of Corollary `cor:logbatch`. A state `(n, i, t)` is the end `t` of
position `i` in block `n`: the positions `0, 1, 2, 3` are `u_n`, `v_n`, `w_n` and `⌈w_n^x⌉`, and the
next ones are the doubled ends. -/
noncomputable def logBatchStep (c x : ℝ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (n, 0, t) => (n, 1, t + ⌈c * Real.log t⌉₊)
  | (n, 1, t) => (n, 2, ⌈(t : ℝ) ^ x⌉₊)
  | (n, 2, t) => (n, 3, ⌈(t : ℝ) ^ x⌉₊)
  | (n, i + 3, t) => if i + 1 < n then (n, i + 4, 2 * t) else (n + 1, 0, 2 * t)

lemma lt_logBatchStep {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (p : ℕ × ℕ × ℕ) (hp : 2 ≤ p.2.2) :
    p.2.2 < (logBatchStep c x p).2.2 := by
  obtain ⟨n, i, t⟩ := p
  have ht : (1 : ℝ) < t := by exact_mod_cast (show 1 < t from hp)
  have hpow : t < ⌈(t : ℝ) ^ x⌉₊ := Nat.lt_ceil.2 (Real.self_lt_rpow_of_one_lt ht hx)
  match i with
  | 0 => exact Nat.lt_add_of_pos_right (Nat.ceil_pos.2 (mul_pos hc (Real.log_pos ht)))
  | 1 => exact hpow
  | 2 => exact hpow
  | i + 3 =>
    have h : t < 2 * t := by
      change 2 ≤ t at hp
      omega
    simp only [logBatchStep]
    split_ifs <;> exact h

/-- **The grid of Corollary `cor:logbatch` exists**, for all `c > 0` and `x > 1` and any number of
arms. -/
lemma exists_logBatchGrid (K : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 1 < x) :
    ∃ (g : Grid K) (m : ℕ → ℕ), m 1 = 1 ∧ g.t 1 = max K 8 ∧
      ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n ∧
        g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
        g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
        g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊ ∧
        ∀ i < n, g.t (m n + 4 + i) = 2 * g.t (m n + 3 + i) := by
  let s : ℕ → ℕ × ℕ × ℕ := fun j ↦ (logBatchStep c x)^[j] (1, 0, max K 8)
  have hs (j : ℕ) : s (j + 1) = logBatchStep c x (s j) := Function.iterate_succ_apply' _ _ _
  have h2 (j : ℕ) : 2 ≤ (s j).2.2 := by
    induction j with
    | zero => exact le_max_of_le_right (by norm_num)
    | succ j ih => exact hs j ▸ ih.trans (lt_logBatchStep hc hx _ ih).le
  let g : Grid K :=
    { t := fun ℓ ↦ if ℓ = 0 then 0 else (s (ℓ - 1)).2.2
      t_zero := rfl
      strictMono := strictMono_nat_of_lt_succ fun ℓ ↦ by
        rcases ℓ with _ | ℓ
        · simpa using (h2 0).trans_lt' two_pos
        · simpa [hs] using lt_logBatchStep hc hx _ (h2 ℓ)
      le_t_one := by
        simp only [s]
        simp
        omega }
  have hg (j : ℕ) : g.t (j + 1) = (s j).2.2 := by simp [g]
  let m : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun n p ↦ if n = 0 then 1 else p + 3 + n) n
  have hm (n : ℕ) (hn : 1 ≤ n) : m (n + 1) = m n + 3 + n := ite_eq_right (by omega)
  -- block `n`, from the state `j` of its first end
  have hblock (n j t : ℕ) (hn : 1 ≤ n) (hj : s j = (n, 0, t)) :
      s (j + 1) = (n, 1, t + ⌈c * Real.log t⌉₊) ∧
      s (j + 2) = (n, 2, ⌈((s (j + 1)).2.2 : ℝ) ^ x⌉₊) ∧
      s (j + 3) = (n, 3, ⌈((s (j + 2)).2.2 : ℝ) ^ x⌉₊) ∧
      ∀ i < n, s (j + 4 + i) =
        if i + 1 < n then (n, i + 4, 2 * (s (j + 3 + i)).2.2)
        else (n + 1, 0, 2 * (s (j + 3 + i)).2.2) := by
    have h1 : s (j + 1) = (n, 1, t + ⌈c * Real.log t⌉₊) := by rw [hs, hj]; rfl
    have h2' : s (j + 2) = (n, 2, ⌈((s (j + 1)).2.2 : ℝ) ^ x⌉₊) := by rw [hs (j + 1), h1]; rfl
    have h3 : s (j + 3) = (n, 3, ⌈((s (j + 2)).2.2 : ℝ) ^ x⌉₊) := by rw [hs (j + 2), h2']; rfl
    refine ⟨h1, h2', h3, fun i hi ↦ ?_⟩
    have h4 : s (j + 3 + i) = (n, i + 3, (s (j + 3 + i)).2.2) := by
      induction i with
      | zero => rw [add_zero, h3]
      | succ i ih =>
        rw [show j + 3 + (i + 1) = j + 3 + i + 1 by omega, hs, ih (by omega)]
        simp only [logBatchStep]
        rw [ite_eq_left hi]
    rw [show j + 4 + i = j + 3 + i + 1 by omega, hs, h4]
    rfl
  have hstart (n : ℕ) (hn : 1 ≤ n) : ∃ j t, m n = j + 1 ∧ s j = (n, 0, t) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨0, max K 8, rfl, rfl⟩
    | succ n hn ih =>
      obtain ⟨j, t, hj, hst⟩ := ih
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h := (hblock (i + 1) j t hn hst).2.2.2 i (Nat.lt_succ_self i)
      rw [ite_eq_right (lt_irrefl _)] at h
      exact ⟨j + 4 + i, _, by rw [hm _ hn, hj]; omega, h⟩
  refine ⟨g, m, rfl, by simp [hg 0, s], fun n hn ↦ ⟨hm n hn, ?_⟩⟩
  obtain ⟨j, t, hj, hst⟩ := hstart n hn
  obtain ⟨h1, h2', h3, h4⟩ := hblock n j t hn hst
  rw [hj]
  refine ⟨?_, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hg (j + 1), hg j, h1, hst]
  · rw [show j + 1 + 2 = j + 2 + 1 by omega, hg (j + 2), hg (j + 1), h2']
  · rw [show j + 1 + 3 = j + 3 + 1 by omega, show j + 1 + 2 = j + 2 + 1 by omega, hg (j + 3),
      hg (j + 2), h3]
  · have h5 : g.t (j + 1 + 4 + i) = 2 * (s (j + 3 + i)).2.2 := by
      rw [show j + 1 + 4 + i = j + 4 + i + 1 by omega, hg, h4 i hi]
      split_ifs <;> rfl
    rw [h5, show j + 1 + 3 + i = j + 3 + i + 1 by omega, hg]

/-- `Incognita.Statements.P014.logbatch`: two arms, `c = 1`, `x = 2` and the grid of
`exists_logBatchGrid`. The learners are quantified in the conclusion of the statement; that a
consistent learner with a regret `O(log t_ℓ)` exists on this grid is a part of its second claim. -/
lemma logbatch_satisfiable :
    ∃ (c x : ℝ) (g : Grid (Fintype.card Bool)) (m : ℕ → ℕ), 2 ≤ Fintype.card Bool ∧ 0 < c ∧
      1 < x ∧ m 1 = 1 ∧ g.t 1 = max (Fintype.card Bool) 8 ∧
      ∀ n, 1 ≤ n → m (n + 1) = m n + 3 + n ∧
        g.t (m n + 1) = g.t (m n) + ⌈c * Real.log (g.t (m n))⌉₊ ∧
        g.t (m n + 2) = ⌈(g.t (m n + 1) : ℝ) ^ x⌉₊ ∧
        g.t (m n + 3) = ⌈(g.t (m n + 2) : ℝ) ^ x⌉₊ ∧
        ∀ i < n, g.t (m n + 4 + i) = 2 * g.t (m n + 3 + i) := by
  obtain ⟨g, m, h⟩ := exists_logBatchGrid (Fintype.card Bool) one_pos one_lt_two
  exact ⟨1, 2, g, m, two_le_card_bool, one_pos, one_lt_two, h⟩

/-! ### Groups of short batches -/

/-- A grid for two arms with a batch of one round before each long batch: its ends are
`3, 4, 5, 8, 9, 16, 17, …`, that is `2 ^ k` and `2 ^ k + 1`. -/
def shortBatchGrid : Grid (Fintype.card Bool) where
  t ℓ := if ℓ = 0 then 0 else 2 ^ (ℓ / 2 + 1) + ℓ % 2
  t_zero := rfl
  strictMono := strictMono_nat_of_lt_succ fun ℓ ↦ by
    rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
    · have h : (2 * k + 1) / 2 = k := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [h, hk.ne', show (2 * k + 1) % 2 = 1 by omega]
    · have h : (2 * k + 1) / 2 = k := by omega
      have h' : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      simp only [h, h', Nat.succ_ne_zero, ite_false, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1 + 1) % 2 = 0 by omega, pow_succ 2 (k + 1)]
      omega
  le_t_one := by simp

/-- The ends `r_k = 2 ^ k + 1` of `shortBatchGrid`, which are followed by a long batch. -/
def longBatchGrid : Grid (Fintype.card Bool) where
  t k := if k = 0 then 0 else 2 ^ k + 1
  t_zero := rfl
  strictMono := strictMono_nat_of_lt_succ fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simpa [hk.ne'] using Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self k)
  le_t_one := by simp

/-- If every end is at most twice the end before it, the ratios of a grid tend to `1`. -/
lemma tendsto_ratio_one_of_le_two_mul {K : ℕ} {g : Grid K}
    (h : ∀ ℓ, 1 ≤ ℓ → g.t (ℓ + 1) ≤ 2 * g.t ℓ) : Tendsto g.ratio atTop (nhds 1) := by
  have h1 := ((tendsto_const_nhds (x := Real.log 2)).div_atTop (g.tendsto_logEnd_atTop.comp
    (tendsto_sub_atTop_nat 1))).const_add 1
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall g.one_le_ratio) ?_
  filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
  have hpos : 0 < g.logEnd m := g.logEnd_pos (by omega)
  have ht : (0 : ℝ) < g.t m := g.t_pos (by omega)
  have h2 : g.logEnd (m + 1) ≤ Real.log 2 + g.logEnd m := by
    rw [Grid.logEnd, Grid.logEnd, ← Real.log_mul two_ne_zero ht.ne']
    exact Real.log_le_log (g.t_pos (by omega)) (by exact_mod_cast h m (by omega))
  rw [g.ratio_of_two_le hℓ, Function.comp_apply, Nat.add_sub_cancel, div_le_iff₀ hpos, add_mul,
    div_mul_cancel₀ _ hpos.ne', one_mul]
  linarith

lemma shortBatchGrid_ratio : Tendsto shortBatchGrid.ratio atTop (nhds 1) := by
  refine tendsto_ratio_one_of_le_two_mul fun ℓ hℓ ↦ ?_
  have h1 : (ℓ + 1) / 2 + 1 ≤ ℓ / 2 + 1 + 1 := by omega
  have h2 := Nat.pow_le_pow_right two_pos h1
  have h3 := Nat.one_le_two_pow (n := ℓ / 2 + 1)
  rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
  · have h : (2 * k + 1) / 2 = 2 * k / 2 := by omega
    simp only [shortBatchGrid, Nat.succ_ne_zero, show 2 * k ≠ 0 by omega, ite_false, h]
    omega
  · simp only [shortBatchGrid, Nat.succ_ne_zero, ite_false]
    rw [pow_succ 2 ((2 * k + 1) / 2 + 1)] at h2
    omega

/-- The ends `r_k = 2 ^ k + 1` of `shortBatchGrid` satisfy the hypotheses of Theorem `thm:groups`,
the one of (iii) included: `r_{k+1} - r_k⁺ = 1`. -/
lemma shortBatchGrid_spec :
    (∀ k, longBatchGrid.t k = shortBatchGrid.t (2 * k - 1)) ∧
      Tendsto (fun k ↦ ((shortBatchGrid.t (2 * k - 1 + 1) : ℝ) - longBatchGrid.t k) /
        Real.log (longBatchGrid.t k)) atTop atTop ∧
      (∃ C : ℝ, ∀ᶠ k in atTop, (longBatchGrid.t (k + 1) : ℝ) - shortBatchGrid.t (2 * k - 1 + 1) ≤
        C * Real.log (shortBatchGrid.t (2 * k - 1 + 1))) ∧
      Tendsto (fun k ↦ ((longBatchGrid.t (k + 1) : ℝ) - shortBatchGrid.t (2 * k - 1 + 1)) /
        Real.log (shortBatchGrid.t (2 * k - 1 + 1))) atTop (nhds 0) := by
  have hr (k : ℕ) (hk : 1 ≤ k) : longBatchGrid.t k = 2 ^ k + 1 := ite_eq_right (by omega)
  have hg (k : ℕ) (hk : 1 ≤ k) : shortBatchGrid.t (2 * k - 1 + 1) = 2 ^ (k + 1) := by
    simp [shortBatchGrid, show 2 * k - 1 + 1 = 2 * k by omega, show k ≠ 0 by omega]
  have hone (k : ℕ) (hk : 1 ≤ k) :
      (longBatchGrid.t (k + 1) : ℝ) - shortBatchGrid.t (2 * k - 1 + 1) = 1 := by
    rw [hr _ (by omega), hg k hk]
    push_cast
    ring
  have hlog : Tendsto (fun k ↦ Real.log (shortBatchGrid.t (2 * k - 1 + 1))) atTop atTop :=
    shortBatchGrid.tendsto_logEnd_atTop.comp (tendsto_atTop_mono
      (fun k ↦ show k ≤ 2 * k - 1 + 1 by omega) tendsto_id)
  refine ⟨fun k ↦ ?_, ?_, ⟨1, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · simp [hr k hk, shortBatchGrid, show 2 * k - 1 ≠ 0 by omega,
        show (2 * k - 1) / 2 + 1 = k by omega, show (2 * k - 1) % 2 = 1 by omega]
  · -- `r_k⁺ - r_k = r_k - 2 ≥ r_k / 2`, and `y / log y → ∞`
    have hlim : Tendsto (fun y : ℝ ↦ y / 2 / Real.log y) atTop atTop := by
      have h := ((Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_log_atTop).const_mul_atTop
        (show (0 : ℝ) < 1 / 2 by norm_num)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      simp only [Function.comp_apply, Real.exp_log hy, pow_one]
      ring
    refine tendsto_atTop_mono' _ ?_ (hlim.comp
      (tendsto_natCast_atTop_atTop.comp longBatchGrid.strictMono.tendsto_atTop))
    filter_upwards [eventually_ge_atTop 2] with k hk
    refine div_le_div_of_nonneg_right ?_ (longBatchGrid.logEnd_nonneg k)
    have h4 : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
    simp only [Function.comp_apply]
    rw [hr k (by omega), hg k (by omega)]
    push_cast
    rw [pow_succ]
    linarith
  · filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1] with k hk h
    rw [hone k hk, one_mul]
    exact h
  · refine (hlog.inv_tendsto_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hone k hk, one_div]
    rfl

/-- `Incognita.Statements.P014.groups_lower`: `shortBatchGrid`, its ends `r_k = 2 ^ k + 1`, HY, the
example instance and its sub-optimal arm `false`. The hypothesis of (iii) holds too. -/
lemma groups_lower_satisfiable :
    ∃ (g r : Grid (Fintype.card Bool)) (m : ℕ → ℕ) (alg : Algorithm Unit Bool ℝ)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧
      (∀ k, r.t k = g.t (m k)) ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop ∧
      (∃ C : ℝ, ∀ᶠ k in atTop,
        (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) ∧
      Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (nhds 0) ∧
      IsBatched alg g ∧ IsConsistentAtBatchEnds alg g (unitBandits Bool) ∧ ν ∈ unitBandits Bool ∧
      0 < gap ν a ∧
      ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) := by
  obtain ⟨h1, h2, h3, h4⟩ := shortBatchGrid_spec
  have hx := shortBatchGrid_ratio
  obtain ⟨C, hC⟩ := hyFamily_bounded le_rfl shortBatchGrid hx exampleBandit example_instance.1
    example_instance.2.2
  refine ⟨shortBatchGrid, longBatchGrid, fun k ↦ 2 * k - 1, hyFamily shortBatchGrid, exampleBandit,
    inferInstance, false, two_le_card_bool, h1, ⟨2, hx.eventually_le_const one_lt_two⟩, h2, h3, h4,
    isBatched_hyFamily _, hyFamily_isConsistent le_rfl _ hx, example_instance.1,
    example_instance.2.2, C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with ℓ h5 h6
  exact (div_le_iff₀ (shortBatchGrid.logEnd_pos h6)).mp h5

/-- `Incognita.Statements.P014.groups_upper`: an order of the arms and the grids of
`groups_lower_satisfiable`. The hypothesis of (iii) holds too. -/
lemma groups_upper_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g r : Grid (Fintype.card Bool)) (m : ℕ → ℕ),
      2 ≤ Fintype.card Bool ∧ (∀ k, r.t k = g.t (m k)) ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop ∧
      (∃ C : ℝ, ∀ᶠ k in atTop,
        (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) ∧
      Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
        (nhds 0) :=
  ⟨(Fintype.equivFin Bool).symm, shortBatchGrid, longBatchGrid, fun k ↦ 2 * k - 1,
    two_le_card_bool, shortBatchGrid_spec.1,
    ⟨2, shortBatchGrid_ratio.eventually_le_const one_lt_two⟩, shortBatchGrid_spec.2⟩

/-- `Incognita.Statements.P014.units_lower`, for every `k`, and
`Incognita.Statements.P014.horizon_lower`, for every `Y ≥ 1`: `X = 1`, HY, the example instance and
its sub-optimal arm `false`. The ratios of the grids of `𝒢°_1` tend to `1`, so HY is consistent on
all of them; it is in `𝓜_0`, so it sees up to every power `Y ≥ 1`. -/
lemma units_lower_satisfiable :
    ∃ (X : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧
      (∀ k : ℕ, InfoModel (k : ℕ∞) π) ∧ (∀ Y : ℝ, 1 ≤ Y → SeesUpToPower Y π) ∧
      (∀ g ∈ groupedGridClass (Fintype.card Bool) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits Bool)) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a := by
  refine ⟨1, hyFamily, exampleBandit, inferInstance, false, two_le_card_bool, le_rfl,
    hyFamily_price.1, fun Y hY ↦ ((hyFamily_price.1 0).seesUpToPower_one).mono hY, fun g hg ↦ ?_,
    example_instance.1, example_instance.2.2⟩
  refine hyFamily_isConsistent le_rfl g (tendsto_order.2
    ⟨fun c hc ↦ .of_forall fun ℓ ↦ hc.trans_le (g.one_le_ratio ℓ), fun c hc ↦ ?_⟩)
  exact (eventually_lt_of_limsup_lt (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 hc))).mono
    fun _ h ↦ EReal.coe_lt_coe_iff.1 h

/-- `Incognita.Statements.P014.horizon_lower`: `units_lower_satisfiable`. -/
alias horizon_lower_satisfiable := units_lower_satisfiable

/-- `Incognita.Statements.P014.units_attained` has the hypotheses of `price_attained`. -/
alias units_attained_satisfiable := price_attained_satisfiable

/-- `Incognita.Statements.P014.horizon_upper`: two arms, `X = 2` and `Y = 5`, so that `Y > X²`, the
hypothesis of the last claim, holds too. -/
lemma horizon_upper_satisfiable :
    ∃ X Y : ℝ, 2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧ 1 ≤ Y ∧ X ^ 2 < Y :=
  ⟨2, 5, two_le_card_bool, by norm_num, by norm_num, by norm_num⟩

/-- `Incognita.Statements.P014.horizon_sees`: `Y = 2`; and, for the learners of its conclusion, two
arms, an order of them and `Z = 2`. -/
lemma horizon_sees_satisfiable :
    ∃ (Y : ℝ) (_ : Fin (Fintype.card Bool) ≃ Bool) (Z : ℝ),
      1 < Y ∧ 2 ≤ Fintype.card Bool ∧ 1 < Z :=
  ⟨2, (Fintype.equivFin Bool).symm, 2, one_lt_two, two_le_card_bool, one_lt_two⟩

/-! ### The explicit bound for TwoAhead -/

/-- `Incognita.Statements.P014.explicit_bound`: the doubly exponential grid, the levels of `TA₃`
with the nets `U_{ℓ+1} = ⌈h_ℓ²⌉` (`exists_levelFits_doublyExp`), the example instance and its
sub-optimal arm `false`, `X = 2` and `t = t_1`. -/
lemma explicit_bound_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)) (lev : ℕ → ℝ) (U : ℕ → ℕ)
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool) (X : ℝ) (i₀ t : ℕ),
      2 ≤ Fintype.card Bool ∧ TwoAhead.IsInput g lev U ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      1 ≤ X ∧ 1 ≤ i₀ ∧ TwoAhead.LevelFits g lev U (minGap ν) X i₀ ∧ g.t 1 ≤ t := by
  obtain ⟨c, hc1, hc2⟩ := exists_gap_eq_minGap ⟨false, example_instance.2.2⟩
  obtain ⟨i₀, h1, h2⟩ := exists_levelFits_doublyExp (hc2 ▸ hc1)
  have h3 := isInput_levelThree (Grid.doublyExp (K := 2) 2 le_rfl)
  refine ⟨(Fintype.equivFin Bool).symm, Grid.doublyExp (K := 2) 2 le_rfl, _, _, exampleBandit,
    inferInstance, false, 2, i₀, _, two_le_card_bool,
    ⟨h3.one_le_level, h3.level_mono, rfl, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩, example_instance.1,
    example_instance.2.2, one_le_two, h1, h2, le_rfl⟩
  · split_ifs
    · exact le_rfl
    · have := h3.one_le_level _ (Grid.strictMono _ |>.monotone (show 1 ≤ ℓ - 1 by omega))
      exact Nat.ceil_pos.2 (by positivity)
  · simp [show ¬ ℓ + 1 ≤ 1 by omega]

/-- For `u ≥ 512`, `u + 4 ⌈(4 log u)²⌉ ≤ u²`: the batches of the doubly exponential grid with
`t_1 = 512` are long enough for the nets of the learners. -/
lemma add_ceil_log_sq_le {u : ℕ} (hu : 512 ≤ u) :
    u + 4 * ⌈(4 * Real.log u) ^ 2⌉₊ ≤ u ^ 2 := by
  have hu' : (512 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have h2 : Real.log u ≤ 2 * √u := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < u by linarith))
    rw [Real.log_sqrt (by linarith)] at this
    linarith
  have h3 : Real.log u ^ 2 ≤ 4 * u := by
    calc Real.log u ^ 2 ≤ (2 * √(u : ℝ)) ^ 2 := by gcongr
      _ = 4 * (u : ℝ) := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have h4 := (Nat.ceil_lt_add_one (sq_nonneg (4 * Real.log u))).le
  have h5 : (u : ℝ) + 4 * ⌈(4 * Real.log u) ^ 2⌉₊ ≤ (u : ℝ) ^ 2 := by nlinarith
  exact_mod_cast h5

/-- The doubly exponential grid `t_ℓ = 512 ^ 2 ^ (ℓ - 1)` for two arms. -/
noncomputable abbrev dexpWide : Grid (Fintype.card Bool) :=
  Grid.doublyExp 512 (by simp)

lemma dexpWide_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : dexpWide.t (ℓ + 1) = dexpWide.t ℓ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Grid.doublyExp_t (by omega), Grid.doublyExp_t (by omega), Nat.add_sub_cancel,
    Nat.add_sub_cancel, pow_succ, pow_mul]

lemma log_dexpWide_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (dexpWide.t (ℓ + 1)) = 2 * Real.log (dexpWide.t ℓ) := by
  rw [dexpWide_succ hℓ, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

lemma le_dexpWide {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 512 ≤ dexpWide.t ℓ :=
  (by simp : 512 ≤ dexpWide.t 1).trans (dexpWide.strictMono.monotone hℓ)

/-- `Incognita.Statements.P014.uniform_bound`: `X = 2`, the doubly exponential grid with
`t_1 = 512`, the example instance and its sub-optimal arm `false`, and `ℓ = 1`. -/
lemma uniform_bound_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (X : ℝ) (g : Grid (Fintype.card Bool))
      (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool) (ℓ : ℕ), 2 ≤ Fintype.card Bool ∧
      1 ≤ X ∧ (∀ ℓ, 2 ≤ ℓ → g.ratio ℓ ≤ X) ∧
      (∀ ℓ, 2 ≤ ℓ →
        2 * Fintype.card Bool * ⌈Real.log (g.t (ℓ + 1)) ^ 2⌉₊ ≤ g.t ℓ - g.t (ℓ - 1)) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ 1 ≤ ℓ := by
  refine ⟨(Fintype.equivFin Bool).symm, 2, dexpWide, exampleBandit, inferInstance, false, 1,
    two_le_card_bool, one_le_two, fun ℓ hℓ ↦ (Grid.ratio_doublyExp hℓ).le, fun ℓ hℓ ↦ ?_,
    example_instance.1, example_instance.2.2, le_rfl⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have h := add_ceil_log_sq_le (le_dexpWide (show 1 ≤ m + 1 by omega))
  rw [log_dexpWide_succ (by omega), log_dexpWide_succ (show 1 ≤ m + 1 by omega), ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num, dexpWide_succ (show 1 ≤ m + 1 by omega),
    show 2 * Fintype.card Bool = 4 from rfl, show m + 2 - 1 = m + 1 by omega]
  omega

/-- `Incognita.Statements.P014.every_target_reached`: `explicit_bound_satisfiable`. -/
alias every_target_reached_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.suboptimal_leader_rare`: `explicit_bound_satisfiable`; the claim is
for every rank `ℓ ≥ i₀ + 2`. -/
alias suboptimal_leader_rare_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.count_decomposition`: `explicit_bound_satisfiable`. -/
alias count_decomposition_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.targets_le`: `explicit_bound_satisfiable`; the numbers `ms` and `Ka`
are given by their equations. -/
alias targets_le_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.wrong_estimates_rare`: `explicit_bound_satisfiable`; the numbers `ms`
and `Ka` are given by their equations, and the claim is for every `y ≥ 0`. -/
alias wrong_estimates_rare_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.twoAhead_limsup`: `explicit_bound_satisfiable`. -/
alias twoAhead_limsup_satisfiable := explicit_bound_satisfiable

/-- `Incognita.Statements.P014.empirical_divergence_tail`: the example instance, its sub-optimal arm
`false`, the coordinates of the infinite product of its law, and `n = 1`. -/
lemma empirical_divergence_tail_satisfiable :
    ∃ (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool) (P : Measure (ℕ → ℝ))
      (_ : IsProbabilityMeasure P) (Y : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ), 2 ≤ Fintype.card Bool ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧ iIndepFun Y P ∧ (∀ i, HasLaw (Y i) (ν a) P) ∧ 1 ≤ n :=
  ⟨exampleBandit, inferInstance, false, _, inferInstance, _, 1, two_le_card_bool,
    example_instance.1, example_instance.2.2, (iid_coord (exampleBandit false)).1,
    (iid_coord (exampleBandit false)).2, le_rfl⟩

/-- `Incognita.Statements.P014.informed_fit`: the doubly exponential grid and the example instance.
The hypotheses of (i) and those of (ii), for `X = 2`, hold too. -/
lemma informed_fit_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (X : ℝ),
      2 ≤ Fintype.card Bool ∧ ν ∈ unitBandits Bool ∧ (∃ a : Bool, 0 < gap ν a) ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop ∧
      1 ≤ X ∧ g ∈ gridClass (Fintype.card Bool) X :=
  ⟨dexpTwo, exampleBandit, inferInstance, 2, two_le_card_bool, example_instance.1,
    ⟨false, example_instance.2.2⟩, dexpTwo_ratio_le, (doublyExp_mem_gridClass _).2, one_le_two,
    doublyExp_mem_gridClass _⟩

/-- `Incognita.Statements.P014.uninformed_fit`: the doubly exponential grid with `t_1 = 512` and the
factors `y_k = 2`, for which every end is kept. The hypothesis of (ii) and a `ν ∈ 𝒫` with a
sub-optimal arm are included. -/
lemma uninformed_fit_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧ (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧
      (∀ k, 1 ≤ k → 1 ≤ y k fun i ↦ g.factorSeq y (i + 1)) ∧
      (∃ yb : ℝ, ∀ k, 1 ≤ k → y k (fun i ↦ g.factorSeq y (i + 1)) ≤ yb) ∧
      (∀ c < (1 : ℝ), ∀ᶠ k in atTop,
        c < y (k - 1) (fun i ↦ g.factorSeq y (i + 1)) ^ 2 * Real.log (g.factorSeq y k) /
          Real.log (g.factorSeq y (k + 2))) ∧
      ν ∈ unitBandits Bool ∧ ∃ a : Bool, 0 < gap ν a := by
  have hself : dexpWide.factorThin (fun _ _ ↦ 2) Fintype.card_pos = dexpWide := by
    refine Grid.factorThin_eq_self _ _ _ fun k hk ↦ ?_
    have hu := le_dexpWide hk
    have hlog : 1 ≤ 4 * Real.log (dexpWide.t k) := by
      have h1 := Real.log_two_gt_d9
      have h2 := dexpWide.log_two_le_logEnd hk
      unfold Grid.logEnd at h2
      linarith
    have hlev : levelOn (fun _ _ ↦ 2) dexpWide.t (k - 1) (dexpWide.t k) ≤
        4 * Real.log (dexpWide.t k) := by
      unfold levelOn
      split_ifs with h0
      · obtain rfl : k = 1 := by omega
        exact max_le hlog (by norm_num)
      · refine (Finset.fold_max_le _).2 ⟨hlog, fun j _ ↦ ?_⟩
        have h1 : 0 < min (dexpWide.t k) (dexpWide.t (j + 1)) :=
          lt_min (by omega) (by have := le_dexpWide (show 1 ≤ j + 1 by omega); omega)
        have h2 : Real.log (min (dexpWide.t k) (dexpWide.t (j + 1)) : ℕ) ≤
            Real.log (dexpWide.t k) :=
          Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast min_le_left _ _)
        linarith
    have h0 := one_le_levelOn (fun _ _ ↦ 2) dexpWide.t (k - 1) (dexpWide.t k)
    rw [dexpWide_succ hk, show 2 * Fintype.card Bool = 4 from rfl]
    refine le_trans ?_ (add_ceil_log_sq_le hu)
    gcongr
  have hs (k : ℕ) : dexpWide.factorSeq (fun _ _ ↦ 2) k = dexpWide.t k :=
    congrArg (fun g : Grid (Fintype.card Bool) ↦ g.t k) hself
  refine ⟨dexpWide, fun _ _ ↦ 2, exampleBandit, inferInstance, two_le_card_bool,
    ⟨2, (eventually_ge_atTop 2).mono fun ℓ hℓ ↦ (Grid.ratio_doublyExp hℓ).le⟩,
    fun _ _ ↦ one_le_two, ⟨2, fun _ _ ↦ le_rfl⟩, fun c hc ↦ ?_, example_instance.1, false,
    example_instance.2.2⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : 0 < Real.log (dexpWide.t k) := dexpWide.logEnd_pos hk
  rw [hs, hs, log_dexpWide_succ (show 1 ≤ k + 1 by omega), log_dexpWide_succ hk,
    lt_div_iff₀ (by positivity)]
  nlinarith

/-! ### The learners that follow Prepare -/

/-- `Incognita.Statements.P014.prepare_requests_met`: the doubly exponential grid with the plan
`ψ_ℓ = log t_{ℓ+1}` at full speed, for which every end is hurried, and `k₀ = 1`. Some run follows
the rules: almost every run of `Prepare` for the example instance does. -/
lemma prepare_requests_met_satisfiable :
    ∃ (e : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)) (ψ γ : ℕ → ℝ) (k₀ : ℕ)
      (P : Prepare.Input) (ω : ℕ → Round Unit Bool ℝ), 2 ≤ Fintype.card Bool ∧ IsPlan ψ γ ∧
      1 ≤ k₀ ∧ P = Prepare.gridInput g ψ γ k₀ ∧ P.Follows e ω ∧ ∀ ℓ, g.IsHurried ψ ℓ := by
  obtain ⟨ω, hω⟩ := (ae_follows_prepare (Fintype.equivFin Bool).symm dexpTwo
    (fun ℓ ↦ Real.log (dexpTwo.t (ℓ + 1))) dexpTwo.fullSpeed exampleBandit).exists
  exact ⟨_, dexpTwo, _, _, 1, _, ω, two_le_card_bool, dexpTwo_plan.1, le_rfl, rfl, hω,
    dexpTwo.isHurried_one⟩

/-- `Incognita.Statements.P014.prepare_leader_rare`: the grid and the plan of
`prepare_requests_met_satisfiable`, which fits the grid from rank `k₀ = 1`, the example instance and
its sub-optimal arm `false`. The learner of the conclusion exists too: it is `Prepare`. -/
lemma prepare_leader_rare_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ψ γ : ℕ → ℝ) (k₀ : ℕ) (P : Prepare.Input) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool) (e : Fin (Fintype.card Bool) ≃ Bool)
      (alg : Algorithm Unit Bool ℝ), 2 ≤ Fintype.card Bool ∧ IsPlan ψ γ ∧ 1 ≤ k₀ ∧
      g.PlanFits ψ γ k₀ ∧ P = Prepare.gridInput g ψ γ k₀ ∧ ν ∈ unitBandits Bool ∧ 0 < gap ν a ∧
      IsBatched alg g ∧ ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω :=
  ⟨dexpTwo, _, _, 1, _, exampleBandit, inferInstance, false, (Fintype.equivFin Bool).symm, _,
    two_le_card_bool, dexpTwo_plan.1, le_rfl, dexpTwo_plan.2, rfl, example_instance.1,
    example_instance.2.2, isBatched_prepare _ _ _ _, ae_follows_prepare _ _ _ _ _⟩

/-- `Incognita.Statements.P014.prepare_min_count`: `prepare_leader_rare_satisfiable`. -/
alias prepare_min_count_satisfiable := prepare_leader_rare_satisfiable

/-- `Incognita.Statements.P014.prepare_wrong_estimates_rare`: `prepare_leader_rare_satisfiable`; the
numbers `ms` and `Ka` are given by their equations. -/
alias prepare_wrong_estimates_rare_satisfiable := prepare_leader_rare_satisfiable

/-- `Incognita.Statements.P014.prepare_count_le`: `prepare_leader_rare_satisfiable`. -/
alias prepare_count_le_satisfiable := prepare_leader_rare_satisfiable

/-- `Incognita.Statements.P014.prepare_sharing`: the doubly exponential grid with the plan
`ψ_ℓ = log t_{ℓ+2}` at full speed, for which no end is hurried, and the example instance. -/
lemma prepare_sharing_satisfiable :
    ∃ (_ : Fin (Fintype.card Bool) ≃ Bool) (g : Grid (Fintype.card Bool)) (ψ γ : ℕ → ℝ)
      (P : Prepare.Input) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧
      IsPlan ψ γ ∧ (∀ ℓ, 1 ≤ ℓ → ¬ g.IsHurried ψ ℓ) ∧ P = Prepare.gridInput g ψ γ 1 ∧
      ν ∈ unitBandits Bool ∧ ∃ a : Bool, 0 < gap ν a :=
  ⟨(Fintype.equivFin Bool).symm, dexpTwo, _, _, _, exampleBandit, inferInstance, two_le_card_bool,
    dexpTwo.isPlan_two, fun ℓ _ ↦ dexpTwo.not_isHurried_two ℓ, rfl, example_instance.1, false,
    example_instance.2.2⟩

end Incognita.P014
