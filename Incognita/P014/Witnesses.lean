/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.Plan
public import Incognita.BatchedBandits.TiltedMeasure
public import Incognita.P000.BoundaryTilts
public import Incognita.P011.Witnesses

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
consistent on all of them (`hyFamily_price`).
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
    Real.log (factorialGrid.t (ℓ + 1)) = (ℓ + 1) * Real.log (factorialGrid.t ℓ) := by
  rw [factorialGrid_t_succ hℓ, Nat.cast_pow, Real.log_pow]
  push_cast
  ring

/-- `log t_ℓ ≥ ℓ` on `factorialGrid`. -/
lemma le_log_factorialGrid {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (ℓ : ℝ) ≤ Real.log (factorialGrid.t ℓ) := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  rw [factorialGrid_t hℓ, Nat.cast_pow, Real.log_pow]
  have h1 : (ℓ : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.self_le_factorial ℓ
  push_cast
  nlinarith

/-- `log t_{ℓ+2} ≤ 6 (log t_ℓ) ^ 3` on `factorialGrid`. -/
lemma log_factorialGrid_add_two_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.log (factorialGrid.t (ℓ + 2)) ≤ 6 * Real.log (factorialGrid.t ℓ) ^ 3 := by
  have h1 := le_log_factorialGrid hℓ
  have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [log_factorialGrid_succ (show 1 ≤ ℓ + 1 by omega), log_factorialGrid_succ hℓ]
  set L := Real.log (factorialGrid.t ℓ)
  push_cast
  have h3 : ((ℓ : ℝ) + 1 + 1) * (ℓ + 1) ≤ 6 * L ^ 2 := by nlinarith
  calc ((ℓ : ℝ) + 1 + 1) * ((ℓ + 1) * L) = ((ℓ : ℝ) + 1 + 1) * (ℓ + 1) * L := by ring
    _ ≤ 6 * L ^ 2 * L := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 6 * L ^ 3 := by ring

/-- The grid of the paper's example satisfies the hypotheses of Corollary `cor:infinite`. -/
lemma factorialGrid_spec :
    Tendsto factorialGrid.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((factorialGrid.t ℓ : ℝ) - factorialGrid.t (ℓ - 1)) /
        Real.log (factorialGrid.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (factorialGrid.t (ℓ + 2))) /
        Real.log (factorialGrid.t ℓ)) atTop (nhds 0) := by
  set g := factorialGrid
  have hL : Tendsto (fun ℓ ↦ Real.log (g.t ℓ)) atTop atTop := g.tendsto_logEnd_atTop
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    have hpos : 0 < Real.log (g.t m) := g.logEnd_pos (by omega)
    rw [g.ratio_of_two_le hℓ, Nat.add_sub_cancel, Grid.logEnd, Grid.logEnd,
      log_factorialGrid_succ (by omega), mul_div_cancel_right₀ _ hpos.ne']
    push_cast
    ring
  · -- `B_ℓ / log t_{ℓ+2} ≥ t_ℓ / (12 (log t_ℓ) ^ 3)`
    have h := ((Real.tendsto_exp_div_pow_atTop 3).comp hL).const_mul_atTop
      (show (0 : ℝ) < 1 / 12 by norm_num)
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
    have ht : (0 : ℝ) < g.t (m + 1) := by exact_mod_cast g.t_pos (show 1 ≤ m + 1 by omega)
    have hpos : 0 < Real.log (g.t (m + 1)) := g.logEnd_pos (by omega)
    have hpos' : 0 < Real.log (g.t (m + 1 + 2)) := g.logEnd_pos (by omega)
    have h2 : 2 * (g.t m : ℝ) ≤ g.t (m + 1) := by
      have h3 : 2 ≤ g.t m := g.two_le_t (by omega)
      have h4 : 2 * g.t m ≤ g.t (m + 1) := by
        rw [factorialGrid_t_succ (show 1 ≤ m by omega)]
        calc 2 * g.t m ≤ g.t m * g.t m := Nat.mul_le_mul_right _ h3
          _ = g.t m ^ 2 := (sq _).symm
          _ ≤ g.t m ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h4
    simp only [Function.comp_apply, Real.exp_log ht, Nat.add_sub_cancel]
    calc 1 / 12 * ((g.t (m + 1) : ℝ) / Real.log (g.t (m + 1)) ^ 3)
        = (g.t (m + 1) : ℝ) / 2 / (6 * Real.log (g.t (m + 1)) ^ 3) := by
          field_simp
          norm_num
      _ ≤ (g.t (m + 1) : ℝ) / 2 / Real.log (g.t (m + 1 + 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos'
            (log_factorialGrid_add_two_le (by omega))
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hpos'.le
  · -- `log log t_{ℓ+2} ≤ log 6 + 3 log log t_ℓ`
    have h1 : Tendsto (fun x : ℝ ↦ (Real.log 6 + 3 * Real.log x) / x) atTop (nhds 0) := by
      have h2 := (tendsto_const_nhds (x := Real.log 6)).div_atTop tendsto_id
      have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 3
      rw [mul_zero] at h3
      have h4 := h2.add h3
      rw [add_zero] at h4
      refine h4.congr fun x ↦ ?_
      simp only [id]
      ring
    refine squeeze_zero' ?_ ?_ (h1.comp hL)
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have h2 := le_log_factorialGrid (show 1 ≤ ℓ + 2 by omega)
      push_cast at h2
      have h3 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
      exact div_nonneg (Real.log_nonneg (by linarith)) (g.logEnd_nonneg ℓ)
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hpos : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc Real.log (Real.log (g.t (ℓ + 2))) ≤ Real.log (6 * Real.log (g.t ℓ) ^ 3) :=
            Real.log_le_log (g.logEnd_pos (by omega)) (log_factorialGrid_add_two_le hℓ)
        _ = Real.log 6 + 3 * Real.log (Real.log (g.t ℓ)) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            norm_num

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

end Incognita.P014
