/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Topology.ENNRealLimsup
public import Incognita.P019.LevelsDoubling
public import Incognita.P019.ScheduleTransfer

/-! # P019: the upper bounds for the learners `Lift`

The transfer `schedule_transfer` along the schedules of [INC-P019, Lemma `lem:levels`]; the change
of normalisation, from the level to the logarithm of the paper, is `Incognita.limsup_ofReal_div_le`.

* `main_three_ends`, `main_no_end`: the frozen statements of [INC-P019, Theorem `thm:main`(i),
  (ii)], for `Lift_3` and `Lift_0^ε`.
* `exact_strong_guard`, `exact_guard`: the frozen statements of [INC-P019, Theorem `thm:exact`(i),
  (ii)], for `Lift_0^Ψ` with a strong guard and `Lift_2^Ψ` with a guard. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-- **Theorem `thm:main`(i)** [INC-P019]: with the three next ends, `Lift_3` pulls a sub-optimal arm
at most `(C_a + o(1)) log t_{ℓ+2}` times before `t_ℓ`. -/
theorem main_three_ends {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (liftThree e box β₀ g) (Environment.bandit ν))) /
                Real.log (g.t (ℓ + 2)))) atTop ≤ boxConstant box ν a := by
  obtain ⟨hinfo, hlevels⟩ := levels_three hK e box hβ₀
  refine ⟨hinfo, fun g hX hlong ν _ hν a ha ↦ ?_⟩
  obtain ⟨hD, hadm, hlev⟩ := hlevels g hX hlong
  have h := schedule_transfer hF hK e hbox hβ₀ g _ hD hadm 0 (Or.inl ⟨rfl, fun _ _ ↦ rfl⟩) ν hν ha
  have hlog : Tendsto (fun ℓ ↦ Real.log (g.t (ℓ + 2))) atTop atTop :=
    g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)
  refine (limsup_ofReal_div_le g.strictMono.tendsto_atTop one_pos h ?_
    (hlog.eventually_gt_atTop 0) ?_).trans_eq (by rw [ENNReal.ofReal_one, one_mul])
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact_mod_cast hD.one_le_level _ (by have := g.two_le_t hℓ; omega)
  · refine (Tendsto.limsup_eq ?_).le
    refine ENNReal.tendsto_ofReal (((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hlog).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [hlev ℓ hℓ]
    rfl

/-- **Theorem `thm:main`(ii)** [INC-P019]: without future ends, on a grid with limit `x`, `Lift_0^ε`
pulls a sub-optimal arm at most `((1 + ε) x² C_a + o(1)) log t` times before `t`. -/
theorem main_no_end {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {ε : ℝ} (hε : 0 < ε) :
    InfoModel (0 : ℕ∞) (liftZero e box β₀ ε) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun t : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a t ω : ℝ)
              ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν))) /
                Real.log t)) atTop ≤ ENNReal.ofReal ((1 + ε) * x ^ 2) * boxConstant box ν a := by
  obtain ⟨hinfo, hlevels⟩ := levels_zero hK e box hβ₀ hε
  refine ⟨hinfo, fun x hx g hg ν _ hν a ha ↦ ?_⟩
  obtain ⟨hD, hadm, hlev⟩ := hlevels x hx g hg
  have h := schedule_transfer hF hK e hbox hβ₀ g _ hD hadm 0 (Or.inl ⟨rfl, fun _ _ ↦ rfl⟩) ν hν ha
  refine limsup_ofReal_div_le (φ := id) tendsto_id (by positivity) h ?_ ?_ hlev
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact_mod_cast hD.one_le_level t ht
  · filter_upwards [eventually_ge_atTop 2] with t ht
    exact Real.log_pos (by exact_mod_cast ht)

/-- **Theorem `thm:exact`(i)** [INC-P019]: with a strong guard and without future ends, `Lift_0^Ψ`
pulls a sub-optimal arm at most `(x² C_a + o(1)) log t` times before `t`. -/
theorem exact_strong_guard {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {Ψ : TwoSampleStatistic} (hΨ : IsStrongGuard F Ψ) :
    InfoModel (0 : ℕ∞) (liftZeroGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun t : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a t ω : ℝ)
              ∂(trajMeasure (liftZeroGuard e box β₀ Ψ g) (Environment.bandit ν))) /
                Real.log t)) atTop ≤ ENNReal.ofReal (x ^ 2) * boxConstant box ν a := by
  obtain ⟨hinfo, hlevels⟩ := levels_zero_guard hF hΨ.toIsGuard hK e box hβ₀
  refine ⟨hinfo, fun x hx g hg ν _ hν a ha ↦ ?_⟩
  obtain ⟨hD, hadm, hlev⟩ := hlevels x hx g hg
  have h := schedule_transfer hF hK e hbox hβ₀ g _ hD hadm Ψ (Or.inr (Or.inr hΨ)) ν hν ha
  refine limsup_ofReal_div_le (φ := id) tendsto_id (by positivity) h ?_ ?_ hlev
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact_mod_cast hD.one_le_level t ht
  · filter_upwards [eventually_ge_atTop 2] with t ht
    exact Real.log_pos (by exact_mod_cast ht)

/-- **Theorem `thm:exact`(ii)** [INC-P019]: with a guard and the two next ends, `Lift_2^Ψ` pulls a
sub-optimal arm at most `(x² C_a + o(1)) log t_ℓ` times before `t_ℓ`. -/
theorem exact_guard {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {Ψ : TwoSampleStatistic} (hΨ : IsGuard F Ψ) :
    InfoModel (2 : ℕ∞) (liftTwoGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        g.HasLongBatches → ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
          ν ∈ productClass (fun _ ↦ F) → ∀ a : α, 0 < gap ν a →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (liftTwoGuard e box β₀ Ψ g) (Environment.bandit ν))) /
                Real.log (g.t ℓ))) atTop ≤ ENNReal.ofReal (x ^ 2) * boxConstant box ν a := by
  obtain ⟨hinfo, hlevels⟩ := levels_two_guard hF hΨ hK e box hβ₀
  refine ⟨hinfo, fun x hx g hg hlong ν _ hν a ha ↦ ?_⟩
  obtain ⟨hD, hadm, hconf, hlev⟩ := hlevels x hx g hg hlong
  have h := schedule_transfer hF hK e hbox hβ₀ g _ hD hadm Ψ (Or.inr (Or.inl ⟨hΨ, hconf⟩)) ν hν ha
  refine limsup_ofReal_div_le g.strictMono.tendsto_atTop (by positivity) h ?_
    (g.tendsto_logEnd_atTop.eventually_gt_atTop 0) (ENNReal.tendsto_ofReal hlev).limsup_eq.le
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  exact_mod_cast hD.one_le_level _ (by have := g.two_le_t hℓ; omega)

end Incognita.P019
