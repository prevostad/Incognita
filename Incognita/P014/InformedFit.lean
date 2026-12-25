/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.Instances
public import Incognita.P014.TwoAheadLimits

/-! # P014, `lem:informed` and `cor:uniform`: the levels of the informed learners fit the grid

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `Incognita.P014.informed_fit` [INC-P014, Lemma `lem:informed`];
* `Incognita.P014.uniform_bound` [INC-P014, Corollary `cor:uniform`].

`TwoAhead.exists_levelFits_levelTwo` is the case of `TA₂^X`, and `TwoAhead.levelFits_levelThree` the
one of `TA₃` from an explicit rank, on a grid whose batches are all long. `informed_fit` is marked
`nolint unusedArguments`: its signature is fixed by the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- On a grid of `𝒢_X`, the ratios are eventually at most any `X' > X`. -/
lemma eventually_ratio_le_of_mem_gridClass {K : ℕ} {X X' : ℝ} {g : Grid K} (hg : g ∈ gridClass K X)
    (h : X < X') : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X' := by
  filter_upwards [eventually_lt_of_limsup_lt (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 h))] with ℓ hℓ
  exact (EReal.coe_lt_coe_iff.1 hℓ).le

/-- [INC-P014, Lemma `lem:informed`(ii)] On a grid of `𝒢_X`, `X ≥ 1`, the levels and the nets of
`TA₂^X` fit the grid with `X + 1`, from some rank `i₀ ≥ 1`. -/
lemma TwoAhead.exists_levelFits_levelTwo {K : ℕ} (hK : 0 < K) {g : Grid K} {Δ X : ℝ} (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (hX : 1 ≤ X) (hg : g ∈ gridClass K X) :
    ∃ i₀, 1 ≤ i₀ ∧
      TwoAhead.LevelFits g (g.levelTwo X) (g.informedNet (g.levelTwo X)) Δ (X + 1) i₀ := by
  have hX0 : 0 < X := by linarith
  have h8 : 0 < 1 - Δ / 8 := by linarith
  have h1 := TwoAhead.eventually_logEnd_succ_le_mul
    (eventually_ratio_le_of_mem_gridClass hg (lt_add_one X))
  -- (C2): `x_{ℓ+2} ≤ X / (1 - Δ/8)`
  have h2 := TwoAhead.eventually_logEnd_succ_le_mul (eventually_ratio_le_of_mem_gridClass hg
    (show X < X / (1 - Δ / 8) from (lt_div_iff₀ h8).2 (by nlinarith)))
  refine TwoAhead.exists_levelFits_informedNet hK g (C := X * (X + 1)) hΔ hΔ1 hg.2
    (isInput_levelTwo g hX).one_le_level (fun ℓ v hv1 hv2 ↦ ?_) ?_ ?_ ?_
  · rw [Grid.levelTwo, Grid.levelTwo, g.batchOf_t_sub_one (by omega),
      g.batchOf_eq_iff.mpr (⟨by omega, by omega⟩ : g.t ℓ ≤ v - 1 ∧ v - 1 < g.t (ℓ + 1))]
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually h1, eventually_ge_atTop 1] with ℓ a1 a2
    rw [g.levelTwo_t X a2, g.levelTwo_t X (by omega), mul_left_comm]
    exact mul_le_mul_of_nonneg_left a1 hX0.le
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually h2, eventually_ge_atTop 1] with ℓ a1 a2
    rw [g.levelTwo_t X a2]
    refine (mul_le_mul_of_nonneg_left a1 h8.le).trans_eq ?_
    rw [← mul_assoc, mul_div_cancel₀ _ h8.ne']
    rfl
  · filter_upwards [h1, eventually_ge_atTop 1] with ℓ a1 a2
    rw [g.levelTwo_t X a2, mul_assoc]
    exact mul_le_mul_of_nonneg_left a1 hX0.le

/-- **The levels of the informed learners fit the grid** [INC-P014, Lemma `lem:informed`]. -/
@[nolint unusedArguments]
theorem informed_fit {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    ((∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) →
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop →
      ∃ X : ℝ, 1 ≤ X ∧ ∃ i₀, 1 ≤ i₀ ∧
        TwoAhead.LevelFits g g.levelThree (g.informedNet g.levelThree) (minGap ν) X i₀) ∧
    ∀ X : ℝ, 1 ≤ X → g ∈ gridClass (Fintype.card α) X →
      ∃ i₀, 1 ≤ i₀ ∧ TwoAhead.LevelFits g (g.levelTwo X) (g.informedNet (g.levelTwo X))
        (minGap ν) (X + 1) i₀ := by
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν hsub
  exact ⟨TwoAhead.exists_levelFits_levelThree (by omega) hΔ hΔ1,
    fun X hX hg ↦ TwoAhead.exists_levelFits_levelTwo (by omega) hΔ hΔ1 hX hg⟩

/-- [INC-P014, proof of Corollary `cor:uniform`] If `x_ℓ ≤ X` and `B_ℓ ≥ 2 K ⌈(log t_{ℓ+1})²⌉` for
every `ℓ ≥ 2`, the levels and the nets of `TA₃` fit the grid from every rank `i₀ ≥ 1` with
`log t_{i₀+2} ≥ 7 X / Δ²`. -/
lemma TwoAhead.levelFits_levelThree {K : ℕ} (hK : 0 < K) {g : Grid K} {Δ X : ℝ} (hΔ : 0 < Δ)
    (hratio : ∀ ℓ, 2 ≤ ℓ → g.ratio ℓ ≤ X)
    (hlen : ∀ ℓ, 2 ≤ ℓ → 2 * K * ⌈Real.log (g.t (ℓ + 1)) ^ 2⌉₊ ≤ g.t ℓ - g.t (ℓ - 1))
    {i₀ : ℕ} (hi₀ : 1 ≤ i₀) (hlog : 7 * X / Δ ^ 2 ≤ Real.log (g.t (i₀ + 2))) :
    TwoAhead.LevelFits g g.levelThree (g.informedNet g.levelThree) Δ X i₀ := by
  have hsucc (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log (g.t (ℓ + 1)) ≤ X * Real.log (g.t ℓ) :=
    (g.logEnd_succ_eq hℓ).trans_le
      (mul_le_mul_of_nonneg_right (hratio _ (by omega)) (g.logEnd_nonneg ℓ))
  -- the nets are not cut
  have hnet (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
      g.informedNet g.levelThree (ℓ + 1) = ⌈Real.log (g.t (ℓ + 2)) ^ 2⌉₊ := by
    have h1 := one_le_log_t g (ℓ := ℓ + 2) (by omega)
    have h2 : 0 < ⌈Real.log (g.t (ℓ + 2)) ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h3 := hlen (ℓ + 1) (by omega)
    rw [Nat.add_sub_cancel] at h3
    rw [Grid.informedNet, ite_eq_right (by omega), Nat.add_sub_cancel, g.levelThree_t hℓ,
      min_eq_left ((Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])), max_eq_right h2]
  refine ⟨fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ v hv1 hv2 _ ↦ ?_⟩
  · rw [g.levelThree_t (by omega), g.levelThree_t (by omega)]
    exact hsucc (ℓ + 2) (by omega)
  · rw [g.levelThree_t (by omega)]
    exact mul_le_of_le_one_left (g.logEnd_nonneg _) (by linarith)
  · rw [hnet ℓ (by omega), g.levelThree_t (by omega)]
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : Real.log (g.t (i₀ + 2)) ≤ Real.log (g.t (ℓ + 2)) := g.logEnd_monotone (by omega)
    have h2 : 0 ≤ Real.log (g.t (ℓ + 2)) := g.logEnd_nonneg _
    calc 7 * Real.log (g.t (ℓ + 1 + 2)) / Δ ^ 2
        ≤ 7 * (X * Real.log (g.t (ℓ + 2))) / Δ ^ 2 := by
          gcongr
          exact hsucc (ℓ + 2) (by omega)
      _ = 7 * X / Δ ^ 2 * Real.log (g.t (ℓ + 2)) := by ring
      _ ≤ Real.log (g.t (ℓ + 2)) * Real.log (g.t (ℓ + 2)) := by gcongr; exact hlog.trans h1
      _ = _ := (sq _).symm
  · rw [hnet ℓ (by omega)]
    exact hlen (ℓ + 1) (by omega)
  · rw [TwoAhead.levelThree_eq_of_mem_batch g hv1 hv2]
    exact le_mul_of_one_le_left (g.logEnd_nonneg _) (le_add_of_nonneg_right (by positivity))

/-- **One bound for all grids** [INC-P014, Corollary `cor:uniform`]:
`TwoAhead.integral_pullCount_le` from the smallest rank `i₀ ≥ 1` with
`log t_{i₀+2} ≥ 7 X / Δ_min²`, for which `t_{i₀+3}` is at most
`t_1^(X³)` or `e^(7X³/Δ_min²)`. -/
theorem uniform_bound {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {X : ℝ} (hX : 1 ≤ X)
    (g : Grid (Fintype.card α)) (hratio : ∀ ℓ, 2 ≤ ℓ → g.ratio ℓ ≤ X)
    (hlen : ∀ ℓ, 2 ≤ ℓ →
      2 * Fintype.card α * ⌈Real.log (g.t (ℓ + 1)) ^ 2⌉₊ ≤ g.t ℓ - g.t (ℓ - 1))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta3 e g) (Environment.bandit ν)) ≤
      Real.log (g.t (ℓ + 2)) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        2 * X ^ (1 / 3 : ℝ) * Real.log (g.t (ℓ + 2)) ^ (2 / 3 : ℝ) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        max ((g.t 1 : ℝ) ^ (X ^ 3)) (Real.exp (7 * X ^ 3 / minGap ν ^ 2)) +
        TwoAhead.instanceRemainder ν a X := by
  have hΔ := (TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩).1
  have hsucc (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log (g.t (ℓ + 1)) ≤ X * Real.log (g.t ℓ) :=
    (g.logEnd_succ_eq hℓ).trans_le
      (mul_le_mul_of_nonneg_right (hratio _ (by omega)) (g.logEnd_nonneg ℓ))
  classical
  have hex : ∃ i, 1 ≤ i ∧ 7 * X / minGap ν ^ 2 ≤ Real.log (g.t (i + 2)) :=
    ((eventually_ge_atTop 1).and ((g.tendsto_logEnd_atTop.comp
      (tendsto_add_atTop_nat 2)).eventually_ge_atTop _)).exists
  obtain ⟨hi₀, hlog⟩ := Nat.find_spec hex
  have hmin := fun m ↦ Nat.find_min hex (m := m)
  set i₀ := Nat.find hex
  have h := TwoAhead.integral_pullCount_le hν ha e (isInput_levelThree g) hX hi₀
    (TwoAhead.levelFits_levelThree (by omega) hΔ hratio hlen hi₀ hlog)
    (g.strictMono.monotone hℓ)
  rw [g.levelThree_t hℓ] at h
  -- the first batches
  have hpos (i : ℕ) (hi : 1 ≤ i) : (0 : ℝ) < g.t i := g.t_pos hi
  have hfirst : (g.t (i₀ + 3) : ℝ) ≤
      max ((g.t 1 : ℝ) ^ (X ^ 3)) (Real.exp (7 * X ^ 3 / minGap ν ^ 2)) := by
    have hX0 : 0 ≤ X := by linarith
    have h3 (i : ℕ) (hi : 1 ≤ i) : Real.log (g.t (i + 2)) ≤ X ^ 2 * Real.log (g.t i) := by
      calc _ ≤ X * (X * Real.log (g.t i)) :=
            (hsucc (i + 1) (by omega)).trans (mul_le_mul_of_nonneg_left (hsucc i hi) hX0)
        _ = _ := by ring
    rcases hi₀.eq_or_lt with h1 | h1
    · refine le_max_of_le_left ?_
      rw [← h1, Real.rpow_def_of_pos (hpos 1 le_rfl), ← Real.log_le_iff_le_exp (hpos _ (by omega))]
      calc Real.log (g.t (1 + 3)) ≤ X * Real.log (g.t (1 + 2)) := hsucc 3 (by omega)
        _ ≤ X * (X ^ 2 * Real.log (g.t 1)) := mul_le_mul_of_nonneg_left (h3 1 le_rfl) hX0
        _ = _ := by ring
    · refine le_max_of_le_right ?_
      rw [← Real.log_le_iff_le_exp (hpos _ (by omega))]
      have h4 : Real.log (g.t (i₀ + 1)) < 7 * X / minGap ν ^ 2 := by
        by_contra! h5
        refine hmin (i₀ - 1) (by omega) ⟨by omega, ?_⟩
        rwa [show i₀ - 1 + 2 = i₀ + 1 by omega]
      calc Real.log (g.t (i₀ + 3)) ≤ X ^ 2 * Real.log (g.t (i₀ + 1)) := h3 (i₀ + 1) (by omega)
        _ ≤ X ^ 2 * (7 * X / minGap ν ^ 2) := by gcongr
        _ = _ := by ring
  exact h.trans (by gcongr)

end Incognita.P014
