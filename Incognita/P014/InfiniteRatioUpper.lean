/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.LowerBound
public import Incognita.P014.HurriedPlans
public import Incognita.P014.ShortBatches

/-! # P014, `cor:infinite`(ii) and (iii): the learners on the grids whose ratios tend to infinity

Proofs of the frozen statements, with exactly their types (up to the names of unused binders):

* `infinite_ratio_upper`: [INC-P014, Corollary `cor:infinite`(ii)], every end is hurried;
* `infinite_ratio_parity`: [INC-P014, Corollary `cor:infinite`(iii)], every other end is hurried.
  The two parities are the two cases `E = {even ranks}` and `E = {odd ranks}` of
  `exists_alternating_learner`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

/-- [INC-P014, proof of Corollary `cor:infinite`, (eq:smalllog)] If
`log log t_{ℓ+2} / log t_ℓ → 0`, then `log t_{ℓ+2}` is smaller than every power of `t_ℓ`. -/
lemma eventually_logEnd_le_rpow_of_tendsto {K : ℕ} {g : Grid K}
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) (p : ℝ) (hp : 0 < p) :
    ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 2) ≤ (g.t ℓ : ℝ) ^ p := by
  filter_upwards [hloglog.eventually_le_const hp, eventually_ge_atTop 1] with ℓ h1 h2
  replace h1 := (div_le_iff₀ (g.logEnd_pos h2)).1 h1
  rw [Real.rpow_def_of_pos (g.t_pos h2), mul_comm]
  exact (Real.log_le_iff_le_exp (g.logEnd_pos (by omega))).1 h1

/-- [INC-P014, Corollary `cor:infinite`(ii)] `Prepare` with every end hurried and a speed at most
`ϑ_ℓ / 4`. That the ratios tend to infinity is not used. -/
@[nolint unusedArguments]
theorem infinite_ratio_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (_hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0))
    {ϑ : ℕ → ℝ} (hϑ : Tendsto ϑ atTop atTop) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ ϑ ℓ * Real.log (g.t (ℓ + 1)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ψ, γ, hplan, hfit, hψ, -, hγ⟩ := exists_plan_of_hurried g hlen Set.univ
    (hϑ.atTop_div_const (show (0 : ℝ) < 4 by norm_num))
  replace hψ (ℓ : ℕ) : ψ ℓ = g.logEnd (ℓ + 1) := hψ ℓ (Set.mem_univ ℓ)
  set e := (Fintype.equivFin α).symm
  refine ⟨prepare e g ψ γ, isBatched_prepare e g ψ γ,
    isConsistentAtBatchEnds_prepare hK e hplan hfit (C := 1) (Eventually.of_forall fun ℓ ↦ ?_)
      (eventually_logEnd_le_rpow_of_tendsto hloglog), fun ν _ hν a ha ↦ ?_⟩
  · rw [hψ, one_mul]
    exact g.logEnd_monotone (Nat.le_succ _)
  have hk := P000.toReal_dInf_pos hν ha
  have h := (dichotomy_upper_prepare hK e g hplan hfit).1 ν hν a ha 2 one_lt_two
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  filter_upwards [h, hγ, hfit.tendsto_speed.eventually_ge_atTop (1 / k), eventually_ge_atTop 1]
    with ℓ h1 h2 h3 h4
  have hL := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  have hγ1 := hplan.one_le_speed ℓ h4
  have hψk : 0 < ψ ℓ / k := div_pos (hplan.horizon_pos ℓ h4) hk
  rw [div_lt_iff₀ (hψk.trans_le (le_max_left _ _))] at h1
  -- the maximum is at most `2 γ_ℓ log t_{ℓ+1}`
  have h5 : max (ψ ℓ / k) (sSup ((fun j ↦ 2 * γ j * Real.log (g.t (j + 1))) ''
      {j | 2 ≤ j ∧ j ≤ ℓ ∧ g.IsHurried ψ (j - 1)})) ≤ 2 * γ ℓ * g.logEnd (ℓ + 1) := by
    refine max_le ?_ (Real.sSup_le ?_ (by positivity))
    · rw [hψ, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hL.le
    · rintro _ ⟨j, ⟨hj2, hjℓ, -⟩, rfl⟩
      have h6 : γ j ≤ γ ℓ :=
        hplan.monotoneOn_speed (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 h4) hjℓ
      have h7 : g.logEnd (j + 1) ≤ g.logEnd (ℓ + 1) := g.logEnd_monotone (by omega)
      have h8 := g.logEnd_nonneg (j + 1)
      change 2 * γ j * g.logEnd (j + 1) ≤ _
      gcongr
  change _ ≤ ϑ ℓ * g.logEnd (ℓ + 1)
  have h6 : 4 * γ ℓ * g.logEnd (ℓ + 1) ≤ ϑ ℓ * g.logEnd (ℓ + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  linarith

/-- [INC-P014, proof of Corollary `cor:infinite`(iii)] The learner that hurries the ends of rank in
`E`, one rank out of two: its counts are of order `log t_{ℓ+1} / 𝒦_a` for `ℓ ∈ E` and
`log t_{ℓ+2} / 𝒦_a` for `ℓ ∉ E`. -/
lemma exists_alternating_learner {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) {E : Set ℕ} (hE : ∀ ℓ, ℓ + 1 ∈ E ↔ ℓ ∉ E) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun ℓ : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)))
          (atTop ⊓ 𝓟 E)
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        Tendsto (fun ℓ : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
          (atTop ⊓ 𝓟 Eᶜ)
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hx := Real.tendsto_sqrt_atTop.comp (hratio.comp (tendsto_add_atTop_nat 2))
  obtain ⟨ψ, γ, hplan, hfit, hψE, hψE', hγ⟩ := exists_plan_of_hurried g hlen E hx
  set e := (Fintype.equivFin α).symm
  have hψle (ℓ : ℕ) : ψ ℓ ≤ g.logEnd (ℓ + 2) := by
    by_cases h : ℓ ∈ E
    · exact (hψE ℓ h).trans_le (g.logEnd_monotone (Nat.le_succ _))
    · exact (hψE' ℓ h).le
  have hcons := isConsistentAtBatchEnds_prepare hK e hplan hfit (C := 1)
    (Eventually.of_forall fun ℓ ↦ (hψle ℓ).trans_eq (one_mul _).symm)
      (eventually_logEnd_le_rpow_of_tendsto hloglog)
  have hb := isBatched_prepare (α := α) e g ψ γ
  refine ⟨prepare e g ψ γ, hb, hcons, fun ν _ hν a ha ↦ ?_⟩
  -- the cost of a hurried end `t_{j-1}` is `o(log t_{j+2})`, and `ψ_j = log t_{j+2}`
  have hup := eventually_count_prepare_div_lt hK e hplan hfit (J := Set.univ) (fun δ hδ ↦ by
    filter_upwards [hγ, hx.eventually_ge_atTop (1 / δ), eventually_ge_atTop 1]
      with j h1 h2 h3 hhur ℓ _ hjℓ
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h3
    have hi : i ∈ E := by
      by_contra hi
      rw [Nat.add_sub_cancel, Grid.IsHurried, hψE' i hi] at hhur
      exact lt_irrefl _ hhur
    have hj : i + 1 ∉ E := fun h ↦ (hE i).1 h hi
    have h4 : ψ (i + 1) ≤ ψ ℓ :=
      hplan.monotoneOn_horizon (Set.mem_Ici.2 h3) (Set.mem_Ici.2 (h3.trans hjℓ)) hjℓ
    refine (mul_le_mul_of_le_sqrt (zero_le_one.trans (g.one_le_ratio (i + 1 + 2)))
      (g.logEnd_nonneg _) hδ h1 h2 ((g.logEnd_succ_eq (by omega)).symm.le.trans_eq
        (hψE' _ hj).symm)).trans (mul_le_mul_of_nonneg_left h4 hδ.le)) ν hν a ha
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  constructor
  · refine tendsto_order.2 ⟨fun c hc ↦
      (P000.one_batch_ahead hK g _ hb hcons ν hν ha c hc).filter_mono inf_le_left,
      fun c hc ↦ eventually_inf_principal.2 ?_⟩
    filter_upwards [hup c hc] with ℓ h1 h2
    have h3 := h1 (Set.mem_univ ℓ)
    rwa [hψE ℓ h2] at h3
  · refine tendsto_order.2 ⟨fun c hc ↦ eventually_inf_principal.2 ?_,
      fun c hc ↦ eventually_inf_principal.2 ?_⟩
    · have hJ : {ℓ | 1 ≤ ℓ ∧ ℓ ∉ E}.Infinite := by
        refine Set.infinite_of_forall_exists_gt fun n ↦ ?_
        by_cases h : n + 1 ∈ E
        · exact ⟨n + 2, ⟨by omega, fun h' ↦ (hE (n + 1)).1 h' h⟩, by omega⟩
        · exact ⟨n + 1, ⟨by omega, h⟩, by omega⟩
      have hlow := dichotomy_lower hK g _ hb hcons ν hν ha hJ (fun ℓ h ↦ h.1)
        ⟨1 / k + 1, ?_⟩ c hc
      · filter_upwards [hlow, eventually_ge_atTop 1] with ℓ h1 h2 h3 using h1 ⟨h2, h3⟩
      · filter_upwards [(tendsto_add_atTop_nat 1).eventually (hup (1 / k + 1) (lt_add_one _))]
          with ℓ h1 h2
        have h3 := h1 (Set.mem_univ _)
        rw [hψE _ ((hE ℓ).2 h2.2), div_lt_iff₀ (g.logEnd_pos (by omega))] at h3
        exact h3.le
    · filter_upwards [hup c hc] with ℓ h1 h2
      have h3 := h1 (Set.mem_univ ℓ)
      rwa [hψE' ℓ h2] at h3

/-- [INC-P014, Corollary `cor:infinite`(iii)] `exists_alternating_learner` for the even and for the
odd ranks. -/
theorem infinite_ratio_parity {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0)) :
    (∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 1))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m + 1)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 3))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal))) ∧
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m + 1)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
        Tendsto (fun m : ℕ ↦ (∫ ω, (pullCount IT.action a (g.t (2 * m)) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (2 * m + 2))) atTop
          (nhds (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  have hlim (i : ℕ) {S : Set ℕ} (hS : ∀ m, 2 * m + i ∈ S) :
      Tendsto (fun m : ℕ ↦ 2 * m + i) atTop (atTop ⊓ 𝓟 S) :=
    tendsto_inf.2 ⟨tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + i by omega) tendsto_id,
      tendsto_principal.2 (Eventually.of_forall hS)⟩
  constructor
  · obtain ⟨alg, h1, h2, h3⟩ := exists_alternating_learner hK g hratio hlen hloglog
      (E := {ℓ | ℓ % 2 = 0}) fun ℓ ↦ by simp only [Set.mem_ofPred_eq]; omega
    exact ⟨alg, h1, h2, fun ν _ hν a ha ↦
      ⟨(h3 ν hν a ha).1.comp (hlim 0 fun m ↦ by simp),
        (h3 ν hν a ha).2.comp (hlim 1 fun m ↦ by simp)⟩⟩
  · obtain ⟨alg, h1, h2, h3⟩ := exists_alternating_learner hK g hratio hlen hloglog
      (E := {ℓ | ℓ % 2 = 1}) fun ℓ ↦ by simp only [Set.mem_ofPred_eq]; omega
    exact ⟨alg, h1, h2, fun ν _ hν a ha ↦
      ⟨(h3 ν hν a ha).1.comp (hlim 1 fun m ↦ by simp),
        (h3 ν hν a ha).2.comp (hlim 0 fun m ↦ by simp)⟩⟩

end Incognita.P014
