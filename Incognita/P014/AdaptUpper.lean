/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.InformedFit
public import Incognita.P014.LiminfAttained

/-! # P014, `thm:adapt`(iii): a learner that plans for the ratio `X₀`

* `Prepare.arm_eq_of_played_eq`, `Prepare.arm_eq_of_eq`: what the rules of `Prepare` read of their
  inputs in batch `ℓ + 1`;
* `infoModel_prepare_mul`: `Prepare` with the plan `ψ_ℓ = X₀ log t_{ℓ+1}` and the full speed is in
  `𝓜_2`;
* `adapt_upper`: the frozen statement of [INC-P014, Theorem `thm:adapt`(iii)]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

section Information

variable {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α]

/-- What the rules of `Prepare` read in batch `ℓ + 1`, besides the played arm: the ends `t_ℓ` and
`t_{ℓ+1}`, the numbers `ψ_ℓ` and `ψ_{ℓ+1}`, the nets of ranks `ℓ` and `ℓ + 1`, whether `t_ℓ` is
hurried and, only in this case, the small net of rank `ℓ + 1`. -/
lemma Prepare.arm_eq_of_played_eq {P P' : Prepare.Input} (e : Fin K ≃ α) {ℓ n : ℕ}
    (ht : P.t ℓ = P'.t ℓ) (ht1 : P.t (ℓ + 1) = P'.t (ℓ + 1)) (hψ : P.ψ ℓ = P'.ψ ℓ)
    (hψ1 : P.ψ (ℓ + 1) = P'.ψ (ℓ + 1)) (hV : P.net K ℓ = P'.net K ℓ)
    (hV1 : P.net K (ℓ + 1) = P'.net K (ℓ + 1)) (hh : ℓ ∈ P.hurried ↔ ℓ ∈ P'.hurried)
    (hW : ℓ ∈ P.hurried → P.hurriedNet K (ℓ + 1) = P'.hurriedNet K (ℓ + 1))
    {h : Hist Unit α ℝ n} (h2 : P.played e ℓ h = P'.played e ℓ h) :
    P.arm e ℓ h = P'.arm e ℓ h := by
  classical
  have h1 : P.reference e ℓ h = P'.reference e ℓ h := by
    rw [Prepare.Input.reference, Prepare.Input.reference, ht, hV]
  have h3 : P.kinfHat e ℓ h = P'.kinfHat e ℓ h := by
    funext c
    rw [Prepare.Input.kinfHat, Prepare.Input.kinfHat, h1, ht]
  have h4 : P.missing e ℓ h = P'.missing e ℓ h := by
    funext c
    have h7 : (if ℓ ∈ P.hurried then P.hurriedNet K (ℓ + 1) else 0) =
        if ℓ ∈ P'.hurried then P'.hurriedNet K (ℓ + 1) else 0 := by
      by_cases h8 : ℓ ∈ P.hurried
      · rw [ite_eq_left h8, ite_eq_left (hh.1 h8), hW h8]
      · rw [ite_eq_right h8, ite_eq_right (mt hh.2 h8)]
    have h6 : P.request e ℓ h c = P'.request e ℓ h c :=
      if_congr (by rw [Prepare.Input.IsRejected, Prepare.Input.IsRejected, h1, h3, ht, hψ])
        (by rw [hV1, hψ, hψ1, h3, h7]) hV1
    rw [Prepare.Input.missing, Prepare.Input.missing, h2, h6, ht]
  have h5 : P.IsTurn e ℓ h = P'.IsTurn e ℓ h := by
    funext c
    rw [Prepare.Input.IsTurn, Prepare.Input.IsTurn, h4, ht, ht1]
  rw [Prepare.Input.arm, Prepare.Input.arm, h2, h5]

/-- **What the rules of `Prepare` read** [INC-P014, proof of Theorem `thm:adapt`, Step 4]: in batch
`ℓ + 1`, the ends `t_ℓ` and `t_{ℓ+1}`, the numbers `ψ_ℓ` and `ψ_{ℓ+1}`, the nets of ranks `ℓ` and
`ℓ + 1`, and whether `t_{ℓ-1}` and `t_ℓ` are hurried. -/
lemma Prepare.arm_eq_of_eq {P P' : Prepare.Input} (e : Fin K ≃ α) {ℓ n : ℕ}
    (ht : P.t ℓ = P'.t ℓ) (ht1 : P.t (ℓ + 1) = P'.t (ℓ + 1)) (hψ : P.ψ ℓ = P'.ψ ℓ)
    (hψ1 : P.ψ (ℓ + 1) = P'.ψ (ℓ + 1)) (hV : P.net K ℓ = P'.net K ℓ)
    (hV1 : P.net K (ℓ + 1) = P'.net K (ℓ + 1))
    (hW : P.hurriedNet K (ℓ + 1) = P'.hurriedNet K (ℓ + 1))
    (hh : ℓ ∈ P.hurried ↔ ℓ ∈ P'.hurried) (hh' : ℓ - 1 ∈ P.hurried ↔ ℓ - 1 ∈ P'.hurried)
    (hk : P.k₀ = P'.k₀) (h : Hist Unit α ℝ n) : P.arm e ℓ h = P'.arm e ℓ h := by
  classical
  refine Prepare.arm_eq_of_played_eq e ht ht1 hψ hψ1 hV hV1 hh (fun _ ↦ hW) ?_
  rw [Prepare.Input.played, Prepare.Input.played, Prepare.Input.reference,
    Prepare.Input.reference, ht, hV]
  exact if_congr (by rw [hh', hk]) rfl rfl

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P014, proof of Theorem `thm:adapt`, Step 4] `Prepare` with the plan `ψ_ℓ = X₀ log t_{ℓ+1}`
and the full speed is in `𝓜_2`: in batch `ℓ + 1` its rules read functions of `t_1, …, t_{ℓ+2}`. -/
lemma infoModel_prepare_mul (e : Fin K ≃ α) (X₀ : ℝ) :
    InfoModel (2 : ℕ∞) fun g ↦ prepare e g (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) g.fullSpeed := by
  refine ⟨fun g ↦ isBatched_prepare e g _ _, fun g g' ℓ n hb hb' h ↦ ?_⟩
  have ht (j : ℕ) (hj : j ≤ ℓ + 2) : g.t j = g'.t j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact h j hj0 (by exact_mod_cast hj)
  have hL (j : ℕ) (hj : j ≤ ℓ + 2) : g.logEnd j = g'.logEnd j := Grid.logEnd_eq_of_t_eq ht hj
  have hγ (j : ℕ) (hj : j ≤ ℓ + 1) : g.fullSpeed j = g'.fullSpeed j :=
    congrArg (1 + ·) (hL (max (j - 2) 1) (by omega))
  have hh (j : ℕ) (hj : j ≤ ℓ) : g.IsHurried (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) j ↔
      g'.IsHurried (fun ℓ ↦ X₀ * g'.logEnd (ℓ + 1)) j := by
    change X₀ * g.logEnd (j + 1) < g.logEnd (j + 2) ↔ X₀ * g'.logEnd (j + 1) < g'.logEnd (j + 2)
    rw [hL (j + 1) (by omega), hL (j + 2) (by omega)]
  have hV (j : ℕ) (hj : j ≤ ℓ + 1) :
      (Prepare.gridInput g (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) g.fullSpeed 1).net K j =
        (Prepare.gridInput g' (fun ℓ ↦ X₀ * g'.logEnd (ℓ + 1)) g'.fullSpeed 1).net K j := by
    simp only [Prepare.Input.net, Prepare.gridInput, hγ j hj, hL (j + 1) (by omega),
      ht j (by omega), ht (j - 1) (by omega)]
  have hnext : Prepare.next e g (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) g.fullSpeed n =
      Prepare.next e g' (fun ℓ ↦ X₀ * g'.logEnd (ℓ + 1)) g'.fullSpeed n := by
    funext h
    rw [Prepare.next, Prepare.next, hb, hb', ht 1 (by omega), Nat.add_sub_cancel]
    refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ Prepare.arm_eq_of_eq e (ht ℓ (by omega))
      (ht (ℓ + 1) (by omega)) (congrArg (X₀ * ·) (hL (ℓ + 1) (by omega)))
      (congrArg (X₀ * ·) (hL (ℓ + 2) le_rfl)) (hV ℓ (by omega)) (hV (ℓ + 1) le_rfl) ?_
      (hh ℓ le_rfl) (hh (ℓ - 1) (by omega)) rfl h
    have h1 : Real.log (g.t (ℓ + 1 + 1)) = Real.log (g'.t (ℓ + 1 + 1)) := hL (ℓ + 2) le_rfl
    rw [Prepare.Input.hurriedNet, Prepare.Input.hurriedNet, hV (ℓ + 1) le_rfl]
    simp only [Prepare.gridInput, hγ (ℓ + 1) le_rfl, h1]
  ext x : 1
  simp only [prepare, Algorithm.deterministic, Kernel.deterministic_apply, hnext]

end Information

/-- [INC-P014, Theorem `thm:adapt`(iii)] `Prepare` with the plan `ψ_ℓ = X₀ log t_{ℓ+1}` and the full
speed. On a grid of `𝒢_{X'}` with `X' < X₀`, only finitely many ends are hurried, so that the counts
are at most `(X₀ + o(1)) log t_{ℓ+1} / 𝒦_c`. -/
theorem adapt_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X₀ : ℝ} (hX₀ : 1 < X₀) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (2 : ℕ∞) π ∧
      (∀ X' : ℝ, 1 ≤ X' → ∀ g ∈ gridClass (Fintype.card α) X',
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ X' : ℝ, 1 ≤ X' → X' < X₀ →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ c : α, 0 < gap ν c →
          priceFactor π ν c X' ≤ ENNReal.ofReal X₀ := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set e := (Fintype.equivFin α).symm
  have hX : 0 < X₀ := by linarith
  have hplan (g : Grid (Fintype.card α)) :
      IsPlan (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) g.fullSpeed :=
    ⟨fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.add_le_add_right h 1)) hX.le,
      g.monotone_fullSpeed.monotoneOn _, fun ℓ _ ↦ mul_pos hX (g.logEnd_pos (by omega)),
      fun ℓ _ ↦ g.one_le_fullSpeed ℓ⟩
  have hfit {X' : ℝ} {g : Grid (Fintype.card α)} (hg : g ∈ gridClass (Fintype.card α) X') :
      g.PlanFits (fun ℓ ↦ X₀ * g.logEnd (ℓ + 1)) g.fullSpeed 1 := by
    refine ⟨fun ℓ _ ↦ le_mul_of_one_le_left (g.logEnd_nonneg _) hX₀.le, fun _ _ ↦ le_rfl,
      tendsto_length_div_of_le (C := X₀ * (X' + 1)) hg.2 (hplan g).horizon_pos ?_,
      g.tendsto_fullSpeed⟩
    filter_upwards [TwoAhead.eventually_logEnd_succ_le_mul
      (eventually_ratio_le_of_mem_gridClass hg (lt_add_one X'))] with ℓ hℓ
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hℓ hX.le
  refine ⟨_, infoModel_prepare_mul e X₀, fun X' _ g hg ↦ ?_, fun X' _ hX' ν _ hν c hc ↦
    iSup₂_le fun g hg ↦ ?_⟩
  · exact isConsistentAtBatchEnds_prepare hK e (hplan g) (hfit hg) (C := X₀)
      (Eventually.of_forall fun ℓ ↦ mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.le_succ _))
        hX.le) (eventually_logEnd_le_rpow_of_ratio_le
          (eventually_ratio_le_of_mem_gridClass hg (lt_add_one X')))
  -- eventually no end is hurried
  have hcalm := TwoAhead.eventually_logEnd_succ_le_mul (eventually_ratio_le_of_mem_gridClass hg hX')
  have hup := eventually_count_prepare_div_lt hK e (hplan g) (hfit hg) (J := Set.univ)
    (fun δ _ ↦ by
      filter_upwards [(tendsto_sub_atTop_nat 1).eventually
        ((tendsto_add_atTop_nat 1).eventually hcalm)] with j hj hhur
      exact absurd hhur (not_lt.2 hj)) ν hν c hc
  have hk := P000.toReal_dInf_pos hν hc
  set k := (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  obtain ⟨q, -, hq, hqy⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hq' : X₀ < q := (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1
  have h1 : 1 / k < q / X₀ / k := div_lt_div_of_pos_right ((one_lt_div hX).2 hq') hk
  refine (limsup_le_of_le ?_ ((hup _ h1).mono fun ℓ h2 ↦ ENNReal.ofReal_le_ofReal ?_)).trans hqy.le
  · isBoundedDefault
  have hL := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  have h3 := (div_lt_iff₀ (mul_pos hX hL)).1 (h2 (Set.mem_univ ℓ))
  refine (div_le_iff₀ (g.logEnd_pos (by omega))).2 ?_
  calc _ ≤ k * (q / X₀ / k * (X₀ * g.logEnd (ℓ + 1))) := mul_le_mul_of_nonneg_left h3.le hk.le
    _ = q * g.logEnd (ℓ + 1) := by field_simp
    _ ≤ q * g.logEnd (ℓ + 2) :=
      mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.le_succ _)) (hX.trans hq').le

end Incognita.P014
