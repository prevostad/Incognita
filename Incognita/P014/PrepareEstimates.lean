/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PrepareLeader
public import Incognita.P014.TwoAheadTail

/-! # P014, `lem:prep-counts`: the minimal count of every arm under Prepare

* `Prepare.horizon_le_mul_pullCount`: the pathwise part of [INC-P014, Lemma `lem:prep-counts`].
* `prepare_min_count`: [INC-P014, Lemma `lem:prep-counts`], the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P014

namespace Prepare

/-- [INC-P014, proof of Lemma `lem:prep-counts`] Let `ℓ ≥ k₀` and `V_{ℓ+1} ≥ 2 ψ_{ℓ+1}`. If the
empirical mean of the reference at `t_ℓ` is at most `(1 + ms) / 2`, then every arm has at least
`ψ_{ℓ+1} / κ̄` pulls at `t_{ℓ+1}`. -/
lemma horizon_le_mul_pullCount {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α]
    {P : Prepare.Input} {e : Fin K ≃ α} {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ} (hω : P.Follows e ω)
    (hmono : Monotone P.t) (hY : ∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) (hℓ : P.k₀ ≤ ℓ)
    (hψ : 0 < P.ψ ℓ) (hψ' : 0 < P.ψ (ℓ + 1)) (hV : 2 * P.ψ (ℓ + 1) ≤ P.net K (ℓ + 1)) {ms : ℝ}
    (hms0 : 0 ≤ ms) (hms : ms < 1)
    (hmean : HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ)
      (P.reference e ℓ (IT.hist (P.t ℓ) ω)) ≤ (1 + ms) / 2) (c : α) :
    P.ψ (ℓ + 1) ≤ TwoAhead.kappaBar ms * pullCount IT.action c (P.t (ℓ + 1)) ω := by
  have hκ := half_le_kappaBar hms0 hms
  rcases net_le_or_isRejected hω hℓ hmono c with h | ⟨hrej, -, h⟩
  · calc P.ψ (ℓ + 1) = 1 / 2 * (2 * P.ψ (ℓ + 1)) := by ring
      _ ≤ _ := mul_le_mul hκ (hV.trans (Nat.cast_le.mpr h)) (by linarith) (by linarith)
  have hY' : ∀ i, (IT.hist (P.t ℓ) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hcount : 1 ≤ HY.count (IT.hist (P.t ℓ) ω) (P.t ℓ) c :=
    (one_le_pullCount hω hℓ hmono c).trans_eq
      (HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) le_rfl c).symm
  have hle : P.kinfHat e ℓ (IT.hist (P.t ℓ) ω) c ≤ ENNReal.ofReal (TwoAhead.kappaBar ms) :=
    empKinf_le_ofReal_kappaBar hY' hcount (HY.pseudoMean_nonneg le_rfl hY' _) hmean hms
  have hq0 := ENNReal.toReal_pos (P.kinfHat_pos_of_isRejected e hψ hrej).ne'
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  have hqle := ENNReal.toReal_le_of_le_ofReal (by linarith) hle
  have hw : 0 ≤ P.ψ ℓ ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hψ.le _
  rw [div_le_iff₀ hq0] at h
  calc P.ψ (ℓ + 1) ≤ (1 + P.ψ ℓ ^ (-(1 / 3 : ℝ))) * P.ψ (ℓ + 1) :=
        le_mul_of_one_le_left hψ'.le (by linarith)
    _ ≤ _ := h
    _ ≤ pullCount IT.action c (P.t (ℓ + 1)) ω * TwoAhead.kappaBar ms := by gcongr
    _ = _ := mul_comm _ _

end Prepare

/-- **Every arm has a minimal count** [INC-P014, Lemma `lem:prep-counts`]: from some rank on, by
`Prepare.horizon_le_mul_pullCount`, a small count needs an arm with at least `ψ_{ℓ-1}` pulls whose
empirical mean is wrong by more than `(1 - m⋆) / 2`; the first ranks enter the constant `C`. -/
@[nolint unusedArguments]
theorem prepare_min_count {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (_hsub : ∃ a : α, 0 < gap ν a) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ < ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | ∃ c, ∃ j, ℓ ≤ j ∧ (pullCount IT.action c (g.t j) ω : ℝ) <
              ψ j / TwoAhead.kappaBar (⨆ b, ∫ y, id y ∂(ν b))} ≤
          C * Real.exp (-(c₀ * ψ (ℓ - 1))) := by
  subst hP
  have hm (c : α) : ∫ y, id y ∂(ν c) ≤ ⨆ b, ∫ y, id y ∂(ν b) :=
    le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  have hms0 := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 (Classical.arbitrary α))).1.trans (hm _)
  have hms1 : (⨆ b, ∫ y, id y ∂(ν b)) < 1 := hν.2
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  have hκ := TwoAhead.kappaBar_pos hms0 hms1
  have hmono : Monotone (Prepare.gridInput g ψ γ k₀).t := g.strictMono.monotone
  obtain ⟨E, hE⟩ := eventually_atTop.mp ((Prepare.eventually_mul_le_net Fintype.card_pos hfit
    zero_le_two).and (eventually_ge_atTop k₀))
  have hEk := (hE E le_rfl).2
  set ε := (1 - ms) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set q := 1 - Real.exp (-(2 * ε ^ 2))
  have hq0 : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (by positivity)))
  refine ⟨Fintype.card α * (2 / q) + Real.exp (2 * ε ^ 2 * ψ (E + 1)), 2 * ε ^ 2, by positivity,
    by positivity, fun e alg _ hfol ℓ hℓ ↦ ?_⟩
  set Q := trajMeasure alg (Environment.bandit ν)
  have hψ : 0 < ψ (ℓ - 1) := hplan.horizon_pos _ (by omega)
  rcases Nat.lt_or_ge ℓ (E + 2) with h | h
  · -- the first ranks
    have h1 : ψ (ℓ - 1) ≤ ψ (E + 1) :=
      hplan.monotoneOn_horizon (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ Real.exp (2 * ε ^ 2 * ψ (E + 1)) * Real.exp (-(2 * ε ^ 2 * ψ (ℓ - 1))) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * ε ^ 2 by positivity)
          linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have hP := measure_exists_mem_le_pullCount_abs_sub_gt_le (alg := alg) hν Set.univ hψ hε0
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hP
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono_ae ?_).trans hP)).trans ?_
  · filter_upwards [hfol, ae_feedback_mem_Icc (alg := alg) hν] with ω hω hY ⟨c, j, hj, hcj⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    by_contra hcon
    have hR := (Prepare.reference_succ_spec (e := e) hω (hE i (by omega)).2 hmono).1
    have hψi : ψ (ℓ - 1) ≤ ψ (i + 1) :=
      hplan.monotoneOn_horizon (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hdev := not_lt.mp fun h' ↦ hcon ⟨_, _, Set.mem_univ _,
      (by linarith [(hE (i + 1) (by omega)).1.1] : ψ (ℓ - 1) ≤ _).trans (Nat.cast_le.mpr hR), h'⟩
    refine absurd (Prepare.horizon_le_mul_pullCount hω hmono hY (hE (i + 1) (by omega)).2
      (hψ.trans_le hψi) (hplan.horizon_pos _ (by omega)) (hE (i + 2) (by omega)).1.1 hms0 hms1
      ?_ c) (not_le.mpr ((lt_div_iff₀' hκ).mp hcj))
    exact (sub_le_iff_le_add.mp (abs_le.mp hdev).2).trans
      ((add_le_add le_rfl (hm _)).trans_eq (by rw [hε]; ring))
  · calc _ = Fintype.card α * (2 / q) * Real.exp (-(2 * ε ^ 2 * ψ (ℓ - 1))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.exp_pos _).le

end Incognita.P014
