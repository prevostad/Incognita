/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Types

/-! # P002, lem:source: exponential moment of the source of the optimal arm

Proof of [INC-P002, Lemma (lem:source)] (`source_moment`), following the paper's proof with the
explicit analysis law `q̄'` and the total-variation rate `tvRate` (`κ_{p'}(η / 2)`).

## Implementation notes

The proof mirrors `Incognita.TransferBandits.lintegral_exp_mul_iInf_vecKL_le`, replacing the
infimum over the ball by the explicit law `q̄'` and replacing Pinsker's rate `(η / 2)² / 2` by
`tvRate p' (η / 2)`. Finiteness of `C₁` follows from the Pinsker lower bound
`ofReal_sq_div_two_le_tvRate` and `tsum_add_one_pow_mul_exp_neg_ne_top`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:source`] For `n` i.i.d. draws from `p'` and `η ∈ (0, 1]`, the analysis
law `q̄'` satisfies `d(q̄', p') ≤ η/2`, and `Λ = n KL(p̂', q̄')` has `E e^Λ ≤ C₁ < ∞`.
`S ⊆ [0,1]` and `|S| ≥ 2` are not used. -/
theorem source_moment
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    let p' : S → ℝ := lawVec S P
    let ph : Ω → S → ℝ := fun ω ↦
      empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n
    let qbar : Ω → S → ℝ := fun ω ↦
      if n = 0 then p'
      else if ipm 𝓕 (ph ω) p' ≤ η / 2 then ph ω
      else (1 - η / 2) • p' + (η / 2) • ph ω
    let C₁ : ℝ≥0∞ := 1 + ⨆ m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
      EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) * tvRate p' (η / 2) : ℝ≥0∞) : EReal))
    (∀ᵐ ω ∂μ, ipm 𝓕 (qbar ω) p' ≤ η / 2) ∧
      ∫⁻ ω, EReal.exp (((n : ℝ≥0∞) * vecKL (ph ω) (qbar ω) : ℝ≥0∞) : EReal) ∂μ ≤ C₁ ∧
      C₁ < ∞ := by
  classical
  intro p' ph qbar C₁
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs hP
  -- First, `C₁ < ∞` via the Pinsker bound on `tvRate` and `tsum_add_one_pow_mul_exp_neg_ne_top`.
  have hC₁_lt_top : C₁ < ∞ := by
    set c : ℝ := η / 2 * ((η / 2) ^ 2 / 2)
    have hc : 0 < c := by positivity
    have hsup_le : (⨆ m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
        EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
          tvRate p' (η / 2) : ℝ≥0∞) : EReal))) ≤
        ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * c))) := by
      refine iSup_le fun m ↦ le_trans ?_ (le_tsum _ m)
      gcongr
      have hpin : ENNReal.ofReal (m * c) ≤
          (m : ℝ≥0∞) * ENNReal.ofReal (η / 2) * tvRate p' (η / 2) := by
        rw [show m * c = (m : ℝ) * (η / 2) * ((η / 2) ^ 2 / 2) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg m),
          ENNReal.ofReal_natCast]
        gcongr
        exact ofReal_sq_div_two_le_tvRate hp' (by positivity)
      calc EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
              tvRate p' (η / 2) : ℝ≥0∞) : EReal))
          ≤ EReal.exp (-((ENNReal.ofReal (m * c) : ℝ≥0∞) : EReal)) :=
            EReal.exp_monotone (EReal.neg_le_neg_iff.2
              (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpin))
        _ = ENNReal.ofReal (Real.exp (-(m * c))) := by
            rw [ereal_exp_neg_coe_ennreal_eq ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (by positivity)]
    exact (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
      hsup_le.trans_lt (tsum_add_one_pow_mul_exp_neg_ne_top S.card hc).lt_top⟩)
  -- Almost sure distance bound `d(q̄', p') ≤ η / 2`.
  have hdist : ∀ᵐ ω ∂μ, ipm 𝓕 (qbar ω) p' ≤ η / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .of_forall fun _ ↦ by simp only [qbar, ↓reduceIte, ipm_self]; positivity
    · filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
      have hr : ph ω ∈ probVecs S :=
        empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
      simp only [qbar, hn.ne', ↓reduceIte]
      split_ifs with hnear
      · exact hnear
      · have he : (1 - η / 2) • p' + (η / 2) • ph ω =
            (1 - (1 - η / 2)) • ph ω + (1 - η / 2) • p' := by
          rw [sub_sub_cancel, add_comm]
        have hp1 : p' = (1 - (1 - η / 2)) • p' + (1 - η / 2) • p' := by
          rw [← add_smul, sub_add_cancel, one_smul]
        rw [he]
        conv_lhs => arg 3; rw [hp1]
        rw [ipm_mix_eq h𝓕 (ph ω) p' p' (by linarith), sub_sub_cancel]
        calc (η / 2) * ipm 𝓕 (ph ω) p' ≤ (η / 2) * 1 :=
              mul_le_mul_of_nonneg_left (ipm_le_one h𝓕 hr hp') (by positivity)
          _ = η / 2 := mul_one _
  refine ⟨hdist, ?_, hC₁_lt_top⟩
  -- Exponential moment bound.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, EReal.coe_ennreal_zero, EReal.exp_zero,
      lintegral_const, measure_univ, mul_one]
    exact le_self_add
  set cnt : Ω → S → ℕ := fun ω y ↦ ∑ j ∈ range n, if X j ω = (y : ℝ) then 1 else 0
  have hcntm : Measurable cnt := measurable_pi_iff.2 fun y ↦ Finset.measurable_sum _ fun j _ ↦
    Measurable.ite ((hX j) (measurableSet_singleton _)) measurable_const measurable_const
  set rc : (S → Fin (n + 1)) → S → ℝ := fun c ↦ empVec (fun y ↦ (c y : ℕ)) n
  set w : (S → Fin (n + 1)) → ℝ≥0∞ := fun c ↦ if rc c ∈ probVecs S ∧ η / 2 < ipm 𝓕 (rc c) p' then
    EReal.exp (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) * vecKL (rc c) p' : ℝ≥0∞) : EReal) else 0
  set E : (S → Fin (n + 1)) → Set Ω := fun c ↦ {ω | empVec (cnt ω) n = rc c}
  have hEm (c : S → Fin (n + 1)) : MeasurableSet (E c) :=
    (Set.to_countable {c' : S → ℕ | empVec c' n = rc c}).measurableSet.preimage hcntm
  -- Pointwise a.e. bound: `e^Λ ≤ 1 + ∑ c, 𝟙_{E c} w c`.
  have hpt : ∀ᵐ ω ∂μ, EReal.exp (((n : ℝ≥0∞) * vecKL (ph ω) (qbar ω) : ℝ≥0∞) : EReal) ≤
      1 + ∑ c, (E c).indicator (fun _ ↦ w c) ω := by
    filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
    have hr : ph ω ∈ probVecs S := empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
    have hcle (y : S) : cnt ω y < n + 1 := by
      refine Nat.lt_succ_of_le ((sum_le_sum fun j _ ↦ ?_).trans
        (by simp : ∑ _j ∈ range n, (1 : ℕ) ≤ n))
      split_ifs <;> simp
    set c : S → Fin (n + 1) := fun y ↦ ⟨cnt ω y, hcle y⟩
    have hc : rc c = ph ω := rfl
    refine le_trans ?_ (add_le_add le_rfl (single_le_sum
      (f := fun c ↦ (E c).indicator (fun _ ↦ w c) ω) (fun _ _ ↦ bot_le) (mem_univ c)))
    rw [Set.indicator_of_mem (show ω ∈ E c from hc.symm)]
    simp only [qbar, hn.ne', ↓reduceIte]
    split_ifs with hnear
    · rw [vecKL_self, mul_zero, EReal.coe_ennreal_zero, EReal.exp_zero]
      exact le_self_add
    · have hwc : w c = EReal.exp (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) *
          vecKL (ph ω) p' : ℝ≥0∞) : EReal) := by
        simp only [w, hc, hr, not_le.1 hnear, and_self, ↓reduceIte]
      rw [hwc]
      refine le_trans ?_ le_add_self
      have hmix := vecKL_mix_le_mul (ph ω) p' (by positivity : 0 ≤ η / 2) (by linarith)
      have hmul : (n : ℝ≥0∞) * vecKL (ph ω) ((1 - η / 2) • p' + (η / 2) • ph ω) ≤
          (n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) * vecKL (ph ω) p' := by
        rw [mul_assoc]; gcongr
      exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 hmul)
  -- Each type contributes at most `exp (-n (η / 2) κ_{p'}(η / 2))`.
  have hterm (c : S → Fin (n + 1)) : w c * μ (E c) ≤
      EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) * tvRate p' (η / 2) : ℝ≥0∞) : EReal)) := by
    by_cases hcf : rc c ∈ probVecs S ∧ η / 2 < ipm 𝓕 (rc c) p'
    swap
    · simp [w, hcf]
    have hwc : w c = EReal.exp (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) *
        vecKL (rc c) p' : ℝ≥0∞) : EReal) := by
      simp only [w, hcf, and_self, ↓reduceIte]
    rw [hwc]
    have hμ := measure_empVec_eq_le_ereal_exp hP hX hlaw hind n hcf.1
    rcases eq_or_ne (vecKL (rc c) p') ∞ with htop | hfin
    · have hμ0 : μ (E c) = 0 := by
        refine le_antisymm (hμ.trans_eq ?_) bot_le
        rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.2 hn.ne'), EReal.coe_ennreal_top,
          EReal.neg_top, EReal.exp_bot]
      rw [hμ0, mul_zero]
      exact bot_le
    · have hrate : tvRate p' (η / 2) ≤ vecKL (rc c) p' := by
        refine biInf_le (fun r ↦ vecKL r p') ⟨hcf.1, ?_⟩
        rw [← ipm_tvClass (by rw [hcf.1.2, hp'.2])]
        exact hcf.2.le.trans (ipm_mono (fun f hf ↦ h𝓕.2 f hf) h𝓕.1 (fun _ hf ↦ hf) _ _)
      set k := (vecKL (rc c) p').toReal
      have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
      have h1 : EReal.exp (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) *
          vecKL (rc c) p' : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp (n * (1 - η / 2) * k)) := by
        have hfin1 : (n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) * vecKL (rc c) p' ≠ ∞ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
            hfin
        have heq : (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) * vecKL (rc c) p' : ℝ≥0∞) : EReal) =
            ((n * (1 - η / 2) * k : ℝ) : EReal) := by
          rw [← ENNReal.ofReal_toReal hfin1, EReal.coe_ennreal_ofReal,
            max_eq_left ENNReal.toReal_nonneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)]
        rw [heq, EReal.exp_coe]
      have h2 : EReal.exp (-(((n : ℝ≥0∞) * vecKL (rc c) p' : ℝ≥0∞) : EReal)) =
          ENNReal.ofReal (Real.exp (-(n * k))) := by
        rw [ereal_exp_neg_coe_ennreal_eq (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin),
          ENNReal.toReal_mul, ENNReal.toReal_natCast]
      have h3 : ENNReal.ofReal (Real.exp (-(n * (η / 2) * k))) =
          EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
            vecKL (rc c) p' : ℝ≥0∞) : EReal)) := by
        have hfin2 : (n : ℝ≥0∞) * ENNReal.ofReal (η / 2) * vecKL (rc c) p' ≠ ∞ :=
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
            hfin
        rw [ereal_exp_neg_coe_ennreal_eq hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
      calc EReal.exp (((n : ℝ≥0∞) * ENNReal.ofReal (1 - η / 2) *
              vecKL (rc c) p' : ℝ≥0∞) : EReal) * μ (E c)
          ≤ ENNReal.ofReal (Real.exp (n * (1 - η / 2) * k)) *
              ENNReal.ofReal (Real.exp (-(n * k))) := by
            rw [h1, ← h2]; gcongr
        _ = ENNReal.ofReal (Real.exp (-(n * (η / 2) * k))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            ring_nf
        _ = EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
              vecKL (rc c) p' : ℝ≥0∞) : EReal)) := h3
        _ ≤ EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
              tvRate p' (η / 2) : ℝ≥0∞) : EReal)) :=
            EReal.exp_monotone (EReal.neg_le_neg_iff.2
              (EReal.coe_ennreal_le_coe_ennreal_iff.2 (by gcongr)))
  calc ∫⁻ ω, EReal.exp (((n : ℝ≥0∞) * vecKL (ph ω) (qbar ω) : ℝ≥0∞) : EReal) ∂μ
      ≤ ∫⁻ ω, (1 + ∑ c, (E c).indicator (fun _ ↦ w c) ω) ∂μ := lintegral_mono_ae hpt
    _ = 1 + ∑ c, w c * μ (E c) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_finsetSum _ fun c _ ↦ measurable_const.indicator (hEm c)]
        simp only [lintegral_indicator_const (hEm _)]
    _ ≤ 1 + ∑ _c : S → Fin (n + 1),
          EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
            tvRate p' (η / 2) : ℝ≥0∞) : EReal)) := by
        gcongr with c
        exact hterm c
    _ = 1 + ((n : ℝ≥0∞) + 1) ^ S.card *
          EReal.exp (-(((n : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
            tvRate p' (η / 2) : ℝ≥0∞) : EReal)) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          nsmul_eq_mul]
        push_cast
        rfl
    _ ≤ C₁ := add_le_add le_rfl (le_iSup (f := fun m : ℕ ↦ ((m : ℝ≥0∞) + 1) ^ S.card *
        EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
          tvRate p' (η / 2) : ℝ≥0∞) : EReal))) n)

end Incognita.P002
