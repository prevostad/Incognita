/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.ConvergentRatios
public import Incognita.P014.Membership
public import Incognita.P014.PriceRegret

/-! # P014, `thm:price`(ii) and (iii), equality: the price is attained

Proofs of the frozen statements, with exactly their types:

* `Incognita.P014.price_attained` [INC-P014, Theorem `thm:price`(ii)];
* `Incognita.P014.price_regret_attained` [INC-P014, Theorem `thm:price`(iii), equality].

By `worstFactor_eq_of_count`, a learner of `𝓜_k` whose counts are at most
`(p_k / 𝒦_a + o(1)) log t_{ℓ+2}` on the grids of `𝒢_X` attains the lower bound. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

section Aux

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P014, proof of Theorem `thm:price`(ii)-(iii)] If the counts of a learner of `𝓜_k` satisfy
`limsup_ℓ E[N_a(t_ℓ)] / log t_{ℓ+2} ≤ p_k / 𝒦_a` on the grids of `𝒢_X`, it is consistent on them and
the factor of every weighted count is `p_k`. -/
lemma worstFactor_eq_of_count (hK : 2 ≤ Fintype.card α) {X p : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (hp : (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) = p)
    {π : Grid (Fintype.card α) → Algorithm Unit α ℝ} (hπ : InfoModel (k : ℕ∞) π)
    (h : ∀ g ∈ gridClass (Fintype.card α) X, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
      ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ q > p / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) < q) :
    (∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ w : α → ℝ, (∀ c, 0 ≤ w c) →
        (∀ c, 0 < w c → 0 < gap ν c) → ∑ c, w c /
          (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal = 1 →
        worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
          (∑ c, w c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) =
          ENNReal.ofReal p := by
  have hc : ∀ g ∈ gridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α) := fun g hg ↦ by
    refine isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦ ?_
    obtain ⟨q, hq0⟩ := exists_gt
      (max (p / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) 0)
    have hr := eventually_logEnd_succ_le hg
    refine Asymptotics.IsBigO.of_bound (q * ((X + 1) * (X + 1))) ?_
    filter_upwards [h g hg ν hν a ha q ((le_max_left _ _).trans_lt hq0), hr,
      (tendsto_add_atTop_nat 1).eventually hr] with ℓ h1 h2 h3
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Real.log (g.t ℓ) from g.logEnd_nonneg ℓ), mul_assoc, mul_assoc]
    exact ((div_lt_iff₀ (g.logEnd_pos (by omega))).1 h1).le.trans (mul_le_mul_of_nonneg_left
      (h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) ((le_max_right _ _).trans hq0.le))
  refine ⟨hc, fun ν _ hν w hw0 hw hw1 ↦ le_antisymm (iSup₂_le fun g hg ↦ ?_)
    (hp ▸ ofReal_le_worstFactor hK hX k π hπ hc ν hν hw0 hw hw1)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  obtain ⟨q, -, hq, hqy⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have h1 := eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hcw : 0 < w c ↦
    h g hg ν hν c (hw c hcw) _ (div_lt_div_of_pos_right (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1
      (P000.toReal_dInf_pos hν (hw c hcw)))
  refine (limsup_le_of_le ?_ (h1.mono fun ℓ h2 ↦ ENNReal.ofReal_le_ofReal ?_)).trans hqy.le
  · isBoundedDefault
  have hL := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  have h3 := mul_le_sum_of_forall_lt (b := -q) (L := g.logEnd (ℓ + 2)) hw0 hw1 (v := fun c ↦
    -∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν)))
      fun c hcw ↦ by
        rw [neg_div, neg_mul, neg_lt_neg_iff]
        exact (div_lt_iff₀ hL).1 (h2 c hcw)
  simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, neg_le_neg_iff] at h3
  exact (div_le_iff₀ hL).2 h3

variable [Nonempty α] (e : Fin (Fintype.card α) ≃ α) {X : ℝ}

/-- [INC-P014, proofs of Theorems `thm:price`(ii) and `thm:units`] The counts of `TA₀^X` at every
round, on a grid with `limsup_ℓ x_ℓ ≤ X`: the factors `X` are constant, and
`log s_{k+2} ≤ (X² + o(1)) log s_k`. -/
lemma eventually_integral_pullCount_ta0_div_lt (hX : 1 ≤ X) {g : Grid (Fintype.card α)}
    (hg : ∀ X' > X, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X') (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) (a : α) (ha : 0 < gap ν a) :
    ∀ q > X ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in atTop, (∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (ta0 e X g) (Environment.bandit ν))) / Real.log t < q := by
  intro q hq
  have hK := pos_of_equiv e
  have hlim : ∀ c < (1 : ℝ), ∀ᶠ k in atTop, c < X ^ 2 * Real.log (g.factorSeq (fun _ _ ↦ X) k) /
      Real.log (g.factorSeq (fun _ _ ↦ X) (k + 2)) := by
    intro c hc
    have hcont : Tendsto (fun b : ℝ ↦ max c 0 * b ^ 2) (nhdsWithin X (Set.Ioi X))
        (nhds (max c 0 * X ^ 2)) := (by fun_prop : Continuous _).continuousWithinAt
    obtain ⟨b, hb, hXb : X < b⟩ := ((hcont.eventually_lt_const (mul_lt_of_lt_one_left
      (by positivity) (max_lt hc one_pos))).and self_mem_nhdsWithin).exists
    obtain ⟨X', hX1, hX2⟩ := exists_between hXb
    have h1 := eventually_log_factorSeq_succ_le (g := g) (y := fun _ _ ↦ X) hK hX
      (fun _ _ ↦ hX) (fun _ _ ↦ le_rfl) (hg X' hX1) hX2
    filter_upwards [h1, (tendsto_add_atTop_nat 1).eventually h1, eventually_ge_atTop 1]
      with k h2 h3 h4
    have hs := (g.factorThin (fun _ _ ↦ X) hK).logEnd_pos h4
    have hs' := (g.factorThin (fun _ _ ↦ X) hK).logEnd_pos (ℓ := k + 2) (by omega)
    refine (lt_div_iff₀ hs').2 ?_
    calc c * Real.log (g.factorSeq (fun _ _ ↦ X) (k + 2))
        ≤ max c 0 * (b * (b * Real.log (g.factorSeq (fun _ _ ↦ X) k))) :=
          mul_le_mul (le_max_left _ _) (h3.trans (mul_le_mul_of_nonneg_left h2 (by linarith)))
            hs'.le (le_max_right _ _)
      _ = max c 0 * b ^ 2 * Real.log (g.factorSeq (fun _ _ ↦ X) k) := by ring
      _ < _ := mul_lt_mul_of_pos_right hb hs
  exact eventually_integral_pullCount_taThinned_div_lt e (g := g) (y := fun _ _ ↦ X)
    (fun _ _ ↦ hX) (fun _ _ ↦ le_rfl) ⟨X + 1, hg _ (lt_add_one X)⟩ hlim
      (Eventually.of_forall fun _ ↦ le_rfl) hν ha q hq

/-- [INC-P014, proof of Theorem `thm:price`(ii)] The counts of `TA₀^X` on a grid of `𝒢_X`:
`log t_ℓ ≤ log t_{ℓ+2}`. -/
lemma eventually_count_ta0_lt (hX : 1 ≤ X) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) (a : α) (ha : 0 < gap ν a) :
    ∀ q > X ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta0 e X g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) < q := by
  intro q hq
  filter_upwards [g.strictMono.tendsto_atTop.eventually (eventually_integral_pullCount_ta0_div_lt e
    hX (fun _ h ↦ eventually_ratio_le_of_mem_gridClass hg h) ν hν a ha q hq),
    eventually_ge_atTop 1] with ℓ h1 h2
  exact (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (g.logEnd_pos h2) (g.logEnd_monotone (Nat.le_add_right ℓ 2))).trans_lt h1

/-- [INC-P014, proof of Theorem `thm:price`(ii)] The counts of `TA₂^X` on a grid of `𝒢_X`:
`lem:asym` with the level `X log t_{ℓ+1} ≤ X log t_{ℓ+2}`. -/
lemma eventually_count_ta2_lt (hX : 1 ≤ X) {g : Grid (Fintype.card α)}
    (hg : g ∈ gridClass (Fintype.card α) X) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ unitBandits α) (a : α) (ha : 0 < gap ν a) :
    ∀ q > X / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta2 e X g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) < q := by
  intro q hq
  have hX0 : 0 < X := by linarith
  obtain ⟨hΔ, hΔ1⟩ := TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩
  obtain ⟨i₀, hi₀, hfit⟩ := TwoAhead.exists_levelFits_levelTwo Fintype.card_pos hΔ hΔ1 hX hg
  filter_upwards [g.strictMono.tendsto_atTop.eventually
    (TwoAhead.eventually_integral_pullCount_div_lt hν ha e (isInput_levelTwo g hX)
      (by linarith) hi₀ hfit (q / X) (by rwa [gt_iff_lt, lt_div_iff₀ hX0, one_div_mul_eq_div])),
    eventually_ge_atTop 1] with ℓ h1 h2
  rw [g.levelTwo_t X h2, ← div_div, div_right_comm, div_lt_div_iff_of_pos_right hX0] at h1
  exact (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (g.logEnd_pos (by omega)) (g.logEnd_monotone (Nat.le_succ (ℓ + 1)))).trans_lt h1

end Aux

/-- [INC-P014, Theorem `thm:price`(ii)] -/
theorem price_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X) :
    ((∀ k : ℕ, k ≤ 1 → InfoModel (k : ℕ∞) (ta0 e X)) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta0 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta0 e X) ν a X = ENNReal.ofReal (X ^ 2)) ∧
    (InfoModel (2 : ℕ∞) (ta2 e X) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta2 e X g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta2 e X) ν a X = ENNReal.ofReal X) ∧
    ((∀ k : ℕ, 3 ≤ k → InfoModel (k : ℕ∞) (ta3 e)) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta3 e) ν a X = 1) := by
  have h0 := worstFactor_eq_of_count (p := X ^ 2) hK hX 0 (by simp)
    (infoModel_taThinned (fun _ _ ↦ X) e) fun g hg ν _ ↦ eventually_count_ta0_lt e hX hg ν
  have h2 := worstFactor_eq_of_count (p := X) hK hX 2 (by simp) (infoModel_ta2 e X)
    fun g hg ν _ ↦ eventually_count_ta2_lt e hX hg ν
  have h3 := worstFactor_eq_of_count (p := 1) hK hX 3 (by simp) (infoModel_ta3 e)
    fun g hg ν _ hν a ha ↦ eventually_integral_pullCount_ta3_div_lt e
      ⟨X + 1, eventually_ratio_le_of_mem_gridClass hg (lt_add_one X)⟩ hg.2 hν ha
  refine ⟨⟨fun k _ ↦ (infoModel_taThinned (fun _ _ ↦ X) e).mono zero_le, h0.1,
    fun ν _ hν a ha ↦ ?_⟩, ⟨infoModel_ta2 e X, h2.1, fun ν _ hν a ha ↦ ?_⟩,
    ⟨fun k hk ↦ (infoModel_ta3 e).mono (by exact_mod_cast hk), h3.1, fun ν _ hν a ha ↦ ?_⟩⟩
  all_goals
    obtain ⟨w0, w1, w2⟩ := single_weight_spec hν ha rfl
    rw [priceFactor_eq_worstFactor]
  · exact h0.2 ν hν _ w0 w1 w2
  · exact h2.2 ν hν _ w0 w1 w2
  · exact (h3.2 ν hν _ w0 w1 w2).trans ENNReal.ofReal_one

/-- [INC-P014, Theorem `thm:price`(iii), equality] -/
theorem price_regret_attained {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {X : ℝ} (hX : 1 ≤ X)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a) :
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta0 e X g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      ENNReal.ofReal (X ^ 2) ∧
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta2 e X g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      ENNReal.ofReal X ∧
    worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) =
      1 := by
  have h0 := worstFactor_eq_of_count (p := X ^ 2) hK hX 0 (by simp)
    (infoModel_taThinned (fun _ _ ↦ X) e) fun g hg ν _ ↦ eventually_count_ta0_lt e hX hg ν
  have h2 := worstFactor_eq_of_count (p := X) hK hX 2 (by simp) (infoModel_ta2 e X)
    fun g hg ν _ ↦ eventually_count_ta2_lt e hX hg ν
  have h3 := worstFactor_eq_of_count (p := 1) hK hX 3 (by simp) (infoModel_ta3 e)
    fun g hg ν _ hν a ha ↦ eventually_integral_pullCount_ta3_div_lt e
      ⟨X + 1, eventually_ratio_le_of_mem_gridClass hg (lt_add_one X)⟩ hg.2 hν ha
  obtain ⟨w0, w1, w2, w3⟩ := regret_weight_spec hν hsub rfl
  simp_rw [w3]
  exact ⟨h0.2 ν hν _ w0 w1 w2, h2.2 ν hν _ w0 w1 w2,
    (h3.2 ν hν _ w0 w1 w2).trans ENNReal.ofReal_one⟩

end Incognita.P014
