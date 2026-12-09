/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.HighBatches
public import Incognita.P000.Constants
public import Incognita.P000.Leader
public import Incognita.P000.Run
public import Incognita.P000.WaterLevel
public import Incognita.BatchedBandits.StackEventsXOne

/-! # P000: good high batches, few observations and the logarithmic count when `x = 1`

Proofs of the frozen statements `Incognita.Statements.P000.good_high_batches_xone`
([INC-P000, Lemma `lem:goodhigh`]), `Incognita.Statements.P000.log_count_xone`
([INC-P000, Lemma `lem:logcountC`]) and `Incognita.Statements.P000.few_observations_xone`
([INC-P000, Lemma `lem:fewC`]), with exactly the frozen types, for every outcome `X` of the
reward stacks and every run of HY on it. The proofs are those of the "almost every run" forms
`hyAlg_ae_card_le_card_filter_le_pullCount_leader_add`,
`hyAlg_ae_le_mul_pullCount_of_le_imedIndex` and
`hyAlg_ae_exists_mem_pullCount_lt_and_le_mul_pseudoKinf` and its two inclusions
(`HY/HighBatches.lean`, `HY/Structure.lean`), with `hrun` in place of `hyAlg_ae_action_eq`, the
water level of Definition `def:water` in place of the IMED index, and the events `𝒟_j`, `𝒱⋆_j`,
`𝒱^a_j` of the stacks in place of their traces on the run:

* `le_log_pullCount_leader_of_run`: Step 1 of `lem:goodhigh`, the leader `ĉ_(i-1)` of a batch of
  water level `Λ_i ≥ v` has `log N_(ĉ_(i-1))(t_i) ≥ v` (its IMED divergence is `0`);
* `le_mul_pullCount_of_run`: the bound of `lem:logcountC` in one batch, `Λ_i ≤ (κ(ρ) + 1) N_c(t_i)`
  when the IMED level is `m̃⋆_(i-1) ≤ ρ < 1`;
* `exists_mem_le_mul_dInf_stack_of_run`: the common step of the proof of `lem:fewC` (the chain),
  read on the stacks; `le_inv_pow_mul_div_of_le`: its size condition from `lem:constC`(a);
* `good_high_batches_xone`, then `log_count_xone` and `few_observations_xone` from its set
  `S_go,j`.
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

section Run

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- [INC-P000, proof of Lemma `lem:goodhigh`, Step 1, along a run] Along every run of HY
(`w₀ ≥ 0`, rewards in `[0, 1]`), if the batch `i ≥ 2` has water level
`Λ_i = min_c (N_c(t_i) K̃_(i-1)(c) / x_(i-1)² + log N_c(t_i)) ≥ v`, then its leader `ĉ_(i-1)` has
`log N_(ĉ_(i-1))(t_i) ≥ v`: the IMED divergence of the leader is `0`. -/
lemma le_log_pullCount_leader_of_run (g : Grid (Fintype.card α)) {w₀ β : ℝ} (hw₀ : 0 ≤ w₀)
    (ωs θ γ : ℕ → ℝ) {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {i : ℕ} (hi : 2 ≤ i)
    {v : ℝ} (hv : ((v : ℝ) : EReal) ≤ ⨅ c, ((((pullCount A c (g.t i) ω : ℝ≥0∞) *
        HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
          ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ℝ≥0∞) : EReal) +
        ((Real.log (pullCount A c (g.t i) ω) : ℝ) : EReal))) :
    v ≤ Real.log (pullCount A (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)))
      (g.t i) ω) := by
  set h := history O A Y (g.t (i - 1)) ω with hh
  set L := HY.leader w₀ h (g.t (i - 1)) with hL
  have hpos : 0 < (HY.count h (g.t (i - 1)) L : ℝ) + w₀ := by
    rw [hh, HY.count_history le_rfl]
    have : (1 : ℝ) ≤ pullCount A L (g.t (i - 1)) ω := by
      exact_mod_cast one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (by omega) L
    linarith
  have hK0 : HY.imedKinf w₀ h (g.t (i - 1)) L = 0 := HY.imedKinf_leader hw₀ (fun k ↦ hY k) hpos
  have hvL := hv.trans (iInf_le _ L)
  rwa [hK0, mul_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, zero_add,
    EReal.coe_le_coe_iff] at hvL

/-- [INC-P000, proof of Lemma `lem:logcountC`, one batch, along a run] Along every run of HY
(`w₀ ≥ 0`, rewards in `[0, 1]`), if the batch `i ≥ 2` has water level `Λ_i ≥ v` and its IMED
level is `m̃⋆_(i-1) ≤ ρ < 1`, then every arm `c` has `v ≤ (κ(ρ) + 1) N_c(t_i)`:
`K̃_(i-1)(c) / x_(i-1)² ≤ K̃_(i-1)(c) ≤ κ(ρ)` and `log N ≤ N`. -/
lemma le_mul_pullCount_of_run (g : Grid (Fintype.card α)) {w₀ β : ℝ} (hw₀ : 0 ≤ w₀)
    (ωs θ γ : ℕ → ℝ) {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {i : ℕ} (hi : 2 ≤ i)
    {v ρ : ℝ} (hρ : ρ < 1)
    (hμρ : HY.pseudoMean w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
      (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ ρ)
    (hv : ((v : ℝ) : EReal) ≤ ⨅ c, ((((pullCount A c (g.t i) ω : ℝ≥0∞) *
        HY.imedKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c /
          ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ℝ≥0∞) : EReal) +
        ((Real.log (pullCount A c (g.t i) ω) : ℝ) : EReal))) (c : α) :
    v ≤ (Real.log (1 / (1 - ρ)) + 1) * pullCount A c (g.t i) ω := by
  set h := history O A Y (g.t (i - 1)) ω with hh
  set N := pullCount A c (g.t i) ω with hN
  have hfbh : ∀ k, (h k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ hY k
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (by omega) c
  set μ' := HY.pseudoMean w₀ h (g.t (i - 1)) (HY.leader w₀ h (g.t (i - 1))) with hμ'
  have hμ'0 : 0 ≤ μ' := HY.pseudoMean_nonneg hw₀ hfbh _
  have hpos : 0 < (HY.count h (g.t (i - 1)) c : ℝ) + w₀ := by
    rw [hh, HY.count_history le_rfl]
    have : (1 : ℝ) ≤ pullCount A c (g.t (i - 1)) ω := by
      exact_mod_cast one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (by omega) c
    linarith
  set κ := Real.log (1 / (1 - ρ)) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  -- `K̃_(i-1)(c) ≤ κ(m̃⋆) ≤ κ(ρ)`
  have hK : HY.imedKinf w₀ h (g.t (i - 1)) c ≤ ENNReal.ofReal κ := by
    unfold HY.imedKinf
    rw [← hμ']
    refine (HY.pseudoKinf_le_ofReal_log hw₀ (hμρ.trans_lt hρ) hμ'0 hfbh hpos).trans ?_
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (one_div_pos.mpr (by linarith)) ?_)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  -- dividing by `x_(i-1)² ≥ 1` does not increase
  have hy1 : 1 ≤ g.ratio (i - 1) ^ 2 := one_le_pow₀ (g.one_le_ratio _)
  have hprod : ((N : ℝ≥0∞) * HY.imedKinf w₀ h (g.t (i - 1)) c /
      ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ℝ≥0∞) ≤ ENNReal.ofReal (N * κ) := by
    have hy1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (g.ratio (i - 1) ^ 2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hy1
    refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hy1')).trans ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
  have hNκ : 0 ≤ (N : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ0
  have hv' : ((v : ℝ) : EReal) ≤ ((N * κ + Real.log N : ℝ) : EReal) := by
    refine (hv.trans (iInf_le _ c)).trans ?_
    rw [EReal.coe_add]
    gcongr
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hprod).trans_eq ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left hNκ]
  have hvr := EReal.coe_le_coe_iff.mp hv'
  have hlog : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  nlinarith

/-- [INC-P000, proof of Lemma `lem:fewC`, the common step, along a run, on the stacks] Along every
run of HY (`w₀ ≥ 0`) whose rewards are read on stacks `X` with values in `[0, 1]`, let `c` be an
arm, `S` a nonempty finite set of batches `i ∈ [2, J]`, and `u`, `Y > 0`, `r' ∈ [0, 1)`, `δ < 1`
with `N_c(t_J) < u` and `u ≤ (1 - δ)^(-(|S| - 1)) Y / κ(r')`. If every batch `i ∈ S` gives the
evidence `D_i = 𝒦_inf(ν̃_c(t_(i-1)), r') ∈ (0, κ(r')]`, `N_c(t_i) D_i ≥ Y` (Lemma `lem:highC`),
then some `i ∈ S` has `1 ≤ n < u` and `n 𝒦_inf(ν̂_(c,n), r') ≥ (1 - δ) Y - w₀ κ(r')` at the count
`n = N_c(t_(i-1))`, with the empirical law `ν̂_(c,n)` of the first `n` values of the stack of `c`:
the chain (Lemma `lem:chain`, `exists_le_mul_or_forall_le_mul_of_monotone`), whose other case
`N_c(t_J) ≥ u` is excluded, then Lemma `lem:pseudo`(ii) (`HY.mul_pseudoKinf_le`) and the bridge
`pseudoKinf_zero_history_le_dInf_stack`. The port of
`hyAlg_ae_exists_mem_pullCount_lt_and_le_mul_pseudoKinf` to every run on the stacks. -/
lemma exists_mem_le_mul_dInf_stack_of_run (g : Grid (Fintype.card α)) {w₀ β : ℝ} (hw₀ : 0 ≤ w₀)
    (ωs θ γ : ℕ → ℝ) {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    {X : α → ℕ → ℝ} (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω))
    {c : α} {S : Finset ℕ} {J : ℕ} {u Yv r' δ : ℝ} (hSne : S.Nonempty)
    (hSJ : ∀ i ∈ S, 2 ≤ i ∧ i ≤ J) (huJ : (pullCount A c (g.t J) ω : ℝ) < u) (hYv : 0 < Yv)
    (hr'0 : 0 ≤ r') (hr' : r' < 1) (hδ : δ < 1)
    (hcard : u ≤ ((1 - δ)⁻¹) ^ (S.card - 1) * Yv / Real.log (1 / (1 - r')))
    (hev : ∀ i ∈ S,
      0 < HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' ∧
      HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' ≤
        ENNReal.ofReal (Real.log (1 / (1 - r'))) ∧
      ENNReal.ofReal Yv ≤ (pullCount A c (g.t i) ω : ℝ≥0∞) *
        HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r') :
    ∃ i ∈ S, 1 ≤ pullCount A c (g.t (i - 1)) ω ∧ (pullCount A c (g.t (i - 1)) ω : ℝ) < u ∧
      ENNReal.ofReal ((1 - δ) * Yv - w₀ * Real.log (1 / (1 - r'))) ≤
        (pullCount A c (g.t (i - 1)) ω : ℝ≥0∞) * LMLExplore.Bandits.dInf unitLaws
          ((pullCount A c (g.t (i - 1)) ω : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range
            (pullCount A c (g.t (i - 1)) ω), MeasureTheory.Measure.dirac (X c k)) r' := by
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfbH : ∀ r k, (history O A Y r ω k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ k ↦ hY k
  set Dk : ℕ → ℝ≥0∞ := fun i ↦
    HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' with hDk
  set w : ℕ → ℝ := fun i ↦ (pullCount A c (g.t (i - 1)) ω : ℝ) with hw
  set κ := Real.log (1 / (1 - r')) with hκ
  have hκ0 : 0 ≤ κ := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hmonoN : ∀ a b, a ≤ b → (pullCount A c (g.t a) ω : ℝ) ≤ pullCount A c (g.t b) ω :=
    fun a b hab ↦ by exact_mod_cast pullCount_mono (A := A) c (g.strictMono.monotone hab) ω
  have hwmono : Monotone w := fun i i' hii' ↦ hmonoN _ _ (by omega)
  have hcount_lt' : ∀ i ∈ S, (pullCount A c (g.t (i - 1)) ω : ℝ) < u := fun i hi ↦
    (hmonoN _ _ (by have := (hSJ i hi).2; omega)).trans_lt huJ
  have hfin : ∀ i ∈ S, Dk i ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hev i hi).2.1
  have hD : ∀ i ∈ S, 0 < (Dk i).toReal ∧ (Dk i).toReal ≤ κ ∧ Yv ≤ w (i + 1) * (Dk i).toReal := by
    intro i hi
    obtain ⟨h0, hle, hY'⟩ : 0 < Dk i ∧ Dk i ≤ ENNReal.ofReal κ ∧
        ENNReal.ofReal Yv ≤ (pullCount A c (g.t i) ω : ℝ≥0∞) * Dk i := hev i hi
    refine ⟨ENNReal.toReal_pos h0.ne' (hfin i hi), ENNReal.toReal_le_of_le_ofReal hκ0 hle, ?_⟩
    simp only [hw, Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_toReal (hfin i hi), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hY'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
      ENNReal.toReal_nonneg)).mp hY'
  rcases exists_le_mul_or_forall_le_mul_of_monotone hYv.le hδ hwmono S hSne hD with
    ⟨i, hi, hiY⟩ | hall
  · have hi2 := (hSJ i hi).1
    have hN1 := one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun (show 1 ≤ i - 1 by omega) c
    refine ⟨i, hi, hN1, hcount_lt' i hi, ?_⟩
    have hcnt : HY.count (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c =
        pullCount A c (g.t (i - 1)) ω := HY.count_history le_rfl c
    have hpseudo := HY.mul_pseudoKinf_le (h := history O A Y (g.t (i - 1)) ω) (r := g.t (i - 1))
      (c := c) hw₀ hr' hr'0 (hfbH _) (by rw [hcnt]; exact hN1)
    rw [hcnt] at hpseudo
    have hstart : ENNReal.ofReal ((1 - δ) * Yv) ≤
        (pullCount A c (g.t (i - 1)) ω : ℝ≥0∞) * Dk i := by
      rw [← ENNReal.ofReal_toReal (hfin i hi), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hiY
    rw [ENNReal.ofReal_sub _ (mul_nonneg hw₀ hκ0), tsub_le_iff_right]
    refine hstart.trans (hpseudo.trans ?_)
    gcongr
    exact pseudoKinf_zero_history_le_dInf_stack hX hXY hr' hN1
  · exfalso
    have h := hall J fun i hi ↦ (hSJ i hi).2
    simp only [hw, Nat.add_sub_cancel] at h
    linarith

/-- The size condition of the chain in the proofs of Lemmas `lem:fewC` and `lem:optW`: from
`u ≤ (1 - δ)^(-M) A / κ₁` (Lemma `lem:constC`(a)), `M ≤ k`, `A ≤ B` and `0 < κ₂ ≤ κ₁`, get
`u ≤ (1 - δ)^(-k) B / κ₂`. -/
lemma le_inv_pow_mul_div_of_le {u δ A B κ₁ κ₂ : ℝ} {M k : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hMk : M ≤ k) (hA0 : 0 ≤ A) (hAB : A ≤ B) (hκ₂ : 0 < κ₂) (hκ : κ₂ ≤ κ₁)
    (hu : u ≤ (1 - δ) ^ (-(M : ℤ)) * A / κ₁) : u ≤ ((1 - δ)⁻¹) ^ k * B / κ₂ := by
  have hq : 1 ≤ (1 - δ)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hu
  refine hu.trans ?_
  calc ((1 - δ)⁻¹) ^ M * A / κ₁ ≤ ((1 - δ)⁻¹) ^ k * B / κ₁ := by
        gcongr
        exact hκ₂.le.trans hκ
    _ ≤ ((1 - δ)⁻¹) ^ k * B / κ₂ := by
        gcongr
        exact mul_nonneg (pow_nonneg (zero_le_one.trans hq) _) (hA0.trans hAB)

end Run

/-- [INC-P000, Lemma `lem:goodhigh`] In the setting of the appendix "Upper bound when `x = 1`",
for every outcome `X` of the reward stacks and every run of HY on it, `ε ∈ (0, ε₀]` and
`j ≥ ℓ₀(ε)`: `|S_hi,j| ≥ M_ε + K + 2` and the leader of every high batch has
`N_(ĉ_(i-1))(t_i) ≥ t_j^(1-δ) ≥ u_j`; `|S_go,j| ≥ M_ε + 2`; and outside `𝒟_j` the leaders of the
good high batches have `m̃⋆_(i-1) ≤ m_(ĉ_(i-1)) + ε`.

Proof: the rank `ℓ_(1,0)` gives `|S_hi,j|` (Lemma `lem:levelC`); Step 1 is
`le_log_pullCount_leader_of_run` and `u_j ≤ t_j^(1-δ)` is Lemma `lem:constC`(a)
(`constants_xone`); Step 2 is the injectivity of `i ↦ ĉ_(i-1)` on `S_hi,j ∖ S_go,j`
(`card_filter_lt_le_card`); Step 3 reads `𝒟_jᶜ` at the count `N_(ĉ_(i-1))(t_(i-1)) ≥ u_j`
(`pseudoMean_zero_history_eq_stack`) and `m̃ ≤ m̂` (`HY.pseudoMean_le_add_of_abs_sub_le`). The
hypotheses `β ≥ 2`, `j ≥ ℓ_y(ε)` and the three conditions of `ℓ_W` are not used (only
`j ≥ ℓ_W ≥ 2`, for `j ≥ 2`): the many high batches come from the rank `ℓ_(1,0)` (`hl10`). -/
@[nolint unusedArguments]
theorem good_high_batches_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (_hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (_hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j)
    (Shi Sgo : Finset ℕ)
    (hShi : Shi = (Finset.Ico 2 j).filter fun i ↦
      (((1 - δ) * Real.log (g.t j) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)))
    (hSgo : Sgo = Shi.filter fun i ↦ (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤
      Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t (i - 1)) ω) :
    -- `|S_hi,j| ≥ M_ε + K + 2`, and the leaders of the high batches are well observed
    (Me + Fintype.card α + 2 ≤ Shi.card ∧
      (∀ i ∈ Shi, (g.t j : ℝ) ^ (1 - δ) ≤
        Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t i) ω) ∧
      (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.t j : ℝ) ^ (1 - δ)) ∧
    -- `|S_go,j| ≥ M_ε + 2`
    Me + 2 ≤ Sgo.card ∧
    -- outside `𝒟_j`, the leaders of the good high batches are accurate
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      ∀ i ∈ Sgo, Incognita.BatchedBandits.HY.pseudoMean w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
          (Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t (i - 1)) ω)
            (g.t (i - 1))) ≤
        ∫ y, id y ∂(ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1)))) + ε) := by
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hj2 : 2 ≤ j := hlW.trans hjW
  set u := (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) with hu_def
  -- `1 ≤ u_j ≤ t_j^(1-δ)` (Lemma `lem:constC`(a))
  have hu := ((constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε
    hεε₀).1 j hj₀).1
  -- `|S_hi,j| ≥ M_ε + K + 2` (Lemma `lem:levelC`, the rank `ℓ_(1,0)`)
  have hcard : Me + Fintype.card α + 2 ≤ Shi.card := by
    rw [hShi]
    exact hl10 w₀ ωs hw₀ hωs hωs_anti hωs_lim O A Y ω hY hrun j hjl10
  set Lf : ℕ → α := fun i ↦
    HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) with hLf
  -- Step 1: the leader of a high batch has `N_(ĉ_(i-1))(t_i) ≥ t_j^(1-δ)`
  have htj : (0 : ℝ) < g.t j := by exact_mod_cast (show 0 < g.t j by
    have := g.two_le_t (show 1 ≤ j by omega); omega)
  have hstep1 : ∀ i ∈ Shi, (g.t j : ℝ) ^ (1 - δ) ≤ pullCount A (Lf i) (g.t i) ω := by
    intro i hi
    rw [hShi] at hi
    obtain ⟨hiI, hiv⟩ := Finset.mem_filter.mp hi
    have hi2 := (Finset.mem_Ico.mp hiI).1
    have hlog := le_log_pullCount_leader_of_run g hw₀ ωs g.hyTheta g.hyGamma O A Y ω hY hrun hi2
      hiv
    have hN : (0 : ℝ) < pullCount A (Lf i) (g.t i) ω := by
      exact_mod_cast one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun
        (by omega) (Lf i)
    rw [Real.rpow_def_of_pos htj, mul_comm, ← Real.exp_log hN]
    exact Real.exp_le_exp.mpr hlog
  refine ⟨⟨hcard, hstep1, hu.2⟩, ?_, ?_⟩
  · -- Step 2: at most `K` high batches outside `S_go,j`
    have hmono : ∀ c, Monotone fun k ↦ pullCount A c (g.t k) ω :=
      fun c _ _ hkk' ↦ pullCount_mono _ (g.strictMono.monotone hkk') _
    have hceil : ∀ i ∈ Shi, ⌈u⌉₊ ≤ pullCount A (Lf i) (g.t i) ω :=
      fun i hi ↦ Nat.ceil_le.mpr (hu.2.trans (hstep1 i hi))
    have h2 := card_filter_lt_le_card (N := fun c k ↦ pullCount A c (g.t k) ω) hmono hceil
    have hsplit := Finset.card_filter_add_card_filter_not (s := Shi)
      (fun i ↦ u ≤ (pullCount A (Lf i) (g.t (i - 1)) ω : ℝ))
    have hsub : (Shi.filter fun i ↦ ¬ u ≤ (pullCount A (Lf i) (g.t (i - 1)) ω : ℝ)) ⊆
        Shi.filter fun i ↦ pullCount A (Lf i) (g.t (i - 1)) ω < ⌈u⌉₊ := by
      intro i hi
      obtain ⟨hiS, hiu⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiS, Nat.lt_ceil.mpr (not_le.mp hiu)⟩
    have hsub' := Finset.card_le_card hsub
    have hSgo' : Sgo = Shi.filter fun i ↦ u ≤ (pullCount A (Lf i) (g.t (i - 1)) ω : ℝ) := hSgo
    rw [hSgo']
    omega
  · -- Step 3: outside `𝒟_j`, the leaders of the good high batches are accurate
    intro hacc i hi
    rw [hSgo] at hi
    obtain ⟨-, hiu⟩ := Finset.mem_filter.mp hi
    have hiS := (Finset.mem_filter.mp hi).1
    rw [hShi] at hiS
    have hi2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hiS).1).1
    have hN1 := one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun
      (show 1 ≤ i - 1 by omega) (Lf i)
    have hdev : |HY.pseudoMean 0 (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) (Lf i) -
        ∫ y, id y ∂(ν (Lf i))| ≤ ε := by
      rw [pseudoMean_zero_history_eq_stack X hXY]
      exact hacc (Lf i) _ hN1 (by linarith)
    exact HY.pseudoMean_le_add_of_abs_sub_le hw₀ hdev (fun k ↦ (hY k).1)

/-- [INC-P000, Lemma `lem:logcountC`] In the setting of the appendix "Upper bound when `x = 1`",
for every outcome `X` of the reward stacks and every run of HY on it, `ε ∈ (0, ε₀]` and
`j ≥ ℓ₀(ε)`: outside `𝒟_j`, every arm `c` has `(1 - δ) log t_j ≤ (κ(m⋆ + ε) + 1) N_c(t_(j-1))`.

Proof: `S_go,j` has at least `M_ε + 2 ≥ 2` batches (`good_high_batches_xone`); in one of them, `i`,
the IMED level is `m̃⋆_(i-1) ≤ m_(ĉ_(i-1)) + ε ≤ m⋆ + ε < 1` (Lemma `lem:constC`(c)), so
`le_mul_pullCount_of_run` gives `(1 - δ) log t_j ≤ Λ_i ≤ (κ(m⋆ + ε) + 1) N_c(t_i)`, and
`N_c(t_i) ≤ N_c(t_(j-1))` as `i ≤ j - 1`. -/
theorem log_count_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      ∀ c, (1 - δ) * Real.log (g.t j) ≤
        (Real.log (1 / (1 - (ms + ε))) + 1) * Learning.pullCount A c (g.t (j - 1)) ω := by
  intro hacc c
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  obtain ⟨⟨-, -, -⟩, hgo, hlead⟩ := good_high_batches_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν
    hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun hj₀ hjy hlW hW
    hjW hl10 hjl10 _ _ rfl rfl
  -- `ms + ε < 1` (Lemma `lem:constC`(c))
  have hms1 : ms + ε < 1 := (constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀
    hδ rfl hε hεε₀).2.2.1.2.2.2.2.2.1
  -- a good high batch `i`
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((Nat.succ_pos _).trans_le hgo)
  have hlev := hlead hacc i hi
  obtain ⟨hiS, -⟩ := Finset.mem_filter.mp hi
  obtain ⟨hiI, hiv⟩ := Finset.mem_filter.mp hiS
  obtain ⟨hi2, hij⟩ := Finset.mem_Ico.mp hiI
  -- its IMED level is at most `m⋆ + ε`
  have hle_ms : ∀ b, ∫ y, id y ∂(ν b) ≤ ms :=
    fun b ↦ hms ▸ le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove b
  have hμ : _ ≤ ms + ε := hlev.trans (by
    linarith [hle_ms (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)))])
  have h := le_mul_pullCount_of_run g hw₀ ωs g.hyTheta g.hyGamma O A Y ω hY hrun hi2 hms1 hμ hiv c
  -- `N_c(t_i) ≤ N_c(t_(j-1))`
  have hκ0 : 0 ≤ Real.log (1 / (1 - (ms + ε))) + 1 := by
    have : 0 ≤ Real.log (1 / (1 - (ms + ε))) := Real.log_nonneg (by
      rw [le_div_iff₀ (by linarith)]
      linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 c)).1, hle_ms c, hε])
    linarith
  have hmono : (pullCount A c (g.t i) ω : ℝ) ≤ pullCount A c (g.t (j - 1)) ω := by
    exact_mod_cast pullCount_mono (A := A) c (g.strictMono.monotone (by omega)) ω
  exact h.trans (mul_le_mul_of_nonneg_left hmono hκ0)

/-- [INC-P000, Lemma `lem:fewC`] In the setting of the appendix "Upper bound when `x = 1`", for
every outcome `X` of the reward stacks and every run of HY on it, every optimal arm `a⋆`,
`ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)`: `𝒟_jᶜ ∩ 𝒰_j ⊂ 𝒱⋆_j` and
`𝒟_jᶜ ∩ {m̂_a(t_(j-1)) ≥ m⋆ - 3ε} ⊂ 𝒱^a_j`.

Proof: the common step `exists_mem_le_mul_dInf_stack_of_run` on `S_go,j` (at least `M_ε + 2`
batches, `good_high_batches_xone`), with `J = j - 1`, `u = u_j`, `Y = (1 - δ) log t_j - log u_j`
and the evidence of Lemma `lem:highC` (`high_batch_evidence`); its size condition from Lemma
`lem:constC`(a) (`le_inv_pow_mul_div_of_le`). First inclusion: on `𝒰_j`, every optimal arm has
fewer than `u_j` observations at `t_(j-1)` (else its pseudo-mean, hence the leader's, would be at
least `m⋆ - 2ε`, `HY.sub_two_mul_le_pseudoMean_leader`), so the leaders of `S_go,j` are
sub-optimal and their levels at most `m₂ + ε`; the common step at `r' = m₂ + ε` for `c = a⋆`.
Second inclusion: `a` has fewer than `u_j` observations at `t_(j-1)` (else `𝒟_jᶜ` gives
`m̂_a ≤ m_a + ε < m⋆ - 3ε`), the levels of `S_go,j` are at most `m⋆ + ε`, and the common step at
`r' = m⋆ + ε` for `c = a`, with `n' = N_a(t_(j-1))`. -/
theorem few_observations_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      -- `𝒟_jᶜ ∩ 𝒰_j ⊂ 𝒱⋆_j`
      (Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) (Incognita.BatchedBandits.HY.leader w₀
            (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))) < ms - 2 * ε →
        X ∈ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) ∧
      -- `𝒟_jᶜ ∩ {m̂_a(t_(j-1)) ≥ m⋆ - 3ε} ⊂ 𝒱^a_j`
      (ms - 3 * ε ≤ (∑ k ∈ Finset.range (Learning.pullCount A a (g.t (j - 1)) ω), X a k) /
          Learning.pullCount A a (g.t (j - 1)) ω →
        X ∈ Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) := by
  intro hacc
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfbH : ∀ r k, (history O A Y r ω k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ k ↦ hY k
  have hj2 : 2 ≤ j := hlW.trans hjW
  -- the instance: means and gaps
  set m : α → ℝ := fun c ↦ ∫ y, id y ∂(ν c) with hm
  have hle_ms : ∀ c, m c ≤ ms := fun c ↦ hms ▸ le_ciSup (Set.finite_range _).bddAbove c
  have hgap : ∀ c, Bandits.gap ν c = ms - m c := fun c ↦ by rw [hms]; rfl
  have hsubopt : ∀ c, m c < ms → m c ≤ ms - Δ := fun c hc ↦ by
    have := hΔ.2 c (by rw [hgap]; linarith)
    rw [hgap] at this
    linarith
  -- the constants (Lemma `lem:constC`)
  obtain ⟨hca, -, hcc, hcd⟩ := constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀
    hη₀ hδ rfl hε hεε₀
  obtain ⟨⟨hu1, -⟩, ⟨hgap2, hpos2⟩, hMeu, hwκ, hwu⟩ := hca j hj₀
  obtain ⟨-, -, hma3, hm2pos, hm2lt, hms1, hκ2, -, -, -, -, -⟩ := hcc
  obtain ⟨-, -, -, -, hδ0, hδ12, hδprod⟩ := hcd
  rw [← hMe] at hMeu
  set u := (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) with hu_def
  set Lj := Real.log (g.t j) with hLj
  have hLj0 : 0 < Lj := pos_of_mul_pos_right hpos2 (by linarith)
  have hYv : 0 < (1 - δ) * Lj - Real.log u := hpos2.trans_le hgap2
  -- the good high batches (Lemma `lem:goodhigh`)
  set Shi : Finset ℕ := (Finset.Ico 2 j).filter fun i ↦
      (((1 - δ) * Real.log (g.t j) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)) with hShi
  set Sgo : Finset ℕ := Shi.filter fun i ↦ (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤
      Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t (i - 1)) ω with hSgo
  obtain ⟨-, hgo, hlead⟩ := good_high_batches_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν ha
    hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun hj₀ hjy hlW hW hjW
    hl10 hjl10 Shi Sgo hShi hSgo
  have hlev := hlead hacc
  have hSne : Sgo.Nonempty := Finset.card_pos.mp ((Nat.succ_pos _).trans_le hgo)
  have hSJ : ∀ i ∈ Sgo, 2 ≤ i ∧ i ≤ j - 1 := fun i hi ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    omega
  have hcardM : Me ≤ Sgo.card - 1 := by omega
  -- the counts are monotone and positive
  have hmonoN : ∀ c k k', k ≤ k' →
      (pullCount A c (g.t k) ω : ℝ) ≤ pullCount A c (g.t k') ω :=
    fun c k k' hkk' ↦ by exact_mod_cast pullCount_mono (A := A) c (g.strictMono.monotone hkk') ω
  have hN1 : ∀ c, 1 ≤ pullCount A c (g.t (j - 1)) ω := fun c ↦
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) c
  -- the evidence of a high batch (Lemma `lem:highC`)
  have hev : ∀ c r', 0 ≤ r' → r' < 1 → (pullCount A c (g.t (j - 1)) ω : ℝ) < u →
      (∀ i ∈ Sgo, HY.pseudoMean w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
        (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ r') →
      ∀ i ∈ Sgo,
        0 < HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' ∧
        HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' ≤
          ENNReal.ofReal (Real.log (1 / (1 - r'))) ∧
        ENNReal.ofReal ((1 - δ) * Lj - Real.log u) ≤ (pullCount A c (g.t i) ω : ℝ≥0∞) *
          HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) c r' := by
    intro c r' hr'0 hr'1 hcu hlv i hi
    have hiS := (Finset.mem_filter.mp hi).1
    obtain ⟨hiI, hiv⟩ := Finset.mem_filter.mp hiS
    exact high_batch_evidence hK g hg hw₀ hβ hωs hωs_anti hωs_lim O A Y ω hY hrun i
      (hSJ i hi).1 _ hiv r' hr'0 hr'1 (hlv i hi) c u
      ((hmonoN c _ _ (hSJ i hi).2).trans hcu.le) hYv
  -- the final inequality `(1 - 4δ) L_j ≤ (1 - δ)((1 - δ) L_j - log u) - w₀ κ(r')`
  have hfinal : ∀ r', Real.log (1 / (1 - r')) ≤ Real.log (1 / (1 - (ms + ε))) →
      (1 - 4 * δ) * Lj ≤ (1 - δ) * ((1 - δ) * Lj - Real.log u) -
        w₀ * Real.log (1 / (1 - r')) := by
    intro r' hκr
    have h1 : (1 - δ) * ((1 - 2 * δ) * Lj) ≤ (1 - δ) * ((1 - δ) * Lj - Real.log u) :=
      mul_le_mul_of_nonneg_left hgap2 (by linarith)
    have h2 : (1 - 3 * δ) * Lj ≤ (1 - δ) * (1 - 2 * δ) * Lj :=
      mul_le_mul_of_nonneg_right hδprod hLj0.le
    have h3 := mul_le_mul_of_nonneg_left hκr hw₀
    nlinarith
  have hκpos : ∀ r', 0 < r' → r' < 1 → 0 < Real.log (1 / (1 - r')) := fun r' h0 h1 ↦
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hκε : 0 < Real.log (1 / (1 - (ms + ε))) := hκpos _ (by linarith) hms1
  refine ⟨fun hU ↦ ?_, fun hmean ↦ ?_⟩
  · -- `𝒟_jᶜ ∩ 𝒰_j ⊂ 𝒱⋆_j`: every optimal arm has fewer than `u_j` observations at `t_(j-1)`
    have hopt : ∀ a', m a' = ms → (pullCount A a' (g.t (j - 1)) ω : ℝ) < u := by
      intro a' ha'
      by_contra hge
      have hge := not_lt.mp hge
      have hcnt : HY.count (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) a' =
          pullCount A a' (g.t (j - 1)) ω := HY.count_history le_rfl a'
      have hdev : |HY.pseudoMean 0 (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) a' - m a'| ≤
          ε := by
        rw [pseudoMean_zero_history_eq_stack X hXY]
        exact hacc a' _ (hN1 a') (by linarith)
      have hlow := HY.sub_two_mul_le_pseudoMean_leader
        (h := history O A Y (g.t (j - 1)) ω) (r := g.t (j - 1)) (c := a') hw₀ hε.le (hfbH _)
        (by rw [hcnt]; exact hN1 a') (by rw [hcnt]; exact hge) hwu hdev
      rw [ha'] at hlow
      linarith
    have has' : m as = ms := by rw [hgap] at has; linarith
    -- the leaders of the good high batches are sub-optimal: levels at most `m₂ + ε`
    have hlv : ∀ i ∈ Sgo, HY.pseudoMean w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
        (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ ms - Δ + ε := by
      intro i hi
      set L := HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) with hL
      have hgoi : u ≤ pullCount A L (g.t (i - 1)) ω := (Finset.mem_filter.mp hi).2
      have hsub : m L < ms := lt_of_le_of_ne (hle_ms L) fun heq ↦
        absurd (hopt L heq) (not_lt.mpr (hgoi.trans (hmonoN L _ _ (by
          have := (hSJ i hi).2; omega))))
      linarith [hlev i hi, hsubopt L hsub]
    obtain ⟨i, hi, hn1, hnu, hn⟩ := exists_mem_le_mul_dInf_stack_of_run g hw₀ ωs g.hyTheta
      g.hyGamma O A Y ω hX hXY hrun hSne hSJ (hopt as has') hYv hm2pos.le (by linarith)
      (by linarith)
      (le_inv_pow_mul_div_of_le hδ0.le (by linarith) hcardM hpos2.le hgap2
        (hκpos _ hm2pos (by linarith)) hκ2 hMeu)
      (hev as _ hm2pos.le (by linarith) (hopt as has') hlv)
    exact ⟨_, hn1, hnu.le, (ENNReal.ofReal_le_ofReal (hfinal _ hκ2)).trans hn⟩
  · -- `𝒟_jᶜ ∩ {m̂_a(t_(j-1)) ≥ m⋆ - 3ε} ⊂ 𝒱^a_j`: `a` has few observations
    have hfew : (pullCount A a (g.t (j - 1)) ω : ℝ) < u := by
      by_contra hge
      have hdev := abs_le.mp (hacc a _ (hN1 a) (by linarith))
      linarith [hdev.2]
    -- the levels of the good high batches are at most `m⋆ + ε`
    have hlv : ∀ i ∈ Sgo, HY.pseudoMean w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
        (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ ms + ε := fun i hi ↦
      (hlev i hi).trans (by linarith [hle_ms (HY.leader w₀ (history O A Y (g.t (i - 1)) ω)
        (g.t (i - 1)))])
    obtain ⟨i, hi, hn1, -, hn⟩ := exists_mem_le_mul_dInf_stack_of_run g hw₀ ωs g.hyTheta
      g.hyGamma O A Y ω hX hXY hrun hSne hSJ hfew hYv (by linarith) hms1 (by linarith)
      (le_inv_pow_mul_div_of_le hδ0.le (by linarith) hcardM hpos2.le hgap2 hκε le_rfl hMeu)
      (hev a _ (by linarith) hms1 hfew hlv)
    have hnn' : pullCount A a (g.t (i - 1)) ω ≤ pullCount A a (g.t (j - 1)) ω :=
      pullCount_mono (A := A) a (g.strictMono.monotone (by have := (hSJ i hi).2; omega)) ω
    exact ⟨_, _, hn1, hnn', hfew.le, (ENNReal.ofReal_le_ofReal (hfinal _ le_rfl)).trans hn,
      hmean⟩

end Incognita.P000
