/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.Alternative
public import Incognita.P008.ChangeOfMeasure

/-! # P008, `thm:main`: the lower bound

Proof of [INC-P008, Theorem `thm:main`] (`lower_bound_lt`, `lower_bound_gt`, `lower_bound_eq`),
following the paper: the rates given by consistency ([INC-P008, Lemma `lem:rate`]), the inequality
for one alternative and all large horizons ([INC-P008, Lemma `lem:one-horizon`]), from
[INC-P008, Proposition `prop:fixed`] and [INC-P008, Lemma `lem:alternative`], and the passage to
the `liminf` (`Incognita.P002.ofReal_le_liminf_div_log`).

## Main statements

* `tendsto_integral_onlineCount_div`, `eventually_log_div_sum_ge`: [INC-P008, Lemma `lem:rate`].
* `one_horizon`: [INC-P008, Lemma `lem:one-horizon`], multiplied by `ln T` and with the source
  term on the right-hand side: for `T ≥ T₀`,
  `(1 - p_T)(1 - α) ln T - ln 2 ≤ E_{ν'}[N'_a] κ' + E[N_a(T)] (𝒦_a + ε)`.
* `lower_bound_lt`: the frozen statement of `thm:main`(i).
* `lower_bound_gt`: the frozen statement of `thm:main`(ii).
* `lower_bound_eq`: the frozen statement of `thm:main`(iii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P008

section Lemmas

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- [INC-P008, Lemma `lem:rate`, first claim] If `π ∈ 𝒞(ℐ)`, `(ν, ν') ∈ ℐ` and `a` is suboptimal
for `ν`, then `E[N_a(T)] / T → 0` (consistency with the exponent `1`). -/
lemma tendsto_integral_onlineCount_div {I : Set (Kernel α ℝ × Kernel α ℝ)}
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) {a : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) :
    Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T)
      atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using hπ ν ν' hνν' ρ hρ a ha 1 one_pos

/-- [INC-P008, Lemma `lem:rate`, second claim] If `π ∈ 𝒞(ℐ)`, `(ν₂, ν₂') ∈ ℐ` is a pair of `𝒫^K`
and every arm `k ≠ a` is suboptimal for `ν₂`, then for every `c > 0`, eventually
`ln (T / ∑_{k ≠ a} E₂[N_k(T)]) ≥ (1 - c) ln T` (in `EReal`, the left-hand side being `∞` when the
sum is `0`). -/
lemma eventually_log_div_sum_ge [DecidableEq α] {I : Set (Kernel α ℝ × Kernel α ℝ)}
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) {ν₂ ν₂' : Kernel α ℝ} (h₂ : (ν₂, ν₂') ∈ I)
    (hν₂ : ν₂ ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α) {a : α}
    (hopt : ∀ k, k ≠ a → (ν₂ k)[id] < (ν₂ a)[id]) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, (((1 - c) * Real.log T : ℝ) : EReal) ≤
      ENNReal.log ((T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a,
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' (ρ T) ν₂ π T)) := by
  have : IsMarkovKernel ν₂ := hν₂.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  -- Consistency on `(ν₂, ν₂')`: `E₂[N_k(T)] / T ^ c < 1 / K` eventually, for every `k ≠ a`.
  have h2 : ∀ᶠ T : ℕ in atTop, ∀ k, k ≠ a →
      (∫ x, (onlineCount k x.2 : ℝ) ∂(gameMeasure ν₂' (ρ T) ν₂ π T)) / (T : ℝ) ^ c <
        1 / Fintype.card α := by
    refine eventually_all.2 fun k ↦ ?_
    by_cases hk : k = a
    · exact Eventually.of_forall fun _ h ↦ absurd hk h
    · exact ((tendsto_order.1 (hπ ν₂ ν₂' h₂ ρ hρ k ⟨a, hopt k hk⟩ c hc)).2 _
        (by positivity)).mono fun _ h _ ↦ h
  filter_upwards [h2, eventually_ge_atTop 1] with T h2T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hpow : 0 < (T : ℝ) ^ c := Real.rpow_pos_of_pos hT0 _
  set P₂ := gameMeasure ν₂' (ρ T) ν₂ π T
  -- `∑_{k ≠ a} E₂[N_k(T)] ≤ T ^ c`.
  have hS : ∑ k ∈ Finset.univ.erase a, ∫ x, (onlineCount k x.2 : ℝ) ∂P₂ ≤ (T : ℝ) ^ c :=
    calc ∑ k ∈ Finset.univ.erase a, ∫ x, (onlineCount k x.2 : ℝ) ∂P₂
        ≤ ∑ _k ∈ Finset.univ.erase a, (T : ℝ) ^ c / Fintype.card α :=
          Finset.sum_le_sum fun k hk ↦ by
            have := h2T k (Finset.ne_of_mem_erase hk)
            rw [div_lt_iff₀ hpow] at this
            rw [div_eq_mul_one_div]
            linarith
      _ ≤ ∑ _k : α, (T : ℝ) ^ c / Fintype.card α :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (T : ℝ) ^ c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hcard.ne'
  have hSl : ∑ k ∈ Finset.univ.erase a, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂P₂ ≤
      ENNReal.ofReal ((T : ℝ) ^ c) := by
    rw [Finset.sum_congr rfl fun k _ ↦ lintegral_onlineCount_eq_ofReal k P₂,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _]
    exact ENNReal.ofReal_le_ofReal hS
  -- `T / T ^ c = T ^ (1 - c)`, and `ln T ^ (1 - c) = (1 - c) ln T`.
  have hdiv : (T : ℝ≥0∞) / ENNReal.ofReal ((T : ℝ) ^ c) = ENNReal.ofReal ((T : ℝ) ^ (1 - c)) := by
    rw [← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_div_of_pos hpow, Real.rpow_sub hT0,
      Real.rpow_one]
  refine le_trans ?_ (ENNReal.log_monotone (ENNReal.div_le_div_left hSl _))
  rw [hdiv, ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hT0 _), Real.log_rpow hT0]

/-- [INC-P008, Lemma `lem:one-horizon`] Let `K ≥ 2`, `L > 0`, `ℐ` one of the four drift sets,
`π ∈ 𝒞(ℐ)`, `(ν, ν') ∈ ℐ` with `μ⋆ < 1`, `ρ` a source strategy with `E_{ν'}[N'^{(T)}_k] < ∞` for
`T ≥ 1`, and `a` a suboptimal arm of `ν`. For every `ε > 0` and `c > 0` there is `κ' ≥ 0` with
`κ' ≤ 𝒦'_a + ε`, `κ' = 0` if `μ'_a > μ⋆ - L_a`, and, for all large `T`,
`(1 - E[N_a(T)] / T)(1 - c) ln T - ln 2 ≤ E_{ν'}[N'^{(T)}_a] κ' + E[N_a(T)] (𝒦_a + ε)`.

This is the paper's display before the division by `ln T`: `κ' = KL(ν'_a, ν₂'_a)` and
`κ = KL(ν_a, ν₂_a) ≤ 𝒦_a + ε` for the alternative of `lem:alternative`; the paper's `α` is `c`. -/
lemma one_horizon (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    (h1 : bestMean ν < 1) {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) {c : ℝ}
    (hc : 0 < c) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧
      ENNReal.ofReal κ' ≤ dInf unitLaws (ν' a) (bestMean ν - L a) + ENNReal.ofReal ε ∧
      (bestMean ν - L a < (ν' a)[id] → κ' = 0) ∧
      ∀ᶠ T : ℕ in atTop,
        (1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) *
            ((1 - c) * Real.log T) - Real.log 2 ≤
          (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * κ' +
            (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) *
              ((dInf unitLaws (ν a) (bestMean ν)).toReal + ε) := by
  classical
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  -- Step 2: one alternative, and the constants.
  obtain ⟨ν₂, ν₂', h₂, hdiff, -, hopt, hKL, hKL', hd⟩ := exists_alternative hL hI hνν' h1 ha hε
  obtain ⟨hν₂, hν₂'⟩ := mem_unitBandits_of_mem hI h₂
  obtain ⟨-, hKa, hKp, -, -⟩ := constants hν hν' hL ha
  have hKa' : dInf unitLaws (ν a) (bestMean ν) ≠ ⊤ := (hKa.2 h1).ne
  have hκ : klDiv (ν a) (ν₂ a) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hKa', ENNReal.ofReal_ne_top⟩) hKL
  have hκ' : klDiv (ν' a) (ν₂' a) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hKp, ENNReal.ofReal_ne_top⟩) hKL'
  have hκle : (klDiv (ν a) (ν₂ a)).toReal ≤ (dInf unitLaws (ν a) (bestMean ν)).toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKa', ENNReal.ofReal_ne_top⟩) hKL
    rwa [ENNReal.toReal_add hKa' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at this
  refine ⟨(klDiv (ν' a) (ν₂' a)).toReal, ENNReal.toReal_nonneg,
    by rw [ENNReal.ofReal_toReal hκ']; exact hKL',
    fun h ↦ by rw [hd h, klDiv_self, ENNReal.toReal_zero], ?_⟩
  filter_upwards [eventually_log_div_sum_ge hπ hρ h₂ hν₂ hν₂' hopt hc, eventually_ge_atTop 1]
    with T hlog hT
  -- Step 3: `prop:fixed` for the size rule `ρ T`.
  have hcm := change_of_measure hK (hρ T) π hT a hν hν' hν₂ hν₂' hdiff (hfin T hT)
  set P := gameMeasure ν' (ρ T) ν π T
  set E := ∫ x, (onlineCount a x.2 : ℝ) ∂P with hE
  have hE0 : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hu : 0 ≤ 1 - E / T := sub_nonneg.2 ((div_le_one hT0).2 (integral_onlineCount_le a P))
  rw [one_sub_lintegral_onlineCount_div hT a P, EReal.coe_ennreal_ofReal, max_eq_left hu,
    lintegral_onlineCount_eq_ofReal a P] at hcm
  -- The right-hand side is the real number `E_{ν'}[N'_a] κ' + E[N_a(T)] κ`.
  set S := ∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')
  have hS : S ≠ ⊤ := (hfin T hT a).ne
  have hR : S * klDiv (ν' a) (ν₂' a) + ENNReal.ofReal E * klDiv (ν a) (ν₂ a) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hS hκ', ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ⟩
  rw [← EReal.coe_ennreal_toReal hR, ENNReal.toReal_add (ENNReal.mul_ne_top hS hκ')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκ), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hE0] at hcm
  -- The left-hand side is at least `(1 - E / T)(1 - c) ln T - ln 2`.
  have hlhs : (((1 - E / T) * ((1 - c) * Real.log T) - Real.log 2 : ℝ) : EReal) ≤
      ((1 - E / T : ℝ) : EReal) * ENNReal.log ((T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a,
        ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' (ρ T) ν₂ π T)) -
        (Real.log 2 : EReal) := by
    rw [EReal.coe_sub, EReal.coe_mul]
    exact EReal.sub_le_sub (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.2 hu)) le_rfl
  have h := EReal.coe_le_coe_iff.1 (hlhs.trans hcm)
  nlinarith [mul_le_mul_of_nonneg_left hκle hE0]

omit [Fintype α] in
/-- [INC-P008, proof of Theorem `thm:main`, Steps 1 and 2, the limit in `T`, then in `α` and `ε`]
Let `𝒦 > 0` and `E(T) = E[N_a(T)]` with `E(T) / T → 0`. If, for every `δ > 0`, eventually
`(1 - E(T) / T)(1 - δ) ln T - ln 2 ≤ δ ln T + E(T) (𝒦 + δ)`, then
`liminf_T E[N_a(T)] / ln T ≥ 1 / 𝒦`, in `ℝ≥0∞`. -/
lemma le_liminf_of_forall_eventually {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν']
    {π : TransferAlgorithm α} {ρ : ℕ → SourceSpace α → α → ℕ} {a : α} {K : ℝ} (hK : 0 < K)
    (hrate : Tendsto (fun T : ℕ ↦
      (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0))
    (h : ∀ δ > 0, ∀ᶠ T : ℕ in atTop,
      (1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) *
          ((1 - δ) * Real.log T) - Real.log 2 ≤
        δ * Real.log T + (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) * (K + δ)) :
    ENNReal.ofReal (1 / K) ≤ liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  refine P002.ofReal_le_liminf_div_log fun x hx ↦ ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · refine Eventually.of_forall fun T ↦ ?_
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx0 (Real.log_natCast_nonneg T))]
    exact zero_le
  -- The margin `g = 1 - x 𝒦 > 0` and `δ = g / (x + 4)`.
  have hg : 0 < 1 - x * K := by
    rw [lt_div_iff₀ hK] at hx
    linarith
  set δ := (1 - x * K) / (x + 4) with hδ
  have hδ0 : 0 < δ := div_pos hg (by linarith)
  have hδx : δ * (x + 4) = 1 - x * K := div_mul_cancel₀ _ (by linarith)
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hx0 hK]
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (Real.log 2 / δ)
  filter_upwards [h δ hδ0, (tendsto_order.1 hrate).2 δ hδ0, hlog, eventually_ge_atTop 1]
    with T hT hrT hlogT hT1
  simp only [Function.comp_apply] at hlogT
  set E := ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)
  have hl0 := Real.log_natCast_nonneg T
  have hl2 : Real.log 2 ≤ δ * Real.log T := by rwa [div_le_iff₀' hδ0] at hlogT
  -- `(1 - E / T)(1 - δ) ln T ≥ (1 - δ)² ln T`.
  have hm : (1 - δ) * ((1 - δ) * Real.log T) ≤ (1 - E / T) * ((1 - δ) * Real.log T) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hl0)
  -- Hence `x (𝒦 + δ) ln T ≤ (1 - 4δ) ln T ≤ E (𝒦 + δ)`.
  have hkey : x * Real.log T * (K + δ) ≤ E * (K + δ) := by
    have : x * (K + δ) ≤ 1 - 4 * δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hl0, mul_nonneg (mul_nonneg hδ0.le hδ0.le) hl0]
  rw [lintegral_onlineCount_eq_ofReal a _]
  exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hkey (by linarith))

end Lemmas

/-- [INC-P008, Theorem `thm:main`(ii)] Under the hypotheses of `thm:main`, if `μ'_a > μ⋆ - L_a`,
then `𝒦_a ∈ (0, ∞]`, `𝒦'_a = 0`, and `liminf_{T → ∞} E[N_a(T)] / ln T ≥ 1 / 𝒦_a`.

Following the paper: the constants are `lem:constants`; if `μ⋆ = 1` the bound is `1 / ∞ = 0`;
otherwise `lem:one-horizon` with `κ' = 0` and `ε = α = δ`, and the limits in `T`, then in `δ`
(`le_liminf_of_forall_eventually`). -/
theorem lower_bound_gt {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : bestMean ν - L a < (ν' a)[id]) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0 ∧
      1 / dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  obtain ⟨hKa0, hKa, -, -, hKp0⟩ := constants hν hν' hL ha
  refine ⟨hKa0, hKp0 hμ'.le, ?_⟩
  rcases le_or_gt 1 (bestMean ν) with h1 | h1
  · -- `μ⋆ = 1`: `𝒦_a = ∞` and the bound is `0`.
    rw [Incognita.BatchedBandits.dInf_unitLaws_eq_top_of_one_le _ h1, ENNReal.div_top]
    exact zero_le
  have hfinK := (hKa.2 h1).ne
  have hka : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal := ENNReal.toReal_pos hKa0.ne' hfinK
  rw [← ENNReal.ofReal_toReal hfinK, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hka]
  have : Nonempty α := ⟨a⟩
  refine le_liminf_of_forall_eventually hka
    (tendsto_integral_onlineCount_div hπ hρ hνν' (exists_lt_of_lt_ciSup ha)) fun δ hδ ↦ ?_
  obtain ⟨κ', -, -, hκ'gt, hev⟩ := one_horizon hK hL hI hπ hνν' hρ hfin h1 ha hδ hδ
  filter_upwards [hev] with T hT
  rw [hκ'gt hμ', mul_zero, zero_add] at hT
  linarith [mul_nonneg hδ.le (Real.log_natCast_nonneg T)]

/-- [INC-P008, Theorem `thm:main`(iii)] Under the hypotheses of `thm:main`, if `μ'_a = μ⋆ - L_a`,
then `𝒦_a ∈ (0, ∞]`, `𝒦'_a = 0`, and `liminf_{T → ∞} E[N_a(T)] / ln T ≥ 1 / 𝒦_a` provided
`limsup_{T → ∞} E_{ν'}[N'^{(T)}_a] / ln T < ∞`.

Following the paper (Step 2): with `C > limsup_T x_a(T)`, `E_{ν'}[N'^{(T)}_a] ≤ C ln T` eventually;
`lem:one-horizon` with `α = δ` and `ε = δ / (C + 1)`, where `κ' ≤ 𝒦'_a + ε = ε`, bounds the source
term by `δ ln T`, and `le_liminf_of_forall_eventually` concludes. -/
theorem lower_bound_eq {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : (ν' a)[id] = bestMean ν - L a) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0 ∧
      (limsup (fun T : ℕ ↦
          (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop < ∞ →
        1 / dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
          liminf (fun T : ℕ ↦
            (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
              ENNReal.ofReal (Real.log T)) atTop) := by
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  obtain ⟨hKa0, hKa, -, -, hKp0⟩ := constants hν hν' hL ha
  have hKp := hKp0 hμ'.ge
  refine ⟨hKa0, hKp, fun hlim ↦ ?_⟩
  rcases le_or_gt 1 (bestMean ν) with h1 | h1
  · -- `μ⋆ = 1`: `𝒦_a = ∞` and the bound is `0`.
    rw [Incognita.BatchedBandits.dInf_unitLaws_eq_top_of_one_le _ h1, ENNReal.div_top]
    exact zero_le
  have hfinK := (hKa.2 h1).ne
  have hka : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal := ENNReal.toReal_pos hKa0.ne' hfinK
  rw [← ENNReal.ofReal_toReal hfinK, ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hka]
  -- `E_{ν'}[N'^{(T)}_a] ≤ C ln T` eventually, with `C = limsup_T x_a(T) + 1`.
  set C := (limsup (fun T : ℕ ↦
    (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop).toReal + 1
    with hC
  have hC0 : 0 < C := by positivity
  have hsrc : ∀ᶠ T : ℕ in atTop,
      (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal ≤ C * Real.log T := by
    have hlt : limsup (fun T : ℕ ↦ (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
        ENNReal.ofReal (Real.log T)) atTop < ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hlim.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hC0).2 (by linarith)
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    filter_upwards [eventually_lt_of_limsup_lt hlt, hlog] with T hT hlogT
    simp only [Function.comp_apply] at hlogT
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlogT).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hC0.le] at hT
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hT.le
  have : Nonempty α := ⟨a⟩
  refine le_liminf_of_forall_eventually hka
    (tendsto_integral_onlineCount_div hπ hρ hνν' (exists_lt_of_lt_ciSup ha)) fun δ hδ ↦ ?_
  -- `ε = δ / (C + 1)`, so that `C ε ≤ δ` and `ε ≤ δ`.
  have hε : 0 < δ / (C + 1) := by positivity
  have hεδ : δ / (C + 1) ≤ δ := div_le_self hδ.le (by linarith)
  have hCε : C * (δ / (C + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨κ', hκ'0, hκ'le, -, hev⟩ := one_horizon hK hL hI hπ hνν' hρ hfin h1 ha hε hδ
  rw [hKp, zero_add, ENNReal.ofReal_le_ofReal_iff hε.le] at hκ'le
  filter_upwards [hev, hsrc] with T hT hsT
  have hE0 : 0 ≤ ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hl0 := Real.log_natCast_nonneg T
  have hs : (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * κ' ≤ δ * Real.log T :=
    calc _ ≤ C * Real.log T * κ' := mul_le_mul_of_nonneg_right hsT hκ'0
      _ ≤ C * Real.log T * (δ / (C + 1)) :=
          mul_le_mul_of_nonneg_left hκ'le (mul_nonneg hC0.le hl0)
      _ = C * (δ / (C + 1)) * Real.log T := by ring
      _ ≤ δ * Real.log T := mul_le_mul_of_nonneg_right hCε hl0
  nlinarith [mul_le_mul_of_nonneg_left (show δ / (C + 1) ≤ δ from hεδ) hE0]

/-- From `ENNReal.ofReal c < 1 - K' * (S / ofReal l)` with `K' ∈ (0, ∞)` and `l > 0`, deduce
`K'.toReal * S.toReal ≤ (1 - c) * l` and `S.toReal ≤ l / K'.toReal`. -/
private lemma toReal_mul_le_of_ofReal_lt_one_sub {c : ℝ} {K' S : ℝ≥0∞}
    (hK'0 : 0 < K') (hK'top : K' ≠ ⊤) {l : ℝ} (hl : 0 < l)
    (h : ENNReal.ofReal c < 1 - K' * (S / ENNReal.ofReal l)) :
    K'.toReal * S.toReal ≤ (1 - c) * l ∧ S.toReal ≤ l / K'.toReal := by
  have hu1 : K' * (S / ENNReal.ofReal l) < 1 :=
    tsub_pos_iff_lt.1 (zero_le.trans_lt h)
  have h1sub : c ≤ 1 - (K' * (S / ENNReal.ofReal l)).toReal := by
    rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le hu1.le ENNReal.one_ne_top]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).1 h.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal hl.le] at h1sub
  have hK'r : 0 < K'.toReal := ENNReal.toReal_pos hK'0.ne' hK'top
  have h1 : K'.toReal * S.toReal ≤ (1 - c) * l := by
    have := mul_le_mul_of_nonneg_right (show K'.toReal * (S.toReal / l) ≤ 1 - c by linarith) hl.le
    rwa [mul_assoc, div_mul_cancel₀ _ hl.ne'] at this
  have h2 : K'.toReal * (S.toReal / l) < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hu1
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hl.le] at this
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀' hK'r]
  have := mul_le_mul_of_nonneg_right h2.le hl.le
  rwa [mul_assoc, div_mul_cancel₀ _ hl.ne', one_mul] at this

/-- Real-arithmetic step for `lower_bound_lt`: from the one-horizon bound, the rate `E / T < α₀`,
`log 2 ≤ α₀ log T`, and `c - η < 1 - K' (S / log T)`, deduce `x log T ≤ E`. -/
private lemma mul_log_le_of_one_horizon {c K K' x η α₀ ε κ' S E l p : ℝ}
    (hKε : 0 < K + ε) (hε : 0 ≤ ε) (hα₁ : α₀ ≤ 1) (hl : 0 ≤ l)
    (hS0 : 0 ≤ S) (hκ' : κ' ≤ K' + ε) (hp : p ≤ α₀) (hl2 : Real.log 2 ≤ α₀ * l)
    (hKS : K' * S ≤ (1 - (c - η)) * l) (hS : S ≤ l / K')
    (hmarg : η + 3 * α₀ + ε * (x + 1 / K') ≤ c - x * K)
    (h1h : (1 - p) * ((1 - α₀) * l) - Real.log 2 ≤ S * κ' + E * (K + ε)) :
    x * l ≤ E := by
  have hm : (1 - α₀) * ((1 - α₀) * l) ≤ (1 - p) * ((1 - α₀) * l) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) hl)
  have hSκ : S * κ' ≤ (1 - (c - η) + ε * (1 / K')) * l := by
    have h1 : S * κ' ≤ K' * S + ε * S := by nlinarith
    have h2 : ε * S ≤ ε * (1 / K') * l := by
      calc ε * S ≤ ε * (l / K') := mul_le_mul_of_nonneg_left hS hε
        _ = ε * (1 / K') * l := by ring
    linarith
  have hkey : x * l * (K + ε) ≤ E * (K + ε) := by
    have hcoeff : x * (K + ε) ≤ (c - η) - 3 * α₀ - ε * (1 / K') := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hl, mul_nonneg (sq_nonneg α₀) hl]
  exact le_of_mul_le_mul_right hkey hKε

/-- Passage to the `liminf` for `lower_bound_lt` [INC-P008, Theorem `thm:main`, Step 3]: from
`E(T) / T → 0` and the family of one-horizon bounds indexed by `(ε, α₀)`, deduce
`liminf (1 - K' (S(T) / ln T)) / K ≤ liminf (E(T) / ln T)` in `ℝ≥0∞`. -/
private lemma le_liminf_div_of_one_horizon {K_e Kp_e : ℝ≥0∞} {S : ℕ → ℝ≥0∞} {E : ℕ → ℝ}
    (hK0 : 0 < K_e) (hKtop : K_e ≠ ⊤) (hKp0 : 0 < Kp_e) (hKptop : Kp_e ≠ ⊤)
    (hrate : Tendsto (fun T : ℕ ↦ E T / T) atTop (𝓝 0))
    (h1h : ∀ ε > 0, ∀ α₀ > 0, ∃ κ' : ℝ, 0 ≤ κ' ∧ ENNReal.ofReal κ' ≤ Kp_e + ENNReal.ofReal ε ∧
      ∀ᶠ T : ℕ in atTop, (1 - E T / T) * ((1 - α₀) * Real.log T) - Real.log 2 ≤
        (S T).toReal * κ' + E T * (K_e.toReal + ε)) :
    (liminf (fun T : ℕ ↦ 1 - Kp_e * (S T / ENNReal.ofReal (Real.log T))) atTop) / K_e ≤
      liminf (fun T : ℕ ↦ ENNReal.ofReal (E T) / ENNReal.ofReal (Real.log T)) atTop := by
  set c_e := liminf (fun T : ℕ ↦ 1 - Kp_e * (S T / ENNReal.ofReal (Real.log T))) atTop
  rcases eq_zero_or_pos c_e with hc0 | hc_pos
  · rw [hc0, ENNReal.zero_div]; exact zero_le
  have hc_le1 : c_e ≤ 1 := liminf_le_of_le (by isBoundedDefault) fun _ hb ↦
    le_trans (Eventually.exists hb).choose_spec tsub_le_self
  have hc_top : c_e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_le1
  have hkr : 0 < K_e.toReal := ENNReal.toReal_pos hK0.ne' hKtop
  have hkpr : 0 < Kp_e.toReal := ENNReal.toReal_pos hKp0.ne' hKptop
  have hcr : 0 < c_e.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top
  have hcr1 : c_e.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hc_le1)
  rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_toReal hKtop,
    ← ENNReal.ofReal_div_of_pos hkr]
  refine P002.ofReal_le_liminf_div_log fun x hx ↦ ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · exact Eventually.of_forall fun T ↦ by
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx0 (Real.log_natCast_nonneg T))]
      exact zero_le
  have hg : 0 < c_e.toReal - x * K_e.toReal := by rw [lt_div_iff₀ hkr] at hx; linarith
  let g := c_e.toReal - x * K_e.toReal
  let η := min (c_e.toReal / 2) (g / 4)
  let α₀ := g / 12
  let ε := g / (4 * (x + 1 / Kp_e.toReal))
  have hα₀ : 0 < α₀ := by positivity
  have hε : 0 < ε := by positivity
  obtain ⟨κ', hκ'0, hκ'le, hev⟩ := h1h ε hε α₀ hα₀
  have hκ'r : κ' ≤ Kp_e.toReal + ε := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKptop, ENNReal.ofReal_ne_top⟩) hκ'le
    rwa [ENNReal.toReal_ofReal hκ'0, ENNReal.toReal_add hKptop ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at this
  have hc_lt : ENNReal.ofReal (c_e.toReal - η) < c_e := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hcr).2
      (by linarith [lt_min (by positivity : 0 < c_e.toReal / 2) (by positivity : 0 < g / 4)])
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 (Real.log 2 / α₀))
  filter_upwards [hev, eventually_lt_of_lt_liminf hc_lt, (tendsto_order.1 hrate).2 α₀ hα₀, hlog]
    with T hT hcT hrT hlogT
  simp only [Function.comp_apply] at hlogT
  have hlpos : 0 < Real.log T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hlogT)
  have hl2 : Real.log 2 ≤ α₀ * Real.log T := (div_le_iff₀' hα₀).1 ((le_max_right _ _).trans hlogT)
  obtain ⟨hKS, hS⟩ := toReal_mul_le_of_ofReal_lt_one_sub hKp0 hKptop hlpos hcT
  have hmarg : η + 3 * α₀ + ε * (x + 1 / Kp_e.toReal) ≤ c_e.toReal - x * K_e.toReal := by
    have hεmul : ε * (x + 1 / Kp_e.toReal) = g / 4 := by
      have : 0 < x + 1 / Kp_e.toReal := by positivity
      dsimp only [ε]; field_simp
    have hηle : η ≤ g / 4 := min_le_right _ _
    dsimp only [α₀] at *; linarith
  exact ENNReal.ofReal_le_ofReal (mul_log_le_of_one_horizon (by positivity) hε.le
    (by dsimp only [α₀, g]; nlinarith [mul_pos hx0 hkr]) hlpos.le ENNReal.toReal_nonneg hκ'r
    hrT.le hl2 hKS hS hmarg hT)

/-- [INC-P008, Theorem `thm:main`(i)] Under the hypotheses of `thm:main`, if `μ'_a < μ⋆ - L_a`,
then `𝒦_a ∈ (0, ∞]`, `𝒦'_a ∈ (0, ∞)`, and
`liminf_{T → ∞} E[N_a(T)] / ln T ≥ (1 / 𝒦_a) liminf_{T → ∞} (1 - 𝒦'_a E_{ν'}[N'^{(T)}_a] / ln T)_+`.

Following the paper (Step 3): if `μ⋆ = 1` or `c = 0` the bound is `0`; otherwise, for any
`x < c / 𝒦_a`, eventually `1 - 𝒦'_a x_a(T) > c - η > 0`, which bounds both `𝒦'_a x_a(T)` and
`x_a(T) < 1 / 𝒦'_a`, and `lem:one-horizon` with small `α, ε` yields `x ln T ≤ E[N_a(T)]`. -/
theorem lower_bound_lt {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hμ' : (ν' a)[id] < bestMean ν - L a) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      0 < dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞ ∧
      (liminf (fun T : ℕ ↦
          1 - dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) *
            ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
              ENNReal.ofReal (Real.log T))) atTop) /
        dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  obtain ⟨hKa0, hKa, hKp_top, hKp0, -⟩ := constants hν hν' hL ha
  have hKp_pos := hKp0 hμ'
  refine ⟨hKa0, hKp_pos, hKp_top.lt_top, ?_⟩
  rcases le_or_gt 1 (bestMean ν) with h1 | h1
  · rw [Incognita.BatchedBandits.dInf_unitLaws_eq_top_of_one_le _ h1, ENNReal.div_top]
    exact zero_le
  have : Nonempty α := ⟨a⟩
  simpa only [lintegral_onlineCount_eq_ofReal a _] using
    le_liminf_div_of_one_horizon hKa0 (hKa.2 h1).ne hKp_pos hKp_top
      (tendsto_integral_onlineCount_div hπ hρ hνν' (exists_lt_of_lt_ciSup ha))
      fun ε hε α₀ hα₀ ↦ by
        obtain ⟨κ', hκ'0, hκ'le, -, hev⟩ := one_horizon hK hL hI hπ hνν' hρ hfin h1 ha hε hα₀
        exact ⟨κ', hκ'0, hκ'le, hev⟩

end Incognita.P008
