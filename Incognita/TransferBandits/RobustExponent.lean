/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer
public import LMLExplore.InformationTheory.KullbackLeibler.Cond

/-! # The exact regret exponents of the robust learners

The objects of the appendix "The exact exponents" of [INC-P021] (paper
`P021-price-of-unknown-drift`). The instance `(ν, ν')` has the single best arm `k` (the paper's arm
`1`), and `m` is the second best mean (the paper's `μ_(2)`).

## Conventions

* `𝒦_inf` is `dInf unitLaws`, as in `Incognita.TransferBandits.RobustProfile`.
* The ratio `r` is in `[0, ∞]`, where an infinite divergence needs no convention. The exponents read
  it in `ℝ`; it is finite when `ν_k([0, m)) > 0` (`lowStartRatio_ne_top`), which [INC-P021] assumes.
* In `Γ_u` the supremum is over the source laws `P'` at a finite divergence of `Q = ν'_k`. The
  other ones have the value `-∞` in the paper, since `c_i > 0`.

## Main definitions

* `lowStartRatio P₁ m`: the ratio `r` of [INC-P021, eq:r].
* `HasLargeSourceBound ν' ρ ν π k m b`: the hypothesis of [INC-P021, thm:exponent (i)].
* `remainingEvidence f m c u P'` (`ℰ_u(P')`), `logExponentAt f m c r Q u` (`Γ_u`) and
  `logExponent f m c r Q` (`Γ^log`): [INC-P021, eq:Eu and eq:Gammau].
* `HasLogSourceBound β ν' ρ ν π k m c`: the property [INC-P021, eq:has].

## Main statements

* `one_le_lowStartRatio`, `lowStartRatio_ne_top`: `r ∈ [1, ∞)`.
* `robustConstant_eq_remainingEvidence` (known case): `𝒦_a D_a(c)` is `ℰ_1` at the source laws of
  `a`. `remainingEvidence_mem_Icc`: `ℰ_u(P') ∈ [0, 1]`.
* `logExponentAt_zero` (`Γ_0 = 0`), `logExponentAt_le` (`Γ_u ≤ u`), `logExponent_mem_Icc`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-! ### The ratio of the two costs -/

/-- The **ratio `r`** of [INC-P021, eq:r], for the law `P₁` of the best arm and the level `m`: the
infimum of `KL(P, P₁) / 𝒦_inf(P, m)` over the laws `P` on `[0, 1]` of mean `< m`. For `m < 1` the
denominators are in `(0, ∞)`. -/
noncomputable def lowStartRatio (P₁ : Measure ℝ) (m : ℝ) : ℝ≥0∞ :=
  ⨅ P ∈ {P ∈ unitLaws | P[id] < m}, klDiv P P₁ / dInf unitLaws P m

/-- `0 < 𝒦_inf(P, m)` for a law `P` on `[0, 1]` of mean below `m ≤ 1`. -/
lemma dInf_unitLaws_pos {P : Measure ℝ} (hP : P ∈ unitLaws) {m : ℝ} (hPm : P[id] < m)
    (hm : m ≤ 1) : 0 < dInf unitLaws P m := by
  have h0 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h ↦ hPm.ne ?_)
    (BatchedBandits.klBer_le_dInf_unitLaws hP hPm.le)
  exact (LMLExplore.klBer_eq_zero_iff h0 ⟨h0.1.trans hPm.le, hm⟩).1 h

/-- The ratio is at least `1` when the law of the best arm has a mean above the level
[INC-P021, eq:r]. -/
lemma one_le_lowStartRatio {P₁ : Measure ℝ} (hP₁ : P₁ ∈ unitLaws) {m : ℝ} (hm : m < P₁[id]) :
    1 ≤ lowStartRatio P₁ m := by
  have hm1 : m < 1 := hm.trans_le (BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP₁).2
  refine le_iInf₂ fun P hP ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (dInf_unitLaws_pos hP.1 hP.2 hm1.le).ne')
    (.inl (BatchedBandits.dInf_unitLaws_ne_top hP.1 hm1)), one_mul]
  exact dInf_le hP₁ hm

/-- The ratio is finite when the best arm can give a value below the level: the law `P₁` conditioned
on `[0, m)` shows it [INC-P021, eq:r]. -/
lemma lowStartRatio_ne_top {P₁ : Measure ℝ} (hP₁ : P₁ ∈ unitLaws) {m : ℝ}
    (hlow : P₁ (Set.Ico 0 m) ≠ 0) (hm : m ≤ 1) : lowStartRatio P₁ m ≠ ∞ := by
  have := hP₁.1
  have hP := cond_isProbabilityMeasure hlow
  have hmem : ∀ᵐ x ∂(P₁[|Set.Ico 0 m]), x ∈ Set.Ico 0 m := ae_cond_mem measurableSet_Ico
  have h1 : P₁[|Set.Ico 0 m] ∈ unitLaws :=
    ⟨hP, hmem.mono fun x hx ↦ ⟨hx.1, hx.2.le.trans hm⟩⟩
  have hint : Integrable id (P₁[|Set.Ico 0 m]) := .of_mem_Icc 0 1 aemeasurable_id h1.2
  have h2 : (P₁[|Set.Ico 0 m])[id] < m := by
    have h3 : 0 < ∫ x, (m - id x) ∂(P₁[|Set.Ico 0 m]) := by
      refine (integral_pos_iff_support_of_nonneg_ae (hmem.mono fun x hx ↦ sub_nonneg.2 hx.2.le)
        ((integrable_const m).sub hint)).2 ?_
      refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico 0 m) fun x hx ↦ (sub_pos.2 hx.2).ne')
      rw [(prob_compl_eq_zero_iff measurableSet_Ico).1 hmem]
      exact one_pos
    rw [integral_sub (integrable_const m) hint, integral_const, probReal_univ, one_smul] at h3
    exact sub_pos.1 h3
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top (fun h ↦ ?_) (dInf_unitLaws_pos h1 h2 hm).ne')
    (iInf₂_le _ ⟨h1, h2⟩)
  have h4 := klDiv_cond_le hlow
  rw [h, EReal.coe_ennreal_top, top_le_iff, ENNReal.log_eq_top_iff, ENNReal.inv_eq_top] at h4
  exact hlow h4

/-! ### A learner that leaves the arm quickly, with large sources -/

section Bounds

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ]

/-- The **hypothesis of [INC-P021, thm:exponent (i)]** on a learner `π`: under each instance
obtained from `(ν, ν')` by replacing `ν_k` by a law `P` on `[0, 1]` with `m(P) < m` and
`KL(P, ν_k) < ∞`, and for every `ε > 0`, the probability that
`N_k(T) ≤ ((1 - b)/𝒦_inf(P, m) + ε) log T` tends to `1`. The modified instance is `νt`, and
`P = νt k`. -/
def HasLargeSourceBound (ν' : Kernel (α × σ) ℝ) (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ)
    (ν : Kernel α ℝ) (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) (k : α) (m b : ℝ) : Prop :=
  ∀ νt ∈ unitBandits α, (∀ j, j ≠ k → νt j = ν j) → (νt k)[id] < m → klDiv (νt k) (ν k) < ∞ →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ νt π T
      {x | (onlineCount k x.2 : ℝ) ≤
        ((1 - b) / (dInf unitLaws (νt k) m).toReal + ε) * Real.log T}) atTop (𝓝 1)

/-- The **property [INC-P021, eq:has]** of a learner `π`, for sources of size `c log T`: under each
instance obtained from `(ν, ν')` by replacing `ν_k` and the `ν'_{k,i}` by laws on `[0, 1]` at a
finite divergence, with `m(P) < m` for the law `P` of `k`, and for every `ε > 0`, the probability
that `N_k(T) ≤ (D_k(c) + ε) log T` tends to `1`. The modified instance is `(νt, νt')`, and `D_k` is
its constant. -/
def HasLogSourceBound [Fintype σ] (β : α → (σ → ℝ) → ℝ) (ν' : Kernel (α × σ) ℝ)
    (ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ) (ν : Kernel α ℝ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) (k : α) (m : ℝ) (c : σ → ℝ) : Prop :=
  ∀ νt ∈ unitBandits α, ∀ νt' ∈ unitBandits (α × σ), (∀ j, j ≠ k → νt j = ν j) →
    (∀ j, j ≠ k → ∀ i, νt' (j, i) = ν' (j, i)) → (νt k)[id] < m → klDiv (νt k) (ν k) < ∞ →
    (∀ i, klDiv (νt' (k, i)) (ν' (k, i)) < ∞) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame νt' ρ νt π T
      {x | (onlineCount k x.2 : ℝ) ≤ (robustConstant β νt νt' k c + ε) * Real.log T}) atTop (𝓝 1)

end Bounds

/-! ### Sources of logarithmic size -/

variable {σ : Type*} [Fintype σ]

/-- The **evidence that remains to be found** `ℰ_u(P') = sup_{s ∈ [0, m]^σ} {u (1 - f(m - s)) -
∑_i c_i 𝒦_inf(P'_i, s_i)}` [INC-P021, eq:Eu], with `f = β_k`: when the sources of `k` look like
`P'`, `ℰ_u(P') log T` is the evidence that Robust-Transfer still wants against `k` at the round
`T^u`. -/
noncomputable def remainingEvidence (f : (σ → ℝ) → ℝ) (m : ℝ) (c : σ → ℝ) (u : ℝ)
    (P' : σ → Measure ℝ) : ℝ :=
  sSup ((fun s : σ → ℝ ↦ u * (1 - f (fun i ↦ m - s i)) -
    ∑ i, c i * (dInf unitLaws (P' i) (s i)).toReal) '' Set.Icc 0 fun _ ↦ m)

/-- The exponent `Γ_u = sup_{P'} {u - r ℰ_u(P') - ∑_i c_i KL(P'_i, Q_i)}` [INC-P021, eq:Gammau],
with `Q_i = ν'_{k,i}`: the supremum is over the families of laws on `[0, 1]` at a finite divergence
of `Q`. -/
noncomputable def logExponentAt (f : (σ → ℝ) → ℝ) (m : ℝ) (c : σ → ℝ) (r : ℝ) (Q : σ → Measure ℝ)
    (u : ℝ) : ℝ :=
  sSup ((fun P' : σ → Measure ℝ ↦ u - r * remainingEvidence f m c u P' -
    ∑ i, c i * (klDiv (P' i) (Q i)).toReal) ''
      {P' | ∀ i, P' i ∈ unitLaws ∧ klDiv (P' i) (Q i) ≠ ∞})

/-- The exponent `Γ^log = sup_{u ∈ [0, 1]} Γ_u` of Robust-Transfer with sources of size `c log T`
[INC-P021, eq:Gammau and thm:logsize]. -/
noncomputable def logExponent (f : (σ → ℝ) → ℝ) (m : ℝ) (c : σ → ℝ) (r : ℝ) (Q : σ → Measure ℝ) :
    ℝ :=
  sSup (logExponentAt f m c r Q '' Set.Icc 0 1)

/-- Known case [INC-P021, def:constant]: `𝒦_a D_a(c)` is `ℰ_1` at the source laws of `a`. -/
lemma robustConstant_eq_remainingEvidence {α : Type*} [MeasurableSpace α] [MeasurableSpace σ]
    (β : α → (σ → ℝ) → ℝ) (ν : Kernel α ℝ) (ν' : Kernel (α × σ) ℝ) (a : α) (c : σ → ℝ) :
    robustConstant β ν ν' a c = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      remainingEvidence (β a) (bestMean ν) c 1 fun i ↦ ν' (a, i) := by
  simp only [robustConstant, remainingEvidence, one_mul]

variable {f : (σ → ℝ) → ℝ} {m u : ℝ} {c : σ → ℝ} {P' : σ → Measure ℝ}

/-- `ℰ_u(P') ∈ [0, u]`, so `ℰ_u(P') ∈ [0, 1]` for `u ≤ 1` [INC-P021, eq:Eu]. -/
lemma remainingEvidence_mem_Icc (hf : ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, f z ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c) (hu : 0 ≤ u) (hP' : ∀ i, P' i ∈ unitLaws) :
    remainingEvidence f m c u P' ∈ Set.Icc 0 u := by
  have hle : ∀ x ∈ (fun s : σ → ℝ ↦ u * (1 - f (fun i ↦ m - s i)) -
      ∑ i, c i * (dInf unitLaws (P' i) (s i)).toReal) '' Set.Icc 0 fun _ ↦ m, x ≤ u := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := mul_nonneg hu (hf _ (sub_mem_Icc_of_mem_Icc hm.2 hs)).1
    have h2 : 0 ≤ ∑ i, c i * (dInf unitLaws (P' i) (s i)).toReal :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
    dsimp only
    linarith
  have h0 : (0 : σ → ℝ) ∈ Set.Icc 0 fun _ ↦ m := ⟨le_rfl, fun _ ↦ hm.1⟩
  refine ⟨le_csSup_of_le ⟨u, hle⟩ ⟨0, h0, rfl⟩ ?_, csSup_le ⟨_, 0, h0, rfl⟩ hle⟩
  simp only [Pi.zero_apply, dInf_unitLaws_zero (hP' _), ENNReal.toReal_zero, mul_zero,
    Finset.sum_const_zero, sub_zero]
  have h3 := (hf _ (sub_mem_Icc_of_mem_Icc hm.2 h0)).2
  simp only [Pi.zero_apply, sub_zero] at h3
  exact mul_nonneg hu (sub_nonneg.2 h3)

section Exponent

variable {r : ℝ} {Q : σ → Measure ℝ}
  (hf : ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, f z ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1)
  (hc : 0 ≤ c) (hr : 0 ≤ r) (hQ : ∀ i, Q i ∈ unitLaws)

omit [Fintype σ] in
include hQ in
private lemma logExponentAt_nonempty : {P' : σ → Measure ℝ |
    ∀ i, P' i ∈ unitLaws ∧ klDiv (P' i) (Q i) ≠ ∞}.Nonempty :=
  ⟨Q, fun i ↦ ⟨hQ i, by have := (hQ i).1; simp⟩⟩

include hf hm hc hr

private lemma le_of_mem_logExponentAt (hu : 0 ≤ u) : ∀ x ∈ (fun P' : σ → Measure ℝ ↦
    u - r * remainingEvidence f m c u P' - ∑ i, c i * (klDiv (P' i) (Q i)).toReal) ''
      {P' | ∀ i, P' i ∈ unitLaws ∧ klDiv (P' i) (Q i) ≠ ∞}, x ≤ u := by
  rintro _ ⟨P', hP', rfl⟩
  have h1 := mul_nonneg hr (remainingEvidence_mem_Icc hf hm hc hu fun i ↦ (hP' i).1).1
  have h2 : 0 ≤ ∑ i, c i * (klDiv (P' i) (Q i)).toReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
  dsimp only
  linarith

include hQ

/-- `Γ_u ≤ u`: the supremum in `Γ_u` is that of a nonempty set bounded above. -/
lemma logExponentAt_le (hu : 0 ≤ u) : logExponentAt f m c r Q u ≤ u :=
  csSup_le ((logExponentAt_nonempty hQ).image _)
    (le_of_mem_logExponentAt hf hm hc hr hu)

/-- Limit case [INC-P021, after eq:Gammau]: `Γ_0 = 0`. -/
lemma logExponentAt_zero : logExponentAt f m c r Q 0 = 0 := by
  refine le_antisymm (logExponentAt_le hf hm hc hr hQ le_rfl)
    (le_csSup ⟨0, le_of_mem_logExponentAt hf hm hc hr le_rfl⟩
      ⟨Q, fun i ↦ ⟨hQ i, by have := (hQ i).1; simp⟩, ?_⟩)
  have h := remainingEvidence_mem_Icc hf hm hc le_rfl hQ
  have h2 : ∀ i, klDiv (Q i) (Q i) = 0 := fun i ↦ by have := (hQ i).1; simp
  simp [le_antisymm h.2 h.1, h2]

/-- `Γ^log ∈ [0, 1]`; in particular `Γ^log ≥ Γ_0 = 0` [INC-P021, after eq:Gammau]. -/
lemma logExponent_mem_Icc : logExponent f m c r Q ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : ∀ x ∈ logExponentAt f m c r Q '' Set.Icc 0 1, x ≤ 1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact (logExponentAt_le hf hm hc hr hQ hu.1).trans hu.2
  have h0 : (0 : ℝ) ∈ logExponentAt f m c r Q '' Set.Icc 0 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, logExponentAt_zero hf hm hc hr hQ⟩
  exact ⟨le_csSup ⟨1, hle⟩ h0, csSup_le ⟨0, h0⟩ hle⟩

end Exponent

end Incognita.TransferBandits
