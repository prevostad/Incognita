/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftCompact

/-! # P002: the threshold of `o(log T)` for the mean gap, `W₁` and total variation

Proofs of [INC-P002, prop:threshold (a)] (`threshold_iff`), [INC-P002, prop:threshold (b)]
(`threshold_mean_w1`) and [INC-P002, prop:threshold (c)] (`threshold_tv`), from
`Incognita.TransferBandits.LawDriftCompact` and `Incognita.TransferBandits.LawDriftReach` with
`x_max = S.max' hSne`; and of the attainment of the extrema of the proposition: `ω_d` and `G^d`
(`threshold_attained`), and the maximum over the moved masses of (c) (`threshold_tv_attained`).

The hypotheses `K ≥ 2` (`_hK`) and `|S| ≥ 2` (`_hS2`) are not used. For `threshold_mean_w1` and
`threshold_tv`, the instances being carried by `S` (`_hν`, `_hν'`) and `μ_a < μ⋆` (`_ha`) are not
used; `threshold_tv` does not use `S ⊆ [0,1]` (`_hS`), `L > 0` (`_hL`) nor `μ⋆ < x_max` (`_hmax`)
either (the identity holds for every budget, the two sets being empty for a negative one).
`threshold_mean_w1` uses only `L_a ≥ 0` and `μ⋆ ≤ x_max`. `threshold_attained` does not use
`S ⊆ [0,1]` nor `μ_a < μ⋆`, and needs only `L_a ≥ 0` and `μ⋆ ≤ x_max`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, prop:threshold (a)] `D^d_a(c) = 0` if and only if `c G^d ≥ 1`. -/
theorem threshold_iff
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    ∀ c : ℝ, 0 ≤ c →
      (armConstant (𝓕) L ν ν' a c = 0 ↔
        1 ≤ ENNReal.ofReal c * thresholdKL 𝓕 (L a) (lawVec S (ν' a)) (bestMean ν)) := by
  intro c hc
  have := hν.1
  have := hν'.1
  have hr := lawVec_mem_probVecs (hν.2 a)
  have hr' := lawVec_mem_probVecs (hν'.2 a)
  have hy₁ : ((⟨S.max' hSne, S.max'_mem hSne⟩ : S) : ℝ) = S.max' hSne := rfl
  exact driftConstant_eq_zero_iff hS hy₁ h𝓕 (hL a).le hr hr'
    (by rw [← integral_id_eq_vecMean (hν.2 a)]; exact ha) hmax hc

/-- [INC-P002, prop:threshold (b)] For the mean gap and `W₁`, `ω_d(q') = min(L_a, x_max - m(q'))`
and `G^d = K'_0`. -/
theorem threshold_mean_w1
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (_hν : ν ∈ supportBandits S α)
    (_hν' : ν' ∈ supportBandits S α) {a : α} (_ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) :
    (∀ q' ∈ probVecs S,
        reachGain (meanClass S) (L a) q' = min (L a) (S.max' hSne - vecMean q')) ∧
      thresholdKL (meanClass S) (L a) (lawVec S (ν' a)) (bestMean ν) =
        vecKs S (lawVec S (ν' a)) (bestMean ν - L a) ∧
      (∀ q' ∈ probVecs S,
        reachGain (w1Class S) (L a) q' = min (L a) (S.max' hSne - vecMean q')) ∧
      thresholdKL (w1Class S) (L a) (lawVec S (ν' a)) (bestMean ν) =
        vecKs S (lawVec S (ν' a)) (bestMean ν - L a) := by
  have hSb : ∀ y ∈ S, y ≤ S.max' hSne := fun y hy ↦ S.le_max' y hy
  have hmean : ∀ q' ∈ probVecs S,
      reachGain (meanClass S) (L a) q' = min (L a) (S.max' hSne - vecMean q') :=
    fun _ hq' ↦ reachGain_meanClass hSb (y₁ := ⟨_, S.max'_mem hSne⟩) rfl (hL a).le hq'
  have hw1 : ∀ q' ∈ probVecs S,
      reachGain (w1Class S) (L a) q' = min (L a) (S.max' hSne - vecMean q') :=
    fun _ hq' ↦ reachGain_w1Class hS hSb (y₁ := ⟨_, S.max'_mem hSne⟩) rfl (hL a).le hq'
  exact ⟨hmean, thresholdKL_eq_vecKs hmax.le hmean _, hw1, thresholdKL_eq_vecKs hmax.le hw1 _⟩

/-- [INC-P002, prop:threshold (c)] For total variation, `ω_TV(q')` is the largest gain of mean of a
mass at most `L_a` taken under `q'` and moved to `x_max`. -/
theorem threshold_tv
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (_hν : ν ∈ supportBandits S α)
    (_hν' : ν' ∈ supportBandits S α) {a : α} (_ha : (ν a)[id] < bestMean ν)
    (_hmax : bestMean ν < S.max' hSne) :
    ∀ q' ∈ probVecs S, reachGain (tvClass S) (L a) q' =
      sSup {m | ∃ w : S → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ q' y) ∧ ∑ y, w y ≤ L a ∧
        m = ∑ y, w y * (S.max' hSne - y)} :=
  fun _ hq' ↦ reachGain_tvClass (fun y hy ↦ S.le_max' y hy) (y₁ := ⟨_, S.max'_mem hSne⟩) rfl hq'

/-- [INC-P002, prop:threshold, the definitions of `ω_d` and `G^d`] The maximum `ω_d(q')` is attained
for every `q' ∈ 𝒫_S` (`exists_reachGain_eq`), and the minimum `G^d` is attained: a minimiser
`(q, q')` of the programme `J(0, 1; μ⋆) = G^d` gives `q'`. -/
theorem threshold_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (_hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (_ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    (∀ q' ∈ probVecs S,
        IsGreatest {m | ∃ q ∈ probVecs S, ipm 𝓕 q q' ≤ L a ∧ m = vecMean q - vecMean q'}
          (reachGain 𝓕 (L a) q')) ∧
      IsLeast {k | ∃ q' ∈ probVecs S, bestMean ν ≤ vecMean q' + reachGain 𝓕 (L a) q' ∧
          k = vecKL (lawVec S (ν' a)) q'}
        (thresholdKL 𝓕 (L a) (lawVec S (ν' a)) (bestMean ν)) := by
  have := hν.1
  have := hν'.1
  have hl := (hL a).le
  refine ⟨fun q' hq' ↦ ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hd, heq, hle⟩ := exists_reachGain_eq h𝓕 hl hq'
    exact ⟨⟨q, hq, hd, heq.symm⟩, by rintro _ ⟨q₁, hq₁, hd₁, rfl⟩; exact hle q₁ hq₁ hd₁⟩
  · -- `G^d = J(0, 1; μ⋆)`, whose minimum over the pairs is attained
    have hne : (altPairs 𝓕 (L a) (bestMean ν)).Nonempty :=
      ⟨(Pi.single ⟨_, S.max'_mem hSne⟩ 1, Pi.single ⟨_, S.max'_mem hSne⟩ 1),
        single_mem_probVecs _, single_mem_probVecs _,
        by rw [vecMean_single, one_mul]; exact hmax.le, by rw [ipm_self]; exact hl⟩
    obtain ⟨p, ⟨hq, hq', hμ, hd⟩, hp⟩ := exists_programme_eq h𝓕 hne
      (lawVec_mem_probVecs (hν.2 a)) (lawVec_mem_probVecs (hν'.2 a)) 0 1
    rw [programme_zero_eq_mul_thresholdKL h𝓕 hl hne, ENNReal.ofReal_zero, zero_mul, zero_add,
      ENNReal.ofReal_one, one_mul, one_mul] at hp
    obtain ⟨-, -, -, -, hle⟩ := exists_reachGain_eq h𝓕 hl hq'
    exact ⟨p.2, hq', by linarith [hle p.1 hq hd], hp⟩
  · rintro _ ⟨q', hq', hμ, rfl⟩
    exact thresholdKL_le hq' hμ

/-- [INC-P002, prop:threshold (c), the maximum] For total variation, some weights `0 ≤ w ≤ q'` with
`∑_y w(y) ≤ L_a` attain `ω_TV(q')`: the set of these weights is compact, and `ω_TV(q')` is the
supremum of `∑_y w(y)(x_max - y)` over it (`threshold_tv`). -/
theorem threshold_tv_attained
    {α : Type*} [Fintype α] [MeasurableSpace α] (hK : 2 ≤ Fintype.card α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) :
    ∀ q' ∈ probVecs S,
      IsGreatest {m | ∃ w : S → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ q' y) ∧ ∑ y, w y ≤ L a ∧
          m = ∑ y, w y * (S.max' hSne - y)}
        (reachGain (tvClass S) (L a) q') := by
  intro q' hq'
  rw [threshold_tv hK hS hS2 hSne hL hν hν' ha hmax q' hq']
  -- the set of the gains is the image of a compact set of weights by a continuous map
  have himage : {m | ∃ w : S → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ q' y) ∧ ∑ y, w y ≤ L a ∧
      m = ∑ y, w y * (S.max' hSne - y)} =
      (fun w : S → ℝ ↦ ∑ y, w y * (S.max' hSne - y)) ''
        (Set.Icc 0 q' ∩ {w | ∑ y, w y ≤ L a}) := by
    ext m
    constructor
    · rintro ⟨w, hw, hwl, rfl⟩
      exact ⟨w, ⟨⟨fun y ↦ (hw y).1, fun y ↦ (hw y).2⟩, hwl⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwl⟩, rfl⟩
      exact ⟨w, fun y ↦ ⟨hw.1 y, hw.2 y⟩, hwl, rfl⟩
  rw [himage]
  refine ((isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)).image
    (by fun_prop)).isGreatest_sSup (Set.Nonempty.image _ ⟨0, ⟨le_rfl, hq'.1⟩, ?_⟩)
  simpa using (hL a).le

end Incognita.P002
