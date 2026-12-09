/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P008.LowerBound

/-! # P008: the appendix lemmas

Proofs of the frozen statements of the appendix lemmas of [INC-P008], each from the helper lemma
that the proof of `thm:main` already uses, in the form of the frozen statement.

## Main statements

* `kl_ber_lower_bound`: [INC-P008, Lemma `lem:kl`].
* `window_alternative`: [INC-P008, Lemma `lem:window`].
* `alternative_in_drift_set`: [INC-P008, Lemma `lem:alternative`].
* `consistency_rate_target`, `consistency_rate_alt`: [INC-P008, Lemma `lem:rate`].
* `kinf_constants`: [INC-P008, Lemma `lem:constants`].
* `one_horizon_bound`: [INC-P008, Lemma `lem:one-horizon`].

The two items of [INC-P008, Lemma `lem:positive-part`] are in `Incognita.P008.PositivePart`.
The hypotheses of a frozen signature that a proof does not use (`K ≥ 2` in most of them, and
`c < 1` in `consistency_rate_alt`) are named with a leading `_`: the type is the frozen one up to
binder names.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P008

/-- [INC-P008, Lemma `lem:kl`] For all `p, q ∈ [0, 1]`,
`kl(p, q) ≥ (1 - p) ln(1 / (1 - q)) - ln 2`, with `ln(1 / 0) := ∞` and `0 · ∞ := 0`, in `EReal`. -/
theorem kl_ber_lower_bound {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ -
      (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal) :=
  ereal_mul_log_sub_log_two_le_klBer hp hq

/-- [INC-P008, Lemma `lem:window`] Let `P ∈ 𝒫` and `m(P) ≤ μ < 1`, `η > 0`, `ε > 0`. There is
`Q ∈ 𝒫` with `μ < m(Q) < μ + η` and `KL(P, Q) ≤ 𝒦_inf(P, μ) + ε`. -/
theorem window_alternative {P : Measure ℝ} (hP : P ∈ Incognita.BatchedBandits.unitLaws)
    {μ : ℝ} (hPμ : P[id] ≤ μ) (hμ : μ < 1) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ Q ∈ Incognita.BatchedBandits.unitLaws, μ < Q[id] ∧ Q[id] < μ + η ∧
      klDiv P Q ≤ dInf Incognita.BatchedBandits.unitLaws P μ + ENNReal.ofReal ε :=
  exists_window hP hPμ hμ hη hε

/-- [INC-P008, Lemma `lem:alternative`] Let `ℐ` be one of the four drift sets, `(ν, ν') ∈ ℐ` with
`μ⋆ < 1`, `a` a suboptimal arm of `ν` and `ε > 0`. There is a pair `(ν₂, ν₂') ∈ ℐ` of laws on
`[0, 1]` at `a`, agreeing with `(ν, ν')` outside `a`, with `m(ν₂_a) > μ⋆` (so every arm `k ≠ a` is
suboptimal for `ν₂`), `KL(ν_a, ν₂_a) ≤ 𝒦_inf(ν_a, μ⋆) + ε`,
`KL(ν'_a, ν₂'_a) ≤ 𝒦_inf(ν'_a, μ⋆ - L_a) + ε`, and `ν₂'_a = ν'_a` if `μ'_a > μ⋆ - L_a`.

From `exists_alternative`; the suboptimality of `k ≠ a` under `ν₂` follows from
`m(ν₂_k) < m(ν₂_a) ≤ bestMean ν₂`. -/
theorem alternative_in_drift_set {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (h1 : bestMean ν < 1)
    {a : α} (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν₂ ν₂' : Kernel α ℝ,
      ν₂ a ∈ Incognita.BatchedBandits.unitLaws ∧
      ν₂' a ∈ Incognita.BatchedBandits.unitLaws ∧
      (∀ k, k ≠ a → ν₂ k = ν k ∧ ν₂' k = ν' k) ∧
      (ν₂, ν₂') ∈ I ∧
      bestMean ν < (ν₂ a)[id] ∧
      (∀ k, k ≠ a → (ν₂ k)[id] < bestMean ν₂) ∧
      klDiv (ν a) (ν₂ a) ≤ dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) +
        ENNReal.ofReal ε ∧
      klDiv (ν' a) (ν₂' a) ≤ dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) +
        ENNReal.ofReal ε ∧
      (bestMean ν - L a < (ν' a)[id] → ν₂' a = ν' a) := by
  obtain ⟨ν₂, ν₂', h₂, hdiff, hmean, hopt, hKL, hKL', hd⟩ :=
    exists_alternative hL hI hνν' h1 ha hε
  obtain ⟨hν₂, hν₂'⟩ := mem_unitBandits_of_mem hI h₂
  exact ⟨ν₂, ν₂', Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν₂ a,
    Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν₂' a, hdiff, h₂, hmean,
    fun k hk ↦ (hopt k hk).trans_le (integral_id_le_bestMean ν₂ a), hKL, hKL', hd⟩

/-- [INC-P008, Lemma `lem:rate`, first claim] If `π ∈ 𝒞(ℐ)`, `(ν, ν') ∈ ℐ` and `a` is suboptimal
for `ν`, then `E_{ν',ρ,ν,π}[N_a(T)] / T → 0`.

The hypotheses `K ≥ 2`, `ℐ ⊆ 𝒫^K × 𝒫^K` and `[MeasurableSingletonClass α]` are not used; the
signature is the frozen one (unused hypotheses are named `_hK`, `_hI`). -/
@[nolint unusedArguments]
theorem consistency_rate_target {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {I : Set (Kernel α ℝ × Kernel α ℝ)} (_hI : I ⊆ unitBandits α ×ˢ unitBandits α)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (a : α) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦
      (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0) :=
  have : Nonempty α := ⟨a⟩
  tendsto_integral_onlineCount_div hπ hρ hνν' (exists_lt_of_lt_ciSup ha)

/-- [INC-P008, Lemma `lem:rate`, second claim] If `π ∈ 𝒞(ℐ)`, `(ν₂, ν₂') ∈ ℐ` and every arm
`k ≠ a` is suboptimal for `ν₂`, then for every `c ∈ (0, 1)` there is `T₀` with
`ln(T / ∑_{k ≠ a} E₂[N_k(T)]) ≥ (1 - c) ln T` for every `T ≥ T₀`.

From `eventually_log_div_sum_ge`: the best mean of `ν₂` is attained at some arm, which is `a`
since every other arm is suboptimal. -/
theorem consistency_rate_alt {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    {I : Set (Kernel α ℝ × Kernel α ℝ)} (hI : I ⊆ unitBandits α ×ˢ unitBandits α)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (a : α) {ν₂ ν₂' : Kernel α ℝ} (h₂ : (ν₂, ν₂') ∈ I)
    (hopt : ∀ k, k ≠ a → (ν₂ k)[id] < bestMean ν₂)
    {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      (((1 - c) * Real.log T : ℝ) : EReal) ≤
        ENNReal.log ((T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a,
          ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' (ρ T) ν₂ π T)) := by
  have : Nonempty α := ⟨a⟩
  -- The best mean of `ν₂` is the mean of `a`.
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν₂ k)[id])
  have hba : b = a := by
    by_contra h
    exact (hopt b h).ne hb
  subst hba
  have hopt' : ∀ k, k ≠ b → (ν₂ k)[id] < (ν₂ b)[id] := fun k hk ↦ hb ▸ hopt k hk
  exact eventually_atTop.1 (eventually_log_div_sum_ge hπ hρ h₂ (hI h₂).1 (hI h₂).2 hopt' hc0)

/-- [INC-P008, Lemma `lem:constants`] For `ν, ν' ∈ 𝒫^K`, `L > 0` and `a` a suboptimal arm of `ν`:
`𝒦_a ∈ (0, ∞]`, with `𝒦_a < ∞` if and only if `μ⋆ < 1`; `𝒦'_a ∈ [0, ∞)`; `𝒦'_a > 0` if
`μ'_a < μ⋆ - L_a`, and `𝒦'_a = 0` if `μ'_a ≥ μ⋆ - L_a`. -/
theorem kinf_constants {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    0 < dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
      (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) < ∞ ↔ bestMean ν < 1) ∧
      dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞ ∧
      ((ν' a)[id] < bestMean ν - L a →
        0 < dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a)) ∧
      (bestMean ν - L a ≤ (ν' a)[id] →
        dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := constants hν hν' hL ha
  exact ⟨h1, h2, h3.lt_top, h4, h5⟩

/-- [INC-P008, Lemma `lem:one-horizon`] Under the hypotheses of `thm:main` with `μ⋆ < 1`:
`p_T = E[N_a(T)] / T → 0`, and for every `ε > 0` and `c ∈ (0, 1)` there are `κ' ∈ [0, 𝒦'_a + ε]`,
with `κ' = 0` if `μ'_a > μ⋆ - L_a`, and `T₀ ≥ 2` such that, for every `T ≥ T₀`,
`E[N_a(T)] / ln T ≥ ((1 - p_T)(1 - c) - ln 2 / ln T - x_a(T) κ') / (𝒦_a + ε)`.

The first claim is `lem:rate`; the second is `one_horizon` divided by `(𝒦_a + ε) ln T > 0`. -/
theorem one_horizon_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨
      I = strictOneSidedMeanBand L)
    {π : TransferAlgorithm α} (hπ : IsConsistentOn I π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ I) (h1 : bestMean ν < 1)
    {ρ : ℕ → SourceSpace α → α → ℕ} (hρ : IsSourceStrategy ρ)
    (hfin : ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦
      (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → c < 1 →
      ∃ κ' : ℝ, ∃ T₀ : ℕ, 0 ≤ κ' ∧ 2 ≤ T₀ ∧
        κ' ≤ (dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a)).toReal + ε ∧
        (bestMean ν - L a < (ν' a)[id] → κ' = 0) ∧
        ∀ T : ℕ, T₀ ≤ T →
          (((1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) * (1 - c) -
            Real.log 2 / Real.log T -
            ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T) * κ') /
              ((dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν)).toReal + ε)) ≤
          (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / Real.log T := by
  have : Nonempty α := ⟨a⟩
  refine ⟨tendsto_integral_onlineCount_div hπ hρ hνν' (exists_lt_of_lt_ciSup ha),
    fun ε hε c hc0 _ ↦ ?_⟩
  obtain ⟨hν, hν'⟩ := mem_unitBandits_of_mem hI hνν'
  obtain ⟨-, -, hKp, -, -⟩ := constants hν hν' hL ha
  obtain ⟨κ', hκ'0, hκ'le, hκ'd, hev⟩ := one_horizon hK hL hI hπ hνν' hρ hfin h1 ha hε hc0
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  -- `κ' ≤ 𝒦'_a + ε` in `ℝ`, since `𝒦'_a < ∞`.
  have hκ'R : κ' ≤ (dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a)).toReal + ε :=
    by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKp, ENNReal.ofReal_ne_top⟩) hκ'le
    rwa [ENNReal.toReal_add hKp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
      ENNReal.toReal_ofReal hκ'0] at this
  refine ⟨κ', max T₀ 2, hκ'0, le_max_right _ _, hκ'R, hκ'd, fun T hT ↦ ?_⟩
  have hineq := hT₀ T ((le_max_left _ _).trans hT)
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hK : 0 < (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν)).toReal + ε := by
    positivity
  set E := ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)
  set S := (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal
  set K := (dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν)).toReal + ε
  rw [div_le_iff₀ hK]
  have hlhs : (1 - E / T) * (1 - c) - Real.log 2 / Real.log T - S / Real.log T * κ' =
      ((1 - E / T) * ((1 - c) * Real.log T) - Real.log 2 - S * κ') / Real.log T := by
    field_simp
  rw [hlhs, div_le_iff₀ hl]
  have : E / Real.log T * K * Real.log T = E * K := by field_simp
  linarith

end Incognita.P008
