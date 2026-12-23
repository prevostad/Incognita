/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.Divergence
public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.LawDriftChecks
public import Incognita.TransferBandits.UnitDrift
public import Incognita.BatchedBandits.TwoBatchesAhead

/-! # P002, prop:lower: the change of measure (Steps 2 to 4 of the proof)

Step 2 of the proof of [INC-P002, prop:lower]: for two pairs of instances that differ only on an
arm `a`, the deterministic source sizes `n` and a horizon `T ≥ 1`, write `E N_a(T)` and
`Ẽ N_a(T)` for the expected numbers of pulls of `a` in the two games. If
`n_a KL(ν'_a, ν̃'_a) + E N_a(T) KL(ν_a, ν̃_a) ≤ D` and `E N_a(T) < T`, then
`exp (-(D + log 2) / (1 - E N_a(T) / T)) ≤ 1 - Ẽ N_a(T) / T`.

This is the paper's chain `n_a KL + E N_a KL ≥ kl(p_T, p̃_T) ≥ p_T log (1 / p̃_T) - log 2` with
`p_T = 1 - E N_a(T) / T` and `p̃_T = 1 - Ẽ N_a(T) / T`, written in exponential form. The source as
forced pulls (Step 1) and [INC-P002, cite:GMS19-6] are replaced by the fundamental inequality of the
transfer game [INC-P003, cor:fundamental] (`Incognita.P003.fundamental_inequality`), applied to
`Z = 1 - N_a(T) / T`; [INC-P002, lem:kl-lower] is used in the exponential form
`Incognita.BatchedBandits.exp_neg_div_le_of_klBer_le`.

Steps 3 and 4, for one alternative pair (`eventually_mul_log_le_integral_onlineCount`): the
consistency of the learner on both pairs gives `E N_a(T) = o(T)` and `T - Ẽ N_a(T) = o(T^α)`,
hence, eventually, `x log T ≤ E N_a(T)` for every `x` with `x KL(ν_a, ν̃_a) + c KL(ν'_a, ν̃'_a) < 1`
when `N'_a(T) ≤ c log T` eventually. A fixed margin replaces the paper's `α → 0`. These steps, and
the passage to the `liminf`, hold for the consistency on any set of pairs of instances with laws on
`[0, 1]` (`IsConsistentOnSizes`); [INC-P013, prop:lower] uses them too.

## Main statements

* `onlineCount_le`, `sum_onlineCount`, `integrable_onlineCount`: `N_a(T) ≤ T`, `∑_k N_k(T) = T`.
* `exp_neg_le_one_sub_integral_onlineCount`: Step 2 of the proof of prop:lower.
* `eventually_mul_log_le_integral_onlineCount_of_isConsistentOnSizes` and its case
  `eventually_mul_log_le_integral_onlineCount`: Steps 3 and 4, for one alternative pair.
* `ofReal_le_liminf_div_log`: the passage from eventual bounds `x log T ≤ f(T)` to the `liminf`
  of `f(T) / log T` in `ℝ≥0∞`.
* `ofReal_le_liminf_of_exists_alternative`: the lower bound on the `liminf` when every `x < X` has
  an alternative pair.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- An online history of `T` rounds pulls an arm at most `T` times: `N_a(T) ≤ T`. -/
lemma onlineCount_le {T : ℕ} (a : α) (h : Fin T → α × ℝ) : onlineCount a h ≤ T := by
  unfold onlineCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

/-- [INC-P002, prop:lower, Step 2] **Change of measure.** Let `(ν, ν')` and `(ν₂, ν₂')` be pairs
of instances of `𝒫^K` that agree outside an arm `a`, `n` deterministic source sizes and `T ≥ 1`.
If `n_a KL(ν'_a, ν₂'_a) + E N_a(T) KL(ν_a, ν₂_a) ≤ D` and `E N_a(T) < T`, then
`exp (-(D + log 2) / (1 - E N_a(T) / T)) ≤ 1 - E₂ N_a(T) / T`, with `E`, `E₂` the expectations
under the two games. From [INC-P003, cor:fundamental] with `Z = 1 - N_a(T) / T` and
[INC-P002, lem:kl-lower]. -/
theorem exp_neg_le_one_sub_integral_onlineCount (hK : 2 ≤ Fintype.card α)
    (π : TransferAlgorithm α) (n : α → ℕ) {T : ℕ} (hT : 0 < T)
    {ν ν' ν₂ ν₂' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hν₂ : ν₂ ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α) {a : α}
    (hνa : ∀ k ≠ a, ν₂ k = ν k) (hν'a : ∀ k ≠ a, ν₂' k = ν' k) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : (n a : ℝ≥0∞) * klDiv (ν' a) (ν₂' a) +
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν π T)) *
          klDiv (ν a) (ν₂ a) ≤ ENNReal.ofReal D)
    (hlt : ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (constSize n) ν π T) < T) :
    Real.exp (-(D + Real.log 2) /
        (1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (constSize n) ν π T)) / T)) ≤
      1 - (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν₂' (constSize n) ν₂ π T)) / T := by
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν₂ := hν₂.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  -- The pull count, as a measurable bounded real function of the game.
  have hc : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  have hcT : ∀ x : Source α × (Fin T → α × ℝ), (onlineCount a x.2 : ℝ) ≤ T := fun x ↦ by
    exact_mod_cast onlineCount_le a x.2
  have hint : ∀ P : Measure (Source α × (Fin T → α × ℝ)), IsFiniteMeasure P →
      Integrable (fun x ↦ (onlineCount a x.2 : ℝ)) P := fun P _ ↦
    (integrable_const (T : ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_natCast]; exact hcT x)
  -- `Z = 1 - N_a(T) / T`, with values in `[0, 1]`, and its mean.
  set Z : Source α × (Fin T → α × ℝ) → ℝ := fun x ↦ 1 - (onlineCount a x.2 : ℝ) / T with hZdef
  have hZ : Measurable Z := measurable_const.sub (hc.div_const _)
  have hZ01 : ∀ x, Z x ∈ Set.Icc 0 1 := fun x ↦
    ⟨sub_nonneg.2 ((div_le_one hT0).2 (hcT x)),
      sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hT0.le)⟩
  have hEZ : ∀ P : Measure (Source α × (Fin T → α × ℝ)), IsProbabilityMeasure P →
      ∫ x, Z x ∂P = 1 - (∫ x, (onlineCount a x.2 : ℝ) ∂P) / T := fun P _ ↦ by
    rw [hZdef, integral_sub (integrable_const _) ((hint P inferInstance).div_const _),
      integral_const, integral_div, probReal_univ, one_smul]
  -- The fundamental inequality of the transfer game.
  have hfund := P003.fundamental_inequality hK (isSizeRule_constSize n) π T hν hν' hν₂ hν₂'
    (fun k ↦ by simp [constSize, lintegral_const]) hZ hZ01
  rw [← LMLExplore.klBer_def, hEZ _ inferInstance, hEZ _ inferInstance] at hfund
  -- Only the arm `a` contributes to the two sums.
  have hsrc : ∑ k, (∫⁻ ω, ((constSize n : SourceSpace α → α → ℕ) ω k : ℝ≥0∞)
      ∂(sourceMeasure ν')) * klDiv (ν' k) (ν₂' k) = (n a : ℝ≥0∞) * klDiv (ν' a) (ν₂' a) := by
    rw [Finset.sum_eq_single a (fun k _ hk ↦ by rw [hν'a k hk, klDiv_self, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [constSize, lintegral_const]
  have hon : ∑ k, (∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν π T)) *
      klDiv (ν k) (ν₂ k) = (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize n) ν π T)) * klDiv (ν a) (ν₂ a) :=
    Finset.sum_eq_single a (fun k _ hk ↦ by rw [hνa k hk, klDiv_self, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h)
  rw [hsrc, hon] at hfund
  -- `lem:kl-lower`, in exponential form.
  set E := ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (constSize n) ν π T)
  set E₂ := ∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν₂' (constSize n) ν₂ π T)
  have hE : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hE₂ : 0 ≤ E₂ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hE₂T : E₂ ≤ T := (integral_mono (hint _ inferInstance) (integrable_const _) hcT).trans
    (by simp)
  refine BatchedBandits.exp_neg_div_le_of_klBer_le (sub_pos.2 ((div_lt_one hT0).2 hlt))
    (sub_le_self _ (div_nonneg hE hT0.le))
    ⟨sub_nonneg.2 ((div_le_one hT0).2 hE₂T), sub_le_self _ (div_nonneg hE₂ hT0.le)⟩ hD0
    (hfund.trans hD)

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The pull counts of an online history of `T` rounds add up to `T`: `∑_k N_k(T) = T`. -/
lemma sum_onlineCount [Fintype α] {T : ℕ} (h : Fin T → α × ℝ) : ∑ k, onlineCount k h = T := by
  classical
  rw [Finset.sum_congr rfl fun k _ ↦ onlineCount_eq_sum k h, Finset.sum_comm]
  simp

omit [Fintype α] in
/-- The pull count `N_k(T)` is integrable under every finite measure on the game. -/
lemma integrable_onlineCount {T : ℕ} (k : α) (P : Measure (Source α × (Fin T → α × ℝ)))
    [IsFiniteMeasure P] : Integrable (fun x ↦ (onlineCount k x.2 : ℝ)) P :=
  (integrable_const (T : ℝ)).mono'
    (measurable_from_top.comp ((measurable_onlineCount k).comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_natCast]; exact_mod_cast onlineCount_le k x.2)

/-- [INC-P002, prop:lower, Steps 3 and 4] **One alternative instance**, for any set `I` of pairs of
instances of `𝒫^K` on which `π` is consistent. Let `(ν, ν') ∈ I`, `a` a suboptimal arm of `ν`, and
`(ν₂, ν₂') ∈ I` an instance that agrees with `(ν, ν')` outside `a` and in which every other arm is
suboptimal. Let `K = KL(ν_a, ν₂_a)` and `K' = KL(ν'_a, ν₂'_a)` be finite, and let
`N'_a(T) ≤ c log T` eventually. Then for every real `x` with `x K + c K' < 1`, eventually
`x log T ≤ E N_a(T)`. From Step 2 (`exp_neg_le_one_sub_integral_onlineCount`) and the consistency of
`π` on both instances (`E N_a(T) = o(T)`, `T - E₂ N_a(T) = ∑_{k ≠ a} E₂ N_k(T) = o(T^α)`). -/
theorem eventually_mul_log_le_integral_onlineCount_of_isConsistentOnSizes
    (hK : 2 ≤ Fintype.card α) {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : ∀ p ∈ I, p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α) {N' : ℕ → α → ℕ}
    {π : TransferAlgorithm α} (hπ : IsConsistentOnSizes I N' π) {ν ν' ν₂ ν₂' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) (hνν₂ : (ν₂, ν₂') ∈ I) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hopt : ∀ k ≠ a, (ν₂ k)[id] < bestMean ν₂)
    (hνa : ∀ k ≠ a, ν₂ k = ν k) (hν'a : ∀ k ≠ a, ν₂' k = ν' k) {K K' : ℝ} (hK0 : 0 ≤ K)
    (hK'0 : 0 ≤ K') (hKν : klDiv (ν a) (ν₂ a) = ENNReal.ofReal K)
    (hK'ν : klDiv (ν' a) (ν₂' a) = ENNReal.ofReal K') {c x : ℝ}
    (hN' : ∀ᶠ T : ℕ in Filter.atTop, (N' T a : ℝ) ≤ c * Real.log T)
    (hx : x * K + c * K' < 1) :
    ∀ᶠ T : ℕ in Filter.atTop,
      x * Real.log T ≤ ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize (N' T)) ν π T) := by
  classical
  obtain ⟨hν, hν'⟩ := hI _ hνν'
  obtain ⟨hν₂, hν₂'⟩ := hI _ hνν₂
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν₂ := hν₂.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  -- The margin `ε` and the exponent `α₀ ∈ (0, 1/2]`.
  set ε := 1 - x * K - c * K' with hε
  have hε0 : 0 < ε := by linarith
  set α₀ := min (ε / 4) (1 / 2) with hα₀
  have hα₀0 : 0 < α₀ := lt_min (by positivity) (by norm_num)
  have hα₀ε : α₀ ≤ ε / 4 := min_le_left _ _
  have hα₀1 : α₀ ≤ 1 / 2 := min_le_right _ _
  -- Consistency on `(ν, ν')`: `E N_a(T) / T → 0`.
  have h1 := (tendsto_order.1 (hπ ν ν' hνν' a ha 1 one_pos)).2 α₀ hα₀0
  -- Consistency on `(ν₂, ν₂')`: `E₂ N_k(T) / T ^ α₀ → 0` for `k ≠ a`.
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have h2 : ∀ᶠ T : ℕ in Filter.atTop, ∀ k, k ≠ a →
      (∫ p, (onlineCount k p.2 : ℝ) ∂(gameMeasure ν₂' (constSize (N' T)) ν₂ π T)) /
        (T : ℝ) ^ α₀ < 1 / Fintype.card α := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    by_cases hk : k = a
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hk h
    · exact ((tendsto_order.1 (hπ ν₂ ν₂' hνν₂ k (hopt k hk) α₀ hα₀0)).2 _
        (by positivity)).mono fun _ h _ ↦ h
  -- `log T` is eventually large.
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * Real.log 2 / ε)
  filter_upwards [h1, h2, hN', hlog, Filter.eventually_ge_atTop 2] with T h1T h2T hNT hlogT hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT1 : (1 : ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hlog0 : 0 < Real.log T := Real.log_pos hT1
  simp only [Function.comp_apply] at hlogT
  set P := gameMeasure ν' (constSize (N' T)) ν π T
  set P₂ := gameMeasure ν₂' (constSize (N' T)) ν₂ π T
  set E := ∫ p, (onlineCount a p.2 : ℝ) ∂P with hEdef
  set E₂ := ∫ p, (onlineCount a p.2 : ℝ) ∂P₂ with hE₂def
  have hE : 0 ≤ E := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rw [Real.rpow_one, div_lt_iff₀ hT0] at h1T
  -- `T - E₂ N_a(T) = ∑_{k ≠ a} E₂ N_k(T) ≤ T ^ α₀`.
  have hsum : ∑ k, ∫ p, (onlineCount k p.2 : ℝ) ∂P₂ = T := by
    rw [← integral_finsetSum _ fun k _ ↦ integrable_onlineCount k P₂]
    simp_rw [← Nat.cast_sum, sum_onlineCount, integral_const, probReal_univ, one_smul]
  have hrest : (T : ℝ) - E₂ ≤ (T : ℝ) ^ α₀ := by
    have h := hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
    have hpow : 0 < (T : ℝ) ^ α₀ := Real.rpow_pos_of_pos hT0 _
    suffices hb : ∑ k ∈ Finset.univ.erase a, ∫ p, (onlineCount k p.2 : ℝ) ∂P₂ ≤ (T : ℝ) ^ α₀ by
      linarith
    calc ∑ k ∈ Finset.univ.erase a, ∫ p, (onlineCount k p.2 : ℝ) ∂P₂
        ≤ ∑ _k ∈ Finset.univ.erase a, (T : ℝ) ^ α₀ / Fintype.card α :=
          Finset.sum_le_sum fun k hk ↦ by
            have := h2T k (Finset.ne_of_mem_erase hk)
            rw [div_lt_iff₀ hpow] at this
            rw [div_eq_mul_one_div]
            linarith
      _ ≤ ∑ _k : α, (T : ℝ) ^ α₀ / Fintype.card α :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (T : ℝ) ^ α₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hcard.ne'
  -- Step 2.
  set D := (N' T a : ℝ) * K' + E * K with hD
  have hD0 : 0 ≤ D := by positivity
  have hlint : ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂P = ENNReal.ofReal E := by
    rw [hEdef, ofReal_integral_eq_lintegral_ofReal (integrable_onlineCount a P)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    simp
  have hstep := exp_neg_le_one_sub_integral_onlineCount hK π (N' T) (show 0 < T by omega)
    hν hν' hν₂ hν₂' hνa hν'a hD0 (by
      rw [hlint, hKν, hK'ν, hD, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hE, ENNReal.ofReal_natCast])
    (by nlinarith)
  -- Logarithms: `D + log 2 ≥ (1 - E/T)(1 - α₀) log T`.
  set q := 1 - E / T with hq
  have hq1 : 1 - α₀ < q := by
    rw [hq]
    have : E / T < α₀ := by rw [div_lt_iff₀ hT0]; linarith
    linarith
  have hq0 : 0 < q := by linarith
  have hpos : 0 < 1 - E₂ / T := (Real.exp_pos _).trans_le hstep
  have hlog2 := Real.log_le_log (Real.exp_pos _) hstep
  rw [Real.log_exp] at hlog2
  have hrest' : 1 - E₂ / T ≤ (T : ℝ) ^ (α₀ - 1) := by
    rw [Real.rpow_sub_one hT0.ne', one_sub_div hT0.ne']
    exact div_le_div_of_nonneg_right hrest hT0.le
  have hlog3 := (hlog2.trans (Real.log_le_log hpos hrest'))
  rw [Real.log_rpow hT0] at hlog3
  have hmain : q * ((1 - α₀) * Real.log T) ≤ D + Real.log 2 := by
    rw [neg_div, neg_le, le_div_iff₀ hq0] at hlog3
    nlinarith
  have hq' : (1 - α₀) * ((1 - α₀) * Real.log T) ≤ q * ((1 - α₀) * Real.log T) :=
    mul_le_mul_of_nonneg_right hq1.le (mul_nonneg (by linarith) hlog0.le)
  -- Conclusion: `E K > x K log T`.
  have hsq : 1 - 2 * α₀ ≤ (1 - α₀) * (1 - α₀) := by nlinarith
  have hNK : (N' T a : ℝ) * K' ≤ c * Real.log T * K' := mul_le_mul_of_nonneg_right hNT hK'0
  have hl2 : ε / 2 * Real.log T ≥ 2 * Real.log 2 := by
    rw [div_le_iff₀ hε0] at hlogT
    linarith
  have hl2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hEK : x * K * Real.log T < E * K := by
    have h3 : (1 - 2 * α₀) * Real.log T ≤ (1 - α₀) * ((1 - α₀) * Real.log T) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq hlog0.le
    have h4 : (1 - 2 * α₀) * Real.log T ≥ (1 - ε / 2) * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0.le
    have : (1 - ε / 2) * Real.log T = (x * K + c * K') * Real.log T + ε / 2 * Real.log T := by
      rw [hε]; ring
    nlinarith
  rcases hK0.lt_or_eq with hKpos | hKz
  · have : x * Real.log T * K < E * K := by linarith
    exact (lt_of_mul_lt_mul_right this hKpos.le).le
  · subst hKz
    simp at hEK

/-- [INC-P002, prop:lower, Steps 3 and 4] **One alternative instance.** Let `π ∈ Cons(N')`,
`(ν, ν') ∈ Θ`, `a` a suboptimal arm of `ν`, and `(ν₂, ν₂') ∈ Θ` an instance that agrees with
`(ν, ν')` outside `a` and in which every other arm is suboptimal. Let `K = KL(ν_a, ν₂_a)` and
`K' = KL(ν'_a, ν₂'_a)` be finite, and let `N'_a(T) ≤ c log T` eventually. Then for every real `x`
with `x K + c K' < 1`, eventually `x log T ≤ E N_a(T)`. The case `I = Θ` of
`eventually_mul_log_le_integral_onlineCount_of_isConsistentOnSizes`. -/
theorem eventually_mul_log_le_integral_onlineCount (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)} {L : α → ℝ} {N' : ℕ → α → ℕ}
    {π : TransferAlgorithm α} (hπ : IsLawConsistent 𝓕 L N' π) {ν ν' ν₂ ν₂' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (hνν₂ : (ν₂, ν₂') ∈ lawDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hopt : ∀ k ≠ a, (ν₂ k)[id] < bestMean ν₂)
    (hνa : ∀ k ≠ a, ν₂ k = ν k) (hν'a : ∀ k ≠ a, ν₂' k = ν' k) {K K' : ℝ} (hK0 : 0 ≤ K)
    (hK'0 : 0 ≤ K') (hKν : klDiv (ν a) (ν₂ a) = ENNReal.ofReal K)
    (hK'ν : klDiv (ν' a) (ν₂' a) = ENNReal.ofReal K') {c x : ℝ}
    (hN' : ∀ᶠ T : ℕ in Filter.atTop, (N' T a : ℝ) ≤ c * Real.log T)
    (hx : x * K + c * K' < 1) :
    ∀ᶠ T : ℕ in Filter.atTop,
      x * Real.log T ≤ ∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (constSize (N' T)) ν π T) :=
  have hU := supportBandits_subset_unitBandits (α := α) hS
  eventually_mul_log_le_integral_onlineCount_of_isConsistentOnSizes hK
    (I := lawDriftClass 𝓕 L) (fun _ hp ↦ ⟨hU hp.1, hU hp.2.1⟩) hπ hνν' hνν₂ ha hopt hνa hν'a hK0
    hK'0 hKν hK'ν hN' hx

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- [INC-P002, prop:lower, Step 4] **Passage to the `liminf`.** If, for every `x < X`, eventually
`x log T ≤ f(T)`, then `X ≤ liminf_T f(T) / log T`, in `ℝ≥0∞`. -/
lemma ofReal_le_liminf_div_log {f : ℕ → ℝ≥0∞} {X : ℝ}
    (h : ∀ x < X, ∀ᶠ T : ℕ in Filter.atTop, ENNReal.ofReal (x * Real.log T) ≤ f T) :
    ENNReal.ofReal X ≤
      Filter.liminf (fun T : ℕ ↦ f T / ENNReal.ofReal (Real.log T)) Filter.atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hyt : y ≠ ∞ := ne_top_of_lt hy
  apply Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
  filter_upwards [h _ (ENNReal.toReal_lt_of_lt_ofReal hy), hlog] with T hT hlogT
  simp only [Function.comp_apply] at hlogT
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlogT)) (Or.inl ENNReal.ofReal_ne_top)]
  calc y * ENNReal.ofReal (Real.log T) = ENNReal.ofReal (y.toReal * Real.log T) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hyt]
    _ ≤ f T := hT

/-- [INC-P002, prop:lower, proof] **The lower bound from alternative instances**, for any set `I` of
pairs of instances of `𝒫^K`. Let `π` be consistent on `I` for the sizes `N'`, `(ν, ν') ∈ I`, `a` a
suboptimal arm and `c̄ = limsup_T N'_a(T) / log T < ∞`. Suppose that for every `x ∈ (0, X)` some
pair `(ν₂, ν₂') ∈ I` agrees with `(ν, ν')` outside `a`, has `m(ν₂_a) > μ⋆`,
`KL(ν'_a, ν₂'_a) < ∞` and `x KL(ν_a, ν₂_a) + c̄ KL(ν'_a, ν₂'_a) < 1`. Then
`liminf_T E N_a(T) / log T ≥ X`. -/
theorem ofReal_le_liminf_of_exists_alternative (hK : 2 ≤ Fintype.card α)
    {I : Set (Kernel α ℝ × Kernel α ℝ)}
    (hI : ∀ p ∈ I, p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α) {N' : ℕ → α → ℕ}
    {π : TransferAlgorithm α} (hπ : IsConsistentOnSizes I N' π) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ I) {a : α} (ha : (ν a)[id] < bestMean ν) {cbar : ℝ≥0∞}
    (hcbar : Filter.limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T))
      Filter.atTop = cbar) (hcfin : cbar ≠ ∞) {X : ℝ}
    (halt : ∀ x, 0 < x → x < X → ∃ ν₂ ν₂' : Kernel α ℝ, (ν₂, ν₂') ∈ I ∧ (∀ k ≠ a, ν₂ k = ν k) ∧
      (∀ k ≠ a, ν₂' k = ν' k) ∧ bestMean ν < (ν₂ a)[id] ∧ klDiv (ν' a) (ν₂' a) ≠ ∞ ∧
      ENNReal.ofReal x * klDiv (ν a) (ν₂ a) + cbar * klDiv (ν' a) (ν₂' a) < 1) :
    ENNReal.ofReal X ≤
      Filter.liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T))
        Filter.atTop := by
  have := (hI _ hνν').1.1
  have := (hI _ hνν').2.1
  refine ofReal_le_liminf_div_log fun x hx ↦ ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · refine Filter.Eventually.of_forall fun T ↦ ?_
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx0 (Real.log_natCast_nonneg T))]
    exact zero_le
  obtain ⟨ν₂, ν₂', hI₂, hνa, hν'a, hμ₂, hfin', hlt⟩ := halt x hx0 hx
  have hfin : klDiv (ν a) (ν₂ a) ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx0).ne', top_add] at hlt
    exact absurd hlt not_top_lt
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (klDiv (ν a) (ν₂ a)).toReal := ⟨_, rfl⟩
  obtain ⟨K', hK'def⟩ : ∃ K' : ℝ, K' = (klDiv (ν' a) (ν₂' a)).toReal := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ ENNReal.toReal_nonneg
  have hK'0 : 0 ≤ K' := hK'def ▸ ENNReal.toReal_nonneg
  have hKν : klDiv (ν a) (ν₂ a) = ENNReal.ofReal K := by rw [hKdef, ENNReal.ofReal_toReal hfin]
  have hK'ν : klDiv (ν' a) (ν₂' a) = ENNReal.ofReal K' := by
    rw [hK'def, ENNReal.ofReal_toReal hfin']
  have hc0 : 0 ≤ cbar.toReal := ENNReal.toReal_nonneg
  have hxK : x * K + cbar.toReal * K' < 1 := by
    rwa [hKν, hK'ν, ← ENNReal.ofReal_toReal hcfin, ← ENNReal.ofReal_mul hx0.le,
      ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_lt_one] at hlt
  -- A rate `c > c̄_a` with `x K + c K' < 1`, and `N'_a(T) ≤ c log T` eventually.
  obtain ⟨c, hcc, hcK⟩ : ∃ c, cbar.toReal < c ∧ x * K + c * K' < 1 := by
    refine ⟨cbar.toReal + (1 - (x * K + cbar.toReal * K')) / (K' + 1), ?_, ?_⟩
    · have : 0 < (1 - (x * K + cbar.toReal * K')) / (K' + 1) :=
        div_pos (by linarith) (by linarith)
      linarith
    · have h1 : (1 - (x * K + cbar.toReal * K')) / (K' + 1) * K' <
          1 - (x * K + cbar.toReal * K') := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
  have hcpos : 0 < c := hc0.trans_lt hcc
  have hN' : ∀ᶠ T : ℕ in Filter.atTop, (N' T a : ℝ) ≤ c * Real.log T := by
    have hlt : cbar < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hcfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hcpos).2 hcc
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    filter_upwards [Filter.eventually_lt_of_limsup_lt (hcbar.trans_lt hlt), hlog] with T hT hlogT
    simp only [Function.comp_apply] at hlogT
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlogT).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hcpos.le, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hT
    exact hT.le
  -- In the alternative instance, `a` is the only optimal arm.
  have hopt : ∀ k ≠ a, (ν₂ k)[id] < bestMean ν₂ := fun k hk ↦ by
    rw [hνa k hk]
    calc (ν k)[id] ≤ bestMean ν :=
          le_ciSup (f := fun k ↦ (ν k)[id]) (Set.finite_range _).bddAbove k
      _ < (ν₂ a)[id] := hμ₂
      _ ≤ bestMean ν₂ := le_ciSup (f := fun k ↦ (ν₂ k)[id]) (Set.finite_range _).bddAbove a
  filter_upwards [eventually_mul_log_le_integral_onlineCount_of_isConsistentOnSizes hK hI hπ hνν'
    hI₂ ha hopt hνa hν'a hK0 hK'0 hKν hK'ν hN' hcK] with T hT
  refine (ENNReal.ofReal_le_ofReal hT).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_onlineCount a _)
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  simp

end Incognita.P002
