/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.P016.StackChangeOfMeasure
public import Incognita.P016.UniformLLN

/-! # P016, lem:change and prop:general: the exchange rate for arbitrary prior data

Proofs of the frozen statements `Incognita.Statements.P016.change_of_measure`
[INC-P016, Lemma `lem:change`] and `Incognita.Statements.P016.exchange_rate_prior_data`
[INC-P016, Proposition `prop:general`].

`change_of_measure` integrates the change of measure on the target stacks
(`infinitePi_stackHist_change`), at fixed prior data `z` and randomisation, with the level
`w = e^v (dP/dP')(z)⁻¹`; then `P` is the sum of its singular part, carried by `{λ = ∞}`, and of the
measure of density `dP/dP'` with respect to `P'`. `exchange_rate_prior_data` follows the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

section Auxiliary

variable {α 𝒵 𝒱 : Type*} [MeasurableSpace α] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]

/-- The log-likelihood ratio of the prior data is measurable. -/
lemma measurable_priorLogRatio (P P' : Measure 𝒵) : Measurable (priorLogRatio P P') := by
  classical
  unfold priorLogRatio
  exact Measurable.ite (Measure.MutuallySingular.measurableSet_nullSet _)
    (ENNReal.measurable_log.comp (Measure.measurable_rnDeriv _ _)) measurable_const

/-- `log r + S ≤ v` gives `e^S ≤ e^v r⁻¹`, for `r ∈ [0, ∞]`. -/
lemma ofReal_exp_le_of_log_add_le {r : ℝ≥0∞} {S v : ℝ}
    (h : ENNReal.log r + ((S : ℝ) : EReal) ≤ (v : EReal)) :
    ENNReal.ofReal (Real.exp S) ≤ ENNReal.ofReal (Real.exp v) * r⁻¹ := by
  rcases eq_or_ne r 0 with rfl | h0
  · rw [ENNReal.inv_zero, ENNReal.mul_top (by simp [Real.exp_pos])]
    exact le_top
  rcases eq_or_ne r ∞ with rfl | htop
  · simp at h
  rw [ENNReal.log_pos_real h0 htop, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hr : 0 < r.toReal := ENNReal.toReal_pos h0 htop
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  calc ENNReal.ofReal (Real.exp S) * r
      = ENNReal.ofReal (Real.exp S * Real.exp (Real.log r.toReal)) := by
        rw [Real.exp_log hr, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal htop]
    _ ≤ ENNReal.ofReal (Real.exp v) := by
        rw [← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- The sum of the log-likelihood ratios of the values of the stack of `a` that were read is
measurable. -/
lemma measurable_sum_llr_onlineCount [Finite α] [MeasurableSingletonClass α] (ν νt : Kernel α ℝ)
    (a : α) {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) (T : ℕ) :
    Measurable fun x : 𝒵 × 𝒱 × (α → ℕ → ℝ) ↦
      ∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)), llr (ν a) (νt a) (x.2.2 a i) := by
  have h : Measurable fun p : ℕ × (α → ℕ → ℝ) ↦
      ∑ i ∈ Finset.range p.1, llr (ν a) (νt a) (p.2 a i) := by
    refine measurable_from_prod_countable_right fun m ↦ ?_
    dsimp only
    exact Finset.measurable_sum _ fun i _ ↦ (measurable_llr (ν a) (νt a)).comp
      (by fun_prop : Measurable fun x : α → ℕ → ℝ ↦ x a i)
  exact h.comp (((measurable_onlineCount a).comp (measurable_priorStackHist hf T)).prodMk
    measurable_snd.snd)

/-- In the stack model, the stack of `a` is an i.i.d. sequence of law `ν a`. -/
lemma measurePreserving_stack_priorStackMeasure (P : Measure 𝒵) [IsProbabilityMeasure P]
    (Q : Measure 𝒱) [IsProbabilityMeasure Q] (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) :
    MeasurePreserving (fun x : 𝒵 × 𝒱 × (α → ℕ → ℝ) ↦ x.2.2 a) (priorStackMeasure P Q ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν a) :=
  (measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) a).comp
    (measurePreserving_snd.comp measurePreserving_snd)

end Auxiliary

/-- [INC-P016, Lemma `lem:change`] Change of measure that keeps the prior data:
`ℙ(E ∩ {λ + S_{N_a(T)} ≤ v}) ≤ e^v ℙ̃(E)` for every event `E` determined by the prior data, the
randomisation and the online history. The hypothesis `_hκ0` and the supports of the laws in `[0, 1]`
are not used. -/
theorem change_of_measure {α 𝒵 𝒱 : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {P P' : Measure 𝒵} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Q : Measure 𝒱} [IsProbabilityMeasure Q] {ν νt : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (_hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞)
    {f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n)) (T : ℕ)
    {E : Set (𝒵 × 𝒱 × (Fin T → α × ℝ))} (hE : MeasurableSet E) (v : ℝ) :
    priorStackMeasure P Q ν {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
        priorLogRatio P P' x.1 + ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤ (v : EReal)} ≤
      ENNReal.ofReal (Real.exp v) *
        priorStackMeasure P' Q νt {x | (x.1, x.2.1, priorStackHist f T x) ∈ E} := by
  have := hν.1
  have := hνt.1
  have hac : ν a ≪ νt a := (klDiv_ne_top_iff.1 hκ.ne).1
  have hhist := measurable_priorStackHist hf T
  have hEm : MeasurableSet {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) |
      (x.1, x.2.1, priorStackHist f T x) ∈ E} :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk hhist)) hE
  have hm : MeasurableSet {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
      priorLogRatio P P' x.1 + ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
        llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤ (v : EReal)} :=
    hEm.inter (measurableSet_le (((measurable_priorLogRatio P P').comp measurable_fst).add
      (measurable_coe_real_ereal.comp (measurable_sum_llr_onlineCount ν νt a hf T)))
      measurable_const)
  -- at fixed prior data `z`: the probability of `E` under `ν̃`, and the bound under `ν`
  obtain ⟨g, hg⟩ : ∃ g : 𝒵 → ℝ≥0∞, g = fun z ↦
      (Q.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ νt k))
        (Prod.mk z ⁻¹' {x | (x.1, x.2.1, priorStackHist f T x) ∈ E}) := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ measurable_measure_prodMk_left hEm
  have hsing := Measure.mutuallySingular_singularPart P P'
  have hbound : ∀ z, (Q.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))
      (Prod.mk z ⁻¹' {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧
        priorLogRatio P P' x.1 + ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤ (v : EReal)}) ≤
      hsing.nullSet.indicator
        (fun z ↦ ENNReal.ofReal (Real.exp v) * (P.rnDeriv P' z)⁻¹ * g z) z := by
    intro z
    by_cases hz : z ∈ hsing.nullSet
    · rw [Set.indicator_of_mem hz, hg]
      dsimp only
      rw [Measure.prod_apply (measurable_prodMk_left hm),
        Measure.prod_apply (measurable_prodMk_left hEm),
        ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurable_prodMk_left hEm))]
      refine lintegral_mono fun u ↦ ?_
      refine (measure_mono fun X hX ↦ ?_).trans (infinitePi_stackHist_change hK hoff hac
        (f := fun n h ↦ f n (z, u, h))
        (fun n ↦ (hf n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) T
        (F := {h | (z, u, h) ∈ E})
        ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) hE) _)
      refine ⟨hX.1, ofReal_exp_le_of_log_add_le ?_⟩
      have h2 := hX.2
      simp only [priorLogRatio, hz, ite_true] at h2
      exact h2
    · rw [Set.indicator_of_notMem hz, nonpos_iff_eq_zero]
      convert measure_empty (μ := Q.prod _)
      ext ⟨u, X⟩
      simp [priorLogRatio, hz]
  rw [priorStackMeasure, Measure.prod_apply hm, priorStackMeasure, Measure.prod_apply hEm]
  refine (lintegral_mono hbound).trans ?_
  have hr := Measure.measurable_rnDeriv P P'
  rw [lintegral_indicator hsing.measurableSet_nullSet]
  have hP : P.restrict hsing.nullSet =
      (P'.withDensity (P.rnDeriv P')).restrict hsing.nullSet := by
    refine (congrArg (Measure.restrict · hsing.nullSet)
      (Measure.haveLebesgueDecomposition_add P P')).trans ?_
    rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add]
  rw [hP]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hHm : Measurable fun z ↦ ENNReal.ofReal (Real.exp v) * (P.rnDeriv P' z)⁻¹ * g z :=
    (measurable_const.mul hr.inv).mul hgm
  rw [lintegral_withDensity_eq_lintegral_mul _ hr hHm,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hEm)]
  refine lintegral_mono fun z ↦ ?_
  simp only [Pi.mul_apply]
  calc P.rnDeriv P' z * (ENNReal.ofReal (Real.exp v) * (P.rnDeriv P' z)⁻¹ * g z)
      = P.rnDeriv P' z * (P.rnDeriv P' z)⁻¹ * (ENNReal.ofReal (Real.exp v) * g z) := by ring
    _ ≤ 1 * (ENNReal.ofReal (Real.exp v) * g z) := by gcongr; exact ENNReal.mul_inv_le_one _
    _ = _ := by rw [one_mul, hg]

/-- [INC-P016, Proposition `prop:general`] One nat of information in the prior data saves at most
one nat of exploration: outside `G_T(δ)`, whose probability tends to `1`, the event
`λ_+ + κ N_a(T) ≤ (1 - δ) log T` has probability at most `2 T^{-δ/2} Ẽ[T - N_a(T)]`. -/
theorem exchange_rate_prior_data {α 𝒵 𝒱 : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {P P' : Measure 𝒵} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Q : Measure 𝒱} [IsProbabilityMeasure Q] {ν νt : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hνt : νt ∈ unitBandits α) {a : α} (hoff : ∀ k, k ≠ a → νt k = ν k)
    (hκ0 : 0 < klDiv (ν a) (νt a)) (hκ : klDiv (ν a) (νt a) < ∞) {κ : ℝ}
    (hκdef : κ = (klDiv (ν a) (νt a)).toReal) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {G : ℕ → Set (𝒵 × 𝒱 × (α → ℕ → ℝ))}
    (hG : ∀ T, G T = {x | ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ Real.log T / κ →
      ∑ i ∈ Finset.range s, llr (ν a) (νt a) (x.2.2 a i) ≤ κ * s + δ / 2 * Real.log T}) :
    Tendsto (fun T ↦ priorStackMeasure P Q ν (G T)) atTop (𝓝 1) ∧
    ∀ f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α, (∀ n, Measurable (f n)) →
      ∀ T : ℕ, 2 ≤ T → Real.log T ≤ κ * T / 2 →
        priorStackMeasure P Q ν ({x | max (priorLogRatio P P' x.1) 0 +
              ((κ * onlineCount a (priorStackHist f T x) : ℝ) : EReal) ≤
            (((1 - δ) * Real.log T : ℝ) : EReal)} ∩ G T) ≤
          ENNReal.ofReal (2 * (T : ℝ) ^ (-(δ / 2))) *
            ∫⁻ x, ((T - onlineCount a (priorStackHist f T x) : ℕ) : ℝ≥0∞)
              ∂(priorStackMeasure P' Q νt) := by
  have := hν.1
  have := hνt.1
  have hκpos : 0 < κ := hκdef ▸ ENNReal.toReal_pos hκ0.ne' hκ.ne
  have hδ0 := hδ.1
  refine ⟨?_, fun f hf T hT hlog ↦ ?_⟩
  · -- the law of large numbers
    refine tendsto_measure_one_of_compl_subset
      (tendsto_measure_exists_lt_sum_llr_of_measurePreserving hκ
        (measurePreserving_stack_priorStackMeasure P Q ν a) (B := κ⁻¹) (η := δ / 2) (by positivity)
        (by positivity)) fun T x hx ↦ ?_
    rw [hG]
    exact fun s _ hs ↦ not_lt.1 fun hlt ↦ hx ⟨s, by rwa [inv_mul_eq_div], by rwa [← hκdef]⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlogT : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  -- Step 1: the likelihood ratio on the event
  obtain ⟨E, hE⟩ : ∃ E : Set (𝒵 × 𝒱 × (Fin T → α × ℝ)), E = {p | max (priorLogRatio P P' p.1) 0 +
      ((κ * onlineCount a p.2.2 : ℝ) : EReal) ≤ (((1 - δ) * Real.log T : ℝ) : EReal)} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    rw [hE]
    refine measurableSet_le ((((measurable_priorLogRatio P P').comp measurable_fst).max
      measurable_const).add (measurable_coe_real_ereal.comp (measurable_const.mul
        (measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd.snd)))))
      measurable_const
  have hcount : ∀ p ∈ E, κ * onlineCount a p.2.2 ≤ (1 - δ) * Real.log T := fun p hp ↦ by
    rw [hE] at hp
    have h : (0 : EReal) + ((κ * onlineCount a p.2.2 : ℝ) : EReal) ≤
        (((1 - δ) * Real.log T : ℝ) : EReal) :=
      (add_le_add_left (le_max_right _ _) _).trans hp
    rwa [zero_add, EReal.coe_le_coe_iff] at h
  have hsub : ({x | max (priorLogRatio P P' x.1) 0 +
        ((κ * onlineCount a (priorStackHist f T x) : ℝ) : EReal) ≤
      (((1 - δ) * Real.log T : ℝ) : EReal)} ∩ G T) ⊆
      {x | (x.1, x.2.1, priorStackHist f T x) ∈ E ∧ priorLogRatio P P' x.1 +
        ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤
            (((1 - δ / 2) * Real.log T : ℝ) : EReal)} := by
    rintro x ⟨hx, hxG⟩
    have hxE : (x.1, x.2.1, priorStackHist f T x) ∈ E := by rw [hE]; exact hx
    refine ⟨hxE, ?_⟩
    have hN := hcount _ hxE
    have hS : ∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
        llr (ν a) (νt a) (x.2.2 a i) ≤
          κ * onlineCount a (priorStackHist f T x) + δ / 2 * Real.log T := by
      rcases Nat.eq_zero_or_pos (onlineCount a (priorStackHist f T x)) with h0 | hpos
      · rw [h0]
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_add]
        positivity
      · rw [hG] at hxG
        refine hxG _ hpos ((le_div_iff₀ hκpos).2 ?_)
        have : 0 ≤ δ * Real.log T := by positivity
        dsimp only at hN
        linarith
    calc priorLogRatio P P' x.1 + ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal)
        ≤ max (priorLogRatio P P' x.1) 0 +
          ((κ * onlineCount a (priorStackHist f T x) + δ / 2 * Real.log T : ℝ) : EReal) :=
          add_le_add (le_max_left _ _) (EReal.coe_le_coe_iff.2 hS)
      _ ≤ (((1 - δ) * Real.log T : ℝ) : EReal) + ((δ / 2 * Real.log T : ℝ) : EReal) := by
          rw [EReal.coe_add, ← add_assoc]
          exact add_le_add_left hx _
      _ = (((1 - δ / 2) * Real.log T : ℝ) : EReal) := by
          rw [← EReal.coe_add]
          congr 1
          ring
  -- Step 2: the alternative
  refine (measure_mono hsub).trans ((change_of_measure hK hν hνt hoff hκ0 hκ hf T hEm _).trans ?_)
  have hint : priorStackMeasure P' Q νt {x | (x.1, x.2.1, priorStackHist f T x) ∈ E} ≤
      ENNReal.ofReal (2 / T) * ∫⁻ x, ((T - onlineCount a (priorStackHist f T x) : ℕ) : ℝ≥0∞)
        ∂(priorStackMeasure P' Q νt) := by
    have hEm' : MeasurableSet {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) |
        (x.1, x.2.1, priorStackHist f T x) ∈ E} :=
      (measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_priorStackHist hf T))) hEm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator_one hEm']
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : (x.1, x.2.1, priorStackHist f T x) ∈ E
    swap
    · rw [Set.indicator_of_notMem (by exact hx)]
      exact zero_le
    rw [Set.indicator_of_mem (by exact hx)]
    have hN := hcount _ hx
    dsimp only at hN
    rw [Pi.one_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      Nat.cast_sub (P002.onlineCount_le a _), ENNReal.one_le_ofReal, div_mul_eq_mul_div,
      one_le_div hT0]
    have h1 : κ * onlineCount a (priorStackHist f T x) ≤ κ * (T / 2) := by
      have : 0 ≤ δ * Real.log T := by positivity
      linarith
    linarith [le_of_mul_le_mul_left h1 hκpos]
  refine (mul_le_mul_right hint _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  rw [show (1 - δ / 2) * Real.log T = Real.log T + Real.log T * (-(δ / 2)) by ring, Real.exp_add,
    Real.exp_log hT0, ← Real.rpow_def_of_pos hT0]
  field_simp

end Incognita.P016
