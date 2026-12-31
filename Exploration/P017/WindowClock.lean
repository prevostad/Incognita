/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Flat
public import Incognita.P017.LikelihoodClock

/-! # The invariant likelihood up to a random time of a window

Let `R ∈ 𝒲^inv`, `F ∈ 𝒥_u`, and let `κ ∈ [u, t]` be a random time with `{κ < v} ∈ 𝒥_v` for every
`v`. Two identities of the proof of [INC-P017, Lemma `lem:window`] for the martingale `Λ_g` are
proved here without a stopping theorem in continuous time:

* `lintegral_invariantLikelihood_mul_clock`:
  `E_R[1_F Λ_g(t) (τ_k(κ) - τ_k(u))] = E_R[1_F ∫_(u, κ] Λ_g dτ_k]`;
* `setLIntegral_invariantLikelihood_lt_le`: `E_R[1_F 1{κ < t} Λ_g(t)] ≤ M R(F ∩ {κ < t})` when
  `Λ_g ≤ M` just after `κ`.

In both, the clock or the indicator of `κ` is replaced by its average over the times `v` of an
interval of length `1/(n+1)`. For a fixed `v` the martingale property replaces `Λ_g(t)` by `Λ_g(v)`
(`lintegral_invariantLikelihood_mul_lintegral`, by Fubini), and then `n → ∞`.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

section Average

variable {w : ℕ → I → I}

/-- The start `w_n(v) = max(0, v - 1/(n+1))` of the interval of length `1/(n+1)` that ends at
`v`. -/
lemma exists_window_start : ∃ w : ℕ → I → I,
    (∀ n v, (w n v : ℝ) = max 0 ((v : ℝ) - 1 / (n + 1))) ∧ (∀ n v, w n v ≤ v) ∧
      ∀ n, Continuous (w n) := by
  have hw : ∀ (n : ℕ) (v : I), (Set.projIcc 0 1 zero_le_one ((v : ℝ) - 1 / (n + 1)) : ℝ) =
      max 0 ((v : ℝ) - 1 / (n + 1)) := fun n v ↦ by
    have h1 : (v : ℝ) - 1 / (n + 1) ≤ 1 := (sub_le_self _ (by positivity)).trans v.property.2
    rw [Set.coe_projIcc, min_eq_right h1]
  refine ⟨fun n v ↦ Set.projIcc 0 1 zero_le_one ((v : ℝ) - 1 / (n + 1)), hw, fun n v ↦ ?_,
    fun n ↦ by fun_prop⟩
  rw [← Subtype.coe_le_coe, hw]
  exact max_le v.property.1 (sub_le_self _ (by positivity))

/-- The times `v` whose interval `(w_n(v), v]`, `w_n(v) = max(0, v - 1/(n+1))`, contains `s > 0`. -/
lemma lt_and_le_iff_of_window (hw : ∀ n v, (w n v : ℝ) = max 0 ((v : ℝ) - 1 / (n + 1))) (n : ℕ)
    {s : I} (hs : 0 < s) (v : I) : w n v < s ∧ s ≤ v ↔ s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1) := by
  have hs' : (0 : ℝ) < s := hs
  rw [← Subtype.coe_lt_coe, hw, max_lt_iff, sub_lt_iff_lt_add, and_comm]
  simp [hs']

/-- The average of a function over the intervals `[s, s + 1/(n+1))` tends to its value at `s`. -/
lemma tendsto_average {f : I → ℝ≥0∞} {s b : I} (hsb : s < b) (hf : ContinuousOn f (Set.Icc s b)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n + 1) *
      ∫⁻ v in {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)}, f v) atTop (𝓝 (f s)) := by
  have hsb' : (s : ℝ) < b := hsb
  have hδ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε := fun ε hε ↦
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  -- for large `n` the interval is in `[s, b]` and has the length `1/(n+1)`
  have hvol : ∀ᶠ n : ℕ in atTop, ∀ c : ℝ≥0∞, ENNReal.ofReal (n + 1) *
      ∫⁻ _ in {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)}, c = c := by
    filter_upwards [hδ (b - s) (by linarith)] with n hn c
    have hle : (s : ℝ) + 1 / (n + 1) ≤ 1 := by linarith [b.property.2]
    have hset : {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} =
        Set.Ico s ⟨s + 1 / (n + 1), by have := s.property.1; positivity, hle⟩ := rfl
    rw [setLIntegral_const, hset, unitInterval.volume_Ico, mul_left_comm,
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [add_sub_cancel_left]
    rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one, mul_one]
  have hnear : ∀ {p : I → Prop}, (∀ᶠ v in 𝓝[Set.Icc s b] s, p v) → ∀ᶠ n : ℕ in atTop,
      ∀ v ∈ {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)}, p v := fun {p} hp ↦ by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hp
    filter_upwards [hδ ε hε, hδ (b - s) (by linarith)] with n h1 h2 v hv
    have h3 : (s : ℝ) ≤ v := hv.1
    have h4 := hv.2
    refine h ⟨?_, hv.1, Subtype.coe_le_coe.1 (by linarith)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hms : ∀ n : ℕ, MeasurableSet {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} := fun n ↦
    measurableSet_Ici.inter (measurable_subtypeVal measurableSet_Iio)
  have hfs := hf s (Set.left_mem_Icc.2 hsb.le)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    filter_upwards [hvol, hnear (hfs.eventually_const_lt h2)] with n hn h
    rw [← hn a'] at h1
    exact h1.trans_le (mul_le_mul_right (setLIntegral_mono' (hms n) fun v hv ↦ (h v hv).le) _)
  · obtain ⟨a', h1, h2⟩ := exists_between ha
    filter_upwards [hvol, hnear (hfs.eventually_lt_const h1)] with n hn h
    rw [← hn a'] at h2
    exact (mul_le_mul_right (setLIntegral_mono' (hms n) fun v hv ↦ (h v hv).le) _).trans_lt h2

/-- For a measure `μ ≤ dv` on `[0, 1]` and a bounded continuous `f`, the integrals of `f` against
the densities `(n + 1) μ((v - 1/(n+1), v]) dv` tend to `∫ f dμ`, on `(u, b]`. -/
lemma tendsto_lintegral_mul_average {μ : Measure I} (hμ : μ ≤ volume)
    (hw : ∀ n v, (w n v : ℝ) = max 0 ((v : ℝ) - 1 / (n + 1))) {f : I → ℝ≥0∞} (hfm : Measurable f)
    {u b : I} (hf : ContinuousOn f (Set.Icc u b)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hfM : ∀ v ∈ Set.Ioc u b, f v ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫⁻ v in Set.Ioc u b,
      f v * (ENNReal.ofReal (n + 1) * μ (Set.Ioc (w n v) v))) atTop
      (𝓝 (∫⁻ s in Set.Ioc u b, f s ∂μ)) := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμ
  have hwm : ∀ n, Measurable (w n) := fun n ↦
    Measurable.subtype_mk (h := fun v ↦ (w n v).property) (by
    simp only [hw]; fun_prop)
  let B : ℕ → Set (I × I) := fun n ↦ {p | w n p.2 < p.1 ∧ p.1 ≤ p.2}
  have hB : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_lt ((hwm n).comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  let G : ℕ → I → ℝ≥0∞ := fun n s ↦ ENNReal.ofReal (n + 1) *
    ∫⁻ v, (Set.Ioc u b).indicator f v * (B n).indicator 1 (s, v)
  have hfm' := hfm.indicator (measurableSet_Ioc (a := u) (b := b))
  have hGm : ∀ n, Measurable (G n) := fun n ↦ Measurable.const_mul (Measurable.lintegral_prod_right'
    (f := fun p : I × I ↦ (Set.Ioc u b).indicator f p.2 * (B n).indicator 1 p)
    ((hfm'.comp measurable_snd).mul (measurable_one.indicator (hB n)))) _
  -- Fubini
  have hswap : ∀ n : ℕ,
      ∫⁻ v in Set.Ioc u b, f v * (ENNReal.ofReal (n + 1) * μ (Set.Ioc (w n v) v)) =
      ∫⁻ s, G n s ∂μ := fun n ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
      (((hfm'.comp measurable_snd).mul (measurable_one.indicator (hB n))).aemeasurable),
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun v ↦ ?_
    have h1 : ∫⁻ s, (B n).indicator 1 (s, v) ∂μ = μ (Set.Ioc (w n v) v) :=
      lintegral_indicator_one (s := Set.Ioc (w n v) v) measurableSet_Ioc
    have h2 : Measurable fun s ↦ (B n).indicator (1 : I × I → ℝ≥0∞) (s, v) :=
      (measurable_one.indicator (hB n)).comp measurable_prodMk_right
    rw [lintegral_const_mul _ h2, h1]
    by_cases hv : v ∈ Set.Ioc u b
    · simp only [Set.indicator_of_mem hv]; ring
    · simp [Set.indicator_of_notMem hv]
  simp only [hswap]
  rw [← lintegral_indicator measurableSet_Ioc]
  have hG : ∀ (n : ℕ) (s : I), 0 < s → G n s = ENNReal.ofReal (n + 1) *
      ∫⁻ v in {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)}, (Set.Ioc u b).indicator f v :=
    fun n s hs ↦ by
      have hms : MeasurableSet {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} :=
        measurableSet_Ici.inter (measurable_subtypeVal measurableSet_Iio)
      rw [← lintegral_indicator hms]
      refine congrArg (ENNReal.ofReal (n + 1) * ·) (lintegral_congr fun v ↦ ?_)
      have := lt_and_le_iff_of_window hw n hs v
      by_cases hv : s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)
      · rw [Set.indicator_of_mem (show (s, v) ∈ B n from this.2 hv),
          Set.indicator_of_mem (show v ∈ {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} from hv)]
        simp
      · rw [Set.indicator_of_notMem (show (s, v) ∉ B n from fun h ↦ hv (this.1 h)),
          Set.indicator_of_notMem
            (show v ∉ {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} from hv), mul_zero]
  have hnull : ∀ x : I, ∀ᵐ s ∂μ, s ≠ x := fun x ↦ (Measure.absolutelyContinuous_of_le hμ).ae_le
    (Measure.ae_ne volume x)
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ M) hGm (fun n ↦ ?_)
    (by simp [ENNReal.mul_eq_top, hM]) ?_
  · filter_upwards [hnull 0] with s hs0
    rw [hG n s (unitInterval.pos_iff_ne_zero.2 hs0)]
    calc _ ≤ ENNReal.ofReal (n + 1) *
          ∫⁻ _ in {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)}, M := by
          gcongr with v
          by_cases hv : v ∈ Set.Ioc u b
          · rw [Set.indicator_of_mem hv]; exact hfM v hv
          · rw [Set.indicator_of_notMem hv]; exact zero_le
      _ ≤ ENNReal.ofReal (n + 1) * (M * ENNReal.ofReal (1 / (n + 1))) := by
          rw [setLIntegral_const]
          gcongr
          rw [unitInterval.volume_apply]
          refine (measure_mono (t := Set.Ico (s : ℝ) (s + 1 / (n + 1))) ?_).trans_eq
            (by rw [Real.volume_Ico, add_sub_cancel_left])
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨hv.1, hv.2⟩
      _ = M := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            mul_one_div_cancel (by positivity), ENNReal.ofReal_one, mul_one]
  · filter_upwards [hnull 0, hnull u, hnull b] with s hs0 hsu hsb
    have hs := unitInterval.pos_iff_ne_zero.2 hs0
    simp only [hG _ s hs]
    rcases lt_or_gt_of_ne hsb with hsb | hsb
    · rcases lt_or_gt_of_ne hsu with hsu | hsu
      · -- before `u`: the intervals end before `u`
        rw [Set.indicator_of_notMem fun h : s ∈ Set.Ioc u b ↦ h.1.not_gt hsu]
        have h0 : ∀ v ∈ Set.Icc s u, (Set.Ioc u b).indicator f v = 0 := fun v hv ↦
          Set.indicator_of_notMem (fun h : v ∈ Set.Ioc u b ↦ h.1.not_ge hv.2) _
        have h1 := tendsto_average hsu (continuousOn_const.congr h0)
        rwa [h0 s ⟨le_rfl, hsu.le⟩] at h1
      · refine tendsto_average hsb (f := (Set.Ioc u b).indicator f) ?_
        exact (hf.mono (Set.Icc_subset_Icc_left hsu.le)).congr fun v (hv : v ∈ Set.Icc s b) ↦
          Set.indicator_of_mem (show v ∈ Set.Ioc u b from ⟨hsu.trans_le hv.1, hv.2⟩) _
    · rw [Set.indicator_of_notMem fun h : s ∈ Set.Ioc u b ↦ h.2.not_gt hsb]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hms : MeasurableSet {v : I | s ≤ v ∧ (v : ℝ) < s + 1 / (n + 1)} :=
        measurableSet_Ici.inter (measurable_subtypeVal measurableSet_Iio)
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0) hms fun v hv ↦ Set.indicator_of_notMem
        (fun h : v ∈ Set.Ioc u b ↦ (hsb.trans_le hv.1).not_ge h.2) _]
      simp

/-- The integrals of `tendsto_lintegral_mul_average` are at most any bound of `f`. -/
lemma lintegral_mul_average_le {μ : Measure I} (hμ : μ ≤ volume)
    (hw : ∀ n v, (w n v : ℝ) = max 0 ((v : ℝ) - 1 / (n + 1))) (n : ℕ) {f : I → ℝ≥0∞} {u b : I}
    {B : ℝ≥0∞} (hfB : ∀ v ∈ Set.Ioc u b, f v ≤ B) :
    ∫⁻ v in Set.Ioc u b, f v * (ENNReal.ofReal (n + 1) * μ (Set.Ioc (w n v) v)) ≤ B := by
  calc _ ≤ ∫⁻ _ in Set.Ioc u b, B := by
        refine setLIntegral_mono' measurableSet_Ioc fun v hv ↦
          (mul_le_mul' (hfB v hv) ?_).trans_eq (mul_one B)
        refine (mul_le_mul_right (hμ _) _).trans ?_
        rw [unitInterval.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (v : ℝ) - w n v ≤ 1 / (n + 1) := by
          rw [hw]; linarith [le_max_right (0 : ℝ) ((v : ℝ) - 1 / (n + 1))]
        calc _ ≤ ((n : ℝ) + 1) * (1 / (n + 1)) := by gcongr
          _ = 1 := mul_one_div_cancel (by positivity)
    _ ≤ B := by
        rw [setLIntegral_const]
        exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one B)

end Average

section Likelihood

variable {α : Type*} [Fintype α]

/-- The measure of a clock is at most the length. -/
lemma clockMeasure_le_volume {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) (k : α) :
    clockMeasure τ k ≤ volume := by
  rw [← sum_clockMeasure hτ, ← Measure.sum_fintype]
  exact Measure.le_sum _ k

/-- The likelihood `Λ_g(v)` is measurable in the path and in the time `v`. -/
lemma measurable_invariantLikelihood_prod (g : α → ℝ) :
    Measurable fun p : Omega α × I ↦ ENNReal.ofReal (invariantLikelihood g p.2 p.1) := by
  have h1 : ∀ k, Measurable fun p : Omega α × I ↦ p.1.1 p.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  have h2 : ∀ k, Measurable fun p : Omega α × I ↦ p.1.2 p.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  unfold invariantLikelihood empiricalMean
  fun_prop

lemma measurable_invariantLikelihood_time (g : α → ℝ) (ω : Omega α) :
    Measurable fun v : I ↦ ENNReal.ofReal (invariantLikelihood g v ω) := by
  have h1 : ∀ k, Measurable fun v : I ↦ ω.1 v k := fun k ↦ Continuous.measurable (by fun_prop)
  have h2 : ∀ k, Measurable fun v : I ↦ ω.2 v k := fun k ↦ Continuous.measurable (by fun_prop)
  unfold invariantLikelihood empiricalMean
  fun_prop

variable [Nontrivial α] [DecidableEq α] {R : Measure (Omega α)}

/-- `E_R[Λ_g(t) φ] = E_R[Λ_g(v) φ]` for `v ≤ t` and a `𝒥_v`-measurable `φ ≥ 0`. -/
lemma lintegral_invariantLikelihood_mul (hR : IsInvariantPolicy α R) (g : α → ℝ) {v t : I}
    (hv : 0 < v) (hvt : v ≤ t) {φ : Omega α → ℝ≥0∞} (hφ : Measurable[invariantFiltration α v] φ) :
    ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) * φ ω ∂R =
      ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g v ω) * φ ω ∂R := by
  have h1 : Measurable[invariantFiltration α t] φ :=
    hφ.mono ((invariantFiltration α).mono hvt) le_rfl
  have hle : ∀ s : I, invariantFiltration α s ≤ filtration α s := fun s _ h ↦ h.1
  rw [← flat_likelihood hR (hv.trans_le hvt) g h1, ← flat_likelihood hR hv g hφ,
    ← lintegral_likelihood_mul hR.isLimitPolicy g t (h1.mono (hle t) le_rfl),
    ← lintegral_likelihood_mul hR.isLimitPolicy g v (hφ.mono (hle v) le_rfl)]

/-- The same for the integral over the times `v ∈ (u, t]` of a process `H` adapted to `𝒥`. -/
lemma lintegral_invariantLikelihood_mul_lintegral (hR : IsInvariantPolicy α R) (g : α → ℝ)
    {u t : I} {H : Omega α × I → ℝ≥0∞} (hH : Measurable H)
    (hHm : ∀ v ∈ Set.Ioc u t, Measurable[invariantFiltration α v] fun ω ↦ H (ω, v)) :
    ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) * (∫⁻ v in Set.Ioc u t, H (ω, v)) ∂R =
      ∫⁻ ω, (∫⁻ v in Set.Ioc u t, ENNReal.ofReal (invariantLikelihood g v ω) * H (ω, v)) ∂R := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hΛ := measurable_invariantLikelihood_prod g
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_lintegral_swap (((hΛ.comp (measurable_fst.prodMk measurable_const)).mul
    hH).aemeasurable)).trans (Eq.trans ?_ (lintegral_lintegral_swap (hΛ.mul hH).aemeasurable).symm)
  exact setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦
    lintegral_invariantLikelihood_mul hR g (unitInterval.nonneg'.trans_lt hv.1) hv.2 (hHm v hv)

variable {u t : I} {F : Set (Omega α)} {κ : Omega α → I}

omit [Nontrivial α] [DecidableEq α] in
/-- A random time `κ ≤ t` with `{κ < v} ∈ 𝒥_v` for `v ≤ t` is measurable. -/
lemma measurable_of_forall_lt (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) : Measurable κ := by
  refine measurable_of_Iio fun v ↦ ?_
  rcases le_or_gt v t with hv | hv
  · exact (invariantFiltration α).le v _ (hκm v hv)
  · rw [show κ ⁻¹' Set.Iio v = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ (hκ ω).2.trans_lt hv]
    exact MeasurableSet.univ

omit [Nontrivial α] [DecidableEq α] in
/-- The densities `H_n(ω, v) = 1_F 1{v ≤ κ} (n + 1) (τ_k(v) - τ_k(w_n(v)))` of the averages of a
clock up to `κ` are adapted to `𝒥`. -/
lemma exists_average_clock (k : α) (hF : MeasurableSet[invariantFiltration α u] F)
    (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) {w : ℕ → I → I}
    (hwv : ∀ n v, w n v ≤ v) (hwc : ∀ n, Continuous (w n)) :
    ∃ H : ℕ → Omega α × I → ℝ≥0∞, (∀ n, Measurable (H n)) ∧
      (∀ n, ∀ v ∈ Set.Ioc u t, Measurable[invariantFiltration α v] fun ω ↦ H n (ω, v)) ∧
      ∀ (n : ℕ) (ω : Omega α), ω.2 ∈ allocations α → ∀ f : I → ℝ≥0∞, Measurable f →
        ∫⁻ v in Set.Ioc u t, f v * H n (ω, v) = F.indicator 1 ω * ∫⁻ v in Set.Ioc u (κ ω),
          f v * (ENNReal.ofReal (n + 1) * clockMeasure ω.2 k (Set.Ioc (w n v) v)) := by
  have hFm := (invariantFiltration α).le u _ hF
  have hκM := measurable_of_forall_lt hκ hκm
  let H : ℕ → Omega α × I → ℝ≥0∞ := fun n p ↦ F.indicator 1 p.1 *
    ({p : Omega α × I | p.2 ≤ κ p.1}.indicator 1 p *
      (ENNReal.ofReal (n + 1) * ENNReal.ofReal (p.1.2 p.2 k - p.1.2 (w n p.2) k)))
  have hH : ∀ n, Measurable (H n) := fun n ↦ by
    have h1 : Measurable fun p : Omega α × I ↦ p.1.2 p.2 k - p.1.2 (w n p.2) k :=
      Continuous.measurable (by have := hwc n; fun_prop)
    exact ((measurable_one.indicator hFm).comp measurable_fst).mul
      ((measurable_one.indicator (measurableSet_le measurable_snd (hκM.comp measurable_fst))).mul
        (h1.ennreal_ofReal.const_mul _))
  have hHm : ∀ n, ∀ v ∈ Set.Ioc u t, Measurable[invariantFiltration α v] fun ω ↦ H n (ω, v) :=
    fun n v hv ↦ by
      have h1 : MeasurableSet[invariantFiltration α v] {ω | v ≤ κ ω} := by
        rw [show {ω | v ≤ κ ω} = {ω | κ ω < v}ᶜ by ext; simp]
        exact @MeasurableSet.compl _ _ (invariantFiltration α v) (hκm v hv.2)
      have h2 := (measurable_clock_invariantFiltration (α := α) (w n v) k).mono
        ((invariantFiltration α).mono (hwv n v)) le_rfl
      exact (measurable_const.indicator ((invariantFiltration α).mono hv.1.le _ hF)).mul
        ((measurable_const.indicator h1).mul
          (((measurable_clock_invariantFiltration v k).sub h2).ennreal_ofReal.const_mul _))
  refine ⟨H, hH, hHm, fun n ω hω f hf ↦ ?_⟩
  have hsub : Set.Ioc u (κ ω) = Set.Iic (κ ω) ∩ Set.Ioc u t := by
    ext v
    exact ⟨fun h ↦ ⟨h.2, h.1, h.2.trans (hκ ω).2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
  rw [hsub, ← Measure.restrict_restrict measurableSet_Iic,
    ← lintegral_indicator measurableSet_Iic, ← lintegral_const_mul' _ _ (by
      by_cases h : ω ∈ F <;> simp [h])]
  refine lintegral_congr fun v ↦ ?_
  simp only [H, clockMeasure_Ioc (hω.1 k)]
  by_cases hv : v ≤ κ ω
  · rw [Set.indicator_of_mem (show (ω, v) ∈ {p : Omega α × I | p.2 ≤ κ p.1} from hv),
      Set.indicator_of_mem (show v ∈ Set.Iic (κ ω) from hv)]
    simp only [Pi.one_apply]
    ring
  · rw [Set.indicator_of_notMem (show (ω, v) ∉ {p : Omega α × I | p.2 ≤ κ p.1} from hv),
      Set.indicator_of_notMem (show v ∉ Set.Iic (κ ω) from hv)]
    simp

/-- **The likelihood against a clock up to `κ`**: `E_R[1_F Λ_g(t) (τ_k(κ) - τ_k(u))]` is equal to
`E_R[1_F ∫_(u, κ] Λ_g dτ_k]`, for `F ∈ 𝒥_u`, when `Λ_g` is bounded on `(u, κ]` and `F`. -/
lemma lintegral_invariantLikelihood_mul_clock (hR : IsInvariantPolicy α R) (g : α → ℝ) (k : α)
    (hu : 0 < u) (hF : MeasurableSet[invariantFiltration α u] F) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) {M : ℝ}
    (hM : ∀ ω ∈ F, ω.2 ∈ allocations α → ∀ v ∈ Set.Ioc u (κ ω), invariantLikelihood g v ω ≤ M) :
    ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R =
      ∫⁻ ω in F, ∫⁻ v in Set.Ioc u (κ ω), ENNReal.ofReal (invariantLikelihood g v ω)
        ∂clockMeasure ω.2 k ∂R := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  have hΛ := measurable_invariantLikelihood_prod g
  obtain ⟨w, hw, hwv, hwc⟩ := exists_window_start
  obtain ⟨H, hH, hHm, hpath⟩ := exists_average_clock k hF hκ hκm hwv hwc
  have hvol : ∀ ω : Omega α, ω.2 ∈ allocations α → clockMeasure ω.2 k ≤ volume := fun ω hω ↦
    clockMeasure_le_volume hω k
  -- the two limits
  have hΛ' : ∀ ω : Omega α, Measurable fun v ↦ ENNReal.ofReal (invariantLikelihood g v ω) :=
    measurable_invariantLikelihood_time g
  have hint : ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) ∂R ≠ ⊤ := by
    rw [lintegral_invariantLikelihood hR g (hu.trans_le ((hκ (0, 0)).1.trans (hκ (0, 0)).2))]
    exact ENNReal.one_ne_top
  have hL : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) *
      (∫⁻ v in Set.Ioc u t, H n (ω, v)) ∂R) atTop (𝓝 (∫⁻ ω in F,
        ENNReal.ofReal (invariantLikelihood g t ω) * clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R)) := by
    rw [← lintegral_indicator hFm]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun ω ↦ ENNReal.ofReal (invariantLikelihood g t ω)) (fun n ↦
        ((hΛ.comp measurable_prodMk_right).mul (hH n).lintegral_prod_right').aemeasurable)
      (fun n ↦ hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_) hint
      (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    · have h1 := hpath n ω hω.2 1 measurable_one
      simp only [Pi.one_apply, one_mul] at h1
      have h2 := lintegral_mul_average_le (hvol ω hω.2) hw n (f := 1) (B := 1) (u := u)
        (b := κ ω) fun _ _ ↦ le_rfl
      simp only [Pi.one_apply, one_mul] at h2
      dsimp only
      rw [h1]
      refine (mul_le_mul_right (mul_le_mul' ?_ h2) _).trans_eq (by rw [one_mul, mul_one])
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le) ω
    · have h1 := fun n ↦ hpath n ω hω.2 1 measurable_one
      simp only [Pi.one_apply, one_mul] at h1
      simp only [h1]
      have h2 := tendsto_lintegral_mul_average (hvol ω hω.2) hw (f := 1) measurable_one
        (u := u) (b := κ ω) continuousOn_const ENNReal.one_ne_top fun _ _ ↦ le_rfl
      simp only [Pi.one_apply, one_mul, setLIntegral_one] at h2
      by_cases hωF : ω ∈ F
      · simp only [Set.indicator_of_mem hωF, Pi.one_apply, one_mul]
        exact ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
      · simp [Set.indicator_of_notMem hωF]
  have hr : Tendsto (fun n ↦ ∫⁻ ω, (∫⁻ v in Set.Ioc u t,
      ENNReal.ofReal (invariantLikelihood g v ω) * H n (ω, v)) ∂R) atTop (𝓝 (∫⁻ ω in F,
        ∫⁻ v in Set.Ioc u (κ ω), ENNReal.ofReal (invariantLikelihood g v ω)
          ∂clockMeasure ω.2 k ∂R)) := by
    rw [← lintegral_indicator hFm]
    refine tendsto_lintegral_of_dominated_convergence' (fun _ ↦ ENNReal.ofReal M) (fun n ↦
        (hΛ.mul (hH n)).lintegral_prod_right'.aemeasurable)
      (fun n ↦ hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_) (by simp)
      (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    · dsimp only
      rw [hpath n ω hω.2 _ (hΛ' ω)]
      by_cases hωF : ω ∈ F
      · simp only [Set.indicator_of_mem hωF, Pi.one_apply, one_mul]
        exact lintegral_mul_average_le (hvol ω hω.2) hw n fun v hv ↦
          ENNReal.ofReal_le_ofReal (hM ω hωF hω.2 v hv)
      · simp [Set.indicator_of_notMem hωF]
    · simp only [hpath _ ω hω.2 _ (hΛ' ω)]
      by_cases hωF : ω ∈ F
      · simp only [Set.indicator_of_mem hωF, Pi.one_apply, one_mul]
        refine tendsto_lintegral_mul_average (hvol ω hω.2) hw (hΛ' ω)
          (ENNReal.continuous_ofReal.comp_continuousOn (((flat_martingale hR g).2.1 ω).mono
            fun v hv ↦ hu.trans_le hv.1)) ENNReal.ofReal_ne_top
          fun v hv ↦ ENNReal.ofReal_le_ofReal (hM ω hωF hω.2 v hv)
      · simp [Set.indicator_of_notMem hωF]
  refine tendsto_nhds_unique hL (hr.congr fun n ↦ ?_)
  exact (lintegral_invariantLikelihood_mul_lintegral hR g (hH n) (hHm n)).symm

/-- **The likelihood after `κ`**: if `Λ_g ≤ M` at the states of `G`, and the state is in `G` just
after `κ` on `F ∩ {κ < t}`, then `E_R[1_F 1{κ < t} Λ_g(t)] ≤ M R(F ∩ {κ < t})`, for `F ∈ 𝒥_u`. -/
lemma setLIntegral_invariantLikelihood_lt_le (hR : IsInvariantPolicy α R) (g : α → ℝ)
    (hu : 0 < u) (hF : MeasurableSet[invariantFiltration α u] F) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v})
    {G : Set ((α → ℝ) × (α → ℝ))} (hG : MeasurableSet G) {M : ℝ}
    (hM : ∀ s ∈ G, stateLikelihood g s ≤ M)
    (hκG : ∀ᵐ ω ∂R, ω ∈ F → κ ω < t → ∃ b > κ ω, ∀ v ∈ Set.Ioc (κ ω) b, pathState v ω ∈ G) :
    ∫⁻ ω in F ∩ {ω | κ ω < t}, ENNReal.ofReal (invariantLikelihood g t ω) ∂R ≤
      ENNReal.ofReal M * R (F ∩ {ω | κ ω < t}) := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  have hκM := measurable_of_forall_lt hκ hκm
  have hEm : MeasurableSet (F ∩ {ω | κ ω < t}) := hFm.inter (hκM measurableSet_Iio)
  have hΛ := measurable_invariantLikelihood_prod g
  obtain ⟨w, hw, hwv, hwc⟩ := exists_window_start
  have hwm := fun n ↦ (hwc n).measurable
  -- the times `v` of `(κ, κ + 1/(n+1)]`, for the paths of `F`, with the state at `v` in `G`
  let S : ℕ → Set (Omega α × I) := fun n ↦
    {p | (p.1 ∈ F ∧ pathState p.2 p.1 ∈ G) ∧ κ p.1 < p.2 ∧ w n p.2 ≤ κ p.1}
  have hstm : Measurable fun p : Omega α × I ↦ pathState p.2 p.1 := by
    have h1 : ∀ k, Measurable fun p : Omega α × I ↦ p.1.1 p.2 k := fun k ↦
      Continuous.measurable (by fun_prop)
    have h2 : ∀ k, Measurable fun p : Omega α × I ↦ p.1.2 p.2 k := fun k ↦
      Continuous.measurable (by fun_prop)
    unfold pathState empiricalMean
    fun_prop
  have hS : ∀ n, MeasurableSet (S n) := fun n ↦
    ((measurable_fst hFm).inter (hstm hG)).inter
      ((measurableSet_lt (hκM.comp measurable_fst) measurable_snd).inter
        (measurableSet_le ((hwm n).comp measurable_snd) (hκM.comp measurable_fst)))
  have hSv : ∀ n, ∀ v ∈ Set.Ioc u t,
      Measurable[invariantFiltration α v] fun ω ↦ (S n).indicator (1 : Omega α × I → ℝ≥0∞) (ω, v) :=
    fun n v hv ↦ by
      have h1 := ((invariantFiltration α).mono (hwv n v)) _ (hκm (w n v) ((hwv n v).trans hv.2))
      have h2 : MeasurableSet[invariantFiltration α v] {ω | w n v ≤ κ ω} := by
        rw [show {ω | w n v ≤ κ ω} = {ω | κ ω < w n v}ᶜ by ext; simp]
        exact @MeasurableSet.compl _ _ (invariantFiltration α v) h1
      exact measurable_const.indicator
        (@MeasurableSet.inter _ (invariantFiltration α v) _ _
          (@MeasurableSet.inter _ (invariantFiltration α v) _ _
            ((invariantFiltration α).mono hv.1.le _ hF)
            (measurable_pathState_invariantFiltration v hG))
          (@MeasurableSet.inter _ (invariantFiltration α v) _ _ (hκm v hv.2) h2))
  let X : ℕ → Omega α → ℝ≥0∞ := fun n ω ↦
    ∫⁻ v in Set.Ioc u t, ENNReal.ofReal (n + 1) * (S n).indicator 1 (ω, v)
  have hone : ∀ n : ℕ, ENNReal.ofReal (n + 1) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) = 1 := fun n ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
      ENNReal.ofReal_one]
  have hXle : ∀ n ω, X n ω ≤ (F ∩ {ω | κ ω < t}).indicator 1 ω := fun n ω ↦ by
    by_cases hω : ω ∈ F ∩ {ω | κ ω < t}
    · rw [Set.indicator_of_mem hω, Pi.one_apply, ← hone n]
      simp only [X]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      refine (setLIntegral_le_lintegral _ _).trans ?_
      refine (lintegral_indicator_one (s := {v | (ω, v) ∈ S n})
        (measurable_prodMk_left (hS n))).trans_le ?_
      rw [unitInterval.volume_apply]
      refine (measure_mono (t := Set.Ioc (κ ω : ℝ) (κ ω + 1 / (n + 1))) ?_).trans_eq
        (by rw [Real.volume_Ioc, add_sub_cancel_left])
      rintro _ ⟨v, hv, rfl⟩
      have h1 : (w n v : ℝ) ≤ κ ω := hv.2.2
      rw [hw] at h1
      exact ⟨hv.2.1, by linarith [(le_max_right _ _).trans h1]⟩
    · refine le_of_eq_of_le ?_ zero_le
      rw [← lintegral_zero (μ := volume.restrict (Set.Ioc u t))]
      refine setLIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      rw [Set.indicator_of_notMem fun h : (ω, v) ∈ S n ↦ hω ⟨h.1.1, h.2.1.trans_le hv.2⟩, mul_zero]
  have hXlim : ∀ᵐ ω ∂R, ω ∈ F ∩ {ω | κ ω < t} → ∀ᶠ n in atTop, X n ω = 1 := by
    filter_upwards [hκG] with ω h hω
    obtain ⟨b, hb, hbG⟩ := h hω.1 hω.2
    have hb' : (0 : ℝ) < min (b : ℝ) t - κ ω := sub_pos.2 (lt_min hb hω.2)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hb']
      with n hn
    refine le_antisymm ((hXle n ω).trans_eq (Set.indicator_of_mem hω _)) ?_
    have h1 : (κ ω : ℝ) + 1 / (n + 1) ≤ min (b : ℝ) t := by linarith
    let c : I := ⟨κ ω + 1 / (n + 1), by have := (κ ω).property.1; positivity,
      (h1.trans (min_le_left _ _)).trans b.property.2⟩
    rw [← hone n]
    simp only [X]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    have hvol : ENNReal.ofReal (1 / ((n : ℝ) + 1)) = volume (Set.Ioc (κ ω) c) := by
      rw [unitInterval.volume_Ioc]; congr 1; simp [c]
    rw [hvol, ← setLIntegral_one, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun v ↦ ?_
    by_cases hv : v ∈ Set.Ioc (κ ω) c
    · have h2 : (v : ℝ) ≤ κ ω + 1 / (n + 1) := hv.2
      have h3 : (ω, v) ∈ S n := ⟨⟨hω.1, hbG v ⟨hv.1, Subtype.coe_le_coe.1
        (h2.trans (h1.trans (min_le_left _ _)))⟩⟩, hv.1, by
          rw [← Subtype.coe_le_coe, hw]
          exact max_le (κ ω).property.1 (by linarith)⟩
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem (show v ∈ Set.Ioc u t from
        ⟨(hκ ω).1.trans_lt hv.1, Subtype.coe_le_coe.1 (h2.trans (h1.trans (min_le_right _ _)))⟩),
        Set.indicator_of_mem h3]
      exact le_rfl
    · rw [Set.indicator_of_notMem hv]; exact zero_le
  have hHm : ∀ n : ℕ, Measurable fun p : Omega α × I ↦
      ENNReal.ofReal (n + 1) * (S n).indicator (1 : Omega α × I → ℝ≥0∞) p := fun n ↦
    (measurable_one.indicator (hS n)).const_mul _
  have ht : 0 < t := hu.trans_le ((hκ (0, 0)).1.trans (hκ (0, 0)).2)
  have hlim : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) * X n ω ∂R) atTop
      (𝓝 (∫⁻ ω in F ∩ {ω | κ ω < t}, ENNReal.ofReal (invariantLikelihood g t ω) ∂R)) := by
    rw [← lintegral_indicator hEm]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun ω ↦ ENNReal.ofReal (invariantLikelihood g t ω)) (fun n ↦
        ((hΛ.comp measurable_prodMk_right).mul (hHm n).lintegral_prod_right').aemeasurable)
      (fun n ↦ ae_of_all _ fun ω ↦ (mul_le_mul_right ((hXle n ω).trans
        (Set.indicator_le_self' (fun _ _ ↦ zero_le) ω)) _).trans_eq (mul_one _))
      (by rw [lintegral_invariantLikelihood hR g ht]; exact ENNReal.one_ne_top)
      (hXlim.mono fun ω hω ↦ ?_)
    by_cases h : ω ∈ F ∩ {ω | κ ω < t}
    · rw [Set.indicator_of_mem h]
      refine tendsto_const_nhds.congr' ((hω h).mono fun n hn ↦ ?_)
      simp only [hn, mul_one]
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have h1 := hXle n ω
      rw [Set.indicator_of_notMem h] at h1
      rw [le_antisymm h1 zero_le, mul_zero]
  refine le_of_tendsto' hlim fun n ↦ ?_
  simp only [X]
  rw [lintegral_invariantLikelihood_mul_lintegral hR g (hHm n) fun v hv ↦
    (hSv n v hv).const_mul _]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal M * X n ω ∂R := by
        refine lintegral_mono_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
        simp only [X]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioc fun v hv ↦ ?_
        by_cases h : (ω, v) ∈ S n
        · gcongr
          rw [← stateLikelihood_pathState (unitInterval.nonneg'.trans_lt hv.1) hω.2]
          exact hM _ h.1.2
        · simp [Set.indicator_of_notMem h]
    _ ≤ ENNReal.ofReal M * ∫⁻ ω, (F ∩ {ω | κ ω < t}).indicator 1 ω ∂R := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr with ω
        exact hXle n ω
    _ = _ := by rw [lintegral_indicator_one hEm]

end Likelihood

end Incognita.Exploration.P017
