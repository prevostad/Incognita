/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Deviations
public import Incognita.P004.TimeUniform
public import Incognita.P006.KInf
public import Incognita.TransferBandits.RobustRuns
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import Mathlib.Topology.Instances.ENat

/-! # P021: deviations of the empirical divergence

[INC-P021, Lemmas `lem:uniform` and `lem:typical`]. `P` is a law on `[0, 1]` and
`P̂_n = n⁻¹ • ∑_{l < n} δ_{X l}` the empirical law of an i.i.d. sequence of law `P`.

## Main statements

* `true_mean_evidence` (lem:uniform), from `Incognita.P004.kinf_time_uniform`: the divergences of
  an empirical law on `[0, 1]` from the laws on `(-∞, 1]` and from those on `[0, 1]` are equal.
* `dInf_add_two_mul_sq_le`: `𝒦_inf(P, μ - h) + 2h² ≤ 𝒦_inf(P, μ)` for `0 ≤ h ≤ μ - m(P)`
  [GHMS22, Lemma 11, (20)].
* `false_mean_evidence` (lem:typical), from `Incognita.P000.kinf_lower_deviation` at finitely many
  levels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits
open Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.P021

/-! ### Evidence against the true mean -/

/-- [INC-P021, Lemma `lem:uniform`] **Evidence against the true mean**: with probability at least
`1 - e^{-u}`, the empirical evidence `n 𝒦_inf(P̂_n, m(P))` against the true mean is at most
`u + log (n + 1)` for all the sample sizes at once. -/
theorem true_mean_evidence {P : Measure ℝ} (hP : P ∈ unitLaws) (hm : P[id] ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P μ) (hind : iIndepFun X μ) {u : ℝ} (hu : 0 ≤ u) :
    μ {ω | ∃ n : ℕ, 1 ≤ n ∧ ENNReal.ofReal (u + Real.log (n + 1)) <
        n * dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) P[id]} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  have hP1 : P ∈ StochasticBandits.semiBoundedMomentLaws 1 \ {Measure.dirac 1} := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [StochasticBandits.semiBoundedMomentLaws_one]
      exact StochasticBandits.unitLaws_subset_semiBoundedLaws hP
    · rw [Set.mem_singleton_iff.1 h] at hm
      simp at hm
  refine (measure_mono_ae ?_).trans (P004.kinf_time_uniform hP1 hX hind u)
  filter_upwards [P000.ae_forall_mem_Icc hP hX] with ω hω
  rintro ⟨n, hn, h⟩
  refine ⟨n, hn, ?_⟩
  have h1 := P004.dInf_empirical_eq_dInf_unitLaws (m := 0) hm.1.le hm.2 hn
    (fun l _ ↦ (hω l).1) fun l _ ↦ (hω l).2
  simp only [sub_zero, div_one] at h1
  rw [h1]
  have h2 := EReal.coe_ennreal_lt_coe_ennreal_iff.2 h
  rw [EReal.coe_ennreal_ofReal, max_eq_left
    (add_nonneg hu (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))),
    EReal.coe_ennreal_mul] at h2
  refine EReal.le_sub_iff_add_le (by simp) (by simp) |>.2 ?_
  rw [← EReal.coe_add]
  exact h2.le

/-! ### The increments of the divergence -/

/-- The increments of `𝒦_inf` in the level [GHMS22, Lemma 11, (20)]:
`𝒦_inf(P, μ - h) + 2h² ≤ 𝒦_inf(P, μ)` for `0 ≤ h ≤ μ - m(P)`. A competitor `Q` at the level `μ`
mixed with `P`, with the weight `h/(m(Q) - m(P))` of `P`, is a competitor at the level `μ - h`; the
divergence is convex, and `KL(P, Q) ≥ 2 (m(Q) - m(P))²`. -/
lemma dInf_add_two_mul_sq_le {P : Measure ℝ} (hP : P ∈ unitLaws) {μ h : ℝ} (h0 : 0 ≤ h)
    (hh : h ≤ μ - P[id]) :
    dInf unitLaws P (μ - h) + ENNReal.ofReal (2 * h ^ 2) ≤ dInf unitLaws P μ := by
  refine le_dInf_iff.2 fun Q hQ hQm ↦ ?_
  have := hP.1
  have := hQ.1
  rcases eq_or_ne (klDiv P Q) ∞ with htop | htop
  · rw [htop]
    exact le_top
  set d := Q[id] - P[id] with hd
  have hd0 : 0 < d := by linarith
  have hhd : h / d ≤ 1 := (div_le_one hd0).2 (by linarith)
  have hhd0 : 0 ≤ h / d := div_nonneg h0 hd0.le
  obtain ⟨hR, hRm⟩ := BatchedBandits.mix_mem_unitLaws hP hQ (sub_nonneg.2 hhd)
    (sub_le_self 1 hhd0)
  have h1 : dInf unitLaws P (μ - h) ≤ ENNReal.ofReal (1 - h / d) * klDiv P Q := by
    refine (dInf_le hR ?_).trans
      (klDiv_mix_le_mul (μ := P) (ν := Q) (sub_nonneg.2 hhd) (sub_le_self 1 hhd0))
    rw [hRm]
    have h2 : h / d * d = h := div_mul_cancel₀ _ hd0.ne'
    have h3 : (1 - (1 - h / d)) * P[id] + (1 - h / d) * Q[id] = Q[id] - h / d * d := by
      rw [hd]
      ring
    rw [h3, h2]
    linarith
  -- Pinsker's inequality for the means
  have h2 : ENNReal.ofReal (2 * d ^ 2) ≤ klDiv P Q := by
    have hp := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP
    have hq := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hQ
    rw [hd, ← neg_sub, neg_sq]
    exact (LMLExplore.ofReal_two_mul_sq_le_klBer hp hq).trans
      (LMLExplore.klBer_integral_le_klDiv hP.2 hQ.2)
  have h3 : ENNReal.ofReal (2 * h ^ 2) ≤ ENNReal.ofReal (h / d) * klDiv P Q := by
    refine le_trans ?_ (mul_le_mul_right h2 _)
    rw [← ENNReal.ofReal_mul hhd0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : h / d * (2 * d ^ 2) = 2 * (h * d) := by field_simp
    rw [h4]
    nlinarith
  calc _ ≤ ENNReal.ofReal (1 - h / d) * klDiv P Q + ENNReal.ofReal (h / d) * klDiv P Q :=
        add_le_add h1 h3
    _ = klDiv P Q := by
        rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 hhd) hhd0]
        simp

/-! ### Evidence against false means -/

/-- [INC-P021, proof of Lemma `lem:typical`, Step 1] Finitely many levels suffice: with the levels
`s_l = l η (1 - x)/2`, `l ≤ m`, if the divergence of `G` is below that of `P` by more than `η` at a
level of `[0, x]`, it is below it by more than `η/2` at some `s_l` of `[0, x]`. -/
lemma exists_level_of_add_lt {P G : Measure ℝ} (hP : P ∈ unitLaws) {x η s : ℝ} (hx : x < 1)
    (hη : 0 < η) (hs : s ∈ Set.Icc 0 x)
    (h : dInf unitLaws G s + ENNReal.ofReal η < dInf unitLaws P s) :
    ∃ l ≤ ⌊x / (η * (1 - x) / 2)⌋₊, l * (η * (1 - x) / 2) ∈ Set.Icc 0 x ∧
      dInf unitLaws G (l * (η * (1 - x) / 2)) + ENNReal.ofReal (η / 2) ≤
        dInf unitLaws P (l * (η * (1 - x) / 2)) := by
  have h1x : 0 < 1 - x := sub_pos.2 hx
  set δ := η * (1 - x) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set l := ⌊s / δ⌋₊ with hl
  have h1 : l * δ ≤ s := (le_div_iff₀ hδ0).1 (Nat.floor_le (div_nonneg hs.1 hδ0.le))
  have h2 : s - δ ≤ l * δ := by
    have := (div_lt_iff₀ hδ0).1 (Nat.lt_floor_add_one (s / δ))
    rw [← hl] at this
    linarith
  refine ⟨l, Nat.floor_le_floor (div_le_div_of_nonneg_right hs.2 hδ0.le),
    ⟨by positivity, h1.trans hs.2⟩, ?_⟩
  have h3 : dInf unitLaws P s ≤ dInf unitLaws P (l * δ) + ENNReal.ofReal (η / 2) := by
    refine (BatchedBandits.dInf_unitLaws_le_add hP (ε := δ) (hs.2.trans_lt hx)).trans
      (add_le_add (BatchedBandits.dInf_mono _ _ h2) (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_iff₀ (by linarith [hs.2]), hδ]
    nlinarith [hs.2]
  have h4 : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := η / 2))).1 ?_
  rw [add_assoc, ← h4]
  exact ((add_le_add_left (BatchedBandits.dInf_mono _ _ h1) _).trans h.le).trans h3

/-- A level of `[0, x]` at which the divergence of `G` is below that of `P` by more than `η` may be
taken rational: the two divergences are monotone and continuous in the level. -/
lemma exists_rat_level_iff {P G : Measure ℝ} (hP : P ∈ unitLaws) {x η : ℝ} (hx : x < 1) :
    (∃ s ∈ Set.Icc 0 x, dInf unitLaws G s + ENNReal.ofReal η < dInf unitLaws P s) ↔
      ∃ q : ℚ, (q : ℝ) ∈ Set.Icc 0 x ∧
        dInf unitLaws G q + ENNReal.ofReal η < dInf unitLaws P q := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ?_, fun ⟨q, hq, h⟩ ↦ ⟨q, hq, h⟩⟩
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hs0 : 0 < s := hs.1.lt_of_ne fun h0 ↦ by
    rw [← h0, dInf_unitLaws_zero hP] at h
    exact not_lt_zero h
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 h
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hs0 (sub_lt_self s (mul_pos hε' h1s)))
  refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans hs.2⟩, ?_⟩
  have h3 : dInf unitLaws P s ≤ dInf unitLaws P q + ε := by
    refine (BatchedBandits.dInf_unitLaws_le_add hP (ε := s - q) (by linarith)).trans ?_
    rw [sub_sub_cancel]
    refine add_le_add le_rfl (ENNReal.ofReal_le_of_le_toReal ?_)
    rw [ENNReal.coe_toReal, div_le_iff₀ h1s]
    linarith [(le_max_right _ _).trans hq1.le]
  refine lt_of_le_of_lt (add_le_add_left (BatchedBandits.dInf_mono _ _ hq2.le) _) ?_
  exact (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).1 (hlt.trans_le h3)

/-- For `n ≥ 1` and `s < 1`, `𝒦_inf(P̂_n, s)` is a measurable function of the sequence. -/
lemma measurable_dInf_empirical {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s < 1) :
    Measurable fun y : ℕ → ℝ ↦
      dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : ∀ y : ℕ → ℝ, IsProbabilityMeasure
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) := fun y ↦ ⟨by
    simp [ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)]⟩
  have hm : Measurable fun y : ℕ → ℝ ↦
      (n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun l _ ↦ ((Measure.measurable_coe hA).comp
      (Measure.measurable_dirac.comp (measurable_pi_apply l)))).const_mul _
  exact (measurable_dInf_unitLaws hs).comp (hm.subtype_mk (h := hp))

/-- `τ` is a measurable function of the sequence. -/
lemma measurable_lastUnderestimate {P : Measure ℝ} (hP : P ∈ unitLaws) {x : ℝ} (hx : x < 1)
    (η : ℝ) : Measurable (lastUnderestimate P x η) := by
  have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  refine measurable_of_Ioi fun k ↦ ?_
  have h : lastUnderestimate P x η ⁻¹' Set.Ioi k = ⋃ n : ℕ, ⋃ _ : 1 ≤ n ∧ k < n, ⋃ q : ℚ,
      ⋃ _ : (q : ℝ) ∈ Set.Icc 0 x, {y : ℕ → ℝ | dInf unitLaws
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) q + ENNReal.ofReal η <
          dInf unitLaws P q} := by
    ext y
    simp only [lastUnderestimate, Set.mem_preimage, Set.mem_Ioi, lt_iSup_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, exists_rat_level_iff hP hx]
    exact exists_congr fun n ↦ by tauto
  rw [h]
  exact .iUnion fun n ↦ .iUnion fun hn ↦ .iUnion fun q ↦ .iUnion fun hq ↦ measurableSet_lt
    ((measurable_dInf_empirical hn.1 (hq.2.trans_lt hx)).add_const _) measurable_const

/-- [INC-P021, Lemma `lem:typical`] **Evidence against false means**: the last sample size at which
the empirical divergence is below the true one by more than `η`, at some level of `[0, x]`, has an
exponential tail; in particular its expectation is finite. -/
theorem false_mean_evidence {P : Measure ℝ} (hP : P ∈ unitLaws) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) P μ)
    (hind : iIndepFun X μ) {x η : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hη : 0 < η) :
    (∃ C g : ℝ, 0 < C ∧ 0 < g ∧ ∀ n : ℕ, 1 ≤ n →
      μ {ω | (n : ℕ∞) ≤ lastUnderestimate P x η fun l ↦ X l ω} ≤
        ENNReal.ofReal (C * Real.exp (-(g * n)))) ∧
    ∫⁻ ω, (lastUnderestimate P x η fun l ↦ X l ω : ℝ≥0∞) ∂μ < ∞ := by
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  set δ := η * (1 - x) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set m := ⌊x / δ⌋₊ with hm
  -- the rate of `kinf_lower_deviation` at the level `s` and the accuracy `η/2`
  let R : ℝ → ℝ := fun s ↦ Real.log (1 / (1 - s)) - Real.log (1 - Real.exp (-(η / 2 / 4)))
  have hexp : Real.exp (-(η / 2 / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlog : Real.log (1 - Real.exp (-(η / 2 / 4))) < 0 :=
    Real.log_neg (by linarith) (by linarith [Real.exp_pos (-(η / 2 / 4))])
  have hR0 : ∀ s ∈ Set.Icc 0 x, 0 < R s := fun s hs ↦ by
    have : 0 ≤ Real.log (1 / (1 - s)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith [hs.2])]; linarith [hs.1])
    linarith
  have hR1 : ∀ s ∈ Set.Icc 0 x, R s ≤ R x := fun s hs ↦ by
    refine sub_le_sub_right (Real.log_le_log (one_div_pos.2 (by linarith [hs.2])) ?_) _
    exact one_div_le_one_div_of_le h1x (by linarith [hs.2])
  set g := (η / 2) ^ 2 / (2 * R x ^ 2) with hg
  have hRx := hR0 x ⟨hx.1, le_rfl⟩
  have hg0 : 0 < g := by positivity
  have hq1 : Real.exp (-g) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq : 0 < 1 - Real.exp (-g) := by linarith
  -- one sample size
  have hone : ∀ n : ℕ, 1 ≤ n → μ {ω | ∃ s ∈ Set.Icc 0 x,
      dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω)) s +
        ENNReal.ofReal η < dInf unitLaws P s} ≤
      ENNReal.ofReal ((m + 1) * Real.exp (-(g * n))) := fun n hn ↦ by
    calc _ ≤ μ (⋃ l ∈ Finset.range (m + 1), {ω | l * δ ∈ Set.Icc 0 x ∧
          dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)) (l * δ) +
            ENNReal.ofReal (η / 2) ≤ dInf unitLaws P (l * δ)}) := by
          refine measure_mono fun ω ⟨s, hs, h⟩ ↦ ?_
          obtain ⟨l, hl, h1, h2⟩ := exists_level_of_add_lt hP hx.2 hη hs h
          exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
            ⟨h1, h2⟩
      _ ≤ ∑ l ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-(g * n))) := by
          refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          by_cases hl : (l : ℝ) * δ ∈ Set.Icc 0 x
          · refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω h ↦ h.2)).trans
              ((P000.kinf_lower_deviation hP hind hX hl.1 (hl.2.trans_lt hx.2) (half_pos hη)
                hn).trans (ENNReal.ofReal_le_ofReal ?_))
            refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ?_ n.cast_nonneg))
            have h1 := hR0 _ hl
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by gcongr; exact hR1 _ hl)
          · simp [hl]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          norm_cast
  have htail : ∀ n : ℕ, 1 ≤ n → μ {ω | (n : ℕ∞) ≤ lastUnderestimate P x η fun l ↦ X l ω} ≤
      ENNReal.ofReal ((m + 1) / (1 - Real.exp (-g)) * Real.exp (-(g * n))) := fun n hn ↦ by
    have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left
      ((m + 1) * Real.exp (-(g * n)))
    have hterm : ∀ k : ℕ, (m + 1) * Real.exp (-(g * (n + k : ℕ))) =
        (m + 1) * Real.exp (-(g * n)) * Real.exp (-g) ^ k := fun k ↦ by
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
    calc _ ≤ μ (⋃ k : ℕ, {ω | ∃ s ∈ Set.Icc 0 x, dInf unitLaws (((n + k : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ l ∈ Finset.range (n + k), Measure.dirac (X l ω)) s +
            ENNReal.ofReal η < dInf unitLaws P s}) := by
          refine measure_mono fun ω h ↦ ?_
          by_contra hno
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hno
          have h1 : lastUnderestimate P x η (fun l ↦ X l ω) ≤ (n - 1 : ℕ) := by
            refine iSup₂_le fun n' hn' ↦ Nat.cast_le.2 ?_
            by_contra hlt
            have h2 := hno (n' - n)
            rw [Nat.add_sub_cancel' (by omega)] at h2
            exact (not_exists.2 h2) hn'.2
          have h2 := Nat.cast_le.1 (le_trans h h1)
          omega
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((m + 1) * Real.exp (-(g * (n + k : ℕ)))) :=
          (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ hone (n + k) (by omega))
      _ = _ := by
          simp only [hterm]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeo.summable, hgeo.tsum_eq]
          congr 1
          ring
  have hC : 0 < (m + 1) / (1 - Real.exp (-g)) := by positivity
  refine ⟨⟨_, g, hC, hg0, htail⟩, ?_⟩
  have hae : AEMeasurable (fun ω ↦ lastUnderestimate P x η fun l ↦ X l ω) μ :=
    (measurable_lastUnderestimate hP hx.2 η).comp_aemeasurable
      (aemeasurable_pi_iff.2 fun l ↦ (hX l).aemeasurable)
  rw [lintegral_toENNReal_eq_tsum_measure_lt hae]
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq1).mul_left
    ((m + 1) / (1 - Real.exp (-g)) * Real.exp (-g))
  refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ((measure_mono fun ω h ↦ ?_).trans
    (htail (n + 1) (by omega))).trans_eq (congrArg ENNReal.ofReal
      (?_ : _ = (m + 1) / (1 - Real.exp (-g)) * Real.exp (-g) * Real.exp (-g) ^ n))) ?_
  · have h1 : (n : ℕ∞) < lastUnderestimate P x η fun l ↦ X l ω := h
    exact_mod_cast Order.add_one_le_of_lt h1
  · rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeo.summable]
    exact ENNReal.ofReal_lt_top

end Incognita.P021
