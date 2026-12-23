/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.IPM
public import Incognita.P013.DistanceLSC
public import Incognita.P013.TypesCount

/-! # P013: the source moment and the target deviations on the grid

[INC-P013, Lemmas `lem:types-source` and `lem:types-dev`] (`types_source`, `types_dev`), with the
paper's proofs. Both sum over the types (`lintegral_comp_empVec_le`) a bound of the form
`binom(n + m, m) e^{-b n}`, and then over `n` (`tsum_choose_mul_exp`). They differ from the lemmas
of [INC-P002] (`Incognita.P002.source_moment`, `Incognita.P002.deviation`) by the exact count of the
types, by Pinsker's inequality with the constant `2 TV²` (`ofReal_two_mul_sq_le_vecKL`), and, for
the source, by the supremum over all the sample sizes inside the expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P013

variable {S : Finset ℝ} {m : ℕ}

/-- The test functions of each of the four distances, restricted to the grid, are a test class of
[INC-P002, def:ipm]. -/
lemma isTestClass_image_unitGrid (m : ℕ) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) :
    IsTestClass ((fun f (y : unitGrid m) ↦ f y) '' 𝓕) := by
  refine ⟨Set.Nonempty.image _ ?_, ?_⟩
  · rcases h𝓕 with rfl | rfl | rfl | rfl
    · exact ⟨id, id_mem_unitTvClass⟩
    · exact ⟨_, ⟨⟨0, by simp⟩, rfl⟩⟩
    · exact ⟨fun _ ↦ 0, measurable_const, fun _ _ ↦ by simp,
        (LipschitzWith.const' 0).lipschitzOnWith⟩
    · exact ⟨id, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ y
    exact (subset_unitTvClass h𝓕 hf).2 y (mem_Icc_of_mem_unitGrid m y.property)

/-- **Pinsker's inequality** with the total variation: `KL(r, p) ≥ 2 t²` when `TV(r, p) ≥ t ≥ 0`
(`ofReal_sq_sum_abs_sub_div_two_le_vecKL`, with `∑_y |r(y) - p(y)| = 2 TV(r, p)`). -/
lemma ofReal_two_mul_sq_le_vecKL {r p : S → ℝ} (hr : r ∈ probVecs S) (hp : p ∈ probVecs S) {t : ℝ}
    (ht : 0 ≤ t) (h : t ≤ ipm (tvClass S) r p) : ENNReal.ofReal (2 * t ^ 2) ≤ vecKL r p := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hp)
  have h0 : ∑ y, (r y - p y) = 0 := by rw [Finset.sum_sub_distrib, hr.2, hp.2, sub_self]
  have habs : ∑ y, |r y - p y| = 2 * ipm (tvClass S) r p - ∑ y, (r y - p y) := by
    rw [ipm_tvClass (by rw [hr.2, hp.2]), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases le_total 0 (r y - p y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  rw [habs, h0, sub_zero]
  nlinarith

/-- [INC-P013, proof of Lemma `lem:types-source`] A type `r` at distance more than `η/2` from `p'`
contributes at most `e^{-n η³/4}` to the exponential moment, with the analysis law
`(1 - η/2) p' + (η/2) r`. -/
lemma exp_mul_vecKL_mix_mul_le {𝓖 : Set (S → ℝ)} (h𝓖 : IsTestClass 𝓖) {r p : S → ℝ}
    (hr : r ∈ probVecs S) (hp : p ∈ probVecs S) (hKL : vecKL r p ≠ ∞) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hfar : η / 2 < ipm 𝓖 r p) (n : ℕ) :
    EReal.exp (((n : ℝ≥0∞) * vecKL r ((1 - η / 2) • p + (η / 2) • r) : ℝ≥0∞) : EReal) *
        ENNReal.ofReal (Real.exp (-(n * (vecKL r p).toReal))) ≤
      ENNReal.ofReal (Real.exp (-(η ^ 3 / 4 * n))) := by
  set k := (vecKL r p).toReal
  have hk : vecKL r p = ENNReal.ofReal k := (ENNReal.ofReal_toReal hKL).symm
  have hpin := ofReal_two_mul_sq_le_vecKL hr hp (by positivity)
    (hfar.le.trans (ipm_mono (fun f hf ↦ h𝓖.2 f hf) h𝓖.1 (fun _ hf ↦ hf) r p))
  rw [hk, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hpin
  have hmix : (n : ℝ≥0∞) * vecKL r ((1 - η / 2) • p + (η / 2) • r) ≤
      ENNReal.ofReal (n * ((1 - η / 2) * k)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by linarith), ← hk]
    gcongr
    exact vecKL_mix_le_mul r p (by positivity) (by linarith)
  have hexp : EReal.exp (((n : ℝ≥0∞) * vecKL r ((1 - η / 2) • p + (η / 2) • r) : ℝ≥0∞) : EReal) ≤
      ENNReal.ofReal (Real.exp (n * ((1 - η / 2) * k))) := by
    refine (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 hmix)).trans_eq ?_
    have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
    have h1 : 0 ≤ 1 - η / 2 := by linarith
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.exp_coe]
  refine (mul_le_mul_left hexp _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h2 : (n : ℝ) * (η / 2) * (2 * (η / 2) ^ 2) ≤ n * (η / 2) * k :=
    mul_le_mul_of_nonneg_left hpin (by positivity)
  linarith

/-- [INC-P013, Lemma `lem:types-source`] The analysis laws `q̄'_n` stay within `η/2` of `p'`, and
`E[sup_n e^{n KL(p̂'_n, q̄'_n)}] ≤ (1 - e^{-η³/4})^{-(m+1)}`. -/
theorem types_source {m : ℕ} (hm : 1 ≤ m) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑(unitGrid m) : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    let 𝓖 : Set (unitGrid m → ℝ) := (fun f (y : unitGrid m) ↦ f y) '' 𝓕
    let p' : unitGrid m → ℝ := lawVec (unitGrid m) P
    let ph : ℕ → Ω → unitGrid m → ℝ := fun n ω ↦
      empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n
    let qbar : ℕ → Ω → unitGrid m → ℝ := fun n ω ↦
      if n = 0 then p'
      else if ipm 𝓖 (ph n ω) p' ≤ η / 2 then ph n ω
      else (1 - η / 2) • p' + (η / 2) • ph n ω
    (∀ᵐ ω ∂μ, ∀ n, ipm 𝓖 (qbar n ω) p' ≤ η / 2) ∧
      ∫⁻ ω, ⨆ n : ℕ, EReal.exp (((n : ℝ≥0∞) * vecKL (ph n ω) (qbar n ω) : ℝ≥0∞) : EReal) ∂μ ≤
        ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1)) := by
  classical
  intro 𝓖 p' ph qbar
  have h𝓖 : IsTestClass 𝓖 := isTestClass_image_unitGrid m h𝓕
  have hS2 : 2 ≤ (unitGrid m).card := by rw [card_unitGrid hm]; omega
  have hp' : p' ∈ probVecs (unitGrid m) := lawVec_mem_probVecs hP
  have hb : 0 < η ^ 3 / 4 := by positivity
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [qbar, ↓reduceIte, ipm_self]
      positivity
    simp only [qbar, hn.ne', ↓reduceIte]
    split_ifs with hnear
    · exact hnear
    have hr : ph n ω ∈ probVecs (unitGrid m) :=
      empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
    rw [(P002.ipm_convex (fun _ ↦ mem_Icc_of_mem_unitGrid m) hS2 h𝓖 hp' hp' hr hr
      ⟨by positivity, by linarith⟩).2.2]
    exact mul_le_of_le_one_right (by positivity) (ipm_le_one h𝓖 hr hp')
  -- the terms of the types far from `p'`
  set g : ℕ → (unitGrid m → ℝ) → ℝ≥0∞ := fun n r ↦ if ipm 𝓖 r p' ≤ η / 2 then 0 else
    EReal.exp (((n : ℝ≥0∞) * vecKL r ((1 - η / 2) • p' + (η / 2) • r) : ℝ≥0∞) : EReal)
  have hpt (ω : Ω) : ⨆ n : ℕ, EReal.exp (((n : ℝ≥0∞) * vecKL (ph n ω) (qbar n ω) : ℝ≥0∞) : EReal) ≤
      1 + ∑' n : ℕ, g (n + 1) (ph (n + 1) ω) := by
    refine iSup_le fun n ↦ ?_
    rcases n with _ | n
    · simp
    by_cases hnear : ipm 𝓖 (ph (n + 1) ω) p' ≤ η / 2
    · simp only [qbar, Nat.succ_ne_zero, hnear, ↓reduceIte, vecKL_self, mul_zero,
        EReal.coe_ennreal_zero, EReal.exp_zero]
      exact le_self_add
    · refine le_trans (le_of_eq ?_)
        ((le_tsum (fun n ↦ g (n + 1) (ph (n + 1) ω)) n).trans le_add_self)
      simp only [qbar, g, Nat.succ_ne_zero, hnear, ↓reduceIte]
  have hterm (n : ℕ) : ∫⁻ ω, g (n + 1) (ph (n + 1) ω) ∂μ ≤ ((n + 1 + m).choose m : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (-(η ^ 3 / 4 * ((n + 1 : ℕ) : ℝ)))) := by
    refine lintegral_comp_empVec_le (card_unitGrid hm) hP hX hlaw hind (by omega)
      fun r hr hKL ↦ ?_
    simp only [g]
    split_ifs with hnear
    · rw [zero_mul]; exact bot_le
    · exact exp_mul_vecKL_mix_mul_le h𝓖 hr hp' hKL hη hη1 (not_le.1 hnear) (n + 1)
  calc _ ≤ ∫⁻ ω, (1 + ∑' n : ℕ, g (n + 1) (ph (n + 1) ω)) ∂μ := lintegral_mono hpt
    _ = 1 + ∑' n : ℕ, ∫⁻ ω, g (n + 1) (ph (n + 1) ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun n ↦ (measurable_comp_empVec hX (n + 1) (g (n + 1))).aemeasurable]
    _ ≤ 1 + ENNReal.ofReal (1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1) - 1) := by
        rw [← tsum_choose_mul_exp m hb]
        gcongr with n
        exact hterm n
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
          (sub_nonneg.2 (one_le_one_div_one_sub_exp_pow m hb)), add_sub_cancel]

/-- [INC-P013, proof of Lemma `lem:types-dev`] If `s H_ϱ(r) > u ≥ 0` for a law `r`, with
`θ = min (ε, ϱ)`, then `s KL(r, p) ≥ u + 2 θ³ s`: the law `r` is not feasible in `H_ϱ`, so
`TV(r, p) ≥ θ`, and the mixture `(1 - θ) p + θ r` is feasible. -/
lemma add_le_mul_vecKL_of_lt_mul_iInf (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    {𝓖 : Set (S → ℝ)} (h𝓖 : IsTestClass 𝓖) {r p : S → ℝ} (hr : r ∈ probVecs S)
    (hp : p ∈ probVecs S) (hKL : vecKL r p ≠ ∞) {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hϱ : 0 < ϱ) (hθ : θ = min ε ϱ) {s : ℕ} {u : ℝ}
    (hlt : ENNReal.ofReal u < (s : ℝ≥0∞) *
      ⨅ q ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓖 q p ≤ ϱ}, vecKL r q) :
    u + 2 * θ ^ 3 * s ≤ s * (vecKL r p).toReal := by
  set k := (vecKL r p).toReal
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hk : vecKL r p = ENNReal.ofReal k := (ENNReal.ofReal_toReal hKL).symm
  have hθ0 : 0 < θ := hθ ▸ lt_min hε.1 hϱ
  have hθε : θ ≤ ε := hθ ▸ min_le_left _ _
  have hθϱ : θ ≤ ϱ := hθ ▸ min_le_right _ _
  have hθ1 : θ ≤ 1 := hθε.trans hε.2
  -- `r` is not feasible, so it is far from `p`
  have hfar : θ ≤ ipm (tvClass S) r p := by
    by_contra! hlt'
    refine ENNReal.not_lt_zero (hlt.trans_le ((mul_le_mul_right
      (iInf₂_le r ⟨hr, ?_, ?_⟩) _).trans_eq (by rw [vecKL_self, mul_zero])))
    · have h := vecMean_sub_le_mul_ipm_tvClass hS hp hr
      rw [(P002.ipm_pseudometric hS hS2 tvClass_isTestClass hp hr hr).1] at h
      linarith
    · have h : ipm 𝓖 r p ≤ ipm (tvClass S) r p :=
        ipm_mono (fun f hf ↦ h𝓖.2 f hf) h𝓖.1 (fun _ hf ↦ hf) r p
      linarith
  have hpin := ofReal_two_mul_sq_le_vecKL hr hp hθ0.le hfar
  rw [hk, ENNReal.ofReal_le_ofReal_iff hk0] at hpin
  -- the mixture is feasible
  have hmem : (1 - θ) • p + θ • r ∈
      {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓖 q p ≤ ϱ} := by
    refine ⟨smul_add_smul_mem_probVecs hp hr hθ0.le hθ1, ?_, ?_⟩
    · rw [vecMean_smul_add_smul]
      nlinarith [vecMean_nonneg hS hr, vecMean_le_of_le (fun y hy ↦ (hS y hy).2) hp]
    · rw [(P002.ipm_convex hS hS2 h𝓖 hp hp hr hr ⟨hθ0.le, hθ1⟩).2.2]
      exact (mul_le_of_le_one_right hθ0.le (ipm_le_one h𝓖 hr hp)).trans hθϱ
  have hH := hlt.trans_le (mul_le_mul_right ((iInf₂_le _ hmem).trans
    (vecKL_mix_le_mul r p hθ0.le hθ1)) (s : ℝ≥0∞))
  rw [hk, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg s)] at hH
  have hus := (ENNReal.ofReal_lt_ofReal_iff'.1 hH).1
  have h2 : (s : ℝ) * θ * (2 * θ ^ 2) ≤ s * θ * k :=
    mul_le_mul_of_nonneg_left hpin (by positivity)
  linarith

/-- [INC-P013, Lemma `lem:types-dev`] The probabilities that `s H_ϱ(p̂_s)` exceeds `u` sum over `s`
to at most `e^{-u} ((1 - e^{-2θ³})^{-(m+1)} - 1)`. The hypotheses `ϱ ≤ 1` and `u ≥ 0` are not
used. -/
theorem types_dev {m : ℕ} (hm : 1 ≤ m) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑(unitGrid m) : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {ε ϱ θ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hϱ : ϱ ∈ Set.Ioc (0 : ℝ) 1)
    (hθ : θ = min ε ϱ) {u : ℝ} (_hu : 0 ≤ u) :
    let 𝓖 : Set (unitGrid m → ℝ) := (fun f (y : unitGrid m) ↦ f y) '' 𝓕
    let p : unitGrid m → ℝ := lawVec (unitGrid m) P
    let H : (unitGrid m → ℝ) → ℝ≥0∞ := fun r ↦
      ⨅ q ∈ {q ∈ probVecs (unitGrid m) | vecMean p - ε ≤ vecMean q ∧ ipm 𝓖 q p ≤ ϱ}, vecKL r q
    let ph : ℕ → Ω → unitGrid m → ℝ := fun s ω ↦
      empVec (fun y : unitGrid m ↦ ∑ j ∈ Finset.range s, if X j ω = (y : ℝ) then 1 else 0) s
    ∑' s : ℕ, μ {ω | ENNReal.ofReal u < ((s + 1 : ℕ) : ℝ≥0∞) * H (ph (s + 1) ω)} ≤
      ENNReal.ofReal
        (Real.exp (-u) * (1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1)) := by
  classical
  intro 𝓖 p H ph
  have h𝓖 : IsTestClass 𝓖 := isTestClass_image_unitGrid m h𝓕
  have hS2 : 2 ≤ (unitGrid m).card := by rw [card_unitGrid hm]; omega
  have hp : p ∈ probVecs (unitGrid m) := lawVec_mem_probVecs hP
  have hθ0 : 0 < θ := hθ ▸ lt_min hε.1 hϱ.1
  have hterm (s : ℕ) : μ {ω | ENNReal.ofReal u < ((s + 1 : ℕ) : ℝ≥0∞) * H (ph (s + 1) ω)} ≤
      ENNReal.ofReal (Real.exp (-u)) * (((s + 1 + m).choose m : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-(2 * θ ^ 3 * ((s + 1 : ℕ) : ℝ))))) := by
    set A : Set (unitGrid m → ℝ) := {r | ENNReal.ofReal u < ((s + 1 : ℕ) : ℝ≥0∞) * H r}
    have hA : MeasurableSet {ω | ph (s + 1) ω ∈ A} :=
      measurableSet_setOfPred.2 (measurable_comp_empVec hX (s + 1) (· ∈ A))
    calc μ {ω | ph (s + 1) ω ∈ A} = ∫⁻ ω, A.indicator 1 (ph (s + 1) ω) ∂μ :=
          (lintegral_indicator_one hA).symm
      _ ≤ ((s + 1 + m).choose m : ℝ≥0∞) *
          ENNReal.ofReal (Real.exp (-u - 2 * θ ^ 3 * ((s + 1 : ℕ) : ℝ))) := by
          refine lintegral_comp_empVec_le (card_unitGrid hm) hP hX hlaw hind (by omega)
            fun r hr hKL ↦ ?_
          by_cases hrA : r ∈ A
          · rw [Set.indicator_of_mem hrA, Pi.one_apply, one_mul]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h := add_le_mul_vecKL_of_lt_mul_iInf (fun _ ↦ mem_Icc_of_mem_unitGrid m) hS2 h𝓖
              hr hp hKL hε hϱ.1 hθ hrA
            linarith
          · rw [Set.indicator_of_notMem hrA, zero_mul]; exact bot_le
      _ = _ := by
          rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_choose_mul_exp m (by positivity),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end Incognita.P013
