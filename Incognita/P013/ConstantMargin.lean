/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ConstantContinuity
public import Incognita.P013.SuboptimalArm

/-! # P013: the programme beyond the constant, uniformly in the source ratio

The deterministic part of the proof of [INC-P013, Lemma `lem:sub-sched`(b)].

* `exists_finset_nodes`: a continuous nonnegative function on `[0, ∞)` is approached from the left
  by its values at finitely many nodes.
* `exists_uniform_margin`: for `μ⋆ < 1`, the programme at the weights `(D_a(c) + 2γ, c)` is more
  than some `ℓ > 1`, uniformly in `c ≥ 0` and in the laws near `(ν_a, ν'_a)` in `W₁`. When `c` is
  small the source law is arbitrary, as the node below `c` is then `0`.
* `card_programme_le`: the count of `highPullCount_le_card` is at most `x log T` plus the number of
  deviations of the empirical laws of the arm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval Topology

namespace Incognita.P013

/-- A continuous nonnegative function `D` on `[0, ∞)` has a finite set `S` of nodes such that every
`c ≥ 0` has a node `s ≤ c` with `D(s) ≤ D(c) + γ`. -/
lemma exists_finset_nodes {D : ℝ → ℝ} (hcont : ContinuousOn D (Set.Ici 0)) (h0 : ∀ c, 0 ≤ D c)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : Finset ℝ, (∀ s ∈ S, 0 ≤ s) ∧ ∀ c, 0 ≤ c → ∃ s ∈ S, s ≤ c ∧ D s ≤ D c + γ := by
  classical
  -- beyond `C`, the function is almost at its infimum
  have hbdd : BddBelow (D '' Set.Ici 0) := ⟨0, by rintro _ ⟨c, -, rfl⟩; exact h0 c⟩
  obtain ⟨_, ⟨C, hC, rfl⟩, hCγ⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ici.image D)
    (lt_add_of_pos_right (sInf (D '' Set.Ici 0)) hγ)
  have hC0 : 0 ≤ C := hC
  -- on `[0, C]`, the function is uniformly continuous
  have hcC : ContinuousOn D (Set.Icc 0 C) := hcont.mono fun _ hx ↦ hx.1
  obtain ⟨h, hh, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcC) γ hγ
  have hh2 : 0 < h / 2 := half_pos hh
  refine ⟨insert C ((range (⌊C / (h / 2)⌋₊ + 1)).image fun j : ℕ ↦ (j : ℝ) * (h / 2)), ?_, ?_⟩
  · intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · exact hC0
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hs
      positivity
  intro c hc
  rcases le_or_gt C c with hCc | hcC
  · refine ⟨C, mem_insert_self _ _, hCc, hCγ.le.trans ?_⟩
    gcongr
    exact csInf_le hbdd ⟨c, hc, rfl⟩
  have hjc : (⌊c / (h / 2)⌋₊ : ℝ) * (h / 2) ≤ c :=
    (le_div_iff₀ hh2).1 (Nat.floor_le (by positivity))
  have hcj : c < (⌊c / (h / 2)⌋₊ + 1 : ℝ) * (h / 2) := (div_lt_iff₀ hh2).1 (Nat.lt_floor_add_one _)
  refine ⟨⌊c / (h / 2)⌋₊ * (h / 2), mem_insert_of_mem (mem_image.2 ⟨_, mem_range.2
    (Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr))), rfl⟩), hjc, ?_⟩
  have hd := hunif (⌊c / (h / 2)⌋₊ * (h / 2)) ⟨by positivity, hjc.trans hcC.le⟩ c ⟨hc, hcC.le⟩ (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hd
  linarith [hd.2]

/-- [INC-P013, proof of Lemma `lem:sub-sched`(b)] For `μ_a < μ⋆ < 1`, the programme at the weights
`(D_a(c) + 2γ, c)` is more than some `ℓ > 1`, uniformly in `c ≥ 0`, in the laws within `ϱ` of
`(ν_a, ν'_a)` in `W₁` and in the levels within `ϱ` of `μ⋆`. For `c < c₁` the source law is an
arbitrary measure. -/
lemma exists_uniform_margin {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ ϱ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r P ≤ ϱ → ∀ (r' : Measure ℝ) (c : ℝ), 0 ≤ c →
        (c < c₁ ∨ ∃ R' ∈ unitIntervalLaws, (R' : Measure ℝ) = r' ∧
          unitIpm unitW1Class R' P' ≤ ϱ) → ∀ μ' : ℝ, |μ' - μ| ≤ ϱ →
        ENNReal.ofReal ℓ <
          unitProgramme 𝓕 l r r' μ' (unitDriftConstant 𝓕 l P P' μ c + 2 * γ) c := by
  set D : ℝ → ℝ := unitDriftConstant 𝓕 l P P' μ with hD
  have hD0 (c : ℝ) : 0 ≤ D c := Real.sInf_nonneg fun y hy ↦ hy.1.le
  obtain ⟨S, hS0, hS⟩ := exists_finset_nodes (constant_continuous h𝓕 hl hP hP' hμ hμ1).1 hD0 hγ
  -- `ℓ`, for all the nodes
  have hℓ : ∀ᶠ ℓ : ℝ in 𝓝[>] 1, ∀ s ∈ S,
      ENNReal.ofReal ℓ < unitProgramme 𝓕 l P P' μ (D s + γ) s := by
    refine (Finset.eventually_all S).2 fun s _ ↦ ?_
    have h1 : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h1.eventually_lt_const (one_lt_unitProgramme 𝓕 l P' hP hμ hμ1.le (by linarith))
  obtain ⟨ℓ, hℓS, hℓ1⟩ := (hℓ.and self_mem_nhdsWithin).exists
  -- `c₁`, below the positive nodes
  have hc₁ : ∀ᶠ c₁ : ℝ in 𝓝[>] 0, ∀ s ∈ S, s < c₁ → s = 0 := by
    refine (Finset.eventually_all S).2 fun s hs ↦ ?_
    rcases (hS0 s hs).eq_or_lt with rfl | h
    · exact .of_forall fun _ _ ↦ rfl
    · filter_upwards [Ioo_mem_nhdsGT h] with c hc hsc using absurd hsc hc.2.not_gt
  obtain ⟨c₁, hc₁S, hc₁0⟩ := (hc₁.and self_mem_nhdsWithin).exists
  -- `ϱ`, for all the nodes
  have hϱ : ∀ᶠ ϱ : ℝ in 𝓝[>] 0, ∀ s ∈ S, ∀ r ∈ unitIntervalLaws, ∀ r' ∈ unitIntervalLaws,
      ∀ μ' : ℝ, unitIpm unitW1Class r P ≤ ϱ → unitIpm unitW1Class r' P' ≤ ϱ → |μ' - μ| ≤ ϱ →
        ENNReal.ofReal ℓ < unitProgramme 𝓕 l r r' μ' (D s + γ) s := by
    refine (Finset.eventually_all S).2 fun s hs ↦ ?_
    obtain ⟨ϱ₀, hϱ₀, H⟩ := (programme_lsc h𝓕 hl (add_nonneg (hD0 s) hγ.le) rfl).2.2.2.1 P hP P' hP'
      s (hS0 s hs) μ _ (hℓS s hs)
    filter_upwards [Ioo_mem_nhdsGT hϱ₀] with ϱ hϱ r hr r' hr' μ' h1 h2 h3
    exact H r hr r' hr' s (hS0 s hs) μ' (h1.trans hϱ.2.le) (h2.trans hϱ.2.le)
      (by simpa using hϱ₀.le) (h3.trans hϱ.2.le)
  obtain ⟨ϱ, hϱS, hϱ01⟩ := (hϱ.and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  refine ⟨c₁, hc₁0, ℓ, hℓ1, ϱ, hϱ01, fun r hr hrP r' c hc hr' μ' hμ' ↦ ?_⟩
  obtain ⟨s, hs, hsc, hDs⟩ := hS c hc
  refine lt_of_lt_of_le ?_ (unitProgramme_mono 𝓕 l r r' μ' (x := D s + γ) (by linarith) hsc)
  rcases hr' with hcc | ⟨R', hR', rfl, hRP'⟩
  · -- the node is `0`: the source law plays no role
    obtain rfl : s = 0 := hc₁S s hs (hsc.trans_lt hcc)
    have h := hϱS 0 hs r hr P' hP' μ' hrP ?_ hμ'
    · simpa only [unitProgramme, ENNReal.ofReal_zero, zero_mul] using h
    · exact (unitIpm_self unitW1Class (P' : Measure ℝ)).trans_le hϱ01.1.le
  · exact hϱS s hs r hr R' hR' μ' hrP hRP' hμ'

/-- The programme is homogeneous in the two weights (the inequality used here). -/
lemma ofReal_mul_unitProgramme_le (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ x c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : ENNReal.ofReal t * unitProgramme 𝓕 l P P' μ x c ≤
      unitProgramme 𝓕 l P P' μ (t * x) (t * c) := by
  refine le_iInf₂ fun p hp ↦ ?_
  rw [ENNReal.ofReal_mul ht, ENNReal.ofReal_mul ht, mul_assoc, mul_assoc, ← mul_add]
  gcongr
  exact iInf₂_le p hp

/-- The empirical law of `n ≥ 1` values of `[0, 1]` rounded to a grid `S_m`, `m ≥ 2/ϱ`, is a law on
`[0, 1]` within `ϱ` of `P` as soon as the raw empirical law is within `ϱ/2` of `P`. -/
lemma exists_rounded_empirical_near {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) {ϱ : ℝ}
    (hϱ : 0 < ϱ) {m n : ℕ} (hm : 2 / ϱ ≤ m) (hn : 1 ≤ n) {X : ℕ → ℝ}
    (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1) (W : ℕ → I)
    (h : unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P < ϱ / 2) :
    ∃ r ∈ unitIntervalLaws, (r : Measure ℝ) =
      (n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint m (X j) (W j)) ∧
        unitIpm unitW1Class r P ≤ ϱ := by
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hϱ).trans_le hm
  have h1m : 1 / (m : ℝ) ≤ ϱ / 2 := by
    rw [one_div_le hm0 (half_pos hϱ), one_div_div]
    exact hm
  have hround := w1_empirical.{0}.1 X (fun j ↦ (W j : ℝ)) hX (fun j ↦ (W j).property) m n
    (Nat.cast_pos.1 hm0) hn
  obtain ⟨he, heS⟩ := P000.empirical_mem_unitLaws hn fun j _ ↦ hX j
  obtain ⟨hr, hrS⟩ := P000.empirical_mem_unitLaws (y := fun j ↦ roundPoint m (X j) (W j)) hn
    fun j _ ↦ mem_Icc_of_mem_unitGrid m (roundPoint_mem_unitGrid m _ _)
  refine ⟨⟨_, hr⟩, mem_unitIntervalLaws_iff.2 hrS, rfl, ?_⟩
  have := unitIpm_unitW1Class_triangle hrS heS (mem_unitIntervalLaws_iff.1 hP)
  exact this.trans (by linarith)

open Classical in
/-- [INC-P013, proof of Lemma `lem:sub-sched`(b)], pathwise. Suppose that the programme at the
weights `(x, c)` is more than `ℓ` for all the laws within `ϱ` of `(P, P')`, that `δ ≤ ℓ Λ`, and that
`c Λ ≤ n'`. Then the count of `highPullCount_le_card` is at most `x Λ` plus the number of
`n ∈ [1, T]` for which the raw empirical law of the arm is at distance at least `ϱ/2` of `P`. -/
lemma card_programme_le {𝓕 : Set (ℝ → ℝ)} {l : ℝ} {P P' : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws) {μ ϱ x c c₁ ℓ δ Λ x₀ : ℝ}
    (hϱ : 0 < ϱ) (hΛ : 0 < Λ) (hx₀ : x₀ ≤ x) (hx : 0 ≤ x)
    (hJ : ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r P ≤ ϱ → ∀ r' : Measure ℝ,
      (c < c₁ ∨ ∃ R' ∈ unitIntervalLaws, (R' : Measure ℝ) = r' ∧
        unitIpm unitW1Class R' P' ≤ ϱ) → ENNReal.ofReal ℓ < unitProgramme 𝓕 l r r' μ x c)
    (hδ : δ ≤ ℓ * Λ) {M : ℕ → ℕ} (hM : ∀ n : ℕ, x₀ * Λ < n → 2 / ϱ ≤ M n) (T : ℕ)
    (W W' : ℕ → I) {X X' : ℕ → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    (hX' : ∀ j, X' j ∈ Set.Icc (0 : ℝ) 1) {n' : ℕ} (hcn : c * Λ ≤ n')
    (hsrc : c < c₁ ∨ 1 ≤ n' ∧
      unitIpm unitW1Class ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n', Measure.dirac (X' j)) P' < ϱ / 2) :
    (#{n ∈ Icc 1 T | ∃ m ≥ M n, unitProgramme 𝓕 l
        ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (roundPoint m (X j) (W j)))
        ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n', Measure.dirac (roundPoint m (X' j) (W' j))) μ n n' ≤
          ENNReal.ofReal δ} : ℝ≥0∞) ≤
      ENNReal.ofReal (x * Λ) + ∑ n ∈ Icc 1 T,
        if ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P
          then 1 else 0 := by
  set E : ℕ → Prop := fun n ↦
    ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P with hE
  refine le_trans (Nat.cast_le.2 (card_le_card (t := Icc 1 ⌊x * Λ⌋₊ ∪ (Icc 1 T).filter E) ?_)) ?_
  · intro n hn
    obtain ⟨hnT, m, hm, hle⟩ := mem_filter.1 hn
    have hn1 := (mem_Icc.1 hnT).1
    rcases le_or_gt (n : ℝ) (x * Λ) with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨hn1, Nat.le_floor h⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hnT, ?_⟩)
    by_contra hEn
    have hmϱ : 2 / ϱ ≤ m := (hM n ((mul_le_mul_of_nonneg_right hx₀ hΛ.le).trans_lt h)).trans
      (Nat.cast_le.2 hm)
    obtain ⟨r, hr, hreq, hrP⟩ := exists_rounded_empirical_near hP hϱ hmϱ hn1 hX W (not_le.1 hEn)
    have hlt := hJ r hr hrP ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n',
      Measure.dirac (roundPoint m (X' j) (W' j))) (hsrc.imp_right fun ⟨h1, h2⟩ ↦
        exists_rounded_empirical_near hP' hϱ hmϱ h1 hX' W' h2)
    refine hle.not_gt ?_
    rw [← hreq]
    calc ENNReal.ofReal δ ≤ ENNReal.ofReal Λ * ENNReal.ofReal ℓ := by
          rw [← ENNReal.ofReal_mul hΛ.le, mul_comm]
          exact ENNReal.ofReal_le_ofReal hδ
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top hlt
      _ ≤ _ := ofReal_mul_unitProgramme_le 𝓕 l r _ μ x c hΛ.le
      _ ≤ _ := unitProgramme_mono 𝓕 l r _ μ (by rw [mul_comm]; exact h.le)
          (by rw [mul_comm]; exact hcn)
  · refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_add, card_filter, Nat.cast_sum]
    refine add_le_add ?_ (sum_le_sum fun n _ ↦ by split_ifs <;> simp)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

end Incognita.P013
