/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.SamplePathLowerBound
public import Incognita.P016.SeveralSourcesAlternative

/-! # P016, thm:several: the lower bound with several sources

Proof of `Incognita.Statements.P016.several_sources_lower_bound` [INC-P016, Theorem `thm:several`],
following the paper.

* `exists_level_of_source` (Step 3): on the event of the first claim, the size of a source whose law
  must change is `O(log T)`, up to a small probability.
* `tendsto_several_sources` (Steps 1 to 4): the first claim, for `μ⋆ < 1`.
* `several_sources_lower_bound`: the theorem; Step 5 is `eventually_lintegral_ofReal_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

/-- [INC-P016, proof of Theorem `thm:several`, Step 1] On the event
`N < (l - ∑_i k_i n_i)_+ / K - ε l`, the positive part is positive, and
`K N + ∑_i k_i n_i < (1 - ε K) l`. -/
lemma mul_add_sum_lt_of_lt {m : ℕ} {K l ε N : ℝ} (hK : 0 < K) (hl : 0 ≤ l) (hε : 0 < ε)
    (hN : 0 ≤ N) {k n : Fin m → ℝ} (h : N < K⁻¹ * max (l - ∑ i, k i * n i) 0 - ε * l) :
    K * N + ∑ i, k i * n i < (1 - ε * K) * l := by
  have h1 : K * N < max (l - ∑ i, k i * n i) 0 - ε * K * l := by
    calc K * N < K * (K⁻¹ * max (l - ∑ i, k i * n i) 0 - ε * l) := by gcongr
      _ = _ := by rw [mul_sub, mul_inv_cancel_left₀ hK.ne']; ring
  have h2 : 0 ≤ K * N := by positivity
  have h3 : 0 ≤ ε * K * l := by positivity
  rcases le_total (l - ∑ i, k i * n i) 0 with h4 | h4
  · rw [max_eq_right h4] at h1
    linarith
  · rw [max_eq_left h4] at h1
    linarith

section Events

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {m : ℕ}
  {L : α × Fin m → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin m) ℝ}
  {ρ : ℕ → SourceSpace (α × Fin m) → α × Fin m → ℕ}
  {π : ℕ → PriorDataAlgorithm (Source (α × Fin m)) α} {a : α}
  {P' : Fin m → ProbabilityMeasure ℝ} {κ' : Fin m → ℝ≥0∞}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- [INC-P016, proof of Theorem `thm:several`, Step 3] **The numbers of samples.** If the source `i`
is at or below its boundary, `m(ν^{(i)}_a) ≤ μ⋆ - L^{(i)}_a`, there is a level `B` such that, for
every `T ≥ 2`, `k_i N'_{(a,i)}(T) ≤ log T` and `N'_{(a,i)}(T) > B log T` hold together with
probability at most `θ`: below the boundary, `k_i = 𝒦^{(i)}_a > 0` and `B = 1/k_i`; at the boundary,
the ratios are tight. -/
lemma exists_level_of_source [IsMarkovKernel ν] [IsMarkovKernel ν'] (hL : ∀ j, 0 < L j)
    (hν' : ∀ j, ν' j ∈ BatchedBandits.unitLaws) (hbest : bestMean ν < 1)
    (hρ : ∀ T, Measurable (ρ T)) (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i))
    (hκ' : ∀ i, κ' i = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (P' i) (bestMean ν - L (a, i)))
    (htight : ∀ i, (ν' (a, i))[id] = bestMean ν - L (a, i) → HasTightRatio ν' ρ (a, i))
    {i : Fin m} (hi : (ν' (a, i))[id] ≤ bestMean ν - L (a, i)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
      {x | (κ' i).toReal * sourceCount (a, i) x.1 ≤ Real.log T ∧
        B * Real.log T < sourceCount (a, i) x.1} ≤ ENNReal.ofReal θ := by
  have hP'm : P' i ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP' i ▸ (hν' (a, i)).2)
  have hlev : bestMean ν - L (a, i) < 1 := by linarith [hL (a, i)]
  rcases hi.lt_or_eq with hlt | heq
  · have hpos : 0 < (κ' i).toReal := by
      rw [hκ' i]
      exact ENNReal.toReal_pos (P013.kInfUpper_unitIntervalLaws_pos hP'm (by rwa [hP' i])
        hlev.le).ne' (P013.kInfUpper_unitIntervalLaws_lt_top hP'm hlev).ne
    refine ⟨(κ' i).toReal⁻¹, inv_pos.2 hpos, fun T _ ↦ ?_⟩
    refine ((congrArg _ (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)).trans
      measure_empty).trans_le zero_le
    have h := mul_lt_mul_of_pos_left hx.2 hpos
    rw [mul_inv_cancel_left₀ hpos.ne'] at h
    exact h.not_ge hx.1
  · obtain ⟨B, hB, hle⟩ := exists_level_of_hasTightRatio_stack (ν := ν) hρ π (htight i heq) hθ
    refine ⟨B, hB, fun T hT ↦ (measure_mono fun x hx ↦ ?_).trans (hle T hT)⟩
    exact (lt_div_iff₀ (Real.log_pos (by exact_mod_cast hT))).2 hx.2

/-- [INC-P016, Theorem `thm:several`], first claim for `μ⋆ < 1`: Steps 1 to 4 of the proof. -/
lemma tendsto_several_sources (hK : 2 ≤ Fintype.card α) (hm : 1 ≤ m) (hL : ∀ j, 0 < L j)
    {I : Set (Kernel α ℝ × Kernel (α × Fin m) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L)
    (hIsub : I ⊆ unitBandits α ×ˢ unitBandits (α × Fin m)) (hνν' : (ν, ν') ∈ I)
    (hρπ : SourceAssumption I ν' ρ π) (ha : (ν a)[id] < bestMean ν) (hμ : bestMean ν < 1)
    {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a)
    (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i)) {κ : ℝ≥0∞}
    (hκ : κ = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν))
    (hκ' : ∀ i, κ' i = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (P' i) (bestMean ν - L (a, i)))
    (htight : ∀ i, (ν' (a, i))[id] = bestMean ν - L (a, i) → HasTightRatio ν' ρ (a, i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T {x | (onlineCount a x.2 : ℝ) <
      (κ⁻¹).toReal * max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 -
        ε * Real.log T}) atTop (𝓝 0) := by
  have hν := (hIsub hνν').1
  have hν' := (hIsub hνν').2
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ by
    rcases hρπ with h | h
    exacts [(h.1 T).measurable, h.1 T]
  have hPm : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hP ▸ hν.2 a)
  have hP'm : ∀ i, P' i ∈ unitIntervalLaws := fun i ↦
    mem_unitIntervalLaws_iff.2 (hP' i ▸ hν'.2 (a, i))
  have hκtop : κ ≠ ∞ := hκ ▸ (P013.kInfUpper_unitIntervalLaws_lt_top hPm hμ).ne
  have hκ'top : ∀ i, κ' i ≠ ∞ := fun i ↦
    hκ' i ▸ (P013.kInfUpper_unitIntervalLaws_lt_top (hP'm i) (by linarith [hL (a, i)])).ne
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = κ.toReal := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ ENNReal.toReal_pos
    (hκ ▸ P013.kInfUpper_unitIntervalLaws_pos hPm (hP ▸ ha) hμ.le).ne' hκtop
  -- Step 1
  have hstep1 : ∀ (T : ℕ) (x : Source (α × Fin m) × (Fin T → α × ℝ)), (onlineCount a x.2 : ℝ) <
      (κ⁻¹).toReal * max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 -
        ε * Real.log T →
      k * onlineCount a x.2 + ∑ i, (κ' i).toReal * sourceCount (a, i) x.1 <
        (1 - ε * k) * Real.log T := fun T x hx ↦ by
    rw [ENNReal.toReal_inv, ← hk] at hx
    exact mul_add_sum_lt_of_lt hk0 (Real.log_natCast_nonneg T) hε (Nat.cast_nonneg _) hx
  have hs0 : ∀ (T : ℕ) (x : Source (α × Fin m) × (Fin T → α × ℝ)) (i : Fin m),
      0 ≤ (κ' i).toReal * sourceCount (a, i) x.1 := fun T x i ↦ by positivity
  rcases le_or_gt 1 (ε * k) with hεk | hεk
  · refine tendsto_const_nhds.congr fun T ↦ ?_
    refine ((congrArg _ (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)).trans measure_empty).symm
    have h1 := hstep1 T x hx
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hs0 T x i
    have h3 : 0 ≤ k * onlineCount a x.2 := by positivity
    nlinarith [Real.log_natCast_nonneg T]
  refine ENNReal.tendsto_nhds_zero.2 fun θ' hθ' ↦ ?_
  obtain ⟨θ, hθ, hθθ'⟩ : ∃ θ : ℝ, 0 < θ ∧ ENNReal.ofReal θ ≤ θ' := by
    rcases eq_or_ne θ' ∞ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · exact ⟨θ'.toReal, ENNReal.toReal_pos hθ'.ne' h, (ENNReal.ofReal_toReal h).le⟩
  -- Step 3
  have hlevel : ∀ i, ∃ B : ℝ, 0 < B ∧ ((ν' (a, i))[id] ≤ bestMean ν - L (a, i) →
      ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
        {x | (κ' i).toReal * sourceCount (a, i) x.1 ≤ Real.log T ∧
          B * Real.log T < sourceCount (a, i) x.1} ≤ ENNReal.ofReal (θ / (2 * m))) := fun i ↦ by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    by_cases hi : (ν' (a, i))[id] ≤ bestMean ν - L (a, i)
    · obtain ⟨B, hB, h⟩ := exists_level_of_source (π := π) hL
        (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν') hμ hρm hP' hκ' htight hi
        (θ := θ / (2 * m)) (by positivity)
      exact ⟨B, hB, fun _ ↦ h⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose B hB hBle using hlevel
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = k⁻¹ + ∑ i, B i := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 hk0) (Finset.sum_nonneg fun i _ ↦ (hB i).le)
  -- Step 2
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε * k / (2 * S) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηS : η * S = ε * k / 2 := by rw [hη]; field_simp
  obtain ⟨νt, νt', hmem, hoff, hoff', hat, hKL, hKL'⟩ :=
    several_sources_alternative hK hm hL hI hνν' ha hP hP' hμ hη0
  have hreal : ∀ {u v : ℝ≥0∞}, v ≠ ∞ → u ≤ v + ENNReal.ofReal η → u < ∞ ∧ u.toReal ≤ v.toReal + η :=
    fun {u v} hv h ↦ by
      have htop : v + ENNReal.ofReal η ≠ ∞ := ENNReal.add_ne_top.2 ⟨hv, ENNReal.ofReal_ne_top⟩
      refine ⟨h.trans_lt htop.lt_top, (ENNReal.toReal_mono htop h).trans_eq ?_⟩
      rw [ENNReal.toReal_add hv ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη0.le]
  obtain ⟨hfin, hle⟩ := hreal hκtop (hκ ▸ hKL)
  have hsrc := fun i ↦ hreal (hκ'top i) (hκ' i ▸ (hKL' i).1)
  have hzero : ∀ j : α × Fin m, j.1 ≠ a → klDiv (ν' j) (νt' j) = 0 := fun j hj ↦ by
    have := hν'1.isProbabilityMeasure j
    rw [show νt' j = ν' j from hoff' j.1 hj j.2, klDiv_self]
  have hsum : ∀ n : α × Fin m → ℝ, ∑ j, (klDiv (ν' j) (νt' j)).toReal * n j =
      ∑ i, (klDiv (ν' (a, i)) (νt' (a, i))).toReal * n (a, i) := fun n ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_single a (fun k _ hka ↦ ?_) (by simp)
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero (k, i) hka]; simp
  have hlim := exchange_rate_source hK hIsub hνν' hρπ ha hmem hoff hat hfin
    (fun j ↦ by
      by_cases hj : j.1 = a
      · obtain ⟨j1, j2⟩ := j
        obtain rfl : j1 = a := hj
        exact (hsrc j2).1
      · rw [hzero j hj]
        exact ENNReal.zero_lt_top)
    (δ := ε * k / 2) ⟨by positivity, by linarith⟩
  -- Step 4
  filter_upwards [hlim.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hθ)),
    eventually_ge_atTop 2] with T hT hT2
  have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin m), ∀ i, i ∈ J ↔ (ν' (a, i))[id] ≤ bestMean ν - L (a, i) := by
    classical exact ⟨Finset.univ.filter fun i ↦ (ν' (a, i))[id] ≤ bestMean ν - L (a, i), by simp⟩
  have hbad := (measure_biUnion_finset_le (μ := sourceGame ν' ρ ν π T) J fun i ↦
    {x | (κ' i).toReal * sourceCount (a, i) x.1 ≤ Real.log T ∧
      B i * Real.log T < sourceCount (a, i) x.1}).trans
    (Finset.sum_le_sum fun i hi ↦ hBle i ((hJ i).1 hi) T hT2)
  refine (measure_mono fun x hx ↦ ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hT hbad).trans (le_trans ?_ hθθ')))
  · have hx1 := hstep1 T x hx
    have hk1 : 0 ≤ k * (onlineCount a x.2 : ℝ) := by positivity
    have hεl : 0 ≤ ε * k * Real.log T := by positivity
    by_cases hxbad : ∃ i ∈ J, B i * Real.log T < sourceCount (a, i) x.1
    · obtain ⟨i, hi, hiB⟩ := hxbad
      refine .inr (Set.mem_biUnion (Finset.mem_coe.2 hi) ⟨?_, hiB⟩)
      have := Finset.single_le_sum (fun i _ ↦ hs0 T x i) (Finset.mem_univ i)
      linarith
    push Not at hxbad
    refine .inl ?_
    have hN : (onlineCount a x.2 : ℝ) ≤ k⁻¹ * Real.log T := by
      rw [← div_eq_inv_mul, le_div_iff₀ hk0]
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hs0 T x i
      linarith
    have hterm : ∀ i, (klDiv (ν' (a, i)) (νt' (a, i))).toReal * sourceCount (a, i) x.1 ≤
        (κ' i).toReal * sourceCount (a, i) x.1 + η * (B i * Real.log T) := fun i ↦ by
      by_cases hi : i ∈ J
      · calc _ ≤ ((κ' i).toReal + η) * sourceCount (a, i) x.1 := by gcongr; exact (hsrc i).2
          _ = (κ' i).toReal * sourceCount (a, i) x.1 + η * sourceCount (a, i) x.1 := by ring
          _ ≤ _ := by gcongr; exact hxbad i hi
      · have := hν'1.isProbabilityMeasure (a, i)
        rw [(hKL' i).2 (not_le.1 fun h ↦ hi ((hJ i).2 h)), klDiv_self, ENNReal.toReal_zero,
          zero_mul]
        have := (hB i).le
        positivity
    change (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
      ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - ε * k / 2) * Real.log T
    rw [hsum fun j ↦ (sourceCount j x.1 : ℝ)]
    calc _ ≤ (k * onlineCount a x.2 + η * (k⁻¹ * Real.log T)) +
          ∑ i, ((κ' i).toReal * sourceCount (a, i) x.1 + η * (B i * Real.log T)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ hterm i)
          calc _ ≤ (k + η) * (onlineCount a x.2 : ℝ) := by gcongr; exact hk ▸ hle
            _ = k * onlineCount a x.2 + η * onlineCount a x.2 := by ring
            _ ≤ _ := by gcongr
      _ = (k * onlineCount a x.2 + ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) +
          η * S * Real.log T := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hS]
          ring
      _ ≤ (1 - ε * k / 2) * Real.log T := by
          rw [hηS]
          linarith
  · -- the sum of the probabilities
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    calc _ ≤ ENNReal.ofReal (θ / 2) + ∑ _i : Fin m, ENNReal.ofReal (θ / (2 * m)) := by
          gcongr
          exact Finset.subset_univ J
      _ = ENNReal.ofReal θ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          norm_num

end Events

/-- [INC-P016, Theorem `thm:several`] With `m` sources and a mean drift, a learner pulls a
suboptimal arm at least `(log T - ∑_i 𝒦^{(i)}_a N'_{(a,i)}(T))_+ / 𝒦_a - o(log T)` times, with
probability tending to one and in expectation, if the sizes of the sources at their boundary are
tight at the scale `log T`. -/
theorem several_sources_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {m : ℕ} (hm : 1 ≤ m)
    {L : α × Fin m → ℝ} (hL : ∀ j, 0 < L j) {I : Set (Kernel α ℝ × Kernel (α × Fin m) ℝ)}
    (hI : I = severalSourceClass meanBand L ∨ I = severalSourceClass strictMeanBand L ∨
      I = severalSourceClass oneSidedMeanBand L ∨ I = severalSourceClass strictOneSidedMeanBand L)
    {ν : Kernel α ℝ} {ν' : Kernel (α × Fin m) ℝ} (hνν' : (ν, ν') ∈ I)
    {ρ : ℕ → SourceSpace (α × Fin m) → α × Fin m → ℕ}
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin m)) α} (hρπ : SourceAssumption I ν' ρ π) {a : α}
    (ha : (ν a)[id] < bestMean ν) {P : ProbabilityMeasure ℝ} (hP : (P : Measure ℝ) = ν a)
    {P' : Fin m → ProbabilityMeasure ℝ} (hP' : ∀ i, (P' i : Measure ℝ) = ν' (a, i)) {κ : ℝ≥0∞}
    (hκ : κ = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P (bestMean ν)) {κ' : Fin m → ℝ≥0∞}
    (hκ' : ∀ i, κ' i = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) (P' i) (bestMean ν - L (a, i)))
    (htight : ∀ i, (ν' (a, i))[id] = bestMean ν - L (a, i) → HasTightRatio ν' ρ (a, i)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (onlineCount a x.2 : ℝ) <
        (κ⁻¹).toReal * max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 -
          ε * Real.log T}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      κ⁻¹ * ∫⁻ x, ENNReal.ofReal (1 - ∑ i, (κ' i).toReal * (sourceCount (a, i) x.1 / Real.log T))
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hIsub : I ⊆ unitBandits α ×ˢ unitBandits (α × Fin m) := by
    obtain ⟨B, rfl, hB⟩ := exists_band_of_severalSourceClass hI
    intro p hp
    have h := fun i ↦ P008.mem_unitBandits_of_mem (hB _) (hp i)
    exact ⟨(h (Classical.arbitrary _)).1, mem_unitBandits_prod_iff.2 fun i ↦ (h i).2⟩
  have hν1 : IsMarkovKernel ν := (hIsub hνν').1.1
  have hν'1 : IsMarkovKernel ν' := (hIsub hνν').2.1
  have hne : Nonempty α := ⟨a⟩
  have hgame : ∀ T, IsProbabilityMeasure (sourceGame ν' ρ ν π T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  rcases (P008.bestMean_le_one (hIsub hνν').1).lt_or_eq with hμ | hμ
  swap
  · -- for `μ⋆ = 1`, `1/𝒦_a = 0`
    have hκ0 : κ⁻¹ = 0 := by
      rw [hκ, hμ, P013.kInfUpper_one_eq_top (by rwa [hP, ← hμ]), ENNReal.inv_top]
    refine ⟨fun ε hε ↦ tendsto_const_nhds.congr fun T ↦ ?_,
      fun ε _ ↦ .of_forall fun T ↦ by rw [hκ0, zero_mul]; exact zero_le⟩
    refine ((congrArg _ (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)).trans measure_empty).symm
    have hx' : (onlineCount a x.2 : ℝ) < (κ⁻¹).toReal *
      max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 - ε * Real.log T := hx
    rw [hκ0, ENNReal.toReal_zero, zero_mul, zero_sub, ← neg_mul] at hx'
    exact not_onlineCount_lt a x.2 (by linarith) hx'
  have hprob := fun (ε : ℝ) (hε : 0 < ε) ↦ tendsto_several_sources hK hm hL hI hIsub hνν' hρπ ha hμ
    hP hP' hκ hκ' htight hε
  refine ⟨hprob, fun ε hε ↦ ?_⟩
  -- Step 5
  have hκinv : κ⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (hκ ▸ P013.kInfUpper_unitIntervalLaws_pos
    (mem_unitIntervalLaws_iff.2 (hP ▸ (hIsub hνν').1.2 a)) (hP ▸ ha) hμ.le).ne'
  have hk0 : 0 ≤ (κ⁻¹).toReal := ENNReal.toReal_nonneg
  have h := eventually_lintegral_ofReal_le (μ := fun T ↦ sourceGame ν' ρ ν π T)
    (N := fun T x ↦ onlineCount a x.2)
    (Z := fun T x ↦ (κ⁻¹).toReal *
      max (1 - ∑ i, (κ' i).toReal * (sourceCount (a, i) x.1 / Real.log T)) 0)
    (C := (κ⁻¹).toReal) (fun T ↦ (measurable_onlineCount a).comp measurable_snd) hk0
    (fun T x ↦ ?_) (fun ε hε η hη ↦
      ⟨_, (hprob ε hε).eventually_le_const (ENNReal.ofReal_pos.2 hη), fun T x hx ↦ ?_⟩) hε
  · filter_upwards [h] with T hT
    refine le_trans (le_of_eq ?_) hT
    rw [← lintegral_const_mul' _ _ hκinv]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul hk0, ENNReal.ofReal_toReal hκinv, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  · refine mul_le_of_le_one_right hk0 (max_le (sub_le_self _ ?_) zero_le_one)
    have := Real.log_natCast_nonneg T
    exact Finset.sum_nonneg fun i _ ↦ by positivity
  · rcases (Real.log_natCast_nonneg T).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact Nat.cast_nonneg _
    refine le_trans (le_of_eq ?_) (not_lt.1 hx)
    have h1 : max (1 - ∑ i, (κ' i).toReal * (sourceCount (a, i) x.1 / Real.log T)) 0 * Real.log T =
        max (Real.log T - ∑ i, (κ' i).toReal * sourceCount (a, i) x.1) 0 := by
      rw [max_mul_of_nonneg _ _ h0.le, zero_mul, sub_mul, one_mul, Finset.sum_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ h0.ne']
    rw [sub_mul, mul_assoc, h1]

end Incognita.P016
