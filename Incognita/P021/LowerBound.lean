/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.SamplePathLowerBound
public import Incognita.P021.Exchange
public import Incognita.P021.FiniteAlternatives

/-! # P021, thm:main (i): the lower bound

[INC-P021, Theorem `thm:main`(i), and the sentence after the theorem]. The event of the theorem
implies, outside an event of small probability where the tight sizes are large, that one of the
finitely many alternatives of lem:finite is not rejected, which is unlikely by prop:exchange.

## Main statements

* `lower_bound`: thm:main (i), in probability.
* `lower_bound_mean`: its consequence in expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
open Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

section Bounds

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
  {β : α → (Fin M → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} {a : α}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- `0 ≤ D_a(c) ≤ 1/𝒦_a` for `c ≥ 0`. -/
lemma robustConstant_mem_Icc (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    (ha : (ν a)[id] < bestMean ν) (hβ : IsRobustnessProfile β) {c : Fin M → ℝ} (hc : 0 ≤ c) :
    robustConstant β ν ν' a c ∈ Set.Icc 0 (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ :=
  ⟨nonneg_of_mul_nonneg_right (mul_robustConstant_nonneg hνν' ha hβ hc)
    (toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha),
    robustConstant_le hβ (bestMean_pos hνν' ha).le hνν'.2.2.le a hc⟩

/-- [INC-P021, proof of Theorem `thm:main`(i), "The event"] If `N_a(T) < (D_a(c_T) - ε) log T` and
an alternative satisfies the inequality of lem:finite at `c_T` with the slack `𝒦_a ε/2`, then the
information against it is at most `(1 - b - 𝒦_a ε/2) log T`. -/
lemma information_le_of_lt {κ Ka D ε b N L : ℝ} {c κ' N' : Fin M → ℝ} (hL : 0 < L) (hκ : Ka ≤ κ)
    (hKa : 0 < Ka) (hε : 0 < ε) (hN : N < (D - ε) * L) (hN' : ∀ i, N' i = c i * L)
    (h : κ * D + ∑ i, c i * κ' i ≤ 1 - b + Ka * ε / 2) :
    κ * N + ∑ i, κ' i * N' i ≤ (1 - b - Ka * ε / 2) * L := by
  have h1 : ∑ i, κ' i * N' i = (∑ i, c i * κ' i) * L := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hN']; ring
  have h2 := mul_le_mul_of_nonneg_left hN.le (hKa.le.trans hκ)
  have h3 := mul_le_mul_of_nonneg_right h hL.le
  have h4 := mul_le_mul_of_nonneg_right hκ (mul_pos hε hL).le
  rw [h1]
  linarith

end Bounds

/-- [INC-P021, Theorem `thm:main`(i)] **Lower bound**: with probability tending to `1`, a learner
that is robust for the profile `β` pulls a suboptimal arm `a` at least
`(D_a(N'_a(T)/log T) - ε) log T` times. -/
theorem lower_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustUnder β ρ π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (onlineCount a x.2 : ℝ) <
        (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) - ε) *
          Real.log T}) atTop (𝓝 0) := by
  classical
  have hνm : IsMarkovKernel ν := hνν'.1.1
  have hν'm : IsMarkovKernel ν' := hνν'.2.1.1
  have hKa := toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  obtain ⟨Ka, hKaeq⟩ : ∃ Ka : ℝ, Ka = (dInf unitLaws (ν a) (bestMean ν)).toReal := ⟨_, rfl⟩
  rw [← hKaeq] at hKa
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin M), ∀ i, i ∈ J ↔
      NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0) :=
    ⟨Finset.univ.filter fun i ↦ NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0),
      fun i ↦ by simp⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  -- the sizes that are tight are at most `B log T`, outside an event of small probability
  obtain ⟨ζ, hζ, hζη⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ∑ _i : Fin M, ENNReal.ofReal ζ ≤ η / 2 := by
    have h : Tendsto (fun ζ : ℝ ↦ ∑ _i : Fin M, ENNReal.ofReal ζ) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ζ : ℝ ↦ ∑ _i : Fin M, ENNReal.ofReal ζ :=
        continuous_finsetSum _ fun _ _ ↦ ENNReal.continuous_ofReal
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ζ, h1, h2⟩ := ((h.eventually_le_const (ENNReal.half_pos hη.ne')).and
      self_mem_nhdsWithin).exists
    exact ⟨ζ, h2, h1⟩
  have hB : ∀ i, ∃ B : ℝ, i ∉ J → ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
      {x | B < sourceCount (a, i) x.1 / Real.log T} ≤ ENNReal.ofReal ζ := fun i ↦ by
    by_cases hi : i ∈ J
    · exact ⟨0, fun h ↦ absurd hi h⟩
    · obtain ⟨B, -, hB⟩ := P016.exists_level_of_hasTightRatio_stack (ν := ν)
        (fun T ↦ (hρ T).measurable) π ((hreg i).resolve_right fun h ↦ hi ((hJ i).2 h)) hζ
      exact ⟨B, fun _ ↦ hB⟩
  choose B hB using hB
  obtain ⟨A, hAfin, hA, hAval⟩ := exists_finite_alternatives hK hM hνν' ha hβ
    (fun i hi ↦ (hJ i).1 hi) (show 0 < Ka * ε / 2 by positivity) (∑ i, |B i|)
  obtain ⟨F, hF⟩ : ∃ F : Kernel α ℝ × Kernel (α × Fin M) ℝ → (T : ℕ) →
      Set (Source (α × Fin M) × (Fin T → α × ℝ)), F =
      fun (p : Kernel α ℝ × Kernel (α × Fin M) ℝ) (T : ℕ) ↦
        {x : Source (α × Fin M) × (Fin T → α × ℝ) |
          (klDiv (ν a) (p.1 a)).toReal * onlineCount a x.2 +
          ∑ j, (klDiv (ν' j) (p.2 j)).toReal * sourceCount j x.1 ≤
            (1 - β a (meanDrift p.1 p.2 a) - Ka * ε / 2) * Real.log T} := ⟨_, rfl⟩
  -- no alternative is accepted
  have hsum : Tendsto (fun T : ℕ ↦ ∑ p ∈ hAfin.toFinset, sourceGame ν' ρ ν π T (F p T)) atTop
      (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := hAfin.toFinset)]
    refine tendsto_finsetSum _ fun p hp ↦ ?_
    obtain ⟨hinst, hoff, hoff', hat, hκ, hκ'⟩ := hA p (hAfin.mem_toFinset.1 hp)
    rw [hF]
    refine tendsto_exchange hK hνν'.1 hνν'.2.1 hinst.1 hinst.2.1 hρ ha hoff hat hκ (fun j ↦ ?_)
      (hβ.mem_Icc a _ (meanDrift_mem_Icc hinst.1 hinst.2.1 a)).1
      (hπ _ _ hinst a fun j hj ↦ ?_) (by positivity)
    · obtain ⟨k, i⟩ := j
      by_cases hk : k = a
      · exact hk ▸ hκ' i
      · rw [hoff' k hk i, klDiv_self]
        exact ENNReal.zero_ne_top
    · rw [hoff j hj]
      exact (P008.integral_id_le_bestMean ν j).trans_lt hat
  filter_upwards [hsum.eventually_le_const (ENNReal.half_pos hη.ne'), eventually_ge_atTop 2]
    with T hT hT2
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  -- the event
  have hsub : {x : Source (α × Fin M) × (Fin T → α × ℝ) | (onlineCount a x.2 : ℝ) <
      (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) - ε) * Real.log T} ⊆
      (⋃ i ∈ Finset.univ.filter (· ∉ J), {x | B i < sourceCount (a, i) x.1 / Real.log T}) ∪
        ⋃ p ∈ hAfin.toFinset, F p T := fun x hx ↦ by
    by_cases hH : ∃ i, i ∉ J ∧ B i < sourceCount (a, i) x.1 / Real.log T
    · obtain ⟨i, hi, hiB⟩ := hH
      exact .inl (Set.mem_biUnion (by simpa using hi) hiB)
    push Not at hH
    obtain ⟨p, hp, hpval⟩ := hAval (fun i ↦ sourceCount (a, i) x.1 / Real.log T)
      (fun i ↦ by dsimp only [Pi.zero_apply]; positivity) fun i hi ↦ (hH i hi).trans
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |B i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
    obtain ⟨hinst, -, hoff', hat, hκ, -⟩ := hA p hp
    refine .inr (Set.mem_biUnion (hAfin.mem_toFinset.2 hp) ?_)
    have hsumj : ∑ j, (klDiv (ν' j) (p.2 j)).toReal * sourceCount j x.1 =
        ∑ i, (klDiv (ν' (a, i)) (p.2 (a, i))).toReal * (sourceCount (a, i) x.1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_single a (fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦ ?_)
        fun h ↦ absurd (Finset.mem_univ a) h
      rw [hoff' k hk i, klDiv_self, ENNReal.toReal_zero, zero_mul]
    rw [hF, Set.mem_ofPred_eq, hsumj]
    refine information_le_of_lt hL ?_ hKa hε hx (fun i ↦ (div_mul_cancel₀ _ hL.ne').symm) hpval
    rw [hKaeq]
    exact ENNReal.toReal_mono hκ
      (dInf_le (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hinst.1 a) hat)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add ((measure_biUnion_finset_le _ _).trans ?_)
          ((measure_biUnion_finset_le _ _).trans hT)
        refine (Finset.sum_le_sum fun i hi ↦ hB i (by simpa using hi) T hT2).trans ?_
        exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hζη
    _ = η := ENNReal.add_halves η

/-- [INC-P021, Theorem `thm:main`(i), its consequence in expectation, stated after the theorem] The
lower limit of `E[N_a(T)]/log T - E[D_a(N'_a(T)/log T)]` is at least `0` for a learner that is
robust for the profile `β`. -/
theorem lower_bound_mean {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustUnder β ρ π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      ∫ x, robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)
          ∂(sourceGame ν' ρ ν π T) ≤
        (∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame ν' ρ ν π T)) / Real.log T + ε := by
  have hνm : IsMarkovKernel ν := hνν'.1.1
  have hν'm : IsMarkovKernel ν' := hνν'.2.1.1
  have hgame : ∀ T, IsProbabilityMeasure (sourceGame ν' ρ ν π T) := fun T ↦ by
    unfold sourceGame
    infer_instance
  have hD : ∀ (T : ℕ) (x : Source (α × Fin M) × (Fin T → α × ℝ)),
      robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) ∈
        Set.Icc 0 (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ := fun T x ↦
    robustConstant_mem_Icc hνν' ha hβ fun i ↦ div_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg T)
  have h := P016.eventually_lintegral_ofReal_le (μ := fun T ↦ sourceGame ν' ρ ν π T)
    (N := fun T x ↦ onlineCount a x.2)
    (Z := fun T x ↦ robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T))
    (fun T ↦ (measurable_onlineCount a).comp measurable_snd) (inv_nonneg.2 ENNReal.toReal_nonneg)
    (fun T x ↦ (hD T x).2) (fun ε' hε' η hη ↦ ⟨fun T ↦ {x | (onlineCount a x.2 : ℝ) <
        (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) - ε') *
          Real.log T},
      (lower_bound hK hM hβ hρ hπ hνν' ha hreg hε').eventually_le_const (ENNReal.ofReal_pos.2 hη),
      fun T x hx ↦ not_lt.1 hx⟩) hε
  filter_upwards [h, eventually_ge_atTop 2] with T hT hT2
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
  have hmeas : Measurable fun x : Source (α × Fin M) × (Fin T → α × ℝ) ↦
      robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) :=
    (measurable_of_countable fun n : Fin M → ℕ ↦
      robustConstant β ν ν' a fun i ↦ n i / Real.log T).comp
      (Measurable.of_eval fun i ↦
        (measurable_pi_apply (a, i)).comp (measurable_fst.comp measurable_fst))
  have hint := Integrable.of_mem_Icc (μ := sourceGame ν' ρ ν π T) _ _ hmeas.aemeasurable
    (.of_forall (hD T))
  have hN : Integrable (fun x ↦ (onlineCount a x.2 : ℝ)) (sourceGame ν' ρ ν π T) :=
    integrable_onlineCount_snd a _
  have hN0 : 0 ≤ ∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame ν' ρ ν π T) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have h1 : ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν π T) =
      ENNReal.ofReal (∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame ν' ρ ν π T)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hN (.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ (hD T x).1), h1,
    ← ENNReal.ofReal_div_of_pos hL, ← ENNReal.ofReal_add (div_nonneg hN0 hL.le) hε.le,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (div_nonneg hN0 hL.le) hε.le)] at hT
  exact hT

end Incognita.P021
