/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper
public import Incognita.P018.FixedPlan
public import Incognita.TransferBandits.StructuredExamples
import Incognita.P018.NoUniformLearner
import Incognita.P018.UCBRegret
import LMLExplore.Data.EReal.BigOperators
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd

/-! # P018, `prop:fixed`: constant parameters, for finite Bernoulli classes

## Main statements

* `le_sourceEvidence_of_ratio`: the evidence of the source data on the good event.
* `eventually_fixed_run`: the run on the good event [INC-P018, prop:fixed, Steps 3 and 4].
* `limsup_fixed_le`: the cost of the bad event (Step 5), for one margin `ζ > w^{-1/2}`.
* `fixed_parameters` [INC-P018, prop:fixed]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost minGap)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P018

section Fixed

variable {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {θ : Θ}

omit [Finite Θ] [Nonempty Θ] [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
  [MeasurableSingletonClass ι] in
/-- [INC-P018, (eq:fixed-evidence)] The evidence of the source data is at least the information of
`c_j ∧ w` samples of each source, up to `s log T`. -/
lemma le_sourceEvidence_of_ratio (hM : M.HasContinuousDivergences) {m n₁ T : ℕ} {C r s w : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hw : 0 ≤ w) (hL : 0 < Real.log T) (hm : w * Real.log T ≤ m)
    (hS : ∀ ϑ j n y, laplaceEvidence 1 n y (M.source θ j) +
      ((n * ((M.sourceKL j θ ϑ).toReal - cellDist (M.source θ j) 1 y n * C) : ℝ) : EReal) ≤
        laplaceEvidence 1 n y (M.source ϑ j))
    (hs : Fintype.card ι * (C * r * m + 2 * Real.log (m + 1) + 2 * C * n₁) ≤ s * Real.log T)
    (N : SourceSpace ι → ι → ℕ) {ω : SourceSpace ι}
    (hω : ω.2 ∈ goodStacks (M.source θ) 1 r n₁ m) (ϑ : Θ) :
    (((∑ j, min (sizeRatio T (sourceData N ω) j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ) *
      ENNReal.ofReal (Real.log T) : ℝ≥0∞) : EReal) - ((s * Real.log T : ℝ) : EReal) ≤
        M.sourceEvidence 1 m (sourceData N ω) ϑ := by
  have hsum : (∑ j, min (sizeRatio T (sourceData N ω) j) (ENNReal.ofReal w) *
      M.sourceKL j θ ϑ) * ENNReal.ofReal (Real.log T) = ENNReal.ofReal
        (∑ j, min (N ω j / Real.log T) w * (M.sourceKL j θ ϑ).toReal * Real.log T) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (hM.sourceKL_ne_top j θ ϑ), ENNReal.ofReal_min, sizeRatio,
      sourceCount_sourceData]
  rw [hsum, EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ ↦ by positivity),
    ← EReal.coe_sub, sourceEvidence_sourceData]
  set c := C * r * m + 2 * Real.log (m + 1) + 2 * C * n₁ with hc
  have h1 : ((∑ j, (((min (N ω j) m : ℕ) : ℝ) * (M.sourceKL j θ ϑ).toReal - c) : ℝ) : EReal) ≤
      ∑ j, laplaceEvidence 1 (min (N ω j) m) (ω.2 j) (M.source ϑ j) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ sub_le_laplaceEvidence_of_ratio (n₁ := n₁) hC hr
      (hS ϑ j _ _) (min_le_right _ _) fun h ↦ hω _ ⟨h, min_le_right _ _⟩ j
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) h1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine sub_le_sub (Finset.sum_le_sum fun j _ ↦ ?_) hs
  rw [mul_right_comm, min_mul_of_nonneg _ _ hL.le, div_mul_cancel₀ _ hL.ne', Nat.cast_min]
  gcongr

/-- [INC-P018, proof of Proposition `prop:fixed`, Steps 3 and 4] **The run.** Let `ζ > w^{-1/2}` be
such that `w` samples of an informative law give the information `1 + ζ`, and
`(1 + ζ) H_θ / Δ_min < w`. For a small radius `r₁` and `T` large, on the good event of radius `r₁`,
the learner commits to `k⋆` and `R_T ≤ (V_θ(c_T) + ζ V_θ(0) + δ) log T`. -/
lemma eventually_fixed_run (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {w r : ℝ} (hw : 1 ≤ w) (hr : 0 < r)
    (e : Fin (Fintype.card α) ≃ α) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ ϑ k n y, laplaceEvidence 1 n y (M.target θ k) ≠ ⊤ ∧
      laplaceEvidence 1 n y (M.target θ k) + ((n * ((M.targetKL k θ ϑ).toReal -
        cellDist (M.target θ k) 1 y n * C) : ℝ) : EReal) ≤ laplaceEvidence 1 n y (M.target ϑ k))
    (hS : ∀ ϑ j n y, laplaceEvidence 1 n y (M.source θ j) ≠ ⊤ ∧
      laplaceEvidence 1 n y (M.source θ j) + ((n * ((M.sourceKL j θ ϑ).toReal -
        cellDist (M.source θ j) 1 y n * C) : ℝ) : EReal) ≤ laplaceEvidence 1 n y (M.source ϑ j))
    {ζ δ : ℝ} (hζ : w ^ (-(1 / 2) : ℝ) < ζ) (hδ : 0 < δ)
    (hwκ : ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
      (M.targetKL (bestArm (M.target θ)) θ ϑ ≠ 0 →
        1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ) ∧
      ∀ j, M.sourceKL j θ ϑ ≠ 0 → 1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * M.sourceKL j θ ϑ)
    (hwH : (1 + ζ) * (M.valueBound θ / minGap (M.target θ)) < w) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ᶠ T : ℕ in atTop, ∀ (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι),
      ω.2 ∈ goodStacks (M.source θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T) →
      ∀ X ∈ goodStacks (M.target θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T),
      ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e (Schedule.constant α w r hw hr) 0 T
        (M.sourceEvidence 1 (cappedPulls (Fintype.card α) w T) (sourceData N ω)) X)) ≤
          (M.value θ (sizeRatio T (sourceData N ω)) +
            ENNReal.ofReal (ζ * (M.value θ 0).toReal + δ)) * ENNReal.ofReal (Real.log T) ∧
      M.PTCCommits e (Schedule.constant α w r hw hr) 0 T
        (M.sourceEvidence 1 (cappedPulls (Fintype.card α) w T) (sourceData N ω)) X
          (bestArm (M.target θ)) := by
  classical
  set S := Schedule.constant α w r hw hr with hSdef
  set ξ : ℝ := w ^ (-(1 / 2) : ℝ) with hξ
  have hw0 : 0 < w := by linarith
  have hξ0 : 0 < ξ := by positivity
  have hζ0 : 0 < ζ := hξ0.trans hζ
  obtain ⟨τ, hτ0, hτs, hτξ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ ζ - ξ ∧ τ ≤ ξ :=
    ⟨min (ζ - ξ) ξ, lt_min (sub_pos.2 hζ) hξ0, min_le_left _ _, min_le_right _ _⟩
  have hK0 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Fintype.card ι + Fintype.card α := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  -- the radius of the good event
  have hlin (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ r₁ in 𝓝[>] (0 : ℝ), r₁ * a ≤ b := by
    have h : Tendsto (fun r₁ : ℝ ↦ r₁ * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
      (continuous_mul_const a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h
    exact h.eventually_le_const hb
  have h1 : ∀ᶠ r₁ in 𝓝[>] (0 : ℝ), ∀ k ϑ, M.targetKL k θ ϑ ≠ 0 →
      r₁ * C ≤ (M.targetKL k θ ϑ).toReal / 2 := eventually_all.2 fun k ↦ eventually_all.2 fun ϑ ↦ by
    by_cases h : M.targetKL k θ ϑ = 0
    · simp [h]
    · filter_upwards [hlin C (half_pos (ENNReal.toReal_pos h (hM.targetKL_ne_top k θ ϑ)))]
        with r₁ h _ using h
  have h2 : ∀ᶠ r₁ in 𝓝[>] (0 : ℝ), ∀ j ϑ, M.sourceKL j θ ϑ ≠ 0 →
      r₁ * C ≤ (M.sourceKL j θ ϑ).toReal / 2 := eventually_all.2 fun j ↦ eventually_all.2 fun ϑ ↦ by
    by_cases h : M.sourceKL j θ ϑ = 0
    · simp [h]
    · filter_upwards [hlin C (half_pos (ENNReal.toReal_pos h (hM.sourceKL_ne_top j θ ϑ)))]
        with r₁ h _ using h
  obtain ⟨r₁, hκT, hκS, hrr, hrB, hr₁⟩ := (h1.and (h2.and ((hlin 1 hr).and
    ((hlin (B * C * (w + 1)) (half_pos hτ0)).and self_mem_nhdsWithin)))).exists
  rw [mul_one] at hrr
  replace hr₁ : 0 < r₁ := hr₁
  -- the allocations
  have hA : M.alternatives θ ⊆ M.closedAlternatives θ := fun _ h ↦ ⟨subset_closure h.1, h.2⟩
  obtain ⟨-, x₀, hx₀, hx₀c, hx₀b⟩ := (value_attained hK hM hθ hA).2 0
  have hcost0 (x : α → ℝ≥0) : 0 ≤ allocationCost x (M.target θ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
  have hV0 : allocationCost x₀ (M.target θ) = (M.value θ 0).toReal := by
    rw [StructuredModel.value, ← hx₀c, ENNReal.toReal_ofReal (hcost0 x₀)]
  have hnum : ∀ᶠ T : ℕ in atTop, ∀ k ϑ, M.targetKL k θ ϑ ≠ 0 →
      1 + Fintype.card ι * (2 * C * ⌈√(initialPulls T : ℝ)⌉₊) <
        initialPulls T * ((M.targetKL k θ ϑ).toReal / 2) :=
    eventually_all.2 fun k ↦ eventually_all.2 fun ϑ ↦ by
      by_cases h : M.targetKL k θ ϑ = 0
      · simp [h]
      · filter_upwards [eventually_one_add_mul_lt (A := Fintype.card ι * (2 * C)) (by positivity)
          (half_pos (ENNReal.toReal_pos h (hM.targetKL_ne_top k θ ϑ)))] with T h _
        rwa [← mul_assoc]
  refine ⟨r₁, hr₁, ?_⟩
  filter_upwards [hnum, eventually_fixed_bounds α hw (ε := τ / (4 * B * (1 + C))) (by positivity),
    eventually_fixed_bounds α hw (ε := δ / (2 * Fintype.card α)) (by positivity),
    eventually_ge_atTop S.start] with T hnum ⟨hL, hm, hmle, hlog, hn₀τ⟩ ⟨_, _, _, _, hn₀δ⟩ hST
    N ω hω X hX
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  have hL0 : 0 < Real.log T := by linarith
  have hn₀ : 1 ≤ initialPulls T := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 hL0)
  have hn₀m : initialPulls T ≤ cappedPulls (Fintype.card α) w T := S.initialPulls_le T hT'
  have h01 : ⌈√(initialPulls T : ℝ)⌉₊ ≤ initialPulls T := Nat.ceil_le.2
    (Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
      have : (1 : ℝ) ≤ initialPulls T := by exact_mod_cast hn₀
      nlinarith⟩)
  have hwm : w * Real.log T ≤ cappedPulls (Fintype.card α) w T := by rw [hm]; exact Nat.le_ceil _
  generalize hmdef : cappedPulls (Fintype.card α) w T = m at *
  generalize ⌈√(initialPulls T : ℝ)⌉₊ = n₁ at *
  have hmS : S.maxPulls T = m := hmdef
  -- the error of the evidence
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = C * r₁ * m + 2 * Real.log (m + 1) + 2 * C * n₁ := ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by simp)
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hBc : B * c ≤ τ * Real.log T := by
    have h3 : (n₁ : ℝ) ≤ τ / (4 * B * (1 + C)) * Real.log T := by
      have : (n₁ : ℝ) ≤ initialPulls T := by exact_mod_cast h01
      linarith
    have h4 : B * (C * r₁ * m) ≤ τ / 2 * Real.log T := by
      calc B * (C * r₁ * m) ≤ B * (C * r₁ * ((w + 1) * Real.log T)) := by gcongr
        _ = r₁ * (B * C * (w + 1)) * Real.log T := by ring
        _ ≤ _ := by gcongr
    calc B * c = B * (C * r₁ * m) + B * (2 * Real.log (m + 1) + 2 * C * n₁) := by rw [hc]; ring
      _ ≤ τ / 2 * Real.log T + B * (2 * (τ / (4 * B * (1 + C)) * Real.log T) +
          2 * C * (τ / (4 * B * (1 + C)) * Real.log T)) := by gcongr
      _ = τ * Real.log T := by field_simp; ring
  have hJc : Fintype.card ι * c ≤ (ζ - ξ) * Real.log T := by
    calc Fintype.card ι * c ≤ B * c := by gcongr; rw [hB]; linarith
      _ ≤ _ := hBc.trans (by gcongr)
  have hKc : Fintype.card α * c ≤ ξ * Real.log T := by
    calc Fintype.card α * c ≤ B * c := by
          gcongr; rw [hB]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
      _ ≤ _ := hBc.trans (by gcongr)
  have hγ : ⨅ ϑ, M.sourceEvidence 1 m (sourceData N ω) ϑ ≠ ⊥ := hmS ▸
    (source_prior_evidence hK hM (ρ := fun _ ↦ constSize 0) (fun _ ↦ isSizeRule_constSize 0) S
      hST).iInf_ne_bot (sourceData N ω)
  -- the numbers of pulls `n°`
  obtain ⟨-, x, hx, hxc, hxb⟩ := (value_attained hK hM hθ hA).2 (sizeRatio T (sourceData N ω))
  set z : α → ℝ≥0 := fun k ↦ x k + ζ.toNNReal * x₀ k with hz
  have hzk (k : α) : (z k : ℝ) = x k + ζ * x₀ k := by
    simp [hz, Real.coe_toNNReal _ hζ0.le]
  set n : α → ℕ := fun k ↦ if k = bestArm (M.target θ) then m
    else max (initialPulls T) ⌈z k * Real.log T⌉₊ with hn
  have hmem (k : α) : initialPulls T ≤ n k ∧ n k ≤ m := by
    rw [hn]
    dsimp only
    split_ifs with hk
    · exact ⟨hn₀m, le_rfl⟩
    · refine ⟨le_max_left _ _, max_le hn₀m ?_⟩
      rw [hm]
      gcongr
      rw [hzk]
      have := mul_le_mul_of_nonneg_left (hx₀b k hk) hζ0.le
      linarith [hxb k hk]
  have hsuff := isSufficient_robust_plan (M := M) (θ := θ) (g := 0) (w := w) (ζ := ζ) (s := ζ - ξ)
    (ξ := ξ / 2) (l := Real.log T) (x := z) (n := n) (c := sizeRatio T (sourceData N ω))
    (γ := M.sourceEvidence 1 m (sourceData N ω)) hL0.le hζ0.le (by linarith)
    (fun j ϑ ↦ ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
      (hM.sourceKL_ne_top j θ ϑ)) (by simpa only [hn, ite_true] using hwm)
    (fun k hk ↦ by
      simp only [hn, hk, ite_false, Nat.cast_max]
      exact (Nat.le_ceil _).trans (le_max_right _ _))
    (one_add_le_fixed_plan hx hx₀ hwκ)
    (le_sourceEvidence_of_ratio hM hC hr₁.le hw0.le hL0 hwm (fun ϑ j n y ↦ (hS ϑ j n y).2)
      (hc ▸ hJc) N hω)
  -- the run
  obtain ⟨i, hi, hk, hcost⟩ := exists_ptcState_commit_of_level (S := S) (g := 0) (T := T) (X := X)
    (γ := M.sourceEvidence 1 m (sourceData N ω)) (η := 0) (c := c) (n' := n) e hST le_rfl hc0 hn₀
    (fun a ϑ ↦ hM.targetKL_ne_top a θ ϑ) (fun a ha ↦ by simpa using hθ a ha)
    (by
      change 4 * Fintype.card α * 0 * _ + Fintype.card α * c ≤ ξ * Real.log T
      linarith) (fun a ↦ ⟨(hmem a).1, (hmem a).2.trans_eq hmS.symm⟩)
    (isSufficient_of_le (le_of_eq (by
      change (1 + ξ) * Real.log T + _ * 0 * _ = (1 + 2 * (ξ / 2)) * Real.log T
      ring)) hsuff)
    (fun n' hn' ↦ by
      have h (k : α) := target_ptcEstimate_eq (s := r) hC hrr hT hS hκT hκS h01 hnum hω hγ hX
        (fun a ↦ ⟨(hn' a).1, (hn' a).2.trans_eq hmS⟩) k
      refine ⟨fun a ↦ ?_, fun a ϑ ↦ ?_, fun a ϑ ↦ ?_⟩
      · change |(M.target (M.ptcEstimate _ 1 r X n') a)[id] - _| ≤ 0
        rw [h a, sub_self, abs_zero]
      · change klDiv (M.target (M.ptcEstimate _ 1 r X n') a) _ ≤ _
        rw [h a]
        exact le_self_add
      · change _ ≤ klDiv (M.target (M.ptcEstimate _ 1 r X n') a) _ + _
        rw [h a]
        exact le_self_add)
    (fun a ϑ n' hn' ↦ by
      have h := sub_le_laplaceEvidence_of_ratio (n₁ := n₁) hC hr₁.le (hT ϑ a n' (X a)).2
        (hn'.2.trans_eq hmS) fun h ↦ hX n' ⟨h, hn'.2.trans_eq hmS⟩ a
      refine le_trans (le_of_eq ?_) h
      rw [zero_mul, zero_add, ← hc, EReal.coe_sub, ← ENNReal.ofReal_toReal
        (hM.targetKL_ne_top a θ ϑ), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _), EReal.coe_ennreal_ofReal, max_eq_left (by positivity),
        StructuredModel.targetKL])
  refine ⟨?_, i, hk⟩
  have hreg := onlineRegret_ptcHist_le (M := M) (S := S) e 0
    (M.sourceEvidence 1 m (sourceData N ω)) X hST hi hk gap_bestArm
  have hcostn := sum_gap_mul_le (M := M) (θ := θ) (l := Real.log T) (x := z) (n := n)
    (Nat.cast_nonneg (initialPulls T)) fun k hk ↦ by
      simp only [hn, hk, ite_false, Nat.cast_max]
      have h1 := (Nat.ceil_lt_add_one (mul_nonneg (z k).coe_nonneg hL0.le)).le
      have h2 : (0 : ℝ) ≤ z k * Real.log T := mul_nonneg (z k).coe_nonneg hL0.le
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (initialPulls T)])
  have hzc : allocationCost z (M.target θ) =
      allocationCost x (M.target θ) + ζ * (M.value θ 0).toReal := by
    rw [← hV0]
    simp only [allocationCost, hzk, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrem : Fintype.card α * ((initialPulls T : ℝ) + 1) + Fintype.card α ≤ δ * Real.log T := by
    calc _ ≤ 2 * Fintype.card α * ((initialPulls T : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (initialPulls T)]
      _ ≤ 2 * Fintype.card α * (δ / (2 * Fintype.card α) * Real.log T) := by gcongr
      _ = _ := by field_simp
  simp only [allocationCost, NNReal.coe_natCast, mul_zero, zero_mul, add_zero] at hcost
  simp only [mul_comm (gap _ _)] at hreg hcostn
  have hV : M.value θ (sizeRatio T (sourceData N ω)) =
      ENNReal.ofReal (allocationCost x (M.target θ)) := hxc.symm
  rw [hV, ← ENNReal.ofReal_add (hcost0 x) (by positivity), ← ENNReal.ofReal_mul (by
    have := hcost0 x; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hzc] at hcostn
  linarith

/-- [INC-P018, proof of Proposition `prop:fixed`, Step 5] **The cost of the bad event**: the upper
limit of the positive part, for one margin `ζ` as in `eventually_fixed_run`. -/
lemma limsup_fixed_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {w r : ℝ} (hw : 1 ≤ w) (hr : 0 < r)
    (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {ζ δ r₁ : ℝ} (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hr₁ : 0 < r₁)
    (hrun : ∀ᶠ T : ℕ in atTop, ∀ (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι),
      ω.2 ∈ goodStacks (M.source θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T) →
      ∀ X ∈ goodStacks (M.target θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T),
      ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e (Schedule.constant α w r hw hr) 0 T
        (M.sourceEvidence 1 (cappedPulls (Fintype.card α) w T) (sourceData N ω)) X)) ≤
          (M.value θ (sizeRatio T (sourceData N ω)) +
            ENNReal.ofReal (ζ * (M.value θ 0).toReal + δ)) * ENNReal.ofReal (Real.log T) ∧
      M.PTCCommits e (Schedule.constant α w r hw hr) 0 T
        (M.sourceEvidence 1 (cappedPulls (Fintype.card α) w T) (sourceData N ω)) X
          (bestArm (M.target θ))) :
    limsup (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
        (M.value θ (sizeRatio T x.1)).toReal)
      ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
        (M.sourcePlanTestCommit e (Schedule.constant α w r hw hr) 0 T) T)) atTop ≤
      ENNReal.ofReal (ζ * (M.value θ 0).toReal + 3 * δ) := by
  classical
  set S := Schedule.constant α w r hw hr with hSdef
  obtain ⟨Cu, hCu⟩ := ucb_regret hK M θ
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card α * (w + 1) + |Cu| + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hlim : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop := by
    simpa using Real.tendsto_log_natCast_add_atTop 0
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hrun, eventually_measure_bad_le M θ hw hr₁ (div_pos hδ hD0),
    eventually_fixed_bounds α hw one_pos, eventually_ge_atTop S.start,
    hlim.eventually_ge_atTop (1 / δ)]
    with T hrun hbadm ⟨hL, _, hm, _, _⟩ hST hLδ
  have hL0 : 0 < Real.log T := by linarith
  set W := (sourceMeasure (M.source θ)).prod
    (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) with hW
  set F : Set (SourceSpace ι × (α → ℕ → ℝ)) :=
    {x | x.1.2 ∈ goodStacks (M.source θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T) ∧
      x.2 ∈ goodStacks (M.target θ) 1 r₁ ⌈√(initialPulls T : ℝ)⌉₊
        (cappedPulls (Fintype.card α) w T)}ᶜ with hF
  have hgood (x) (hx : x ∉ F) := hrun (ρ T) x.1 (Set.notMem_compl_iff.1 hx).1 x.2
    (Set.notMem_compl_iff.1 hx).2
  have hR := measurable_sourceRegret (S := S) hK hM hρ e 0 hST θ
  have hF' := measurableSet_toMeasurable W F
  have hbad := setIntegral_sourceRegret_le (S := S) hK hM hρ e ⟨le_rfl, zero_le_one⟩ hST
    (fun k hk ↦ hk.le) hCu hW hF' fun x hx ↦ subset_toMeasurable W F
      (by_contra fun h ↦ not_ptcFallsBack_of_ptcCommits (hgood x h).2 hx)
  have hp : W.real (toMeasurable W F) ≤ δ / D := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbadm
  have hA : (Fintype.card α * (S.maxPulls T : ℝ) + Cu * Real.log T) *
      W.real (toMeasurable W F) + 1 ≤ 2 * δ * Real.log T := by
    have h1 : Fintype.card α * (S.maxPulls T : ℝ) + Cu * Real.log T ≤ D * Real.log T := by
      have h2 : Fintype.card α * (S.maxPulls T : ℝ) ≤
          Fintype.card α * ((w + 1) * Real.log T) := mul_le_mul_of_nonneg_left hm (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self Cu) hL0.le
      rw [hD]
      linarith
    have h4 := (mul_le_mul_of_nonneg_right h1 measureReal_nonneg).trans
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ D * Real.log T))
    have h5 : D * Real.log T * (δ / D) = δ * Real.log T := by field_simp
    have h6 := (div_le_iff₀ hδ).1 hLδ
    linarith
  rw [priorGame_sourcePlanTestCommit hK hM hρ e 0 hST θ, ← hW]
  have hrunm := measurable_sourceRun (S := S) hK hM hρ e 0 hST
  refine (lintegral_map_le _ hrunm.aemeasurable).trans ((lintegral_posPart_le_of_bad hR
    (fun x ↦ onlineRegret_nonneg _ _) (fun x ↦ onlineRegret_le_natCast θ _)
    (v := fun x ↦ M.value θ (sizeRatio T (sourceData (ρ T) x.1)))
    (δ := ζ * (M.value θ 0).toReal + δ)
    (fun x ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ _))
    (by positivity) hL0 hF' (hbad.trans hA)
    fun x hx ↦ (hgood x fun h ↦ hx (subset_toMeasurable W F h)).1).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_div_cancel_right₀ _ hL0.ne']
  linarith

end Fixed

/-- [INC-P018, Proposition `prop:fixed`, claims (i) and (ii)] Let `Θ` be finite, let all the laws be
Bernoulli with means in `(0, 1)`, and let the prior data be source data whose sizes are size rules.
Consider `Plan-Test-Commit` with the constant parameters `w ≥ 1` and `r > 0` (the paper's `ρ`).
(i) It is consistent. For every `T ≥ T_0` and `θ ∈ Θ`, it commits to a suboptimal arm with
probability at most `1 / T`.
(ii) Let `θ ∈ Θ_1`, and let `κ₀` be the smallest positive number among the `κ_{k⋆}(θ, ϑ)` and
`κ'_j(θ, ϑ)`, `ϑ ∈ 𝓑_{k⋆}` (`∞` if there is none). If `w κ₀ > 1 + w^{-1/2}` and
`w > (1 + w^{-1/2}) H_θ / Δ_min`, then
`limsup_T E_θ[(R_T / log T - V_θ(c_T))_+] ≤ V_θ(0) / √w`. -/
theorem fixed_parameters {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {p : Θ → α → I} {q : Θ → ι → I}
    (hp : ∀ θ k, (p θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ θ j, (q θ j : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {M : StructuredModel Θ α ι} (hM : M = bernoulliSourceModel p q)
    {w r : ℝ} (hw : 1 ≤ w) (hr : 0 < r) {S : Schedule α} (hS : S = Schedule.constant α w r hw hr)
    (e : Fin (Fintype.card α) ≃ α) {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    (M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S 0) ∧
      ∀ {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q] (T : ℕ),
        S.start ≤ T → ∀ θ, priorStackMeasure (M.sourcePrior ρ T θ) Q (M.target θ)
          {x | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S 0 T
            (M.sourceEvidence (S.level T) (S.maxPulls T) x.1) x.2.2 k} ≤ (T : ℝ≥0∞)⁻¹) ∧
    ∀ θ ∈ M.uniqueOptimal, ∀ κ₀ : ℝ≥0∞,
      κ₀ = sInf {κ | 0 < κ ∧ ∃ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
        κ = M.targetKL (bestArm (M.target θ)) θ ϑ ∨ ∃ j, κ = M.sourceKL j θ ϑ} →
      ENNReal.ofReal (1 + w ^ (-(1 / 2) : ℝ)) < ENNReal.ofReal w * κ₀ →
      (1 + w ^ (-(1 / 2) : ℝ)) * (M.valueBound θ / BatchedBandits.minGap (M.target θ)) < w →
      limsup (fun T : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
            (M.value θ (sizeRatio T x.1)).toReal)
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
        atTop ≤ M.value θ 0 / ENNReal.ofReal √w := by
  classical
  have hMc : M.HasContinuousDivergences := hM ▸ hasContinuousDivergences_bernoulliSourceModel
    (fun _ ↦ continuous_of_discreteTopology) (fun _ ↦ continuous_of_discreteTopology) hp hq
  refine ⟨⟨?_, fun Q _ T hT θ ↦ ?_⟩, fun θ hθ κ₀ hκ₀ hwκ hwH ↦ ?_⟩
  · refine ptc_consistent hK hMc S e ?_ (fun T hT ↦ source_prior_evidence hK hMc hρ S hT)
      (fun _ ↦ ⟨le_rfl, zero_le_one⟩) tendsto_const_nhds
    have hlim : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop := by
      simpa using Real.tendsto_log_natCast_add_atTop 0
    filter_upwards [hlim.eventually_ge_atTop w] with T hT
    rw [hS]
    exact hT
  · exact (bad_events hK hMc S e hT (source_prior_evidence hK hMc hρ S hT) Q θ
      ⟨le_rfl, zero_le_one⟩ fun k hk ↦ hk.le).2.1
  subst hS
  have hw0 : 0 < w := by linarith
  set ξ : ℝ := w ^ (-(1 / 2) : ℝ) with hξ
  have hξ0 : 0 < ξ := by positivity
  -- the evidences of Bernoulli observations
  obtain ⟨C₁, hC₁, hT₁⟩ := exists_bernoulli_evidence hp θ
  obtain ⟨C₂, hC₂, hS₂⟩ := exists_bernoulli_evidence hq θ
  have hmono {P : Measure ℝ} {n : ℕ} {y : ℕ → ℝ} {κ c c' : ℝ} (h : c ≤ c') (a : EReal) :
      a + ((n * (κ - cellDist P 1 y n * c') : ℝ) : EReal) ≤
        a + ((n * (κ - cellDist P 1 y n * c) : ℝ) : EReal) := by
    have hd : 0 ≤ cellDist P 1 y n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
    gcongr
  -- the margins `ζ > ξ` close to `ξ`
  have hinf : ∀ᶠ ζ in 𝓝[>] ξ, ∀ κ : ℝ≥0∞, ENNReal.ofReal w * κ₀ ≤ ENNReal.ofReal w * κ →
      1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * κ := by
    have h1 : Tendsto (fun ζ : ℝ ↦ 1 + ENNReal.ofReal ζ) (𝓝[>] ξ) (𝓝 (1 + ENNReal.ofReal ξ)) :=
      ((continuous_const.add ENNReal.continuous_ofReal).tendsto ξ).mono_left nhdsWithin_le_nhds
    rw [ENNReal.ofReal_add zero_le_one hξ0.le, ENNReal.ofReal_one] at hwκ
    filter_upwards [h1.eventually_lt_const hwκ] with ζ hζ κ hκ using hζ.le.trans hκ
  have hH : ∀ᶠ ζ in 𝓝[>] ξ, (1 + ζ) * (M.valueBound θ / minGap (M.target θ)) < w := by
    have h1 : Tendsto (fun ζ : ℝ ↦ (1 + ζ) * (M.valueBound θ / minGap (M.target θ))) (𝓝[>] ξ)
        (𝓝 ((1 + ξ) * (M.valueBound θ / minGap (M.target θ)))) :=
      ((by fun_prop : Continuous fun ζ : ℝ ↦
        (1 + ζ) * (M.valueBound θ / minGap (M.target θ))).tendsto ξ).mono_left nhdsWithin_le_nhds
    exact h1.eventually_lt_const hwH
  have hlim : Tendsto (fun ζ : ℝ ↦ ENNReal.ofReal (ζ * (M.value θ 0).toReal + 3 * (ζ - ξ)))
      (𝓝[>] ξ) (𝓝 (ENNReal.ofReal (ξ * (M.value θ 0).toReal + 3 * (ξ - ξ)))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun ζ : ℝ ↦
      ζ * (M.value θ 0).toReal + 3 * (ζ - ξ))).tendsto ξ).mono_left nhdsWithin_le_nhds
  have hV : M.value θ 0 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hMc hθ 0)
  have hval : ENNReal.ofReal (ξ * (M.value θ 0).toReal + 3 * (ξ - ξ)) =
      M.value θ 0 / ENNReal.ofReal √w := by
    rw [sub_self, mul_zero, add_zero, hξ, Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hw0),
      ENNReal.ofReal_toReal hV, mul_comm, div_eq_mul_inv]
  rw [← hval]
  refine ge_of_tendsto hlim ?_
  filter_upwards [hinf, hH, self_mem_nhdsWithin] with ζ hζκ hζH hζ
  have hζ' : ξ < ζ := hζ
  have hmin {κ : ℝ≥0∞} (h0 : κ ≠ 0) {ϑ : Θ} (hϑ : ϑ ∈ M.suboptimalAt (bestArm (M.target θ)))
      (h : κ = M.targetKL (bestArm (M.target θ)) θ ϑ ∨ ∃ j, κ = M.sourceKL j θ ϑ) :
      1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * κ := by
    refine hζκ κ ?_
    gcongr
    rw [hκ₀]
    exact sInf_le ⟨pos_iff_ne_zero.2 h0, ϑ, hϑ, h⟩
  obtain ⟨r₁, hr₁, hrun⟩ := eventually_fixed_run hK hMc hθ hw hr e (C := max C₁ C₂)
    (le_max_of_le_left hC₁)
    (fun ϑ k n y ↦ by
      subst hM
      exact ⟨(hT₁ ϑ k n y).1, (hmono (le_max_left _ _) _).trans (hT₁ ϑ k n y).2⟩)
    (fun ϑ j n y ↦ by
      subst hM
      exact ⟨(hS₂ ϑ j n y).1, (hmono (le_max_right _ _) _).trans (hS₂ ϑ j n y).2⟩)
    hζ' (sub_pos.2 hζ')
    (fun ϑ hϑ ↦ ⟨fun h ↦ hmin h hϑ (.inl rfl), fun j h ↦ hmin h hϑ (.inr ⟨j, rfl⟩)⟩) hζH
  exact limsup_fixed_le hK hMc hθ hw hr e hρ (hξ0.trans hζ').le (sub_pos.2 hζ') hr₁ hrun

end Incognita.P018
