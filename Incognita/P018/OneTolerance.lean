/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.OnePlan
public import Incognita.P018.RobustPlan

/-! # P018, `lem:tolerance`: one tolerance

The robust plan of `lem:plan`, at the realised sizes, gives the numbers of pulls that `lem:run` asks
for. No threshold on the horizon depends on the sizes.

## Main statements

* `isSufficient_robust_plan`: the numbers of pulls `n°` of the paper suffice, on the good event.
* `one_tolerance` [INC-P018, lem:tolerance]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Tolerance

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ : Θ} {g : ℝ}

/-- The parameters that the test excludes are in `𝒟^g_θ`. -/
lemma suboptimalBy_subset_toleranceSet [TopologicalSpace Θ] :
    M.suboptimalBy (bestArm (M.target θ)) g ⊆ M.toleranceSet θ g := by
  intro ϑ hϑ
  unfold StructuredModel.toleranceSet
  split_ifs with h
  · exact subset_closure hϑ.1
  · exact hϑ.2

/-- The set `𝒟^g_θ` is a closed subset of the closure of `𝓑_{k⋆}`. -/
lemma toleranceSet_subset_closure [TopologicalSpace Θ] (hM : M.HasContinuousDivergences)
    (hg : 0 ≤ g) : M.toleranceSet θ g ⊆ closure (M.suboptimalAt (bestArm (M.target θ))) ∧
      IsClosed (M.toleranceSet θ g) := by
  unfold StructuredModel.toleranceSet
  split_ifs with h
  · exact ⟨subset_rfl, isClosed_closure⟩
  · exact ⟨fun ϑ hϑ ↦ subset_closure ((hg.lt_of_ne' h).trans_le hϑ),
      isClosed_le continuous_const (continuous_gap hM _)⟩

/-- [INC-P018, proof of Lemma `lem:tolerance`] Numbers of pulls `n°` with `n°_{k⋆} ≥ w log T` and
`n°_k ≥ x_k log T` suffice, when `x` is a robust plan with the margin `ζ` and the evidence of the
prior data is their information up to `s log T`, `ζ ≥ s + 2 ξ`. -/
lemma isSufficient_robust_plan [Fintype ι] {γ : Θ → EReal} {w ζ s ξ l : ℝ} (hl : 0 ≤ l)
    (hζ : 0 ≤ ζ) (hsξ : s + 2 * ξ ≤ ζ) {x : α → ℝ≥0} {n : α → ℕ} {c : ι → ℝ≥0∞}
    (hfin : ∀ j ϑ, min (c j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ ≠ ∞)
    (hbest : w * l ≤ n (bestArm (M.target θ)))
    (hn : ∀ k ≠ bestArm (M.target θ), x k * l ≤ n k)
    (hx : ∀ ϑ ∈ M.suboptimalBy (bestArm (M.target θ)) g, 1 + ENNReal.ofReal ζ ≤
      ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ +
        M.information θ x (fun j ↦ min (c j) (ENNReal.ofReal w)) ϑ)
    (hγ : ∀ ϑ, (((∑ j, min (c j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ) * ENNReal.ofReal l :
      ℝ≥0∞) : EReal) - ((s * l : ℝ) : EReal) ≤ γ ϑ) :
    M.IsSufficient γ g ((1 + 2 * ξ) * l) θ (bestArm (M.target θ)) (fun k ↦ (n k : ℝ≥0)) := by
  classical
  intro ϑ hϑ
  set B : ℝ≥0∞ := (∑ j, min (c j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ) * ENNReal.ofReal l with hB
  set A : ℝ≥0∞ := ∑ k, ((n k : ℝ≥0) : ℝ≥0∞) * M.targetKL k θ ϑ with hA
  have hBtop : B ≠ ∞ := ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun j _ ↦ hfin j ϑ)
    ENNReal.ofReal_ne_top
  -- the information of `n°` and of the prior data is at least `(1 + ζ) log T`
  have h1 : ENNReal.ofReal ((1 + ζ) * l) ≤ A + B := by
    calc ENNReal.ofReal ((1 + ζ) * l) = (1 + ENNReal.ofReal ζ) * ENNReal.ofReal l := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hζ,
            ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_left (hx ϑ hϑ) _
      _ = (ENNReal.ofReal w * ENNReal.ofReal l * M.targetKL (bestArm (M.target θ)) θ ϑ +
          ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            x k * ENNReal.ofReal l * M.targetKL k θ ϑ) + B := by
          rw [StructuredModel.information, hB, ← add_assoc, add_mul, add_mul, Finset.sum_mul]
          congr 2
          · ring
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ A + B := by
          rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ (bestArm (M.target θ)))]
          gcongr with k hk
          · rcases le_total 0 w with hw | hw
            · rw [← ENNReal.ofReal_mul hw]
              simpa using ENNReal.ofReal_le_ofReal hbest
            · simp [ENNReal.ofReal_of_nonpos hw]
          · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (x k).coe_nonneg]
            simpa using ENNReal.ofReal_le_ofReal (hn k (Finset.ne_of_mem_erase hk))
  have h2 : (((1 + ζ) * l : ℝ) : EReal) ≤ (A : EReal) + (B : EReal) := by
    rw [← EReal.coe_ennreal_add]
    refine le_trans (le_of_eq ?_) (EReal.coe_ennreal_le_coe_ennreal_iff.2 h1)
    rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  have h3 := add_le_add_right (hγ ϑ) (A : EReal)
  refine le_trans ?_ h3
  rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
  refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_
  refine le_trans ?_ h2
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith

/-- [INC-P018, proof of Lemma `lem:tolerance`] The cost of the numbers of pulls `n°`. -/
lemma sum_gap_mul_le {l n₀ : ℝ} (hn₀ : 0 ≤ n₀) {x : α → ℝ≥0} {n : α → ℕ}
    (hn : ∀ k ≠ bestArm (M.target θ), (n k : ℝ) ≤ x k * l + 1 + n₀) :
    ∑ k, gap (M.target θ) k * n k ≤
      allocationCost x (M.target θ) * l + Fintype.card α * (n₀ + 1) := by
  have h1 : (Fintype.card α : ℝ) * (n₀ + 1) = ∑ _k : α, (n₀ + 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1, allocationCost, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h2 : gap (M.target θ) k ≤ 1 := by
    simpa using gap_le_of_mem_Icc (a := k) (mean_mem_Icc (M.target_mem θ))
  have h0 : 0 ≤ gap (M.target θ) k := gap_nonneg
  by_cases hk : k = bestArm (M.target θ)
  · have : gap (M.target θ) k = 0 := by rw [hk, gap_bestArm]
    rw [this, zero_mul, mul_zero, zero_mul, zero_add]
    positivity
  · calc gap (M.target θ) k * n k ≤ gap (M.target θ) k * (x k * l + 1 + n₀) := by
          gcongr; exact hn k hk
      _ = x k * gap (M.target θ) k * l + gap (M.target θ) k * (n₀ + 1) := by ring
      _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_left (by positivity) h2

end Tolerance

/-- [INC-P018, proof of Lemma `lem:tolerance`] For a slow schedule and `T` large, the terms of the
regret that do not come from the plan are at most `ε log T`. -/
lemma eventually_remainder_le {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
    {M : StructuredModel Θ α ι} {S : Schedule α} (hS : M.IsSlowSchedule S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, Fintype.card α * ((initialPulls T : ℝ) + 1) + Fintype.card α +
      4 * Fintype.card α * (S.width T ^ 3)⁻¹ * S.maxPulls T ≤ ε * Real.log T := by
  have hw : Tendsto (fun T : ℕ ↦ 10 * (Fintype.card α : ℝ) / S.width T ^ 2) atTop (𝓝 0) :=
    Tendsto.const_div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (hS.tendsto_width.comp tendsto_natCast_atTop_atTop)) _
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hw.eventually_le_const (half_pos hε), eventually_ge_atTop S.start,
    hlog.eventually_ge_atTop (4 * Fintype.card α / ε)] with T h1 hT h2
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL : 0 ≤ Real.log T := zero_le_one.trans (one_le_log_of_start_le hS hT')
  have h3 : 2 * (Fintype.card α : ℝ) ≤ ε / 2 * Real.log T := by
    rw [div_le_iff₀ hε] at h2
    linarith
  calc _ = Fintype.card α * (initialPulls T : ℝ) + 2 * Fintype.card α +
        4 * Fintype.card α * ((S.width T ^ 3)⁻¹ * S.maxPulls T) := by ring
    _ ≤ Fintype.card α * (2 * Real.log T / S.width T ^ 2) + ε / 2 * Real.log T +
        4 * Fintype.card α * (2 * Real.log T / S.width T ^ 2) := by
        gcongr
        · exact initialPulls_le_div hS hT'
        · exact inv_width_mul_maxPulls_le hS hT'
    _ = 10 * Fintype.card α / S.width T ^ 2 * Real.log T + ε / 2 * Real.log T := by ring
    _ ≤ ε / 2 * Real.log T + ε / 2 * Real.log T := by gcongr
    _ = ε * Real.log T := by ring

/-- [INC-P018, Lemma `lem:tolerance`] Let `θ ∈ Θ_1`, `g ∈ [0, 1]` and `ε > 0`. There is `T(g, ε)`,
which depends on `g`, `ε`, `θ` and the schedule only, such that, for all size rules and every
`T ≥ T(g, ε)`, `Plan-Test-Commit` with `g_T = g` satisfies, on the good event `Ω_T`,
`R_T ≤ (Φ^g_θ(c_T) + 2 ε) log T`, and it commits to `k⋆`. -/
theorem one_tolerance {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) {g ε : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    ∃ T₁ : ℕ, ∀ (e : Fin (Fintype.card α) ≃ α) (ρ : ℕ → SourceSpace ι → ι → ℕ),
      IsSourceStrategy ρ → ∀ T : ℕ, T₁ ≤ T → ∀ ω : SourceSpace ι,
      ω.2 ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) →
      ∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T
            (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω)) X)) ≤
          (M.toleranceValue θ g (sizeRatio T (sourceData (ρ T) ω)) + ENNReal.ofReal (2 * ε)) *
            ENNReal.ofReal (Real.log T) ∧
        M.PTCCommits e S g T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω)) X
          (bestArm (M.target θ)) := by
  classical
  obtain ⟨T₁, hrun⟩ := one_plan hK hM hS hθ
  obtain ⟨hD, hDc⟩ := toleranceSet_subset_closure (θ := θ) hM hg.1
  obtain ⟨w₀, B, ζ, -, hB, hζ, hplan⟩ := robust_plan hK hM hθ hD hDc hε
  obtain ⟨hs0, hsrc⟩ := source_evidence_ge hK hM hS θ (s := fun T : ℕ ↦
    Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) / S.width T ^ 2) fun _ ↦ rfl
  have hw : Tendsto (fun T : ℕ ↦ S.width T) atTop atTop :=
    hS.tendsto_width.comp tendsto_natCast_atTop_atTop
  have hξ : Tendsto (fun T : ℕ ↦ S.slack T) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hw
  have hsξ : Tendsto (fun T : ℕ ↦ Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) /
      S.width T ^ 2 + 2 * S.slack T) atTop (𝓝 0) := by
    simpa using hs0.add (hξ.const_mul 2)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hw.eventually_ge_atTop (max w₀ B)).and
    ((hsξ.eventually_le_const hζ).and ((eventually_remainder_le hS hε).and
      (eventually_ge_atTop S.start))))
  refine ⟨max T₁ T₂, fun e ρ hρ T hT ω hω X hX ↦ ?_⟩
  obtain ⟨hwT, hsT, hrem, hST⟩ := hT₂ T ((le_max_right _ _).trans hT)
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  have hL : 0 ≤ Real.log T := zero_le_one.trans (one_le_log_of_start_le hS hT')
  set c := sizeRatio T (sourceData (ρ T) ω) with hc
  obtain ⟨x, hxB, hxcost, hx⟩ := hplan (S.width T) ((le_max_left _ _).trans hwT) c
  -- the numbers of pulls `n°`
  set n : α → ℕ := fun k ↦ if k = bestArm (M.target θ) then S.maxPulls T
    else max (initialPulls T) ⌈x k * Real.log T⌉₊ with hn
  have hn₀ : initialPulls T ≤ S.maxPulls T := S.initialPulls_le T hT'
  have hmem (k : α) : n k ∈ Set.Icc (initialPulls T) (S.maxPulls T) := by
    rw [hn]
    dsimp only
    split_ifs with hk
    · exact ⟨hn₀, le_rfl⟩
    · refine ⟨le_max_left _ _, max_le hn₀ ?_⟩
      rw [hS.maxPulls_eq hT']
      gcongr
      exact (hxB k hk).trans ((le_max_right _ _).trans hwT)
  have hsuff : M.IsSufficient (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω)) g
      ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ)) (fun k ↦ (n k : ℝ≥0)) := by
    refine isSufficient_robust_plan (w := S.width T) (x := x) (c := c) hL hζ.le hsT
      (fun j ϑ ↦ ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
        (hM.sourceKL_ne_top j θ ϑ)) ?_ (fun k hk ↦ ?_)
      (fun ϑ hϑ ↦ hx ϑ (suboptimalBy_subset_toleranceSet hϑ)) (hsrc T hST (ρ T) ω hω)
    · simp only [hn, ite_true, hS.maxPulls_eq hT']
      exact Nat.le_ceil _
    · simp only [hn, hk, ite_false, Nat.cast_max]
      exact (Nat.le_ceil _).trans (le_max_right _ _)
  obtain ⟨hcommit, hreg⟩ := hrun e T ((le_max_left _ _).trans hT) (Source ι) (M.sourcePrior ρ T)
    (M.sourceEvidence (S.level T) (S.maxPulls T)) (fun ϑ ↦ inferInstance)
    (source_prior_evidence hK hM hρ S hST) g hg (sourceData (ρ T) ω) X hX n hmem hsuff
  refine ⟨?_, hcommit⟩
  have hcost := sum_gap_mul_le (M := M) (θ := θ) (l := Real.log T) (x := x) (n := n)
    (Nat.cast_nonneg (initialPulls T)) fun k hk ↦ by
      simp only [hn, hk, ite_false, Nat.cast_max]
      have h1 := (Nat.ceil_lt_add_one (mul_nonneg (x k).coe_nonneg hL)).le
      have h2 : (0 : ℝ) ≤ x k * Real.log T := mul_nonneg (x k).coe_nonneg hL
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (initialPulls T)])
  have hx0 : 0 ≤ allocationCost x (M.target θ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
  calc _ ≤ ENNReal.ofReal ((allocationCost x (M.target θ) + ε) * Real.log T) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = (ENNReal.ofReal (allocationCost x (M.target θ)) + ENNReal.ofReal ε) *
        ENNReal.ofReal (Real.log T) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hx0 hε.le]
    _ ≤ (M.toleranceValue θ g c + ENNReal.ofReal ε + ENNReal.ofReal ε) *
        ENNReal.ofReal (Real.log T) := by
        gcongr
        exact hxcost
    _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add hε.le hε.le, ← two_mul]

end Incognita.P018
