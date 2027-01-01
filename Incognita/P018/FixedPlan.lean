/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.BernoulliEvidence
public import Incognita.P018.OnePlan
public import Incognita.P018.SlowSchedule
import LMLExplore.Data.EReal.BigOperators
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd

/-! # P018, `prop:fixed`, Steps 2 and 3: the estimates and the plan with constant parameters

The good event of this file has a constant radius `r`, and it starts at `n₁ = ⌈√n₀⌉` observations.
The log-likelihood ratios of fewer than `n₁` observations are at least `-2 C n₁ = o(n₀)`, which
replaces the maximal inequality of the paper.

## Main statements

* `target_ptcEstimate_eq`: on the good event, every estimate gives to every arm its law under `θ`.
* `one_add_le_fixed_plan`: under a condition on `w`, the allocation `x⋆(c_T) + ζ x⋆(0)`, with the
  sizes `c_j ∧ w` and together with `w log T` pulls of `k⋆`, is sufficient at the level `1 + ζ`.
* `eventually_fixed_bounds`, `eventually_one_add_mul_lt`, `eventually_measure_bad_le`: large
  horizons. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Estimates

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [Fintype ι] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} {θ : Θ}

/-- [INC-P018, proof of Proposition `prop:fixed`, Step 2] **The estimates have the right laws.**
Let the evidences of the arms and of the sources under two parameters differ by log-likelihood
ratios, as in `exists_bernoulli_evidence`. On the good event, if `n₀` is large with respect to `n₁`,
the estimate gives to every arm its law under `θ`. -/
lemma target_ptcEstimate_eq [Nonempty Θ] {m n₀ n₁ : ℕ} {C r s : ℝ} (hC : 0 ≤ C) (hrs : r ≤ s)
    (hT : ∀ ϑ k n y, laplaceEvidence 1 n y (M.target θ k) ≠ ⊤ ∧
      laplaceEvidence 1 n y (M.target θ k) + ((n * ((M.targetKL k θ ϑ).toReal -
        cellDist (M.target θ k) 1 y n * C) : ℝ) : EReal) ≤ laplaceEvidence 1 n y (M.target ϑ k))
    (hS : ∀ ϑ j n y, laplaceEvidence 1 n y (M.source θ j) ≠ ⊤ ∧
      laplaceEvidence 1 n y (M.source θ j) + ((n * ((M.sourceKL j θ ϑ).toReal -
        cellDist (M.source θ j) 1 y n * C) : ℝ) : EReal) ≤ laplaceEvidence 1 n y (M.source ϑ j))
    (hκT : ∀ k ϑ, M.targetKL k θ ϑ ≠ 0 → r * C ≤ (M.targetKL k θ ϑ).toReal / 2)
    (hκS : ∀ j ϑ, M.sourceKL j θ ϑ ≠ 0 → r * C ≤ (M.sourceKL j θ ϑ).toReal / 2)
    (h01 : n₁ ≤ n₀) (hnum : ∀ k ϑ, M.targetKL k θ ϑ ≠ 0 →
      1 + Fintype.card ι * (2 * C * n₁) < n₀ * ((M.targetKL k θ ϑ).toReal / 2))
    {N : SourceSpace ι → ι → ℕ} {ω : SourceSpace ι}
    (hω : ω.2 ∈ goodStacks (M.source θ) 1 r n₁ m)
    (hγ : ⨅ ϑ, M.sourceEvidence 1 m (sourceData N ω) ϑ ≠ ⊥) {X : α → ℕ → ℝ}
    (hX : X ∈ goodStacks (M.target θ) 1 r n₁ m) {n : α → ℕ} (hn : ∀ a, n₀ ≤ n a ∧ n a ≤ m)
    (k : α) : M.target (M.ptcEstimate (M.sourceEvidence 1 m (sourceData N ω)) 1 s X n) k =
      M.target θ k := by
  have hθ (a : α) : cellDist (M.target θ a) 1 (X a) (n a) ≤ r :=
    hX (n a) ⟨h01.trans (hn a).1, (hn a).2⟩ a
  obtain ⟨-, h2⟩ := Classical.epsilon_spec
    (ptcEstimates_nonempty hγ (fun a ↦ (hn a).2) fun a ↦ (hθ a).trans hrs)
  change M.totalEvidence 1 _ X n (M.ptcEstimate _ 1 s X n) ≤ _ at h2
  generalize M.ptcEstimate (M.sourceEvidence 1 m (sourceData N ω)) 1 s X n = θ' at h2 ⊢
  have h3 := h2.trans (add_le_add_right (iInf₂_le θ fun a ↦ (hθ a).trans hrs) _)
  by_contra hne
  have hκ : M.targetKL k θ θ' ≠ 0 := fun h ↦ hne (klDiv_eq_zero_iff.1 h).symm
  -- the evidences under `θ` are real numbers
  set a : α → ℝ := fun i ↦ (laplaceEvidence 1 (n i) (X i) (M.target θ i)).toReal with ha
  have ha' (i : α) : laplaceEvidence 1 (n i) (X i) (M.target θ i) = a i :=
    (EReal.coe_toReal (hT θ i _ _).1 (laplaceEvidence_ne_bot _ _ _ _)).symm
  set b : ι → ℝ := fun j ↦ (laplaceEvidence 1 (min (N ω j) m) (ω.2 j) (M.source θ j)).toReal with hb
  have hb' (j : ι) : laplaceEvidence 1 (min (N ω j) m) (ω.2 j) (M.source θ j) = b j :=
    (EReal.coe_toReal (hS θ j _ _).1 (laplaceEvidence_ne_bot _ _ _ _)).symm
  have h4 : ((∑ i, (a i + n i * ((M.targetKL i θ θ').toReal / 2)) : ℝ) : EReal) ≤
      ∑ i, laplaceEvidence 1 (n i) (X i) (M.target θ' i) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := add_le_laplaceEvidence_of_ratio (n₁ := n₁) hC (hT θ' i (n i) (X i)).2 (hκT i θ')
      fun _ ↦ hθ i
    rwa [ite_eq_left (h01.trans (hn i).1), ha', ← EReal.coe_add] at h
  have h5 : ((∑ j, (b j - 2 * C * n₁) : ℝ) : EReal) ≤
      ∑ j, laplaceEvidence 1 (min (N ω j) m) (ω.2 j) (M.source θ' j) := by
    rw [EReal.coe_finsetSum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := add_le_laplaceEvidence_of_ratio (n₁ := n₁) hC (hS θ' j (min (N ω j) m) (ω.2 j)).2
      (hκS j θ') fun h ↦ hω _ ⟨h, min_le_right _ _⟩ j
    refine le_trans ?_ h
    rw [hb', ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h0 : 0 ≤ 2 * C * n₁ := by positivity
    split_ifs
    · have : 0 ≤ ((min (N ω j) m : ℕ) : ℝ) * ((M.sourceKL j θ θ').toReal / 2) := by positivity
      exact (by linarith : b j - 2 * C * n₁ ≤ b j +
        ((min (N ω j) m : ℕ) : ℝ) * ((M.sourceKL j θ θ').toReal / 2))
    · linarith
  simp only [StructuredModel.totalEvidence, sourceEvidence_sourceData, ha', hb'] at h3
  have h6 := (add_le_add h4 h5).trans h3
  rw [← EReal.coe_finsetSum, ← EReal.coe_finsetSum, ← EReal.coe_add, ← EReal.coe_add,
    ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h6
  have h7 : n₀ * ((M.targetKL k θ θ').toReal / 2) ≤
      ∑ i, n i * ((M.targetKL i θ θ').toReal / 2) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i ↦ (n i : ℝ) * ((M.targetKL i θ θ').toReal / 2)) (fun i _ ↦ by positivity)
      (Finset.mem_univ k))
    have : (n₀ : ℝ) ≤ n k := by exact_mod_cast (hn k).1
    gcongr
  linarith [hnum k θ' hκ]

/-- [INC-P018, proof of Proposition `prop:fixed`, Step 3] **The allocation `x⋆(c) + ζ x⋆(0)`** is
sufficient at the level `1 + ζ`, if `w` samples of `k⋆` or of a source that has another law under
`ϑ` are: if an informative source has more than `w` samples, it is enough alone; otherwise the
constraints of `x⋆(c)` and `x⋆(0)` add up. -/
lemma one_add_le_fixed_plan [Nonempty α] {w ζ : ℝ} {c : ι → ℝ≥0∞} {x x₀ : α → ℝ≥0}
    (hx : ∀ ϑ ∈ M.alternatives θ, 1 ≤ M.information θ x c ϑ)
    (hx₀ : ∀ ϑ ∈ M.alternatives θ, 1 ≤ M.information θ x₀ 0 ϑ)
    (hw : ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ)),
      (M.targetKL (bestArm (M.target θ)) θ ϑ ≠ 0 →
        1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ) ∧
      ∀ j, M.sourceKL j θ ϑ ≠ 0 → 1 + ENNReal.ofReal ζ ≤ ENNReal.ofReal w * M.sourceKL j θ ϑ) :
    ∀ ϑ ∈ M.suboptimalBy (bestArm (M.target θ)) 0, 1 + ENNReal.ofReal ζ ≤
      ENNReal.ofReal w * M.targetKL (bestArm (M.target θ)) θ ϑ +
        M.information θ (fun k ↦ x k + ζ.toNNReal * x₀ k)
          (fun j ↦ min (c j) (ENNReal.ofReal w)) ϑ := by
  intro ϑ hϑ
  rw [StructuredModel.suboptimalBy_zero] at hϑ
  by_cases h0 : M.targetKL (bestArm (M.target θ)) θ ϑ = 0
  swap
  · exact ((hw ϑ hϑ).1 h0).trans le_self_add
  by_cases h1 : ∃ j, M.sourceKL j θ ϑ ≠ 0 ∧ ENNReal.ofReal w ≤ c j
  · obtain ⟨j, hj, hwj⟩ := h1
    refine ((hw ϑ hϑ).2 j hj).trans (le_trans ?_ le_add_self)
    refine le_trans ?_ le_add_self
    refine le_trans (by rw [min_eq_right hwj]) (Finset.single_le_sum
      (f := fun j ↦ min (c j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j))
  push Not at h1
  have h2 : ∑ j, min (c j) (ENNReal.ofReal w) * M.sourceKL j θ ϑ = ∑ j, c j * M.sourceKL j θ ϑ :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : M.sourceKL j θ ϑ = 0
      · rw [hj, mul_zero, mul_zero]
      · rw [min_eq_left (h1 j hj).le]
  have h3 : M.information θ (fun k ↦ x k + ζ.toNNReal * x₀ k)
      (fun j ↦ min (c j) (ENNReal.ofReal w)) ϑ =
        M.information θ x c ϑ + ENNReal.ofReal ζ * M.information θ x₀ 0 ϑ := by
    rw [StructuredModel.information, h2]
    simp only [StructuredModel.information, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Finset.mul_sum, ENNReal.coe_add, ENNReal.coe_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ENNReal.ofReal]
    rw [add_right_comm]
  rw [h3]
  refine le_trans ?_ le_add_self
  exact add_le_add (hx ϑ ⟨hϑ, h0⟩) (le_mul_of_one_le_right zero_le (hx₀ ϑ ⟨hϑ, h0⟩))

end Estimates

/-! ### Large horizons -/

/-- For a constant factor `w` and `T` large, `m_T = ⌈w log T⌉ ≤ (w + 1) log T`, and `log (m_T + 1)`
and `n₀` are at most `ε log T`. -/
lemma eventually_fixed_bounds (α : Type*) [Fintype α] [Nonempty α] {w ε : ℝ} (hw : 1 ≤ w)
    (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop, 1 ≤ Real.log T ∧
      cappedPulls (Fintype.card α) w T = ⌈w * Real.log T⌉₊ ∧
      (cappedPulls (Fintype.card α) w T : ℝ) ≤ (w + 1) * Real.log T ∧
      Real.log (cappedPulls (Fintype.card α) w T + 1) ≤ ε * Real.log T ∧
      (initialPulls T : ℝ) + 1 ≤ ε * Real.log T := by
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hK1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (1 / ε) (one_lt_two (α := ℝ))
  have hlim : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop := by
    simpa using Real.tendsto_log_natCast_add_atTop 0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_slow_bounds α 0 hw h one_pos),
    (Real.tendsto_sqrt_atTop.comp hlim).eventually_ge_atTop (3 / ε),
    eventually_ge_atTop 1] with T ⟨hL, _, _, _, hm, hlog, _⟩ hs hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hceil : cappedPulls (Fintype.card α) w T = ⌈w * Real.log T⌉₊ := by
    have h2 : √(T : ℝ) ≤ T := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    refine min_eq_left (Nat.le_floor ((le_div_iff₀ hK).2 ?_))
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌈w * Real.log T⌉₊]
  refine ⟨hL, hceil, ?_, ?_, ?_⟩
  · rw [hceil]
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w * Real.log T)).le
    linarith
  · have h0 : 0 ≤ Real.log ((cappedPulls (Fintype.card α) w T : ℝ) + 1) :=
      Real.log_nonneg (by simp)
    have h1 : Real.log T / w ^ 2 ≤ Real.log T := div_le_self (by linarith) (one_le_pow₀ hw)
    have h2 := (mul_le_mul_of_nonneg_right hh.le h0).trans (hlog.trans h1)
    rwa [one_div, inv_mul_le_iff₀ hε] at h2
  · rw [Function.comp_apply, div_le_iff₀ hε] at hs
    have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log T))).le
    have h2 : 1 ≤ √(Real.log T) := Real.one_le_sqrt.2 hL
    have h3 := Real.mul_self_sqrt (zero_le_one.trans hL)
    rw [initialPulls]
    nlinarith

/-- `√n₀` tends to infinity with the horizon. -/
lemma tendsto_sqrt_initialPulls : Tendsto (fun T : ℕ ↦ √(initialPulls T : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun T : ℕ ↦ Nat.le_ceil (√(Real.log T)))
    (Real.tendsto_sqrt_atTop.comp (by simpa using Real.tendsto_log_natCast_add_atTop 0)))

/-- The number `n₁ = ⌈√n₀⌉` is negligible with respect to `n₀`. -/
lemma eventually_one_add_mul_lt {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) :
    ∀ᶠ T : ℕ in atTop, 1 + A * ⌈√(initialPulls T : ℝ)⌉₊ < initialPulls T * b := by
  filter_upwards [tendsto_sqrt_initialPulls.eventually_gt_atTop ((1 + 2 * A) / b),
    tendsto_sqrt_initialPulls.eventually_ge_atTop 1] with T h1 h2
  rw [div_lt_iff₀ hb] at h1
  have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (initialPulls T))
  have h4 := mul_le_mul_of_nonneg_left
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg (initialPulls T : ℝ))).le hA
  have h5 := mul_lt_mul_of_pos_left h1 (zero_lt_one.trans_le h2)
  have h6 := mul_le_mul_of_nonneg_left h2 hA
  calc _ ≤ √(initialPulls T : ℝ) * (1 + 2 * A) := by linarith
    _ < √(initialPulls T : ℝ) * (√(initialPulls T : ℝ) * b) := h5
    _ = initialPulls T * b := by rw [← mul_assoc, h3]

/-- **The bad event is rare** [INC-P018, proof of Proposition `prop:fixed`]: for a constant radius
`r`, the probability that the frequencies of the cells of an arm or of a source are at distance more
than `r` from their law, for a number of observations between `n₁ = ⌈√n₀⌉` and `m_T`, tends to
`0`. -/
lemma eventually_measure_bad_le {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [Finite ι] [MeasurableSpace ι] (M : StructuredModel Θ α ι) (θ : Θ) {w r δ : ℝ} (hw : 1 ≤ w)
    (hr : 0 < r) (hδ : 0 < δ) : ∀ᶠ T : ℕ in atTop,
      ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
        {x | x.1.2 ∈ goodStacks (M.source θ) 1 r ⌈√(initialPulls T : ℝ)⌉₊
            (cappedPulls (Fintype.card α) w T) ∧
          x.2 ∈ goodStacks (M.target θ) 1 r ⌈√(initialPulls T : ℝ)⌉₊
            (cappedPulls (Fintype.card α) w T)}ᶜ ≤ ENNReal.ofReal δ := by
  cases nonempty_fintype ι
  set b : ℝ := r ^ 2 / 2 with hb
  have hb0 : 0 < b := by positivity
  set A : ℝ := (Fintype.card ι + Fintype.card α) * (w + 2) * 2 ^ 2 ^ 1 with hA
  have hlim : Tendsto (fun T : ℕ ↦ A / b ^ 4 * ((b * √(initialPulls T : ℝ)) ^ 4 *
      Real.exp (-(b * √(initialPulls T : ℝ))))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (tendsto_sqrt_initialPulls.const_mul_atTop hb0)).const_mul (A / b ^ 4)
  filter_upwards [hlim.eventually_le_const hδ, eventually_fixed_bounds α hw one_pos,
    tendsto_sqrt_initialPulls.eventually_ge_atTop 1] with T hT ⟨hL, _, hm, _, _⟩ hs
  have hn₁ : 1 ≤ ⌈√(initialPulls T : ℝ)⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  set m := cappedPulls (Fintype.card α) w T
  set n₁ := ⌈√(initialPulls T : ℝ)⌉₊
  set G := goodStacks (M.source θ) 1 r n₁ m
  set G' := goodStacks (M.target θ) 1 r n₁ m
  calc _ ≤ ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
        ((Set.univ ×ˢ Gᶜ) ×ˢ Set.univ ∪ Set.univ ×ˢ G'ᶜ) := by
        refine measure_mono fun x hx ↦ ?_
        rcases not_and_or.1 hx with h | h
        · exact .inl ⟨⟨trivial, h⟩, trivial⟩
        · exact .inr ⟨trivial, h⟩
    _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        simp only [sourceMeasure, Measure.prod_prod, measure_univ, one_mul, mul_one]
        refine (add_le_add (measure_compl_goodStacks_le (M.source θ) _ hn₁ _ hr)
          (measure_compl_goodStacks_le (M.target θ) _ hn₁ _ hr)).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hT)
        have h1 : Real.log T ≤ √(initialPulls T : ℝ) ^ 4 := by
          have h2 : √(Real.log T) ≤ initialPulls T := Nat.le_ceil _
          rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact (Real.sqrt_le_left (Nat.cast_nonneg _)).1 h2
        have h3 : (m : ℝ) + 1 ≤ (w + 2) * √(initialPulls T : ℝ) ^ 4 := by
          nlinarith
        have h4 : √(initialPulls T : ℝ) ≤ n₁ := Nat.le_ceil _
        calc _ ≤ ((Fintype.card ι : ℝ) + Fintype.card α) * (((w + 2) * √(initialPulls T : ℝ) ^ 4) *
              (2 ^ 2 ^ 1 * Real.exp (-(b * √(initialPulls T : ℝ))))) := by gcongr
          _ = _ := by
              rw [hA, mul_pow b]
              field_simp

end Incognita.P018
