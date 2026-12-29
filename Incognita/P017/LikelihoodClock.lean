/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.ValueBounds
public import Incognita.StochasticBandits.LocalGameChecks
public import Mathlib.MeasureTheory.Function.Floor

/-! # The likelihood integrated against the clocks

For a limit policy `Q` on `[0, 1]`, an instance `h` and an arm `k`,
`E_Q[ℓ_h(1) τ_k(1)] = E_Q[∫_0^1 ℓ_h(s) dτ_k(s)]`, since `ℓ_h` is a martingale and `τ_k` is adapted
[INC-P017, proof of Proposition `prop:known-average`, Step 2].

On the grid `(j/N)_j` the two sides are equal when `ℓ_h(s)` is replaced by its value at the end of
the cell of `s`. As `N → ∞`, Fatou's lemma gives `E_Q[∫ ℓ_h dτ_k] ≤ E_Q[ℓ_h(1) τ_k(1)]` for every
arm. The sums over the arms of the two sides are both `1`, because `∑_k dτ_k = ds` and `ℓ_h` has
mean `1`, so all these inequalities are equalities.

## Main statements

* `lintegral_likelihood_mul_clock`: the identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Path

variable {α : Type*}

/-- The cells of the grid `(j/N)_j`, with `t_j = min(1, j/N)`: the times `s` with `⌈N s⌉ = j` have
the mass `τ_k(t_j) - τ_k(t_{j-1})` for the clock of `k`. -/
lemma clockMeasure_ceil_preimage {τ : C(I, α → ℝ)} {k : α} (hτ : Monotone fun t ↦ τ t k) {N : ℕ}
    (hN : 0 < N) {t : ℕ → I} (ht : ∀ j, (t j : ℝ) = min (1 : ℝ) ((j : ℝ) / N)) (j : ℕ) :
    clockMeasure τ k ((fun s : I ↦ ⌈(N : ℝ) * s⌉₊) ⁻¹' {j}) =
      ENNReal.ofReal (τ (t j) k - τ (t (j - 1)) k) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : (fun s : I ↦ ⌈(N : ℝ) * s⌉₊) ⁻¹' {0} = Set.Icc 0 0 := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.ceil_eq_zero, Set.Icc_self]
      refine ⟨fun h ↦ le_antisymm (Subtype.coe_le_coe.1 (nonpos_of_mul_nonpos_right h hN'))
        unitInterval.nonneg', fun h ↦ by simp [h]⟩
    rw [h0, clockMeasure_Icc hτ]
    simp
  · have h1 : (fun s : I ↦ ⌈(N : ℝ) * s⌉₊) ⁻¹' {j} = Set.Ioc (t (j - 1)) (t j) := by
      ext s
      have hs : (s : ℝ) ≤ 1 := s.property.2
      rw [Set.mem_preimage, Set.mem_singleton_iff, Nat.ceil_eq_iff hj.ne', Set.mem_Ioc,
        ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe, ht, ht, min_lt_iff, le_min_iff,
        div_lt_iff₀ hN', le_div_iff₀ hN', mul_comm (N : ℝ)]
      exact ⟨fun h ↦ ⟨Or.inr h.1, hs, h.2⟩, fun h ↦ ⟨h.1.resolve_left hs.not_gt, h.2.2⟩⟩
    rw [h1, clockMeasure_Ioc hτ]

variable [Fintype α]

/-- The mass of the measure of a clock is `τ_k(1)`. -/
lemma clockMeasure_univ {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) (k : α) :
    clockMeasure τ k Set.univ = ENNReal.ofReal (τ 1 k) := by
  have hI : (Set.univ : Set I) = Set.Icc 0 1 :=
    (Set.eq_univ_of_forall (s := Set.Icc (0 : I) 1)
      fun _ ↦ ⟨unitInterval.nonneg', unitInterval.le_one'⟩).symm
  rw [hI, clockMeasure_Icc (hτ.1 k), hτ.2.1, Pi.zero_apply, sub_zero]

/-- The sums `∑_j ℓ_h(t_j) (τ_k(t_j) - τ_k(t_{j-1}))` on the grid `t_j = min(1, j/N)` tend to
`∫ ℓ_h dτ_k`. -/
lemma tendsto_tsum_likelihoodAt_mul_clock (h : α → ℝ) (k : α) {ω : Omega α}
    (hω : ω.2 ∈ allocations α) {t : ℕ → ℕ → I}
    (ht : ∀ n j, (t n j : ℝ) = min (1 : ℝ) ((j : ℝ) / (n + 1 : ℕ))) :
    Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (likelihoodAt h (t n j) ω) *
      ENNReal.ofReal (ω.2 (t n j) k - ω.2 (t n (j - 1)) k)) atTop
      (𝓝 (∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k)) := by
  have hc : Continuous fun s ↦ likelihoodAt h s ω := by unfold likelihoodAt; fun_prop
  have hfin : IsFiniteMeasure (clockMeasure ω.2 k) :=
    ⟨by rw [clockMeasure_univ hω]; exact ENNReal.ofReal_lt_top⟩
  have hm : ∀ n : ℕ, Measurable fun s : I ↦ ⌈((n + 1 : ℕ) : ℝ) * s⌉₊ := fun n ↦
    Nat.measurable_ceil.comp (measurable_subtypeVal.const_mul _)
  -- the sum is the integral of a step function
  have hsum : ∀ n, ∑' j, ENNReal.ofReal (likelihoodAt h (t n j) ω) *
      ENNReal.ofReal (ω.2 (t n j) k - ω.2 (t n (j - 1)) k) =
      ∫⁻ s : I, ENNReal.ofReal (likelihoodAt h (t n ⌈((n + 1 : ℕ) : ℝ) * s⌉₊) ω)
        ∂clockMeasure ω.2 k := fun n ↦ by
    rw [← lintegral_map (f := fun j ↦ ENNReal.ofReal (likelihoodAt h (t n j) ω))
      measurable_from_top (hm n), lintegral_countable']
    refine tsum_congr fun j ↦ ?_
    rw [Measure.map_apply (hm n) (measurableSet_singleton j),
      clockMeasure_ceil_preimage (hω.1 k) n.succ_pos (ht n)]
  simp only [hsum]
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal B)
    (fun n ↦ (measurable_from_top (f := fun j ↦ ENNReal.ofReal (likelihoodAt h (t n j) ω))).comp
      (hm n)) (fun n ↦ Eventually.of_forall fun s ↦ ENNReal.ofReal_le_ofReal
        (hB ⟨_, Set.mem_univ _, rfl⟩)) (by simp [ENNReal.mul_eq_top])
    (Eventually.of_forall fun s ↦ ?_)
  refine ((ENNReal.continuous_ofReal.comp hc).tendsto s).comp (tendsto_subtype_rng.2 ?_)
  -- the end of the cell of `s` tends to `s`
  have h1 : ∀ n : ℕ, (s : ℝ) ≤ t n ⌈((n + 1 : ℕ) : ℝ) * s⌉₊ := fun n ↦ by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [ht, le_min_iff, le_div_iff₀ hn, mul_comm]
    exact ⟨s.property.2, Nat.le_ceil _⟩
  have h2 : ∀ n : ℕ, (t n ⌈((n + 1 : ℕ) : ℝ) * s⌉₊ : ℝ) ≤ s + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [ht]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hn]
    refine (Nat.ceil_lt_add_one (mul_nonneg hn.le s.property.1)).le.trans_eq ?_
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h1 h2
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Path

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- On the grid `t_j = min(1, j/N)`, the sum `∑_j ℓ_h(t_j) (τ_k(t_j) - τ_k(t_{j-1}))` has the mean
`E_Q[ℓ_h(1) τ_k(1)]`. -/
lemma lintegral_tsum_likelihoodAt_mul_clock {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k : α) {N : ℕ} (hN : 0 < N) {t : ℕ → I}
    (ht : ∀ j, (t j : ℝ) = min (1 : ℝ) ((j : ℝ) / N)) :
    ∫⁻ ω, ∑' j, ENNReal.ofReal (likelihoodAt h (t j) ω) *
        ENNReal.ofReal (ω.2 (t j) k - ω.2 (t (j - 1)) k) ∂Q =
      ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * ENNReal.ofReal (ω.2 1 k) ∂Q := by
  have hmono : ∀ j, t (j - 1) ≤ t j := fun j ↦ by
    rw [← Subtype.coe_le_coe, ht, ht]
    gcongr
    omega
  have hinc : ∀ j, Measurable[filtration α (t j)] fun ω : Omega α ↦
      ENNReal.ofReal (ω.2 (t j) k - ω.2 (t (j - 1)) k) := fun j ↦ by
    have h1 := (stronglyMeasurable_comp_coord (α := α) (g := fun p ↦ p.2 k) (by fun_prop)
      (t j)).measurable
    have h2 := ((stronglyMeasurable_comp_coord (α := α) (g := fun p ↦ p.2 k) (by fun_prop)
      (t (j - 1))).measurable).mono ((filtration α).mono (hmono j)) le_rfl
    exact ENNReal.measurable_ofReal.comp (h1.sub h2)
  have hinc' := fun j ↦ (hinc j).mono ((filtration α).le (t j)) le_rfl
  have hm1 : ∀ j, AEMeasurable (fun ω : Omega α ↦ ENNReal.ofReal (likelihoodAt h (t j) ω) *
      ENNReal.ofReal (ω.2 (t j) k - ω.2 (t (j - 1)) k)) Q := fun j ↦
    ((measurable_ofReal_likelihoodAt' h (t j)).mul (hinc' j)).aemeasurable
  have hm2 : ∀ j, AEMeasurable (fun ω : Omega α ↦ ENNReal.ofReal (likelihood α h ω) *
      ENNReal.ofReal (ω.2 (t j) k - ω.2 (t (j - 1)) k)) Q := fun j ↦
    ((Incognita.P001.measurable_ofReal_likelihood h).mul (hinc' j)).aemeasurable
  rw [lintegral_tsum hm1]
  simp only [← lintegral_likelihood_mul hQ h _ (hinc _)]
  rw [← lintegral_tsum hm2]
  refine lintegral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
  dsimp only
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hm : Measurable fun s : I ↦ ⌈(N : ℝ) * s⌉₊ :=
    Nat.measurable_ceil.comp (measurable_subtypeVal.const_mul _)
  simp only [← clockMeasure_ceil_preimage (hω.2.1 k) hN ht,
    ← Measure.map_apply hm (measurableSet_singleton _)]
  rw [← clockMeasure_univ hω.2, ← Set.preimage_univ (f := fun s : I ↦ ⌈(N : ℝ) * s⌉₊),
    ← Measure.map_apply hm MeasurableSet.univ, ← setLIntegral_one, Measure.restrict_univ,
    lintegral_countable']
  simp

/-- **The likelihood against a clock** [INC-P017, proof of Proposition `prop:known-average`, Step
2]: `E_Q[ℓ_h(1) τ_k(1)] = E_Q[∫ ℓ_h dτ_k]` for a limit policy `Q`; the inner integral is measurable
in the path. -/
lemma lintegral_likelihood_mul_clock {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ)
    (k : α) :
    AEMeasurable (fun ω : Omega α ↦
        ∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k) Q ∧
      ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * ENNReal.ofReal (ω.2 1 k) ∂Q =
        ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k) ∂Q := by
  have := hQ.isProbabilityMeasure
  let t : ℕ → ℕ → I := fun n j ↦
    ⟨min (1 : ℝ) ((j : ℝ) / (n + 1 : ℕ)), by positivity, min_le_left _ _⟩
  have ht : ∀ n j, (t n j : ℝ) = min (1 : ℝ) ((j : ℝ) / (n + 1 : ℕ)) := fun _ _ ↦ rfl
  have hlim : ∀ k, ∀ᵐ ω ∂Q, Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (likelihoodAt h (t n j) ω) *
      ENNReal.ofReal (ω.2 (t n j) k - ω.2 (t n (j - 1)) k)) atTop
      (𝓝 (∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k)) := fun k ↦
    hQ.ae_mem.mono fun ω hω ↦ tendsto_tsum_likelihoodAt_mul_clock h k hω.2 ht
  have hτ : ∀ (s : I) (k : α), Measurable fun ω : Omega α ↦ ω.2 s k := fun s k ↦
    (measurable_pi_apply k).comp (measurable_coord α s).snd
  have hms : ∀ k n, Measurable fun ω : Omega α ↦
      ∑' j, ENNReal.ofReal (likelihoodAt h (t n j) ω) *
        ENNReal.ofReal (ω.2 (t n j) k - ω.2 (t n (j - 1)) k) := fun k n ↦
    Measurable.tsum fun j ↦ (measurable_ofReal_likelihoodAt' h (t n j)).mul
      (ENNReal.measurable_ofReal.comp ((hτ _ k).sub (hτ _ k)))
  have hmeas : ∀ k, AEMeasurable (fun ω : Omega α ↦
      ∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k) Q := fun k ↦
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hms k n).aemeasurable) (hlim k)
  refine ⟨hmeas k, ?_⟩
  -- Fatou's lemma, for every arm
  have hle : ∀ k, ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k) ∂Q ≤
      ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * ENNReal.ofReal (ω.2 1 k) ∂Q := fun k ↦ by
    calc _ = ∫⁻ ω, liminf (fun n ↦ ∑' j, ENNReal.ofReal (likelihoodAt h (t n j) ω) *
          ENNReal.ofReal (ω.2 (t n j) k - ω.2 (t n (j - 1)) k)) atTop ∂Q :=
          lintegral_congr_ae ((hlim k).mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le (hms k)
      _ = _ := by
          simp only [lintegral_tsum_likelihoodAt_mul_clock hQ h k (Nat.succ_pos _) (ht _)]
          exact liminf_const _
  -- the sums over the arms are both `1`
  have hsum1 : ∑ k, ∫⁻ ω, ENNReal.ofReal (likelihood α h ω) * ENNReal.ofReal (ω.2 1 k) ∂Q = 1 := by
    have hm : ∀ k ∈ Finset.univ, Measurable fun ω : Omega α ↦
        ENNReal.ofReal (likelihood α h ω) * ENNReal.ofReal (ω.2 1 k) := fun k _ ↦
      (Incognita.P001.measurable_ofReal_likelihood h).mul (ENNReal.measurable_ofReal.comp (hτ 1 k))
    rw [← lintegral_finsetSum _ hm, ← lintegral_likelihoodAt_unit hQ h 1]
    refine lintegral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ ?_, hω.2.2.2]
    · simp [likelihood, likelihoodAt]
    · have := hω.2.1 k (unitInterval.nonneg' (t := 1))
      simpa [hω.2.2.1] using this
  have hsum2 : ∑ k, ∫⁻ ω, (∫⁻ s, ENNReal.ofReal (likelihoodAt h s ω) ∂clockMeasure ω.2 k) ∂Q =
      1 := by
    rw [← lintegral_finsetSum' _ fun k _ ↦ hmeas k]
    calc _ = ∫⁻ ω, (∫⁻ s : I, ENNReal.ofReal (likelihoodAt h s ω)) ∂Q := by
          refine lintegral_congr_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
          dsimp only
          rw [← lintegral_finsetSum_measure, sum_clockMeasure hω.2]
      _ = ∫⁻ s : I, (∫⁻ ω, ENNReal.ofReal (likelihoodAt h s ω) ∂Q) := by
          refine lintegral_lintegral_swap (Continuous.measurable ?_).aemeasurable
          unfold Function.uncurry likelihoodAt
          exact ENNReal.continuous_ofReal.comp (by fun_prop)
      _ = 1 := by simp [lintegral_likelihoodAt_unit hQ h]
  -- so each inequality is an equality
  refine le_antisymm ?_ (hle k)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum1 hsum2
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsum1)
  refine (ENNReal.add_le_add_iff_right hfin).1 (hsum1.trans_le (hsum2.symm.trans_le ?_))
  exact add_le_add_right (Finset.sum_le_sum fun j _ ↦ hle j) _

end Incognita.P017
