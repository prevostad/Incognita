/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency

/-! # Uniformity over the gap

A learner is `β`-uniform on a class of instances, at the batch ends of a grid, if its expected
number of pulls of every sub-optimal arm is at most `C t^p Δ^(-2β)` for every `p > 0`, with one
constant `C` for all the instances, arms and batch ends [INC-P015, Definition `def:uniform`(b)]. It
is a finite-time form of consistency at the batch ends (`IsConsistentAtBatchEnds`), where `C` may
depend on the instance.

## Main definitions

* `IsGapUniform alg g E β`.

## Main statements (checks)

* `IsGapUniform.isConsistentAtBatchEnds`: a `β`-uniform learner is consistent at the batch ends.
* `isGapUniform_const` (witness), `not_isGapUniform_const` (exclusion): the learner that always
  pulls `c` is `β`-uniform on the instances where `c` is optimal, and on no class that contains an
  instance where `c` is sub-optimal.
* `IsGapUniform.mono_degree`: on a class with gaps at most `1`, uniformity is weaker for a larger
  degree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Real

open scoped Topology

namespace Incognita.BatchedBandits

variable {α : Type*} [MeasurableSpace α] [DecidableEq α] {K : ℕ}

/-- A learner `alg` is **`β`-uniform** over the gap on a class `E` of instances, at the batch ends
of the grid `g` [INC-P015, Definition `def:uniform`(b)]: for every `p > 0` (the paper's `α`) there
is a constant `C` such that, for every Markov kernel `ν ∈ E`, every arm `c` with `gap ν c > 0` and
every `ℓ ≥ 1`, `E_ν[N_c(t ℓ)] ≤ C (t ℓ) ^ p (gap ν c) ^ (-2 β)`. The constant depends on `p`, and
neither on the instance, nor on the arm, nor on the batch. The paper takes `β > 0` and a learner
batched on `g`; the statements that use the predicate carry these hypotheses. -/
def IsGapUniform (alg : Algorithm Unit α ℝ) (g : Grid K) (E : Set (Kernel α ℝ)) (β : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ c, 0 < gap ν c → ∀ ℓ : ℕ, 1 ≤ ℓ →
    ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
      C * (g.t ℓ : ℝ) ^ p * gap ν c ^ (-2 * β)

variable {alg : Algorithm Unit α ℝ} {g : Grid K} {E E' : Set (Kernel α ℝ)} {β β' : ℝ}

lemma IsGapUniform.mono (h : IsGapUniform alg g E β) (hE : E' ⊆ E) : IsGapUniform alg g E' β :=
  fun p hp ↦ (h p hp).imp fun _ hC ν hν ↦ hC ν (hE hν)

/-- On a class whose gaps are at most `1`, a `β`-uniform learner is `β'`-uniform for `β' ≥ β`. -/
lemma IsGapUniform.mono_degree (h : IsGapUniform alg g E β) (hβ : β ≤ β')
    (hE : ∀ ν ∈ E, ∀ c, gap ν c ≤ 1) : IsGapUniform alg g E β' := by
  intro p hp
  obtain ⟨C, hC⟩ := h p hp
  refine ⟨max C 0, fun ν hν _ c hc ℓ hℓ ↦ (hC ν hν c hc ℓ hℓ).trans ?_⟩
  have h1 : gap ν c ^ (-2 * β) ≤ gap ν c ^ (-2 * β') :=
    rpow_le_rpow_of_exponent_ge hc (hE ν hν c) (by linarith)
  have h2 : 0 ≤ (g.t ℓ : ℝ) ^ p := by positivity
  have h3 : 0 ≤ gap ν c ^ (-2 * β) := by positivity
  gcongr
  exact le_max_left C 0

/-- **Known case** [INC-P015, the remark after Definition `def:uniform`]: a `β`-uniform learner is
consistent at the batch ends. -/
lemma IsGapUniform.isConsistentAtBatchEnds (h : IsGapUniform alg g E β) :
    IsConsistentAtBatchEnds alg g E := by
  intro ν hν _ c hc p hp
  obtain ⟨C, hC⟩ := h (p / 2) (half_pos hp)
  have ht : Tendsto (fun ℓ : ℕ ↦ (g.t ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  have hlim : Tendsto (fun ℓ : ℕ ↦ C * gap ν c ^ (-2 * β) * (g.t ℓ : ℝ) ^ (-(p / 2))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos hp)).comp ht).const_mul (C * gap ν c ^ (-2 * β))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun ℓ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hpos : (0 : ℝ) < g.t ℓ := g.t_pos hℓ
  rw [div_le_iff₀ (by positivity), mul_assoc, ← rpow_add hpos]
  calc _ ≤ C * (g.t ℓ : ℝ) ^ (p / 2) * gap ν c ^ (-2 * β) := hC ν hν c hc ℓ hℓ
    _ = C * gap ν c ^ (-2 * β) * (g.t ℓ : ℝ) ^ (-(p / 2) + p) := by
      rw [show -(p / 2) + p = p / 2 by ring]
      ring

variable [MeasurableSingletonClass α]

/-- **Witness**: the learner that always pulls `c` is `β`-uniform on the instances where `c` is
optimal (it never pulls a sub-optimal arm). -/
lemma isGapUniform_const (c : α) (g : Grid K) (β : ℝ) :
    IsGapUniform (Algorithm.const (Measure.dirac c)) g {ν | gap ν c = 0} β := by
  refine fun p _ ↦ ⟨0, fun ν hν _ c' hc' ℓ _ ↦ le_of_eq ?_⟩
  have hne : c ≠ c' := by
    rintro rfl
    exact hc'.ne' hν
  rw [zero_mul, zero_mul]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_forall_action_eq_const c ν] with ω hω
  simp [pullCount, hω, hne]

/-- **Exclusion**: the learner that always pulls `c` is `β`-uniform on no class that contains an
instance where `c` is sub-optimal, whatever the degree `β`. -/
lemma not_isGapUniform_const {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ E) {c : α}
    (hc : 0 < gap ν c) (g : Grid K) (β : ℝ) :
    ¬ IsGapUniform (Algorithm.const (Measure.dirac c)) g E β :=
  fun h ↦ not_isConsistentAtBatchEnds_const hν hc g h.isConsistentAtBatchEnds

end Incognita.BatchedBandits
