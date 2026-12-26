/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransfer

/-! # The events and the counts of the analysis of Capped-Transfer

The objects of [INC-P016, Appendix sec:proof-tight] (paper `P016-value-of-source-data`): the typical
samples, the event that the index of an optimal arm is low, and the count of the numbers of pulls of
a suboptimal arm at which some pair of laws has a small cost.

## Conventions

* Those of `Incognita.TransferBandits.CappedTransfer`. The target stacks are `X : ℕ → α → ℝ`, as in
  LML's `Bandits.streamMeasure`: `X j k` is the paper's `X_{k,j+1}`. The source stacks are
  `X' : α → ℕ → ℝ`, as in `SourceSpace`: `X' k j` is the paper's `X'_{k,j+1}`.
* The empirical law of `x 0, …, x (n - 1)` is `n⁻¹ ∑_{i < n} δ_{x i}`, as in
  `Incognita.Statements.P013.w1_empirical`.

## Main definitions

* `TypicalTarget` (`𝒯_t`), `TypicalSamples` (`𝒢_t`).
* `cappedIndex` (`U_k(t) = U_k(t, L_k + σ_t)`), `HasLowOptimalIndex` (`𝓛_t`).
* `enlargedPairCost` (`Φ^M_s`), `enlargedSubCount` (`Σ_T`).

## Main statements

* `seededCapped_policy_cappedIndex` (known case): `cappedIndex` is the index that the learner
  maximises.
* `typicalSamples_of_eq` (witness): constant stacks equal to the means are typical for Dirac laws.
* `not_typicalTarget_of_first` (exclusion): a first value too far from the mean is not typical.
* `enlargedSubCount_le`: `Σ_T ≤ T`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.TransferBandits

/-! ### Typical samples -/

section Typical

variable {α : Type*} [MeasurableSpace α]

/-- The event `𝒯_t` that the target samples are **typical** at round `t`
[INC-P016, Appendix sec:proof-tight]: `|X̄_{k,s} - μ_k| < √(2 log t / s)` for every arm `k` and
every `1 ≤ s ≤ t`, where `X̄_{k,s}` is the mean of the first `s` values of the stack of `k`. -/
def TypicalTarget (ν : Kernel α ℝ) (t : ℕ) (X : ℕ → α → ℝ) : Prop :=
  ∀ (k : α) (s : ℕ), 1 ≤ s → s ≤ t →
    |(∑ j ∈ Finset.range s, X j k) / s - (ν k)[id]| < √(2 * Real.log t / s)

/-- The event `𝒢_t` that the target samples and the large source samples are **typical** at round
`t` [INC-P016, Appendix sec:proof-tight], for the rate `g`: `𝒯_t` holds and, for every arm `k` and
every `n ≥ g(t) log t`, the empirical law of the first `n` values of the source stack of `k` is at
`W₁` distance less than `r_t = √(8 / g(t))` from `ν'_k`. -/
def TypicalSamples (g : ℕ → ℝ) (ν ν' : Kernel α ℝ) (t : ℕ) (X : ℕ → α → ℝ) (X' : α → ℕ → ℝ) :
    Prop :=
  TypicalTarget ν t X ∧ ∀ (k : α) (n : ℕ), g t * Real.log t ≤ n →
    unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (X' k j)) (ν' k) <
      √(8 / g t)

/-- Witness: if the laws are the Dirac masses at the values of constant stacks, then the samples are
typical at every round `t ≥ 2`, for a positive rate. -/
lemma typicalSamples_of_eq {g : ℕ → ℝ} {ν ν' : Kernel α ℝ} {m m' : α → ℝ}
    (hν : ∀ k, ν k = Measure.dirac (m k)) (hν' : ∀ k, ν' k = Measure.dirac (m' k)) {t : ℕ}
    (ht : 2 ≤ t) (hg : 0 < g t) {X : ℕ → α → ℝ} {X' : α → ℕ → ℝ} (hX : ∀ j k, X j k = m k)
    (hX' : ∀ k j, X' k j = m' k) : TypicalSamples g ν ν' t X X' := by
  have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht)
  refine ⟨fun k s hs _ ↦ ?_, fun k n hn ↦ ?_⟩
  · have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    simp only [hX, hν, Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_dirac, id]
    rw [mul_div_cancel_left₀ _ hs0.ne', sub_self, abs_zero]
    positivity
  · have hn0 : (n : ℝ≥0∞) ≠ 0 := by
      have : (0 : ℝ) < n := (mul_pos hg hlog).trans_le hn
      exact_mod_cast (Nat.cast_pos.1 this).ne'
    have h : (n : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n, Measure.dirac (X' k j) = ν' k := by
      simp only [hX', hν', Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel hn0 (by simp), one_smul]
    rw [h, unitIpm_self]
    positivity

/-- Exclusion: if the first value of the stack of `k` is at distance at least `√(2 log t)` from
`μ_k`, then the target samples are not typical. -/
lemma not_typicalTarget_of_first {ν : Kernel α ℝ} {t : ℕ} (ht : 1 ≤ t) {X : ℕ → α → ℝ} {k : α}
    (h : √(2 * Real.log t) ≤ |X 0 k - (ν k)[id]|) : ¬ TypicalTarget ν t X := fun hX ↦ by
  have h1 := hX k 1 le_rfl ht
  simp only [Finset.sum_range_one, Nat.cast_one, div_one] at h1
  exact absurd h1 h.not_gt

end Typical

/-! ### The index with the enlarged bound -/

section Index

variable {α : Type*} [MeasurableSpace α]

/-- The index `U_k(t) = U_k(t, L_k + σ_t)` of Capped-Transfer [INC-P016, Appendix sec:proof-tight]:
the rounded index of [INC-P013] with the bounds `L_k + σ_t`, the grid `S_{M_t}` and the rate `δ⁺_t`,
read on the seed `w`, the source data and the history of `t` rounds. -/
noncomputable def cappedIndex (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (S : CappedSchedule)
    (w : RoundingSeed α) (t : ℕ) (x : Source α × (Fin t → α × ℝ)) (k : α) : EReal :=
  gridIndex 𝓕 (fun k ↦ L k + S.width t) S.grid (cappedRate S.bonus S.grid) w t x k

/-- The event `𝓛_t` that the index of an optimal arm is low [INC-P016, Appendix sec:proof-tight]:
`U_i(t) < μ⋆ - σ_t` for some optimal arm `i`. -/
def HasLowOptimalIndex (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (S : CappedSchedule) (ν : Kernel α ℝ)
    (w : RoundingSeed α) (t : ℕ) (x : Source α × (Fin t → α × ℝ)) : Prop :=
  ∃ i, (ν i)[id] = bestMean ν ∧ cappedIndex 𝓕 L S w t x i < ((bestMean ν - S.width t : ℝ) : EReal)

/-- Known case: `cappedIndex` is the index that Capped-Transfer maximises over the arms that are not
dropped. -/
lemma seededCapped_policy_cappedIndex [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule)
    (w : RoundingSeed α) (t : ℕ) (x : Source α × (Fin t → α × ℝ)) :
    (seededCapped h𝓕 L S w).policy t x =
      keptPolicyMeasure t {k | IsDropped 𝓕 L S.rate S.margin x k} (cappedIndex 𝓕 L S w t x) := rfl

end Index

/-! ### The numbers of pulls with a small cost -/

/-- The cost `Φ^M_s = inf {s KL(ν̂^M_{a,s}, q) + N'_a KL(ν̂'_a[M], q')}` over the `q, q' ∈ 𝒫_M` with
`m(q) ≥ μ - σ_s` and `d(q, q') ≤ l + σ_s` [INC-P016, lem:sub], with `l = L_a`, `μ = μ⋆`, `n' = N'_a`
and the enlargements `b = σ`: the `programme` of [INC-P002] on the grid `S_M`, at the empirical laws
of the first `s` values of the target stack `X` of the arm and of the first `n'` values of its
source stack `X'`, rounded to `S_M` with the uniform variables `W` and `W'`. For `n' = 0` the source
term is `0`. -/
noncomputable def enlargedPairCost (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) (b : ℕ → ℝ) (W : ℕ → I) (X : ℕ → ℝ)
    (n' : ℕ) (W' : ℕ → I) (X' : ℕ → ℝ) (s M : ℕ) : ℝ≥0∞ :=
  programme ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) (l + b s)
    (lawVec (unitGrid M)
      ((s : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range s, Measure.dirac (roundPoint M (X j) (W j))))
    (lawVec (unitGrid M)
      ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range n', Measure.dirac (roundPoint M (X' j) (W' j))))
    (μ - b s) s n'

open Classical in
/-- The count `Σ_T = ∑_{s=1}^T 𝟙(∃ M ≥ M_s, Φ^M_s ≤ δ⁺_T)` [INC-P016, lem:sub], with the arguments
of `enlargedPairCost` and the enlargements `σ_s`, the grid sizes and the rate `δ⁺` of the
schedule `S`. -/
noncomputable def enlargedSubCount (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) (S : CappedSchedule) (T : ℕ)
    (W : ℕ → I) (X : ℕ → ℝ) (n' : ℕ) (W' : ℕ → I) (X' : ℕ → ℝ) : ℕ :=
  ((Finset.Icc 1 T).filter fun s ↦ ∃ M ≥ S.grid s,
    enlargedPairCost 𝓕 l μ S.width W X n' W' X' s M ≤
      ENNReal.ofReal (cappedRate S.bonus S.grid T)).card

/-- `Σ_T ≤ T`. -/
lemma enlargedSubCount_le (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) (S : CappedSchedule) (T : ℕ) (W : ℕ → I)
    (X : ℕ → ℝ) (n' : ℕ) (W' : ℕ → I) (X' : ℕ → ℝ) :
    enlargedSubCount 𝓕 l μ S T W X n' W' X' ≤ T := by
  classical exact (Finset.card_filter_le _ _).trans (by simp)

end Incognita.TransferBandits
