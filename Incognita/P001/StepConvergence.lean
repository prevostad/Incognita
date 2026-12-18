/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.P001.LimitPoliciesClosed
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # P001, `lem:g-step`, Step 5: a clock with a small delay gives a weak limit

The last step of the paper's proof of `lem:g-step` (the frozen statement
`Incognita.Statements.P001.discrete_dense`, proved in `DiscreteDense.lean`):
on one probability space, the pairs
`(X^n, τ^n)` built in Steps 1–4 converge in probability to `(X, τ)` in `Ω = C([0, 1], ℝ^α)²`, so
their laws converge weakly. The steps before it give, for every `n`, a process `Ŷ^n` whose law does
not depend on `n` (a `K`-dimensional Brownian motion, by `lem:g-time`) and the bounds

* `|X^n_k(t) - X_k(t)| ≤ |Ŷ^n_k(r) - Ŷ^n_k(r')| + n^{-1/2} sup_{s ≤ 1} |β_k(s)|` for some
  `r, r' ∈ [0, 2]` with `|r - r'| ≤ ρ_n` (the clocks `τ^n_k(t)` and `C_k(t)`);
* `|τ^n_k(t) - τ_k(t)| ≤ ρ_n + 1/n`,

with `ρ_n = 4 (K + 1)/n`. This file proves the conclusion of the paper's Step 5 from bounds of this
form, for any law `μ` of `Ŷ^n`, any scales `ρ_n → 0`, `ε_n → 0` and any real random variable `B`
(the paper's `sup_{s ≤ 1} |β_k(s)|`, here one variable for all the arms):

* the modulus of continuity on `[0, 2]` at a scale `ρ → 0` tends to `0` in `μ`-measure
  (`tendsto_measure_modulus_ge`): the event that it is at least `ε` is closed
  (`isClosed_modulus_ge`) and, for each path, empty for small `ρ` (uniform continuity on a compact
  interval, `eventually_notMem_modulus_ge`);
* hence `(X^n, τ^n) → (X, τ)` in probability (`tendstoInMeasure_of_clock_delay`), and the laws
  converge weakly (`tendsto_integral_map_of_clock_delay`, from Mathlib's
  `TendstoInMeasure.tendstoInDistribution`), in the form of the frozen statement: the integrals of
  every bounded continuous function converge.

The last sentence of the paper's proof (`𝒲` is the weak closure of the laws `Q^π` of the discrete
policies) follows from the sequences, with `lem:g-disc`(b) (`discrete_isLimitPolicy`) and the
closedness of `𝒲` (`lem:g-compact`, `isClosed_setOf_isLimitPolicy`): it is
`setOf_isLimitPolicy_eq_closure`, for any class of discrete policies (the discrete policies of
`lem:g-step`, the batched policies with continuous rules of `lem:g-dense`).

## Main statements

* `Incognita.P001.tendstoInMeasure_of_clock_delay`: convergence in probability in `Ω`.
* `Incognita.P001.tendsto_integral_map_of_clock_delay`: weak convergence of the laws.
* `Incognita.P001.setOf_isLimitPolicy_eq_closure`: the closure claim of `lem:g-step` and
  `lem:g-dense` from their sequences.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits

variable {α : Type*}

/-- The event that the modulus of continuity on `[0, 2]` at the scale `ρ` of one of the paths
`y_k` is at least `ε` is closed in `C([0, ∞), ℝ)^α`: it is the projection of a closed set along a
compact set of pairs of times. -/
lemma isClosed_modulus_ge [Finite α] (ρ ε : ℝ) :
    IsClosed {y : α → C(ℝ≥0, ℝ) | ∃ k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧ dist r r' ≤ ρ ∧
      ε ≤ |y k r - y k r'|} := by
  set K : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ 2 ∧ p.2 ≤ 2 ∧ dist p.1 p.2 ≤ ρ} with hK
  have hKc : IsCompact K := by
    refine ((isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2))).of_isClosed_subset ?_ ?_
    · change IsClosed {p : ℝ≥0 × ℝ≥0 | p.1 ≤ 2 ∧ p.2 ≤ 2 ∧ dist p.1 p.2 ≤ ρ}
      exact (isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))
    · rintro p ⟨h1, h2, -⟩
      exact ⟨⟨zero_le, h1⟩, ⟨zero_le, h2⟩⟩
  have := isCompact_iff_compactSpace.1 hKc
  set S : Set C(ℝ≥0, ℝ) := {z | ∃ p ∈ K, ε ≤ |z p.1 - z p.2|} with hS
  have hSc : IsClosed S := by
    have hS' : S = Prod.fst '' {q : C(ℝ≥0, ℝ) × K | ε ≤ |q.1 q.2.val.1 - q.1 q.2.val.2|} := by
      ext z
      constructor
      · rintro ⟨p, hp, h⟩
        exact ⟨(z, ⟨p, hp⟩), h, rfl⟩
      · rintro ⟨q, h, rfl⟩
        exact ⟨q.2.val, q.2.property, h⟩
    rw [hS']
    exact isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const (by fun_prop))
  have hU : {y : α → C(ℝ≥0, ℝ) | ∃ k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧ dist r r' ≤ ρ ∧
      ε ≤ |y k r - y k r'|} = ⋃ k, (fun y : α → C(ℝ≥0, ℝ) ↦ y k) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨k, r, r', h1, h2, h3, h4⟩
      exact Set.mem_iUnion.2 ⟨k, (r, r'), ⟨h1, h2, h3⟩, h4⟩
    · intro hy
      obtain ⟨k, p, ⟨h1, h2, h3⟩, h4⟩ := Set.mem_iUnion.1 hy
      exact ⟨k, p.1, p.2, h1, h2, h3, h4⟩
  rw [hU]
  exact isClosed_iUnion_of_finite fun k ↦ hSc.preimage (continuous_apply k)

/-- For a fixed vector of paths `y` and `ε > 0`, the modulus of continuity on `[0, 2]` of every
`y_k` at the scale `ρ_n` is eventually below `ε` when `ρ_n → 0`: the paths are uniformly continuous
on the compact interval `[0, 2]`. -/
lemma eventually_notMem_modulus_ge [Finite α] (y : α → C(ℝ≥0, ℝ)) {ε : ℝ} (hε : 0 < ε)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, y ∉ {y : α → C(ℝ≥0, ℝ) | ∃ k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧
      dist r r' ≤ ρ n ∧ ε ≤ |y k r - y k r'|} := by
  have hk : ∀ k, ∀ᶠ n in atTop, ∀ r r' : ℝ≥0, r ≤ 2 → r' ≤ 2 → dist r r' ≤ ρ n →
      |y k r - y k r'| < ε := by
    intro k
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).uniformContinuousOn_of_continuous
      (y k).continuous.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [(tendsto_order.1 hρ).2 δ hδ] with n hn r r' hr hr' hrr
    have := hδ' r ⟨zero_le, hr⟩ r' ⟨zero_le, hr'⟩ (hrr.trans_lt hn)
    rwa [Real.dist_eq] at this
  filter_upwards [eventually_all.2 hk] with n hn
  rintro ⟨k, r, r', hr, hr', hrr, hle⟩
  exact (hn k r r' hr hr' hrr).not_ge hle

/-- **The modulus of continuity at a vanishing scale tends to `0` in measure**: for a finite
measure `μ` on `C([0, ∞), ℝ)^α`, `ε > 0` and `ρ_n → 0`, the `μ`-measure of the event that the
modulus of continuity on `[0, 2]` of some `y_k` at the scale `ρ_n` is at least `ε` tends to `0`
[INC-P001, Lemma `lem:g-step`, Step 5: "the first term … tends to `0` in probability"]. -/
lemma tendsto_measure_modulus_ge [Finite α] (μ : Measure (α → C(ℝ≥0, ℝ))) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ {y : α → C(ℝ≥0, ℝ) | ∃ k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧
      dist r r' ≤ ρ n ∧ ε ≤ |y k r - y k r'|}) atTop (𝓝 0) := by
  have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) (L := atTop) μ
    (fun n ↦ (isClosed_modulus_ge (α := α) (ρ n) ε).measurableSet) fun y ↦ by
      filter_upwards [eventually_notMem_modulus_ge y hε hρ] with n hn
      simpa using hn
  simpa using this

/-- **`lem:g-step`, Step 5: convergence in probability** [INC-P001, Lemma `lem:g-step`]. On a
finite measure space, let `Ŷ^n` be random vectors of paths with the same law `μ`, `ρ_n → 0`,
`ε_n → 0` and `B` a real random variable. If, for all `n`, `ω`, `t ∈ [0, 1]` and arms `k`,
`|X^n_k(t) - X_k(t)| ≤ |Ŷ^n_k(r) - Ŷ^n_k(r')| + ε_n B` for some `r, r' ∈ [0, 2]` with
`|r - r'| ≤ ρ_n`, and `|τ^n_k(t) - τ_k(t)| ≤ ρ_n`, then `(X^n, τ^n) → (X, τ)` in measure in
`Ω = C([0, 1], ℝ^α)²`. -/
theorem tendstoInMeasure_of_clock_delay [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure (α → C(ℝ≥0, ℝ))} [IsFiniteMeasure μ]
    {X τ : Ω → C(I, α → ℝ)} {Xn τn : ℕ → Ω → C(I, α → ℝ)}
    {Yh : ℕ → Ω → α → C(ℝ≥0, ℝ)} (hYm : ∀ n, Measurable (Yh n)) (hY : ∀ n, P.map (Yh n) = μ)
    {B : Ω → ℝ} (hB : Measurable B) {ρ ε : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ n ω t k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧ dist r r' ≤ ρ n ∧
      |Xn n ω t k - X ω t k| ≤ |Yh n ω k r - Yh n ω k r'| + ε n * B ω)
    (hτ : ∀ n ω t k, |τn n ω t k - τ ω t k| ≤ ρ n) :
    TendstoInMeasure P (fun n ω ↦ ((Xn n ω, τn n ω) : LimitGame.Omega α)) atTop
      (fun ω ↦ (X ω, τ ω)) := by
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  set A : ℕ → Set (α → C(ℝ≥0, ℝ)) := fun n ↦ {y | ∃ k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧
    dist r r' ≤ ρ n ∧ η / 4 ≤ |y k r - y k r'|} with hA
  set E : ℕ → Set Ω := fun n ↦ {ω | η / 4 < |ε n * B ω|} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hB.const_mul _))
  have h1 : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) :=
    tendsto_measure_modulus_ge μ (by positivity) hρ
  have hPf : IsFiniteMeasure P := by
    have := hY 0
    have hfin : P.map (Yh 0) Set.univ < ∞ := by rw [this]; exact measure_lt_top _ _
    rw [Measure.map_apply (hYm 0) MeasurableSet.univ, Set.preimage_univ] at hfin
    exact ⟨hfin⟩
  have h2 : Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
    have := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) (L := atTop) P hEm
      fun ω ↦ by
        have ht : Tendsto (fun n ↦ ε n * B ω) atTop (𝓝 0) := by
          simpa using hε.mul_const (B ω)
        filter_upwards [(tendsto_order.1 ht.abs).2 (η / 4) (by rw [abs_zero]; positivity)]
          with n hn
        simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hn.le
    simpa using this
  have hsub : ∀ᶠ n in atTop, {ω | η ≤ dist ((Xn n ω, τn n ω) : LimitGame.Omega α) (X ω, τ ω)} ⊆
      Yh n ⁻¹' A n ∪ E n := by
    filter_upwards [(tendsto_order.1 hρ).2 (η / 2) (by positivity)] with n hn ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, not_or, hA, hE, Set.mem_ofPred_eq, not_exists,
      not_and, not_le, not_lt] at hc
    have hd : dist ((Xn n ω, τn n ω) : LimitGame.Omega α) (X ω, τ ω) ≤ η / 2 := by
      rw [Prod.dist_eq, max_le_iff, ContinuousMap.dist_le (by positivity),
        ContinuousMap.dist_le (by positivity)]
      refine ⟨fun t ↦ (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_,
        fun t ↦ (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_⟩
      · obtain ⟨r, r', hr, hr', hrr, hle⟩ := hX n ω t k
        rw [Real.dist_eq]
        have h3 := hc.1 k r r' hr hr' hrr
        linarith [le_abs_self (ε n * B ω), hc.2]
      · rw [Real.dist_eq]
        linarith [hτ n ω t k]
    have : η ≤ η / 2 := hω.out.trans hd
    linarith
  have h3 : Tendsto (fun n ↦ μ (A n) + P (E n)) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hsub] with n hn
  calc P {ω | η ≤ dist ((Xn n ω, τn n ω) : LimitGame.Omega α) (X ω, τ ω)}
      ≤ P (Yh n ⁻¹' A n ∪ E n) := measure_mono hn
    _ ≤ P (Yh n ⁻¹' A n) + P (E n) := measure_union_le _ _
    _ = μ (A n) + P (E n) := by
        rw [← Measure.map_apply (hYm n) (isClosed_modulus_ge _ _).measurableSet, hY n]

/-- **`lem:g-step`, Step 5: weak convergence** [INC-P001, Lemma `lem:g-step`]. Under the
hypotheses of `tendstoInMeasure_of_clock_delay`, on a probability space and with measurable
`(X^n, τ^n)`, the laws of `(X^n, τ^n)` converge weakly to that of `(X, τ)`: the integrals of every
bounded continuous function on `Ω` converge (the form of the frozen statement `discrete_dense`). -/
theorem tendsto_integral_map_of_clock_delay [Finite α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (α → C(ℝ≥0, ℝ))} [IsFiniteMeasure μ]
    {X τ : Ω → C(I, α → ℝ)} {Xn τn : ℕ → Ω → C(I, α → ℝ)}
    (hXm : ∀ n, Measurable fun ω ↦ ((Xn n ω, τn n ω) : LimitGame.Omega α))
    {Yh : ℕ → Ω → α → C(ℝ≥0, ℝ)} (hYm : ∀ n, Measurable (Yh n)) (hY : ∀ n, P.map (Yh n) = μ)
    {B : Ω → ℝ} (hB : Measurable B) {ρ ε : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ n ω t k, ∃ r r' : ℝ≥0, r ≤ 2 ∧ r' ≤ 2 ∧ dist r r' ≤ ρ n ∧
      |Xn n ω t k - X ω t k| ≤ |Yh n ω k r - Yh n ω k r'| + ε n * B ω)
    (hτ : ∀ n ω t k, |τn n ω t k - τ ω t k| ≤ ρ n)
    (φ : BoundedContinuousFunction (LimitGame.Omega α) ℝ) :
    Tendsto (fun n ↦ ∫ ω, φ ω ∂P.map fun ω ↦ ((Xn n ω, τn n ω) : LimitGame.Omega α)) atTop
      (𝓝 (∫ ω, φ ω ∂P.map fun ω ↦ ((X ω, τ ω) : LimitGame.Omega α))) := by
  have := Fintype.ofFinite α
  have h := (tendstoInMeasure_of_clock_delay hYm hY hB hρ hε hX hτ).tendstoInDistribution
    fun n ↦ (hXm n).aemeasurable
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h.tendsto φ

/-- **The closure claim of `lem:g-step` and `lem:g-dense`** [INC-P001, Lemma `lem:g-step`, the
last sentence of the proof]: if every limit policy `Q` is the weak limit of the laws `Q^{π_n}` of
discrete policies `π_n` of a class `S`, then `𝒲` is the weak closure of `{Q^π : π ∈ S}`. The laws
`Q^π` are limit policies (`lem:g-disc`(b), `discrete_isLimitPolicy`) and `𝒲` is closed
(`lem:g-compact`, `isClosed_setOf_isLimitPolicy`). -/
theorem setOf_isLimitPolicy_eq_closure [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}
    (hM : LimitGame.IsStrongModel α P U Y) (S : LimitGame.DiscretePolicy α → Prop)
    (hseq : ∀ Q : Measure (LimitGame.Omega α), LimitGame.IsLimitPolicy α Q →
      ∃ π : ℕ → LimitGame.DiscretePolicy α, (∀ n, S (π n)) ∧
        ∀ φ : BoundedContinuousFunction (LimitGame.Omega α) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q))) :
    {Q' : ProbabilityMeasure (LimitGame.Omega α) |
        LimitGame.IsLimitPolicy α (Q' : Measure (LimitGame.Omega α))} =
      closure {Q' : ProbabilityMeasure (LimitGame.Omega α) |
        ∃ π : LimitGame.DiscretePolicy α, S π ∧
          (Q' : Measure (LimitGame.Omega α)) = π.law P U Y} := by
  ext Q'
  constructor
  · intro hQ
    obtain ⟨π, hS, hπ⟩ := hseq Q' hQ
    have ht : Tendsto (β := ProbabilityMeasure (LimitGame.Omega α)) (fun n ↦ ⟨(π n).law P U Y,
        (discrete_isLimitPolicy P U Y hM (π n)).isProbabilityMeasure⟩) atTop (𝓝 Q') :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hπ
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ⟨π n, hS n, rfl⟩)
  · refine fun hQ ↦ closure_minimal ?_ isClosed_setOf_isLimitPolicy hQ
    rintro Q'' ⟨π, -, hπ⟩
    change LimitGame.IsLimitPolicy α (Q'' : Measure (LimitGame.Omega α))
    rw [hπ]
    exact discrete_isLimitPolicy P U Y hM π

end Incognita.P001
