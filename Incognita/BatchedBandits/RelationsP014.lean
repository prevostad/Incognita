/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.GridClasses
public import Incognita.BatchedBandits.LowerBound
public import Incognita.BatchedBandits.TwoAheadLearners
public import Incognita.P011.MainLower
public import Incognita.P014.HorizonLower
public import Incognita.P014.LiminfAttained

/-! # Relations involving P014 (and P000)

Implications between the frozen statements of [INC-P014] (`papers/P014-grid-by-grid`) and [INC-P000]
(`papers/P000-hy-unknown-imposed-grid`). The results are taken as hypotheses in the form of their
frozen statements, for the grid, the learner, the instance and the arm at hand. Placed in a separate
module, as `Incognita.BatchedBandits.RelationsP012`, to stay free of import cycles.

The lower bound along a set of ranks of [INC-P014, Theorem `thm:dichotomy`(i)] assumes only that
the count of the arm at the *next* end is `O(log t_{ℓ+2})`, on the ranks considered. It implies six
asymptotic lower bounds in expectation of [INC-P000], listed below: where the bound one batch ahead
fails, this assumption holds, and the conclusion contradicts the failure. The bound in probability
of [INC-P000, Lemma `lem:twobatches`(i)] is not among them.

## Main statements

* `Relations.dichotomy_lower_of_skip_short_batches`: [INC-P014, Theorem `thm:short`] implies
  Theorem `thm:dichotomy`(i).
* `Relations.main_lower_of_dichotomy_lower`: Theorem `thm:dichotomy`(i) implies Theorem
  `thm:main`(i), without the bounded ratios.
* `Relations.limsup_lower_of_main_lower`: Theorem `thm:main`(i) implies its version without
  logarithmic counts, with a `limsup` (the paragraph "Scope" after the theorem).
* `Relations.one_batch_ahead_of_dichotomy_lower`, `Relations.two_batches_ahead_of_dichotomy_lower`:
  it implies [INC-P000, Lemmas `lem:onebatch` and `lem:twobatches`(ii)].
* `Relations.lower_liminf_of_dichotomy_lower`, `Relations.lower_limsup_of_dichotomy_lower`,
  `Relations.lower_regret_liminf_of_dichotomy_lower`,
  `Relations.lower_regret_limsup_of_dichotomy_lower`: it implies [INC-P000, Theorem `thm:lower` and
  Theorem `thm:main`(a), (c), lower bounds].
* `Relations.liminf_lower_of_lower_liminf`: [INC-P000, Lemma `lem:onebatch` and Theorem `thm:lower`]
  imply the two lower bounds of [INC-P014, Corollary `cor:liminf`].
* `Relations.horizon_lower_of_long_batches`: the lower bound of [INC-P014, Theorem `thm:horizon`]
  on the grids with long batches (the text after the theorem) implies its item (i).
* `Relations.main_upper_of_groups_upper`: [INC-P014, Theorem `thm:groups`(ii)], with `r = g`,
  implies Theorem `thm:main`(ii).
* `Relations.three_ends_sufficient_of_price_attained`: [INC-P014, Theorem `thm:price`, the learner
  `TA₃`] implies the second claim of Corollary `cor:three`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped ENNReal Topology

namespace Incognita.BatchedBandits.Relations

/-! ### Sequences on a grid -/

section Sequences

variable {K : ℕ} {g : Grid K} {N : ℕ → ℝ} {D : ℝ}

/-- One batch ahead from the bound along sets of ranks, for a non-decreasing sequence `N`: on the
set `J` of the ranks `j` with `N (j + 1) ≤ c log t_{j+2}`, the bound gives
`c log t_{j+2} < N j ≤ N (j + 1)`. So `J` is finite. -/
private lemma eventually_lt_div_logEnd_succ (hN : Monotone N)
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → N (ℓ + 1) ≤ C * g.logEnd (ℓ + 2)) →
      ∀ c < D, ∀ᶠ ℓ in atTop, ℓ ∈ J → c < N ℓ / g.logEnd (ℓ + 2)) :
    ∀ c < D, ∀ᶠ ℓ in atTop, c < N ℓ / g.logEnd (ℓ + 1) := by
  intro c hc
  by_contra hne
  have hfreq : ∃ᶠ j in atTop, 1 ≤ j ∧ N (j + 1) ≤ c * g.logEnd (j + 2) := by
    rw [frequently_atTop]
    intro n
    obtain ⟨ℓ, hℓn, hℓ⟩ := frequently_atTop.1 (not_eventually.1 hne) (n + 2)
    refine ⟨ℓ - 1, by omega, by omega, ?_⟩
    rw [show ℓ - 1 + 1 = ℓ by omega, show ℓ - 1 + 2 = ℓ + 1 by omega]
    exact (div_le_iff₀ (g.logEnd_pos (by omega))).1 (not_lt.1 hℓ)
  have hev := h (J := {j | 1 ≤ j ∧ N (j + 1) ≤ c * g.logEnd (j + 2)})
    (Nat.frequently_atTop_iff_infinite.1 hfreq) (fun _ hj ↦ hj.1)
    ⟨c, Eventually.of_forall fun _ hj ↦ hj.2⟩ c hc
  obtain ⟨j, hj, hj'⟩ := (hfreq.and_eventually hev).exists
  have h1 := (lt_div_iff₀ (g.logEnd_pos (show 1 ≤ j + 2 by omega))).1 (hj' hj)
  linarith [hN (Nat.le_succ j), hj.2]

/-- Two batches ahead from the bound along sets of ranks: the set of all the ranks. -/
private lemma eventually_lt_div_logEnd_add_two
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → N (ℓ + 1) ≤ C * g.logEnd (ℓ + 2)) →
      ∀ c < D, ∀ᶠ ℓ in atTop, ℓ ∈ J → c < N ℓ / g.logEnd (ℓ + 2))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, N (ℓ + 1) ≤ C * g.logEnd (ℓ + 2)) :
    ∀ c < D, ∀ᶠ ℓ in atTop, c < N ℓ / g.logEnd (ℓ + 2) := by
  intro c hc
  obtain ⟨C, hC⟩ := hlog
  filter_upwards [h (Set.Ici_infinite 1) (fun _ hj ↦ hj) ⟨C, hC.mono fun _ h1 _ ↦ h1⟩ c hc,
    eventually_ge_atTop 1] with ℓ h1 h2 using h1 h2

/-- A sequence that is `O(log t_ℓ)` satisfies the hypothesis of
`eventually_lt_div_logEnd_add_two`, as `log t_{ℓ+1} ≤ log t_{ℓ+2}`. -/
private lemma exists_le_logEnd_add_two (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, N ℓ ≤ C * g.logEnd ℓ) :
    ∃ C : ℝ, ∀ᶠ ℓ in atTop, N (ℓ + 1) ≤ C * g.logEnd (ℓ + 2) := by
  obtain ⟨C, hC⟩ := hlog
  refine ⟨|C|, ((tendsto_add_atTop_nat 1).eventually hC).mono fun ℓ hℓ ↦ ?_⟩
  calc N (ℓ + 1) ≤ C * g.logEnd (ℓ + 1) := hℓ
    _ ≤ |C| * g.logEnd (ℓ + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (g.logEnd_nonneg _)
    _ ≤ |C| * g.logEnd (ℓ + 2) :=
      mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.le_succ _)) (abs_nonneg C)

/-- From `log t_{ℓ+1}` to `log t_ℓ` on a grid with ratio limit `x`: the factor `x`. -/
private lemma eventually_lt_div_logEnd_of_succ (h0 : ∀ ℓ, 0 ≤ N ℓ) {x : ℝ} (hx : 0 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x))
    (h : ∀ c < D, ∀ᶠ ℓ in atTop, c < N ℓ / g.logEnd (ℓ + 1)) :
    ∀ c < D * x, ∀ᶠ ℓ in atTop, c < N ℓ / g.logEnd ℓ := by
  intro c hc
  filter_upwards [eventually_lt_mul_of_tendsto hx
    (Eventually.of_forall fun ℓ ↦ div_nonneg (h0 ℓ) (g.logEnd_nonneg (ℓ + 1))) h
    (hg.comp (tendsto_add_atTop_nat 1)) c hc, eventually_ge_atTop 1] with ℓ h1 h2
  rwa [Function.comp_apply, g.ratio_of_two_le (by omega), Nat.add_sub_cancel,
    div_mul_div_cancel₀ (g.logEnd_pos (by omega)).ne'] at h1

end Sequences

/-! ### The lower bounds -/

section Lower

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {g : Grid (Fintype.card α)} {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α}

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P014, Theorem `thm:short`] ⇒ Theorem `thm:dichotomy`(i)): the group of
short batches that follows `t_{ℓ+1}` is empty, `q(ℓ) = ℓ + 1`. -/
lemma dichotomy_lower_of_skip_short_batches
    (h : ∀ {I : Set ℕ}, I.Infinite → (∀ ℓ ∈ I, 1 ≤ ℓ) → ∀ {q : ℕ → ℕ}, (∀ ℓ ∈ I, ℓ + 1 ≤ q ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I →
        (g.t (q ℓ) : ℝ) - g.t (ℓ + 1) ≤ C * Real.log (g.t (q ℓ + 1))) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ I → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (q ℓ + 1))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ I → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (q ℓ + 1)))
    {J : Set ℕ} (hJ : J.Infinite) (hJ1 : ∀ ℓ ∈ J, 1 ≤ ℓ)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) :=
  h hJ hJ1 (q := fun ℓ ↦ ℓ + 1) (fun _ _ ↦ le_rfl)
    ⟨0, Eventually.of_forall fun ℓ _ ↦ by simp⟩ hlog

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)] ⇒ Theorem `thm:main`(i)): `J` is the set
of all ranks. The bounded ratios of `thm:main`(i) are not needed. -/
lemma main_lower_of_dichotomy_lower
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) :=
  eventually_lt_div_logEnd_add_two h (exists_le_logEnd_add_two hlog)

omit [MeasurableSingletonClass α] in
/-- **Consequence** of [INC-P014, Theorem `thm:main`(i)], stated in the paragraph "Scope" that
follows it: on a grid with bounded ratios, and without the condition of logarithmic counts,
`limsup_ℓ E[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`. If the `limsup` were smaller, the counts would be at
most `c log t_{ℓ+2} ≤ c X² log t_ℓ`, so logarithmic, and `thm:main`(i) would apply. -/
lemma limsup_lower_of_main_lower (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (h : (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  intro c hc
  by_contra hne
  have hle := not_frequently.1 hne
  obtain ⟨X, hX⟩ := hratio
  refine absurd (h ⟨|c| * X ^ 2, ?_⟩ c hc) fun hev ↦ ?_
  · filter_upwards [hle, P014.eventually_logEnd_add_two_le hX] with ℓ h1 h2
    calc ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))
        ≤ c * g.logEnd (ℓ + 2) := (div_le_iff₀ (g.logEnd_pos (by omega))).1 (not_lt.1 h1)
      _ ≤ |c| * g.logEnd (ℓ + 2) := mul_le_mul_of_nonneg_right (le_abs_self c) (g.logEnd_nonneg _)
      _ ≤ |c| * (X ^ 2 * g.logEnd ℓ) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
      _ = |c| * X ^ 2 * Real.log (g.t ℓ) := by rw [Grid.logEnd]; ring
  · obtain ⟨ℓ, h1, h2⟩ := (hev.and hle).exists
    exact h2 h1

/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)] ⇒ [INC-P000, Lemma `lem:onebatch`]):
`J` is the set of the ranks `j` where `E[N_a(t_{j+1})] ≤ c log t_{j+2}`, `c < 1 / 𝒦_a`; if it were
infinite, `E[N_a(t_j)] > c log t_{j+2}` would contradict `E[N_a(t_j)] ≤ E[N_a(t_{j+1})]`. -/
lemma one_batch_ahead_of_dichotomy_lower
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)) :=
  eventually_lt_div_logEnd_succ
    ((P011.monotone_integral_pullCount IT.measurable_action _ a).comp g.strictMono.monotone) h

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)] ⇒ [INC-P000, Lemma
`lem:twobatches`(ii)]): `J` is the set of all ranks. The hypothesis `liminf_ℓ B_ℓ / t_ℓ > 0` of P000
is not needed. -/
lemma two_batches_ahead_of_dichotomy_lower
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))) ≤ C * Real.log (g.t (ℓ + 1))) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t (ℓ - 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)) := by
  intro c hc
  obtain ⟨C, hC⟩ := hlog
  have hC' : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * g.logEnd (ℓ + 2) :=
    (tendsto_add_atTop_nat 1).eventually hC
  have h1 := eventually_lt_div_logEnd_add_two (g := g)
    (N := fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))) h ⟨C, hC'⟩ c hc
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually h1, eventually_ge_atTop 1] with ℓ h2 h3
  rwa [show ℓ - 1 + 2 = ℓ + 1 by omega] at h2

/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)] ⇒ [INC-P000, Theorem `thm:lower`(i) and
(ii)], `liminf`): the bound one batch ahead for `x = 1`, two batches ahead for logarithmic
counts. -/
lemma lower_liminf_of_dichotomy_lower
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hlog : x = 1 ∨ (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)) :
    ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) := by
  intro c hc
  have h0 (ℓ : ℕ) : 0 ≤ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rcases hlog with rfl | hO
  · exact eventually_lt_div_logEnd_of_succ h0 one_pos hg (one_batch_ahead_of_dichotomy_lower h) c
      (by simpa using hc)
  · obtain ⟨C, hC⟩ := hO.bound
    refine eventually_lt_div_log_t_of_eventually_lt_div_log_t_add_two g (by linarith) hg h0
      (main_lower_of_dichotomy_lower h ⟨C, hC.mono fun ℓ hℓ ↦ ?_⟩) c (by rwa [mul_one_div])
    rwa [Real.norm_of_nonneg (h0 ℓ), Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at hℓ

/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)] ⇒ [INC-P000, Theorem `thm:lower`(i) and
(ii)], `limsup`): counts that are not logarithmic have an infinite `limsup`. -/
lemma lower_limsup_of_dichotomy_lower
    (h : ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) := by
  intro c hc
  by_cases hO : (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)
  · exact (lower_liminf_of_dichotomy_lower h hx hg (Or.inr hO) c hc).frequently
  · exact frequently_lt_div_log_t_of_not_isBigO g
      (fun ℓ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) hO c

/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)], for every sub-optimal arm ⇒ [INC-P000,
Theorem `thm:lower`(iii)]): the sum of the bounds of `lower_liminf_of_dichotomy_lower` with the
weights `Δ_c`. -/
lemma lower_regret_liminf_of_dichotomy_lower
    (h : ∀ {a : α}, 0 < gap ν a → ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hlog : x = 1 ∨ ∀ c, 0 < gap ν c → (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)) :
    ∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) := by
  intro c' hc'
  refine eventually_lt_regret_div_log_t_of_forall g
    (L := fun c ↦ x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
    (fun c hc ↦ lower_liminf_of_dichotomy_lower (h hc) hx hg (hlog.imp_right fun hO ↦ hO c hc))
    c' (hc'.trans_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Implication** ([INC-P014, Theorem `thm:dichotomy`(i)], for every sub-optimal arm ⇒ [INC-P000,
Theorem `thm:main`(c), lower bound]): if a sub-optimal arm has counts that are not logarithmic, the
`limsup` of the regret is infinite. -/
lemma lower_regret_limsup_of_dichotomy_lower
    (h : ∀ {a : α}, 0 < gap ν a → ∀ {J : Set ℕ}, J.Infinite → (∀ ℓ ∈ J, 1 ≤ ℓ) →
      (∃ C : ℝ, ∀ᶠ ℓ in atTop, ℓ ∈ J → ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2))) →
      ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, ℓ ∈ J → c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))
    {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∃ᶠ ℓ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ) := by
  intro c' hc'
  by_cases hall : ∀ c, 0 < gap ν c → (fun ℓ ↦ (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)
  · exact (lower_regret_liminf_of_dichotomy_lower h hx hg (Or.inr hall) c' hc').frequently
  · simp only [not_forall, exists_prop] at hall
    obtain ⟨c, hc, hO⟩ := hall
    exact frequently_lt_regret_div_log_t_of_not_isBigO g hc hO c'

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P000, Lemma `lem:onebatch` and Theorem `thm:lower`(ii)] ⇒ [INC-P014,
Corollary `cor:liminf`, the two lower bounds]): `log t_{ℓ+1} ∼ x log t_ℓ` for the first; the second
is the bound of P000 for logarithmic counts. -/
lemma liminf_lower_of_lower_liminf {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hone : ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 1)))
    (hlower : x = 1 ∨ (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)))) =O[atTop] (fun ℓ ↦ Real.log (g.t ℓ)) →
      ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) :
    (∀ c < x / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) ∧
    ((∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
      ∀ c < x ^ 2 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
        ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t ℓ)) := by
  have h0 (ℓ : ℕ) : 0 ≤ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  refine ⟨fun c hc ↦ eventually_lt_div_logEnd_of_succ h0 (one_pos.trans hx) hg hone c
    (by rwa [one_div_mul_eq_div]), fun ⟨C, hC⟩ ↦ hlower (Or.inr (.of_bound C ?_))⟩
  filter_upwards [hC] with ℓ hℓ
  rwa [Real.norm_of_nonneg (h0 ℓ), Real.norm_of_nonneg (Real.log_natCast_nonneg _)]

omit [MeasurableSingletonClass α] in
/-- **Implication** ([INC-P014, the text after Theorem `thm:horizon`] ⇒ Theorem `thm:horizon`(i)):
the lower bound `max(1, X² / Y)` on the class `𝒢_X`, for a learner consistent on the grids of `𝒢_X`,
gives the one on the larger class `𝒢°_X`, whose factor is at least that of `𝒢_X`. -/
lemma horizon_lower_of_long_batches {π : Grid (Fintype.card α) → Algorithm Unit α ℝ} {X Y : ℝ}
    (h : (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits α)) →
      ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ priceFactor π ν a X)
    (hc : ∀ g ∈ groupedGridClass (Fintype.card α) X,
      IsConsistentAtBatchEnds (π g) g (unitBandits α)) :
    ENNReal.ofReal (max 1 (X ^ 2 / Y)) ≤ groupPriceFactor π ν a X :=
  (h fun g hg ↦ hc g (gridClass_subset_groupedGridClass _ X hg)).trans
    (P014.priceFactor_le_groupPriceFactor π ν a X)

end Lower

/-! ### The upper bounds -/

section Upper

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {e : Fin (Fintype.card α) ≃ α}

/-- **Implication** ([INC-P014, Theorem `thm:groups`(ii)] ⇒ Theorem `thm:main`(ii)): a grid whose
batches are long compared with `log t_ℓ` is its own grid of long ends, `r = g`. -/
lemma main_upper_of_groups_upper {g : Grid (Fintype.card α)}
    (h : ∀ {r : Grid (Fintype.card α)} {m : ℕ → ℕ}, (∀ k, r.t k = g.t (m k)) →
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) →
      Tendsto (fun k ↦ ((g.t (m k + 1) : ℝ) - r.t k) / Real.log (r.t k)) atTop atTop →
      (∃ C : ℝ, ∀ᶠ k in atTop,
        (r.t (k + 1) : ℝ) - g.t (m k + 1) ≤ C * Real.log (g.t (m k + 1))) →
      IsBatched (ta3 e r) g ∧ IsConsistentAtBatchEnds (ta3 e r) g (unitBandits α) ∧
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
          Tendsto (fun k ↦ (∫ ω, (pullCount IT.action a (r.t k) ω : ℝ)
            ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) / Real.log (r.t (k + 2))) atTop
            (𝓝 (1 /
              (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
          (Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
              (𝓝 0) →
            Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (ta3 e r) (Environment.bandit ν))) /
                Real.log (r.t (sInf {k | g.t ℓ ≤ r.t k} + 2))) atTop
              (𝓝 (1 /
                (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal))))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        Tendsto (fun ℓ ↦ (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (ta3 e g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))) atTop
          (𝓝 (1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) := by
  have hlong : Tendsto (fun k ↦ ((g.t (k + 1) : ℝ) - g.t k) / Real.log (g.t k)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hlen.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    exact div_le_div_of_nonneg_left
      (sub_nonneg.2 (by exact_mod_cast g.strictMono.monotone (Nat.le_succ k)))
      (g.logEnd_pos hk) (g.logEnd_monotone (Nat.le_succ k))
  obtain ⟨-, h1, h2⟩ := h (r := g) (m := id) (fun _ ↦ rfl) hratio hlong
    ⟨0, Eventually.of_forall fun k ↦ by simp⟩
  exact ⟨h1, fun ν _ hν a ha ↦ (h2 ν hν a ha).1⟩

/-- **Implication** ([INC-P014, Theorem `thm:price`, the claims on `TA₃`] ⇒ Corollary `cor:three`,
second claim): `TA₃` does not depend on `X`. -/
lemma three_ends_sufficient_of_price_attained
    (h : ∀ {X : ℝ}, 1 ≤ X → (∀ k : ℕ, 3 ≤ k → InfoModel (k : ℕ∞) (ta3 e)) ∧
      (∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        priceFactor (ta3 e) ν a X = 1) :
    InfoModel (3 : ℕ∞) (ta3 e) ∧
      (∀ X : ℝ, 1 ≤ X → ∀ g ∈ gridClass (Fintype.card α) X,
        IsConsistentAtBatchEnds (ta3 e g) g (unitBandits α)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → ∀ a : α, 0 < gap ν a →
        ∀ X : ℝ, 1 ≤ X → priceFactor (ta3 e) ν a X = 1 :=
  ⟨by exact_mod_cast (h le_rfl).1 3 le_rfl, fun _ hX ↦ (h hX).2.1,
    fun ν _ hν a ha _ hX ↦ (h hX).2.2 ν hν a ha⟩

end Upper

end Incognita.BatchedBandits.Relations
