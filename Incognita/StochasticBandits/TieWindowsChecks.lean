/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Informative
public import Incognita.StochasticBandits.AnytimeGameChecks
public import Incognita.StochasticBandits.LimitGameStrong
public import Incognita.StochasticBandits.TieWindows
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Checks of the vectors at a state and of the windows near a tie

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.TieWindows`.

* `memLp_sub_clockMean_stateMeasure`: for a finite exchangeable prior on `S` and a state, the
  functions `g ↦ g_l - ḡ` are in `L²(Λ_g(s) ρ_{|a|}(dg))`, so `stateVector` is never the junk value.
* `norm_stateVector_sq` (known case): `|v_l|² = q_l(|a|, s)`, the sentence after [INC-P017,
  Definition `def:vectors`].
* `stateDist_eq_dist` (known case): `stateDist` is Mathlib's distance of the `L²` product of two
  Euclidean spaces.
* `subset_closeStates` (witness): the set `𝒦'` contains `𝒦`.
* `closeStates_eq_cthickening` (known case): for a compact `𝒦`, the set `𝒦'` is made of the states
  in Mathlib's closed thickening of `𝒦`.
* `measurable_windowMap`, `measurable_restrictArms`: the image laws are not junk values.
* `windowMap_zero_one` (known case): the window `[0, 1]` gives back the paths.
* `windowMap_eq_cellPath` (known case): on a cell of a grid, `windowMap` is `TimeGrid.cellPath` in
  the units of the window.
* `isWindowLimit_iff_tendstoInDistribution` (known case): `IsWindowLimit` is Mathlib's convergence
  in distribution of the pairs `(χ^i, ω^i)` along a subsequence.
* `le_excursionEnd`: an excursion ends after each of its times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal unitInterval RealInnerProductSpace

namespace Incognita.StochasticBandits.LimitGame

section Vectors

variable {α : Type*} [Fintype α]

/-- The function `g ↦ Λ_g(s)` is measurable. -/
lemma measurable_ofReal_stateLikelihood (s : (α → ℝ) × (α → ℝ)) :
    Measurable fun g ↦ ENNReal.ofReal (stateLikelihood g s) := by
  unfold stateLikelihood clockMean
  fun_prop

/-- For a finite exchangeable prior on `S` and a state `s`, the function `g ↦ g_l - ḡ` is in
`L²(Λ_g(s) ρ_{|a|}(dg))`. -/
lemma memLp_sub_clockMean_stateMeasure [Nonempty α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) {s : (α → ℝ) × (α → ℝ)} (hs : s ∈ stateSpace α) (l : α) :
    MemLp (fun g : α → ℝ ↦ g l - clockMean g s) 2 (stateMeasure ρ s) := by
  have hmeas : Measurable fun g : α → ℝ ↦ g l - clockMean g s := by
    unfold clockMean
    fun_prop
  have : IsFiniteMeasure (scaledPrior (∑ k, s.2 k) ρ) := by unfold scaledPrior; infer_instance
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable, stateMeasure,
    integrable_withDensity_iff (measurable_ofReal_stateLikelihood s)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hle : ∀ (g : α → ℝ), g l ^ 2 ≤ ∑ k, g k ^ 2 := fun g ↦
    Finset.single_le_sum (f := fun k ↦ g k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  refine (P017.integrable_mul_stateLikelihood (hρ.scaledPrior _).ae_sum_eq_zero hs.2.1
    (hmeas.pow_const 2) (D := 2 + 2 * ((∑ k, s.2 k)⁻¹ ^ 2 * ∑ k, s.2 k ^ 2)) fun g ↦ ?_).congr
      (Filter.Eventually.of_forall fun g ↦ by
        simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, stateLikelihood])
  have h1 : clockMean g s ^ 2 ≤ (∑ k, s.2 k)⁻¹ ^ 2 * ((∑ k, s.2 k ^ 2) * ∑ k, g k ^ 2) := by
    rw [clockMean, mul_pow]
    exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
  have h2 : 0 ≤ (∑ k, s.2 k)⁻¹ ^ 2 * ∑ k, s.2 k ^ 2 := by positivity
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [hle g, sq_nonneg (g l + clockMean g s)]

/-- **Known case** (the sentence after [INC-P017, Definition `def:vectors`]): `|v_l|²` is the
dispersion `q_l(|a|, s)`. -/
lemma norm_stateVector_sq [Nonempty α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) {s : (α → ℝ) × (α → ℝ)} (hs : s ∈ stateSpace α) (l : α) :
    ‖stateVector ρ s l‖ ^ 2 = postDispersion ρ (∑ k, s.2 k) s l := by
  have h := memLp_sub_clockMean_stateMeasure hρ hs l
  rw [stateVector, dite_eq_left h, ← real_inner_self_eq_norm_sq, L2.inner_def, postDispersion]
  have hcongr : ∫ g, ⟪h.toLp _ g, h.toLp _ g⟫ ∂stateMeasure ρ s =
      ∫ g, (g l - clockMean g s) ^ 2 ∂stateMeasure ρ s :=
    integral_congr_ae (h.coeFn_toLp.mono fun g hg ↦ by
      simp only [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  rw [hcongr, stateMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_stateLikelihood s)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, stateLikelihood, smul_eq_mul]
  ring

/-- **Known case**: `stateDist` is Mathlib's distance of `WithLp 2 (EuclideanSpace ℝ α ×
EuclideanSpace ℝ α)`, the `L²` product of two Euclidean spaces. -/
lemma stateDist_eq_dist (s s' : (α → ℝ) × (α → ℝ)) :
    stateDist s s' =
      dist (WithLp.toLp 2 (WithLp.toLp 2 s.1, WithLp.toLp 2 s.2) :
          WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α))
        (WithLp.toLp 2 (WithLp.toLp 2 s'.1, WithLp.toLp 2 s'.2)) := by
  have h : ∀ f : α → ℝ, √(∑ k, f k ^ 2) ^ 2 = ∑ k, f k ^ 2 := fun f ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp only [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, h]
  rfl

/-- **Witness**: the states at distance at most `η ≥ 0` from a set `𝒦` of states contain `𝒦`. -/
lemma subset_closeStates {𝒦 : Set ((α → ℝ) × (α → ℝ))} (h𝒦 : 𝒦 ⊆ stateSpace α) {η : ℝ}
    (hη : 0 ≤ η) : 𝒦 ⊆ closeStates 𝒦 η :=
  fun s hs ↦ ⟨h𝒦 hs, s, hs, by simpa [stateDist] using hη⟩

/-- **Known case**: for a compact `𝒦` and `η ≥ 0`, the set `𝒦'` is made of the states in Mathlib's
closed `η`-thickening of `𝒦`, for the distance of `stateDist_eq_dist`. -/
lemma closeStates_eq_cthickening {𝒦 : Set ((α → ℝ) × (α → ℝ))} (h𝒦 : IsCompact 𝒦) {η : ℝ}
    (hη : 0 ≤ η) :
    letI e : (α → ℝ) × (α → ℝ) → WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α) :=
      fun s ↦ WithLp.toLp 2 (WithLp.toLp 2 s.1, WithLp.toLp 2 s.2)
    closeStates 𝒦 η = stateSpace α ∩ e ⁻¹' Metric.cthickening η (e '' 𝒦) := by
  have he : Continuous fun s : (α → ℝ) × (α → ℝ) ↦
      (WithLp.toLp 2 (WithLp.toLp 2 s.1, WithLp.toLp 2 s.2) :
        WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α)) := by fun_prop
  rw [(h𝒦.image he).cthickening_eq_biUnion_closedBall hη]
  ext s
  simp [closeStates, stateDist_eq_dist]

end Vectors

section Windows

variable {α : Type*}

/-- The map of the paths to their rewards and clocks on a window is measurable, so `windowLaw` is
not a junk value. -/
lemma measurable_windowMap (u : I) (ζ : ℝ) : Measurable (windowMap (α := α) u ζ) := by
  have h : Continuous fun x : C(I, α → ℝ) ↦ x - ContinuousMap.const I (x u) :=
    continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const u))
  exact (measurable_rescaleMap ζ (windowTime u ζ)).comp
    ((h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd))

/-- **Known case**: on the window `[0, 1]`, the rewards and the clocks are those of the path. -/
lemma windowMap_zero_one {ω : Omega α} (h1 : ω.1 0 = 0) (h2 : ω.2 0 = 0) :
    windowMap 0 1 ω = ω := by
  have ht : ∀ r : I, windowTime 0 1 r = r := fun r ↦ by simp [windowTime]
  refine Prod.ext (ContinuousMap.ext fun r ↦ ?_) (ContinuousMap.ext fun r ↦ ?_) <;>
    simp [windowMap, rescaleMap, ht, h1, h2]

/-- **Known case**: on the cell `[t_i, t_{i+1}]` of a grid, the rewards and the clocks on the window
are the cell paths `TimeGrid.cellPath`, multiplied by `ζ^{-1/2}` and `ζ⁻¹` with
`ζ = t_{i+1} - t_i`. -/
lemma windowMap_eq_cellPath (g : TimeGrid) (i : Fin g.m) (ω : Omega α) :
    windowMap (g.t i.castSucc) ((g.t i.succ : ℝ) - g.t i.castSucc) ω =
      ((√((g.t i.succ : ℝ) - g.t i.castSucc))⁻¹ • g.cellPath i ω.1,
        ((g.t i.succ : ℝ) - g.t i.castSucc)⁻¹ • g.cellPath i ω.2) := by
  refine Prod.ext (ContinuousMap.ext fun s ↦ ?_) (ContinuousMap.ext fun s ↦ ?_) <;>
    simp [windowMap, rescaleMap, windowTime, TimeGrid.cellPath, mul_comm]

/-- Forgetting the arms outside `J` is a measurable map of the paths. -/
lemma measurable_restrictArms (J : Finset α) : Measurable (restrictArms (α := α) J) := by
  have h : Continuous fun x : C(I, α → ℝ) ↦
      (⟨fun r j ↦ x r j, by fun_prop⟩ : C(I, J → ℝ)) :=
    ContinuousMap.continuous_postcomp
      (⟨fun (y : α → ℝ) (j : J) ↦ y j, by fun_prop⟩ : C(α → ℝ, J → ℝ))
  exact (h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd)

/-- **Known case**: when the laws `Q(· | F_i)` and `R` are probabilities, `R` is a limit point of
the laws on the windows if and only if, along a subsequence, the pairs `(χ^i, ω^i)` converge in
distribution, in Mathlib's sense, to a pair of law `R`. -/
lemma isWindowLimit_iff_tendstoInDistribution [Finite α] {Q : Measure (Omega α)} {ζ : ℕ → ℝ}
    {u : ℕ → I} {F : ℕ → Set (Omega α)} {R : Measure (Omega α)} [IsProbabilityMeasure R]
    [∀ i, IsProbabilityMeasure (ProbabilityTheory.cond Q (F i))] :
    IsWindowLimit Q ζ u F R ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoInDistribution (fun i ↦ windowMap (u (φ i)) (ζ (φ i))) atTop id
        (fun i ↦ ProbabilityTheory.cond Q (F (φ i))) R := by
  have key : ∀ φ : ℕ → ℕ,
      TendstoInDistribution (fun i ↦ windowMap (u (φ i)) (ζ (φ i))) atTop id
        (fun i ↦ ProbabilityTheory.cond Q (F (φ i))) R ↔
      ∀ f : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun i ↦ ∫ p, f p ∂windowLaw Q (u (φ i)) (ζ (φ i)) (F (φ i))) atTop
          (nhds (∫ p, f p ∂R)) := fun φ ↦ by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun i ↦ (measurable_windowMap _ _).aemeasurable) aemeasurable_id]
    refine forall_congr' fun f ↦ ?_
    simp only [windowLaw, id_eq, integral_map (measurable_windowMap _ _).aemeasurable
      f.continuous.aestronglyMeasurable]
  simp only [key]
  exact ⟨fun h ↦ h.exists_subseq, fun h ↦ ⟨inferInstance, h⟩⟩

/-- An excursion ends after each of its times. -/
lemma le_excursionEnd [Fintype α] {ρ : Measure (α → ℝ)} {ω : Omega α} {u : I}
    (hu : u ∈ oneLeaderTimes ρ ω) : u ≤ excursionEnd ρ ω u :=
  le_sSup (mem_connectedComponentIn hu)

end Windows

end Incognita.StochasticBandits.LimitGame
