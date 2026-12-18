/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.StochasticBandits.LimitGameStrongChecks
public import Mathlib.Topology.TietzeExtension
public import TauCeti.MeasureTheory.Function.Lusin

/-! # P001, `lem:g-dense`, Step 1: continuous decision maps

Step 1 of the paper's proof of `lem:g-dense` (the frozen statement
`Incognita.Statements.P001.batched_dense`, proved in `BatchedDense.lean`):
the rules of a discrete policy `π` can
be made continuous at the price of an event of small probability. For `η > 0`, Lusin's theorem
(Tau Ceti's `Measurable.exists_isClosed_measure_sdiff_lt_continuousOn`) gives, for each cell `i`,
a closed set `C_i` of inputs `(u, x)` of the rule `F_i`, of mass at least `1 - η/m` under the law
of the input `(U, X stopped at t_i)`, on which `F_i` is continuous; Tietze's theorem extends
`F_i|_{C_i}` to a continuous map, and a continuous retraction onto the simplex
(`exists_retraction_simplex`, instead of the paper's Euclidean projection) brings its values back
to the simplex without changing them on `C_i`. Run on the same `(U, Y)`, the two policies coincide
as long as the inputs of `π` lie in the `C_i` (`propsUpTo_mk_eq`), so their runs differ only on an
event of probability at most `η` (`exists_continuous_rules_run_eq`), and the laws of the policies
with continuous rules converge weakly to `Q^π` as `η → 0` (`exists_seq_continuous_rules`).

## Main statements

* `Incognita.P001.exists_retraction_simplex`: a continuous retraction of `ℝ^α` onto the simplex.
* `Incognita.P001.exists_continuous_rules_run_eq`: Step 1 for one `η`.
* `Incognita.P001.exists_seq_continuous_rules`: discrete policies with continuous rules, on the grid
  of `π`, whose laws converge weakly to `Q^π`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-- A **continuous retraction of `ℝ^α` onto the simplex**:
`r(p)_k = (p_k⁺ + c(p)) / (∑_j p_j⁺ + K c(p))` with `c(p) = (1 - ∑_j p_j⁺)⁺`. Its denominator is
at least `1`, and on the simplex `p⁺ = p`, `∑_j p_j = 1` and `c(p) = 0`. -/
lemma exists_retraction_simplex [Nonempty α] :
    ∃ r : (α → ℝ) → α → ℝ, Continuous r ∧ (∀ p, r p ∈ LMLExplore.simplex α) ∧
      ∀ p ∈ LMLExplore.simplex α, r p = p := by
  set s : (α → ℝ) → ℝ := fun p ↦ ∑ j, max (p j) 0 with hs
  set c : (α → ℝ) → ℝ := fun p ↦ max (1 - s p) 0 with hc
  have hK : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs0 : ∀ p, 0 ≤ s p := fun p ↦ Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hden : ∀ p, 1 ≤ s p + Fintype.card α * c p := by
    intro p
    rcases le_total 1 (s p) with h | h
    · have : 0 ≤ Fintype.card α * c p := mul_nonneg (by positivity) (le_max_right _ _)
      linarith
    · have hcp : c p = 1 - s p := max_eq_left (by linarith)
      rw [hcp]
      nlinarith [hs0 p]
  refine ⟨fun p k ↦ (max (p k) 0 + c p) / (s p + Fintype.card α * c p), ?_,
    fun p ↦ LMLExplore.mem_simplex_iff.2 ⟨?_, ?_⟩, fun p hp ↦ ?_⟩
  · refine continuous_pi fun k ↦ Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
    linarith [hden p]
  · intro k
    exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (zero_le_one.trans (hden p))
  · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, div_self (one_pos.trans_le (hden p)).ne']
  · rw [LMLExplore.mem_simplex_iff] at hp
    have hmax : ∀ k, max (p k) 0 = p k := fun k ↦ max_eq_left (hp.1 k)
    have hsp : s p = 1 := by simp only [hs, hmax, hp.2]
    have hcp : c p = 0 := by simp [hc, hsp]
    funext k
    simp [hmax, hsp, hcp]

/-- Two discrete policies on the same grid whose rules agree at the inputs that the run of the
first one meets, up to the cell `n`, have the same proportions of the first `n` cells. -/
lemma propsUpTo_mk_eq (π : DiscretePolicy α) (R : Fin π.grid.m → ℝ × C(I, α → ℝ) → α → ℝ)
    (hR : ∀ i, Measurable (R i)) (hRm : ∀ i z, R i z ∈ LMLExplore.simplex α) (u : ℝ)
    (y : α → C(ℝ≥0, ℝ)) (n : ℕ)
    (h : ∀ i : Fin π.grid.m, (i : ℕ) < n →
      R i (u, π.obsFrom y (π.propsUpTo u y i) i) =
        π.rule i (u, π.obsFrom y (π.propsUpTo u y i) i)) :
    (DiscretePolicy.mk π.grid R hR hRm).propsUpTo u y n = π.propsUpTo u y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih fun i hi ↦ h i (hi.trans (Nat.lt_succ_self n))
    funext j
    simp only [DiscretePolicy.propsUpTo]
    split_ifs with hj hn
    · rw [ih']
      exact h ⟨n, hn⟩ (Nat.lt_succ_self n)
    · rfl
    · rw [ih']

/-- **`lem:g-dense`, Step 1** [INC-P001, Lemma `lem:g-dense`]: for a discrete policy `π` on a
strong model and `η > 0`, there is a discrete policy on the same grid with continuous rules whose
run coincides with that of `π` outside a measurable event of probability at most `η`. By Lusin's
theorem for the law of each input `(U, X stopped at t_i)`, Tietze's extension theorem, and the
retraction `exists_retraction_simplex`. -/
theorem exists_continuous_rules_run_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ π' : DiscretePolicy α, π'.grid = π.grid ∧ (∀ i, Continuous (π'.rule i)) ∧
      ∃ A : Set Ω, MeasurableSet A ∧ P A ≤ η ∧
        ∀ ω ∉ A, π'.run (U ω) (Y ω) = π.run (U ω) (Y ω) := by
  have := hM.isProbabilityMeasure
  have hm : 0 < π.grid.m := by
    by_contra h
    have h0 : (Fin.last π.grid.m) = 0 := Fin.ext (by simp; omega)
    have := π.grid.t_last
    rw [h0, π.grid.t_zero] at this
    exact zero_ne_one this
  have hne : Nonempty α := LMLExplore.nonempty_of_mem_simplex (π.rule_mem ⟨0, hm⟩ (0, 0))
  -- the input `(U, X stopped at t_i)` of the rule of the cell `i`
  set ι : Fin π.grid.m → Ω → ℝ × C(I, α → ℝ) :=
    fun i ω ↦ (U ω, π.obsFrom (Y ω) (π.propsUpTo (U ω) (Y ω) i) i) with hι
  have hιm : ∀ i, Measurable (ι i) := fun i ↦ hM.measurable_U.prodMk
    ((π.measurable_obsFrom i).comp (hM.measurable_Y.prodMk
      ((π.measurable_propsUpTo i).comp (hM.measurable_U.prodMk hM.measurable_Y))))
  have hε : η / π.grid.m ≠ 0 := ENNReal.div_ne_zero.2 ⟨hη, ENNReal.natCast_ne_top _⟩
  -- Lusin's theorem for the law of each input
  have hF : ∀ i, ∃ F : Set (ℝ × C(I, α → ℝ)), IsClosed F ∧
      P.map (ι i) Fᶜ < η / π.grid.m ∧ ContinuousOn (π.rule i) F := by
    intro i
    obtain ⟨F, -, hFc, hFμ, hFcont⟩ :=
      (π.measurable_rule i).exists_isClosed_measure_sdiff_lt_continuousOn (μ := P.map (ι i))
        (s := Set.univ) nullMeasurableSet_univ (measure_ne_top _ _) hε
    exact ⟨F, hFc, by rwa [Set.compl_eq_univ_sdiff], hFcont⟩
  choose F hFc hFμ hFcont using hF
  -- Tietze's extension theorem, then the retraction onto the simplex
  obtain ⟨r, hrc, hrm, hrid⟩ := exists_retraction_simplex (α := α)
  have hext : ∀ i, ∃ g : C(ℝ × C(I, α → ℝ), α → ℝ), ∀ z ∈ F i, g z = π.rule i z := by
    intro i
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hFc i)
      ⟨(F i).domRestrict (π.rule i), (hFcont i).domRestrict⟩
    exact ⟨g, fun z hz ↦ congr($hg ⟨z, hz⟩)⟩
  choose g hg using hext
  refine ⟨⟨π.grid, fun i z ↦ r (g i z), fun i ↦ (hrc.comp (g i).continuous).measurable,
    fun i z ↦ hrm _⟩, rfl, fun i ↦ hrc.comp (g i).continuous, ⋃ i, ι i ⁻¹' (F i)ᶜ, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun i ↦ hιm i (hFc i).isOpen_compl.measurableSet
  · calc P (⋃ i, ι i ⁻¹' (F i)ᶜ) ≤ ∑ i, P (ι i ⁻¹' (F i)ᶜ) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin π.grid.m, η / π.grid.m := Finset.sum_le_sum fun i _ ↦ by
          rw [← Measure.map_apply (hιm i) (hFc i).isOpen_compl.measurableSet]
          exact (hFμ i).le
      _ ≤ η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_div_le
  · intro ω hω
    have hp := propsUpTo_mk_eq π (fun i z ↦ r (g i z))
      (fun i ↦ (hrc.comp (g i).continuous).measurable) (fun i z ↦ hrm _) (U ω) (Y ω) π.grid.m
      fun i _ ↦ by
        have hi : ι i ω ∈ F i := by
          by_contra h
          exact hω (Set.mem_iUnion.2 ⟨i, h⟩)
        change r (g i (ι i ω)) = π.rule i (ι i ω)
        rw [hg i _ hi, hrid _ (π.rule_mem _ _)]
    refine Prod.ext ?_ ?_
    · change π.obsFrom (Y ω) (DiscretePolicy.propsUpTo _ (U ω) (Y ω) π.grid.m) π.grid.m = _
      rw [hp]
      rfl
    · ext t k
      change π.allocFrom (DiscretePolicy.propsUpTo _ (U ω) (Y ω) π.grid.m) π.grid.m t k = _
      rw [hp]
      rfl

/-- The integral of a bounded continuous function under the law `Q^π` is that of its composition
with the run, under `P`. -/
lemma integral_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (φ : BoundedContinuousFunction (Omega α) ℝ) :
    ∫ ω, φ ω ∂π.law P U Y = ∫ ω, φ (π.run (U ω) (Y ω)) ∂P :=
  integral_map (π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)).aemeasurable
    φ.continuous.aestronglyMeasurable

/-- **`lem:g-dense`, Step 1, as a sequence** [INC-P001, Lemma `lem:g-dense`]: for a discrete policy
`π` on a strong model, there are discrete policies on the grid of `π` with continuous rules whose
laws converge weakly to `Q^π`: `exists_continuous_rules_run_eq` with `η = 1/(n + 1)`, and
`|E_{Q^{π_n}} φ - E_{Q^π} φ| ≤ 2 ‖φ‖ η`. -/
theorem exists_seq_continuous_rules {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) :
    ∃ π' : ℕ → DiscretePolicy α, (∀ n, (π' n).grid = π.grid ∧ ∀ i, Continuous ((π' n).rule i)) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π' n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂π.law P U Y)) := by
  have := hM.isProbabilityMeasure
  choose π' hg hc A hA hPA hrun using fun n : ℕ ↦
    exists_continuous_rules_run_eq hM π (η := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
  refine ⟨π', fun n ↦ ⟨hg n, hc n⟩, fun φ ↦ ?_⟩
  simp_rw [integral_law_eq hM]
  have hint : ∀ ρ : DiscretePolicy α, Integrable (fun ω ↦ φ (ρ.run (U ω) (Y ω))) P := fun ρ ↦
    (φ.integrable (P.map fun ω ↦ ρ.run (U ω) (Y ω))).comp_measurable
      (ρ.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y))
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖φ‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖φ‖)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
  rw [dist_eq_norm, ← integral_sub (hint _) (hint _)]
  have hb : ∀ ω, ‖φ ((π' n).run (U ω) (Y ω)) - φ (π.run (U ω) (Y ω))‖ ≤
      (A n).indicator (fun _ ↦ 2 * ‖φ‖) ω := by
    intro ω
    by_cases hω : ω ∈ A n
    · rw [Set.indicator_of_mem hω, ← dist_eq_norm]
      exact φ.dist_le_two_norm _ _
    · rw [Set.indicator_of_notMem hω, hrun n ω hω, sub_self, norm_zero]
  refine (norm_integral_le_of_norm_le ((integrable_const _).indicator (hA n))
    (Eventually.of_forall hb)).trans ?_
  rw [integral_indicator_const _ (hA n), smul_eq_mul, mul_comm]
  gcongr
  have := ENNReal.toReal_mono (by simp) (hPA n)
  rw [measureReal_def]
  refine this.trans (le_of_eq ?_)
  rw [ENNReal.toReal_inv, one_div]
  congr 1

end Incognita.P001
