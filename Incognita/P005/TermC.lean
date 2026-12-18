/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.FiniteSupport
public import Incognita.StochasticBandits.GravesLai
public import LMLExplore.Bandits.ArrayModel.Basic

/-! # P005, Lemma `lem:termC`: the suboptimal arm

Proof of the frozen statement `Incognita.Statements.P005.klucbKurt_termC` ([INC-P005, Lemma
`lem:termC`]), following the paper: the row `a` of LML's reward array is an independent sequence
of law `ν_a` (LML's `hasLaw_snd_apply_arrayMeasure`, `iIndepFun_snd_apply_prod_streamMeasure`), so
the hypothesis (the conclusion of `thm:deviation`(ii)) bounds the probability of each event of
`C`, and `E[C] = ∑_{s ≥ 1} ℙ(…) ≤ ∑_{s ≥ 1} 2J e^{-2sη²} = 2J / (e^{2η²} - 1)`. The events are
measurable by `lem:index`(i) (`kinf_empirical_usc`).
-/

@[expose] public section

open MeasureTheory Filter Real Bandits Bandits.ArrayModel

open ProbabilityTheory (HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `𝒦` of the empirical law of the first `s ≥ 1` terms of a sequence is a measurable function of
the sequence: `lem:index`(i) (`kinf_empirical_usc`) on the first `s` coordinates. -/
lemma measurable_dInf_empirical_range {κ : ℝ} (hκ : 1 < κ) {s : ℕ} (hs : 1 ≤ s) (μ : ℝ) :
    Measurable fun x : ℕ → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) μ := by
  have heq : (fun x : ℕ → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)) μ) =
      (fun z : Fin s → ℝ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((s : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)) μ) ∘ (fun x i ↦ x i) := by
    funext x
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (x l)) s]
  rw [heq]
  exact (kinf_empirical_usc hκ hs μ).2.comp (by fun_prop)

/-- `∑_{s ≥ 1} 2J e^{-2sη²} = 2J / (e^{2η²} - 1)` for `η > 0`, in `ℝ≥0∞`: a geometric series. -/
lemma tsum_two_mul_exp_le {J : ℕ} {η : ℝ} (hη : 0 < η) :
    ∑' s : ℕ, ENNReal.ofReal (2 * J * exp (-(2 * ((s + 1 : ℕ) : ℝ) * η ^ 2))) =
      ENNReal.ofReal (2 * J / (exp (2 * η ^ 2) - 1)) := by
  set r := exp (-(2 * η ^ 2))
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := (exp_lt_exp.2 (by nlinarith : -(2 * η ^ 2) < 0)).trans_eq exp_zero
  have hterm : ∀ s : ℕ, 2 * (J : ℝ) * exp (-(2 * ((s + 1 : ℕ) : ℝ) * η ^ 2)) =
      2 * J * r * r ^ s := by
    intro s
    rw [mul_assoc (2 * (J : ℝ)), ← pow_succ', ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  have hsum : Summable fun s : ℕ ↦ 2 * (J : ℝ) * r * r ^ s :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hr0 hr1]
  congr 1
  have hE : 1 < exp (2 * η ^ 2) := one_lt_exp_iff.2 (by positivity)
  have hrE : r * exp (2 * η ^ 2) = 1 := by rw [← exp_add]; simp
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  have hE1 : exp (2 * η ^ 2) - 1 ≠ 0 := (sub_pos.2 hE).ne'
  field_simp
  linear_combination (J : ℝ) * hrE

/-- [INC-P005, Lemma `lem:termC`] Let `κ > 1`, `ν ∈ 𝓗_κ^α`, `a` a suboptimal arm,
`𝒦_a = 𝒦(ν_a, m⋆)` and `ε ∈ (0, 𝒦_a)`. Let `(δ, J, η)` be given by Theorem `thm:deviation`(ii)
applied to `(P, μ, ε) := (ν_a, m⋆, ε)`, and let `C = ∑_{s ≥ 1} 1{𝒦(P̂_{a,s}, m⋆ - δ) ≤ 𝒦_a - ε}` be
as in Lemma `lem:termB` for this `δ`. Then `E[C] ≤ C_a(ε) := 2J / (e^{2η²} - 1) < ∞`.
As in the paper: `E[C]` is the sum of the probabilities of the events, each bounded by the
hypothesis `hdev` on the row `a` of the array, an independent sequence of law `ν_a`
(`tsum_two_mul_exp_le`). The hypotheses `ν ∈ 𝓗_κ^α`, `Δ_a > 0`, `ε > 0`, `ε < 𝒦_a` and `δ > 0`
are not used (they are those under which `hdev` is available). -/
@[nolint unusedArguments]
theorem klucbKurt_termC.{u} {α : Type u} [Finite α] [Nontrivial α]
    [MeasurableSpace α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (_hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (_ha : 0 < Bandits.gap ν a) {ε : ℝ} (_hε : 0 < ε)
    (_hεK : ε < (LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
      (⨆ b, ∫ x, id x ∂(ν b))).toReal)
    {δ : ℝ} (_hδ : 0 < δ) {J : ℕ} {η : ℝ} (hη : 0 < η)
    (hdev : ∀ (Ω : Type u) [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure ℙ] (X : ℕ → Ω → ℝ),
        (∀ n, ProbabilityTheory.HasLaw (X n) (ν a) ℙ) → ProbabilityTheory.iIndepFun X ℙ →
        ∀ n : ℕ, 1 ≤ n →
          ℙ {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
              ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
              (⨆ b, ∫ x, id x ∂(ν b))} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2)))) :
    ∫⁻ ω, (({s : ℕ | 1 ≤ s ∧
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (ω.2 l a))
            ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b))}.encard : ℕ∞) : ENNReal)
        ∂(Bandits.ArrayModel.arrayMeasure ν) ≤
      ENNReal.ofReal (2 * J / (Real.exp (2 * η ^ 2) - 1)) := by
  set m := ⨆ b, ∫ x, id x ∂(ν b)
  set K := LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) m
  set d : ℕ → ProbSpace α ℝ → ℝ≥0∞ := fun s ω ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ)
    ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (ω.2 l a)) (m - δ)
  set E : ℕ → Set (ProbSpace α ℝ) := fun s ↦ {ω | 1 ≤ s ∧ d s ω + ENNReal.ofReal ε ≤ K}
  have hpt : ∀ ω : ProbSpace α ℝ, ((({s : ℕ | 1 ≤ s ∧ d s ω + ENNReal.ofReal ε ≤ K}.encard :
      ℕ∞)) : ℝ≥0∞) = ∑' s, (E s).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    rw [← ENNReal.tsum_set_one, _root_.tsum_subtype _ (fun _ ↦ (1 : ℝ≥0∞))]
    congr 1
  have hE : ∀ s, MeasurableSet (E s) := fun s ↦ by
    by_cases hs : 1 ≤ s
    · have hd : Measurable (d s) :=
        (measurable_dInf_empirical_range hκ hs (m - δ)).comp
          (show Measurable fun ω : ProbSpace α ℝ ↦ fun l ↦ ω.2 l a by fun_prop)
      have hEs : E s = {ω | d s ω + ENNReal.ofReal ε ≤ K} := by ext ω; simp [E, hs]
      rw [hEs]
      exact measurableSet_le (hd.add_const _) measurable_const
    · have hEs : E s = ∅ := by ext ω; simp [E, hs]
      rw [hEs]
      exact MeasurableSet.empty
  have hlaw : ∀ l, HasLaw (fun ω : ProbSpace α ℝ ↦ ω.2 l a) (ν a) (arrayMeasure ν) :=
    fun l ↦ hasLaw_snd_apply_arrayMeasure ν l a
  have hind : iIndepFun (fun l (ω : ProbSpace α ℝ) ↦ ω.2 l a) (arrayMeasure ν) :=
    (iIndepFun_snd_apply_prod_streamMeasure _ ν).precomp
      (show Function.Injective (fun l : ℕ ↦ (l, a)) from fun _ _ h ↦ (Prod.mk.inj h).1)
  have hP : ∀ s : ℕ, arrayMeasure ν (E (s + 1)) ≤
      ENNReal.ofReal (2 * J * exp (-(2 * ((s + 1 : ℕ) : ℝ) * η ^ 2))) := fun s ↦ by
    refine (measure_mono ?_).trans
      (hdev (ProbSpace α ℝ) (arrayMeasure ν) (fun l ω ↦ ω.2 l a) hlaw hind (s + 1)
        (Nat.le_add_left 1 s))
    intro ω hω
    exact hω.2
  refine (lintegral_congr hpt).trans_le ?_
  rw [lintegral_tsum fun s ↦ (measurable_const.indicator (hE s)).aemeasurable]
  simp_rw [lintegral_indicator_const (hE _) 1, one_mul]
  have hE0 : E 0 = ∅ := by ext ω; simp [E]
  rw [tsum_eq_zero_add' CompleteLattice.summable, hE0, measure_empty, zero_add,
    ← tsum_two_mul_exp_le (J := J) hη]
  exact tsum_le_tsum hP

end Incognita.P005
