/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmSemiconcave

/-! # P001, `prop:K2-relax`, Step 4: the lattice game with revealed blocks

Step 4 of the proof of [INC-P001, Proposition `prop:K2-relax`], on an abstract probability space:
a lattice path that starts at `(1, 1)`, steps to the right (event `R a b`) or upward (event
`A a b`) from each state `(a, b)` with `a + b ≤ n`, with steps measurable with respect to σ-algebras
`F a b` along which a statistic `S a b` has independent Gaussian increments of variances
`I_{a+1,b} - I_{ab}` and `I_{a,b+1} - I_{ab}`, pays at least `L_ε(d, λ)`:
`∑_{a+b ≤ n} ε (∫_{R a b} g_1(S_{ab}, I_{ab}) + ∫_{A a b} g_2(S_{ab}, I_{ab})) ≥ L_ε(d, λ)`.

The proof is the paper's backward induction on the diagonals, written for the sums over a
diagonal: the expected value `Ψ_{ab}(S_{ab})` on the visits of the diagonal `k` is at most the cost
of the steps from the diagonal `k` on (`lintegral_diag_le`). The conditional expectation of the
paper is the freezing of the independent Gaussian increment (`setLIntegral_comp_add_indep`).

## Main statements

* `Incognita.P001.setLIntegral_comp_add_indep`: freezing an independent Gaussian increment.
* `Incognita.P001.revealValue_le_cost`: the lattice path pays at least `L_ε(d, λ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

section Freeze

variable {D : Type*}

/-- **Freezing an independent Gaussian increment**: if `X` is `G`-measurable and `Z` is
independent of `G` with law `𝒩(0, v)`, then for `E ∈ G` and a continuous bounded `f ≥ 0`,
`∫_E f(X + Z) dQ = ∫_E E[f(u + √v N)]|_{u = X} dQ`. -/
lemma setLIntegral_comp_add_indep {G mD : MeasurableSpace D} {Q : Measure D}
    [IsProbabilityMeasure Q] (hG : G ≤ mD)
    {X Z : D → ℝ} (hX : Measurable[G] X) (hZ : Measurable Z)
    (hind : Indep (MeasurableSpace.comap Z inferInstance) G Q) {v : ℝ≥0}
    (hlaw : Q.map Z = gaussianReal 0 v) {E : Set D} (hE : MeasurableSet[G] E) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) {C : ℝ} (hC : ∀ y, f y ≤ C) :
    ∫⁻ x in E, ENNReal.ofReal (f (X x + Z x)) ∂Q =
      ∫⁻ x in E, ENNReal.ofReal (∫ y, f y ∂gaussianReal (X x) v) ∂Q := by
  set V : D → ℝ × ℝ := fun x ↦ (E.indicator (fun _ ↦ (1 : ℝ)) x, X x) with hV
  have hVm : Measurable[G] V :=
    (measurable_const.indicator hE).prodMk hX
  have hVm' : Measurable V := hVm.mono hG le_rfl
  have hEm : MeasurableSet E := hG _ hE
  have hindVZ : IndepFun V Z Q := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm (MeasurableSpace.comap_le_iff_le_map.2 hVm)
  have hprod : Q.map (fun x ↦ (V x, Z x)) = (Q.map V).prod (Q.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hVm'.aemeasurable hZ.aemeasurable).1 hindVZ
  set Φ : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1.1 * ENNReal.ofReal (f (p.1.2 + p.2))
    with hΦ
  have hΦm : Measurable Φ := by
    refine (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul ?_
    exact ENNReal.measurable_ofReal.comp (hf.measurable.comp
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hL : ∫⁻ x in E, ENNReal.ofReal (f (X x + Z x)) ∂Q = ∫⁻ x, Φ (V x, Z x) ∂Q := by
    rw [← lintegral_indicator hEm]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hΦ, hV, hx]
  have hR : ∫⁻ x in E, ENNReal.ofReal (∫ y, f y ∂gaussianReal (X x) v) ∂Q =
      ∫⁻ x, ∫⁻ z, Φ (V x, z) ∂(Q.map Z) ∂Q := by
    rw [← lintegral_indicator hEm]
    refine lintegral_congr fun x ↦ ?_
    have hint : ∫ y, f y ∂gaussianReal (X x) v = ∫ z, f (X x + z) ∂gaussianReal 0 v := by
      rw [integral_gaussianReal_eq_add hf]
      simp_rw [add_comm]
    have hlin : ∫⁻ z, ENNReal.ofReal (f (X x + z)) ∂gaussianReal 0 v =
        ENNReal.ofReal (∫ z, f (X x + z) ∂gaussianReal 0 v) := by
      rw [ofReal_integral_eq_lintegral_ofReal]
      · exact Integrable.of_bound
          (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable C
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
            exact hC _)
      · exact ae_of_all _ fun z ↦ hf0 _
    by_cases hx : x ∈ E
    · simp [hΦ, hV, hx, hlaw, hint, hlin]
    · simp [hΦ, hV, hx]
  rw [hL, hR, ← lintegral_map hΦm (hVm'.prodMk hZ), hprod,
    lintegral_prod _ hΦm.aemeasurable, lintegral_map hΦm.lintegral_prod_right' hVm']

end Freeze

section Recursion

variable {d lam : ℝ} {n : ℕ}

/-- Below the last diagonal, `Ψ_{ab}` is the minimum of the two options of Definition `def:K2-W`,
written with the next functions `Ψ_{a+1,b}` and `Ψ_{a,b+1}`. -/
lemma revealRec_eq_min {a b : ℕ} (hab : a + b ≤ n) (u : ℝ) :
    revealRec d lam n a b u =
      min ((1 / n : ℝ) * costRate1 d u (latticeClock lam n a b) +
          ∫ y, revealRec d lam n (a + 1) b y ∂gaussianReal u
            (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal)
        ((1 / n : ℝ) * costRate2 d u (latticeClock lam n a b) +
          ∫ y, revealRec d lam n a (b + 1) y ∂gaussianReal u
            (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal) := by
  have h1 : n + 1 - (a + b) = (n - (a + b)) + 1 := by omega
  have h2 : n + 1 - (a + 1 + b) = n - (a + b) := by omega
  have h3 : n + 1 - (a + (b + 1)) = n - (a + b) := by omega
  simp only [revealRec, h1, h2, h3, revealAux]

lemma revealRec_nonneg (hd : 0 ≤ d) (a b : ℕ) (u : ℝ) : 0 ≤ revealRec d lam n a b u :=
  revealAux_nonneg hd lam n _ a b u

lemma continuous_revealRec (hd : 0 ≤ d) (hlam : 0 < lam) (a b : ℕ) :
    Continuous (revealRec d lam n a b) :=
  continuous_revealAux hd hlam n _ a b

lemma exists_revealRec_le (hd : 0 ≤ d) (hlam : 0 < lam) (a b : ℕ) :
    ∃ C, ∀ u, revealRec d lam n a b u ≤ C :=
  ⟨_, fun u ↦ (le_abs_self _).trans (abs_revealAux_le hd hlam n _ a b u)⟩

end Recursion

section Lattice

variable {D : Type*} {mD : MeasurableSpace D} {Q : Measure D} {d lam : ℝ} {n : ℕ}
  {F : ℕ → ℕ → MeasurableSpace D} {S : ℕ → ℕ → D → ℝ} {R A : ℕ → ℕ → Set D}

/-- **One state of the backward induction**: on the visits of `(a, b)`, `a + b ≤ n`, the value
`Ψ_{ab}(S_{ab})` is at most the cost of the step from `(a, b)` plus the value at the next state, by
the recursion and the freezing of the Gaussian increment (`setLIntegral_comp_add_indep`). -/
lemma setLIntegral_revealRec_le [IsProbabilityMeasure Q] (hd : 0 < d) (hlam : 0 < lam)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    {a b : ℕ} (hab : a + b ≤ n)
    (hind1 : Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x) inferInstance)
      (F a b) Q)
    (hlaw1 : Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal)
    (hind2 : Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x) inferInstance)
      (F a b) Q)
    (hlaw2 : Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal)
    {V : Set D} (hV : V ⊆ R a b ∪ A a b) :
    ∫⁻ x in V, ENNReal.ofReal (revealRec d lam n a b (S a b x)) ∂Q ≤
      ENNReal.ofReal (1 / n) *
          (∫⁻ x in R a b, ENNReal.ofReal (costRate1 d (S a b x) (latticeClock lam n a b)) ∂Q +
            ∫⁻ x in A a b, ENNReal.ofReal (costRate2 d (S a b x) (latticeClock lam n a b)) ∂Q) +
        (∫⁻ x in R a b, ENNReal.ofReal (revealRec d lam n (a + 1) b (S (a + 1) b x)) ∂Q +
          ∫⁻ x in A a b, ENNReal.ofReal (revealRec d lam n a (b + 1) (S a (b + 1) x)) ∂Q) := by
  have hSm : ∀ a b, Measurable (S a b) := fun a b ↦ (hS a b).mono (hF a b) le_rfl
  set I := latticeClock lam n a b
  set W := revealRec d lam n a b
  set E1 : ℝ → ℝ := fun u ↦ ∫ y, revealRec d lam n (a + 1) b y ∂gaussianReal u
    (latticeClock lam n (a + 1) b - I).toNNReal
  set E2 : ℝ → ℝ := fun u ↦ ∫ y, revealRec d lam n a (b + 1) y ∂gaussianReal u
    (latticeClock lam n a (b + 1) - I).toNNReal
  have hE1 : ∀ u, 0 ≤ E1 u := fun u ↦ integral_nonneg fun y ↦ revealRec_nonneg hd.le _ _ y
  have hE2 : ∀ u, 0 ≤ E2 u := fun u ↦ integral_nonneg fun y ↦ revealRec_nonneg hd.le _ _ y
  have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
  -- the two options
  have hW1 : ∀ u, ENNReal.ofReal (W u) ≤
      ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate1 d u I) + ENNReal.ofReal (E1 u) := by
    intro u
    rw [← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_add
      (mul_nonneg hn0 (costRate1_nonneg hd.le _ _)) (hE1 u)]
    exact ENNReal.ofReal_le_ofReal ((revealRec_eq_min hab u).le.trans (min_le_left _ _))
  have hW2 : ∀ u, ENNReal.ofReal (W u) ≤
      ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate2 d u I) + ENNReal.ofReal (E2 u) := by
    intro u
    rw [← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_add
      (mul_nonneg hn0 (costRate2_nonneg hd.le _ _)) (hE2 u)]
    exact ENNReal.ofReal_le_ofReal ((revealRec_eq_min hab u).le.trans (min_le_right _ _))
  -- the freezing of the increments
  obtain ⟨C1, hC1⟩ := exists_revealRec_le (n := n) hd.le hlam (a + 1) b
  obtain ⟨C2, hC2⟩ := exists_revealRec_le (n := n) hd.le hlam a (b + 1)
  have hfr1 : ∫⁻ x in R a b, ENNReal.ofReal (E1 (S a b x)) ∂Q =
      ∫⁻ x in R a b, ENNReal.ofReal (revealRec d lam n (a + 1) b (S (a + 1) b x)) ∂Q := by
    have := setLIntegral_comp_add_indep (hF a b) (hS a b)
      ((hSm (a + 1) b).sub (hSm a b)) hind1 hlaw1 (hRm a b) (continuous_revealRec hd.le hlam _ _)
      (revealRec_nonneg hd.le _ _) hC1
    simp only [Pi.sub_apply, add_sub_cancel] at this
    exact this.symm
  have hfr2 : ∫⁻ x in A a b, ENNReal.ofReal (E2 (S a b x)) ∂Q =
      ∫⁻ x in A a b, ENNReal.ofReal (revealRec d lam n a (b + 1) (S a (b + 1) x)) ∂Q := by
    have := setLIntegral_comp_add_indep (hF a b) (hS a b)
      ((hSm a (b + 1)).sub (hSm a b)) hind2 hlaw2 (hAm a b) (continuous_revealRec hd.le hlam _ _)
      (revealRec_nonneg hd.le _ _) hC2
    simp only [Pi.sub_apply, add_sub_cancel] at this
    exact this.symm
  have hc1 : Measurable fun x ↦ ENNReal.ofReal (costRate1 d (S a b x) I) :=
    ENNReal.measurable_ofReal.comp ((continuous_costRate1 d I).measurable.comp (hSm a b))
  have hc2 : Measurable fun x ↦ ENNReal.ofReal (costRate2 d (S a b x) I) :=
    ENNReal.measurable_ofReal.comp ((continuous_costRate2 d I).measurable.comp (hSm a b))
  have hm1 := hc1.const_mul (ENNReal.ofReal (1 / n))
  have hm2 := hc2.const_mul (ENNReal.ofReal (1 / n))
  calc ∫⁻ x in V, ENNReal.ofReal (W (S a b x)) ∂Q
      ≤ ∫⁻ x in R a b ∪ A a b, ENNReal.ofReal (W (S a b x)) ∂Q := lintegral_mono_set hV
    _ ≤ ∫⁻ x in R a b, ENNReal.ofReal (W (S a b x)) ∂Q +
          ∫⁻ x in A a b, ENNReal.ofReal (W (S a b x)) ∂Q := lintegral_union_le _ _ _
    _ ≤ ∫⁻ x in R a b, (ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate1 d (S a b x) I) +
            ENNReal.ofReal (E1 (S a b x))) ∂Q +
          ∫⁻ x in A a b, (ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate2 d (S a b x) I) +
            ENNReal.ofReal (E2 (S a b x))) ∂Q :=
        add_le_add (lintegral_mono fun x ↦ hW1 _) (lintegral_mono fun x ↦ hW2 _)
    _ = _ := by
        rw [lintegral_add_left hm1, lintegral_add_left hm2, hfr1, hfr2, lintegral_const_mul _ hc1,
          lintegral_const_mul _ hc2, mul_add]
        ring

/-- **The diagonal shift**: the values at the states reached by the steps from the diagonal `k`
are at most the values on the visits of the diagonal `k + 1`, the visits of `(a', b')` being the
disjoint union of the right steps from `(a' - 1, b')` and of the up steps from `(a', b' - 1)`. -/
lemma sum_setLIntegral_next_le (hF : ∀ a b, F a b ≤ mD)
    (hAm : ∀ a b, MeasurableSet[F a b] (A a b)) (hR0 : ∀ b, R 0 b = ∅) (hAa0 : ∀ a, A a 0 = ∅)
    (hdisj : ∀ a b, Disjoint (R a (b + 1)) (A (a + 1) b)) (f : ℕ → ℕ → D → ℝ≥0∞) (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), (∫⁻ x in R a (k - a), f (a + 1) (k - a) x ∂Q +
        ∫⁻ x in A a (k - a), f a (k - a + 1) x ∂Q) ≤
      ∑ a ∈ Finset.range (k + 2), ∫⁻ x in {x | (a = 1 ∧ k + 1 - a = 1) ∨
        x ∈ R (a - 1) (k + 1 - a) ∨ x ∈ A a (k + 1 - a - 1)}, f a (k + 1 - a) x ∂Q := by
  rw [Finset.sum_add_distrib]
  have hρ : ∑ a ∈ Finset.range (k + 1), ∫⁻ x in R a (k - a), f (a + 1) (k - a) x ∂Q =
      ∑ a ∈ Finset.range (k + 2), ∫⁻ x in R (a - 1) (k + 1 - a), f a (k + 1 - a) x ∂Q := by
    rw [Finset.sum_range_succ' _ (k + 1)]
    simp only [zero_tsub, hR0, Measure.restrict_empty, lintegral_zero_measure, add_zero,
      add_tsub_cancel_right, Nat.add_sub_add_right]
  have hα : ∑ a ∈ Finset.range (k + 1), ∫⁻ x in A a (k - a), f a (k - a + 1) x ∂Q =
      ∑ a ∈ Finset.range (k + 2), ∫⁻ x in A a (k - a), f a (k + 1 - a) x ∂Q := by
    rw [Finset.sum_range_succ _ (k + 1)]
    simp only [show k - (k + 1) = 0 by omega, hAa0, Measure.restrict_empty,
      lintegral_zero_measure, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [show k - a + 1 = k + 1 - a by have := Finset.mem_range.1 ha; omega]
  rw [hρ, hα, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hdis : Disjoint (R (a - 1) (k + 1 - a)) (A a (k - a)) := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · simp [h0, hR0]
    rcases Nat.eq_zero_or_pos (k - a) with h0 | hpos'
    · simp [h0, hAa0]
    have := hdisj (a - 1) (k - a)
    rwa [show k - a + 1 = k + 1 - a by omega, show a - 1 + 1 = a by omega] at this
  rw [← lintegral_union (hF _ _ _ (hAm a (k - a))) hdis]
  refine lintegral_mono_set fun x hx ↦ ?_
  rcases hx with hx | hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (by rwa [show k + 1 - a - 1 = k - a by omega]))

/-- **The lattice path pays at least `L_ε(d, λ)`** [INC-P001, Proposition `prop:K2-relax`, Step 4]:
a lattice path from `(1, 1)` whose right steps `R a b` and up steps `A a b` from `(a, b)` are
`F a b`-measurable, along σ-algebras for which the statistic `S` has independent Gaussian
increments with the variances of the information clock, pays
`∑_{a+b ≤ n} ε (∫_{R a b} g_1(S_{ab}, I_{ab}) + ∫_{A a b} g_2(S_{ab}, I_{ab})) ≥ L_ε(d, λ)`.
The states with `a = 0` or `b = 0` carry no step; `hcover` says that a visited state `(a, b)` with
`a + b ≤ n` is left by a step, and `hdisj` that a state is reached from one side only. -/
theorem revealValue_le_cost [IsProbabilityMeasure Q] (hd : 0 < d) (hlam : 0 < lam) (hn : 2 ≤ n)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    (hind1 : ∀ a b, Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw1 : ∀ a b, Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal)
    (hind2 : ∀ a b, Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw2 : ∀ a b, Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal)
    (hlaw : Q.map (S 1 1) = gaussianReal 0 (latticeClock lam n 1 1).toNNReal)
    (hR0 : ∀ b, R 0 b = ∅) (hRb0 : ∀ a, R a 0 = ∅) (hA0 : ∀ b, A 0 b = ∅)
    (hAa0 : ∀ a, A a 0 = ∅) (hdisj : ∀ a b, Disjoint (R a (b + 1)) (A (a + 1) b))
    (hcover : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ n → ∀ x,
      ((a = 1 ∧ b = 1) ∨ x ∈ R (a - 1) b ∨ x ∈ A a (b - 1)) → x ∈ R a b ∨ x ∈ A a b) :
    ENNReal.ofReal (revealValue d lam n) ≤
      ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1), ENNReal.ofReal (1 / n) *
        (∫⁻ x in R a (j - a),
            ENNReal.ofReal (costRate1 d (S a (j - a) x) (latticeClock lam n a (j - a))) ∂Q +
          ∫⁻ x in A a (j - a),
            ENNReal.ofReal (costRate2 d (S a (j - a) x) (latticeClock lam n a (j - a))) ∂Q) := by
  set f : ℕ → ℕ → D → ℝ≥0∞ := fun a b x ↦ ENNReal.ofReal (revealRec d lam n a b (S a b x))
    with hf
  set cost : ℕ → ℕ → ℝ≥0∞ := fun a b ↦ ENNReal.ofReal (1 / n) *
    (∫⁻ x in R a b, ENNReal.ofReal (costRate1 d (S a b x) (latticeClock lam n a b)) ∂Q +
      ∫⁻ x in A a b, ENNReal.ofReal (costRate2 d (S a b x) (latticeClock lam n a b)) ∂Q)
    with hcost
  set LHS : ℕ → ℝ≥0∞ := fun k ↦ ∑ a ∈ Finset.range (k + 1), ∫⁻ x in {x | (a = 1 ∧ k - a = 1) ∨
    x ∈ R (a - 1) (k - a) ∨ x ∈ A a (k - a - 1)}, f a (k - a) x ∂Q with hLHS
  set RHS : ℕ → ℝ≥0∞ := fun k ↦ ∑ j ∈ Finset.Ico k (n + 1), ∑ a ∈ Finset.range (j + 1),
    cost a (j - a) with hRHS
  have claim : ∀ r, r < n → LHS (n + 1 - r) ≤ RHS (n + 1 - r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine (le_of_eq (Finset.sum_eq_zero fun a ha ↦ ?_)).trans bot_le
      have hab : a + (n + 1 - a) = n + 1 := by have := Finset.mem_range.1 ha; omega
      simp only [Nat.sub_zero, hf, revealRec_of_add_eq d lam hab, Pi.zero_apply,
        ENNReal.ofReal_zero, lintegral_zero]
    | succ r ih =>
      intro hr
      have e : n + 1 - (r + 1) + 1 = n + 1 - r := by omega
      set k := n + 1 - (r + 1) with hk
      have hk2 : 2 ≤ k := by omega
      have hkn : k ≤ n := by omega
      have ih' := ih (by omega)
      rw [← e] at ih'
      have hstep : LHS k ≤ ∑ a ∈ Finset.range (k + 1), (cost a (k - a) +
          (∫⁻ x in R a (k - a), f (a + 1) (k - a) x ∂Q +
            ∫⁻ x in A a (k - a), f a (k - a + 1) x ∂Q)) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        by_cases hedge : a = 0 ∨ k - a = 0
        · have hempty : {x | (a = 1 ∧ k - a = 1) ∨ x ∈ R (a - 1) (k - a) ∨
              x ∈ A a (k - a - 1)} = (∅ : Set D) := by
            rcases hedge with h0 | h0
            · ext x; simp [h0, hR0, hA0]
            · ext x
              have : a ≠ 1 ∨ k - a ≠ 1 := Or.inr (by omega)
              simp [h0, hRb0, hAa0]
          rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
          exact bot_le
        push Not at hedge
        exact setLIntegral_revealRec_le hd hlam hF hS hRm hAm (by omega) (hind1 a (k - a))
          (hlaw1 a (k - a)) (hind2 a (k - a)) (hlaw2 a (k - a))
          fun x hx ↦ hcover a (k - a) (by omega) (by omega) (by omega) x hx
      calc LHS k ≤ _ := hstep
        _ = ∑ a ∈ Finset.range (k + 1), cost a (k - a) +
            ∑ a ∈ Finset.range (k + 1), (∫⁻ x in R a (k - a), f (a + 1) (k - a) x ∂Q +
              ∫⁻ x in A a (k - a), f a (k - a + 1) x ∂Q) := Finset.sum_add_distrib
        _ ≤ ∑ a ∈ Finset.range (k + 1), cost a (k - a) + LHS (k + 1) := by
            gcongr
            exact sum_setLIntegral_next_le hF hAm hR0 hAa0 hdisj f k
        _ ≤ ∑ a ∈ Finset.range (k + 1), cost a (k - a) + RHS (k + 1) := by gcongr
        _ = RHS k := (Finset.sum_eq_sum_Ico_succ_bot (show k < n + 1 by omega)
              (fun j ↦ ∑ a ∈ Finset.range (j + 1), cost a (j - a))).symm
  have h2 := claim (n - 1) (by omega)
  rw [show n + 1 - (n - 1) = 2 by omega] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [hLHS]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  simp only [hR0, hA0, hRb0, hAa0, Set.mem_empty_iff_false, or_false, and_false, Set.ofPred_false,
    Measure.restrict_empty, lintegral_zero_measure, zero_add,
    show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl, true_and, Set.ofPred_true,
    Measure.restrict_univ, add_zero, tsub_zero, OfNat.ofNat_ne_one, false_and]
  have hW := continuous_revealRec (n := n) hd.le hlam 1 1
  obtain ⟨C, hC⟩ := exists_revealRec_le (n := n) hd.le hlam 1 1
  have hSm : Measurable (S 1 1) := (hS 1 1).mono (hF 1 1) le_rfl
  have hmap := lintegral_map (μ := Q) (f := fun y ↦ ENNReal.ofReal (revealRec d lam n 1 1 y))
    (ENNReal.measurable_ofReal.comp hW.measurable) hSm
  rw [hlaw] at hmap
  rw [show ∫⁻ x, f 1 1 x ∂Q = _ from hmap.symm, revealValue, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_bound hW.aestronglyMeasurable C (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (revealRec_nonneg hd.le _ _ _)]
      exact hC _)
  · exact ae_of_all _ fun z ↦ revealRec_nonneg hd.le _ _ _

end Lattice

end Incognita.P001
