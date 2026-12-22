/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmRelaxLattice
public import Incognita.StochasticBandits.TwoArmPolicies

/-! # P001, `lem:K2-dp`, Step 3: the backward induction of the Bayes recursion

Step 3 of the proof of [INC-P001, Lemma `lem:K2-dp`], on an abstract probability space, as Step 4
of `prop:K2-relax` (`revealValue_le_cost`) but for the Bayes recursion `R_{ij}` of
Definition `def:K2-rec` (the flat prior `λ = 0`, recursion stopped on the diagonal `i + j = n`), and
with the equality case. A lattice path that starts at `(1, 1)` and, from each state `(a, b)` with
`a + b < n`, steps to the right (event `R a b`, a block on arm `1`) or upward (event `A a b`, a
block on arm `2`), with steps measurable with respect to σ-algebras `F a b` along which a statistic
`S a b` has independent Gaussian increments of variances `I_{a+1,b} - I_{ab}` and
`I_{a,b+1} - I_{ab}` (`I = Ī`, the clock of `λ = 0`), pays
`∑_{2 ≤ a+b < n} ε (∫_{R a b} g_1(S_{ab}, I_{ab}) + ∫_{A a b} g_2(S_{ab}, I_{ab}))
≥ E[R_{11}(S_{11})]`, with equality when each step is the minimizing option of the recursion.

The proof is the paper's backward induction, on the sums over a diagonal: the expected value
`R_{ab}(S_{ab})` on the visits of `(a, b)` is at most the expected value of the option chosen there
(with equality for the minimizing option), and the latter is the cost of the step plus the value at
the next state, by the freezing of the Gaussian increment (`setLIntegral_comp_add_indep`).

## Main statements

* `Incognita.P001.continuous_bayesRec`, `Incognita.P001.bayesRec_le`: the recursion is continuous
  and bounded (as `lem:K2-semi` and `lem:K2-upper` for `λ > 0`).
* `Incognita.P001.bayesRec_le_cost`: the lattice path pays at least `E[R_{11}(S_{11})]`.
* `Incognita.P001.bayesRec_eq_cost`: with equality when its steps follow the Bayes decisions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

/-! ### The recursion with the flat prior -/

section Recursion

/-- The clock `Ī` of the flat prior is nondecreasing along a block on arm `1`. -/
lemma latticeClock_zero_le_succ_left (n a b : ℕ) :
    latticeClock 0 n a b ≤ latticeClock 0 n (a + 1) b := by
  simp only [latticeClock, infoClock_zero]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  have hab' : (0 : ℝ) < a + b := by exact_mod_cast hab
  have e : ∀ x y : ℝ, 0 < x + y → x / n * (y / n) / (x / n + y / n) = x * y / ((x + y) * n) := by
    intro x y hxy
    field_simp
  push_cast
  rw [e _ _ hab', e _ _ (by linarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith [mul_nonneg (mul_nonneg hb hb) hn'.le]

/-- The clock `Ī` of the flat prior is nondecreasing along a block on arm `2`. -/
lemma latticeClock_zero_le_succ_right (n a b : ℕ) :
    latticeClock 0 n a b ≤ latticeClock 0 n a (b + 1) := by
  have h := latticeClock_zero_le_succ_left n b a
  simp only [latticeClock] at h ⊢
  rwa [infoClock_comm, infoClock_comm 0 (a / n)]

/-- Always choosing the same arm, for the flat prior (`revealAux_le` for `λ = 0`): with `r`
diagonals left, the recursion is at most `(r/n) g_l(u, Ī_{ab})` for each arm `l`. -/
lemma revealAux_zero_le {d : ℝ} (hd : 0 ≤ d) (n r a b : ℕ) (u : ℝ) :
    revealAux d 0 n r a b u ≤ r / n * costRate1 d u (latticeClock 0 n a b) ∧
      revealAux d 0 n r a b u ≤ r / n * costRate2 d u (latticeClock 0 n a b) := by
  induction r generalizing a b u with
  | zero => simp [revealAux]
  | succ r ih =>
    simp only [revealAux]
    constructor
    · refine (min_le_left _ _).trans ?_
      have hI := latticeClock_zero_le_succ_left n a b
      have hint : Integrable (fun y ↦ r / n * costRate1 d y (latticeClock 0 n (a + 1) b))
          (gaussianReal u (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal) := by
        refine Integrable.const_mul ?_ _
        have := (integrable_exp_mul_gaussianReal (μ := u)
          (v := (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
            (-2 * d)).const_mul (d * exp (-2 * d ^ 2 * latticeClock 0 n (a + 1) b))
        refine this.congr (ae_of_all _ fun y ↦ ?_)
        simp only [costRate1, mul_assoc, ← exp_add]; ring_nf
      have := integral_mono_of_nonneg (ae_of_all _ fun y ↦ revealAux_nonneg hd 0 n r _ _ y) hint
        (ae_of_all _ fun y ↦ (ih (a + 1) b y).1)
      rw [integral_const_mul, integral_costRate1_gaussianReal d u hI] at this
      push_cast
      calc 1 / (n : ℝ) * costRate1 d u (latticeClock 0 n a b) +
            ∫ y, revealAux d 0 n r (a + 1) b y ∂gaussianReal u
              (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal
          ≤ 1 / n * costRate1 d u (latticeClock 0 n a b) +
            r / n * costRate1 d u (latticeClock 0 n a b) := by linarith
        _ = (r + 1) / n * costRate1 d u (latticeClock 0 n a b) := by ring
    · refine (min_le_right _ _).trans ?_
      have hI := latticeClock_zero_le_succ_right n a b
      have hint : Integrable (fun y ↦ r / n * costRate2 d y (latticeClock 0 n a (b + 1)))
          (gaussianReal u (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal) := by
        refine Integrable.const_mul ?_ _
        have := (integrable_exp_mul_gaussianReal (μ := u)
          (v := (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal) (2 * d)).const_mul
            (d * exp (-2 * d ^ 2 * latticeClock 0 n a (b + 1)))
        refine this.congr (ae_of_all _ fun y ↦ ?_)
        simp only [costRate2, mul_assoc, ← exp_add]; ring_nf
      have := integral_mono_of_nonneg (ae_of_all _ fun y ↦ revealAux_nonneg hd 0 n r _ _ y) hint
        (ae_of_all _ fun y ↦ (ih a (b + 1) y).2)
      rw [integral_const_mul, integral_costRate2_gaussianReal d u hI] at this
      push_cast
      calc 1 / (n : ℝ) * costRate2 d u (latticeClock 0 n a b) +
            ∫ y, revealAux d 0 n r a (b + 1) y ∂gaussianReal u
              (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal
          ≤ 1 / n * costRate2 d u (latticeClock 0 n a b) +
            r / n * costRate2 d u (latticeClock 0 n a b) := by linarith
        _ = (r + 1) / n * costRate2 d u (latticeClock 0 n a b) := by ring

/-- The recursion of the flat prior is bounded: `0 ≤ revealAux ≤ (r/n) d`, since
`min_l g_l(u, I) = d e^{-2d|u| - 2d²I} ≤ d` for `I ≥ 0`. -/
lemma revealAux_zero_le_const {d : ℝ} (hd : 0 ≤ d) (n r a b : ℕ) (u : ℝ) :
    revealAux d 0 n r a b u ≤ r / n * d := by
  have h := revealAux_zero_le hd n r a b u
  have hm := le_min h.1 h.2
  rw [← mul_min_of_nonneg _ _ (by positivity), min_costRate_eq hd] at hm
  have hI : 0 ≤ latticeClock 0 n a b := by
    simp only [latticeClock, infoClock_zero]
    positivity
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_of_le_one_right hd (exp_le_one_iff.2 ?_)
  nlinarith [mul_nonneg hd (abs_nonneg u), mul_nonneg (sq_nonneg d) hI]

/-- The recursion of the flat prior is continuous (`continuous_revealAux` for `λ = 0`). -/
lemma continuous_revealAux_zero {d : ℝ} (hd : 0 ≤ d) (n r a b : ℕ) :
    Continuous (revealAux d 0 n r a b) := by
  have hC : ∀ r a b x, |revealAux d 0 n r a b x| ≤ r / n * d := fun r a b x ↦ by
    rw [abs_of_nonneg (revealAux_nonneg hd 0 n r a b x)]
    exact revealAux_zero_le_const hd n r a b x
  induction r generalizing a b with
  | zero => exact continuous_const
  | succ r ih =>
    exact ((continuous_const.mul (continuous_costRate1 d _)).add
        (continuous_integral_gaussianReal (ih (a + 1) b) (hC r (a + 1) b) _)).min
      ((continuous_const.mul (continuous_costRate2 d _)).add
        (continuous_integral_gaussianReal (ih a (b + 1)) (hC r a (b + 1)) _))

lemma bayesRec_nonneg {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) (u : ℝ) : 0 ≤ bayesRec d n i j u :=
  revealAux_nonneg hd 0 n _ i j u

lemma bayesRec_le {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) (u : ℝ) : bayesRec d n i j u ≤ d :=
  (revealAux_zero_le_const hd n _ i j u).trans
    (mul_le_of_le_one_left hd (div_le_one_of_le₀ (by norm_cast; omega) (Nat.cast_nonneg n)))

/-- The Bayes recursion `R_{ij}` is continuous. -/
lemma continuous_bayesRec {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) : Continuous (bayesRec d n i j) :=
  continuous_revealAux_zero hd n _ i j

lemma continuous_bayesStep1 {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) : Continuous (bayesStep1 d n i j) :=
  (continuous_const.mul (continuous_costRate1 d _)).add
    (continuous_integral_gaussianReal (C := d) (continuous_bayesRec hd n (i + 1) j)
      (fun x ↦ by rw [abs_of_nonneg (bayesRec_nonneg hd _ _ _ _)]; exact bayesRec_le hd _ _ _ _) _)

lemma continuous_bayesStep2 {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) : Continuous (bayesStep2 d n i j) :=
  (continuous_const.mul (continuous_costRate2 d _)).add
    (continuous_integral_gaussianReal (C := d) (continuous_bayesRec hd n i (j + 1))
      (fun x ↦ by rw [abs_of_nonneg (bayesRec_nonneg hd _ _ _ _)]; exact bayesRec_le hd _ _ _ _) _)

lemma bayesStep1_nonneg {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) (u : ℝ) : 0 ≤ bayesStep1 d n i j u :=
  add_nonneg (mul_nonneg (by positivity) (costRate1_nonneg hd _ _))
    (integral_nonneg fun _ ↦ bayesRec_nonneg hd _ _ _ _)

lemma bayesStep2_nonneg {d : ℝ} (hd : 0 ≤ d) (n i j : ℕ) (u : ℝ) : 0 ≤ bayesStep2 d n i j u :=
  add_nonneg (mul_nonneg (by positivity) (costRate2_nonneg hd _ _))
    (integral_nonneg fun _ ↦ bayesRec_nonneg hd _ _ _ _)

end Recursion

/-! ### Two telescoping sums -/

/-- If `L_k ≤ C_k + L_{k+1}` for `j ≤ k < n` and `L_n = 0`, then `L_j ≤ ∑_{j ≤ k < n} C_k`. -/
lemma le_sum_Ico_of_le_add {L C : ℕ → ℝ≥0∞} {j n : ℕ} (hj : j ≤ n) (hL : L n = 0)
    (hstep : ∀ k, j ≤ k → k < n → L k ≤ C k + L (k + 1)) :
    L j ≤ ∑ k ∈ Finset.Ico j n, C k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r generalizing j with
  | zero => simpa using hL
  | succ r ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have e : j + 1 + r = j + (r + 1) := by omega
    have := ih (j := j + 1) (by omega) (by rwa [e]) fun k hk hk' ↦ hstep k (by omega) (by omega)
    rw [e] at this
    exact (hstep j le_rfl (by omega)).trans (add_le_add le_rfl this)

/-- If `L_k = C_k + L_{k+1}` for `j ≤ k < n` and `L_n = 0`, then `L_j = ∑_{j ≤ k < n} C_k`. -/
lemma eq_sum_Ico_of_eq_add {L C : ℕ → ℝ≥0∞} {j n : ℕ} (hj : j ≤ n) (hL : L n = 0)
    (hstep : ∀ k, j ≤ k → k < n → L k = C k + L (k + 1)) :
    L j = ∑ k ∈ Finset.Ico j n, C k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r generalizing j with
  | zero => simpa using hL
  | succ r ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have e : j + 1 + r = j + (r + 1) := by omega
    have := ih (j := j + 1) (by omega) (by rwa [e]) fun k hk hk' ↦ hstep k (by omega) (by omega)
    rw [e] at this
    rw [hstep j le_rfl (by omega), this]

/-! ### One state of the backward induction -/

section Lattice

variable {D : Type*} {mD : MeasurableSpace D} {Q : Measure D} {d : ℝ} {n : ℕ}
  {F : ℕ → ℕ → MeasurableSpace D} {S : ℕ → ℕ → D → ℝ} {V R A : ℕ → ℕ → Set D}

/-- **The option chosen at `(a, b)`**: the expected value of the first option of the recursion on
the right steps `R a b`, plus that of the second option on the up steps `A a b`, is the cost of the
step plus the value at the next state; the conditional expectation of the paper is the freezing of
the independent Gaussian increment (`setLIntegral_comp_add_indep`). -/
lemma setLIntegral_bayesStep_eq [IsProbabilityMeasure Q] (hd : 0 ≤ d)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    {a b : ℕ}
    (hind1 : Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x) inferInstance)
      (F a b) Q)
    (hlaw1 : Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
    (hind2 : Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x) inferInstance)
      (F a b) Q)
    (hlaw2 : Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal) :
    ∫⁻ x in R a b, ENNReal.ofReal (bayesStep1 d n a b (S a b x)) ∂Q +
        ∫⁻ x in A a b, ENNReal.ofReal (bayesStep2 d n a b (S a b x)) ∂Q =
      ENNReal.ofReal (1 / n) *
          (∫⁻ x in R a b, ENNReal.ofReal (costRate1 d (S a b x) (latticeClock 0 n a b)) ∂Q +
            ∫⁻ x in A a b, ENNReal.ofReal (costRate2 d (S a b x) (latticeClock 0 n a b)) ∂Q) +
        (∫⁻ x in R a b, ENNReal.ofReal (bayesRec d n (a + 1) b (S (a + 1) b x)) ∂Q +
          ∫⁻ x in A a b, ENNReal.ofReal (bayesRec d n a (b + 1) (S a (b + 1) x)) ∂Q) := by
  have hSm : ∀ a b, Measurable (S a b) := fun a b ↦ (hS a b).mono (hF a b) le_rfl
  have hn0 : (0 : ℝ) ≤ 1 / n := by positivity
  set I := latticeClock 0 n a b
  have hfr1 := setLIntegral_comp_add_indep (hF a b) (hS a b)
    ((hSm (a + 1) b).sub (hSm a b)) hind1 hlaw1 (hRm a b) (continuous_bayesRec hd n (a + 1) b)
    (bayesRec_nonneg hd _ _ _) (bayesRec_le hd n (a + 1) b)
  have hfr2 := setLIntegral_comp_add_indep (hF a b) (hS a b)
    ((hSm a (b + 1)).sub (hSm a b)) hind2 hlaw2 (hAm a b) (continuous_bayesRec hd n a (b + 1))
    (bayesRec_nonneg hd _ _ _) (bayesRec_le hd n a (b + 1))
  simp only [Pi.sub_apply, add_sub_cancel] at hfr1 hfr2
  have hc1 : Measurable fun x ↦ ENNReal.ofReal (costRate1 d (S a b x) I) :=
    ENNReal.measurable_ofReal.comp ((continuous_costRate1 d I).measurable.comp (hSm a b))
  have hc2 : Measurable fun x ↦ ENNReal.ofReal (costRate2 d (S a b x) I) :=
    ENNReal.measurable_ofReal.comp ((continuous_costRate2 d I).measurable.comp (hSm a b))
  have e1 : ∀ x, ENNReal.ofReal (bayesStep1 d n a b (S a b x)) =
      ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate1 d (S a b x) I) +
        ENNReal.ofReal (∫ y, bayesRec d n (a + 1) b y ∂gaussianReal (S a b x)
          (latticeClock 0 n (a + 1) b - I).toNNReal) := fun x ↦ by
    rw [bayesStep1, ← ENNReal.ofReal_mul hn0, ENNReal.ofReal_add
      (mul_nonneg hn0 (costRate1_nonneg hd _ _))
      (integral_nonneg fun _ ↦ bayesRec_nonneg hd _ _ _ _)]
  have e2 : ∀ x, ENNReal.ofReal (bayesStep2 d n a b (S a b x)) =
      ENNReal.ofReal (1 / n) * ENNReal.ofReal (costRate2 d (S a b x) I) +
        ENNReal.ofReal (∫ y, bayesRec d n a (b + 1) y ∂gaussianReal (S a b x)
          (latticeClock 0 n a (b + 1) - I).toNNReal) := fun x ↦ by
    rw [bayesStep2, ← ENNReal.ofReal_mul hn0, ENNReal.ofReal_add
      (mul_nonneg hn0 (costRate2_nonneg hd _ _))
      (integral_nonneg fun _ ↦ bayesRec_nonneg hd _ _ _ _)]
  simp_rw [e1, e2]
  rw [lintegral_add_left (hc1.const_mul _), lintegral_add_left (hc2.const_mul _), ← hfr1, ← hfr2,
    lintegral_const_mul _ hc1, lintegral_const_mul _ hc2, mul_add]
  ring

/-- **One state, any decision**: on visits `V ⊆ R a b ∪ A a b` of `(a, b)`, the value `R_{ab}`
is at most the value of the option chosen, since it is their minimum (`bayesRec_eq_min`). -/
lemma setLIntegral_bayesRec_le {a b : ℕ} (hab : a + b < n)
    {V : Set D} (hV : V ⊆ R a b ∪ A a b) :
    ∫⁻ x in V, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q ≤
      ∫⁻ x in R a b, ENNReal.ofReal (bayesStep1 d n a b (S a b x)) ∂Q +
        ∫⁻ x in A a b, ENNReal.ofReal (bayesStep2 d n a b (S a b x)) ∂Q := by
  calc ∫⁻ x in V, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q
      ≤ ∫⁻ x in R a b ∪ A a b, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q :=
        lintegral_mono_set hV
    _ ≤ ∫⁻ x in R a b, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q +
          ∫⁻ x in A a b, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q :=
        lintegral_union_le _ _ _
    _ ≤ _ := by
        gcongr with x
        · exact (bayesRec_eq_min d hab _).le.trans (min_le_left _ _)
        · exact (bayesRec_eq_min d hab _).le.trans (min_le_right _ _)

/-- **One state, the Bayes decision**: if the visits of `(a, b)` are the disjoint union of the right
and up steps, and each step is the minimizing option of the recursion, the value `R_{ab}` is the
value of the option chosen. -/
lemma setLIntegral_bayesRec_eq (hF : ∀ a b, F a b ≤ mD) (hRm : ∀ a b, MeasurableSet[F a b] (R a b))
    (hAm : ∀ a b, MeasurableSet[F a b] (A a b)) {a b : ℕ} (hab : a + b < n)
    {V : Set D} (hV : V = R a b ∪ A a b) (hdisj : Disjoint (R a b) (A a b))
    (h1 : ∀ x ∈ R a b, bayesStep1 d n a b (S a b x) ≤ bayesStep2 d n a b (S a b x))
    (h2 : ∀ x ∈ A a b, bayesStep2 d n a b (S a b x) ≤ bayesStep1 d n a b (S a b x)) :
    ∫⁻ x in V, ENNReal.ofReal (bayesRec d n a b (S a b x)) ∂Q =
      ∫⁻ x in R a b, ENNReal.ofReal (bayesStep1 d n a b (S a b x)) ∂Q +
        ∫⁻ x in A a b, ENNReal.ofReal (bayesStep2 d n a b (S a b x)) ∂Q := by
  rw [hV, lintegral_union (hF a b _ (hAm a b)) hdisj]
  congr 1
  · refine setLIntegral_congr_fun (hF a b _ (hRm a b)) fun x hx ↦ ?_
    rw [bayesRec_eq_min d hab, min_eq_left (h1 x hx)]
  · refine setLIntegral_congr_fun (hF a b _ (hAm a b)) fun x hx ↦ ?_
    rw [bayesRec_eq_min d hab, min_eq_right (h2 x hx)]

/-! ### The diagonals -/

/-- **The diagonal shift**: the values at the states reached by the steps from the diagonal `k` are
the values on the visits of the diagonal `k + 1`, when the visits of `(a', b')` are the disjoint
union of the right steps from `(a' - 1, b')` and of the up steps from `(a', b' - 1)`. -/
lemma sum_setLIntegral_next_eq (hF : ∀ a b, F a b ≤ mD)
    (hAm : ∀ a b, MeasurableSet[F a b] (A a b)) (hRV : ∀ a b, R a b ⊆ V a b)
    (hAV : ∀ a b, A a b ⊆ V a b) (hV0 : ∀ b, V 0 b = ∅) (hV0' : ∀ a, V a 0 = ∅)
    (hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b'))
    {k : ℕ} (hnext : ∀ a ≤ k + 1, V a (k + 1 - a) = R (a - 1) (k + 1 - a) ∪ A a (k - a))
    (f : ℕ → ℕ → D → ℝ≥0∞) :
    ∑ a ∈ Finset.range (k + 1), (∫⁻ x in R a (k - a), f (a + 1) (k - a) x ∂Q +
        ∫⁻ x in A a (k - a), f a (k - a + 1) x ∂Q) =
      ∑ a ∈ Finset.range (k + 2), ∫⁻ x in V a (k + 1 - a), f a (k + 1 - a) x ∂Q := by
  have hR0 : ∀ b, R 0 b = ∅ := fun b ↦ Set.eq_empty_of_subset_empty ((hRV 0 b).trans (hV0 b).le)
  have hAa0 : ∀ a, A a 0 = ∅ := fun a ↦ Set.eq_empty_of_subset_empty ((hAV a 0).trans (hV0' a).le)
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
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a ≤ k + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hdis : Disjoint (R (a - 1) (k + 1 - a)) (A a (k - a)) := by
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · simp [h0, hR0]
    by_cases hk : a ≤ k
    · exact (hVdisj (a - 1) (k + 1 - a) a (k - a) (by omega) (by omega)).mono (hRV _ _) (hAV _ _)
    · simp [show k - a = 0 by omega, hAa0]
  rw [← lintegral_union (hF _ _ _ (hAm a (k - a))) hdis, hnext a hak]

/-- The values on the last diagonal `a + b = n` vanish. -/
lemma sum_setLIntegral_bayesRec_last (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1),
      ∫⁻ x in V a (n - a), ENNReal.ofReal (bayesRec d n a (n - a) (S a (n - a) x)) ∂Q = 0 := by
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have : n ≤ a + (n - a) := by omega
  simp [bayesRec_of_le d this]

/-- The values on the first diagonal: the visits of `(1, 1)` are everything, and `S_{11}` has the
law `𝒩(0, Ī_{11})`. -/
lemma sum_setLIntegral_bayesRec_two (hd : 0 ≤ d)
    (hS11 : Measurable (S 1 1))
    (hlaw : Q.map (S 1 1) = gaussianReal 0 (latticeClock 0 n 1 1).toNNReal)
    (hV0 : ∀ b, V 0 b = ∅) (hV0' : ∀ a, V a 0 = ∅) (hV11 : V 1 1 = Set.univ) :
    ∑ a ∈ Finset.range (2 + 1),
      ∫⁻ x in V a (2 - a), ENNReal.ofReal (bayesRec d n a (2 - a) (S a (2 - a) x)) ∂Q =
      ENNReal.ofReal (∫ y, bayesRec d n 1 1 y ∂gaussianReal 0 (latticeClock 0 n 1 1).toNNReal) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hV0, hV0', hV11,
    Measure.restrict_empty, lintegral_zero_measure, zero_add, add_zero, Measure.restrict_univ,
    show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl, show (2 : ℕ) - 0 = 2 by rfl]
  have hW := continuous_bayesRec hd n 1 1
  have hmap := lintegral_map (μ := Q) (f := fun y ↦ ENNReal.ofReal (bayesRec d n 1 1 y))
    (ENNReal.measurable_ofReal.comp hW.measurable) hS11
  rw [hlaw] at hmap
  rw [← hmap, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_bound hW.aestronglyMeasurable d (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (bayesRec_nonneg hd _ _ _ _)]
      exact bayesRec_le hd _ _ _ _)
  · exact ae_of_all _ fun z ↦ bayesRec_nonneg hd _ _ _ _

/-- **The diagonal `k`, any decisions**: the value on the visits of the diagonal `k`,
`2 ≤ k < n`, is at most the cost of its steps plus the value on the diagonal `k + 1`. -/
lemma sum_setLIntegral_bayesRec_le [IsProbabilityMeasure Q] (hd : 0 ≤ d)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    (hind1 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw1 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
    (hind2 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw2 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal)
    (hRV : ∀ a b, R a b ⊆ V a b) (hAV : ∀ a b, A a b ⊆ V a b) (hV0 : ∀ b, V 0 b = ∅)
    (hV0' : ∀ a, V a 0 = ∅)
    (hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b'))
    (hcover : ∀ a b, a + b < n → V a b ⊆ R a b ∪ A a b)
    (hVnext : ∀ a b, 3 ≤ a + b → a + b ≤ n → V a b = R (a - 1) b ∪ A a (b - 1))
    {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ∑ a ∈ Finset.range (k + 1),
      ∫⁻ x in V a (k - a), ENNReal.ofReal (bayesRec d n a (k - a) (S a (k - a) x)) ∂Q ≤
      ∑ a ∈ Finset.range (k + 1), ENNReal.ofReal (1 / n) *
        (∫⁻ x in R a (k - a),
            ENNReal.ofReal (costRate1 d (S a (k - a) x) (latticeClock 0 n a (k - a))) ∂Q +
          ∫⁻ x in A a (k - a),
            ENNReal.ofReal (costRate2 d (S a (k - a) x) (latticeClock 0 n a (k - a))) ∂Q) +
      ∑ a ∈ Finset.range (k + 1 + 1), ∫⁻ x in V a (k + 1 - a),
        ENNReal.ofReal (bayesRec d n a (k + 1 - a) (S a (k + 1 - a) x)) ∂Q := by
  rw [← sum_setLIntegral_next_eq hF hAm hRV hAV hV0 hV0' hVdisj
    (fun a ha ↦ by rw [hVnext a (k + 1 - a) (by omega) (by omega)]; congr 2; omega)
    (fun a b x ↦ ENNReal.ofReal (bayesRec d n a b (S a b x))), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have ha' := Finset.mem_range.1 ha
  by_cases hedge : a = 0 ∨ k - a = 0
  · have hV : V a (k - a) = ∅ := by rcases hedge with h | h <;> simp [h, hV0, hV0']
    have hR : R a (k - a) = ∅ := Set.eq_empty_of_subset_empty ((hRV _ _).trans hV.le)
    have hA : A a (k - a) = ∅ := Set.eq_empty_of_subset_empty ((hAV _ _).trans hV.le)
    simp [hV, hR, hA]
  obtain ⟨h1, h2⟩ : 1 ≤ a ∧ 1 ≤ k - a := by omega
  rw [← setLIntegral_bayesStep_eq hd hF hS hRm hAm (hind1 _ _ h1 h2) (hlaw1 _ _ h1 h2)
    (hind2 _ _ h1 h2) (hlaw2 _ _ h1 h2)]
  exact setLIntegral_bayesRec_le (by omega) (hcover a (k - a) (by omega))

/-- **The diagonal `k`, Bayes decisions**: with equality when the visits are the disjoint union of
the steps and each step is the minimizing option. -/
lemma sum_setLIntegral_bayesRec_eq [IsProbabilityMeasure Q] (hd : 0 ≤ d)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    (hind1 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw1 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
    (hind2 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw2 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal)
    (hRV : ∀ a b, R a b ⊆ V a b) (hAV : ∀ a b, A a b ⊆ V a b) (hV0 : ∀ b, V 0 b = ∅)
    (hV0' : ∀ a, V a 0 = ∅)
    (hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b'))
    (hsplit : ∀ a b, a + b < n → V a b = R a b ∪ A a b)
    (hdisj : ∀ a b, Disjoint (R a b) (A a b))
    (hbayes1 : ∀ a b, ∀ x ∈ R a b, bayesStep1 d n a b (S a b x) ≤ bayesStep2 d n a b (S a b x))
    (hbayes2 : ∀ a b, ∀ x ∈ A a b, bayesStep2 d n a b (S a b x) ≤ bayesStep1 d n a b (S a b x))
    (hVnext : ∀ a b, 3 ≤ a + b → a + b ≤ n → V a b = R (a - 1) b ∪ A a (b - 1))
    {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ∑ a ∈ Finset.range (k + 1),
      ∫⁻ x in V a (k - a), ENNReal.ofReal (bayesRec d n a (k - a) (S a (k - a) x)) ∂Q =
      ∑ a ∈ Finset.range (k + 1), ENNReal.ofReal (1 / n) *
        (∫⁻ x in R a (k - a),
            ENNReal.ofReal (costRate1 d (S a (k - a) x) (latticeClock 0 n a (k - a))) ∂Q +
          ∫⁻ x in A a (k - a),
            ENNReal.ofReal (costRate2 d (S a (k - a) x) (latticeClock 0 n a (k - a))) ∂Q) +
      ∑ a ∈ Finset.range (k + 1 + 1), ∫⁻ x in V a (k + 1 - a),
        ENNReal.ofReal (bayesRec d n a (k + 1 - a) (S a (k + 1 - a) x)) ∂Q := by
  rw [← sum_setLIntegral_next_eq hF hAm hRV hAV hV0 hV0' hVdisj
    (fun a ha ↦ by rw [hVnext a (k + 1 - a) (by omega) (by omega)]; congr 2; omega)
    (fun a b x ↦ ENNReal.ofReal (bayesRec d n a b (S a b x))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha' := Finset.mem_range.1 ha
  by_cases hedge : a = 0 ∨ k - a = 0
  · have hV : V a (k - a) = ∅ := by rcases hedge with h | h <;> simp [h, hV0, hV0']
    have hR : R a (k - a) = ∅ := Set.eq_empty_of_subset_empty ((hRV _ _).trans hV.le)
    have hA : A a (k - a) = ∅ := Set.eq_empty_of_subset_empty ((hAV _ _).trans hV.le)
    simp [hV, hR, hA]
  obtain ⟨h1, h2⟩ : 1 ≤ a ∧ 1 ≤ k - a := by omega
  rw [← setLIntegral_bayesStep_eq hd hF hS hRm hAm (hind1 _ _ h1 h2) (hlaw1 _ _ h1 h2)
    (hind2 _ _ h1 h2) (hlaw2 _ _ h1 h2)]
  exact setLIntegral_bayesRec_eq hF hRm hAm (by omega) (hsplit a (k - a) (by omega))
    (hdisj _ _) (hbayes1 _ _) (hbayes2 _ _)

/-! ### The backward induction -/

/-- **The lattice path pays at least `E[R_{11}(S_{11})]`** [INC-P001, Lemma `lem:K2-dp`, Step 3]: a
lattice path from `(1, 1)` (visits `V a b`), whose right steps `R a b` and up steps `A a b` from the
states `a + b < n` are `F a b`-measurable, along σ-algebras for which the statistic `S` has
independent Gaussian increments with the variances of the clock `Ī`, pays
`∑_{2 ≤ a+b < n} ε (∫_{R a b} g_1(S_{ab}, I_{ab}) + ∫_{A a b} g_2(S_{ab}, I_{ab}))
≥ E[R_{11}(S_{11})]`.
The visits of a diagonal are disjoint (`hVdisj`), the visits of `(a, b)` are left by a step
(`hcover`) and are the steps that reach `(a, b)` (`hVnext`). -/
theorem bayesRec_le_cost [IsProbabilityMeasure Q] (hd : 0 ≤ d) (hn : 2 ≤ n)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    (hind1 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw1 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
    (hind2 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw2 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal)
    (hlaw : Q.map (S 1 1) = gaussianReal 0 (latticeClock 0 n 1 1).toNNReal)
    (hRV : ∀ a b, R a b ⊆ V a b) (hAV : ∀ a b, A a b ⊆ V a b) (hV0 : ∀ b, V 0 b = ∅)
    (hV0' : ∀ a, V a 0 = ∅) (hV11 : V 1 1 = Set.univ)
    (hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b'))
    (hcover : ∀ a b, a + b < n → V a b ⊆ R a b ∪ A a b)
    (hVnext : ∀ a b, 3 ≤ a + b → a + b ≤ n → V a b = R (a - 1) b ∪ A a (b - 1)) :
    ENNReal.ofReal (∫ y, bayesRec d n 1 1 y ∂gaussianReal 0 (latticeClock 0 n 1 1).toNNReal) ≤
      ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1), ENNReal.ofReal (1 / n) *
        (∫⁻ x in R a (j - a),
            ENNReal.ofReal (costRate1 d (S a (j - a) x) (latticeClock 0 n a (j - a))) ∂Q +
          ∫⁻ x in A a (j - a),
            ENNReal.ofReal (costRate2 d (S a (j - a) x) (latticeClock 0 n a (j - a))) ∂Q) := by
  rw [← sum_setLIntegral_bayesRec_two hd ((hS 1 1).mono (hF 1 1) le_rfl) hlaw hV0 hV0' hV11]
  exact le_sum_Ico_of_le_add (L := fun k ↦ ∑ a ∈ Finset.range (k + 1),
      ∫⁻ x in V a (k - a), ENNReal.ofReal (bayesRec d n a (k - a) (S a (k - a) x)) ∂Q) hn
    (sum_setLIntegral_bayesRec_last n) fun k hk hkn ↦
    sum_setLIntegral_bayesRec_le hd hF hS hRm hAm hind1 hlaw1 hind2 hlaw2 hRV hAV hV0 hV0' hVdisj
      hcover hVnext hk hkn

/-- **The Bayes decisions pay exactly `E[R_{11}(S_{11})]`** [INC-P001, Lemma `lem:K2-dp`,
Step 3]: in the setting of `bayesRec_le_cost`, if the visits of each state `a + b < n` are the
disjoint union of its right and up steps, and each step is the minimizing option of the recursion
(`bayesStep1 ≤ bayesStep2` on the right steps, `bayesStep2 ≤ bayesStep1` on the up steps), the cost
of the lattice path is `E[R_{11}(S_{11})]`. -/
theorem bayesRec_eq_cost [IsProbabilityMeasure Q] (hd : 0 ≤ d) (hn : 2 ≤ n)
    (hF : ∀ a b, F a b ≤ mD) (hS : ∀ a b, Measurable[F a b] (S a b))
    (hRm : ∀ a b, MeasurableSet[F a b] (R a b)) (hAm : ∀ a b, MeasurableSet[F a b] (A a b))
    (hind1 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw1 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock 0 n (a + 1) b - latticeClock 0 n a b).toNNReal)
    (hind2 : ∀ a b, 1 ≤ a → 1 ≤ b → Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (F a b) Q)
    (hlaw2 : ∀ a b, 1 ≤ a → 1 ≤ b → Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock 0 n a (b + 1) - latticeClock 0 n a b).toNNReal)
    (hlaw : Q.map (S 1 1) = gaussianReal 0 (latticeClock 0 n 1 1).toNNReal)
    (hRV : ∀ a b, R a b ⊆ V a b) (hAV : ∀ a b, A a b ⊆ V a b) (hV0 : ∀ b, V 0 b = ∅)
    (hV0' : ∀ a, V a 0 = ∅) (hV11 : V 1 1 = Set.univ)
    (hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b'))
    (hsplit : ∀ a b, a + b < n → V a b = R a b ∪ A a b)
    (hdisj : ∀ a b, Disjoint (R a b) (A a b))
    (hbayes1 : ∀ a b, ∀ x ∈ R a b, bayesStep1 d n a b (S a b x) ≤ bayesStep2 d n a b (S a b x))
    (hbayes2 : ∀ a b, ∀ x ∈ A a b, bayesStep2 d n a b (S a b x) ≤ bayesStep1 d n a b (S a b x))
    (hVnext : ∀ a b, 3 ≤ a + b → a + b ≤ n → V a b = R (a - 1) b ∪ A a (b - 1)) :
    ENNReal.ofReal (∫ y, bayesRec d n 1 1 y ∂gaussianReal 0 (latticeClock 0 n 1 1).toNNReal) =
      ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1), ENNReal.ofReal (1 / n) *
        (∫⁻ x in R a (j - a),
            ENNReal.ofReal (costRate1 d (S a (j - a) x) (latticeClock 0 n a (j - a))) ∂Q +
          ∫⁻ x in A a (j - a),
            ENNReal.ofReal (costRate2 d (S a (j - a) x) (latticeClock 0 n a (j - a))) ∂Q) := by
  rw [← sum_setLIntegral_bayesRec_two hd ((hS 1 1).mono (hF 1 1) le_rfl) hlaw hV0 hV0' hV11]
  exact eq_sum_Ico_of_eq_add (L := fun k ↦ ∑ a ∈ Finset.range (k + 1),
      ∫⁻ x in V a (k - a), ENNReal.ofReal (bayesRec d n a (k - a) (S a (k - a) x)) ∂Q) hn
    (sum_setLIntegral_bayesRec_last n) fun k hk hkn ↦
    sum_setLIntegral_bayesRec_eq hd hF hS hRm hAm hind1 hlaw1 hind2 hlaw2 hRV hAV hV0 hV0' hVdisj
      hsplit hdisj hbayes1 hbayes2 hVnext hk hkn

end Lattice

end Incognita.P001
