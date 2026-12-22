/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LocalGaussianTendsto
public import Incognita.P001.TwoArmBayesLattice
public import Incognita.P001.TwoArmLatticePath
public import Incognita.P001.TwoArmRelaxation

/-! # P001, `lem:K2-dp`, Steps 2 and 3 for a policy of `Π_ε`: its Bayes risk

For a policy `π` of `Π_ε` (`TwoArm.IsLatticePolicy n`, `ε = 1/n`) and a fixed randomization `u`:

* Step 2 (`measure_latticeStep_eq`): the probability under the instance `(m + v, m - v)` of a visit
  of `o = (aε, bε)` followed by a block on `l` is the integral of `exp(2v N(o) - 2v² Ī(o))` on the
  same event under `h = 0`;
* so the Bayes risk of the prior `v = ±d` is `2dε` plus the cost of the lattice path, a sum of
  `ε g_l(N(o), Ī(o))` over the steps (`half_lintegral_loss_eq`);
* Step 3 (`bayesRiskEps_le_latticeCost`): this cost is at least `B_ε(d)`, with equality for the
  Bayes policy, by the backward induction `bayesRec_le_cost`, `bayesRec_eq_cost`.

The randomization is then averaged: `U` is independent of the paths (`risk_eq_lintegral_lintegral`),
whence `bayesRiskEps_le_risk`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.TwoArm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} {n : ℕ} {π : DiscretePolicy (Fin 2)}

/-- **Step 2 for a step of the lattice path** [INC-P001, Lemma `lem:K2-dp`, Steps 1 and 2]: under
the instance `(m + v, m - v)`, the visit of `o = (aε, bε)` followed by a block on `l` has the
probability `∫ exp(2v N(o) - 2v² Ī(o))` over the same event under `h = 0`. -/
lemma measure_latticeStep_eq (hP : IsStrongModel (Fin 2) P U Y) (hπ : IsLatticePolicy n π)
    (hn : 0 < n) (u m v : ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habn : a + b ≤ n) (l : Fin 2) :
    P {ω | π.allocFrom (π.props u (drift (Fin 2) ![m + v, m - v] (Y ω))) π.grid.m
          (π.grid.time (a + b - 1)) = ![(a : ℝ) / n, (b : ℝ) / n] ∧
        π.props u (drift (Fin 2) ![m + v, m - v] (Y ω)) (a + b - 1) = Pi.single l 1} =
      ∫⁻ ω in {ω | π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + b - 1)) =
          ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u (Y ω) (a + b - 1) = Pi.single l 1},
        ENNReal.ofReal (Real.exp (2 * v * noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] (Y ω) -
          2 * v ^ 2 * latticeClock 0 n a b)) ∂P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ a' b' : ℕ, 1 ≤ a' → 0 < ((![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] : Fin 2 → ℝ≥0) 0 : ℝ) +
      (![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] : Fin 2 → ℝ≥0) 1 := fun a' b' h ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
    positivity
  set o : Fin 2 → ℝ≥0 := ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] with ho
  set E : Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) := {x |
    π.allocFrom (π.props u x.2) π.grid.m (π.grid.time (a + b - 1)) = ![(a : ℝ) / n, (b : ℝ) / n] ∧
      π.props u x.2 (a + b - 1) = Pi.single l 1} with hE
  have hEm : MeasurableSet[obsSigma o] E :=
    measurableSet_obsSigma_latticeStep hπ hn u (by omega) habn l
  have hEm' := obsSigma_le o E hEm
  -- the common mean plays no role
  have hset : {ω | π.allocFrom (π.props u (drift (Fin 2) ![m + v, m - v] (Y ω))) π.grid.m
          (π.grid.time (a + b - 1)) = ![(a : ℝ) / n, (b : ℝ) / n] ∧
        π.props u (drift (Fin 2) ![m + v, m - v] (Y ω)) (a + b - 1) = Pi.single l 1} =
      (fun ω ↦ (U ω, drift (Fin 2) ![0 + v, 0 - v] (Y ω))) ⁻¹' E := by
    ext ω
    refine latticeStep_congr hπ hn u (by omega) habn l fun a' b' h1 h2 h3 h4 ↦ ?_
    rw [statU_drift_eq _ (hpos a' b' h1), statU_drift_eq _ (hpos a' b' h1)]
  have hlik : ∀ y : Fin 2 → C(ℝ≥0, ℝ), obsLikelihood ![0 + v, 0 - v] o y =
      Real.exp (v * (y 0 (o 0) - y 1 (o 1)) - v ^ 2 * ((o 0 : ℝ) + o 1) / 2) := fun y ↦ by
    simp only [obsLikelihood, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    ring
  have hclock : latticeClock 0 n a b = infoClock 0 (o 0) (o 1) := by
    simp [latticeClock, ho]
  have hdrift : Measurable fun ω ↦ (U ω, drift (Fin 2) ![0 + v, 0 - v] (Y ω)) :=
    hP.measurable_U.prodMk (measurable_drift hP _)
  rw [hset, ← Measure.map_apply hdrift hEm',
    map_drift_apply_of_obsSigma hP _ hEm,
    setLIntegral_map (f := fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal (obsLikelihood ![0 + v, 0 - v] o x.2)) hEm'
      ((measurable_ofReal_obsLikelihood _ _).comp measurable_snd)
      (hP.measurable_U.prodMk hP.measurable_Y)]
  simp only [hlik, hclock]
  exact setLIntegral_exp_diff_eq hP (hpos a b ha) v
    (measurableSet_noise_latticeStep hπ hn u Y ha hb habn l)

/-- The expected time on the arm `l`, times `2d`, counts the blocks on `l`. -/
lemma lintegral_alloc_one_eq (hP : IsStrongModel (Fin 2) P U Y) (hπ : IsLatticePolicy n π)
    (hn : 2 ≤ n) (u : ℝ) (h : Fin 2 → ℝ) {d : ℝ} (hd : 0 ≤ d) (l : Fin 2) :
    ∫⁻ ω, ENNReal.ofReal (2 * d * π.alloc u (drift (Fin 2) h (Y ω)) 1 l) ∂P =
      ENNReal.ofReal (2 * d / n) + ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1),
        ENNReal.ofReal (2 * d / n) * P {ω | (1 ≤ a ∧ 1 ≤ j - a ∧ a + (j - a) < n) ∧
          π.allocFrom (π.props u (drift (Fin 2) h (Y ω))) π.grid.m (π.grid.time (a + (j - a) - 1)) =
            ![(a : ℝ) / n, ((j - a : ℕ) : ℝ) / n] ∧
          π.props u (drift (Fin 2) h (Y ω)) (a + (j - a) - 1) = Pi.single l 1} := by
  have := hP.isProbabilityMeasure
  have hc : 0 ≤ 2 * d / n := by positivity
  set E : ℕ → ℕ → Set Ω := fun a b ↦ {ω | (1 ≤ a ∧ 1 ≤ b ∧ a + b < n) ∧
    π.allocFrom (π.props u (drift (Fin 2) h (Y ω))) π.grid.m (π.grid.time (a + b - 1)) =
      ![(a : ℝ) / n, (b : ℝ) / n] ∧
    π.props u (drift (Fin 2) h (Y ω)) (a + b - 1) = Pi.single l 1} with hE
  have hEm : ∀ a b, MeasurableSet (E a b) := fun a b ↦
    (MeasurableSet.const _).inter ((measurable_const.prodMk (measurable_drift hP h))
      (measurableSet_latticeStep π _ _ _ _))
  have hpt : ∀ ω, ENNReal.ofReal (2 * d * π.alloc u (drift (Fin 2) h (Y ω)) 1 l) =
      ENNReal.ofReal (2 * d / n) + ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1),
        (E a (j - a)).indicator (fun _ ↦ ENNReal.ofReal (2 * d / n)) ω := by
    intro ω
    have hind : ∀ a b, 0 ≤ (E a b).indicator (fun _ ↦ 2 * d / (n : ℝ)) ω := fun a b ↦
      Set.indicator_nonneg (fun _ _ ↦ hc) ω
    have e : 2 * d * π.alloc u (drift (Fin 2) h (Y ω)) 1 l =
        2 * d / n + ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1),
          (E a (j - a)).indicator (fun _ ↦ 2 * d / (n : ℝ)) ω := by
      rw [alloc_one_eq_sum_indicator hπ hn, mul_add, Finset.mul_sum, mul_one_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Set.indicator_apply, hE, Set.mem_ofPred_eq, mul_ite, mul_zero, mul_one_div]
    rw [e, ENNReal.ofReal_add hc (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦ hind _ _),
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun a _ ↦ hind _ _]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hind _ _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hω : ω ∈ E a (j - a) <;> simp [hω]
  have hm : ∀ a b, Measurable ((E a b).indicator fun _ ↦ ENNReal.ofReal (2 * d / n)) := fun a b ↦
    measurable_const.indicator (hEm a b)
  simp_rw [hpt]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun a _ ↦ hm _ _]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_finsetSum _ fun a _ ↦ hm _ _]
  exact Finset.sum_congr rfl fun a _ ↦ lintegral_indicator_const (hEm _ _) _

/-- **The Bayes risk for a fixed randomization is the cost of the lattice path** [INC-P001, Lemma
`lem:K2-dp`, Step 3]: `2dε` for the first batch, and `ε g_l(N(o), Ī(o))` for each later block on the
arm `l` from the point `o`, under `h = 0`. -/
lemma half_lintegral_loss_eq (hP : IsStrongModel (Fin 2) P U Y) (hπ : IsLatticePolicy n π)
    (hn : 2 ≤ n) (u m : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m + d, m - d]
          (π.run u (drift (Fin 2) ![m + d, m - d] (Y ω)))) ∂P +
        ∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m - d, m + d]
          (π.run u (drift (Fin 2) ![m - d, m + d] (Y ω)))) ∂P) / 2 =
      ENNReal.ofReal (2 * d / n) + ∑ j ∈ Finset.Ico 2 n, ∑ a ∈ Finset.range (j + 1),
        ENNReal.ofReal (1 / n) *
          (∫⁻ ω in {ω | (1 ≤ a ∧ 1 ≤ j - a ∧ a + (j - a) < n) ∧
              π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + (j - a) - 1)) =
                ![(a : ℝ) / n, ((j - a : ℕ) : ℝ) / n] ∧
              π.props u (Y ω) (a + (j - a) - 1) = Pi.single 0 1},
              ENNReal.ofReal (costRate1 d
                (noiseStat ![(a : ℝ≥0) / n, ((j - a : ℕ) : ℝ≥0) / n] (Y ω))
                (latticeClock 0 n a (j - a))) ∂P +
            ∫⁻ ω in {ω | (1 ≤ a ∧ 1 ≤ j - a ∧ a + (j - a) < n) ∧
              π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + (j - a) - 1)) =
                ![(a : ℝ) / n, ((j - a : ℕ) : ℝ) / n] ∧
              π.props u (Y ω) (a + (j - a) - 1) = Pi.single 1 1},
              ENNReal.ofReal (costRate2 d
                (noiseStat ![(a : ℝ≥0) / n, ((j - a : ℕ) : ℝ≥0) / n] (Y ω))
                (latticeClock 0 n a (j - a))) ∂P) := by
  have hm' : (![m - d, m + d] : Fin 2 → ℝ) = ![m + -d, m - -d] := by
    ext k; fin_cases k <;> simp [sub_eq_add_neg]
  have h1 : ∀ ω, loss (Fin 2) ![m + d, m - d] (π.run u (drift (Fin 2) ![m + d, m - d] (Y ω))) =
      2 * d * π.alloc u (drift (Fin 2) ![m + d, m - d] (Y ω)) 1 1 := fun ω ↦ loss_add_sub hd _
  have h2 : ∀ ω, loss (Fin 2) ![m - d, m + d] (π.run u (drift (Fin 2) ![m - d, m + d] (Y ω))) =
      2 * d * π.alloc u (drift (Fin 2) ![m - d, m + d] (Y ω)) 1 0 := fun ω ↦ loss_sub_add hd _
  simp_rw [h1, h2]
  rw [lintegral_alloc_one_eq hP hπ hn u _ hd, lintegral_alloc_one_eq hP hπ hn u _ hd,
    add_add_add_comm, ENNReal.add_div, ENNReal.add_div, ENNReal.add_halves,
    ← Finset.sum_add_distrib, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hc : 1 ≤ a ∧ 1 ≤ j - a ∧ a + (j - a) < n
  swap
  · simp [hc]
  simp only [hc, true_and, and_self]
  rw [hm', measure_latticeStep_eq hP hπ (by omega) u m d hc.1 hc.2.1 hc.2.2.le,
    measure_latticeStep_eq hP hπ (by omega) u m (-d) hc.1 hc.2.1 hc.2.2.le]
  have hhalf : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * d / n) =
      ENNReal.ofReal (1 / n) * ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm (1 / (n : ℝ)), ← half_mul_ofReal_two_mul,
      one_div 2, mul_one_div]
  rw [← mul_add, ← mul_assoc, hhalf, mul_assoc, mul_add, add_comm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← ENNReal.ofReal_mul hd, costRate1, costRate2]
  congr 3
  ext ω
  ring_nf

/-- `B_ε(d) = 2dε + E[R_{11}(S)]`, `S ∼ 𝒩(0, Ī(ε, ε))`: the first batch costs `2dε`, the rest is the
recursion (`Ī(ε, ε) = ε/2`). -/
lemma ofReal_bayesRiskEps_eq (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (bayesRiskEps d n) = ENNReal.ofReal (2 * d / n) +
      ENNReal.ofReal (∫ y, bayesRec d n 1 1 y ∂gaussianReal 0 (latticeClock 0 n 1 1).toNNReal) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (latticeClock 0 n 1 1).toNNReal = 1 / (2 * n) := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by
      simp only [latticeClock, infoClock_zero]; positivity)]
    simp only [latticeClock, infoClock_zero]
    push_cast
    field_simp
    norm_num
  rw [hc, bayesRiskEps, ENNReal.ofReal_add (by positivity)
    (integral_nonneg fun _ ↦ bayesRec_nonneg hd _ _ _ _)]

omit [MeasurableSpace Ω] in
/-- `N(aε, bε)` is measurable for `σ(N(p) : p ≤ (aε, bε), t(p) > 0)`. -/
lemma measurable_noise_lattice (hn : 0 < n) (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) (a b : ℕ) :
    Measurable[⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ∧
        0 < (p 0 : ℝ) + p 1), MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance]
      fun ω ↦ noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] (Y ω) := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    have : (fun ω ↦ noiseStat ![((0 : ℕ) : ℝ≥0) / n, ((0 : ℕ) : ℝ≥0) / n] (Y ω)) = fun _ ↦ 0 := by
      ext ω; simp [noiseStat]
    rw [this]
    exact measurable_const
  · refine Measurable.of_comap_le (le_iSup₂_of_le
      (f := fun p (_ : p ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ∧ 0 < (p 0 : ℝ) + p 1) ↦
        MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance)
      ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ⟨le_rfl, ?_⟩ le_rfl)
    have : (0 : ℝ) < a + b := by exact_mod_cast h0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast,
      ← add_div]
    positivity

/-- The increments of `N` along the lattice are independent of the past, with the variances of the
clock (`twoArm_reduction_fixed` at lattice points). -/
lemma noise_lattice_increment (hP : IsStrongModel (Fin 2) P U Y) (hn : 0 < n) {a b a' b' : ℕ}
    (h1 : 1 ≤ a) (ha : a ≤ a') (hb : b ≤ b') :
    Indep (MeasurableSpace.comap (fun ω ↦ noiseStat ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] (Y ω) -
        noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] (Y ω)) inferInstance)
      (⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ∧ 0 < (p 0 : ℝ) + p 1),
        MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance) P ∧
    P.map (fun ω ↦ noiseStat ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] (Y ω) -
        noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] (Y ω)) =
      gaussianReal 0 (latticeClock 0 n a' b' - latticeClock 0 n a b).toNNReal := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (twoArm_reduction_fixed P U Y hP ![(a : ℝ≥0) / n, (b : ℝ≥0) / n]
    ![(a' : ℝ≥0) / n, (b' : ℝ≥0) / n] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
      positivity) (latticePoint_le ha hb)).2
  simpa only [latticeClock, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div,
    NNReal.coe_natCast] using h

/-- The Bayes policy takes the minimizing option of the recursion at each visited point. -/
lemma bayesStep_of_isBayes {d : ℝ} (hB : IsBayesLatticePolicy d n π) (hπ : IsLatticePolicy n π)
    (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ)) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b < n)
    (he : π.allocFrom (π.props u y) π.grid.m (π.grid.time (a + b - 1)) =
      ![(a : ℝ) / n, (b : ℝ) / n]) :
    π.props u y (a + b - 1) = Pi.single 0 1 ↔
      bayesStep1 d n a b (noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y) ≤
        bayesStep2 d n a b (noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y) := by
  have hm := hπ.2.1
  have hi : a + b - 1 < π.grid.m := by omega
  have hal : π.alloc u y (π.grid.t (Fin.castSucc ⟨a + b - 1, hi⟩)) =
      ![(a : ℝ) / n, (b : ℝ) / n] := by
    rw [← he, ← grid_time_castSucc π.grid ⟨a + b - 1, hi⟩]
    rfl
  have hst : decisionStat π u y (Fin.castSucc ⟨a + b - 1, hi⟩) =
      noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] y :=
    (decisionStat_eq u y hi.le he).trans (statU_lattice_eq_noiseStat (by omega) ha _)
  have hiff := hB u y ⟨a + b - 1, hi⟩ (by simp only; omega) a b hal
  rwa [hst] at hiff

/-- **Step 3** [INC-P001, Lemma `lem:K2-dp`]: for a fixed randomization `u`, the Bayes risk of a
policy of `Π_ε` under the prior `v = ±d` is at least `B_ε(d)`, with equality if its decisions are
those of the Bayes policy. -/
lemma bayesRiskEps_le_latticeCost (hP : IsStrongModel (Fin 2) P U Y) (hπ : IsLatticePolicy n π)
    (hn : 2 ≤ n) (u m : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (bayesRiskEps d n) ≤
        (∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m + d, m - d]
            (π.run u (drift (Fin 2) ![m + d, m - d] (Y ω)))) ∂P +
          ∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m - d, m + d]
            (π.run u (drift (Fin 2) ![m - d, m + d] (Y ω)))) ∂P) / 2 ∧
      (IsBayesLatticePolicy d n π → (∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m + d, m - d]
            (π.run u (drift (Fin 2) ![m + d, m - d] (Y ω)))) ∂P +
          ∫⁻ ω, ENNReal.ofReal (loss (Fin 2) ![m - d, m + d]
            (π.run u (drift (Fin 2) ![m - d, m + d] (Y ω)))) ∂P) / 2 =
        ENNReal.ofReal (bayesRiskEps d n)) := by
  have := hP.isProbabilityMeasure
  have hm := hπ.2.1
  have hn0 : 0 < n := by omega
  rw [half_lintegral_loss_eq hP hπ hn u m hd, ofReal_bayesRiskEps_eq hn0 hd]
  set S : ℕ → ℕ → Ω → ℝ := fun a b ω ↦ noiseStat ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] (Y ω) with hS
  set F : ℕ → ℕ → MeasurableSpace Ω := fun a b ↦
    ⨆ (p : Fin 2 → ℝ≥0) (_ : p ≤ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] ∧ 0 < (p 0 : ℝ) + p 1),
      MeasurableSpace.comap (fun ω ↦ noiseStat p (Y ω)) inferInstance with hF
  set V : ℕ → ℕ → Set Ω := fun a b ↦ {ω | (1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ n) ∧
    π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + b - 1)) =
      ![(a : ℝ) / n, (b : ℝ) / n]} with hV
  set E : Fin 2 → ℕ → ℕ → Set Ω := fun l a b ↦ {ω | (1 ≤ a ∧ 1 ≤ b ∧ a + b < n) ∧
    π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + b - 1)) =
      ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u (Y ω) (a + b - 1) = Pi.single l 1} with hE
  have hFle : ∀ a b, F a b ≤ ‹MeasurableSpace Ω› := fun a b ↦ iSup₂_le fun p _ ↦ by
    have h : ∀ k, Measurable fun ω ↦ Y ω k (p k) := fun k ↦
      ((continuous_eval_const (p k)).measurable.comp (measurable_pi_apply k)).comp hP.measurable_Y
    exact ((((h 0).mul_const _).sub ((h 1).mul_const _)).div_const _).comap_le
  have hSF : ∀ a b, Measurable[F a b] (S a b) := measurable_noise_lattice hn0 Y
  have hEm : ∀ l a b, MeasurableSet[F a b] (E l a b) := fun l a b ↦ by
    by_cases hc : 1 ≤ a ∧ 1 ≤ b ∧ a + b < n
    · have : E l a b = {ω | π.allocFrom (π.props u (Y ω)) π.grid.m (π.grid.time (a + b - 1)) =
          ![(a : ℝ) / n, (b : ℝ) / n] ∧ π.props u (Y ω) (a + b - 1) = Pi.single l 1} := by
        simp [hE, hc]
      rw [this]
      exact measurableSet_noise_latticeStep hπ hn0 u Y hc.1 hc.2.1 hc.2.2.le l
    · have : E l a b = ∅ := by simp [hE, hc]
      rw [this]
      exact @MeasurableSet.empty _ (F a b)
  have hinc1 := fun a b (ha : 1 ≤ a) (_ : 1 ≤ b) ↦
    noise_lattice_increment hP hn0 (b := b) ha (Nat.le_succ a) le_rfl
  have hinc2 := fun a b (ha : 1 ≤ a) (_ : 1 ≤ b) ↦
    noise_lattice_increment hP hn0 ha le_rfl (Nat.le_succ b)
  have hlaw : P.map (S 1 1) = gaussianReal 0 (latticeClock 0 n 1 1).toNNReal := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have := map_noiseStat hP (o := ![((1 : ℕ) : ℝ≥0) / n, ((1 : ℕ) : ℝ≥0) / n]) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div, NNReal.coe_natCast]
      positivity)
    simpa only [latticeClock, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_div,
      NNReal.coe_natCast] using this
  have hEV : ∀ l a b, E l a b ⊆ V a b := fun l a b ω h ↦ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.le⟩, h.2.1⟩
  have hV0 : ∀ b, V 0 b = ∅ := fun b ↦ by simp [hV]
  have hV0' : ∀ a, V a 0 = ∅ := fun a ↦ by simp [hV]
  have hV11 : V 1 1 = Set.univ := Set.eq_univ_of_forall fun ω ↦
    ⟨⟨le_rfl, le_rfl, hn⟩, latticeAlloc_one hπ (by omega) u (Y ω)⟩
  have hVdisj : ∀ a b a' b', a + b = a' + b' → a ≠ a' → Disjoint (V a b) (V a' b') := by
    intro a b a' b' hab hne
    refine Set.disjoint_left.2 fun ω h h' ↦ hne ?_
    have h2 := h'.2
    rw [← hab, h.2] at h2
    exact (latticePoint_inj hn0 h2).1
  have hsplit : ∀ a b, a + b < n → V a b = E 0 a b ∪ E 1 a b := by
    intro a b hab
    refine Set.Subset.antisymm (fun ω h ↦ ?_) (Set.union_subset (hEV 0 a b) (hEV 1 a b))
    have h1 := h.1
    exact (latticeProps_eq hπ u (Y ω) (i := a + b - 1) (by omega) (by omega)).imp
      (fun hp ↦ ⟨⟨h1.1, h1.2.1, hab⟩, h.2, hp⟩) fun hp ↦ ⟨⟨h1.1, h1.2.1, hab⟩, h.2, hp⟩
  have hVnext : ∀ a b, 3 ≤ a + b → a + b ≤ n → V a b = E 0 (a - 1) b ∪ E 1 a (b - 1) :=
    fun a b h3 habn ↦ Set.ext fun ω ↦ latticeVisit_iff hπ u (Y ω) h3 habn
  constructor
  · refine add_le_add le_rfl ?_
    exact (bayesRec_le_cost (F := F) (S := S) (V := V) (R := E 0) (A := E 1) hd hn hFle hSF
      (hEm 0) (hEm 1)
      (fun a b ha hb ↦ (hinc1 a b ha hb).1) (fun a b ha hb ↦ (hinc1 a b ha hb).2)
      (fun a b ha hb ↦ (hinc2 a b ha hb).1) (fun a b ha hb ↦ (hinc2 a b ha hb).2) hlaw
      (hEV 0) (hEV 1) hV0 hV0' hV11 hVdisj (fun a b hab ↦ (hsplit a b hab).le) hVnext)
  · intro hB
    have hdisj : ∀ a b, Disjoint (E 0 a b) (E 1 a b) := fun a b ↦
      Set.disjoint_left.2 fun ω h h' ↦
        (Pi.single_left_injective one_ne_zero).ne zero_ne_one (h.2.2.symm.trans h'.2.2)
    have hb1 : ∀ a b, ∀ ω ∈ E 0 a b,
        bayesStep1 d n a b (S a b ω) ≤ bayesStep2 d n a b (S a b ω) := fun a b ω h ↦
      (bayesStep_of_isBayes hB hπ u (Y ω) h.1.1 h.1.2.1 h.1.2.2 h.2.1).1 h.2.2
    have hb2 : ∀ a b, ∀ ω ∈ E 1 a b,
        bayesStep2 d n a b (S a b ω) ≤ bayesStep1 d n a b (S a b ω) := fun a b ω h ↦
      (not_le.1 fun hle ↦ (Pi.single_left_injective one_ne_zero).ne zero_ne_one
        (((bayesStep_of_isBayes hB hπ u (Y ω) h.1.1 h.1.2.1 h.1.2.2 h.2.1).2 hle).symm.trans
          h.2.2)).le
    refine congrArg _ ?_
    exact (bayesRec_eq_cost (F := F) (S := S) (V := V) (R := E 0) (A := E 1) hd hn hFle hSF
      (hEm 0) (hEm 1)
      (fun a b ha hb ↦ (hinc1 a b ha hb).1) (fun a b ha hb ↦ (hinc1 a b ha hb).2)
      (fun a b ha hb ↦ (hinc2 a b ha hb).1) (fun a b ha hb ↦ (hinc2 a b ha hb).2) hlaw
      (hEV 0) (hEV 1) hV0 hV0' hV11 hVdisj hsplit hdisj hb1 hb2 hVnext).symm

/-- **The Bayes risk of a policy of `Π_ε`** [INC-P001, Lemma `lem:K2-dp`]: it is at least `B_ε(d)`,
with equality for the Bayes policy, whatever the common mean `m`. -/
lemma bayesRiskEps_le_risk (hP : IsStrongModel (Fin 2) P U Y) (hπ : IsLatticePolicy n π)
    (hn : 2 ≤ n) (m : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (bayesRiskEps d n) ≤
        (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 ∧
      (IsBayesLatticePolicy d n π →
        (π.risk P U Y ![m + d, m - d] + π.risk P U Y ![m - d, m + d]) / 2 =
          ENNReal.ofReal (bayesRiskEps d n)) := by
  have := hP.isProbabilityMeasure
  have hG : Measurable fun x : ℝ × Ω ↦ ENNReal.ofReal (loss (Fin 2) ![m + d, m - d]
      (π.run x.1 (drift (Fin 2) ![m + d, m - d] (Y x.2)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_loss _).comp (π.measurable_run.comp
      (measurable_fst.prodMk ((measurable_drift hP _).comp measurable_snd))))
  have hc : ENNReal.ofReal (bayesRiskEps d n) =
      ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (bayesRiskEps d n) := by simp
  rw [risk_eq_lintegral_lintegral hP π, risk_eq_lintegral_lintegral hP π,
    ← lintegral_add_left hG.lintegral_prod_right', div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (by simp), hc]
  simp_rw [← div_eq_mul_inv]
  exact ⟨lintegral_mono fun u ↦ (bayesRiskEps_le_latticeCost hP hπ hn u m hd).1,
    fun hB ↦ lintegral_congr fun u ↦ (bayesRiskEps_le_latticeCost hP hπ hn u m hd).2 hB⟩

end Incognita.P001
