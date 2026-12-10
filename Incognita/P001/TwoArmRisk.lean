/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmReductionFixed
public import Incognita.P001.TwoArmTail
public import Incognita.StochasticBandits.TwoArmPolicies
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # P001, `lem:K2-rho`: the risk of test-then-commit

The proof of the frozen statement `Incognita.Statements.P001.twoArm_tc_risk`, following the paper.

* The formula `(eq:K2-rho)` depends only on the law of the Brownian motion `B`
  (`tcRisk_eq_of_isPreBrownianReal`): its three terms are integrals of measurable functionals of
  the path `s ↦ B_s` in `C(ℝ≥0, ℝ)` (`measurable_tcClock`, `measurable_tcValue`), whose law is
  Tau Ceti's `wienerMeasure` for every pre-Brownian motion with continuous paths
  (`IsPreBrownianReal.map_eq_wienerMeasure`).
* On a strong model, under `h = (m + v, m - v)`, the balanced statistic is `Ū_s = 2vs + B_s` with
  `B_s = (W_1(2s) - W_2(2s))/2` (`balancedStat_drift`), a pre-Brownian motion
  (`isPreBrownianReal_balanced`), and the loss of the run is `2v[2c + 1{Ū_c < 0}(1 - 4c)]` with
  `c = H ∧ S` (`loss_tcRun`). Its mean is `(eq:K2-rho)`: a wrong commitment is a wrong exit
  `Ū_c = -b` or the end `c = S` with `Ū_S < 0` (`tcIntegrand_ae_eq`).
* The symmetry `r_TC(-v) = r_TC(v)`: under `(m - v, m + v)` the statistic is `-(2vs + B'_s)` with
  `B' = -B`, and the commitment differs only on the null event `Ū_S = 0`.

## Main statements

* `Incognita.P001.twoArm_tc_risk` [INC-P001, Lemma `lem:K2-rho`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm

section Measurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For continuous measurable paths, the clock `H ∧ S` is measurable (a stopping time of the
constant filtration). -/
lemma measurable_tcClock (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (μ b : ℝ) (S : ℝ≥0) : Measurable (tcClock B μ b S) := by
  have hτ := isStoppingTime_tcClock (ℱ := ⊤) (fun t ↦ hBm t) hBc μ b S
  refine measurable_of_Iic fun t ↦ ?_
  have h := hτ t
  simp only [WithTop.coe_le_coe] at h
  exact h

/-- For continuous measurable paths, the statistic `U_{H ∧ S} = μ(H ∧ S) + B_{H ∧ S}` at the clock
is measurable. -/
lemma measurable_tcValue (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (μ b : ℝ) (S : ℝ≥0) :
    Measurable fun ω ↦ μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω := by
  have hU : Measurable (Function.uncurry fun (s : ℝ≥0) ω ↦ μ * s + B s ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ by fun_prop)
      fun s ↦ measurable_const.add (hBm s)
  exact hU.comp ((measurable_tcClock hBm hBc μ b S).prodMk measurable_id)

/-- For a continuous path, `|U|` reaches `b` by the clock `S` iff `|U_{H ∧ S}| ≥ b`. -/
lemma exists_le_iff_le_abs_tcValue {ω : Ω} (hc : Continuous fun t ↦ B t ω) (μ b : ℝ)
    (S : ℝ≥0) :
    (∃ s ≤ S, b ≤ |μ * s + B s ω|) ↔
      b ≤ |μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω| :=
  ⟨fun ⟨s, hs, h⟩ ↦ le_abs_tcClock hc ⟨s, ⟨zero_le, hs⟩, h⟩,
    fun h ↦ ⟨_, tcClock_le B μ b S ω, h⟩⟩

lemma measurableSet_tcHit (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (μ b : ℝ) (S : ℝ≥0) : MeasurableSet {ω | ∃ s ≤ S, b ≤ |μ * s + B s ω|} := by
  simp_rw [exists_le_iff_le_abs_tcValue (hBc _)]
  exact measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_tcValue hBm hBc μ b S))

end Measurability

section Law

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The formula `(eq:K2-rho)` read on the path in `C(ℝ≥0, ℝ)`, with the coordinate process. -/
lemma tcRisk_eq_map {P : Measure Ω} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (b : ℝ) (S : ℝ≥0) (v : ℝ) :
    tcRisk P B b S v =
      tcRisk (P.map fun ω ↦ (⟨fun t ↦ B t ω, hBc ω⟩ : C(ℝ≥0, ℝ))) (fun t f ↦ f t) b S v := by
  have hm : Measurable (fun ω ↦ (⟨fun t ↦ B t ω, hBc ω⟩ : C(ℝ≥0, ℝ))) :=
    ContinuousMap.measurable_iff_eval.2 hBm
  have hXm : ∀ t, Measurable fun f : C(ℝ≥0, ℝ) ↦ f t := ContinuousMap.measurable_eval
  have hXc : ∀ f : C(ℝ≥0, ℝ), Continuous fun t ↦ f t := fun f ↦ f.continuous
  have hc := measurable_tcClock hXm hXc (2 * v) b S
  have hval := measurable_tcValue hXm hXc (2 * v) b S
  have hhit := measurableSet_tcHit hXm hXc (2 * v) b S
  have hI : Measurable (Set.indicator {ω : C(ℝ≥0, ℝ) | (∃ s ≤ S, b ≤ |2 * v * s + ω s|) ∧
      2 * v * tcClock (fun t f ↦ f t) (2 * v) b S ω + ω (tcClock (fun t f ↦ f t) (2 * v) b S ω) =
        -b} fun ω ↦ 1 - 4 * (tcClock (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) (2 * v) b S ω : ℝ)) :=
    (measurable_const.sub (measurable_const.mul hc.coe_nnreal_real)).indicator
      (hhit.inter (measurableSet_eq_fun hval measurable_const))
  have hE : MeasurableSet {ω : C(ℝ≥0, ℝ) | (¬ ∃ s ≤ S, b ≤ |2 * v * s + ω s|) ∧
      2 * v * S + ω S < 0} :=
    hhit.compl.inter (measurableSet_lt ((hXm S).const_add _) measurable_const)
  simp only [tcRisk, tcWrongExit, tcWrongEnd]
  rw [integral_map hm.aemeasurable hc.coe_nnreal_real.aestronglyMeasurable,
    integral_map hm.aemeasurable hI.aestronglyMeasurable, map_measureReal_apply hm hE]
  rfl

/-- The formula `(eq:K2-rho)` depends only on the law of the Brownian motion: the law of its path
in `C(ℝ≥0, ℝ)` is Tau Ceti's Wiener measure. -/
lemma tcRisk_eq_of_isPreBrownianReal {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {B' : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hB' : IsPreBrownianReal B' P') (hBm' : ∀ t, Measurable (B' t))
    (hBc' : ∀ ω, Continuous fun t ↦ B' t ω) (b : ℝ) (S : ℝ≥0) (v : ℝ) :
    tcRisk P B b S v = tcRisk P' B' b S v := by
  rw [tcRisk_eq_map hBm hBc, tcRisk_eq_map hBm' hBc',
    IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B t ω, hBc ω⟩) hB,
    IsPreBrownianReal.map_eq_wienerMeasure (F := fun ω ↦ ⟨fun t ↦ B' t ω, hBc' ω⟩) hB']

end Law

section Formula

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ} {μ b : ℝ} {S : ℝ≥0}

/-- The hitting time `hittingBtwn` at a point depends only on the path through that point. -/
lemma hittingBtwn_congr {ι Ω' β : Type*} [Preorder ι] [InfSet ι] {u : ι → Ω → β}
    {u' : ι → Ω' → β} {s : Set β} {n m : ι} {ω : Ω} {ω' : Ω'} (h : ∀ i, u i ω = u' i ω') :
    hittingBtwn u s n m ω = hittingBtwn u' s n m ω' := by
  simp only [hittingBtwn]
  split_ifs with h1 h2 h2
  · simp only [h]
  · exact absurd (h1.imp fun j hj ↦ ⟨hj.1, h j ▸ hj.2⟩) h2
  · exact absurd (h2.imp fun j hj ↦ ⟨hj.1, (h j).symm ▸ hj.2⟩) h1
  · rfl

/-- Changing the signs of the process and of the drift does not change the clock. -/
lemma tcClock_neg (B : ℝ≥0 → Ω → ℝ) (μ b : ℝ) (S : ℝ≥0) :
    tcClock (fun s ω ↦ -B s ω) (-μ) b S = tcClock B μ b S := by
  funext ω
  have h : ∀ j : ℝ≥0, |-μ * j + -B j ω| = |μ * j + B j ω| := fun j ↦ by
    rw [← abs_neg]
    ring_nf
  simp only [tcClock, hittingBtwn, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2
  · congr 2
    ext i
    exact iff_of_eq (congrArg (b ≤ ·) (h i))
  · exact absurd (h1.imp fun j hj ↦ ⟨hj.1, by rw [← h j]; exact hj.2⟩) h2
  · exact absurd (h2.imp fun j hj ↦ ⟨hj.1, by rw [h j]; exact hj.2⟩) h1
  · rfl

/-- Started at `0`, the statistic is at least `-b` at the clock `H ∧ S`. -/
lemma neg_le_tcValue {ω : Ω} (hc : Continuous fun t ↦ B t ω) (h0 : B 0 ω = 0) (hb : 0 < b) :
    -b ≤ μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω := by
  have h := tcClock_value_le (B := fun s ω ↦ -B s ω) (μ := -μ) (S := S) (ω := ω)
    (by fun_prop) (by simp [h0]) hb
  rw [tcClock_neg] at h
  linarith

/-- If `|U|` does not reach `b` by the clock `S`, the clock `H ∧ S` is `S`. -/
lemma tcClock_eq_of_not_hit {ω : Ω} (h : ¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|) :
    tcClock B μ b S ω = S := by
  simp only [tcClock, hittingBtwn]
  exact ite_eq_right fun ⟨j, hj, hj'⟩ ↦ h ⟨j, hj.2, hj'⟩

/-- Pathwise, the cost `1{U_c < 0}(1 - 4c)` of a wrong commitment at the clock `c = H ∧ S` is the
cost of a wrong exit (`U_c = -b`) or of a wrong end (`c = S`, `U_S < 0`). -/
lemma tcCommit_eq {ω : Ω} (hc : Continuous fun t ↦ B t ω) (h0 : B 0 ω = 0) (hb : 0 < b) :
    (if μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω < 0 then
        1 - 4 * (tcClock B μ b S ω : ℝ) else 0) =
      Set.indicator {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
          μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b}
        (fun ω ↦ 1 - 4 * (tcClock B μ b S ω : ℝ)) ω +
      Set.indicator {ω | (¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧ μ * S + B S ω < 0}
        (fun _ ↦ 1 - 4 * (S : ℝ)) ω := by
  by_cases hit : ∃ s ≤ S, b ≤ |μ * s + B s ω|
  · have h1 := (exists_le_iff_le_abs_tcValue hc μ b S).1 hit
    have h3 := neg_le_tcValue (S := S) (μ := μ) hc h0 hb
    rw [Set.indicator_of_notMem (show ω ∉ {ω | (¬ ∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
      μ * S + B S ω < 0} by simp [hit]), add_zero]
    by_cases hneg : μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω < 0
    · rw [abs_of_neg hneg] at h1
      rw [ite_eq_left hneg, Set.indicator_of_mem (show _ ∧ _ from ⟨hit, by linarith⟩)]
    · rw [ite_eq_right hneg, Set.indicator_of_notMem (by rintro ⟨-, h⟩; linarith)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
      μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b} by simp [hit]), zero_add,
      tcClock_eq_of_not_hit hit]
    by_cases hneg : μ * S + B S ω < 0
    · rw [ite_eq_left hneg, Set.indicator_of_mem (show _ ∧ _ from ⟨hit, hneg⟩)]
    · rw [ite_eq_right hneg, Set.indicator_of_notMem (by rintro ⟨-, h⟩; exact hneg h)]

/-- The loss `2v[2c + 1{U_c < 0}(1 - 4c)]` of test-then-commit, `c = H ∧ S`,
`U_s = 2vs + B_s`, is integrable, and its mean is the formula `(eq:K2-rho)`. -/
lemma integral_tcLoss {P : Measure Ω} [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b) (v : ℝ) :
    Integrable (fun ω ↦ 2 * v * (2 * (tcClock B (2 * v) b S ω : ℝ) +
        if 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0 then
          1 - 4 * (tcClock B (2 * v) b S ω : ℝ) else 0)) P ∧
    ∫ ω, 2 * v * (2 * (tcClock B (2 * v) b S ω : ℝ) +
        if 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0 then
          1 - 4 * (tcClock B (2 * v) b S ω : ℝ) else 0) ∂P = tcRisk P B b S v := by
  have hc := measurable_tcClock hBm hBc (2 * v) b S
  have hval := measurable_tcValue hBm hBc (2 * v) b S
  have hhit := measurableSet_tcHit hBm hBc (2 * v) b S
  have hci : Integrable (fun ω ↦ (tcClock B (2 * v) b S ω : ℝ)) P :=
    Integrable.of_bound (μ := P) hc.coe_nnreal_real.aestronglyMeasurable S (ae_of_all _ fun ω ↦ by
      simpa using tcClock_le B (2 * v) b S ω)
  have hA : MeasurableSet {ω | (∃ s ≤ S, b ≤ |2 * v * s + B s ω|) ∧
      2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω = -b} :=
    hhit.inter (measurableSet_eq_fun hval measurable_const)
  have hE : MeasurableSet {ω | (¬ ∃ s ≤ S, b ≤ |2 * v * s + B s ω|) ∧ 2 * v * S + B S ω < 0} :=
    hhit.compl.inter (measurableSet_lt ((hBm S).const_add _) measurable_const)
  have hf : Integrable (fun ω ↦ 1 - 4 * (tcClock B (2 * v) b S ω : ℝ)) P :=
    (integrable_const 1).sub (hci.const_mul 4)
  have hAi := hf.indicator hA
  have hEi := (integrable_const (μ := P) (1 - 4 * (S : ℝ))).indicator hE
  have hae : (fun ω ↦ if 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0 then
      1 - 4 * (tcClock B (2 * v) b S ω : ℝ) else 0) =ᵐ[P] fun ω ↦
        Set.indicator {ω | (∃ s ≤ S, b ≤ |2 * v * s + B s ω|) ∧
          2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω = -b}
          (fun ω ↦ 1 - 4 * (tcClock B (2 * v) b S ω : ℝ)) ω +
        Set.indicator {ω | (¬ ∃ s ≤ S, b ≤ |2 * v * s + B s ω|) ∧ 2 * v * S + B S ω < 0}
          (fun _ ↦ 1 - 4 * (S : ℝ)) ω := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    exact tcCommit_eq (hBc ω) h0 hb
  refine ⟨((hci.const_mul 2).add ((hAi.add hEi).congr hae.symm)).const_mul (2 * v), ?_⟩
  rw [integral_const_mul, integral_add (hci.const_mul 2) ((hAi.add hEi).congr hae.symm),
    integral_const_mul, integral_congr_ae hae, integral_add hAi hEi, integral_indicator_const _ hE,
    tcRisk, tcWrongExit, tcWrongEnd, smul_eq_mul]
  ring

/-- Almost surely the statistic does not vanish at the clock `H ∧ S`: at an exit `|U| ≥ b > 0`,
and at the end `U_S = μS + B_S` has a Gaussian law without atoms (`S > 0`). -/
lemma ae_tcValue_ne_zero {P : Measure Ω} (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hb : 0 < b)
    (hS : 0 < S) (μ : ℝ) :
    ∀ᵐ ω ∂P, μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hS.ne'
  have hnull : ∀ᵐ ω ∂P, B S ω ≠ -(μ * S) := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [show {ω | B S ω = -(μ * S)} = B S ⁻¹' {-(μ * S)} from rfl,
      ← Measure.map_apply (hBm S) (measurableSet_singleton _), (hB.hasLaw_eval S).map_eq]
    exact measure_singleton _
  filter_upwards [hnull] with ω hω h0
  by_cases hit : ∃ s ≤ S, b ≤ |μ * s + B s ω|
  · have h1 := (exists_le_iff_le_abs_tcValue (hBc ω) μ b S).1 hit
    rw [h0, abs_zero] at h1
    linarith
  · rw [tcClock_eq_of_not_hit hit] at h0
    exact hω (by linarith)

end Formula

section StrongModel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- Under balanced sampling, on the drifted paths, `Ū_s = (h_1 - h_2)s + B_s` with
`B_s = (W_1(2s) - W_2(2s))/2`. -/
lemma balancedStat_drift (h : Fin 2 → ℝ) (w : Fin 2 → C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    balancedStat s (LimitGame.drift (Fin 2) h w) =
      (h 0 - h 1) * s + (w 0 (2 * s) - w 1 (2 * s)) / 2 := by
  simp only [balancedStat, LimitGame.drift, ContinuousMap.coe_mk, NNReal.coe_mul,
    NNReal.coe_ofNat]
  ring

/-- On the drifted paths, the commitment clock of `TC(b, S)` is the clock `H ∧ S` of
`Ū_s = μs + B_s`, `μ = h_1 - h_2`. -/
lemma tcStop_drift (b : ℝ) (S : ℝ≥0) {h : Fin 2 → ℝ} {μ : ℝ} (hμ : h 0 - h 1 = μ)
    (w : Fin 2 → C(ℝ≥0, ℝ)) :
    tcStop b S (LimitGame.drift (Fin 2) h w) =
      tcClock (fun s w ↦ (w 0 (2 * s) - w 1 (2 * s)) / 2) μ b S w := by
  unfold tcStop tcClock
  exact hittingBtwn_congr fun i ↦ by simp only [balancedStat_drift, hμ, zero_mul, zero_add]

/-- The loss of the run of `TC(b, S)`: `τ_k(1) = 2c + 1{k committed}(1 - 4c)`, `c = H ∧ S ≤ 1/4`. -/
lemma loss_tcRun {b : ℝ} {S : ℝ≥0} (hS' : (S : ℝ) ≤ 1 / 4) (h : Fin 2 → ℝ)
    (w : Fin 2 → C(ℝ≥0, ℝ)) :
    LimitGame.loss (Fin 2) h (tcRun b S w) = ∑ k, ((⨆ i, h i) - h k) *
      (2 * (tcStop b S w : ℝ) + if k = tcArm b S w then 1 - 4 * (tcStop b S w : ℝ) else 0) := by
  have hc : (tcStop b S w : ℝ) ≤ 1 / 4 :=
    (NNReal.coe_le_coe.2 (tcClock_le _ _ _ _ _)).trans hS'
  simp only [LimitGame.loss, tcRun, tcAlloc, ContinuousMap.coe_mk, Set.Icc.coe_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  split_ifs <;> ring

/-- The supremum of `(a, b)` is `max a b`. -/
lemma iSup_fin_two (a b : ℝ) : ⨆ i, ![a, b] i = max a b :=
  le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup (f := ![a, b]) (Finite.bddAbove_range _) 0)
      (le_ciSup (f := ![a, b]) (Finite.bddAbove_range _) 1))

/-- The statistic `B_s = (W_1(2s) - W_2(2s))/2` of a strong model is a pre-Brownian motion. -/
lemma isPreBrownianReal_balanced (hP : LimitGame.IsStrongModel (Fin 2) P U Y) :
    IsPreBrownianReal (fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) P := by
  classical
  have := hP.isProbabilityMeasure
  have hG : IsGaussianProcess (fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) P :=
    (isGaussianProcess_paths hP).of_isGaussianProcess fun s ↦ ⟨{(0, 2 * s), (1, 2 * s)},
      { toFun x := (x ⟨(0, 2 * s), by simp⟩ - x ⟨(1, 2 * s), by simp⟩) / 2
        map_add' x y := by simp only [Pi.add_apply]; ring
        map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
      fun ω ↦ rfl⟩
  refine hG.isPreBrownianReal_of_covariance (fun t ↦ ?_) fun s t hst ↦ ?_
  · rw [integral_div,
      integral_sub ((hP.brownian 0).integrable_eval _) ((hP.brownian 1).integrable_eval _),
      (hP.brownian 0).integral_eval, (hP.brownian 1).integral_eval]
    simp
  · rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sub_fun_sub (memLp_paths hP 0 _) (memLp_paths hP 1 _) (memLp_paths hP 0 _)
        (memLp_paths hP 1 _), covariance_paths_self hP, covariance_paths_self hP,
      covariance_paths_of_ne hP (show (0 : Fin 2) ≠ 1 by decide),
      covariance_paths_of_ne hP (show (1 : Fin 2) ≠ 0 by decide),
      min_eq_left (by simpa using hst)]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    ring

/-- The coordinates `ω ↦ W_k(s)` of a strong model are measurable. -/
lemma measurable_paths_eval (hP : LimitGame.IsStrongModel (Fin 2) P U Y) (k : Fin 2) (s : ℝ≥0) :
    Measurable fun ω ↦ Y ω k s :=
  (continuous_eval_const s).measurable.comp ((measurable_pi_apply k).comp hP.measurable_Y)

/-- The risk of `TC(b, S)` at `h = (m + v, m - v)`, `v ≥ 0`, is the formula `(eq:K2-rho)` for the
Brownian motion `B_s = (W_1(2s) - W_2(2s))/2` of the model: the worse arm is `1`, and it receives
`2c + 1{Ū_c < 0}(1 - 4c)`. -/
lemma tcPolicyRisk_eq (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {b : ℝ} (hb : 0 < b)
    {S : ℝ≥0} (hS' : (S : ℝ) ≤ 1 / 4) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    tcPolicyRisk P Y b S ![m + v, m - v] =
      ENNReal.ofReal (tcRisk P (fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) b S v) := by
  have := hP.isProbabilityMeasure
  obtain ⟨hi, he⟩ := integral_tcLoss (isPreBrownianReal_balanced hP)
    (fun t ↦ ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2)
    (fun ω ↦ by fun_prop) hb (S := S) v
  set B : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2 with hBdef
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ ?_)]
  · refine lintegral_congr fun ω ↦ ?_
    congr 1
    have hc : tcStop b S (LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω)) =
        tcClock B (2 * v) b S ω :=
      (tcStop_drift b S (by simp; ring) (Y ω)).trans (hittingBtwn_congr fun _ ↦ rfl)
    have hbal : ∀ s, balancedStat s (LimitGame.drift (Fin 2) ![m + v, m - v] (Y ω)) =
        2 * v * s + B s ω := fun s ↦ by rw [balancedStat_drift]; simp; ring
    rw [loss_tcRun hS', iSup_fin_two, Fin.sum_univ_two, max_eq_left (by linarith)]
    simp only [tcArm, hc, hbal, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hneg : 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0
    · simp only [not_le.2 hneg, ite_true, ite_false]
      split_ifs with h1 <;> first | exact absurd h1 (by decide) | ring
    · simp only [le_of_not_gt hneg, ite_true]
      split_ifs with h1 <;> first | exact absurd h1 (by decide) | ring
  · have hc : (tcClock B (2 * v) b S ω : ℝ) ≤ 1 / 4 :=
      (NNReal.coe_le_coe.2 (tcClock_le _ _ _ _ _)).trans hS'
    have hc0 := (tcClock B (2 * v) b S ω).coe_nonneg
    refine mul_nonneg (by linarith) (add_nonneg (by linarith) ?_)
    split_ifs <;> linarith

/-- The risk of `TC(b, S)` at `h = (m - v, m + v)`, `v ≥ 0`, is the formula `(eq:K2-rho)` for the
Brownian motion `-B`: the worse arm is now `0`, chosen when `Ū_c = -(2vc + (-B)_c) ≥ 0`, which
differs from `2vc + (-B)_c < 0` on a null event (`ae_tcValue_ne_zero`). -/
lemma tcPolicyRisk_swap_eq (hP : LimitGame.IsStrongModel (Fin 2) P U Y) {b : ℝ} (hb : 0 < b)
    {S : ℝ≥0} (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) {v : ℝ} (hv : 0 ≤ v) (m : ℝ) :
    tcPolicyRisk P Y b S ![m - v, m + v] =
      ENNReal.ofReal (tcRisk P (fun s ω ↦ -((Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2)) b S v) := by
  have := hP.isProbabilityMeasure
  have hB : IsPreBrownianReal (fun s ω ↦ -((Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2)) P :=
    (isPreBrownianReal_balanced hP).neg
  have hBm : ∀ t, Measurable fun ω ↦ -((Y ω 0 (2 * t) - Y ω 1 (2 * t)) / 2) := fun t ↦
    (((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2).neg
  obtain ⟨hi, he⟩ := integral_tcLoss hB hBm (fun ω ↦ by fun_prop) hb (S := S) v
  have hne := ae_tcValue_ne_zero hB hBm (fun ω ↦ by fun_prop) hb hS (2 * v)
  set B : ℝ≥0 → Ω → ℝ := fun s ω ↦ -((Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2) with hBdef
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ ?_)]
  · refine lintegral_congr_ae ?_
    filter_upwards [hne] with ω hω
    congr 1
    have hc : tcStop b S (LimitGame.drift (Fin 2) ![m - v, m + v] (Y ω)) =
        tcClock B (2 * v) b S ω := by
      rw [tcStop_drift b S (μ := -(2 * v)) (by simp; ring) (Y ω), ← tcClock_neg B]
      exact hittingBtwn_congr fun _ ↦ by simp [hBdef]
    have hbal : ∀ s, balancedStat s (LimitGame.drift (Fin 2) ![m - v, m + v] (Y ω)) =
        -(2 * v * s + B s ω) := fun s ↦ by rw [balancedStat_drift]; simp [hBdef]; ring
    rw [loss_tcRun hS', iSup_fin_two, Fin.sum_univ_two, max_eq_right (by linarith)]
    simp only [tcArm, hc, hbal, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hneg : 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω < 0
    · simp only [neg_nonneg.2 hneg.le, ite_true]
      split_ifs with h1 <;> first | exact absurd h1 (by decide) | ring
    · have hpos : 0 < 2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω :=
        lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hω)
      simp only [show ¬ (0 ≤ -(2 * v * tcClock B (2 * v) b S ω + B (tcClock B (2 * v) b S ω) ω))
        by linarith, ite_false]
      split_ifs with h1 <;> first | exact absurd h1 (by decide) | ring
  · have hc : (tcClock B (2 * v) b S ω : ℝ) ≤ 1 / 4 :=
      (NNReal.coe_le_coe.2 (tcClock_le _ _ _ _ _)).trans hS'
    have hc0 := (tcClock B (2 * v) b S ω).coe_nonneg
    refine mul_nonneg (by linarith) (add_nonneg (by linarith) ?_)
    split_ifs <;> linarith

end StrongModel

/-- [INC-P001, Lemma `lem:K2-rho`] Let `b > 0` and `S ∈ (0, 1/4]` (Definition `def:K2-tc`), let
`v ≥ 0`, `μ = 2v`, `Ū_s = μs + B_s` for a standard Brownian motion `B`,
`H = inf{s ≤ S : |Ū_s| ≥ b}`, `E_- = E[(1 - 4H) 1{H ≤ S, Ū_H = -b}]` and
`P_0 = P(H > S, Ū_S < 0)`. Then, for every `h` with half-gap `v`,
`r_TC(v) := r(TC(b, S), h) = 2v[2E[H ∧ S] + E_- + (1 - 4S)P_0]`, and `r_TC(-v) = r_TC(v)`.

As in the paper: on the model, `Ū_s = 2vs + B_s` with `B_s = (W_1(2s) - W_2(2s))/2`, and the worse
arm receives `2(H ∧ S)` during the test and the rest of the horizon after a wrong commitment; the
formula depends only on the law of `B`, and exchanging the arms changes `B` into `-B`. The instance
`IsProbabilityMeasure P'` of the frozen statement is not used (it follows from
`IsPreBrownianReal B P'`). -/
@[nolint unusedArguments]
theorem twoArm_tc_risk
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure P']
    (B : NNReal → Ω' → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4)
    (v : ℝ) (hv : 0 ≤ v) (m : ℝ) :
    Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] =
        ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.tcRisk P' B b S v) ∧
      Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m - v, m + v] =
        Incognita.StochasticBandits.TwoArm.tcPolicyRisk P Y b S ![m + v, m - v] := by
  have hW := isPreBrownianReal_balanced hP
  have hWm : ∀ t, Measurable fun ω ↦ (Y ω 0 (2 * t) - Y ω 1 (2 * t)) / 2 := fun t ↦
    ((measurable_paths_eval hP 0 _).sub (measurable_paths_eval hP 1 _)).div_const 2
  have hWc : ∀ ω, Continuous fun t ↦ (Y ω 0 (2 * t) - Y ω 1 (2 * t)) / 2 := fun ω ↦ by fun_prop
  refine ⟨by rw [tcPolicyRisk_eq hP hb hS' hv m,
    tcRisk_eq_of_isPreBrownianReal hW hWm hWc hB hBm hBc], ?_⟩
  rw [tcPolicyRisk_swap_eq hP hb hS hS' hv m, tcPolicyRisk_eq hP hb hS' hv m,
    tcRisk_eq_of_isPreBrownianReal (B := fun s ω ↦ -((Y ω 0 (2 * s) - Y ω 1 (2 * s)) / 2))
      hW.neg (fun t ↦ (hWm t).neg) (fun ω ↦ (hWc ω).neg) hW hWm hWc]

end Incognita.P001
