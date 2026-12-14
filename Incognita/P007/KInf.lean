/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInf
public import Incognita.P006.KInf
public import Incognita.P006.KL

/-! # P007, Section 4 and Appendix C: `𝒦_inf` and the Bernoulli divergence

Proofs of the frozen statements of [INC-P007] on `𝒦_inf(P, μ; D) = dInf D P μ` and on `kl`, each
with exactly the type of `Incognita.Statements.P007.<name>`:

* `lem:kinf-basic`: `kinf_mono` (i), `kinf_anti` (ii), `kinf_eq_top` (iii), `kinf_eq_zero` (iv);
* `lem:mix`: `mix_dirac`, the mixture `(1 - η) P + η δ_x`;
* `lem:kl`: `klBer_basic`;
* `lem:kinf-unit`: `kinf_unit_pos_lt_top`, `kinf_unit_mean` (i), `kinf_bernoulli` (ii), read off
  [INC-P006, Proposition `prop:kinf`] (`Incognita.P006.kinf_bounds`,
  `Incognita.P006.kinf_bernoulli`) and LMLExplore's `dInf_range_bernoulliMeasure`;
* `lem:kinf-p1`: `kinf_finiteMean`, through `mix_dirac` and P004's
  `le_of_forall_le_add_neg_log` (the cost `log (1 / (1 - η)) → 0`).

The hypotheses that the laws of the model lie in `𝒫_1` (`hD`, `hD'`) and that `P` is a probability
measure are not used by the items of `lem:kinf-basic`: those theorems are marked
`nolint unusedArguments`, their signature being fixed by the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits

open scoped ENNReal NNReal

namespace Incognita.P007

/-! ### `lem:kinf-basic` -/

/-- [INC-P007, Lemma `lem:kinf-basic`(i)] `𝒦_inf(P, μ; D) ≤ 𝒦_inf(P, μ'; D)` for `μ ≤ μ'`: a
competitor at the level `μ'` is one at the level `μ` (`Incognita.BatchedBandits.dInf_mono`). -/
@[nolint unusedArguments]
theorem kinf_mono {D : Set (MeasureTheory.Measure ℝ)}
    (_hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ μ' : ℝ}
    (hμ : μ ≤ μ') :
    LMLExplore.Bandits.dInf D P μ ≤ LMLExplore.Bandits.dInf D P μ' :=
  BatchedBandits.dInf_mono D P hμ

/-- [INC-P007, Lemma `lem:kinf-basic`(ii)] `𝒦_inf(P, μ; D') ≤ 𝒦_inf(P, μ; D)` for `D ⊆ D'`:
LMLExplore's `dInf_anti`. -/
@[nolint unusedArguments]
theorem kinf_anti {D D' : Set (MeasureTheory.Measure ℝ)}
    (_hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    (_hD' : ∀ Q ∈ D', MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    (hsub : D ⊆ D') {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P]
    (μ : ℝ) :
    LMLExplore.Bandits.dInf D' P μ ≤ LMLExplore.Bandits.dInf D P μ :=
  dInf_anti hsub

/-- [INC-P007, Lemma `lem:kinf-basic`(iii)] If no law of `D` has a mean above `μ`, then
`𝒦_inf(P, μ; D) = +∞`: the infimum runs over the empty set. -/
@[nolint unusedArguments]
theorem kinf_eq_top {D : Set (MeasureTheory.Measure ℝ)}
    (_hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] {μ : ℝ}
    (hμ : ∀ Q ∈ D, ∫ x, id x ∂Q ≤ μ) :
    LMLExplore.Bandits.dInf D P μ = ⊤ :=
  top_le_iff.1 <| le_dInf_iff.2 fun Q hQ hm ↦ absurd (hμ Q hQ) (not_le.2 hm)

/-- [INC-P007, Lemma `lem:kinf-basic`(iv)] If `P ∈ D` and `m(P) > μ`, then `𝒦_inf(P, μ; D) = 0`:
`P` is a competitor and `KL(P, P) = 0`. -/
@[nolint unusedArguments]
theorem kinf_eq_zero {D : Set (MeasureTheory.Measure ℝ)}
    (_hD : ∀ Q ∈ D, MeasureTheory.IsProbabilityMeasure Q ∧ MeasureTheory.Integrable id Q)
    {P : MeasureTheory.Measure ℝ} [MeasureTheory.IsProbabilityMeasure P] (hPD : P ∈ D)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) :
    LMLExplore.Bandits.dInf D P μ = 0 :=
  nonpos_iff_eq_zero.1 ((dInf_le hPD hμ).trans_eq (klDiv_self P))

/-! ### `lem:mix` -/

/-- The mixture `ofReal (1 - η) • P + ofReal η • δ_x` of `lem:mix` is `(1 - u) • P + u • δ_x` with
the weight `u = η` in `ℝ≥0`, the form of `Incognita.klDiv_le_ofReal_neg_log_smul_add_smul`. -/
lemma ofReal_smul_add_ofReal_smul_eq {P R : Measure ℝ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • R =
      (1 - η.toNNReal) • P + η.toNNReal • R := by
  have hη1' : η.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hη1
  have h1 : ENNReal.ofReal (1 - η) = ((1 - η.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj, NNReal.coe_sub hη1',
      Real.coe_toNNReal _ (sub_nonneg.2 hη1), Real.coe_toNNReal _ hη0, NNReal.coe_one]
  rw [h1, ENNReal.ofReal, ← ENNReal.smul_def, ← ENNReal.smul_def]

/-- [INC-P007, Lemma `lem:mix`] For a law `P`, `x ∈ ℝ` and `η ∈ [0, 1)`, the mixture
`Q = (1 - η) P + η δ_x` is a law with `KL(P, Q) ≤ log (1 / (1 - η))` (`Q ≥ (1 - η) P`:
`Incognita.klDiv_le_ofReal_neg_log_smul_add_smul`); if `P ∈ 𝒫_1`, then `Q ∈ 𝒫_1` and
`m(Q) = (1 - η) m(P) + η x`, by linearity of the integral in the measure. -/
theorem mix_dirac {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (x : ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let Q : MeasureTheory.Measure ℝ :=
      ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • MeasureTheory.Measure.dirac x
    MeasureTheory.IsProbabilityMeasure Q ∧
      InformationTheory.klDiv P Q ≤ ENNReal.ofReal (Real.log (1 / (1 - η))) ∧
      (MeasureTheory.Integrable id P →
        MeasureTheory.Integrable id Q ∧ ∫ y, id y ∂Q = (1 - η) * (∫ y, id y ∂P) + η * x) := by
  intro Q
  set u : ℝ≥0 := η.toNNReal with hu
  have hu1 : u < 1 := Real.toNNReal_lt_one.2 hη1
  have hQ : Q = (1 - u) • P + u • Measure.dirac x := ofReal_smul_add_ofReal_smul_eq hη0 hη1.le
  have hur : (u : ℝ) = η := Real.coe_toNNReal _ hη0
  have h1u : ((1 - u : ℝ≥0) : ℝ) = 1 - η := by
    rw [NNReal.coe_sub hu1.le, NNReal.coe_one, hur]
  refine ⟨?_, ?_, fun hP ↦ ?_⟩
  · rw [hQ, ENNReal.smul_def, ENNReal.smul_def]
    exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.coe_add, tsub_add_cancel_of_le hu1.le, ENNReal.coe_one]) P _
  · rw [hQ, one_div, Real.log_inv, ← h1u]
    exact Incognita.klDiv_le_ofReal_neg_log_smul_add_smul _ hu1
  · have hδ : Integrable id (Measure.dirac x) := integrable_dirac (by simp)
    rw [hQ]
    refine ⟨hP.smul_measure_nnreal.add_measure hδ.smul_measure_nnreal, ?_⟩
    rw [integral_add_measure hP.smul_measure_nnreal hδ.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, h1u, hur, id]

/-! ### `lem:kl` -/

/-- [INC-P007, Lemma `lem:kl`] For `p ∈ [0, 1)`, `q ↦ kl(p, q)` is finite, continuous and
nondecreasing on `[p, 1)`, `kl(p, p) = 0`, and `kl(p, q) > 0` for `q ∈ (p, 1]`. Continuity and
monotonicity are [INC-P006, Lemma `lem:kl`] (`Incognita.P006.klBer_monotone_pinsker`); finiteness
is LMLExplore's `klBer_ne_top_iff` (`q = 0` forces `p = 0`), and positivity its strict
monotonicity `strictMonoOn_klBer` on `[p, 1]`. -/
theorem klBer_basic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∀ q ∈ Set.Ico p 1, LMLExplore.klBer p q ≠ ⊤) ∧
      ContinuousOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      MonotoneOn (LMLExplore.klBer p) (Set.Ico p 1) ∧
      LMLExplore.klBer p p = 0 ∧
      ∀ q ∈ Set.Ioc p 1, 0 < LMLExplore.klBer p q := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  obtain ⟨hmono, hcont, hself, -⟩ := Incognita.P006.klBer_monotone_pinsker hp0 hp1
  refine ⟨fun q hq ↦ ?_, hcont, hmono.mono Set.Ico_subset_Icc_self, hself, fun q hq ↦ ?_⟩
  · refine (klBer_ne_top_iff hp ⟨hp0.trans hq.1, hq.2.le⟩).2
      ⟨fun hq0 ↦ le_antisymm (hq0 ▸ hq.1) hp0, fun hq1 ↦ absurd hq1 hq.2.ne⟩
  · rw [← hself]
    exact strictMonoOn_klBer hp ⟨le_rfl, hp1.le⟩ ⟨hq.1.le, hq.2⟩ hq.1

/-! ### `lem:kinf-unit` -/

/-- [INC-P007, Lemma `lem:kinf-unit`(i), first claim] For `P ∈ 𝒫[0, 1]` and `m(P) < μ < 1`,
`0 < 𝒦_inf(P, μ; 𝒫[0, 1]) < ∞`: [INC-P006, Proposition `prop:kinf`(iii)] gives
`0 < 2 (μ - m(P))² ≤ 𝒦_inf(P, μ; 𝒫[0, 1]) < ∞`. -/
theorem kinf_unit_pos_lt_top {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) {μ : ℝ} (hμ0 : ∫ x, id x ∂P < μ)
    (hμ1 : μ < 1) :
    0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ ∧
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ < ⊤ := by
  obtain ⟨h1, h2, -, h4⟩ := Incognita.P006.kinf_bounds hP hμ0.le hμ1
  have hpos : 0 < ENNReal.ofReal (2 * (μ - ∫ x, id x ∂P) ^ 2) :=
    ENNReal.ofReal_pos.2 (by nlinarith [sub_pos.2 hμ0])
  exact ⟨hpos.trans_le (h1.trans h2), h4.lt_top⟩

/-- [INC-P007, Lemma `lem:kinf-unit`(i), second claim] For `P ∈ 𝒫[0, 1]` with `m(P) < 1`,
`𝒦_inf(P, m(P); 𝒫[0, 1]) = 0`: [INC-P006, Proposition `prop:kinf`(iii)] at `μ = m(P)` gives the
upper bound `log ((1 - m(P)) / (1 - m(P))) = 0`. -/
theorem kinf_unit_mean {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.BatchedBandits.unitLaws) (hP1 : ∫ x, id x ∂P < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P (∫ x, id x ∂P) = 0 := by
  obtain ⟨-, -, h3, -⟩ := Incognita.P006.kinf_bounds hP le_rfl hP1
  rwa [div_self (sub_pos.2 hP1).ne', Real.log_one, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h3

/-- [INC-P007, Lemma `lem:kinf-unit`(ii)] For `p ≤ μ < 1`,
`𝒦_inf(Ber(p), μ; 𝒫[0, 1]) = 𝒦_inf(Ber(p), μ; ℬ) = kl(p, μ)`: the first value is
[INC-P006, Proposition `prop:kinf`(iv)] (`Incognita.P006.kinf_bernoulli`), the second LMLExplore's
`dInf_range_bernoulliMeasure`. -/
theorem kinf_bernoulli {p : unitInterval} {μ : ℝ} (hpμ : (p : ℝ) ≤ μ)
    (hμ : μ < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ ∧
      LMLExplore.Bandits.dInf
        (Set.range fun q : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 q)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) μ = LMLExplore.klBer p μ :=
  ⟨Incognita.P006.kinf_bernoulli hpμ hμ, dInf_range_bernoulliMeasure hpμ hμ⟩

/-! ### `lem:kinf-p1` -/

/-- [INC-P007, Lemma `lem:kinf-p1`] For `P ∈ 𝒫_1` and `μ ∈ ℝ`, `𝒦_inf(P, μ; 𝒫_1) = 0`. For
`η ∈ (0, 1)`, the mixture `Q_η = (1 - η) P + η δ_{x_η}`, `x_η = (μ + η - (1 - η) m(P)) / η`, lies in
`𝒫_1` with mean `μ + η > μ` and `KL(P, Q_η) ≤ log (1 / (1 - η))` (`mix_dirac`); this cost
vanishes as `η → 0` (P004's `le_of_forall_le_add_neg_log`). -/
theorem kinf_finiteMean {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (hP : MeasureTheory.Integrable id P) (μ : ℝ) :
    LMLExplore.Bandits.dInf
        {Q : MeasureTheory.Measure ℝ | MeasureTheory.IsProbabilityMeasure Q ∧
          MeasureTheory.Integrable id Q} P μ = 0 := by
  refine nonpos_iff_eq_zero.1 (P004.le_of_forall_le_add_neg_log one_pos fun u hu0 _ hu1 ↦ ?_)
  have hu0' : (0 : ℝ) < u := hu0
  have hu1' : (u : ℝ) < 1 := hu1
  set x : ℝ := (μ + u - (1 - u) * ∫ y, id y ∂P) / u
  obtain ⟨hQ, hKL, hmean⟩ := mix_dirac (P := P) x u.property hu1'
  obtain ⟨hQi, hQm⟩ := hmean hP
  have hx : (1 - (u : ℝ)) * (∫ y, id y ∂P) + u * x = μ + u := by
    rw [mul_div_cancel₀ _ hu0'.ne']
    ring
  have hlt : μ < ∫ y, id y ∂(ENNReal.ofReal (1 - u) • P + ENNReal.ofReal u • Measure.dirac x) :=
    hQm.symm ▸ hx.symm ▸ lt_add_of_pos_right μ hu0'
  rw [zero_add]
  calc _ ≤ _ := dInf_le (M := {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Integrable id Q})
        ⟨hQ, hQi⟩ hlt
    _ ≤ _ := hKL
    _ = _ := by rw [NNReal.coe_sub hu1.le, NNReal.coe_one, one_div, Real.log_inv]; rfl

end Incognita.P007
