/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.LowerBound
public import Incognita.P012.FEML.Upper
public import Incognita.P012.Witnesses

/-! # P012, Corollaries `cor:two` and `cor:contrast`: the two-instance class `Θ_p`

Proofs of the frozen statements of [INC-P012, Corollaries `cor:two` and `cor:contrast`], each with
exactly the type of `Incognita.Statements.P012.<name>`. The class is `Θ_p = {θ°, θ^p}`,
`p ∈ (1/2, 1)`, with `θ° = (Ber(1/2), Ber(0))` and `θ^p = (Ber(1/2), Ber(p))`, and
`k_p = log (1 / (1 - p))`.

* `twoInstance_constants`: `Θ_p` satisfies Assumption `ass:class`, `C(θ°) = 1 / (2 k_p)`,
  `C(θ^p) = 0`, and `w^p = (0, 1 / k_p)` is covering with cost `C` on `Θ_p`;
* `twoInstance_regret_lower`, `twoInstance_feml`, `twoInstance_feml_lt_sq`: items (i) to (iii),
  from `regret_lower_finite` and the upper bounds of `FEML`;
* `contrast_count_lower`: the count at `θ°` for the class `𝒫`, from the lower bound of [INC-P000]
  and `𝒦_inf(Ber(0), 1/2) = kl(0, 1/2) = log 2`;
* `contrast_feml_count`: the count at `θ°` of `FEML(w^p, ε)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

/-- `k_p = log (1 / (1 - p)) > 0` for `p ∈ (1/2, 1)`. -/
lemma log_one_div_one_sub_pos {p : I} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    0 < Real.log (1 / (1 - (p : ℝ))) :=
  Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))

/-- `w^p = (0, 1 / k_p)` covers `Θ_p`, with `s = 1` for `(θ°, θ^p)` and `s = 0` for `(θ^p, θ°)`
[INC-P012, proof of Corollary `cor:two`, Step 3]. -/
lemma isCovering_twoInstance {p : I} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsCovering {twoArmInstance 0, twoArmInstance p}
      (fun b ↦ if b then 0 else (Real.log (1 / (1 - (p : ℝ)))).toNNReal⁻¹) := by
  have hk := log_one_div_one_sub_pos hp hp1
  have h1 : chernoffCoeff 1 (twoArmInstance 0 false) (twoArmInstance p false) =
      ENNReal.ofReal (Real.log (1 / (1 - (p : ℝ)))) := by
    rw [one_div, Real.log_inv, ← chernoffCoeff_one_dirac_bernoulliMeasure hp1]
    simp [twoArmInstance]
  have h0 : chernoffCoeff 0 (twoArmInstance p false) (twoArmInstance 0 false) =
      ENNReal.ofReal (Real.log (1 / (1 - (p : ℝ)))) := by
    rw [chernoffCoeff_comm, sub_zero, h1]
  set k := Real.log (1 / (1 - (p : ℝ)))
  have hmul : ((k.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal k = 1 := by
    rw [ENNReal.ofReal, ← ENNReal.coe_mul, inv_mul_cancel₀ (Real.toNNReal_pos.2 hk).ne',
      ENNReal.coe_one]
  rintro θ (rfl | rfl) l (rfl | rfl) hne
  · exact absurd rfl hne
  · refine ⟨1, by norm_num, ?_⟩
    rw [Fintype.sum_bool, h1]
    simp only [Bool.false_eq_true, ite_false, hmul]
    exact le_add_self
  · refine ⟨0, by norm_num, ?_⟩
    rw [Fintype.sum_bool, h0]
    simp only [Bool.false_eq_true, ite_false, hmul]
    exact le_add_self
  · exact absurd rfl hne

/-- [INC-P012, Corollary `cor:two`, the class and the constants] For `p ∈ (1/2, 1)` and
`k_p = log (1 / (1 - p))`, the class `Θ_p = {θ°, θ^p}` satisfies Assumption `ass:class`,
`C(θ°) = 1 / (2 k_p)`, `C(θ^p) = 0`, and `w^p = (0, 1 / k_p)` is covering with `c_{w^p} = C` on
`Θ_p`. The upper bounds of `C` are its bound by the cost of a covering allocation
(`structuredConstant_le_allocationCost`). -/
theorem twoInstance_constants {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹) :
    Incognita.BatchedBandits.IsStructuredClass Θ ∧
    Incognita.BatchedBandits.structuredConstant Θ
      (Incognita.BatchedBandits.twoArmInstance 0) = ENNReal.ofReal (1 / (2 * k)) ∧
    Incognita.BatchedBandits.structuredConstant Θ
      (Incognita.BatchedBandits.twoArmInstance p) = 0 ∧
    Incognita.BatchedBandits.IsCovering Θ w ∧
    ∀ θ ∈ Θ,
      ENNReal.ofReal (Incognita.BatchedBandits.allocationCost w θ) =
        Incognita.BatchedBandits.structuredConstant Θ θ := by
  have hk0 : 0 < k := hk ▸ log_one_div_one_sub_pos hp hp1
  have hcov : IsCovering Θ w := by
    subst hΘ hw hk
    exact isCovering_twoInstance hp hp1
  have hS : IsStructuredClass Θ := hΘ ▸ isStructuredClass_twoInstance hp hp1
  have hfin : Θ.Finite := hΘ ▸ Set.toFinite _
  have h0 : twoArmInstance 0 ∈ Θ := hΘ ▸ Or.inl rfl
  have h1 : twoArmInstance p ∈ Θ := hΘ ▸ Or.inr rfl
  -- the costs of `w^p`
  have hc0 : allocationCost w (twoArmInstance 0) = 1 / (2 * k) := by
    rw [allocationCost_twoArmInstance_zero, hw]
    simp only [Bool.false_eq_true, ite_false, NNReal.coe_inv, Real.coe_toNNReal k hk0.le]
    field_simp
  have hc1 : allocationCost w (twoArmInstance p) = 0 := by
    rw [allocationCost, Fintype.sum_bool, gap_twoArmInstance p false, max_eq_right hp.le, hw]
    simp
  -- the structured constants
  have hC1 : structuredConstant Θ (twoArmInstance p) = 0 :=
    nonpos_iff_eq_zero.1 ((structuredConstant_le_allocationCost hS hfin hcov h1).trans_eq
      (by rw [hc1, ENNReal.ofReal_zero]))
  have hC0 : structuredConstant Θ (twoArmInstance 0) = ENNReal.ofReal (1 / (2 * k)) := by
    refine le_antisymm ((structuredConstant_le_allocationCost hS hfin hcov h0).trans_eq
      (by rw [hc0])) ?_
    have h := div_klDiv_le_structuredConstant (twoArmInstance_mem_confusing hp) (b := false)
      (fun a ha ↦ by
        cases a with
        | false => exact absurd rfl ha
        | true => exact twoArmInstance_true _ _)
    rw [← hΘ, klDiv_twoArmInstance, gap_twoArmInstance] at h
    simp only [Bool.false_eq_true, ite_false, Set.Icc.coe_zero] at h
    rw [LMLExplore.klBer_zero_left hp1, ← Real.log_inv, ← one_div (1 - (p : ℝ)), ← hk,
      ← ENNReal.ofReal_div_of_pos hk0] at h
    refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans h
    rw [max_eq_left (by norm_num)]
    field_simp
    norm_num
  refine ⟨hS, hC0, hC1, hcov, fun θ hθ ↦ ?_⟩
  rw [hΘ] at hθ
  rcases hθ with rfl | rfl
  · rw [hc0, hC0]
  · rw [hc1, hC1, ENNReal.ofReal_zero]

/-- [INC-P012, Corollary `cor:two`(i)] For `p ∈ (1/2, 1)`, on a grid with ratio limit `x ≥ 1`, every
learner batched on it and consistent at its batch ends on `Θ_p` satisfies
`liminf_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≥ x / (2 k_p)`: `regret_lower_finite` at `θ°`. -/
theorem twoInstance_regret_lower {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      Θ) :
    ENNReal.ofReal (x / (2 * k)) ≤
      Filter.liminf (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure alg
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
              Real.log (g.t ℓ))) Filter.atTop := by
  obtain ⟨hS, hC0, -, hcov, -⟩ := twoInstance_constants hp hp1 hΘ hk rfl
  have h := regret_lower_finite hS (hΘ ▸ Set.toFinite _) hcov one_pos g hx hg (twoArmInstance 0)
    (hΘ ▸ Or.inl rfl) alg hb hc
  rwa [hC0, ← ENNReal.ofReal_mul (by linarith), mul_one_div] at h

/-- [INC-P012, Corollary `cor:two`(ii)] For `p ∈ (1/2, 1)` and `ε > 0`, `FEML(w^p, ε)` belongs to
`𝓜_0`, and on every grid with ratio limit `x ≥ 1` it is consistent at the batch ends on `Θ_p`, with
`limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ ≤ (1 + ε) x / (2 k_p)` and
`lim_ℓ R_{θ^p}(t_ℓ) / log t_ℓ = 0`. -/
theorem twoInstance_feml {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card Bool) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 ≤ x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
              Real.log (g.t ℓ))) Filter.atTop ≤
        ENNReal.ofReal ((1 + ε) * (x / (2 * k))) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ (∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance p) b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance p)))) /
          Real.log (g.t ℓ)) Filter.atTop (nhds 0) := by
  obtain ⟨hS, hC0, hC1, hcov, hcost⟩ := twoInstance_constants hp hp1 hΘ hk hw
  have h0 : twoArmInstance 0 ∈ Θ := hΘ ▸ Or.inl rfl
  have h1 : twoArmInstance p ∈ Θ := hΘ ▸ Or.inr rfl
  refine ⟨(feml_infoModel_zero hS eΘ e hcov hε).2, fun g x hx hg ↦
    ⟨feml_isConsistent hS eΘ e hcov hε g hx hg, ?_, ?_⟩⟩
  · refine (feml_limsup_regret hS eΘ e hcov hε g hx hg _ h0).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), hcost _ h0, hC0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have h := feml_limsup_regret hS eΘ e hcov hε g hx hg _ h1
    rw [ENNReal.ofReal_mul (by positivity), hcost _ h1, hC1, mul_zero] at h
    have hlim := tendsto_of_le_liminf_of_limsup_le zero_le h
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).congr fun ℓ ↦ ?_
    exact ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun b _ ↦
      mul_nonneg gap_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (Real.log_natCast_nonneg _))

/-- [INC-P012, Corollary `cor:two`(iii)] For `p ∈ (1/2, 1)`, on a grid with ratio limit `x > 1`, if
`0 < ε < x - 1`, then `FEML(w^p, ε)` has `limsup_ℓ R_{θ°}(t_ℓ) / log t_ℓ < x² C(θ°)`. -/
theorem twoInstance_feml_lt_sq {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (hεx : ε < x - 1) :
    Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance 0) b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
            Real.log (g.t ℓ))) Filter.atTop <
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance 0) := by
  have hk0 : 0 < k := hk ▸ log_one_div_one_sub_pos hp hp1
  refine (((twoInstance_feml hp hp1 hΘ hk hw eΘ e hε).2 g x hx.le hg).2.1).trans_lt ?_
  rw [(twoInstance_constants hp hp1 hΘ hk hw).2.1, ← ENNReal.ofReal_mul (by positivity)]
  have hpos : 0 < x / (2 * k) := by positivity
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  calc (1 + ε) * (x / (2 * k)) < x * (x / (2 * k)) := by gcongr; linarith
    _ = x ^ 2 * (1 / (2 * k)) := by ring

/-- [INC-P012, Corollary `cor:contrast`, first claim] On a grid with ratio limit `x > 1`, every
learner batched on it and consistent at its batch ends on `𝒫` satisfies
`limsup_ℓ E_{θ°}[N_2(t_ℓ)] / log t_ℓ ≥ x² / log 2`: the lower bound of [INC-P000, Theorem
`thm:lower`], with `𝒦_inf(Ber(0), 1/2) = kl(0, 1/2) = log 2`. -/
theorem contrast_count_lower
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit Bool ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits Bool)) :
    ENNReal.ofReal (x ^ 2 / Real.log 2) ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal (
        (∫ ω, (Learning.pullCount Learning.IT.action false (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  have hkinf : (LMLExplore.Bandits.dInf unitLaws (twoArmInstance 0 false)
      (⨆ b, ∫ y, id y ∂(twoArmInstance 0 b))).toReal = Real.log 2 := by
    have hsup : (⨆ b, ∫ y, id y ∂(twoArmInstance 0 b)) = 1 / 2 := by
      rw [iSup_meanVec_twoArmInstance]
      norm_num
    have hlaw : twoArmInstance 0 false = bernoulliMeasure (1 : ℝ) 0 (0 : I) := by
      simp [twoArmInstance]
    rw [hsup, hlaw, dInf_unitLaws_bernoulliMeasure (by norm_num) (by norm_num), Set.Icc.coe_zero,
      LMLExplore.klBer_zero_left (by norm_num), ← Real.log_inv]
    norm_num
    exact Real.log_nonneg (by norm_num)
  have h := Incognita.P000.lower_limsup (by simp) g hx.le hg alg hb hc (twoArmInstance 0)
    (twoArmInstance_mem_unitBandits (by simp)) (gap_pos_of_lt_half (by simp) false (by simp))
  rw [hkinf] at h
  refine le_of_forall_lt fun c hcx ↦ ?_
  obtain ⟨c', hcc', hc'⟩ := exists_between hcx
  have hc'top : c' ≠ ∞ := (hc'.trans ENNReal.ofReal_lt_top).ne
  refine hcc'.trans_le (le_limsup_of_frequently_le ((h c'.toReal ?_).mono fun ℓ hℓ ↦ ?_)
    (by isBoundedDefault))
  · exact (ENNReal.lt_ofReal_iff_toReal_lt hc'top).1 hc'
  · rw [← ENNReal.ofReal_toReal hc'top]
    exact ENNReal.ofReal_le_ofReal hℓ.le

/-- [INC-P012, Corollary `cor:contrast`, second claim] For `p ∈ (1/2, 1)` and `ε > 0`, on a grid
with ratio limit `x > 1`, `FEML(w^p, ε)` is consistent at the batch ends on `Θ_p` with
`limsup_ℓ E_{θ°}[N_2(t_ℓ)] / log t_ℓ ≤ (1 + ε) x / k_p`. -/
theorem contrast_feml_count {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p})
    {k : ℝ} (hk : k = Real.log (1 / (1 - (p : ℝ))))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else k.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
      Θ ∧
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal (
        (∫ ω, (Learning.pullCount Learning.IT.action false (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance 0)))) /
          Real.log (g.t ℓ))) Filter.atTop ≤
      ENNReal.ofReal ((1 + ε) * x / k) := by
  obtain ⟨hS, -, -, hcov, -⟩ := twoInstance_constants hp hp1 hΘ hk hw
  have hk0 : 0 < k := hk ▸ log_one_div_one_sub_pos hp hp1
  refine ⟨feml_isConsistent hS eΘ e hcov hε g hx.le hg,
    (feml_limsup_count hS eΘ e hcov hε g hx.le hg _ (hΘ ▸ Or.inl rfl) (b := false)
      (by rw [bestArm_of_lt_half (by simp)]; simp)).trans_eq ?_⟩
  rw [hw]
  simp only [Bool.false_eq_true, ite_false, NNReal.coe_inv, Real.coe_toNNReal k hk0.le,
    div_eq_mul_inv]

end Incognita.P012
