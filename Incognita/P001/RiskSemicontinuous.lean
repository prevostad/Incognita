/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RiskContinuous

/-! # P001, `lem:g-min`(i), (ii): the worst-case and Bayes risks are semicontinuous

The proofs of the frozen statements `Incognita.Statements.P001.supRisk_semicontinuous` and
`Incognita.Statements.P001.bayesRisk_semicontinuous`, from the continuity of the risk
(`Incognita.P001.risk_continuous_affine`, `lem:g-cont`):

* (i) a supremum of continuous functions is lower semicontinuous; on a compact `H`, the joint
  continuity of `(Q, h) ↦ r(Q, h)` gives the uniform convergence on `H` (Mathlib's
  `IsCompact.mem_uniformity_of_prod`, instead of the paper's argument by contradiction) and the
  continuity of `Q ↦ sup_{h ∈ H} r(Q, h)` (Mathlib's `IsCompact.continuous_sSup`);
* (ii) affinity from that of the risk; lower semicontinuity as the supremum over `M ∈ ℕ` of the
  continuous maps `Q ↦ ∫ min(r(Q, h), M) Π(dh)` (dominated convergence by the constant `M`),
  instead of the paper's Fatou's lemma; continuity by dominated convergence with the bound
  `r(Q, h) ≤ max h - min h`, as in the paper.

## Main statements

* `Incognita.P001.supRisk_semicontinuous` [INC-P001, Lemma `lem:g-min`(i)].
* `Incognita.P001.bayesRisk_semicontinuous` [INC-P001, Lemma `lem:g-min`(ii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

variable [Nontrivial α]

omit [DecidableEq α] in
/-- `h ↦ r(Q, h)` is measurable for any s-finite `Q`: a lower integral of a jointly continuous
function. -/
lemma measurable_risk (Q : Measure (Omega α)) [SFinite Q] : Measurable fun h ↦ risk α Q h := by
  have hm : Measurable fun p : (α → ℝ) × Omega α ↦
      ENNReal.ofReal (likelihood α p.1 p.2 * loss α p.1 p.2) :=
    ENNReal.measurable_ofReal.comp continuous_likelihood_mul_loss.measurable
  exact hm.lintegral_prod_right'

/-- For a fixed `h`, `Q ↦ r(Q, h)` is continuous on `𝒲`. -/
lemma continuousOn_risk_left (h : α → ℝ) :
    ContinuousOn (fun Q : ProbabilityMeasure (Omega α) ↦ risk α (Q : Measure _) h)
      {Q | IsLimitPolicy α (Q : Measure _)} :=
  continuousOn_risk.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hQ ↦ hQ

/-- A map `Q ↦ ∫ φ(r(Q, h)) Π(dh)`, for a continuous `φ`, is continuous on `𝒲` when
`φ(r(Q, h))` has an integrable bound uniform in `Q ∈ 𝒲` (dominated convergence; the topology of
`𝒫(Ω)` is metrizable, so its neighbourhood filters are countably generated). -/
lemma continuousOn_lintegral_comp_risk (prior : Measure (α → ℝ)) {φ : ℝ≥0∞ → ℝ≥0∞}
    (hφ : Continuous φ) {b : (α → ℝ) → ℝ≥0∞} (hb : ∫⁻ h, b h ∂prior ≠ ⊤)
    (hle : ∀ Q : ProbabilityMeasure (Omega α), IsLimitPolicy α (Q : Measure _) →
      ∀ h, φ (risk α (Q : Measure _) h) ≤ b h) :
    ContinuousOn (fun Q : ProbabilityMeasure (Omega α) ↦ ∫⁻ h, φ (risk α (Q : Measure _) h) ∂prior)
      {Q | IsLimitPolicy α (Q : Measure _)} := by
  intro Q hQ
  refine tendsto_lintegral_filter_of_dominated_convergence b
    (Eventually.of_forall fun Q' ↦ hφ.measurable.comp (measurable_risk _)) ?_ hb
    (ae_of_all _ fun h ↦ (hφ.tendsto _).comp (continuousOn_risk_left h Q hQ))
  filter_upwards [self_mem_nhdsWithin] with Q' hQ' using ae_of_all _ (hle Q' hQ')

omit [DecidableEq α] in
/-- `∫ r(Q, h) Π(dh)` is the supremum over `M ∈ ℕ` of the truncated integrals
`∫ min(r(Q, h), M) Π(dh)` (monotone convergence). -/
lemma lintegral_risk_eq_iSup (prior : Measure (α → ℝ)) (Q : Measure (Omega α)) [SFinite Q] :
    ∫⁻ h, risk α Q h ∂prior = ⨆ M : ℕ, ∫⁻ h, min (risk α Q h) (M : ℝ≥0∞) ∂prior := by
  rw [← lintegral_iSup (fun M ↦ (measurable_risk Q).min measurable_const)
    fun M N hMN h ↦ min_le_min_left _ (by exact_mod_cast hMN)]
  congr 1
  funext h
  calc risk α Q h = risk α Q h ⊓ ⨆ M : ℕ, (M : ℝ≥0∞) := by
        rw [ENNReal.iSup_natCast, inf_top_eq]
    _ = ⨆ M : ℕ, min (risk α Q h) (M : ℝ≥0∞) := inf_iSup_eq _ _

end Helpers

/-- [INC-P001, Lemma `lem:g-min`(i)] For a nonempty `H ⊆ ℝ^K`, `Q ↦ sup_{h ∈ H} r(Q, h)` is lower
semicontinuous on `𝒲`. If `H` is compact, then `r(Q_n, ·) → r(Q, ·)` uniformly on `H` whenever
`Q_n → Q` in `𝒲`, and `Q ↦ sup_{h ∈ H} r(Q, h)` is continuous and finite on `𝒲`. The hypothesis
that `H` is nonempty is not used (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem supRisk_semicontinuous
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (_hH : H.Nonempty) :
    LowerSemicontinuousOn
      (fun Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ↦
        ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} ∧
    (IsCompact H →
      (∀ (Qs : ℕ → MeasureTheory.ProbabilityMeasure
          (Incognita.StochasticBandits.LimitGame.Omega α))
        (Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α)),
        (∀ n, Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Qs n : MeasureTheory.Measure _)) →
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        Filter.Tendsto Qs Filter.atTop (nhds Q) →
        TendstoUniformlyOn
          (fun n h ↦ (Incognita.StochasticBandits.LimitGame.risk α
            (Qs n : MeasureTheory.Measure _) h).toReal)
          (fun h ↦ (Incognita.StochasticBandits.LimitGame.risk α
            (Q : MeasureTheory.Measure _) h).toReal) Filter.atTop H) ∧
      ContinuousOn
        (fun Q : MeasureTheory.ProbabilityMeasure
            (Incognita.StochasticBandits.LimitGame.Omega α) ↦
          ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h)
        {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Q : MeasureTheory.Measure _)} ∧
      ∀ Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        (⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α
          (Q : MeasureTheory.Measure _) h) ≠ ⊤) := by
  set s := {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _)}
  refine ⟨lowerSemicontinuousOn_biSup fun h _ ↦ (continuousOn_risk_left h).lowerSemicontinuousOn,
    fun hK ↦ ⟨fun Qs Q hQs hQ hlim ↦ ?_, ?_, fun Q hQ ↦ ?_⟩⟩
  · -- uniform convergence on the compact `H`, from the joint continuity
    have hc : ContinuousOn (Function.uncurry fun (Q : ProbabilityMeasure (Omega α)) h ↦
        (risk α (Q : Measure (Omega α)) h).toReal) (s ×ˢ H) :=
      (ENNReal.continuousOn_toReal.comp continuousOn_risk fun p hp ↦
        ((risk_le_spread hp p.2).trans_lt ENNReal.ofReal_lt_top).ne).mono
        fun p hp ↦ hp.1
    have hQs' : Tendsto Qs atTop (𝓝[s] Q) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hQs⟩
    intro u hu
    obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hc hQ (symm_le_uniformity hu)
    filter_upwards [hQs' hv] with n hn h hh using hvu _ hn h hh
  · -- continuity of the supremum over the compact `H`
    rw [continuousOn_iff_continuous_domRestrict]
    have hf : Continuous fun p : s × (α → ℝ) ↦
        risk α ((p.1 : ProbabilityMeasure (Omega α)) : Measure (Omega α)) p.2 :=
      continuousOn_risk.comp_continuous
        (f := fun p : s × (α → ℝ) ↦ ((p.1 : ProbabilityMeasure (Omega α)), p.2)) (by fun_prop)
        fun p ↦ p.1.property
    have := hK.continuous_sSup
      (f := fun (Q : s) h ↦ risk α ((Q : ProbabilityMeasure (Omega α)) : Measure (Omega α)) h) hf
    simp only [sSup_image] at this
    exact this
  · -- finiteness: `r(Q, h) ≤ max h - min h`, bounded on the compact `H`
    obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_spread.continuousOn
    refine (lt_of_le_of_lt (iSup₂_le fun h hh ↦ (risk_le_spread hQ h).trans
      (ENNReal.ofReal_le_ofReal (hC ⟨h, hh, rfl⟩))) ENNReal.ofReal_lt_top).ne

/-- [INC-P001, Lemma `lem:g-min`(ii)] For a Borel probability `Π` on `ℝ^K`,
`Q ↦ ∫ r(Q, h) Π(dh) ∈ [0, ∞]` is affine on the mixtures of two limit policies and lower
semicontinuous on `𝒲`; if `∫ (max h - min h) Π(dh) < ∞`, it is finite and continuous on `𝒲`. -/
theorem bayesRisk_semicontinuous
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior] :
    (∀ Q Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q' →
      ∀ l ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α
            (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') h ∂prior =
          ENNReal.ofReal l * ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q h ∂prior +
            ENNReal.ofReal (1 - l) *
              ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q' h ∂prior) ∧
    LowerSemicontinuousOn
      (fun Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α) ↦
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
          ∂prior)
      {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _)} ∧
    ((∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior) < ⊤ →
      (∀ Q : MeasureTheory.ProbabilityMeasure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (Q : MeasureTheory.Measure _) →
        (∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
          ∂prior) ≠ ⊤) ∧
      ContinuousOn
        (fun Q : MeasureTheory.ProbabilityMeasure
            (Incognita.StochasticBandits.LimitGame.Omega α) ↦
          ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α (Q : MeasureTheory.Measure _) h
            ∂prior)
        {Q | Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
          (Q : MeasureTheory.Measure _)}) := by
  refine ⟨fun Q Q' hQ hQ' l _ ↦ ?_, ?_, fun hfin ↦ ⟨fun Q hQ ↦ ?_, ?_⟩⟩
  · -- affinity, from that of the risk
    have := hQ.isProbabilityMeasure
    have := hQ'.isProbabilityMeasure
    simp_rw [risk_add_smul]
    rw [lintegral_add_left ((measurable_risk Q).const_mul _),
      lintegral_const_mul _ (measurable_risk Q), lintegral_const_mul _ (measurable_risk Q')]
  · -- lower semicontinuity: a supremum of continuous truncated integrals
    simp_rw [lintegral_risk_eq_iSup prior]
    exact lowerSemicontinuousOn_iSup fun M ↦ (continuousOn_lintegral_comp_risk prior
      (φ := fun x ↦ min x (M : ℝ≥0∞)) (continuous_id.min continuous_const)
      (b := fun _ ↦ (M : ℝ≥0∞)) (by simp) fun _ _ _ ↦ min_le_right _ _).lowerSemicontinuousOn
  · -- finiteness: `r(Q, h) ≤ max h - min h`
    exact ((lintegral_mono fun h ↦ risk_le_spread hQ h).trans_lt hfin).ne
  · -- continuity: dominated convergence with the bound `max h - min h`
    exact continuousOn_lintegral_comp_risk prior (φ := id) continuous_id hfin.ne
      fun Q hQ h ↦ risk_le_spread hQ h

end Incognita.P001
