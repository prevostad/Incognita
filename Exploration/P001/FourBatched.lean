/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P001.TwoArmBoxPrior
public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.FourLocal
public import Incognita.P001.RiskSemicontinuous
public import Incognita.P001.ValuesAttained
public import Incognita.StochasticBandits.LimitGameStrongChecks

/-! # P001, `prop:four`(b), `cor:g-cont`, `lem:K2-box` from the density of batched policies (draft)

A draft kept in `Exploration/` until the frozen statement `batched_dense` (`lem:g-dense`) is
proved: every lemma below is proved (no `sorry`), but the three frozen statements it reaches are
proved only **under the first claim of `batched_dense`**, taken as the hypothesis `hdense`
(for every limit policy `Q` there are batched policies `π_n` with continuous rules such that
`Q^{π_n} → Q` weakly). When `batched_dense` is proved, the three proofs are the terms

* `four_batched`: `four_batched_of_dense hM fun Q hQ ↦ (batched_dense P U Y hM Q hQ).1`,
* `batched_continuous_values`: `batched_continuous_values_of_dense hM (…) hH prior hprior`,
* `twoArm_box_prior`: `twoArm_box_prior_of_dense hP (…) lam d hd`,

and these lemmas move to `Incognita/P001/`.

The paper proves `prop:four`(b) with `lem:g-step` (density of discrete policies) and `lem:g-bridge`
(a discrete policy has the risk function of a batched one), and `cor:g-cont` with `lem:g-dense`.
Since `lem:g-dense` gives batched policies directly, it is enough for `prop:four`(b) too, and the
three results need one density statement only (`lem:g-bridge` is proved,
`Incognita.P001.bridge_batched`; `lem:g-step` and `lem:g-dense` remain, and need a martingale
representation of limit policies, which Mathlib lacks):

* Step 1 of the paper's proof of `prop:four`(b) (`valueOn_le_iInf_iSup_risk`,
  `bayesValue_le_iInf_lintegral_risk`): a discrete policy `π` has the risk function of the limit
  policy `Q^π` (`lem:g-disc`(b), (c): `Incognita.P001.discrete_isLimitPolicy`,
  `Incognita.P001.discrete_likelihood`), so `V_K(H)` and `B_K(Π)` are at most the infima over any
  class of discrete policies;
* Step 2 (`iInf_iSup_risk_le_valueOn_of_dense`, `iInf_lintegral_risk_le_bayesValue_of_dense`): a
  minimizer `Q_H` of `V_K(H)` (`lem:g-min`(iii), `Incognita.P001.values_attained`) is the weak
  limit of `Q^{π_n}` for batched `π_n` with continuous rules, and `Q ↦ sup_{h ∈ H} r(Q, h)` is
  continuous on `𝒲` for a compact `H` (`lem:g-min`(i), `Incognita.P001.supRisk_semicontinuous`);
  the same for `B_K(Π)` with `lem:g-min`(ii) (`Incognita.P001.bayesRisk_semicontinuous`), when
  `∫ spr dΠ < ∞`;
* Step 3 (`four_batched_of_dense`): `V_K = sup_M V_K([-M, M]^K)` is `Incognita.P001.four_local`.

## Main statements

* `Incognita.Exploration.P001.four_batched_of_dense`: the frozen statement `four_batched` under
  `hdense`.
* `Incognita.Exploration.P001.batched_continuous_values_of_dense`: the frozen statement
  `batched_continuous_values` under `hdense`.
* `Incognita.Exploration.P001.twoArm_box_prior_of_dense`: the frozen statement `twoArm_box_prior`
  under `hdense`, with the draft `bayes_twoPointPrior_le_iSup_batchedValueOn`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P001

open Incognita.P001 Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

omit [Nontrivial α] [DecidableEq α] in
/-- A batched policy with continuous rules is batched (`def:g-pol`(b), (c)). -/
lemma isBatched_of_isBatchedContinuous {π : DiscretePolicy α} (hπ : π.IsBatchedContinuous) :
    π.IsBatched := fun i ↦
  let ⟨f, hf, hfeq⟩ := hπ i
  ⟨f, hf.measurable, hfeq⟩

omit [DecidableEq α] in
/-- `r(π, h) = r(Q^π, h)` for a discrete policy `π` [INC-P001, Lemma `lem:g-disc`(c)]. -/
lemma risk_eq_risk_law (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) (h : α → ℝ) :
    π.risk P U Y h = risk α (π.law P U Y) h :=
  (discrete_likelihood P U Y hM π h).2.2

/-- **Step 1 of the proof of `prop:four`(b)**: `V_K(H) ≤ inf_π sup_{h ∈ H} r(π, h)` over any class
`S` of discrete policies, since `Q^π ∈ 𝒲` and `r(π, ·) = r(Q^π, ·)` [INC-P001, Lemma
`lem:g-disc`(b), (c)]. -/
lemma valueOn_le_iInf_iSup_risk (hM : IsStrongModel α P U Y) (S : DiscretePolicy α → Prop)
    (H : Set (α → ℝ)) :
    valueOn α H ≤ ⨅ (π : DiscretePolicy α) (_ : S π), ⨆ h ∈ H, π.risk P U Y h := by
  refine le_iInf₂ fun π _ ↦ ?_
  simp_rw [risk_eq_risk_law hM π]
  exact iInf₂_le (π.law P U Y) (discrete_isLimitPolicy P U Y hM π)

/-- The Bayes form of Step 1: `B_K(Π) ≤ inf_π ∫ r(π, h) Π(dh)` over any class `S` of discrete
policies. -/
lemma bayesValue_le_iInf_lintegral_risk (hM : IsStrongModel α P U Y) (S : DiscretePolicy α → Prop)
    (prior : Measure (α → ℝ)) :
    bayesValue α prior ≤ ⨅ (π : DiscretePolicy α) (_ : S π), ∫⁻ h, π.risk P U Y h ∂prior := by
  refine le_iInf₂ fun π _ ↦ ?_
  simp_rw [risk_eq_risk_law hM π]
  exact iInf₂_le (π.law P U Y) (discrete_isLimitPolicy P U Y hM π)

/-- The laws `Q^{π_n}` of a sequence of discrete policies, as probability measures, converge to a
limit policy `Q` in `𝒲` when `∫ φ dQ^{π_n} → ∫ φ dQ` for every bounded continuous `φ` (Mathlib's
`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`). -/
lemma tendsto_law_nhdsWithin (hM : IsStrongModel α P U Y) (Q : ProbabilityMeasure (Omega α))
    (π : ℕ → DiscretePolicy α)
    (hπ : ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
      Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂(Q : Measure _)))) :
    Tendsto (β := ProbabilityMeasure (Omega α)) (fun n ↦ ⟨(π n).law P U Y,
        (discrete_isLimitPolicy P U Y hM (π n)).isProbabilityMeasure⟩) atTop
      (𝓝[{Q' : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q' : Measure _)}] Q) :=
  tendsto_nhdsWithin_iff.2 ⟨ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hπ,
    Eventually.of_forall fun n ↦ discrete_isLimitPolicy P U Y hM (π n)⟩

/-- **Step 2 of the proof of `prop:four`(b)**, from the density of batched policies with continuous
rules (`hdense`, the first claim of `lem:g-dense`): for a compact `H`,
`inf_π sup_{h ∈ H} r(π, h) ≤ V_K(H)` over the batched policies with continuous rules. A minimizer
`Q_H` of `V_K(H)` (`lem:g-min`(iii)) is the weak limit of `Q^{π_n}`, and
`Q ↦ sup_{h ∈ H} r(Q, h)` is continuous on `𝒲` (`lem:g-min`(i)). -/
lemma iInf_iSup_risk_le_valueOn_of_dense (hM : IsStrongModel α P U Y)
    (hdense : ∀ Q : Measure (Omega α), IsLimitPolicy α Q →
      ∃ π : ℕ → DiscretePolicy α, (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)))
    {H : Set (α → ℝ)} (hH : IsCompact H) :
    ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ⨆ h ∈ H, π.risk P U Y h ≤
      valueOn α H := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact (iInf₂_le DiscretePolicy.constant DiscretePolicy.isBatchedContinuous_constant).trans
      (by simp)
  obtain ⟨Q, hQ, hQv⟩ := (values_attained hne (Measure.dirac (0 : α → ℝ))).1
  obtain ⟨π, hπc, hπ⟩ := hdense Q hQ
  let Q' : ProbabilityMeasure (Omega α) := ⟨Q, hQ.isProbabilityMeasure⟩
  have ht := (((supRisk_semicontinuous hne).2 hH).2.1 Q' hQ).tendsto.comp
    (tendsto_law_nhdsWithin hM Q' π hπ)
  rw [← hQv]
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ (iInf₂_le (π n) (hπc n)).trans_eq ?_)
  simp_rw [risk_eq_risk_law hM (π n)]
  rfl

/-- The Bayes form of Step 2: if `∫ spr dΠ < ∞`, `inf_π ∫ r(π, h) Π(dh) ≤ B_K(Π)` over the batched
policies with continuous rules, from `hdense`, a minimizer of `B_K(Π)` (`lem:g-min`(iii)) and the
continuity of `Q ↦ ∫ r(Q, h) Π(dh)` on `𝒲` (`lem:g-min`(ii)). -/
lemma iInf_lintegral_risk_le_bayesValue_of_dense (hM : IsStrongModel α P U Y)
    (hdense : ∀ Q : Measure (Omega α), IsLimitPolicy α Q →
      ∃ π : ℕ → DiscretePolicy α, (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)))
    (prior : Measure (α → ℝ)) [IsProbabilityMeasure prior]
    (hprior : ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior < ⊤) :
    ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ∫⁻ h, π.risk P U Y h ∂prior ≤
      bayesValue α prior := by
  obtain ⟨Q, hQ, hQv⟩ := (values_attained Set.univ_nonempty prior).2.1
  obtain ⟨π, hπc, hπ⟩ := hdense Q hQ
  let Q' : ProbabilityMeasure (Omega α) := ⟨Q, hQ.isProbabilityMeasure⟩
  have ht := (((bayesRisk_semicontinuous prior).2.2 hprior).2 Q' hQ).tendsto.comp
    (tendsto_law_nhdsWithin hM Q' π hπ)
  rw [← hQv]
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ (iInf₂_le (π n) (hπc n)).trans_eq ?_)
  simp_rw [risk_eq_risk_law hM (π n)]
  rfl

/-- [INC-P001, Proposition `prop:four`(b), batched value `V^♭`] **The frozen statement
`four_batched`, under the density of batched policies with continuous rules** (`hdense`, the first
claim of the frozen statement `batched_dense`): `V^♭(H) = V_K(H)` for every compact `H`
(Steps 1 and 2), and `V_K = sup_{M > 0} V^♭([-M, M]^K)` (Step 3, `four_local`). -/
theorem four_batched_of_dense (hM : IsStrongModel α P U Y)
    (hdense : ∀ Q : Measure (Omega α), IsLimitPolicy α Q →
      ∃ π : ℕ → DiscretePolicy α, (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q))) :
    (∀ H : Set (α → ℝ), IsCompact H → batchedValueOn α P U Y H = valueOn α H) ∧
    value α =
      ⨆ (M : ℝ) (_ : 0 < M), batchedValueOn α P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) := by
  have hH : ∀ H : Set (α → ℝ), IsCompact H → batchedValueOn α P U Y H = valueOn α H := by
    intro H hH
    refine le_antisymm ((iInf_mono fun π ↦ iInf_mono' fun hπ ↦
      ⟨isBatched_of_isBatchedContinuous hπ, le_rfl⟩).trans
        (iInf_iSup_risk_le_valueOn_of_dense hM hdense hH)) ?_
    exact valueOn_le_iInf_iSup_risk hM _ H
  refine ⟨hH, ?_⟩
  rw [four_local]
  unfold localValue
  refine iSup_congr fun M ↦ iSup_congr fun _ ↦ (hH _ ?_).symm
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- [INC-P001, Corollary `cor:g-cont`] **The frozen statement `batched_continuous_values`, under the
density of batched policies with continuous rules** (`hdense`, the first claim of the frozen
statement `batched_dense`), as in the paper's proof: `V^♭(H) = V_K(H)` is `four_batched_of_dense`,
and both infima over the batched policies with continuous rules are squeezed between Step 1 and
Step 2. -/
theorem batched_continuous_values_of_dense (hM : IsStrongModel α P U Y)
    (hdense : ∀ Q : Measure (Omega α), IsLimitPolicy α Q →
      ∃ π : ℕ → DiscretePolicy α, (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)))
    (H : Set (α → ℝ)) (hH : IsCompact H)
    (prior : Measure (α → ℝ)) [IsProbabilityMeasure prior]
    (hprior : ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior < ⊤) :
    batchedValueOn α P U Y H = valueOn α H ∧
    valueOn α H = ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ⨆ h ∈ H, π.risk P U Y h ∧
    bayesValue α prior =
      ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ∫⁻ h, π.risk P U Y h ∂prior :=
  ⟨(four_batched_of_dense hM hdense).1 H hH,
    le_antisymm (valueOn_le_iInf_iSup_risk hM _ H)
      (iInf_iSup_risk_le_valueOn_of_dense hM hdense hH),
    le_antisymm (bayesValue_le_iInf_lintegral_risk hM _ prior)
      (iInf_lintegral_risk_le_bayesValue_of_dense hM hdense prior hprior)⟩

/-- [INC-P001, Lemma `lem:K2-box`] **The frozen statement `twoArm_box_prior`, under the density of
batched policies with continuous rules** (`hdense`, the first claim of the frozen statement
`batched_dense`): `B^♭(Π_{λ,d}) ≤ sup_M V^♭([-M, M]²)` (the draft
`bayes_twoPointPrior_le_iSup_batchedValueOn`) `= V_2` (`four_batched_of_dense`). The hypothesis
`0 < λ` is not used. -/
theorem twoArm_box_prior_of_dense {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}
    (hP : IsStrongModel (Fin 2) P U Y)
    (hdense : ∀ Q : Measure (Omega (Fin 2)), IsLimitPolicy (Fin 2) Q →
      ∃ π : ℕ → DiscretePolicy (Fin 2), (∀ n, (π n).IsBatchedContinuous) ∧
        ∀ φ : BoundedContinuousFunction (Omega (Fin 2)) ℝ,
          Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)))
    (lam d : ℝ) (hd : 0 < d) :
    ⨅ (π : DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂TwoArm.twoPointPrior lam d ≤ value (Fin 2) :=
  (bayes_twoPointPrior_le_iSup_batchedValueOn hP lam d hd).trans
    (four_batched_of_dense hP hdense).2.ge

end Incognita.Exploration.P001
