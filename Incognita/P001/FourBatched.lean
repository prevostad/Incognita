/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BatchedDense
public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.FourLocal
public import Incognita.P001.RiskSemicontinuous
public import Incognita.P001.ValuesAttained
public import Incognita.StochasticBandits.LimitGameStrongChecks

/-! # P001, `prop:four`(b) and `cor:g-cont`: the batched value is the value of the limit game

The proofs of the frozen statements `Incognita.Statements.P001.four_batched` (`prop:four`(b), the
batched value `V^♭`) and `Incognita.Statements.P001.batched_continuous_values` (`cor:g-cont`).

The paper proves `prop:four`(b) with `lem:g-step` (density of discrete policies) and `lem:g-bridge`
(a discrete policy has the risk function of a batched one), and `cor:g-cont` with `lem:g-dense`.
Since `lem:g-dense` (`Incognita.P001.batched_dense`) gives batched policies directly, it is used
for both:

* Step 1 of the paper's proof of `prop:four`(b) (`valueOn_le_iInf_iSup_risk`,
  `bayesValue_le_iInf_lintegral_risk`): a discrete policy `π` has the risk function of the limit
  policy `Q^π` (`lem:g-disc`(b), (c): `discrete_isLimitPolicy`, `discrete_likelihood`), so `V_K(H)`
  and `B_K(Π)` are at most the infima over any class of discrete policies;
* Step 2 (`iInf_iSup_risk_le_valueOn`, `iInf_lintegral_risk_le_bayesValue`): a minimizer `Q_H` of
  `V_K(H)` (`lem:g-min`(iii), `values_attained`) is the weak limit of `Q^{π_n}` for batched `π_n`
  with continuous rules (`lem:g-dense`), and `Q ↦ sup_{h ∈ H} r(Q, h)` is continuous on `𝒲` for a
  compact `H` (`lem:g-min`(i), `supRisk_semicontinuous`); the same for `B_K(Π)` with `lem:g-min`(ii)
  (`bayesRisk_semicontinuous`), when `∫ spr dΠ < ∞`;
* Step 3: `V_K = sup_M V_K([-M, M]^K)` is `four_local`.

## Main statements

* `Incognita.P001.four_batched` [INC-P001, Proposition `prop:four`(b)].
* `Incognita.P001.four_batched_tendsto` [INC-P001, Proposition `prop:four`(b), the limit].
* `Incognita.P001.batched_continuous_values` [INC-P001, Corollary `cor:g-cont`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Steps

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

/-- **Step 2 of the proof of `prop:four`(b)**: for a compact `H`,
`inf_π sup_{h ∈ H} r(π, h) ≤ V_K(H)` over the batched policies with continuous rules. A minimizer
`Q_H` of `V_K(H)` (`lem:g-min`(iii)) is the weak limit of `Q^{π_n}` for batched `π_n` with
continuous rules (`lem:g-dense`), and `Q ↦ sup_{h ∈ H} r(Q, h)` is continuous on `𝒲`
(`lem:g-min`(i)). -/
lemma iInf_iSup_risk_le_valueOn (hM : IsStrongModel α P U Y) {H : Set (α → ℝ)}
    (hH : IsCompact H) :
    ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ⨆ h ∈ H, π.risk P U Y h ≤
      valueOn α H := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · exact (iInf₂_le DiscretePolicy.constant DiscretePolicy.isBatchedContinuous_constant).trans
      (by simp)
  obtain ⟨Q, hQ, hQv⟩ := (values_attained hne (Measure.dirac (0 : α → ℝ))).1
  obtain ⟨π, hπc, hπ⟩ := (batched_dense P U Y hM Q hQ).1
  let Q' : ProbabilityMeasure (Omega α) := ⟨Q, hQ.isProbabilityMeasure⟩
  have ht := (((supRisk_semicontinuous hne).2 hH).2.1 Q' hQ).tendsto.comp
    (tendsto_law_nhdsWithin hM Q' π hπ)
  rw [← hQv]
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ (iInf₂_le (π n) (hπc n)).trans_eq ?_)
  simp_rw [risk_eq_risk_law hM (π n)]
  rfl

/-- The Bayes form of Step 2: if `∫ spr dΠ < ∞`, `inf_π ∫ r(π, h) Π(dh) ≤ B_K(Π)` over the batched
policies with continuous rules, from `lem:g-dense`, a minimizer of `B_K(Π)` (`lem:g-min`(iii)) and
the continuity of `Q ↦ ∫ r(Q, h) Π(dh)` on `𝒲` (`lem:g-min`(ii)). -/
lemma iInf_lintegral_risk_le_bayesValue (hM : IsStrongModel α P U Y)
    (prior : Measure (α → ℝ)) [IsProbabilityMeasure prior]
    (hprior : ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior < ⊤) :
    ⨅ (π : DiscretePolicy α) (_ : π.IsBatchedContinuous), ∫⁻ h, π.risk P U Y h ∂prior ≤
      bayesValue α prior := by
  obtain ⟨Q, hQ, hQv⟩ := (values_attained Set.univ_nonempty prior).2.1
  obtain ⟨π, hπc, hπ⟩ := (batched_dense P U Y hM Q hQ).1
  let Q' : ProbabilityMeasure (Omega α) := ⟨Q, hQ.isProbabilityMeasure⟩
  have ht := (((bayesRisk_semicontinuous prior).2.2 hprior).2 Q' hQ).tendsto.comp
    (tendsto_law_nhdsWithin hM Q' π hπ)
  rw [← hQv]
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ (iInf₂_le (π n) (hπc n)).trans_eq ?_)
  simp_rw [risk_eq_risk_law hM (π n)]
  rfl

/-- `V^♭(H) = V_K(H)` for a compact `H` (Steps 1 and 2 of the proof of `prop:four`(b)). -/
lemma batchedValueOn_eq_valueOn (hM : IsStrongModel α P U Y) {H : Set (α → ℝ)}
    (hH : IsCompact H) : batchedValueOn α P U Y H = valueOn α H :=
  le_antisymm ((iInf_mono fun _ ↦ iInf_mono' fun hπ ↦
    ⟨isBatched_of_isBatchedContinuous hπ, le_rfl⟩).trans (iInf_iSup_risk_le_valueOn hM hH))
    (valueOn_le_iInf_iSup_risk hM _ H)

end Steps

/-- [INC-P001, Proposition `prop:four`(b), batched value `V^♭`] For every `K ≥ 2`:
`V^♭(H) = V_K(H)` for every compact `H ⊆ ℝ^K` (Steps 1 and 2 of the paper's proof, with
`lem:g-dense` instead of `lem:g-step` and `lem:g-bridge`), and `V_K = lim_{M → ∞} V^♭([-M, M]^K)`
(Step 3, `four_local`). -/
theorem four_batched
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y) :
    (∀ H : Set (α → ℝ), IsCompact H →
      Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H =
        Incognita.StochasticBandits.LimitGame.valueOn α H) ∧
    Incognita.StochasticBandits.LimitGame.value α =
      ⨆ (M : ℝ) (_ : 0 < M),
        Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y
          (Set.univ.pi fun _ ↦ Set.Icc (-M) M) := by
  refine ⟨fun H hH ↦ batchedValueOn_eq_valueOn hM hH, ?_⟩
  rw [four_local]
  unfold localValue
  exact iSup_congr fun M ↦ iSup_congr fun _ ↦
    (batchedValueOn_eq_valueOn hM (isCompact_univ_pi fun _ ↦ isCompact_Icc)).symm

/-- The batched value `V^♭(H)` is nondecreasing in `H`. -/
lemma batchedValueOn_mono {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) :
    Monotone (batchedValueOn α P U Y) := fun _ _ h ↦
  iInf₂_mono fun _ _ ↦ biSup_mono h

/-- [INC-P001, Proposition `prop:four`(b), the limit] For every `K ≥ 2`:
`V_K = lim_{M → ∞} V^♭([-M, M]^K)`: the function is nondecreasing in `M`, and its supremum is `V_K`
(`four_batched`). -/
theorem four_batched_tendsto
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y) :
    Filter.Tendsto
      (fun M : ℝ ↦ Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y
        (Set.univ.pi fun _ ↦ Set.Icc (-M) M))
      Filter.atTop (nhds (Incognita.StochasticBandits.LimitGame.value α)) := by
  have hmono : Monotone fun M : ℝ ↦ batchedValueOn α P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) :=
    fun M M' h ↦ batchedValueOn_mono P U Y
      (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc (neg_le_neg h) h)
  have hsup : value α = ⨆ M : ℝ, batchedValueOn α P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) := by
    rw [(four_batched P U Y hM).2]
    refine le_antisymm (iSup_mono fun M ↦ iSup_const_le) (iSup_le fun M ↦ ?_)
    exact (hmono (le_max_left M 1)).trans
      (le_iSup₂_of_le (max M 1) (lt_max_of_lt_right one_pos) le_rfl)
  rw [hsup]
  exact tendsto_atTop_iSup hmono

/-- [INC-P001, Corollary `cor:g-cont`] Let `H ⊂ ℝ^K` be compact and `Π` a Borel probability on
`ℝ^K` with `∫ spr(h) Π(dh) < ∞`. Then `V^♭(H) = V_K(H)` is the infimum of `sup_{h ∈ H} r(π, h)`
over the batched policies with continuous rules, and `B_K(Π)` the infimum of `∫ r(π, h) Π(dh)`.
As in the paper's proof: `four_batched`, and both infima are squeezed between Step 1 and Step 2. -/
theorem batched_continuous_values
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (H : Set (α → ℝ)) (hH : IsCompact H)
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior]
    (hprior : ∫⁻ h, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂prior < ⊤) :
    Incognita.StochasticBandits.LimitGame.batchedValueOn α P U Y H =
      Incognita.StochasticBandits.LimitGame.valueOn α H ∧
    Incognita.StochasticBandits.LimitGame.valueOn α H =
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (_ : π.IsBatchedContinuous),
        ⨆ h ∈ H, π.risk P U Y h ∧
    Incognita.StochasticBandits.LimitGame.bayesValue α prior =
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (_ : π.IsBatchedContinuous),
        ∫⁻ h, π.risk P U Y h ∂prior :=
  ⟨batchedValueOn_eq_valueOn hM hH,
    le_antisymm (valueOn_le_iInf_iSup_risk hM _ H) (iInf_iSup_risk_le_valueOn hM hH),
    le_antisymm (bayesValue_le_iInf_lintegral_risk hM _ prior)
      (iInf_lintegral_risk_le_bayesValue hM prior hprior)⟩

end Incognita.P001
