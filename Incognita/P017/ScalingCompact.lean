/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P017.ScalingRescale

/-! # P017, `lem:scaling`(iv): compactness of the policies on the half-line

The proof of the frozen statement `Incognita.Statements.P017.scaling_compact` [INC-P017, Lemma
`lem:scaling`(iv)].

The paper extracts, by a diagonal argument, a subsequence whose restrictions to every `[0, L]`
converge, and glues the limits by Kolmogorov's extension theorem. Here Prokhorov's theorem is
applied once, on the space of the paths on `[0, ∞)`: a set of paths is compact when its restrictions
to every `[0, n]` are in compact sets (`isCompact_iInter_preimage_rescaleMap`), so `𝒲_∞` is tight
because `𝒲` is (`exists_isCompact_measure_compl_le_halfLine`). No extension theorem is needed: the
limit is a law on `[0, ∞)`, and it is a policy by `isHalfLinePolicy_of_rescaleHalfLine`.

## Main statements

* `continuous_rescaleMap`, `tendsto_rescaleHalfLine`: the change of unit is weakly continuous.
* `exists_isCompact_measure_compl_le_halfLine`: `𝒲_∞` is tight.
* `exists_tendsto_halfLine`: `𝒲_∞` is weakly sequentially compact.
* `Incognita.P017.scaling_compact` [INC-P017, Lemma `lem:scaling`(iv)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- The change of the unit of time is continuous for the compact-open topologies. -/
lemma continuous_rescaleMap {α S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (r : ℝ)
    (f : C(S, T)) : Continuous (rescaleMap (α := α) r f) := by
  have h : ∀ c : ℝ, Continuous fun x : C(T, α → ℝ) ↦ c • x.comp f := fun c ↦
    (ContinuousMap.continuous_precomp f).const_smul c
  exact ((h _).comp continuous_fst).prodMk ((h _).comp continuous_snd)

/-- If the restrictions to `[0, L]` of the paths `x ∘ (L ·)`, multiplied by `c ≠ 0`, converge along
a filter, then so do the restrictions of `x` to any set `s ⊆ [0, L]`. -/
lemma exists_tendsto_restrict {ι E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousConstSMul ℝ E] {l : Filter ι} {F : ι → C(ℝ≥0, E)} {L : ℝ≥0} (hL : 0 < L) {c : ℝ}
    (hc : c ≠ 0) {y : C(I, E)}
    (hy : Tendsto (fun i ↦ c • (F i).comp (unitToHalfLine L)) l (𝓝 y)) {s : Set ℝ≥0}
    (hs : ∀ u ∈ s, u ≤ L) : ∃ f, Tendsto (fun i ↦ (F i).restrict s) l (𝓝 f) := by
  -- the inverse `u ↦ u / L` of the change of time, on `s`
  let g : C(s, I) := ⟨fun u ↦ Set.projIcc 0 1 zero_le_one (((u : ℝ≥0) : ℝ) / L), by fun_prop⟩
  have hg : ∀ u : s, unitToHalfLine L (g u) = u := fun u ↦ by
    have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 hL
    refine NNReal.coe_injective ?_
    have hmem : ((u : ℝ≥0) : ℝ) / L ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (NNReal.coe_le_coe.2 (hs u u.property)) hL'.le⟩
    rw [coe_unitToHalfLine]
    simp only [g, ContinuousMap.coe_mk, Set.projIcc_of_mem _ hmem]
    exact mul_div_cancel₀ _ hL'.ne'
  refine ⟨c⁻¹ • y.comp g, ?_⟩
  have h := (((ContinuousMap.continuous_precomp g).tendsto y).comp hy).const_smul c⁻¹
  refine h.congr fun i ↦ ?_
  ext u
  simp [hg, smul_smul, hc]

section Paths

variable {α : Type*}

/-- A set of paths `(X, τ)` on `[0, ∞)` whose restrictions to every `[0, n]`, brought to `[0, 1]`,
are in compact sets is compact. -/
lemma isCompact_iInter_preimage_rescaleMap {K : ℕ → Set (Omega α)} (hK : ∀ n, IsCompact (K n)) :
    IsCompact (⋂ n : ℕ,
      rescaleMap (α := α) ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)) ⁻¹' K n) := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n ↦ by positivity
  have hclosed : IsClosed (⋂ n : ℕ,
      rescaleMap (α := α) ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)) ⁻¹' K n) :=
    isClosed_iInter fun n ↦ (hK n).isClosed.preimage (continuous_rescaleMap _ _)
  refine isCompact_iff_ultrafilter_le_nhds.2 fun F hF ↦ ?_
  -- along the ultrafilter, every restriction converges
  have hlim : ∀ n : ℕ, ∃ y : Omega α, Tendsto
      (rescaleMap (α := α) ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1))) F (𝓝 y) := fun n ↦ by
    obtain ⟨y, -, hy⟩ := (hK n).ultrafilter_le_nhds
      (F.map (rescaleMap (α := α) ((n + 1 : ℝ≥0) : ℝ) (unitToHalfLine (n + 1)))) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact mem_of_superset (le_principal_iff.1 hF) (Set.iInter_subset _ n))
    exact ⟨y, hy⟩
  -- so both paths converge on the compact sets
  have hbdd : ∀ s : Set ℝ≥0, IsCompact s → ∃ n : ℕ, ∀ u ∈ s, u ≤ (n + 1 : ℝ≥0) := fun s hs ↦ by
    obtain ⟨b, hb⟩ := hs.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ⟨n, fun u hu ↦ (hb hu).trans (hn.trans (le_add_of_nonneg_right zero_le_one))⟩
  have hs0 : ∀ n : ℕ, (√((n + 1 : ℝ≥0) : ℝ))⁻¹ ≠ 0 := fun n ↦
    inv_ne_zero (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hpos n))).ne'
  have hn0 : ∀ n : ℕ, ((n + 1 : ℝ≥0) : ℝ)⁻¹ ≠ 0 := fun n ↦
    inv_ne_zero (NNReal.coe_pos.2 (hpos n)).ne'
  obtain ⟨x, hx⟩ := (ContinuousMap.exists_tendsto_compactOpen_iff_forall
      (l := (F : Filter (OmegaHalfLine α))) fun ω : OmegaHalfLine α ↦ ω.1).2 fun s hs ↦ by
    obtain ⟨n, hn⟩ := hbdd s hs
    obtain ⟨y, hy⟩ := hlim n
    exact exists_tendsto_restrict (hpos n) (hs0 n) ((continuous_fst.tendsto y).comp hy) hn
  obtain ⟨a, ha⟩ := (ContinuousMap.exists_tendsto_compactOpen_iff_forall
      (l := (F : Filter (OmegaHalfLine α))) fun ω : OmegaHalfLine α ↦ ω.2).2 fun s hs ↦ by
    obtain ⟨n, hn⟩ := hbdd s hs
    obtain ⟨y, hy⟩ := hlim n
    exact exists_tendsto_restrict (hpos n) (hn0 n) ((continuous_snd.tendsto y).comp hy) hn
  have hF' : (F : Filter (OmegaHalfLine α)) ≤ 𝓝 (x, a) := by
    exact tendsto_id'.1 (hx.prodMk_nhds ha)
  exact ⟨(x, a), hclosed.mem_of_tendsto (f := id) hF' (le_principal_iff.1 hF), hF'⟩

/-- `Q ↦ Q^{[t]}` is weakly continuous on `[0, ∞)`, along sequences. -/
lemma tendsto_rescaleHalfLine [Finite α] {Qs : ℕ → ProbabilityMeasure (OmegaHalfLine α)}
    {Q : ProbabilityMeasure (OmegaHalfLine α)} (h : Tendsto Qs atTop (𝓝 Q)) (t : ℝ≥0) :
    Tendsto (fun n ↦ (Qs n).map (rescaleMap (α := α) (t : ℝ) (unitToHalfLine t))) atTop
      (𝓝 (Q.map (rescaleMap (α := α) (t : ℝ) (unitToHalfLine t)))) := by
  have := Fintype.ofFinite α
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qs Q h (continuous_rescaleMap _ _)

variable [Fintype α] [DecidableEq α]

/-- **Tightness** of `𝒲_∞`: for every `ε > 0` there is a compact set `K` of paths on `[0, ∞)` with
`Q(Kᶜ) ≤ ε` for every `Q ∈ 𝒲_∞`. -/
lemma exists_isCompact_measure_compl_le_halfLine {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (OmegaHalfLine α), IsCompact K ∧
      ∀ Q : Measure (OmegaHalfLine α), IsHalfLinePolicy α Q → Q Kᶜ ≤ ε := by
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose K hK hKQ using fun n ↦ Incognita.P001.exists_isCompact_measure_compl_le (α := α) (hδ n)
  refine ⟨_, isCompact_iInter_preimage_rescaleMap hK, fun Q hQ ↦ ?_⟩
  rw [Set.compl_iInter]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun n ↦ ?_).trans hδε.le)
  rw [← Set.preimage_compl, ← Measure.map_apply (measurable_rescaleMap _ _)
    (hK n).isClosed.measurableSet.compl]
  exact hKQ n _ (isLimitPolicy_rescaleHalfLine hQ (by positivity))

/-- **Compactness of `𝒲_∞`**: every sequence in `𝒲_∞` has a subsequence that converges weakly, on
the space of paths on `[0, ∞)`, to a policy of `𝒲_∞` (Prokhorov's theorem). -/
lemma exists_tendsto_halfLine [Nontrivial α] (P : ℕ → ProbabilityMeasure (OmegaHalfLine α))
    (hP : ∀ n, IsHalfLinePolicy α (P n : Measure _)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ProbabilityMeasure (OmegaHalfLine α),
      IsHalfLinePolicy α (Q : Measure _) ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) := by
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (OmegaHalfLine α)) :
      Measure (OmegaHalfLine α)) | μ ∈ Set.range P} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
    obtain ⟨K, hK, hKQ⟩ := exists_isCompact_measure_compl_le_halfLine (α := α) hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hKQ _ (hP n)
  obtain ⟨Q, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    fun n ↦ subset_closure ⟨n, rfl⟩
  exact ⟨φ, hφ, Q, isHalfLinePolicy_of_rescaleHalfLine fun n ↦
    Incognita.P001.isLimitPolicy_of_tendsto (tendsto_rescaleHalfLine hlim _)
      fun m ↦ isLimitPolicy_rescaleHalfLine (hP (φ m)) (by positivity), hlim⟩

end Paths

/-- [INC-P017, Lemma `lem:scaling`(iv)] Every sequence `(Q_n)` in `𝒲_∞` has a subsequence for which
there is `Q ∈ 𝒲_∞` with `r_t(Q_n, h) → r_t(Q, h)` for all `t > 0` and `h ∈ ℝ^K`. The subsequence
converges weakly on the space of paths on `[0, ∞)` (Prokhorov's theorem), and the risks converge by
the continuity of the risk for a known horizon [INC-P001, Lemma `lem:g-cont`]. -/
theorem scaling_compact
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Qs : ℕ → MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α))
    (hQs : ∀ n, Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α (Qs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
        Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
        ∀ t : NNReal, 0 < t → ∀ h : α → ℝ,
          Filter.Tendsto
            (fun n ↦ Incognita.StochasticBandits.LimitGame.riskAt (Qs (φ n)) h t) Filter.atTop
            (nhds (Incognita.StochasticBandits.LimitGame.riskAt Q h t)) := by
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ :=
    exists_tendsto_halfLine (fun n ↦ ⟨Qs n, (hQs n).isProbabilityMeasure⟩) hQs
  refine ⟨φ, hφ, Q, hQ, fun t ht h ↦ ?_⟩
  simp_rw [riskAt_eq_mul_risk_rescaleHalfLine ht]
  exact ENNReal.Tendsto.const_mul (Incognita.P001.tendsto_risk
    (fun n ↦ isLimitPolicy_rescaleHalfLine (hQs (φ n)) ht) (isLimitPolicy_rescaleHalfLine hQ ht)
    (tendsto_rescaleHalfLine hlim t) tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top)

end Incognita.P017
