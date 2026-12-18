/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Escape
public import Incognita.P005.Mixture
public import Incognita.P005.Strict

/-! # P005, `prop:regularity` and `cor:largegap`: regularity of `𝒦`

Proofs of the frozen statements `Incognita.Statements.P005.kinf_lowerSemicontinuous`,
`kinf_continuous_level`, `kinf_pos` ([INC-P005, Proposition `prop:regularity`]) and
`kinf_large_gap` ([INC-P005, Corollary `cor:largegap`]), following the paper.

The three items of `prop:regularity` share one step (`exists_subseq_of_kinf_lt`): if
`𝒦(P_n, μ_n) < b_n` with `b_n → β`, `P_n → P` weakly, `P` not a Dirac mass and `(μ_n)` bounded
below, then `lem:repr` and `lem:strict`(a) give `c_n ≥ μ_n` and `s_n > 0` with
`𝒦_𝒢(τ_{c_n, s_n} P_n) < b_n`, and the escape lemma (`lem:escape`) gives either
`𝒦_∞(κ) ≤ β`, or a limit point `(c, s)` of `(c_n, s_n)`, `s > 0`, with `𝒦_𝒢(τ_{c, s} P) ≤ β`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `lem:repr` with `lem:strict`(a): if `𝒦(P, μ) < b`, some `c ≥ μ` and `s > 0` have
`𝒦_𝒢(τ_{c, s} P) < b`. -/
lemma exists_normalisedKinf_lt {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {μ : ℝ} {b : ℝ≥0∞} (h : LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ < b) :
    ∃ c, μ ≤ c ∧ ∃ s, 0 < s ∧ normalisedKinf κ (P.map fun x ↦ (x - c) / s) < b := by
  rw [(kinf_eq_normalised hκ P μ).2.2] at h
  simpa only [iInf_lt_iff, Set.mem_Ici, Set.mem_Ioi, exists_prop] using h

/-- `lem:repr` with `lem:strict`(a): `𝒦(P, μ) ≤ 𝒦_𝒢(τ_{c, s} P)` for `c ≥ μ` and `s > 0`. -/
lemma kinf_le_normalisedKinf {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P]
    {μ c s : ℝ} (hc : μ ≤ c) (hs : 0 < s) :
    LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ ≤
      normalisedKinf κ (P.map fun x ↦ (x - c) / s) := by
  rw [(kinf_eq_normalised hκ P μ).2.2]
  exact (iInf₂_le c (Set.mem_Ici.2 hc)).trans (iInf₂_le s (Set.mem_Ioi.2 hs))

/-- The step shared by the three items of `prop:regularity`: the escape lemma applied to
near-optimal normalisations. If `P_n → P` weakly, `P` is not a Dirac mass, `(μ_n)` is bounded
below and `𝒦(P_n, μ_n) < b_n → β`, then either `𝒦_∞(κ) ≤ β`, or there are `c_n ≥ μ_n`, a
subsequence `φ` and `(c, s)`, `s > 0`, with `c_{φ n} → c` and `𝒦_𝒢(τ_{c, s} P) ≤ β`. -/
lemma exists_subseq_of_kinf_lt {κ : ℝ} (hκ : 1 < κ) {P : ProbabilityMeasure ℝ}
    (hPdirac : ∀ x : ℝ, (P : Measure ℝ) ≠ Measure.dirac x) {Pseq : ℕ → ProbabilityMeasure ℝ}
    (hPseq : Tendsto Pseq atTop (𝓝 P)) {μseq : ℕ → ℝ} (hμ : BddBelow (Set.range μseq))
    {b : ℕ → ℝ≥0∞} {β : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 β))
    (hlt : ∀ n, LMLExplore.Bandits.dInf (kurtosisLaws κ) (Pseq n : Measure ℝ) (μseq n) < b n) :
    ENNReal.ofReal (kurtKinfInfty κ) ≤ β ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ, (∀ n, μseq n ≤ c n) ∧ ∃ c₀ s₀ : ℝ, 0 < s₀ ∧
        Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧
        normalisedKinf κ ((P : Measure ℝ).map fun x ↦ (x - c₀) / s₀) ≤ β := by
  choose c hc s hs hcs using fun n ↦ exists_normalisedKinf_lt hκ (Pseq n : Measure ℝ) (hlt n)
  obtain ⟨m, hm⟩ := hμ
  have hcb : BddBelow (Set.range c) :=
    ⟨m, by rintro _ ⟨n, rfl⟩; exact (hm ⟨n, rfl⟩).trans (hc n)⟩
  obtain ⟨φ, hφ, h⟩ := escape hκ hPdirac hPseq hs hcb
  have hlim : liminf (fun n ↦ normalisedKinf κ
      ((Pseq (φ n) : Measure ℝ).map fun x ↦ (x - c (φ n)) / s (φ n))) atTop ≤ β := by
    rw [← (hb.comp hφ.tendsto_atTop).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ (hcs (φ n)).le)
  rcases h with ⟨c₀, s₀, hs₀, hcs₀, hle⟩ | hle
  · exact Or.inr ⟨φ, hφ, c, hc, c₀, s₀, hs₀, (continuous_fst.tendsto _).comp hcs₀,
      hle.trans hlim⟩
  · exact Or.inl (hle.trans hlim)

/-- [INC-P005, Proposition `prop:regularity`(i)] Let `κ > 1`, let `P` be a law with
`∫ x⁴ dP < ∞` that is not a Dirac mass, and let `μ ∈ ℝ`. For every sequence `(P_n, μ_n)` with
`P_n → P` weakly and `μ_n → μ`, `liminf_n 𝒦(P_n, μ_n) ≥ 𝒦(P, μ)`.

If `liminf_n 𝒦(P_n, μ_n) < b < 𝒦(P, μ)`, then `𝒦(P_n, μ_n) < b` along a subsequence, and
`exists_subseq_of_kinf_lt` gives either `𝒦(P, μ) ≤ 𝒦_∞(κ) ≤ b` (`prop:kinfty`(ii)) or
`𝒦(P, μ) ≤ 𝒦_𝒢(τ_{c, s} P) ≤ b` with `c ≥ μ`: both contradict `b < 𝒦(P, μ)`. -/
theorem kinf_lowerSemicontinuous {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.ProbabilityMeasure ℝ}
    (hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) (P : MeasureTheory.Measure ℝ))
    (hPdirac : ∀ x : ℝ, (P : MeasureTheory.Measure ℝ) ≠ MeasureTheory.Measure.dirac x) (μ : ℝ)
    {Pseq : ℕ → MeasureTheory.ProbabilityMeasure ℝ} {μseq : ℕ → ℝ}
    (hPseq : Filter.Tendsto Pseq Filter.atTop (nhds P))
    (hμseq : Filter.Tendsto μseq Filter.atTop (nhds μ)) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P : MeasureTheory.Measure ℝ) μ ≤
      Filter.liminf (fun n ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (Pseq n : MeasureTheory.Measure ℝ) (μseq n)) Filter.atTop := by
  by_contra! hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  obtain ⟨ψ, hψ, hψb⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt
    (by isBoundedDefault) hb1)
  have hμψ : Tendsto (fun n ↦ μseq (ψ n)) atTop (𝓝 μ) := hμseq.comp hψ.tendsto_atTop
  rcases exists_subseq_of_kinf_lt hκ hPdirac (hPseq.comp hψ.tendsto_atTop) hμψ.bddBelow_range
      tendsto_const_nhds hψb with hle | ⟨φ, hφ, c, hc, c₀, s₀, hs₀, hc₀, hle⟩
  · exact (hb2.trans_le ((kinf_le_kinfInfty hκ _ hP4 μ).trans hle)).false
  · have hμc : μ ≤ c₀ :=
      le_of_tendsto_of_tendsto' (hμψ.comp hφ.tendsto_atTop) hc₀ fun n ↦ hc (φ n)
    exact (hb2.trans_le ((kinf_le_normalisedKinf hκ _ hμc hs₀).trans hle)).false

/-- `prop:regularity`(i) at a fixed law, in the level: `𝒦(P, ·)` is continuous from the left. -/
lemma kinf_continuousWithinAt_Iic {κ : ℝ} (hκ : 1 < κ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP4 : Integrable (fun x ↦ x ^ 4) P) (hPdirac : ∀ x : ℝ, P ≠ Measure.dirac x) (μ : ℝ) :
    ContinuousWithinAt (fun μ' ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ')
      (Set.Iic μ) μ := by
  have hmono := (kinf_mono_rightContinuous hκ P).1
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨μ', hμ', hb'⟩ : ∃ μ' < μ, b < LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ' := by
      by_contra! hall
      have hseq : Tendsto (fun n : ℕ ↦ μ - 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h := kinf_lowerSemicontinuous hκ (P := ⟨P, inferInstance⟩) hP4 hPdirac μ
        (Pseq := fun _ ↦ ⟨P, inferInstance⟩) tendsto_const_nhds hseq
      have hle : liminf (fun n : ℕ ↦ LMLExplore.Bandits.dInf (kurtosisLaws κ) P
          (μ - 1 / ((n : ℝ) + 1))) atTop ≤ b :=
        liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hall _ (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
      exact (hb.trans_le (h.trans hle)).false
    filter_upwards [Ioc_mem_nhdsLE hμ'] with x hx
    exact hb'.trans_le (hmono hx.1.le)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hmono hx).trans_lt hb

/-- [INC-P005, Proposition `prop:regularity`(ii)] Let `κ > 1` and let `P` be a law with
`∫ x⁴ dP < ∞` that is not a Dirac mass. Then `μ' ↦ 𝒦(P, μ')` is continuous on `ℝ` and
`lim_{μ' → ∞} 𝒦(P, μ') = 𝒦_∞(κ)`.

Continuity: right-continuity is `lem:strict`(a), left-continuity is (i) with `P_n = P`
(`kinf_continuousWithinAt_Iic`). The limit: `𝒦(P, ·) ≤ 𝒦_∞(κ)` (`prop:kinfty`(ii)); if
`𝒦(P, ·) ≤ b < b' < 𝒦_∞(κ)` everywhere, `exists_subseq_of_kinf_lt` at the levels `μ_n = n` gives
`𝒦_∞(κ) ≤ b'` or a convergent sequence `c_{φ n} ≥ φ n`, both impossible. -/
theorem kinf_continuous_level {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hPdirac : ∀ x : ℝ, P ≠ MeasureTheory.Measure.dirac x) :
    Continuous
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ') ∧
      Filter.Tendsto
        (fun μ' ↦ LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ')
        Filter.atTop (nhds (ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ))) := by
  have hmono := (kinf_mono_rightContinuous hκ P).1
  refine ⟨continuous_iff_continuousAt.2 fun μ ↦ continuousAt_iff_continuous_left_right.2
    ⟨kinf_continuousWithinAt_Iic hκ P hP4 hPdirac μ, (kinf_mono_rightContinuous hκ P).2 μ⟩,
    tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall fun μ ↦
      (kinf_le_kinfInfty hκ P hP4 μ).trans_lt hb⟩⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, b < LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ₀ := by
    by_contra! hall
    obtain ⟨b', hb', hb'K⟩ := exists_between hb
    rcases exists_subseq_of_kinf_lt hκ (P := ⟨P, inferInstance⟩) hPdirac
        (Pseq := fun _ ↦ ⟨P, inferInstance⟩) tendsto_const_nhds (μseq := fun n : ℕ ↦ (n : ℝ))
        ⟨0, by rintro _ ⟨n, rfl⟩; exact Nat.cast_nonneg n⟩ tendsto_const_nhds
        (fun n ↦ (hall _).trans_lt hb') with hle | ⟨φ, hφ, c, hc, c₀, -, -, hc₀, -⟩
    · exact (hb'K.trans_le hle).false
    · refine not_tendsto_nhds_of_tendsto_atTop ?_ c₀ hc₀
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      exact (Nat.cast_le.2 (hφ.id_le n)).trans (hc (φ n))
  filter_upwards [eventually_ge_atTop μ₀] with μ hμ
  exact hμ₀.trans_le (hmono hμ)

/-- [INC-P005, Proposition `prop:regularity`(iii)] Let `κ > 1`, let `P` be a law with
`∫ x⁴ dP < ∞` that is not a Dirac mass, and let `μ ∈ ℝ`. If `μ > m(P)`, then `𝒦(P, μ) > 0`.

If `𝒦(P, μ) = 0`, `exists_subseq_of_kinf_lt` with `b_n = 1/(n+1)` gives either `𝒦_∞(κ) ≤ 0`, false,
or `c ≥ μ` and `s > 0` with `𝒦_𝒢(τ_{c, s} P) = 0`; the infimum is attained (`lem:lsc`), so
`τ_{c, s} P ∈ 𝒢`, and `lem:G`(b) gives `m(P) = c ≥ μ`. The paper's hypothesis `∫ x⁴ dP < ∞` is not
used. -/
theorem kinf_pos {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (_hP4 : MeasureTheory.Integrable (fun x ↦ x ^ 4) P)
    (hPdirac : ∀ x : ℝ, P ≠ MeasureTheory.Measure.dirac x) {μ : ℝ} (hμ : ∫ x, id x ∂P < μ) :
    0 < LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ := by
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have hb : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rcases exists_subseq_of_kinf_lt hκ (P := ⟨P, inferInstance⟩) hPdirac
      (Pseq := fun _ ↦ ⟨P, inferInstance⟩) tendsto_const_nhds (μseq := fun _ ↦ μ)
      ⟨μ, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩ hb
      (fun n ↦ by
        change LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ < _
        rw [h0]
        exact ENNReal.ofReal_pos.2 (by positivity))
      with hle | ⟨φ, -, c, hc, c₀, s₀, hs₀, hc₀, hle⟩
  · exact (ENNReal.ofReal_pos.2 (kurtKinfInfty_pos hκ)).not_ge hle
  · have hμc : μ ≤ c₀ := ge_of_tendsto' hc₀ fun n ↦ hc (φ n)
    obtain ⟨Q, hQ, hKL⟩ := exists_klDiv_eq_normalisedKinf hκ (P.map fun x ↦ (x - c₀) / s₀)
    have hle' : normalisedKinf κ (P.map fun x ↦ (x - c₀) / s₀) = 0 := nonpos_iff_eq_zero.1 hle
    have := hQ.1
    rw [hle', klDiv_eq_zero_iff] at hKL
    have hmem := ((kurtosisLaws_iff_normalised hκ P c₀).1.2 ⟨s₀, hs₀, hKL ▸ hQ⟩).2
    linarith

/-- [INC-P005, Corollary `cor:largegap`] Let `κ > 1` and `P ∈ 𝓗_κ`, with mean `m` and standard
deviation `σ`, and let `P₀ = τ_{m,σ} P`. Then `𝒦(P, m + Δ) = 𝒦(P₀, Δ/σ)` for every `Δ`, and
`Δ ↦ 𝒦(P, m + Δ)` is continuous, non-decreasing, `0` for `Δ ≤ 0`, positive for `Δ > 0`, and tends
to `𝒦_∞(κ)`: `lem:G`(d) for the identity, `lem:strict`(a) for the monotonicity and the zero, and
`prop:regularity`(ii)–(iii), since `P` has a finite fourth moment and is not a Dirac mass. -/
theorem kinf_large_gap {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    {m σ : ℝ} (hm : m = ∫ x, id x ∂P) (hσ : σ = √(ProbabilityTheory.variance id P)) :
    (∀ Δ : ℝ, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ) =
      LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (P.map fun x ↦ (x - m) / σ) (Δ / σ)) ∧
      Continuous (fun Δ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ)) ∧
      Monotone (fun Δ ↦
        LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ)) ∧
      (∀ Δ ≤ 0, LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ) =
        0) ∧
      (∀ Δ > 0, 0 < LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P
        (m + Δ)) ∧
      Filter.Tendsto (fun Δ ↦
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P (m + Δ))
        Filter.atTop (nhds (ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ))) := by
  have := hP.1
  have hP4 := hP.2.1
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 hP.2.2.1
  have hPdirac : ∀ x : ℝ, P ≠ Measure.dirac x := fun x hx ↦
    dirac_not_mem_kurtosisLaws κ x (hx ▸ hP)
  have hcont := kinf_continuous_level hκ P hP4 hPdirac
  have hmono := (kinf_mono_rightContinuous hκ P).1
  refine ⟨fun Δ ↦ ?_, hcont.1.comp (continuous_const.add continuous_id),
    hmono.comp fun _ _ h ↦ add_le_add_right h m, fun Δ hΔ ↦ ?_,
    fun Δ hΔ ↦ kinf_pos hκ P hP4 hPdirac (by rw [← hm]; linarith),
    hcont.2.comp (tendsto_atTop_add_const_left _ m tendsto_id)⟩
  · have h := kinf_affine hκ (P.map fun x ↦ (x - m) / σ) m σ hσ0 (Δ / σ)
    rwa [map_normalise_map_affine P m hσ0.ne', mul_div_cancel₀ _ hσ0.ne'] at h
  · rw [(kinf_eq_kinf_ge hκ P).1]
    refine le_antisymm ((iInf₂_le P ⟨hP, ?_⟩).trans_eq (klDiv_self P)) bot_le
    rw [← hm]
    linarith

end Incognita.P005
