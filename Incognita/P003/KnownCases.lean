/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.Drift
public import Incognita.P003.KLNeg
public import Incognita.P003.Mixture
public import Incognita.P003.SourceData
public import Incognita.P003.SourceIgnoring
public import Incognita.P003.Wald

/-! # P003: the verified statements on known cases

Checks of [INC-P003] on cases with a known answer: the frozen statements of the paper, used
through their proofs `Incognita.P003.<name>` (whose types are exactly those of
`Incognita.Statements.P003.<name>`), are instantiated on cases whose answer is known independently,
and the instances are proved.

* `wald_lintegral_constSize`: [INC-P003, Lemma `lem:wald`] at deterministic sizes `N' ≡ n`:
  `E[∑_{j < n_k} φ(X'_{k,j})] = n_k ∫ φ dν'_k`, the value that linearity of the integral gives
  independently (`lintegral_sum_range_const`).
* `source_kl_single`: [INC-P003, Proposition `prop:source-kl`] when the source is one value of one
  arm `a₀` (`N' ≡ 𝟏_{a₀}`): `KL(P^D_{ν'}, P^D_{ν₂'}) = KL(ν'_{a₀}, ν₂'_{a₀})`, the divergence of the
  law of one sample, computed independently by the data-processing inequality in both directions
  (`klDiv_sourceLaw_single`).
* `kl_neg_self`: [INC-P003, Lemma `lem:kl-neg`] at `Q = P`: the two integrals of the positive and
  negative parts of `log (dP/dP)` are `0` (independently: `llr P P = 0` `P`-a.e.,
  `lintegral_llr_parts_self`), and their difference is `KL(P, P) = 0`.
* `drift_all_pairs_one`: [INC-P003, Proposition `prop:drift` (d)] at `L = 𝟏`: since the means lie in
  `[0, 1]`, `𝒫_𝟏` is every pair, and `Drift_𝟏` fails for some pair (independently: the pair
  `(δ_1, δ_0)`, `TransferBandits.not_driftBound_dirac_one_zero`).
* `lintegral_sourceCount_constSize`: [INC-P003, Lemma `lem:mixture`] at deterministic sizes: the
  expected size of an arm under the law of the game is `n_a`.
* `ofAlgorithm_ucb_isConsistent`: [INC-P003, Proposition `prop:witness`] on LML's UCB with
  `c > 1/2`, consistent on `𝒫^K` [ACF02] (to be checked): its source-ignoring learner is in every
  `𝒞_L`, a second witness besides KL-UCB (`exists_isConsistent`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P003.KnownCases

variable {α : Type*} [MeasurableSpace α]

/-! ### `lem:wald` at deterministic sizes -/

/-- **Known value** (linearity of the integral): for a deterministic number `m` of values of arm
`k`, `E_{ν'}[∑_{j < m} φ(X'_{k,j})] = m ∫ φ dν'_k`, since every `X'_{k,j}` has law `ν'_k`. -/
lemma lintegral_sum_range_const (ν' : Kernel α ℝ) [IsMarkovKernel ν'] (k : α) (m : ℕ)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ Finset.range m, φ (ω.2 k j) ∂(sourceMeasure ν') = m * ∫⁻ x, φ x ∂(ν' k) := by
  rw [lintegral_finsetSum _ fun j _ ↦ by fun_prop]
  have hj : ∀ j, ∫⁻ ω, φ (ω.2 k j) ∂(sourceMeasure ν') = ∫⁻ x, φ x ∂(ν' k) := fun j ↦ by
    rw [← map_eval_sourceMeasure ν' k j, lintegral_map hφ (by fun_prop)]
  simp only [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Known case** [INC-P003, Lemma `lem:wald`] at the size rule `N' ≡ n`
(`Incognita.P003.wald_lintegral` with `Incognita.P003.constSize_isSizeRule`):
`E_{ν'}[∑_{j < n_k} φ(X'_{k,j})] = n_k ∫ φ dν'_k`, the value of `lintegral_sum_range_const`. -/
lemma wald_lintegral_constSize [Fintype α] (hK : 2 ≤ Fintype.card α) {ν' : Kernel α ℝ}
    (hν' : ν' ∈ unitBandits α) (n : α → ℕ) (k : α) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ Finset.range (constSize n ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
      n k * ∫⁻ x, φ x ∂(ν' k) := by
  have : IsMarkovKernel ν' := hν'.1
  rw [Incognita.P003.wald_lintegral hK (Incognita.P003.constSize_isSizeRule hK n) hν' k hφ]
  simp [constSize]

/-- [INC-P003, Lemma `lem:wald`] at `N' ≡ n` agrees with linearity: the frozen instance
`wald_lintegral_constSize` and the independent computation `lintegral_sum_range_const` give the same
value. -/
lemma wald_lintegral_constSize_eq_linearity [Fintype α] (hK : 2 ≤ Fintype.card α)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (n : α → ℕ) (k : α) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω, ∑ j ∈ Finset.range (constSize n ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
      ∫⁻ ω, ∑ j ∈ Finset.range (n k), φ (ω.2 k j) ∂(sourceMeasure ν') := by
  have : IsMarkovKernel ν' := hν'.1
  rw [wald_lintegral_constSize hK hν' n k hφ, lintegral_sum_range_const ν' k (n k) hφ]

/-! ### `prop:source-kl` with one value of one arm -/

/-- A measurable map with a measurable left inverse preserves the divergence (the data-processing
inequality in both directions). -/
private lemma klDiv_map_of_leftInverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {e : X → Y} {g : Y → X}
    (he : Measurable e) (hg : Measurable g) (hge : ∀ x, g (e x) = x) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν he) ?_
  have hid : ∀ ρ : Measure X, (ρ.map e).map g = ρ := fun ρ ↦ by
    rw [Measure.map_map hg he]
    simp [Function.comp_def, hge]
  calc klDiv μ ν = klDiv ((μ.map e).map g) ((ν.map e).map g) := by rw [hid, hid]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le _ _ hg

variable [DecidableEq α]

omit [MeasurableSpace α] in
/-- The source data of `N' ≡ 𝟏_{a₀}` (one value of the arm `a₀`): the sizes `𝟏_{a₀}`, and the
value `X'_{a₀,0}` at the place `(a₀, 0)`, `0` elsewhere. -/
private lemma sourceData_single (a₀ : α) (ω : SourceSpace α) :
    sourceData (constSize fun a ↦ if a = a₀ then 1 else 0) ω =
      ((fun a ↦ if a = a₀ then 1 else 0), fun a j ↦ if a = a₀ ∧ j = 0 then ω.2 a₀ 0 else 0) := by
  simp only [sourceData, constSize]
  refine Prod.ext rfl (funext fun a ↦ funext fun j ↦ ?_)
  by_cases ha : a = a₀
  · subst ha
    rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hj]
    · simp [hj.ne', Nat.not_lt.mpr hj]
  · simp [ha]

omit [MeasurableSpace α] in
private lemma measurable_single_embed (a₀ : α) :
    Measurable fun x : ℝ ↦ (((fun a ↦ if a = a₀ then 1 else 0) : α → ℕ),
      fun (a : α) (j : ℕ) ↦ if a = a₀ ∧ j = 0 then x else 0) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases h : a = a₀ ∧ j = 0
  · simp only [h, and_self, ↓reduceIte]
    exact measurable_id
  · simp only [h, ↓reduceIte]
    exact measurable_const

/-- **Known value**: with one value of the arm `a₀` (`N' ≡ 𝟏_{a₀}`), the source data is the image of
`X'_{a₀,0}` by a measurable map with a measurable left inverse, so
`KL(P^D_{ν',N'}, P^D_{ν₂',N'}) = KL(ν'_{a₀}, ν₂'_{a₀})`: the divergence of the law of one sample.
Proved without the frozen statements. -/
lemma klDiv_sourceLaw_single (ν' ν₂' : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν₂']
    (a₀ : α) :
    klDiv (sourceLaw ν' (constSize fun a ↦ if a = a₀ then 1 else 0))
        (sourceLaw ν₂' (constSize fun a ↦ if a = a₀ then 1 else 0)) =
      klDiv (ν' a₀) (ν₂' a₀) := by
  have hdata : sourceData (constSize fun a ↦ if a = a₀ then 1 else 0) =
      (fun x : ℝ ↦ (((fun a ↦ if a = a₀ then 1 else 0) : α → ℕ),
        fun (a : α) (j : ℕ) ↦ if a = a₀ ∧ j = 0 then x else 0)) ∘
        fun ω : SourceSpace α ↦ ω.2 a₀ 0 :=
    funext fun ω ↦ sourceData_single a₀ ω
  simp only [sourceLaw, hdata]
  rw [← Measure.map_map (measurable_single_embed a₀) (by fun_prop),
    ← Measure.map_map (measurable_single_embed a₀) (by fun_prop), map_eval_sourceMeasure,
    map_eval_sourceMeasure]
  exact klDiv_map_of_leftInverse _ _ (measurable_single_embed a₀)
    (g := fun s : Source α ↦ s.2 a₀ 0) (by fun_prop) fun x ↦ by simp

/-- **Known case** [INC-P003, Proposition `prop:source-kl`] with one value of the arm `a₀`
(`Incognita.P003.source_kl` at `N' ≡ 𝟏_{a₀}`):
`∑_k E[N'_k] KL(ν'_k, ν₂'_k) = KL(ν'_{a₀}, ν₂'_{a₀})`, the value of `klDiv_sourceLaw_single`. -/
lemma source_kl_single [Fintype α] (hK : 2 ≤ Fintype.card α) {ν' ν₂' : Kernel α ℝ}
    (hν' : ν' ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α) (a₀ : α) :
    klDiv (sourceLaw ν' (constSize fun a ↦ if a = a₀ then 1 else 0))
        (sourceLaw ν₂' (constSize fun a ↦ if a = a₀ then 1 else 0)) =
      klDiv (ν' a₀) (ν₂' a₀) := by
  have : IsMarkovKernel ν' := hν'.1
  rw [Incognita.P003.source_kl hK (Incognita.P003.constSize_isSizeRule hK _) hν' hν₂'
    fun a ↦ by simp only [constSize]; split_ifs <;> simp]
  simp [constSize, apply_ite, ite_mul]

/-! ### `lem:kl-neg` at `Q = P` -/

omit [DecidableEq α] in
/-- **Known value**: `llr P P = 0` `P`-almost everywhere, so the positive and negative parts of
`log (dP/dP)` have `P`-integral `0`. Proved without the frozen statements. -/
lemma lintegral_llr_parts_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∫⁻ x, ENNReal.ofReal (max (llr P P x) 0) ∂P = 0 ∧
      ∫⁻ x, ENNReal.ofReal (max (-llr P P x) 0) ∂P = 0 := by
  constructor <;>
  · refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [llr_self P] with x hx
    simp [hx]

omit [DecidableEq α] in
/-- **Known case** [INC-P003, Lemma `lem:kl-neg`] at `Q = P` (`Incognita.P003.kl_neg P P`): the
difference of the integrals of the positive and negative parts of `log (dP/dP)` is
`KL(P, P) = 0` (Mathlib's `klDiv_self`), and the negative part is at most `1 / e`; by
`lintegral_llr_parts_self` both integrals are `0`. -/
lemma kl_neg_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫⁻ x, ENNReal.ofReal (max (-llr P P x) 0) ∂P ≤ ENNReal.ofReal (1 / Real.exp 1) ∧
      (∫⁻ x, ENNReal.ofReal (max (llr P P x) 0) ∂P) -
        (∫⁻ x, ENNReal.ofReal (max (-llr P P x) 0) ∂P) = 0 := by
  obtain ⟨h1, -, h3⟩ := Incognita.P003.kl_neg P P Measure.AbsolutelyContinuous.rfl
  exact ⟨h1, h3.trans (klDiv_self P)⟩

/-! ### `prop:drift` (d) at `L = 𝟏` -/

omit [DecidableEq α] in
/-- **Known case** [INC-P003, Proposition `prop:drift` (d)] at `L = 𝟏`
(`Incognita.P003.drift_all_pairs`): `𝒫_𝟏` is every pair of `𝒫^K` (the means lie in `[0, 1]`), and
`Drift_𝟏` fails for some pair of `𝒫^K` (independently: `(δ_1, δ_0)`,
`TransferBandits.not_driftBound_dirac_one_zero`). -/
lemma drift_all_pairs_one [Fintype α] (hK : 2 ≤ Fintype.card α) :
    meanBand (fun _ : α ↦ (1 : ℝ)) = unitBandits α ×ˢ unitBandits α ∧
      ¬ ∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α →
        DriftBound (fun _ ↦ 1) ν ν' := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h1, h2⟩ := Incognita.P003.drift_all_pairs hK (L := fun _ ↦ 1) fun _ ↦ one_pos
  exact ⟨h1.mpr fun _ ↦ le_rfl, fun h ↦ lt_irrefl (1 : ℝ) (h2.mp h (Classical.arbitrary α))⟩

omit [DecidableEq α] in
/-- The exclusion of `drift_all_pairs_one`, computed directly: the pair `(δ_1, δ_0)` of `𝒫^K` does
not satisfy `Drift_𝟏`. -/
lemma exists_not_driftBound_one [Fintype α] (hK : 2 ≤ Fintype.card α) :
    ∃ ν ∈ unitBandits α, ∃ ν' ∈ unitBandits α, ¬ DriftBound (fun _ ↦ 1) ν ν' := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact ⟨_, const_dirac_mem_unitBandits ⟨zero_le_one, le_rfl⟩, _,
    const_dirac_mem_unitBandits ⟨le_rfl, zero_le_one⟩, not_driftBound_dirac_one_zero⟩

/-! ### `lem:mixture` at deterministic sizes -/

omit [DecidableEq α] in
/-- **Known case** [INC-P003, Lemma `lem:mixture`, second claim] at `N' ≡ n`
(`Incognita.P003.mixture_over_source`): under the law of the game, the expected size of the arm `a`
is `n_a`. -/
lemma lintegral_sourceCount_constSize [Fintype α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (π : TransferAlgorithm α) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) (T : ℕ) (n : α → ℕ) (a : α) :
    ∫⁻ p, (sourceCount a p.1 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν π T) = n a := by
  have : IsMarkovKernel ν' := hν'.1
  rw [(Incognita.P003.mixture_over_source hK (N := constSize n) measurable_const π hν hν' T).2.1 a]
  simp [constSize]

/-! ### `prop:witness` on UCB -/

/-- **Known case** [INC-P003, Proposition `prop:witness`] on LML's UCB with `c > 1/2`
(`Incognita.P003.ucb_isConsistentOnUnit` and `Incognita.P003.ofAlgorithm_isConsistent`): its
source-ignoring learner is in `𝒞_L` for every `L ∈ (0, ∞)^K`. -/
lemma ofAlgorithm_ucb_isConsistent (K : ℕ) [NeZero K] (hK : 2 ≤ K) {c : ℝ} (hc : 1 / 2 < c)
    {L : Fin K → ℝ} (hL : ∀ a, 0 < L a) :
    IsConsistent L (TransferAlgorithm.ofAlgorithm (Bandits.ucbAlgorithm K c)) :=
  (Incognita.P003.ofAlgorithm_isConsistent (by simpa using hK)
    (Incognita.P003.ucb_isConsistentOnUnit K hK hc)).2 L hL

end Incognita.P003.KnownCases
