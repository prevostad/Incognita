/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.AnytimeRaised
public import Incognita.P009.DyadicDecomposition
public import Incognita.P009.NormalRaisedKl
public import Incognita.P009.RaisedCrossingKl
public import Incognita.P009.RaisedLevelSum

/-! # P009, `thm:anytime-upper`(ii) and `thm:main`(iii), upper bound: `KL-UCB-R_𝒜`

The proofs of the frozen statements [INC-P009, Theorem `thm:anytime-upper`(ii)]
(`anytime_upper_klucbR`), [INC-P009, Theorem `thm:main`(iii), upper bound, compact `𝒜`]
(`klucbR_upper_anytime`) and [INC-P009, Theorem `thm:main`(iii), "in particular"]
(`uniformClassAnytime_nonempty`).

The proof is the paper's: the decomposition by dyadic blocks of time is `klucbR_decomposition`
(Step 1), the normal term is `normal_raised_kl` (Step 2), one block is bounded by
`normal_raised_kl` and `raised_crossing_kl` (Step 3, `exists_sum_block_cost_le`), and the blocks are
summed by `exists_sum_level_bracket_le` (Step 4). Differences of route: the first probability of a
block (Step 3a) is bounded by `blocks_kl_horizon` (`lem:blocks-kl`(ii)) instead of `lem:maximal`,
and the sum over the blocks telescopes instead of using `lem:2a-sums`(c).
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (HasLaw iIndepFun cgf integrableExpSet IsMarkovKernel)

open InformationTheory (klDiv)

open scoped ENNReal

namespace Incognita.P009

/-- The sum over the counts `1 ≤ s < T` of the probabilities `P(I(s) ≥ w)` is at most the expected
number of the counts `n ≥ 1` with `I(n) ≥ w`. -/
lemma sum_measure_le_lintegral_encard {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {I : ℕ → Ω → ℝ} (hI : ∀ n, Measurable (I n)) (w : ℝ) (T : ℕ) :
    ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ I s ω} ≤
      ∫⁻ ω, ({n : ℕ | 1 ≤ n ∧ w ≤ I n ω}.encard : ℝ≥0∞) ∂ℙ := by
  classical
  have hm : ∀ s, MeasurableSet {ω | w ≤ I s ω} := fun s ↦
    measurableSet_le measurable_const (hI s)
  calc ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ I s ω}
      = ∫⁻ ω, ∑ s ∈ Ico 1 T, {ω | w ≤ I s ω}.indicator (1 : Ω → ℝ≥0∞) ω ∂ℙ := by
        rw [lintegral_finsetSum _ fun s _ ↦ measurable_one.indicator (hm s)]
        exact sum_congr rfl fun s _ ↦ (lintegral_indicator_one (hm s)).symm
    _ ≤ _ := lintegral_mono fun ω ↦ ?_
  have h1 : ∑ s ∈ Ico 1 T, {ω | w ≤ I s ω}.indicator (1 : Ω → ℝ≥0∞) ω =
      (((Ico 1 T).filter fun s ↦ w ≤ I s ω).card : ℝ≥0∞) := by
    simp [Set.indicator_apply, Finset.sum_boole]
  have h2 : (((Ico 1 T).filter fun s ↦ w ≤ I s ω).card : ℕ∞) ≤
      {n : ℕ | 1 ≤ n ∧ w ≤ I n ω}.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine Set.encard_le_encard fun s hs ↦ ?_
    have hs' := mem_filter.1 (Finset.mem_coe.1 hs)
    exact ⟨(mem_Ico.1 hs'.1).1, hs'.2⟩
  dsimp only
  rw [h1]
  exact_mod_cast ENat.toENNReal_le.2 h2

section Compact

variable {𝔪 : Measure ℝ} [SigmaFinite 𝔪] [NeZero 𝔪] {a₁ a₂ : ℝ}

/-- `lem:raised-crossing-kl` with constants `D` and `c` that depend on the family, on `𝒜` and on `ϑ`
only: `I(θ⋆ - g, θ⋆) q ≤ e^{-ℓ} ℓ^{-3/2} D (ℓ^{-ϑ} + ℓ^{-1/2} + x^ϑ / (1 + x^ϑ)²)`, `x = c g ℓ`
[INC-P009, proof of Theorem `thm:anytime-upper`(ii), Steps 3b and 4b]. -/
lemma exists_raised_crossing_kl_le (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) :
    ∃ D c : ℝ, 0 ≤ D ∧ 0 < c ∧ ∀ {θs g : ℝ}, θs ∈ Set.Icc a₁ a₂ → 0 < g → a₁ < θs - g →
      ∀ {ℓ : ℝ}, 1 ≤ ℓ → ∀ {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
        [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) →
        (∀ i, HasLaw (X i) (𝔪.expFamily id θs) ℙ) → iIndepFun X ℙ →
        ENNReal.ofReal (klDiv (𝔪.expFamily id (θs - g)) (𝔪.expFamily id θs)).toReal *
            ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / n)) n
              ((∑ i ∈ range n, X i ω) / n) < θs - g} ≤
          ENNReal.ofReal (Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) *
            (D * (ℓ ^ (-ϑ) + ℓ ^ (-(1 / 2) : ℝ) +
              (c * g * ℓ) ^ ϑ / (1 + (c * g * ℓ) ^ ϑ) ^ 2))) := by
  let ψ := cgf id 𝔪
  let L := a₂ - a₁
  let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
  let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
  let r := vmax / vmin
  let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
  let CJ := Real.exp 1 / (Real.exp 1 - 1) *
    (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * L / vmin ^ (3 / 2 : ℝ))
  let cA := vmin * √(2 / vmax)
  let Ca := r ^ 2 * CJ / 4 * √(vmax / 2)
  let Cc := vmax * L ^ 2 / 2
  let nc := min 1 (√r / (2 * L * √vmin))
  let mA := (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc 0 (min 1 (L * √(nc * vmin) / 2)))
  let Cb := r ^ 2 / 4 * (Real.exp 1 * √(3 * r) / mA) *
      (2 * (1 + 2 * r) / Real.log 2 + 3.1 + 22.1 * r) + r ^ 2 / 2
  obtain ⟨hvm, hvp, -⟩ := klucb_constants_nonneg h𝔪 h₁₂ hA
  replace hvm : 0 < vmin := hvm
  replace hvp : 0 < vmax := hvp
  have hL : 0 < L := sub_pos.2 h₁₂
  have hr : 0 < r := div_pos hvp hvm
  have hρ : 0 ≤ ρbar := Real.sSup_nonneg <| by
    rintro _ ⟨t, -, rfl⟩
    exact integral_nonneg fun x ↦ by positivity
  have hCJ : 0 ≤ CJ := by
    have h1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    positivity
  have hmA : 0 ≤ mA := measureReal_nonneg
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hCa : 0 ≤ Ca := by positivity
  have hCb : 0 ≤ Cb := by positivity
  have hCc : 0 ≤ Cc := by positivity
  have hcA : 0 < cA := by positivity
  have hΓ : 0 < Real.Gamma (2 * ϑ + 2) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨Ca * (10 + 8 * Real.Gamma (2 * ϑ + 2) + 2 * (24 * 6 ^ 4 * Real.exp (1 / 3))) +
    Cb * (24 * 6 ^ 4 * Real.exp (1 / 3)) + 2 * Cc, cA, by positivity, hcA, ?_⟩
  intro θs g hθs hg hw ℓ hℓ Ω _ ℙ _ X hXm hX hXind
  have hℓ0 : 0 < ℓ := by linarith
  refine (raised_crossing_kl 𝔪 h𝔪 h₁₂ hA hϑ hϑ₁ hθs hg hw hℓ hXm hX hXind).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact raised_kl_bracket_le hϑ hϑ₁ hℓ0 (by positivity)
    (div_nonneg (by positivity) (sub_pos.2 hw).le) hCa hCb hCc

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 3a] The first probability of a block:
the raised index of the optimal arm falls below `θ⋆` at a count `m ≤ 2^{j+1}` with probability at
most `e ((ℓ + 1) log 2^{j+1} + 1) e^{-ℓ}` (`lem:blocks-kl`(ii)). -/
lemma measure_exists_raised_lt_le (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {θs ℓ : ℝ}
    (hθs : θs ∈ Set.Icc a₁ a₂) (hℓ : 0 < ℓ) {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id θs) ℙ)
    (hXind : iIndepFun X ℙ) {j : ℕ} (hj : 1 ≤ j) :
    ℙ {ω | ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ glrIndex 𝔪 a₁ a₂ (ℓ + ϑ * Real.posLog (ℓ / m)) m
        ((∑ i ∈ range m, X i ω) / m) < θs} ≤
      ENNReal.ofReal (Real.exp 1 * ((ℓ + 1) * (j * Real.log 2 + Real.log 2) + 1) *
        Real.exp (-ℓ)) := by
  have hT : 3 ≤ 2 ^ (j + 1) :=
    (by norm_num : 3 ≤ 2 ^ (1 + 1)).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hlog : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = j * Real.log 2 + Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  refine (measure_mono ?_).trans ((blocks_kl_horizon 𝔪 h𝔪 h₁₂ hA hθs hℓ hX hXind hT).trans
    (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans_eq (by rw [hlog]))))
  rintro ω ⟨m, hm, hmT, hlt⟩
  exact ⟨m, hm, hmT, (glrIndex_mono_level h₁₂.le hℓ.le
    (le_add_of_nonneg_right (mul_nonneg hϑ Real.posLog_nonneg)) m _).trans_lt hlt⟩

/-- **[INC-P009, proof of Theorem `thm:anytime-upper`(ii), Steps 3 and 4]** The blocks `j ≥ j₁` of
the decomposition `klucbR_decomposition` cost, times `I(θ_a, θ⋆)`, at most a constant that depends
on the family, on `𝒜` and on `(ϑ, κ, ℓ_min)` only. -/
lemma exists_sum_block_cost_le (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    (κ ℓmin : ℝ) :
    ∃ (j₁ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {θa θs : ℝ}, θa ∈ Set.Icc a₁ a₂ → θs ∈ Set.Icc a₁ a₂ →
      θa < θs → ∀ {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
        {X Y : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) (𝔪.expFamily id θa) ℙ) →
        iIndepFun X ℙ → (∀ i, Measurable (Y i)) → (∀ i, HasLaw (Y i) (𝔪.expFamily id θs) ℙ) →
        iIndepFun Y ℙ → ∀ T : ℕ,
        let V : (ℕ → Ω → ℝ) → ℕ → ℕ → Ω → ℝ := fun Z t n ω ↦
          glrIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) κ ℓmin ϑ t n) n ((∑ i ∈ range n, Z i ω) / n)
        ENNReal.ofReal (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id θs)).toReal *
          ∑ j ∈ Ico j₁ T, (ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs} *
              ∑ s ∈ Ico 1 T, ℙ {ω | (θa + θs) / 2 ≤ V X (2 ^ (j + 1)) s ω} +
            2 ^ (j + 1) * ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < (θa + θs) / 2}) ≤
          ENNReal.ofReal C := by
  set vmin := sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) with hvmdef
  set vmax := sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) with hvpdef
  set r := vmax / vmin with hrdef
  set Ibar := sSup ((fun p : ℝ × ℝ ↦
    (klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
      (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂)) with hIbar
  set c := ϑ * Real.posLog (Real.exp 1 * Ibar) + 6.82 * r with hc
  obtain ⟨hvm, hvp, -⟩ := klucb_constants_nonneg h𝔪 h₁₂ hA
  replace hvm : 0 < vmin := hvm
  replace hvp : 0 < vmax := hvp
  have hr : 0 < r := div_pos hvp hvm
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hϑ.le Real.posLog_nonneg) (by positivity)
  have hquad := (sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl).2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl21 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  obtain ⟨D, cA, hD, hcA, hcross⟩ := exists_raised_crossing_kl_le h𝔪 h₁₂ hA hϑ hϑ₁
  obtain ⟨C₀, hC₀, hsum⟩ := exists_sum_level_bracket_le hϑ hϑ₁ (half_pos hl2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_dyadicLevel κ ℓmin (max 1 (4 * Ibar)))
  set ℓ : ℕ → ℝ := fun j ↦ anytimeLevel (1 / 2) κ ℓmin (2 ^ j) with hℓdef
  set j₁ := max N 1
  set D₁ := 4 * r * (840 * Real.exp 1 * (2 + c)) with hD₁
  set D₂ := 4 * r * (2 * √2 * Real.exp κ * D) with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  refine ⟨j₁, (D₁ + D₂) * C₀, by positivity, ?_⟩
  intro θa θs hθa hθs hlt Ω _ ℙ _ X Y hXm hX hXind hYm hY hYind T V
  set K := (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id θs)).toReal with hK
  set w := (θa + θs) / 2 with hw
  set g := θs - w with hg
  have hwa : θa < w := by linarith
  have hg0 : 0 < g := by linarith
  have hwg : θs - g = w := sub_sub_cancel _ _
  have hwA : w ∈ Set.Icc a₁ a₂ := ⟨by linarith [hθa.1], by linarith [hθs.2]⟩
  -- the ratios of the informations
  have hrv : r * vmin = vmax := div_mul_cancel₀ _ hvm.ne'
  have hK1 : K ≤ 4 * r * (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal := by
    refine (hquad _ hθa _ hθs).2.trans ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hquad _ hθa _ hwA).1 (by positivity : 0 ≤ 4 * r))
    rw [← hrv, hw]
    ring
  have hK2 : K ≤ 4 * r * (klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal := by
    refine (hquad _ hθa _ hθs).2.trans ?_
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (hquad _ hwA _ hθs).1 (by positivity : 0 ≤ 4 * r))
    rw [← hrv, hw]
    ring
  set W : ℕ → ℝ := fun j ↦ (cA * g * ℓ j) ^ ϑ / (1 + (cA * g * ℓ j) ^ ϑ) ^ 2 with hW
  set br : ℕ → ℝ := fun j ↦ ℓ j ^ (-ϑ) + ℓ j ^ (-(1 / 2) : ℝ) + W j with hbr
  -- one block
  have hblock : ∀ j ∈ Ico j₁ T, ENNReal.ofReal K *
      (ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs} *
          ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ V X (2 ^ (j + 1)) s ω} +
        2 ^ (j + 1) * ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < w}) ≤
      ENNReal.ofReal ((D₁ + D₂) * (br j / ℓ j)) := by
    intro j hj
    have hjN : N ≤ j := (le_max_left _ _).trans (mem_Ico.1 hj).1
    have hj1 : 1 ≤ j := (le_max_right _ _).trans (mem_Ico.1 hj).1
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN j hjN
    change ℓ j = _ at h1
    change _ ≤ 2 * ℓ j at h2
    change _ ≤ ℓ j at h3
    change ℓ j + _ ≤ ℓ (j + 1) at h4
    change ℓ (j + 1) ≤ ℓ j + _ at h5
    have hℓ1 : 1 ≤ ℓ j := (le_max_left _ _).trans h3
    have hℓ0 : 0 < ℓ j := by linarith
    have hℓ4 : 4 * Ibar ≤ ℓ (j + 1) := by linarith [(le_max_right 1 (4 * Ibar)).trans h3]
    have hu : 0 < ℓ j ^ (-ϑ) := Real.rpow_pos_of_pos hℓ0 _
    have hv : 0 < ℓ j ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hℓ0 _
    have hW0 : 0 ≤ W j := by positivity
    have hbr0 : 0 ≤ br j := by positivity
    -- the first probability
    have hp1 : ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs} ≤
        ENNReal.ofReal (Real.exp 1 * ((ℓ j + 1) * (j * Real.log 2 + Real.log 2) + 1) *
          Real.exp (-ℓ j)) :=
      measure_exists_raised_lt_le h𝔪 h₁₂ hA hϑ.le hθs hℓ0 hY hYind hj1
    have hp2 : ENNReal.ofReal (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
        ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ V X (2 ^ (j + 1)) s ω} ≤ ENNReal.ofReal (ℓ j + 1 + c) := by
      have hVm : ∀ n, Measurable (V X (2 ^ (j + 1)) n) := fun n ↦
        (monotone_glrIndex hA _ n).measurable.comp
          ((Finset.measurable_sum _ fun i _ ↦ hXm i).div_const _)
      refine (mul_le_mul_right (sum_measure_le_lintegral_encard hVm w T) _).trans ?_
      refine (normal_raised_kl 𝔪 h𝔪 h₁₂ hA hϑ hϑ₁ hθa hwA hwa hℓ4 hXm hX hXind).trans
        (ENNReal.ofReal_le_ofReal ?_)
      change ℓ (j + 1) + ϑ * Real.posLog (Real.exp 1 * Ibar) + 6.82 * r ≤ _
      linarith
    have hL0 : 0 ≤ j * Real.log 2 + Real.log 2 := by positivity
    have hterm1 : ENNReal.ofReal K *
        (ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs} *
          ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ V X (2 ^ (j + 1)) s ω}) ≤
        ENNReal.ofReal (D₁ * (br j / ℓ j)) := by
      calc _ ≤ ENNReal.ofReal (4 * r * (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal) *
            (ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs} *
              ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ V X (2 ^ (j + 1)) s ω}) := by gcongr
        _ = ENNReal.ofReal (4 * r) *
            ((ENNReal.ofReal (klDiv (𝔪.expFamily id θa) (𝔪.expFamily id w)).toReal *
              ∑ s ∈ Ico 1 T, ℙ {ω | w ≤ V X (2 ^ (j + 1)) s ω}) *
              ℙ {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V Y (2 ^ j) m ω < θs}) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal (4 * r) * (ENNReal.ofReal (ℓ j + 1 + c) *
            ENNReal.ofReal (Real.exp 1 * ((ℓ j + 1) * (j * Real.log 2 + Real.log 2) + 1) *
              Real.exp (-ℓ j))) := by gcongr
        _ = ENNReal.ofReal (4 * r * ((ℓ j + 1 + c) *
            (Real.exp 1 * ((ℓ j + 1) * (j * Real.log 2 + Real.log 2) + 1) *
              Real.exp (-ℓ j)))) := by
            rw [ENNReal.ofReal_mul (p := 4 * r) (by positivity),
              ENNReal.ofReal_mul (p := ℓ j + 1 + c) (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ 4 * r * (840 * Real.exp 1 * (2 + c) * (ℓ j ^ (-(1 / 2) : ℝ) / ℓ j)) :=
                  mul_le_mul_of_nonneg_left (first_probability_le hℓ1 hL0 (by linarith) hc0)
                    (by positivity)
              _ = D₁ * (ℓ j ^ (-(1 / 2) : ℝ) / ℓ j) := by rw [hD₁]; ring
              _ ≤ _ := by
                  gcongr
                  simp only [hbr]
                  linarith
    -- the second probability
    have hp3 : ENNReal.ofReal (klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal *
        ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < w} ≤
          ENNReal.ofReal (Real.exp (-ℓ j) * ℓ j ^ (-(3 / 2) : ℝ) * (D * br j)) := by
      have h := hcross hθs hg0 (by rw [hwg]; linarith [hθa.1]) hℓ1 hYm hY hYind
      rw [hwg] at h
      exact h
    have hterm2 : ENNReal.ofReal K * (2 ^ (j + 1) *
        ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < w}) ≤ ENNReal.ofReal (D₂ * (br j / ℓ j)) := by
      have h2pow : (2 : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal (2 ^ (j + 1)) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      calc _ ≤ ENNReal.ofReal (4 * r * (klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal) *
            (2 ^ (j + 1) * ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < w}) := by gcongr
        _ = ENNReal.ofReal (4 * r) * 2 ^ (j + 1) *
            (ENNReal.ofReal (klDiv (𝔪.expFamily id w) (𝔪.expFamily id θs)).toReal *
              ℙ {ω | ∃ m, 1 ≤ m ∧ V Y (2 ^ j) m ω < w}) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal (4 * r) * 2 ^ (j + 1) *
            ENNReal.ofReal (Real.exp (-ℓ j) * ℓ j ^ (-(3 / 2) : ℝ) * (D * br j)) := by gcongr
        _ = ENNReal.ofReal (4 * r * (2 ^ (j + 1) * (Real.exp (-ℓ j) * ℓ j ^ (-(3 / 2) : ℝ))) *
            (D * br j)) := by
            rw [h2pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc _ ≤ 4 * r * (2 * √2 * Real.exp κ / ℓ j) * (D * br j) := by
                  gcongr
                  exact two_pow_mul_exp_neg_le hj1 hℓ0 h1 h2
              _ = _ := by rw [hD₂]; ring
    rw [mul_add, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hterm1 hterm2
  -- the sum of the blocks
  have hN' : ∀ i, N ≤ j₁ + i := fun i ↦ (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hℓ1 : ∀ i, 1 ≤ ℓ (j₁ + i) := fun i ↦ (le_max_left _ _).trans (hN _ (hN' i)).2.2.1
  have hbr0 : ∀ i, 0 ≤ br (j₁ + i) / ℓ (j₁ + i) := fun i ↦ by
    have := hℓ1 i
    have : 0 < ℓ (j₁ + i) := by linarith
    positivity
  rw [mul_sum]
  refine (sum_le_sum hblock).trans ?_
  rw [sum_Ico_eq_sum_range, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (by positivity) (hbr0 i), ← mul_sum]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact hsum (fun i ↦ ℓ (j₁ + i)) (by linarith [hℓ1 0]) (fun i ↦ (hN _ (hN' i)).2.2.2.1)
    (cA * g) (by positivity) (T - j₁)

end Compact

/-- For a sub-optimal arm on a compact `𝒜`, `𝒦_inf (N - 1) ≤ X` gives `N ≤ X / 𝒦_inf + 1`. -/
private lemma le_div_kinf_add_one_of_compact {𝔪 : Measure ℝ} (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂) (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪))
    {α : Type*} [Finite α] {θ : α → ℝ} (hθ : ∀ k, θ k ∈ Set.Icc a₁ a₂) {a : α}
    (ha : θ a < ⨆ k, θ k) {N X : ℝ} (h : (expFamilyKinf 𝔪 θ a).toReal * (N - 1) ≤ X) :
    N ≤ X / (expFamilyKinf 𝔪 θ a).toReal + 1 := by
  rwa [← sub_le_iff_le_add, le_div_iff₀ (toReal_expFamilyKinf_pos h𝔪
    (.inl ⟨a₁, a₂, h₁₂, rfl, hA⟩) hθ ha), mul_comm]

/-- **[INC-P009, Theorem `thm:anytime-upper`(ii)]** `KL-UCB-R_𝒜` on a compact parameter set, with
`ϑ ∈ (0, 1]`, `κ ∈ ℝ` and `ℓ_min > 0`: there is `C_R`, depending on the family, on `𝒜` and on these
parameters only, with `𝒦_inf (E N_a(t) - 1) ≤ log t - (1/2) log log t + C_R` for every instance,
every sub-optimal arm and every round `t ≥ 3`; and the learner is in `𝒰_{-1/2}^any`. -/
theorem anytime_upper_klucbR (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (κ : ℝ) {ℓmin : ℝ} (hℓmin : 0 < ℓmin) :
    ∃ CR : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)) →
      (∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
        ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
        ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
          (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) - 1) ≤
            Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
      alg ∈ Incognita.StochasticBandits.uniformClassAnytime 𝔪 (Set.Icc a₁ a₂) (-1 / 2) := by
  set vmin := sInf (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) with hvmdef
  set vmax := sSup (iteratedDeriv 2 (cgf id 𝔪) '' Set.Icc a₁ a₂) with hvpdef
  set r := vmax / vmin with hrdef
  set Ibar := sSup ((fun p : ℝ × ℝ ↦
    (klDiv (𝔪.expFamily id p.1) (𝔪.expFamily id p.2)).toReal) ''
      (Set.Icc a₁ a₂ ×ˢ Set.Icc a₁ a₂)) with hIbar
  set c := ϑ * Real.posLog (Real.exp 1 * Ibar) + 6.82 * r with hc
  obtain ⟨hvm, hvp, -⟩ := klucb_constants_nonneg h𝔪 h₁₂ hA
  replace hvm : 0 < vmin := hvm
  replace hvp : 0 < vmax := hvp
  have hr : 0 < r := div_pos hvp hvm
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hϑ.le Real.posLog_nonneg) (by positivity)
  have hquad := (sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl).2
  obtain ⟨j₁, C, hC, hblocks⟩ := exists_sum_block_cost_le h𝔪 h₁₂ hA hϑ hϑ₁ κ ℓmin
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_dyadicLevel κ ℓmin (4 * Ibar))
  set Kmax := vmax * (a₂ - a₁) ^ 2 / 2 with hKmax
  have hKmax0 : 0 ≤ Kmax := by positivity
  set CR := max (Real.log 2 + max ℓmin (-κ) + c + Kmax * 2 ^ j₁ + C) (Kmax * 2 ^ N) with hCR
  refine ⟨CR, fun α _ _ _ _ _ alg halg ↦ (and_iff_left_of_imp fun hmain ↦ ⟨CR, 3, le_rfl,
    fun t ht θ hθ _ a ha ↦ (le_div_kinf_add_one_of_compact h𝔪 h₁₂ hA hθ ha
      (hmain θ hθ a ha t ht)).trans_eq ?_⟩).2 ?_⟩
  swap
  · congr 2
    ring
  intro θ hθ _ a ha T hT
  have : Nonempty α := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hab : a ≠ b := by rintro rfl; exact ha.ne hb
  rw [expFamilyKinf_eq_klDiv h𝔪 (hA (hθ a)) (hb ▸ hA (hθ b)), ← hb]
  rw [← hb] at ha
  set K := (klDiv (𝔪.expFamily id (θ a)) (𝔪.expFamily id (θ b))).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hKm : K ≤ Kmax := by
    refine (hquad _ (hθ a) _ (hθ b)).2.trans ?_
    have h1 : (θ b - θ a) ^ 2 ≤ (a₂ - a₁) ^ 2 := by
      have := (hθ a).1
      have := (hθ b).2
      gcongr
    rw [hKmax]
    gcongr
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hL1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans hT3)
  have hlog0 : 0 ≤ Real.log T - 1 / 2 * Real.log (Real.log T) := by
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL1)
    linarith
  rcases lt_or_ge T (2 ^ N) with hTN | hTN
  · -- small rounds: `N_a(T) ≤ 2^N`
    have hNT : ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) ≤ T := by
      refine (integral_mono (integrable_pullCount hAm a T) (integrable_const (T : ℝ))
        fun ω ↦ by exact_mod_cast pullCount_le a T ω).trans_eq ?_
      simp
    have hTN' : (T : ℝ) ≤ 2 ^ N := by exact_mod_cast hTN.le
    have h1 : K * (∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤ Kmax * 2 ^ N :=
      (mul_le_mul_of_nonneg_left (by linarith) hK0).trans
        (mul_le_mul_of_nonneg_right hKm (by positivity))
    linarith [le_max_right (Real.log 2 + max ℓmin (-κ) + c + Kmax * 2 ^ j₁ + C) (Kmax * 2 ^ N)]
  -- large rounds
  have hdec := klucbR_decomposition h₁₂ hA hϑ.le hℓmin halg θ hab (θ b) ((θ a + θ b) / 2) j₁ T
  dsimp only at hdec
  set Q := (trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))).prod
    (streamMeasure (expFamilyBandit 𝔪 θ)) with hQ
  let X : α → ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun k i ω ↦ rewardByCount IT.action IT.feedback k (i + 1) ω
  have hX : ∀ k i, HasLaw (X k i) (𝔪.expFamily id (θ k)) Q := fun k i ↦ by
    simpa using hasLaw_rewardByCount_add_one h k i
  have hXind : ∀ k, iIndepFun (X k) Q := fun k ↦ iIndepFun_rewardByCount_add_one_action h k
  have hXm : ∀ k i, Measurable (X k i) := fun k i ↦ measurable_rewardByCount hAm hRm k (i + 1)
  have hbl := hblocks (hθ a) (hθ b) ha (hXm a) (hX a) (hXind a) (hXm b) (hX b) (hXind b) T
  -- the normal term, at the level of the round `2T`
  set ℓ := anytimeLevel (1 / 2) κ ℓmin (2 * T) with hℓ
  have hℓ0 : 0 < ℓ := hℓmin.trans_le (le_max_left _ _)
  have hℓ4 : 4 * Ibar ≤ ℓ :=
    (hN N le_rfl).2.2.1.trans (monotone_anytimeLevel (by norm_num) (by omega))
  have hnorm : ENNReal.ofReal K * ∑ s ∈ Ico 1 T, Q {ω | θ b ≤ glrIndex 𝔪 a₁ a₂
      (raisedLevel (1 / 2) κ ℓmin ϑ (2 * T) s) s ((∑ i ∈ range s, X a i ω) / s)} ≤
        ENNReal.ofReal (ℓ + c) := by
    refine (mul_le_mul_right (sum_measure_le_lintegral_encard (I := fun s ω ↦ glrIndex 𝔪 a₁ a₂
      (raisedLevel (1 / 2) κ ℓmin ϑ (2 * T) s) s ((∑ i ∈ range s, X a i ω) / s)) (fun n ↦
        (monotone_glrIndex hA _ n).measurable.comp
          ((Finset.measurable_sum _ fun i _ ↦ hXm a i).div_const _)) (θ b) T) _).trans ?_
    refine (normal_raised_kl 𝔪 h𝔪 h₁₂ hA hϑ hϑ₁ (hθ a) (hθ b) ha hℓ4 (hXm a) (hX a)
      (hXind a)).trans_eq ?_
    congr 1
    exact add_assoc _ _ _
  have hfin : ENNReal.ofReal (K * (∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1)) ≤
      ENNReal.ofReal (ℓ + c + Kmax * 2 ^ j₁ + C) := by
    rw [ENNReal.ofReal_mul hK0]
    refine (mul_le_mul_right hdec _).trans ?_
    rw [mul_add, mul_add, ENNReal.ofReal_add (by positivity) hC,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (add_le_add hnorm ?_) hbl
    rw [ENNReal.ofReal_mul hKmax0, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    gcongr
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  -- the level of the round `2T`
  have hlevel : ℓ ≤ Real.log T - 1 / 2 * Real.log (Real.log T) + Real.log 2 + max ℓmin (-κ) := by
    have h1 := anytimeLevel_le (κ := κ) (ℓmin := ℓmin) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (by omega : 3 ≤ 2 * T)
    have h2 : Real.log ((2 * T : ℕ) : ℝ) = Real.log 2 + Real.log T := by
      push_cast
      exact Real.log_mul two_ne_zero (by positivity)
    have h3 : Real.log (Real.log T) ≤ Real.log (Real.log ((2 * T : ℕ) : ℝ)) := by
      refine Real.log_le_log (by linarith) ?_
      rw [h2]
      linarith [Real.log_pos one_lt_two]
    linarith
  linarith [le_max_left (Real.log 2 + max ℓmin (-κ) + c + Kmax * 2 ^ j₁ + C) (Kmax * 2 ^ N)]

/-- **[INC-P009, Theorem `thm:main`(iii), upper bound, compact `𝒜`]**: `KL-UCB-R_𝒜` with the default
parameters (`β = 1/2`, `ϑ = 1`, `κ = 0`, `ℓ_min = 1`). A case of `anytime_upper_klucbR`, divided by
`𝒦_inf > 0`. -/
theorem klucbR_upper_anytime (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∃ C₃ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
            (Incognita.StochasticBandits.raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Icc a₁ a₂) →
      ∀ [ProbabilityTheory.IsMarkovKernel (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ)],
      ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit 𝔪 θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) /
            (Incognita.StochasticBandits.expFamilyKinf 𝔪 θ a).toReal + 1 := by
  obtain ⟨CR, hCR⟩ := anytime_upper_klucbR 𝔪 h𝔪 h₁₂ hA one_pos le_rfl 0 one_pos
  exact ⟨CR, fun α _ _ _ _ _ alg halg t ht θ hθ _ a ha ↦
    le_div_kinf_add_one_of_compact h𝔪 h₁₂ hA hθ ha ((hCR α alg halg).1 θ hθ a ha t ht)⟩

/-- **[INC-P009, Theorem `thm:main`(iii), "in particular"]**: `𝒰^any_{-1/2} ≠ ∅`. The witness is
`KL-UCB-R_𝒜` (`anytime_upper_klucbR`) for a compact `𝒜`, and `UCB-R` (`anytime_upper_ucbR`) for
`𝒜 = ℝ` and the Gaussian family. -/
theorem uniformClassAnytime_nonempty {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (𝔪 : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A : Set ℝ} (hA : Incognita.StochasticBandits.IsParameterSet 𝔪 A) :
    (Incognita.StochasticBandits.uniformClassAnytime (α := α) 𝔪 A (-1 / 2)).Nonempty := by
  have : Fintype α := Fintype.ofFinite α
  rcases hA with ⟨a₁, a₂, h₁₂, rfl, hA⟩ | ⟨rfl, rfl⟩
  · obtain ⟨CR, hCR⟩ := anytime_upper_klucbR 𝔪 h𝔪 h₁₂ hA one_pos le_rfl 0 one_pos
    exact ⟨_, (hCR α _ (isIndexPolicy_indexAlgorithm _ (measurable_klIndex hA _))).2⟩
  · obtain ⟨CR, hCR⟩ := anytime_upper_ucbR one_pos le_rfl le_rfl
      (⟨le_rfl, one_le_two⟩ : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    exact ⟨_, (hCR α _ (isIndexPolicy_indexAlgorithm _ (measurable_gaussianIndex _))).2⟩

end Incognita.P009
