/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid
public import Incognita.BatchedBandits.HY.Constants
public import Incognita.P000.Deviations
public import Incognita.P000.Tools

/-! # P000: the constants of the upper bounds

Proofs of the frozen statements of [INC-P000, Lemmas `lem:constC` and `lem:constA`] with exactly
the frozen types:

* `constants_xone` (Lemma `lem:constC`(a)–(d)), from the arithmetic of
  `Incognita.BatchedBandits.HY.Constants` (`mul_div_two_mul_sq_bounds`, `div_six_mul_bounds`,
  `div_two_le_and_one_add_div_le`), Lemma `lem:kinf`(v) (`dInf_unitLaws_sub_le_of_le`),
  `d_a ≥ 2(m⋆ - m_a)²` ([INC-P006, Proposition `prop:kinf`(iii)]) and Lemma `lem:theta`
  (`Incognita.P000.exists_good_tilt`) for the given tilt;
* `constants_xsup` (Lemma `lem:constA`(a)–(d)): (a) from the definition of `ε̄`; (b) and (c) from
  Lemmas `lem:single` and `lem:pair` (`Incognita.P000.single_gain`, `Incognita.P000.pair_gain`),
  whose constant `(4 + 2κ(r)) e^(2(1+2η_g))` is at most `C_η` as `r ≤ m⋆ + ε̄`; (d) from
  `dInf_shift_bounds` for the law `ν_a`.

The frozen statements assume `[MeasurableSpace α]` only, so the bounds on `d_a` go through the law
`ν_a` (`Incognita.P006.kinf_bounds`), not through `Incognita.P006.kinf_bounds_of_gap_pos`, which
assumes `[MeasurableSingletonClass α]`.
-/

@[expose] public section

open MeasureTheory LMLExplore.Bandits Incognita.BatchedBandits

namespace Incognita.P000

/-- On `𝒫`, the gap of an arm is `m⋆ - m_c`, its mean lies in `[0, 1]`, and
`2 (m⋆ - m_c)² ≤ 𝒦_inf(ν_c, m⋆) < ∞` ([INC-P006, Proposition `prop:kinf`(iii)] for the law `ν_c`,
as `m_c ≤ m⋆ < 1`). -/
lemma gap_eq_and_two_mul_sq_le_toReal_dInf {α : Type*} [MeasurableSpace α] [Finite α]
    {ν : ProbabilityTheory.Kernel α ℝ} (hν : ν ∈ unitBandits α) (c : α) :
    Bandits.gap ν c = (⨆ b, ∫ y, id y ∂(ν b)) - ∫ y, id y ∂(ν c) ∧
      ∫ y, id y ∂(ν c) ∈ Set.Icc (0 : ℝ) 1 ∧
      2 * ((⨆ b, ∫ y, id y ∂(ν b)) - ∫ y, id y ∂(ν c)) ^ 2 ≤
        (dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal ∧
      dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b)) ≠ ⊤ := by
  have hle : ∫ y, id y ∂(ν c) ≤ ⨆ b, ∫ y, id y ∂(ν b) :=
    le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  obtain ⟨h1, h2, -, hfin⟩ := Incognita.P006.kinf_bounds (hν.1 c) hle hν.2
  refine ⟨rfl, integral_id_mem_Icc_of_mem_unitLaws (hν.1 c), ?_, hfin⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
  exact h1.trans h2

/-- `κ(μ) = log (1/(1 - μ))` is monotone on `(-∞, 1)`. -/
lemma log_one_div_one_sub_le {u v : ℝ} (huv : u ≤ v) (hv : v < 1) :
    Real.log (1 / (1 - u)) ≤ Real.log (1 / (1 - v)) :=
  Real.log_le_log (one_div_pos.mpr (by linarith))
    (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- [INC-P000, Lemma `lem:constC`(a)–(d)] The constants of Definition `def:constC`, for every
tilt of Lemma `lem:theta`(i) for `ν_a`. (d) and (c) from Lemma `lem:theta`(ii) and the definitions
of `ε₀`, `η₀`, `δ` (`div_six_mul_bounds`); (b) from Lemma `lem:kinf`(v)
(`dInf_unitLaws_sub_le_of_le`) and `div_two_le_and_one_add_div_le`; (a) from
`mul_div_two_mul_sq_bounds` at `y = log t_ℓ`, with `t_ℓ^(1-δ) = e^((1-δ) y)` and
`(1 - δ)^(-M_ε) ≥ (1 + 2η₀) κ(m⋆ + ε) / (2ε²)` by definition of `M_ε`. The hypotheses `K ≥ 2`
and `x_ℓ → 1` of the setting, and the instance `IsMarkovKernel ν`, are not used. -/
@[nolint unusedArguments]
theorem constants_xone {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1)) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ C₁ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀))) (hC₁ : C₁ = 2 / da + 4 * cs / da ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) :
    -- (a)
    (∀ ℓ : ℕ, max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t ℓ) →
      (1 ≤ (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ∧
        (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ≤ (g.t ℓ : ℝ) ^ (1 - δ)) ∧
      ((1 - 2 * δ) * Real.log (g.t ℓ) ≤
          (1 - δ) * Real.log (g.t ℓ) - Real.log ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∧
        0 < (1 - 2 * δ) * Real.log (g.t ℓ)) ∧
      (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ≤
        (1 - δ) ^ (-max (1 : ℤ) ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
            (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉) *
          ((1 - 2 * δ) * Real.log (g.t ℓ)) / Real.log (1 / (1 - (ms + ε))) ∧
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ δ * Real.log (g.t ℓ) ∧
      w₀ ≤ ε * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))) ∧
    -- (b)
    (da - 2 * cs * ε ≤
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms - 2 * ε)).toReal -
          ε ∧
      da / 2 ≤ da - 2 * cs * ε ∧ ε ^ 2 / 8 ≤ da / 2 ∧
      (1 + ε) / ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (ms - 2 * ε)).toReal - ε) ≤ 1 / da + C₁ * ε) ∧
    -- (c)
    (ε < 1 ∧ 2 * ε < ms ∧ ∫ y, id y ∂(ν a) + ε < ms - 3 * ε ∧ 0 < ms - Δ + ε ∧
      ms - Δ + ε < ms ∧ ms + ε < 1 ∧
      Real.log (1 / (1 - (ms - Δ + ε))) ≤ Real.log (1 / (1 - (ms + ε))) ∧
      Real.log (1 / (1 - (ms + ε))) ≤ Real.log (1 / (1 - (ms + ε₀))) ∧
      2 * η₀ * (ms - Δ + ε) ≤ ms - (ms - Δ) - ε ∧
      Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 ∧
      Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 - ms - ε ∧
      1 + η₀ ≤ (1 + 2 * η₀) * (1 - 4 * δ)) ∧
    -- (d)
    ((ms - ∫ y, id y ∂(ν a)) ^ 2 / 8 ≤ da ∧ 0 < (ms - ∫ y, id y ∂(ν a)) ^ 2 / 8 ∧ 0 < ε₀ ∧
      0 < η₀ ∧ 0 < δ ∧ δ < 1 / 12 ∧ 1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ)) := by
  -- the instance: gaps, means, `d_a`
  obtain ⟨hgapa, hma, hda2, hfin⟩ := gap_eq_and_two_mul_sq_le_toReal_dInf hν a
  obtain ⟨⟨c₂, hc₂, rfl⟩, hΔle⟩ := hΔ
  obtain ⟨hgap₂, hm₂, -, -⟩ := gap_eq_and_two_mul_sq_le_toReal_dInf hν c₂
  rw [← hms] at hgapa hgap₂ hda2 hfin
  rw [← hda] at hda2
  set ma := ∫ y, id y ∂(ν a) with hma_def
  set Δ := Bandits.gap ν c₂ with hΔ_def
  clear_value ma Δ
  have hΔa : Δ ≤ ms - ma := hgapa ▸ hΔle a ha
  have hm₂0 : 0 ≤ ms - Δ := by linarith [hm₂.1]
  have hms1 : ms < 1 := hms ▸ hν.2
  have hcs0 : 0 < cs := by rw [hcs]; exact div_pos (by linarith) (by linarith)
  have h2cs : 2 * cs * ε = 2 * ε / (1 - ms) + 2 * ε := by
    rw [hcs]
    field_simp
    ring
  have hda0 : 0 < da := by nlinarith
  -- the tilt (Lemma `lem:theta`)
  obtain ⟨hcθ0, hεθ0, htilt⟩ := (exists_good_tilt (hν.1 a) (show ∫ x, x ∂(ν a) < ms by
    simp only [hma_def, id] at hgapa ⊢; linarith) hms1).2 θ cθ εθ hθ.1 hθ.2.1 hθ.2.2 hcθ hεθ
  have hεθ1 : εθ < 1 - ms := by
    rw [hεθ]
    refine (min_le_right _ _).trans_lt ?_
    have : 0 < Real.exp (-(cθ / 2)) := Real.exp_pos _
    nlinarith
  -- `ε₀`, `η₀`, `δ`
  have hε₀Δ : ε₀ ≤ Δ / 5 := hε₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε₀θ : ε₀ ≤ εθ := hε₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hε₀d : ε₀ ≤ da / (4 * cs) := hε₀ ▸ min_le_right _ _
  have hε₀0 : 0 < ε₀ := hε.trans_le hεε₀
  have hκ₀ : 0 < Real.log (1 / (1 - (ms + ε₀))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hη₀1 : η₀ ≤ cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))) := hη₀ ▸ min_le_left _ _
  have hη₀2 : η₀ ≤ (ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀)) := hη₀ ▸ min_le_right _ _
  have hη₀0 : 0 < η₀ := hη₀ ▸ lt_min (by positivity) (div_pos (by linarith) (by linarith))
  obtain ⟨hδ0, hδ12, hδprod, hηδ4, hηδ2⟩ := div_six_mul_bounds hη₀0
  rw [← hδ] at hδ0 hδ12 hδprod hηδ4 hηδ2
  -- the levels
  have hmsε : ms + ε < 1 := by linarith
  set κ := Real.log (1 / (1 - (ms + ε))) with hκ_def
  clear_value κ
  have hκ0 : 0 < κ := hκ_def ▸ Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hκκ₀ : κ ≤ Real.log (1 / (1 - (ms + ε₀))) :=
    hκ_def ▸ log_one_div_one_sub_le (by linarith) (by linarith)
  have h2ηκ : 2 * η₀ * κ ≤ cθ := by
    have h1 := (le_div_iff₀ (by positivity)).mp hη₀1
    have h2 := mul_le_mul_of_nonneg_left hκκ₀ hη₀0.le
    linarith only [h1, h2]
  -- the moment conditions (Lemma `lem:theta`(ii), as `2η₀κ(m⋆ + ε) ≤ c_θ`)
  have hmom : Real.exp (2 * η₀ * κ) * ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 ∧
      Real.exp (2 * η₀ * κ) * ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤
        1 - ms - ε := by
    obtain ⟨hΦ, hΨ⟩ := htilt ε ⟨hε, hεε₀.trans hε₀θ⟩
    have hexp : Real.exp (2 * η₀ * κ) ≤ Real.exp cθ := Real.exp_le_exp.mpr h2ηκ
    have hΦ0 : 0 ≤ ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) :=
      integral_nonneg fun y ↦ (Real.exp_pos _).le
    have hΨ0 : 0 ≤ ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [(hν.1 a).2] with y hy
      exact mul_nonneg (by linarith [hy.2]) (Real.exp_pos _).le
    have := (mul_le_mul_of_nonneg_right hexp hΨ0).trans hΨ
    exact ⟨(mul_le_mul_of_nonneg_right hexp hΦ0).trans hΦ, by linarith only [this]⟩
  -- (b)
  have hshift := dInf_unitLaws_sub_le_of_le (hν.1 a) (μ := ms) (ε := 2 * ε) (by linarith) hms1
  rw [← hda] at hshift
  have hD : da - 2 * cs * ε ≤ (dInf unitLaws (ν a) (ms - 2 * ε)).toReal - ε := by
    rw [h2cs]
    linarith only [hshift, hε]
  have hεd : ε ≤ da / (4 * cs) := hεε₀.trans hε₀d
  have h4cs : 4 * cs * ε ≤ da := by
    have := mul_le_mul_of_nonneg_left hεd (by linarith : 0 ≤ 4 * cs)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  obtain ⟨-, hbound⟩ := div_two_le_and_one_add_div_le hda0 hcs0 hε hεd hD
  have h5ε : 5 * ε ≤ ms - ma := by linarith
  refine ⟨fun ℓ hℓ ↦ ?_, ⟨hD, by linarith only [h4cs], ?_, ?_⟩, ⟨by linarith only [hεθ1, hεε₀,
    hε₀θ, hms1, hma.1, h5ε], by linarith only [hma.1, h5ε, hε], by linarith only [h5ε, hε],
    by linarith only [hm₂0, hε], by linarith only [hε₀Δ, hεε₀, hc₂], hmsε,
    hκ_def ▸ log_one_div_one_sub_le (by linarith only [hε₀Δ, hεε₀, hc₂]) hmsε, hκκ₀, ?_, hmom.1,
    hmom.2, hηδ4⟩,
    ⟨by linarith only [hda2, sq_nonneg (ms - ma)],
      div_pos (pow_pos (by linarith only [hΔa, hc₂]) 2) (by norm_num), hε₀0, hη₀0, hδ0, hδ12,
      hδprod⟩⟩
  rotate_left
  · -- (b), `ε² / 8 ≤ d_a / 2`, as `d_a ≥ 2 (m⋆ - m_a)² ≥ 50 ε²`
    nlinarith only [hda2, h5ε, hε]
  · rw [hC₁]
    exact hbound
  · -- (c), the gain at the sub-optimal level
    have h1 := (le_div_iff₀ (by linarith only [hm₂0, hε₀0])).mp hη₀2
    nlinarith only [h1, hη₀0, hεε₀]
  -- (a)
  set y := Real.log (g.t ℓ) with hy_def
  obtain ⟨⟨hy1, hy2⟩, hy3, hy4⟩ : (4 / δ ^ 2 ≤ y ∧ 2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2)) ≤ y) ∧
      w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ ≤ y ∧ 2 * w₀ ≤ y := by
    simpa only [max_le_iff] using hℓ
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
  have ht : (0 : ℝ) < g.t ℓ := by
    rcases Nat.eq_zero_or_pos (g.t ℓ) with h | h
    · rw [hy_def, h, Nat.cast_zero, Real.log_zero] at hy0
      exact absurd hy0 (lt_irrefl 0)
    · exact_mod_cast h
  have hy3' : w₀ * κ / δ ≤ y :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hκκ₀ hw₀) hδ0.le).trans hy3
  -- `M_ε`
  set N : ℤ := max 1 ⌈Real.log ((1 + 2 * η₀) * κ / (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉
    with hN_def
  have hN : N = (N.toNat : ℤ) := (Int.toNat_of_nonneg (by positivity)).symm
  have hzpow : (1 - δ) ^ (-N) = ((1 - δ)⁻¹) ^ N.toNat := by
    rw [hN, zpow_neg, zpow_natCast, inv_pow, Int.toNat_natCast]
  have hlogq : 0 < Real.log (1 / (1 - δ)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hM : (1 + 2 * η₀) * κ / (2 * ε ^ 2) ≤ ((1 - δ)⁻¹) ^ N.toNat := by
    have hX : 0 < (1 + 2 * η₀) * κ / (2 * ε ^ 2) := by positivity
    have h1δ : 0 < 1 - δ := by linarith
    rw [← Real.log_le_log_iff hX (by positivity), Real.log_pow, ← one_div]
    have hceil : Real.log ((1 + 2 * η₀) * κ / (2 * ε ^ 2)) / Real.log (1 / (1 - δ)) ≤
        (N.toNat : ℝ) := by
      have h1 := Int.le_ceil (Real.log ((1 + 2 * η₀) * κ / (2 * ε ^ 2)) /
        Real.log (1 / (1 - δ)))
      have h2 : (⌈Real.log ((1 + 2 * η₀) * κ / (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ : ℝ) ≤
          (N : ℝ) := by exact_mod_cast le_max_right _ _
      have h3 : (N : ℝ) = (N.toNat : ℝ) := by exact_mod_cast hN
      linarith
    rw [div_le_iff₀ hlogq] at hceil
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mul_div_two_mul_sq_bounds hδ0 (by linarith) hη₀0 hε
    (by linarith) hκ0 hw₀ hM hηδ2 hy1 hy2 hy3' hy4
  refine ⟨⟨h1, ?_⟩, ⟨h3, h4⟩, ?_, h6, h7⟩
  · rw [Real.rpow_def_of_pos ht, ← hy_def, mul_comm y]
    exact h2
  · rw [hzpow]
    exact h5

/-- The constant of Lemmas `lem:single` and `lem:pair` at a level `r ≤ s < 1` is at most the one
at `s` (for `s = m⋆ + ε̄`: at most `C_η = (4 + 2κ(m⋆ + ε̄)) e^(2(1+2η_g))`). -/
lemma ofReal_mul_le_ofReal_mul {r s A z : ℝ} {n : ℕ} (hrs : r ≤ s) (hs : s < 1) :
    ENNReal.ofReal ((4 + 2 * Real.log (1 / (1 - r))) * Real.exp A * n ^ 2 * Real.exp z) ≤
      ENNReal.ofReal ((4 + 2 * Real.log (1 / (1 - s))) * Real.exp A * n ^ 2 * Real.exp z) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h := log_one_div_one_sub_le hrs hs
  have : 0 ≤ Real.exp A * n ^ 2 * Real.exp z := by positivity
  nlinarith

/-- [INC-P000, Lemma `lem:constA`(a)–(d)] The constants of Definition `def:constA`, for every
choice of the tilts of Lemma `lem:theta`(i) at the sub-optimal arms. (a) from `ε ≤ ε̄ ≤ Δ/5` and
`ε ≤ (1 - m⋆)/2`; (b) from Lemma `lem:single` at `r = m₂ + ε`, `η = η_g`
(`2η_g r ≤ m⋆ - r` by definition of `η_g`); (c) from Lemma `lem:pair` at `r = m⋆ + ε`,
`q = m⋆ - 3ε`, with the moment conditions of Lemma `lem:theta`(ii) (`ε ≤ ε_(θ,c)`) and
`2η_g κ(r) ≤ c_(θ,c)`, the event `m̂_(c,n') ≥ q` being `S_(n') ≥ n' q`; in (b) and (c) the
constant `(4 + 2κ(r)) e^(2(1+2η_g))` is at most `C_η` as `r ≤ m⋆ + ε̄`; (d) from
`dInf_shift_bounds` for the law `ν_a` (`d_a ≥ 2Δ² > 0`). The hypothesis `K ≥ 2` and the instance
`IsMarkovKernel ν` are not used. -/
@[nolint unusedArguments]
theorem constants_xsup {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) {as : α} (has : Bandits.gap ν as = 0)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : α → ℝ}
    (hθ : ∀ c, 0 < Bandits.gap ν c → 0 < θ c ∧ ∫ y, Real.exp (θ c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θ c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg Cη cs : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    (hCη : Cη = (4 + 2 * Real.log (1 / (1 - (ms + εb)))) * Real.exp (2 * (1 + 2 * ηg)))
    (hcs : cs = (2 - ms) / (1 - ms))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) :
    -- (a)
    (ms + ε < 1 ∧ (∀ c, 0 < Bandits.gap ν c → ∫ y, id y ∂(ν c) + ε < ms - 3 * ε) ∧
      ms - Δ + ε < ms - 2 * ε) ∧
    -- (b)
    (∀ Y : ℕ → Ω → ℝ, ProbabilityTheory.iIndepFun Y P →
      (∀ i, ProbabilityTheory.HasLaw (Y i) (ν as) P) → ∀ n : ℕ, 1 ≤ n → ∀ z : ℝ,
        P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω))
            (ms - Δ + ε)} ≤
          ENNReal.ofReal (Cη * n ^ 2 * Real.exp (-(1 + 2 * ηg) * z))) ∧
    -- (c)
    (∀ c, 0 < Bandits.gap ν c → ∀ Y : ℕ → Ω → ℝ, ProbabilityTheory.iIndepFun Y P →
      (∀ i, ProbabilityTheory.HasLaw (Y i) (ν c) P) → ∀ n n' : ℕ, 1 ≤ n → n ≤ n' → ∀ z : ℝ,
        P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω))
            (ms + ε) ∧ ms - 3 * ε ≤ (∑ i ∈ Finset.range n', Y i ω) / n'} ≤
          ENNReal.ofReal (Cη * n ^ 2 * Real.exp (-(1 + 2 * ηg) * z))) ∧
    -- (d)
    (∀ ω' ∈ Set.Ioc (0 : ℝ) 1, ε ≤ ω' * da / (16 * cs) →
      da - 2 * cs * ε ≤
          (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms - 2 * ε)).toReal -
            ε ∧
        7 / 8 * da ≤ da - 2 * cs * ε ∧
        1 / ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε) ≤ 1 / da + 3 * cs * ε / da ^ 2 ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
            2 * ε ≤ da + 2 * cs * ε ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
            2 * ε ≤ (1 + ω') * ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
              (ms - 2 * ε)).toReal - ε)) := by
  -- the instance: gaps, means, `d_a`
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by
    rw [hms]; rfl
  obtain ⟨⟨c₂, hc₂, rfl⟩, hΔle⟩ := hΔ
  have hm₂0 : 0 ≤ ms - Bandits.gap ν c₂ := by
    rw [hgap c₂]
    linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 c₂)).1]
  set Δ := Bandits.gap ν c₂ with hΔ_def
  clear_value Δ
  have hms1 : ms < 1 := hms ▸ hν.2
  -- the tilts (Lemma `lem:theta`) at the sub-optimal arms
  have htilt : ∀ c, 0 < Bandits.gap ν c → 0 < cθ c ∧ 0 < εθ c ∧ ∀ ε' ∈ Set.Ioc (0 : ℝ) (εθ c),
      Real.exp (cθ c) * ∫ y, Real.exp (θ c * (y - (ms - 3 * ε'))) ∂(ν c) ≤ 1 ∧
      Real.exp (cθ c) * ∫ y, (1 - y) * Real.exp (θ c * (y - (ms - 3 * ε'))) ∂(ν c) ≤
        1 - (ms + ε') := fun c hc ↦
    (exists_good_tilt (hν.1 c) (show ∫ x, x ∂(ν c) < ms by
      have := hgap c; simp only [id] at this; linarith) hms1).2 (θ c) (cθ c) (εθ c)
      (hθ c hc).1 (hθ c hc).2.1 (hθ c hc).2.2 (hcθ c) (hεθ c)
  -- `ε̄` and `η_g`
  have hbdd : ∀ f : {c : α // 0 < Bandits.gap ν c} → ℝ, BddBelow (Set.range f) :=
    fun f ↦ (Set.finite_range f).bddBelow
  have hεbΔ : εb ≤ Δ / 5 := hεb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hεb1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεbθ : ∀ c (hc : 0 < Bandits.gap ν c), εb ≤ εθ c := fun c hc ↦
    hεb ▸ (min_le_right _ _).trans (ciInf_le (hbdd _) ⟨c, hc⟩)
  have hεb0 : 0 < εb := hε.trans_le hεb_le
  have hκb : 0 < Real.log (1 / (1 - (ms + εb))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hηg2 : ηg ≤ (Δ - εb) / (2 * (ms - Δ + εb)) :=
    hηg ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hηgc : ∀ c (hc : 0 < Bandits.gap ν c),
      ηg ≤ cθ c / (2 * Real.log (1 / (1 - (ms + εb)))) := fun c hc ↦
    hηg ▸ (min_le_right _ _).trans (ciInf_le (hbdd _) ⟨c, hc⟩)
  have hηg0 : 0 ≤ ηg := by
    have : Nonempty {c : α // 0 < Bandits.gap ν c} := ⟨⟨a, ha⟩⟩
    rw [hηg]
    exact le_min (le_min zero_le_one (div_nonneg (by linarith) (by linarith)))
      (le_ciInf fun c ↦ div_nonneg (htilt c c.property).1.le (by positivity))
  have hmsε : ms + ε < 1 := by linarith
  refine ⟨⟨hmsε, fun c hc ↦ ?_, by linarith⟩, fun Y hind hlaw n hn z ↦ ?_,
    fun c hc Y hind hlaw n n' hn hnn' z ↦ ?_, fun ω' hω' hεω ↦ ?_⟩
  · -- (a), the sub-optimal means
    have h1 := hΔle c hc
    rw [hgap c] at h1
    linarith
  · -- (b): Lemma `lem:single` for the optimal arm, at `r = m₂ + ε`
    have hmas : ∫ x, x ∂(ν as) = ms := by
      have := hgap as
      simp only [id] at this
      linarith
    have hηr : 2 * ηg * (ms - Δ + ε) ≤ ∫ x, x ∂(ν as) - (ms - Δ + ε) := by
      have h1 := (le_div_iff₀ (by linarith)).mp hηg2
      rw [hmas]
      nlinarith
    obtain ⟨h1, h2⟩ := single_gain (hν.1 as) hind hlaw (r := ms - Δ + ε) (η := ηg)
      (by linarith) (by rw [hmas]; linarith) hηg0 hηr hn z
    refine h1.trans ((ENNReal.ofReal_le_ofReal h2).trans ?_)
    rw [hCη]
    exact ofReal_mul_le_ofReal_mul (by linarith) (by linarith)
  · -- (c): Lemma `lem:pair` for a sub-optimal arm, at `r = m⋆ + ε`, `q = m⋆ - 3ε`
    obtain ⟨hcθ0, -, hmom⟩ := htilt c hc
    obtain ⟨hΦ, hΨ⟩ := hmom ε ⟨hε, hεb_le.trans (hεbθ c hc)⟩
    have hexp : Real.exp (2 * ηg * Real.log (1 / (1 - (ms + ε)))) ≤ Real.exp (cθ c) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := (le_div_iff₀ (by positivity)).mp (hηgc c hc)
      have h2 := mul_le_mul_of_nonneg_left (log_one_div_one_sub_le (show ms + ε ≤ ms + εb by
        linarith) (by linarith)) hηg0
      linarith
    have hΦ0 : 0 ≤ ∫ y, Real.exp (θ c * (y - (ms - 3 * ε))) ∂(ν c) :=
      integral_nonneg fun y ↦ (Real.exp_pos _).le
    have hΨ0 : 0 ≤ ∫ y, (1 - y) * Real.exp (θ c * (y - (ms - 3 * ε))) ∂(ν c) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [(hν.1 c).2] with y hy
      exact mul_nonneg (by linarith [hy.2]) (Real.exp_pos _).le
    obtain ⟨h1, h2⟩ := pair_gain (hν.1 c) hind hlaw (r := ms + ε) (q := ms - 3 * ε) (θ := θ c)
      (η := ηg) (by linarith) hmsε (hθ c hc).1.le hηg0
      ((mul_le_mul_of_nonneg_right hexp hΦ0).trans hΦ)
      ((mul_le_mul_of_nonneg_right hexp hΨ0).trans hΨ) hn hnn' z
    have hn' : (0 : ℝ) < n' := by exact_mod_cast (show 0 < n' by omega)
    refine (MeasureTheory.measure_mono ?_).trans
      (h1.trans ((ENNReal.ofReal_le_ofReal h2).trans ?_))
    · intro ω hω
      have := (le_div_iff₀ hn').mp hω.2
      exact ⟨hω.1, by linarith⟩
    rw [hCη]
    exact ofReal_mul_le_ofReal_mul (by linarith) (by linarith)
  · -- (d): Lemma `lem:kinf`(v) for the law `ν_a`
    obtain ⟨-, -, hda2, -⟩ := gap_eq_and_two_mul_sq_le_toReal_dInf hν a
    rw [← hms, ← hda] at hda2
    have hda0 : 0 < da := by
      have h1 := hΔle a ha
      rw [hgap a] at h1
      nlinarith
    have hcs0 : 0 < cs := by rw [hcs]; exact div_pos (by linarith) (by linarith)
    have h16 : 16 * cs * ε ≤ da := by
      have := mul_le_mul_of_nonneg_left hεω (by linarith : 0 ≤ 16 * cs)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith [hω'.2]
    rw [hda] at hεω hda0 h16 ⊢
    rw [hcs] at hεω h16 ⊢
    obtain ⟨h1, -, h3, h4, h5⟩ :=
      dInf_shift_bounds (hν.1 a) hms1 hda0 hω'.2 hε (by linarith) hεω
    exact ⟨h1, by linarith, h3, h4, h5⟩

end Incognita.P000
