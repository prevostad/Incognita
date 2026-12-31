/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.TwoFull
public import Incognita.P012.TwoInstance

/-! # P012, after `thm:fluct` and `cor:twofull`: the bound when `x` is large, and in the case of
equality

Proofs of the frozen statements on the bound `x² D / (KL + 2 (x - 1) Ch_{1/2})` in the text after
[INC-P012, Theorem `thm:fluct` and Corollary `cor:twofull`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `tendsto_sq_mul_div_div`: the bound divided by `x` tends to `D / (2 Ch_{1/2})`;
* `bhattacharyya_bound_regimes`: the two regimes of the bound of `thm:fluct`;
* `twoInstance_bhattacharyya`: the class `Θ_p` is in the first regime;
* `twoFull_bounds_tendsto`: the limits of the two bounds on `κ(θ^q)` divided by `x`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

/-- For `k < ∞` and `0 < B < ∞`, `x² D / (k + 2 (x - 1) B)` divided by `x` tends to `D / (2 B)` as
`x → ∞`: it is `D / (k / x + 2 (1 - 1 / x) B)`. -/
lemma tendsto_sq_mul_div_div {D : ℝ} {k B : ℝ≥0∞} (hk : k ≠ ∞) (hB0 : B ≠ 0) (hB : B ≠ ∞) :
    Tendsto (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * D) / (k + ENNReal.ofReal (2 * (x - 1)) * B) /
      ENNReal.ofReal x) atTop (𝓝 (ENNReal.ofReal D / (2 * B))) := by
  have hb : 0 < B.toReal := ENNReal.toReal_pos hB0 hB
  have hv : 0 ≤ k.toReal := ENNReal.toReal_nonneg
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun x : ℝ ↦ D / (k.toReal * x⁻¹ + 2 * (1 - x⁻¹) * B.toReal)) atTop
      (𝓝 (D / (k.toReal * 0 + 2 * (1 - 0) * B.toReal))) :=
    tendsto_const_nhds.div ((hinv.const_mul _).add (((hinv.const_sub 1).const_mul 2).mul_const _))
      (by simpa using hb.ne')
  have hD : ENNReal.ofReal (D / (k.toReal * 0 + 2 * (1 - 0) * B.toReal)) =
      ENNReal.ofReal D / (2 * B) := by
    rw [mul_zero, zero_add, sub_zero, mul_one, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hB, ENNReal.ofReal_ofNat]
  rw [← hD]
  refine (ENNReal.tendsto_ofReal hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hxb : 0 < 2 * (x - 1) * B.toReal := mul_pos (by linarith) hb
  nth_rw 2 [← ENNReal.ofReal_toReal hk, ← ENNReal.ofReal_toReal hB]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hv hxb.le,
    ← ENNReal.ofReal_div_of_pos (by linarith), ← ENNReal.ofReal_div_of_pos hx0]
  congr 1
  have h1 : k.toReal * x⁻¹ + 2 * (1 - x⁻¹) * B.toReal =
      (k.toReal + 2 * (x - 1) * B.toReal) / x := by
    field_simp
  rw [h1]
  have h2 : k.toReal + 2 * (x - 1) * B.toReal ≠ 0 := by linarith
  field_simp

/-- `x D / C` divided by `x` is `D / C`, in `[0, ∞]`, for `x > 0`. -/
lemma ofReal_mul_div_div_ofReal {x : ℝ} (hx : 0 < x) (D : ℝ) (C : ℝ≥0∞) :
    ENNReal.ofReal (x * D) / C / ENNReal.ofReal x = ENNReal.ofReal D / C := by
  rw [ENNReal.ofReal_mul hx.le, mul_div_assoc, mul_comm, mul_div_assoc,
    ENNReal.div_self (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top, mul_one]

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Two regimes" after it] Let `λ ∈ Λ(θ)` differ from
`θ` on one arm `b` only, with `KL(θ_b, λ_b) < ∞`. (a) When `2 Ch_{1/2}(θ_b, λ_b) = KL(θ_b, λ_b)`,
the bound of the theorem equals `x Δ_b(θ) / KL(θ_b, λ_b)`; (b) its quotient by
`x Δ_b(θ) / (2 Ch_{1/2}(θ_b, λ_b))` tends to `1` as `x → ∞`. -/
theorem bhattacharyya_bound_regimes {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ) {b : α}
    (hlb : l b ≠ θ b) (hlc : ∀ c, c ≠ b → l c = θ c)
    (hkl : InformationTheory.klDiv (θ b) (l b) ≠ ⊤) :
    (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b) =
        InformationTheory.klDiv (θ b) (l b) →
      ∀ x : ℝ, 1 < x →
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
            (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
              Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) =
          ENNReal.ofReal (x * Bandits.gap θ b) / InformationTheory.klDiv (θ b) (l b)) ∧
    Filter.Tendsto (fun x : ℝ ↦
        ENNReal.ofReal (x ^ 2 * Bandits.gap θ b) /
            (InformationTheory.klDiv (θ b) (l b) + ENNReal.ofReal (2 * (x - 1)) *
              Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b)) /
          (ENNReal.ofReal (x * Bandits.gap θ b) /
            (2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2) (θ b) (l b))))
      Filter.atTop (nhds 1) := by
  obtain ⟨hb, hle, -, -⟩ := two_mul_chernoffCoeff_half_le_klDiv hΘ one_lt_two hθ hl hlb hlc hkl
  have hgap : 0 < gap θ b := by
    obtain ⟨a, ha⟩ := hΘ.2 θ hθ
    exact ha b (bestArm_eq_of_forall_gap_pos ha ▸ hb)
  have hpos := chernoffCoeff_half_pos ((hΘ.1 hθ).1 b) ((hΘ.1 hl.1.1).1 b) hlb.symm
  set B := chernoffCoeff (1 / 2) (θ b) (l b)
  set k := klDiv (θ b) (l b)
  have h2B : 2 * B ≠ ∞ := ne_top_of_le_ne_top hkl hle
  have h2B0 : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
  have hB : B ≠ ∞ := fun h ↦ h2B (by simp [h])
  refine ⟨fun heq x hx ↦ ?_, ?_⟩
  · have hx0 : 0 < x := by linarith
    have hden : k + ENNReal.ofReal (2 * (x - 1)) * B = ENNReal.ofReal x * k := by
      rw [mul_comm 2 (x - 1), ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_ofNat, mul_assoc,
        heq]
      nth_rw 1 [← one_mul k]
      rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith),
        add_sub_cancel]
    rw [hden, sq, mul_assoc, ENNReal.ofReal_mul hx0.le,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hx0).ne' ENNReal.ofReal_ne_top]
  · have hc0 : ENNReal.ofReal (gap θ b) / (2 * B) ≠ 0 :=
      (ENNReal.div_pos (ENNReal.ofReal_pos.2 hgap).ne' h2B).ne'
    have hct : ENNReal.ofReal (gap θ b) / (2 * B) ≠ ∞ :=
      ENNReal.div_ne_top ENNReal.ofReal_ne_top h2B0
    have h := ENNReal.Tendsto.div_const (tendsto_sq_mul_div_div (D := gap θ b) hkl hpos.ne' hB)
      (b := ENNReal.ofReal (gap θ b) / (2 * B)) (Or.inr hc0)
    rw [ENNReal.div_self hc0 hct] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
    rw [ENNReal.ofReal_mul hx.le (q := gap θ b), mul_div_assoc (ENNReal.ofReal x),
      div_eq_mul_inv _ (ENNReal.ofReal x * _), ENNReal.mul_inv (Or.inl hx')
        (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- [INC-P012, Theorem `thm:fluct`, the paragraph "Two regimes" after it, (a), the class `Θ_p`] For
`p ∈ (1/2, 1)`, `θ^p` is confusing for `θ°` and differs from it on the arm `false` only, with
`KL(θ°_2, θ^p_2) < ∞`, and `2 Ch_{1/2}(θ°_2, θ^p_2) = KL(θ°_2, θ^p_2)`: the divergence is
`Ch_1(θ°_2, θ^p_2) ≤ 2 Ch_{1/2}(θ°_2, θ^p_2)`. -/
theorem twoInstance_bhattacharyya {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance 0,
      Incognita.BatchedBandits.twoArmInstance p}) :
    Incognita.BatchedBandits.twoArmInstance p ∈
      Incognita.BatchedBandits.confusing Θ (Incognita.BatchedBandits.twoArmInstance 0) ∧
    Incognita.BatchedBandits.twoArmInstance p false ≠
      Incognita.BatchedBandits.twoArmInstance 0 false ∧
    (∀ c, c ≠ false → Incognita.BatchedBandits.twoArmInstance p c =
      Incognita.BatchedBandits.twoArmInstance 0 c) ∧
    InformationTheory.klDiv (Incognita.BatchedBandits.twoArmInstance 0 false)
      (Incognita.BatchedBandits.twoArmInstance p false) ≠ ⊤ ∧
    2 * Incognita.BatchedBandits.chernoffCoeff (1 / 2)
        (Incognita.BatchedBandits.twoArmInstance 0 false)
        (Incognita.BatchedBandits.twoArmInstance p false) =
      InformationTheory.klDiv (Incognita.BatchedBandits.twoArmInstance 0 false)
        (Incognita.BatchedBandits.twoArmInstance p false) := by
  have hS := isStructuredClass_twoInstance hp hp1
  have hconf := twoArmInstance_mem_confusing hp
  have hkl := klDiv_twoArmInstance_ne_top 0 (by linarith : 0 < (p : ℝ)) hp1 false
  have hne : twoArmInstance p false ≠ twoArmInstance 0 false := fun h ↦ by
    have h1 := meanVec_twoArmInstance p false
    have h2 := meanVec_twoArmInstance 0 false
    simp only [meanVec, Bool.false_eq_true, ite_false, Set.Icc.coe_zero] at h1 h2
    rw [h, h2] at h1
    linarith
  have hoth (c : Bool) (hc : c ≠ false) : twoArmInstance p c = twoArmInstance 0 c := by
    obtain rfl : c = true := by simpa using hc
    exact twoArmInstance_true _ _
  refine ⟨hΘ ▸ hconf, hne, hoth, hkl, le_antisymm
    (two_mul_chernoffCoeff_half_le_klDiv hS one_lt_two (Or.inl rfl) hconf hne hoth hkl).2.1 ?_⟩
  have := ((hS.1 (Or.inl rfl)).1 false).1
  have := ((hS.1 (Or.inr rfl)).1 false).1
  have h1 : klDiv (twoArmInstance 0 false) (twoArmInstance p false) =
      chernoffCoeff 1 (twoArmInstance 0 false) (twoArmInstance p false) := by
    rw [klDiv_twoArmInstance]
    simp only [Bool.false_eq_true, ite_false, Set.Icc.coe_zero]
    rw [LMLExplore.klBer_zero_left hp1, ← chernoffCoeff_one_dirac_bernoulliMeasure hp1]
    simp [twoArmInstance]
  rw [h1]
  exact chernoffCoeff_le_two_mul_half _ _ (by norm_num)

/-- [INC-P012, Corollary `cor:twofull`, the limits of the two bounds on `κ` in the text after it]
For `0 < q < 1/2 < r < 1`, the bounds `x² (1/2 - q) / (kl(q, r) + 2 (x - 1) Bh_{q,r})` and
`x (1/2 - q) / Ch⋆_{q,r}` of `κ(θ^q)`, divided by `x`, tend to `(1/2 - q) / (2 Bh_{q,r})` and
`(1/2 - q) / Ch⋆_{q,r}` as `x → ∞`; the second quotient is constant. -/
theorem twoFull_bounds_tendsto {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Bh Chs : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false)) :
    Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2 * (1 / 2 - q)) /
        (LMLExplore.klBer q r + ENNReal.ofReal (2 * (x - 1)) * Bh) / ENNReal.ofReal x)
      Filter.atTop (nhds (ENNReal.ofReal (1 / 2 - q) / (2 * Bh))) ∧
    (∀ x : ℝ, 0 < x → ENNReal.ofReal (x * (1 / 2 - q)) / Chs / ENNReal.ofReal x =
      ENNReal.ofReal (1 / 2 - q) / Chs) ∧
    Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (x * (1 / 2 - q)) / Chs / ENNReal.ofReal x)
      Filter.atTop (nhds (ENNReal.ofReal (1 / 2 - q) / Chs)) := by
  obtain ⟨-, -, hpos, hlt, -⟩ := twoFull_constants hq hq2 hr2 hr rfl hBh hChs
  have hkl : LMLExplore.klBer q r ≠ ∞ := by
    simpa [klDiv_twoArmInstance] using klDiv_twoArmInstance_ne_top q (by linarith) hr false
  have hB0 : Bh ≠ 0 := fun h ↦ hpos.ne' (by simp [h])
  have hB : Bh ≠ ∞ := fun h ↦ hlt.ne_top (by simp [h])
  have hconst (x : ℝ) (hx : 0 < x) := ofReal_mul_div_div_ofReal hx (1 / 2 - q) Chs
  refine ⟨tendsto_sq_mul_div_div hkl hB0 hB, hconst, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (hconst x hx).symm

end Incognita.P012
