/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftChecks
public import Mathlib.Analysis.Convex.Hull

/-! # P002: weak duality for the programme

Proof of [INC-P002, lem:weak-duality] (`weak_duality`), following the paper: Step 1 (the
Lagrangian) is `sum_mul_sub_le_ipm_of_mem_convexHull` (`(q - q') g ≤ d(q, q')` for `g` in the
convex hull of `𝓕 ∪ {1 - f : f ∈ 𝓕}`: a half-space contains the generators, hence their convex
hull); Step 2 (minimising each bracket) is `sum_mul_log_add_one_le`, termwise from
`log t ≤ t - 1` at `t = q(y) φ(y) / ρ(y)` (the minimum over `u` of
`ρ(y) log (ρ(y)/u) + u φ(y)`, attained at `u = ρ(y)/φ(y)`).
-/

@[expose] public section

open Incognita.TransferBandits Finset

open scoped ENNReal

namespace Incognita.P002

variable {S : Finset ℝ}

/-- Step 1 of [INC-P002, proof of lem:weak-duality]: for `q, q'` of equal total mass and `g` a
convex combination of functions `f` and `1 - f` with `f ∈ 𝓕`,
`∑_y g(y)(q(y) - q'(y)) ≤ d(q, q')`. -/
lemma sum_mul_sub_le_ipm_of_mem_convexHull {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' : S → ℝ} (hqq' : ∑ y, q y = ∑ y, q' y) {g : S → ℝ}
    (hg : g ∈ convexHull ℝ (𝓕 ∪ (fun f ↦ 1 - f) '' 𝓕)) :
    ∑ y, g y * (q y - q' y) ≤ ipm 𝓕 q q' := by
  have hlin : IsLinearMap ℝ fun g : S → ℝ ↦ ∑ y, g y * (q y - q' y) :=
    ⟨fun g₁ g₂ ↦ by simp [add_mul, sum_add_distrib],
      fun t g ↦ by simp [mul_sum, mul_assoc]⟩
  have hf : ∀ f ∈ 𝓕, |∑ y, f y * (q y - q' y)| ≤ ipm 𝓕 q q' := fun f hf ↦
    le_ciSup (bddAbove_ipm h𝓕.2 q q') ⟨f, hf⟩
  refine convexHull_min (fun g hg ↦ ?_) (convex_halfSpace_le hlin (ipm 𝓕 q q')) hg
  rcases hg with hg | ⟨f, hf𝓕, rfl⟩
  · exact (le_abs_self _).trans (hf g hg)
  · have e : ∑ y, (1 - f) y * (q y - q' y) = -∑ y, f y * (q y - q' y) := by
      simp only [Pi.sub_apply, Pi.one_apply, sub_mul, one_mul, sum_sub_distrib, hqq', sub_self,
        zero_sub]
    change ∑ y, (1 - f) y * (q y - q' y) ≤ ipm 𝓕 q q'
    rw [e]
    exact (neg_le_abs _).trans (hf f hf𝓕)

/-- Step 2 of [INC-P002, proof of lem:weak-duality]: for `ρ, q ∈ 𝒫_S` with `q > 0` wherever
`ρ > 0`, and `φ > 0` on `S`,
`E_ρ log φ + 1 ≤ ∑_{ρ(y) > 0} ρ(y) log (ρ(y)/q(y)) + ∑_y q(y) φ(y)`. -/
lemma sum_mul_log_add_one_le {ρ q φ : S → ℝ} (hρ : ρ ∈ probVecs S) (hq : q ∈ probVecs S)
    (hρq : ∀ y, 0 < ρ y → 0 < q y) (hφ : ∀ y, 0 < φ y) :
    ∑ y, ρ y * Real.log (φ y) + 1 ≤
      (∑ y, if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) + ∑ y, q y * φ y := by
  have hterm : ∀ y, ρ y * Real.log (φ y) + ρ y ≤
      (if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) + q y * φ y := by
    intro y
    split_ifs with hy
    · have hqy := hρq y hy
      have ht : 0 < φ y / (ρ y / q y) := div_pos (hφ y) (div_pos hy hqy)
      have hlog := Real.log_le_sub_one_of_pos ht
      rw [Real.log_div (hφ y).ne' (div_pos hy hqy).ne'] at hlog
      have hmul : ρ y * (φ y / (ρ y / q y)) = q y * φ y := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlog hy.le]
    · have hy0 : ρ y = 0 := le_antisymm (not_lt.1 hy) (hρ.1 y)
      rw [hy0]
      simpa using mul_nonneg (hq.1 y) (hφ y).le
  calc ∑ y, ρ y * Real.log (φ y) + 1 = ∑ y, (ρ y * Real.log (φ y) + ρ y) := by
        rw [sum_add_distrib, hρ.2]
    _ ≤ ∑ y, ((if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) + q y * φ y) :=
        sum_le_sum fun y _ ↦ hterm y
    _ = _ := sum_add_distrib

/-- [INC-P002, Lemma `lem:weak-duality`] For `g` a convex combination of `f`, `1 - f` (`f ∈ 𝓕`)
and `φ = (σ g - λ id)/x + ζ > 0`, `φ' = ζ' - σ g / c > 0` on `S`,
`J_a(x, c; μ) ≥ x (E_{ν_a} log φ + 1 - ζ) + c (E_{ν'_a} log φ' + 1 - ζ') + λ μ - σ L_a`.
`S ⊆ [0,1]`, `|S| ≥ 2` and `L_a > 0` are not used. -/
theorem weak_duality
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {l : ℝ} (_hl : 0 < l)
    {r r' : S → ℝ} (hr : r ∈ probVecs S) (hr' : r' ∈ probVecs S)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (μ : ℝ) {lam σ : ℝ} (hlam : 0 ≤ lam) (hσ : 0 ≤ σ)
    {g : S → ℝ} (hg : g ∈ convexHull ℝ (𝓕 ∪ (fun f ↦ 1 - f) '' 𝓕)) {ζ ζ' : ℝ}
    (hφ : ∀ y : S, 0 < (σ * g y - lam * y) / x + ζ)
    (hφ' : ∀ y : S, 0 < ζ' - σ * g y / c) :
    ENNReal.ofReal
        (x * (∑ y, r y * Real.log ((σ * g y - lam * y) / x + ζ) + 1 - ζ) +
          c * (∑ y, r' y * Real.log (ζ' - σ * g y / c) + 1 - ζ') + lam * μ - σ * l) ≤
      programme 𝓕 l r r' μ x c := by
  refine le_iInf₂ fun p hp ↦ ?_
  obtain ⟨hq, hq', hμq, hd⟩ := hp
  unfold vecKL
  split_ifs with h1 h2 h2
  rotate_left
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', add_top]; exact le_top
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]; exact le_top
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]; exact le_top
  have hB₁ := sum_mul_log_add_one_le hr hq h1 hφ
  have hB₂ := sum_mul_log_add_one_le hr' hq' h2 hφ'
  set K₁ := ∑ y, if 0 < r y then r y * Real.log (r y / p.1 y) else 0
  set K₂ := ∑ y, if 0 < r' y then r' y * Real.log (r' y / p.2 y) else 0
  set G := ∑ y, p.1 y * g y
  set G' := ∑ y, p.2 y * g y
  refine (ENNReal.ofReal_le_ofReal (q := x * K₁ + c * K₂) ?_).trans
    ((ENNReal.ofReal_add_le).trans_eq (by rw [ENNReal.ofReal_mul hx.le, ENNReal.ofReal_mul hc.le]))
  have hs₁ : ∑ y, p.1 y * ((σ * g y - lam * y) / x + ζ) = (σ * G - lam * vecMean p.1) / x + ζ := by
    have e : ∀ y, p.1 y * ((σ * g y - lam * y) / x + ζ) =
        (σ * (p.1 y * g y) - lam * (p.1 y * y)) / x + ζ * p.1 y := fun y ↦ by ring
    rw [sum_congr rfl fun y _ ↦ e y, sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, hq.2, mul_one, vecMean]
  have hs₂ : ∑ y, p.2 y * (ζ' - σ * g y / c) = ζ' - σ * G' / c := by
    have e : ∀ y, p.2 y * (ζ' - σ * g y / c) = ζ' * p.2 y - σ * (p.2 y * g y) / c := fun y ↦ by
      ring
    rw [sum_congr rfl fun y _ ↦ e y, sum_sub_distrib, ← sum_div, ← mul_sum, ← mul_sum, hq'.2,
      mul_one]
  rw [hs₁] at hB₁
  rw [hs₂] at hB₂
  have hGG' : G - G' ≤ l := by
    have h := sum_mul_sub_le_ipm_of_mem_convexHull h𝓕 (hq.2.trans hq'.2.symm) hg
    have e : ∑ y, g y * (p.1 y - p.2 y) = G - G' := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ ↦ by ring
    linarith
  have hx₁ : x * ((σ * G - lam * vecMean p.1) / x) = σ * G - lam * vecMean p.1 :=
    mul_div_cancel₀ _ hx.ne'
  have hc₁ : c * (σ * G' / c) = σ * G' := mul_div_cancel₀ _ hc.ne'
  have h₁ := mul_le_mul_of_nonneg_left hB₁ hx.le
  have h₂ := mul_le_mul_of_nonneg_left hB₂ hc.le
  nlinarith [mul_le_mul_of_nonneg_left hGG' hσ, mul_le_mul_of_nonneg_left hμq hlam]

end Incognita.P002
