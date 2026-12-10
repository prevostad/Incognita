/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftTypes
public import Incognita.TransferBandits.LawDriftTV
public import Incognita.TransferBandits.LawDriftMean
public import Incognita.TransferBandits.LawDriftCompact

/-! # Deviation of the empirical law under a drift constraint

[INC-P002, lem:deviation]: for `p ∈ 𝒫_S`, `ε, ϱ ∈ (0, 1]` and `θ = min (ε, ϱ)`, let
`H_ϱ(r) = inf {KL(r, q) : q ∈ 𝒫_S, m(q) ≥ m(p) - ε, d(q, p) ≤ ϱ}`. For the empirical law `p̂_n` of
`n` independent draws from `p`, `P(n H_ϱ(p̂_n) > u) ≤ (n + 1)^|S| exp (-u - n θ κ)` for every
`u ≥ 0`, with `κ = θ² / 2` here (in Lean the event is `ENNReal.ofReal u < n H_ϱ(p̂_n)`, stated for
every real `u`; it is `n H_ϱ(p̂_n) > u` only when `u ≥ 0`).

## Main statements

* `measure_lt_mul_deviation_le`: the deviation bound.

## Implementation notes

The paper's rate `κ_p(θ) = inf {KL(r, p) : TV(r, p) ≥ θ}` is replaced by its lower bound from
Pinsker's inequality: an infeasible type `r` has `∑_y |r(y) - p(y)| > θ`, so `KL(r, p) ≥ θ² / 2`
(`ofReal_sq_sum_abs_sub_div_two_le_vecKL`). The infimum `H_ϱ` is taken in `ℝ≥0∞`; the paper shows
it is a minimum, which the proof does not need. The draws and the empirical vector are those of
`Incognita.TransferBandits.LawDriftTypes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- `TV(q, q') ≤ ∑_y |q(y) - q'(y)|` for probability vectors. -/
lemma ipm_tvClass_le_sum_abs {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) :
    ipm (tvClass S) q q' ≤ ∑ y, |q y - q' y| := by
  rw [ipm_tvClass (by rw [hq.2, hq'.2])]
  exact Finset.sum_le_sum fun y _ ↦ max_le (le_abs_self _) (abs_nonneg _)

/-- The divergence of a type that violates the constraints of `H_ϱ` [INC-P002, proof of
lem:deviation, Steps 1–3]: if `r ∈ 𝒫_S` and `n H_ϱ(r) > u`, then
`KL(r, p) ≥ u / n + θ · θ² / 2`. -/
lemma ofReal_le_vecKL_of_lt_mul_deviation (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {p r : S → ℝ} (hp : p ∈ probVecs S)
    (hr : r ∈ probVecs S) {ε ϱ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ) {n : ℕ} {u : ℝ}
    (hlt : ENNReal.ofReal u < n * ⨅ q ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧
      ipm 𝓕 q p ≤ ϱ}, vecKL r q) :
    ENNReal.ofReal (u / n + min ε ϱ * (min ε ϱ ^ 2 / 2)) ≤ vecKL r p := by
  set θ := min ε ϱ with hθ
  set H := ⨅ q ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ}, vecKL r q
    with hH
  by_cases hKL : vecKL r p = ⊤
  · rw [hKL]; exact le_top
  have hθ0 : 0 < θ := lt_min hε hϱ
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans hε1
  have hmean : ∀ q ∈ probVecs S, 0 ≤ vecMean q ∧ vecMean q ≤ 1 := fun q hq ↦
    ⟨vecMean_nonneg hS hq, (Finset.sum_le_sum fun y _ ↦
      mul_le_of_le_one_right (hq.1 y) (hS y y.property).2).trans_eq hq.2⟩
  have hsub : 𝓕 ⊆ tvClass S := fun f hf ↦ h𝓕.2 f hf
  have hipm : ∀ q, ipm 𝓕 q p ≤ ipm (tvClass S) q p := fun q ↦
    ipm_mono hsub h𝓕.1 (fun _ hf ↦ hf) q p
  -- Step 2: the mixture `q_θ = (1 - θ) p + θ r` is feasible, so `H ≤ (1 - θ) KL(r, p)`.
  have hH2 : H ≤ ENNReal.ofReal (1 - θ) * vecKL r p := by
    refine le_trans (biInf_le _ ⟨smul_add_smul_mem_probVecs hp hr hθ0.le hθ1, ?_, ?_⟩)
      (vecKL_mix_le_mul r p hθ0.le hθ1)
    · rw [vecMean_smul_add_smul]
      nlinarith [hmean p hp, hmean r hr, min_le_left ε ϱ]
    · have he : (1 - θ) • p + θ • r = (1 - (1 - θ)) • r + (1 - θ) • p := by
        rw [sub_sub_cancel, add_comm]
      have hp' : p = (1 - (1 - θ)) • p + (1 - θ) • p := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [he]
      conv_lhs => arg 3; rw [hp']
      rw [ipm_mix_eq h𝓕 r p p (by linarith), sub_sub_cancel]
      have h1 : ipm 𝓕 r p ≤ 1 := by
        refine (hipm r).trans ?_
        rw [ipm_tvClass (by rw [hr.2, hp.2])]
        refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq hr.2
        exact max_le (by linarith [hp.1 y]) (hr.1 y)
      calc θ * ipm 𝓕 r p ≤ θ * 1 := mul_le_mul_of_nonneg_left h1 hθ0.le
        _ ≤ ϱ := by rw [mul_one]; exact min_le_right _ _
  -- Step 1: `r` itself is infeasible, so it is far from `p` and `KL(r, p) ≥ θ² / 2`.
  have hHpos : H ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hlt
    exact (not_lt.2 bot_le) hlt
  have hfar : θ < ∑ y, |r y - p y| := by
    by_contra hle
    push Not at hle
    refine hHpos (le_antisymm ?_ bot_le)
    refine le_trans (biInf_le (fun q ↦ vecKL r q) (show r ∈ {q | q ∈ probVecs S ∧
      vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ} from ⟨hr, ?_, ?_⟩)) vecKL_self.le
    · by_contra hlt'
      push Not at hlt'
      have h := vecMean_sub_le_mul_ipm_tvClass hS hp hr
      have h2 := ipm_tvClass_le_sum_abs hp hr
      have h3 : ∑ y, |p y - r y| = ∑ y, |r y - p y| :=
        Finset.sum_congr rfl fun y _ ↦ abs_sub_comm _ _
      linarith [min_le_left ε ϱ]
    · have h2 := ipm_tvClass_le_sum_abs hr hp
      by_contra hlt'
      push Not at hlt'
      linarith [hipm r, min_le_right ε ϱ]
  have hpin : ENNReal.ofReal (θ ^ 2 / 2) ≤ vecKL r p := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr hp)
    have := pow_le_pow_left₀ hθ0.le hfar.le 2
    linarith
  -- Step 3: combine in the reals.
  set k := (vecKL r p).toReal with hk
  have hKLk : vecKL r p = ENNReal.ofReal k := (ENNReal.ofReal_toReal hKL).symm
  rw [hKLk] at hH2 hpin ⊢
  rw [← ENNReal.ofReal_mul (by linarith)] at hH2
  have hHtop : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH2
  have hHh : H = ENNReal.ofReal H.toReal := (ENNReal.ofReal_toReal hHtop).symm
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  rw [hHh, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hk0)] at hH2
  have hθk : θ ^ 2 / 2 ≤ k := (ENNReal.ofReal_le_ofReal_iff hk0).1 hpin
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hlt
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have huh : u < n * H.toReal := by
    rw [hHh, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le,
      ENNReal.ofReal_lt_ofReal_iff'] at hlt
    exact hlt.1
  refine ENNReal.ofReal_le_ofReal ?_
  have : u / n < H.toReal := by rw [div_lt_iff₀ hnpos]; linarith
  nlinarith

/-- **Deviation under a `d`-constraint** [INC-P002, lem:deviation]: for independent draws `X j` of
a law `P` carried by `S ⊆ [0,1]`, `p = lawVec S P`, `ε ∈ (0, 1]`, `ϱ > 0` and `θ = min (ε, ϱ)`,
the empirical vector `p̂_n` of the first `n` draws satisfies
`P(n H_ϱ(p̂_n) > max (u, 0)) ≤ (n + 1)^|S| exp (-u - n θ κ)` for every real `u` (the event is
`ENNReal.ofReal u < n H_ϱ(p̂_n)`, so for `u ≥ 0` it is the paper's `n H_ϱ(p̂_n) > u`), with
`H_ϱ(r) = inf {KL(r, q) : q ∈ 𝒫_S, m(q) ≥ m(p) - ε, d_𝓕(q, p) ≤ ϱ}` and `κ = θ² / 2 ≤ κ_p(θ)`.
(The paper's hypothesis `u ≥ 0` enters through `ENNReal.ofReal u`: for `u < 0` the event
`n H_ϱ(p̂_n) > u` is the whole space and the bound fails. The paper's `ϱ ≤ 1` is not used.) -/
lemma measure_lt_mul_deviation_le [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hP : P (↑S : Set ℝ)ᶜ = 0)
    (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P) (hind : iIndepFun X μ)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) {ε ϱ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ)
    (n : ℕ) (u : ℝ) :
    μ {ω | ENNReal.ofReal u < n * ⨅ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤ vecMean q ∧
        ipm 𝓕 q (lawVec S P) ≤ ϱ}, vecKL (empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
          if X j ω = (y : ℝ) then 1 else 0) n) q} ≤
      (n + 1) ^ S.card *
        ENNReal.ofReal (Real.exp (-(u + n * (min ε ϱ * (min ε ϱ ^ 2 / 2))))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := measure_empVec_mem_le hP hX hlaw hind n
    (A := {r | ENNReal.ofReal u < n * ⨅ q ∈ {q ∈ probVecs S | vecMean (lawVec S P) - ε ≤
      vecMean q ∧ ipm 𝓕 q (lawVec S P) ≤ ϱ}, vecKL r q})
    (K := u / n + min ε ϱ * (min ε ϱ ^ 2 / 2)) fun r hrA hr ↦
      ofReal_le_vecKL_of_lt_mul_deviation hS h𝓕 (lawVec_mem_probVecs hP) hr hε hε1 hϱ hrA
  refine h.trans_eq ?_
  congr 3
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  field_simp

end Incognita.TransferBandits
