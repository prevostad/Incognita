/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Chernoff
public import Incognita.P004.KeyExpect

/-! # P004, Proposition `prop:key` and the constants of Theorem `thm:main`

* `lintegral_smallGood_le`: the term of a small good part has expectation at most
  `3e M⁵/s²` (Steps 5–6 of the proof of [INC-P004, Proposition `prop:key`], through Hölder and
  Bennett; no count of the big jumps is needed, since Bennett's bound holds whatever their number).
* `tsum_lintegral_bigJumps_lt_top`: the terms of several big jumps are summable (Step 4).
* `devFunctional_lt_top` ([INC-P004, Proposition `prop:key`]): `Γ(P, μ) < ∞` for `P ∈ 𝒮_2` and
  `μ < m(P)`. The supremum over `s` of `w_s` is at most the one-jump term plus the sum over `s` of
  the other terms (`devWeight_le_split`); each has a finite expectation.
* `Incognita.P004.main_constants` ([INC-P004, Theorem `thm:main`, the constants]).

The exponent of Hölder's inequality is explicit: `γ = 1/(1-θ)` with
`θ = min(1/2, (1-μ)δ/(2(E(1-X)² + 1)))`, so that `E_P((1-X)/(1-μ))^γ ≤ 1` by
`lintegral_rpow_one_sub_mul_le_one` (instead of the continuity argument of
[INC-P004, Lemma `lem:moments`(b)]), and `β = δθ/20`, so that Bennett's exponent `δ/(4β)` times `θ`
is `5`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- **A small good part** [INC-P004, proof of Proposition `prop:key`, Steps 5–6]: with the
exponent `γ = 1/(1-θ)`, `β` with `θ δ/(4β) = 5`, and `M ≥ max((1-μ)/β, 2ev/(δβ))`,
`E[1{G_s < sδ/2} s e ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k Z_l)] ≤ 3e M⁵/s²`: Hölder gives at most
`s e (2s+1) ℙ(G_s < sδ/2)^θ`, and `ℙ(G_s < sδ/2)^θ ≤ (M/s)⁵` (Bennett if `s ≥ M`, trivially
otherwise). -/
lemma lintegral_smallGood_le (hP : P ∈ semiBoundedMomentLaws 2) (hμ : μ < ∫ x, id x ∂P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ2 : (1 - θ)⁻¹ ≤ 2)
    (hγ : ((1 - θ)⁻¹ - 1) * ∫ x, (1 - x) ^ 2 ∂P ≤ (1 - μ) * (∫ x, id x ∂P - μ))
    {β : ℝ} (hβ : 0 < β) (hβθ : (∫ x, id x ∂P - μ) / (4 * β) * θ = 5) {M : ℝ}
    (hM1 : (1 - μ) / β ≤ M)
    (hM2 : 2 * Real.exp 1 * (2 * (1 - μ) ^ 2 + 2 * ∫ y, (y - μ) ^ 2 ∂P) /
      ((∫ x, id x ∂P - μ) * β) ≤ M) {s : ℕ} (hs : 1 ≤ s) :
    ∫⁻ x, (if ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) <
          s * (∫ x, id x ∂P - μ) / 2 then
        ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
          ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))
        else 0) ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal (3 * Real.exp 1 * M ^ 5 / s ^ 2) := by
  have hS := hP.1
  have := hS.1
  set Q := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  set δ := ∫ x, id x ∂P - μ with hδ
  set c := 1 - μ with hc
  set v := 2 * c ^ 2 + 2 * ∫ y, (y - μ) ^ 2 ∂P with hv
  have hc0 : 0 < c := by linarith [integral_id_le_one hS]
  have hδ0 : 0 < δ := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have h2 : Integrable (fun x ↦ (1 - x) ^ 2) P := (integrable_sub_sq hP 1).congr
    (ae_of_all _ fun x ↦ by simp only; ring)
  set E := {x : ℕ → ℝ | ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2}
    with hE
  have hEm : MeasurableSet E := by
    refine measurableSet_lt (Finset.measurable_sum _ fun l _ ↦ ?_) measurable_const
    exact (Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const (measurable_id.sub_const μ)).comp (measurable_pi_apply l)
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k x ↦
    ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ)) with hf
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    Finset.measurable_prod _ fun l _ ↦ (by fun_prop : Measurable fun y : ℝ ↦
      ENNReal.ofReal (1 - k / (2 * c * s) * (y - μ))).comp (measurable_pi_apply l)
  have heq : (fun x ↦ (if ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2
      then ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1), f k x else 0)) =
      fun x ↦ ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1), E.indicator (f k) x := by
    ext x
    by_cases hx : x ∈ E
    · have hx' := hx
      simp only [hE, Set.mem_ofPred_eq] at hx'
      simp only [hx', ↓reduceIte, Set.indicator_of_mem hx]
    · have hx' := hx
      simp only [hE, Set.mem_ofPred_eq] at hx'
      simp only [hx', ↓reduceIte, Set.indicator_of_notMem hx, Finset.sum_const_zero, mul_zero]
  -- the probability of the event
  have hPE : Q E ^ θ ≤ ENNReal.ofReal ((M / s) ^ 5) := by
    by_cases hMs : M ≤ s
    · have hcs : c ≤ β * s := by
        rw [div_le_iff₀ hβ] at hM1
        nlinarith
      have hρ : 2 * Real.exp 1 * v / (δ * β * s) ≤ M / s := by
        rw [show δ * β * s = (δ * β) * s by ring, ← div_div]
        exact div_le_div_of_nonneg_right hM2 hs0.le
      have hρ1 : 2 * Real.exp 1 * v / (δ * β * s) ≤ 1 :=
        hρ.trans ((div_le_one hs0).2 hMs)
      have hb := measure_goodPart_lt_le hS (integrable_sub_sq hP μ) hμ hδ hv hβ hs hcs hρ1
      have hρ0 : 0 ≤ 2 * Real.exp 1 * v / (δ * β * s) := by positivity
      calc Q E ^ θ ≤ ENNReal.ofReal ((2 * Real.exp 1 * v / (δ * β * s)) ^ (δ / (4 * β))) ^ θ :=
            ENNReal.rpow_le_rpow hb hθ0.le
        _ = ENNReal.ofReal ((2 * Real.exp 1 * v / (δ * β * s)) ^ (5 : ℝ)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le, ← Real.rpow_mul hρ0, hβθ]
        _ ≤ ENNReal.ofReal ((M / s) ^ 5) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact pow_le_pow_left₀ hρ0 hρ 5
    · push Not at hMs
      have h1 : (1 : ℝ) ≤ (M / s) ^ 5 := one_le_pow₀ ((one_le_div hs0).2 hMs.le)
      calc Q E ^ θ ≤ 1 := ENNReal.rpow_le_one prob_le_one hθ0.le
        _ ≤ ENNReal.ofReal ((M / s) ^ 5) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal h1
  -- Hölder for each grid point
  have hk : ∀ k ∈ range (2 * s + 1), ∫⁻ x, E.indicator (f k) x ∂Q ≤ Q E ^ θ := by
    intro k hk
    have hk' : (k : ℝ) ≤ 2 * s := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hlam : (k : ℝ) / (2 * c * s) ∈ Icc 0 (1 / (1 - μ)) := by
      refine ⟨by positivity, ?_⟩
      rw [← hc, div_le_div_iff₀ (by positivity) hc0]
      nlinarith
    exact lintegral_indicator_prod_le hS hμ h2 hθ0 hθ1 hγ2 hγ hEm hlam s
  rw [heq, lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ (hfm k).indicator hEm),
    lintegral_finsetSum _ fun k _ ↦ (hfm k).indicator hEm]
  calc ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1), ∫⁻ x, E.indicator (f k) x ∂Q
      ≤ ENNReal.ofReal (s * Real.exp 1) * ∑ _k ∈ range (2 * s + 1), ENNReal.ofReal ((M / s) ^ 5) :=
        by gcongr with k hk'; exact (hk k hk').trans hPE
    _ = ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1) * (M / s) ^ 5) := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        ring_nf
    _ ≤ ENNReal.ofReal (3 * Real.exp 1 * M ^ 5 / s ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        rw [div_pow, le_div_iff₀ (by positivity)]
        have : s * Real.exp 1 * (2 * s + 1) * (M ^ 5 / s ^ 5) * s ^ 2 =
            Real.exp 1 * M ^ 5 * ((2 * s + 1) / s ^ 2) := by
          field_simp
        rw [this]
        have h3 : (2 * s + 1) / (s : ℝ) ^ 2 ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have : 0 ≤ Real.exp 1 * M ^ 5 := by positivity
        nlinarith

/-- `E[(μ - X)²/β] < ∞` under a second moment. -/
lemma lintegral_sq_div_lt_top (hP : P ∈ semiBoundedMomentLaws 2) (β : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((μ - y) ^ 2 / β) ∂P < ⊤ :=
  Integrable.lintegral_lt_top (((integrable_sub_sq hP μ).div_const β).congr
    (ae_of_all _ fun y ↦ by simp only; ring))

/-- **Several big jumps** [INC-P004, proof of Proposition `prop:key`, Step 4]: the middle terms
of `devWeight_le_split` have a summable expectation. With `e_s = E[Y 1{Y > βs}] ≤ w/(βs)`, the
`s`-th expectation is `s ∑_{2 ≤ k ≤ s} C(s, k) (k D e_s/s)^k` (`lintegral_bigJumps_eq`), at most
`2 s (e D e_s)² ≤ 2(eD)² (w/β) e_s` once `e D w/(βs) ≤ 1/2` (`sum_choose_mul_pow_le`), and
`∑_s e_s ≤ w/β` (`tsum_lintegral_ite_le`); the finitely many other `s` add a finite sum. -/
lemma tsum_lintegral_bigJumps_lt_top (hP : P ∈ semiBoundedMomentLaws 2) {β D : ℝ} (hβ : 0 < β)
    (hD : 0 ≤ D) :
    ∑' s : ℕ, ∫⁻ x, ∑ k ∈ Finset.Icc 2 (s + 1), ∑ B ∈ powersetCard k (range (s + 1)),
        ENNReal.ofReal ((s + 1 : ℕ) : ℝ) * ∏ l ∈ B, ENNReal.ofReal (k * D / ((s + 1 : ℕ) : ℝ) *
          (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then μ - x l else 0))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) < ⊤ := by
  have := hP.1.1
  set W := ∫ y, (y - μ) ^ 2 ∂P with hW
  have hW0 : 0 ≤ W := integral_nonneg fun y ↦ sq_nonneg _
  set a : ℕ → ℝ → ℝ := fun n y ↦ if β * n < μ - y then μ - y else 0 with ha
  have ham : ∀ n, Measurable (a n) := fun n ↦ measurable_ite_sub _ μ
  have ha0 : ∀ n y, 0 ≤ a n y := fun n y ↦ by
    simp only [ha]; split_ifs with h
    · exact le_trans (by positivity) h.le
    · exact le_rfl
  have haint : ∀ n, Integrable (a n) P := fun n ↦ by
    refine (hP.1.2.2.sub (integrable_const μ)).abs.mono' (ham n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    simp only [ha, Real.norm_eq_abs]
    split_ifs <;> simp [abs_sub_comm]
  set ε : ℕ → ℝ := fun n ↦ ∫ y, a n y ∂P with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ integral_nonneg (ha0 n)
  have hεl : ∀ n, ∫⁻ y, ENNReal.ofReal (a n y) ∂P = ENNReal.ofReal (ε n) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (haint n) (ae_of_all _ (ha0 n))).symm
  have hεW : ∀ n : ℕ, 1 ≤ n → n * ε n ≤ W / β := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ∀ y, a n y ≤ (y - μ) ^ 2 / (β * n) := fun y ↦ by
      simp only [ha]
      split_ifs with h
      · rw [le_div_iff₀ (by positivity)]
        have hpos : 0 < μ - y := lt_trans (by positivity) h
        nlinarith [mul_lt_mul_of_pos_left h hpos]
      · positivity
    have := integral_mono (haint n) ((integrable_sub_sq hP μ).div_const (β * n)) hle
    rw [integral_div] at this
    calc n * ε n ≤ n * (W / (β * n)) := mul_le_mul_of_nonneg_left this hn0.le
      _ = W / β := by field_simp
  set T : ℕ → ℝ := fun n ↦ n * ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * (k * D / n * ε n) ^ k
    with hT
  set N := ⌈2 * Real.exp 1 * D * W / β⌉₊ with hN
  set K := 2 * (Real.exp 1 * D) ^ 2 * (W / β) with hK
  have hbound : ∀ s : ℕ, ENNReal.ofReal (T (s + 1)) ≤
      ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (if β * (s + 1) < μ - y then μ - y else 0) ∂P +
        (if s < N then ENNReal.ofReal (T (s + 1)) else 0) := by
    intro s
    by_cases hsN : s < N
    · simp only [hsN, ↓reduceIte]
      exact le_add_self
    simp only [hsN, ↓reduceIte, add_zero]
    push Not at hsN
    have hn1 : 1 ≤ s + 1 := Nat.le_add_left 1 s
    have hn0 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hr : Real.exp 1 * D * ε (s + 1) ≤ 1 / 2 := by
      have h1 := hεW (s + 1) hn1
      have hNle : 2 * Real.exp 1 * D * W / β ≤ ((s + 1 : ℕ) : ℝ) := by
        refine (Nat.le_ceil _).trans ?_
        exact_mod_cast hsN.trans (Nat.le_succ s)
      have he : 0 ≤ Real.exp 1 * D := by positivity
      have h2 : Real.exp 1 * D * (((s + 1 : ℕ) : ℝ) * ε (s + 1)) ≤ Real.exp 1 * D * (W / β) :=
        mul_le_mul_of_nonneg_left h1 he
      have h3 : Real.exp 1 * D * (W / β) = (2 * Real.exp 1 * D * W / β) / 2 := by ring
      have h4 : Real.exp 1 * D * ε (s + 1) * ((s + 1 : ℕ) : ℝ) ≤ 1 / 2 * ((s + 1 : ℕ) : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h4 hn0
    have hTle := sum_choose_mul_pow_le hn1 hD (hε0 (s + 1)) hr
    have hTK : T (s + 1) ≤ K * ε (s + 1) := by
      refine hTle.trans ?_
      have h1 := hεW (s + 1) hn1
      have : 2 * ((s + 1 : ℕ) : ℝ) * (Real.exp 1 * D * ε (s + 1)) ^ 2 =
          2 * (Real.exp 1 * D) ^ 2 * (((s + 1 : ℕ) : ℝ) * ε (s + 1)) * ε (s + 1) := by ring
      rw [this, hK]
      have : 0 ≤ 2 * (Real.exp 1 * D) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 this) (hε0 _)
    have hcast : ∫⁻ y, ENNReal.ofReal (if β * (s + 1) < μ - y then μ - y else 0) ∂P =
        ENNReal.ofReal (ε (s + 1)) := by
      rw [← hεl (s + 1)]
      simp only [ha, Nat.cast_add, Nat.cast_one]
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hTK
  have hterm : ∀ s : ℕ, ∫⁻ x, ∑ k ∈ Finset.Icc 2 (s + 1), ∑ B ∈ powersetCard k (range (s + 1)),
        ENNReal.ofReal ((s + 1 : ℕ) : ℝ) * ∏ l ∈ B, ENNReal.ofReal (k * D / ((s + 1 : ℕ) : ℝ) *
          (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then μ - x l else 0))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) = ENNReal.ofReal (T (s + 1)) := fun s ↦
    lintegral_bigJumps_eq hD (ham (s + 1)) (hε0 (s + 1)) (hεl (s + 1))
  simp_rw [hterm]
  refine lt_of_le_of_lt (tsum_le_tsum hbound) ?_
  rw [tsum_add, ENNReal.tsum_mul_left]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((tsum_lintegral_ite_le hβ).trans_lt (lintegral_sq_div_lt_top hP β)), ?_⟩
  rw [tsum_eq_sum (s := range N) fun s hs ↦ by
    simp only [Finset.mem_range] at hs
    simp [hs]]
  exact ENNReal.sum_lt_top.2 fun s _ ↦ by split_ifs <;> simp

/-- [INC-P004, Proposition `prop:key`] Let `P ∈ 𝒮_2` and `μ < m(P)`. Then `Γ(P, μ) < ∞`.

The supremum over `s` of `w_s` is at most the one-jump term plus the sum over `s` of the other
terms of `devWeight_le_split` (almost surely every sample is at most `1`); the one-jump term has
expectation at most `D E(μ-X)²/β` (`tsum_lintegral_ite_le`), the small good parts sum to at most
`∑_s 3e M⁵/s²` (`lintegral_smallGood_le`) and the big jumps are summable
(`tsum_lintegral_bigJumps_lt_top`). The proof gives finiteness, not the explicit bound
`eq:gammabound` of the paper. -/
lemma devFunctional_lt_top (hP : P ∈ semiBoundedMomentLaws 2) (hμ : μ < ∫ x, id x ∂P) :
    devFunctional P μ < ⊤ := by
  have hS := hP.1
  have := hS.1
  set Q := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  set δ := ∫ x, id x ∂P - μ with hδ
  set c := 1 - μ with hc
  set φ := ∫ x, (1 - x) ^ 2 ∂P with hφ
  have hc0 : 0 < c := by linarith [integral_id_le_one hS]
  have hδ0 : 0 < δ := by linarith
  have hφ0 : 0 ≤ φ := integral_nonneg fun x ↦ sq_nonneg _
  -- the exponent `γ = 1/(1-θ)` and the threshold `β`
  set θ := min (1 / 2) (c * δ / (2 * (φ + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθh : θ ≤ 1 / 2 := min_le_left _ _
  have hγ2 : (1 - θ)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hγ : ((1 - θ)⁻¹ - 1) * φ ≤ c * δ := by
    have h1 : (1 - θ)⁻¹ - 1 ≤ 2 * θ := by
      rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : 2 * θ * φ ≤ c * δ := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (c * δ / (2 * (φ + 1)))) hφ0
      rw [← hθ] at this
      have h3 : φ * (c * δ / (2 * (φ + 1))) ≤ c * δ / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_pos hc0 hδ0]
      linarith
    nlinarith
  set β := δ * θ / 20 with hβ
  have hβ0 : 0 < β := by positivity
  have hβθ : δ / (4 * β) * θ = 5 := by rw [hβ]; field_simp; norm_num
  set M := max (c / β) (2 * Real.exp 1 * (2 * c ^ 2 + 2 * ∫ y, (y - μ) ^ 2 ∂P) / (δ * β))
  set D := 1 / β + 2 / δ with hD
  have hD0 : 0 ≤ D := by positivity
  have hsmall := fun s : ℕ ↦ lintegral_smallGood_le hP hμ hθ0 (by linarith) hγ2 hγ hβ0 hβθ
    (le_max_left _ _) (le_max_right _ _) (Nat.le_add_left 1 s)
  have hbig := tsum_lintegral_bigJumps_lt_top hP (μ := μ) hβ0 hD0
  -- almost surely, every sample is at most `1`
  have hae : ∀ᵐ x ∂Q, ∀ l, x l ≤ 1 := ae_all_iff.2 fun l ↦ ae_of_ae_map
    (measurable_pi_apply l).aemeasurable
    (by rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) l).map_eq]; exact hS.2.1)
  have hite : ∀ t : ℝ, Measurable fun y : ℝ ↦ if t < μ - y then 0 else y - μ := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const (measurable_id.sub_const μ)
  have hbm : ∀ l : ℕ, Measurable fun x : ℕ → ℝ ↦
      ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) := fun l ↦
    (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ)).comp (measurable_pi_apply l)
  set F : (ℕ → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal D * ∑' l : ℕ,
      ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) with hF
  set A : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun s x ↦
      (if ∑ l ∈ range (s + 1), (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then 0 else x l - μ) <
          ((s + 1 : ℕ) : ℝ) * δ / 2 then
        ENNReal.ofReal (((s + 1 : ℕ) : ℝ) * Real.exp 1) * ∑ k ∈ range (2 * (s + 1) + 1),
          ∏ l ∈ range (s + 1), ENNReal.ofReal (1 - k / (2 * (1 - μ) * ((s + 1 : ℕ) : ℝ)) *
            (x l - μ))
        else 0) with hA
  set B : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun s x ↦
      ∑ k ∈ Finset.Icc 2 (s + 1), ∑ B ∈ powersetCard k (range (s + 1)),
        ENNReal.ofReal ((s + 1 : ℕ) : ℝ) * ∏ l ∈ B, ENNReal.ofReal (k * D / ((s + 1 : ℕ) : ℝ) *
          (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then μ - x l else 0)) with hB
  have hFm : Measurable F := (Measurable.tsum hbm).const_mul _
  have hAm : ∀ s, Measurable (A s) := fun s ↦ by
    have hpr : ∀ k : ℕ, Measurable fun x : ℕ → ℝ ↦ ∏ l ∈ range (s + 1),
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * ((s + 1 : ℕ) : ℝ)) * (x l - μ)) := fun k ↦
      Finset.measurable_prod _ fun l _ ↦ (by fun_prop : Measurable fun y : ℝ ↦
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * ((s + 1 : ℕ) : ℝ)) * (y - μ))).comp
          (measurable_pi_apply l)
    have hsm : Measurable fun x : ℕ → ℝ ↦
        ∑ l ∈ range (s + 1), (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then 0 else x l - μ) :=
      Finset.measurable_sum _ fun l _ ↦ (hite _).comp (measurable_pi_apply l)
    exact Measurable.ite (measurableSet_lt hsm measurable_const)
      ((Finset.measurable_sum _ fun k _ ↦ hpr k).const_mul _) measurable_const
  have hBm : ∀ s, Measurable (B s) := fun s ↦
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun B _ ↦
      (Finset.measurable_prod _ fun l _ ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_ite_sub _ μ))).comp (measurable_pi_apply l)).const_mul _
  refine (lintegral_mono_ae (g := fun x ↦ F x + ∑' s, (A s x + B s x))
    (hae.mono fun x hx ↦ iSup_le fun s ↦ ?_)).trans_lt ?_
  · calc devWeight μ (s + 1) x ≤ A s x + B s x + F x :=
          devWeight_le_split (δ := δ) (by linarith) hδ0 hβ0 (Nat.le_add_left 1 s) hx
      _ ≤ F x + ∑' s, (A s x + B s x) := by
          rw [add_comm]
          exact add_le_add le_rfl (le_tsum (fun s ↦ A s x + B s x) s)
  rw [lintegral_add_left hFm, lintegral_tsum (f := fun s x ↦ A s x + B s x)
    fun s ↦ ((hAm s).add (hBm s)).aemeasurable]
  simp_rw [lintegral_add_left (hAm _)]
  rw [tsum_add]
  refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.add_lt_top.2 ⟨?_, hbig⟩⟩
  · -- one big jump
    have hcoord : ∀ l : ℕ,
        ∫⁻ x, ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) ∂Q =
          ∫⁻ y, ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0) ∂P := fun l ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) l).lintegral_comp
        (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ))
    rw [hF, lintegral_const_mul _ (Measurable.tsum hbm),
      lintegral_tsum fun l ↦ (hbm l).aemeasurable, tsum_congr hcoord]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((tsum_lintegral_ite_le hβ0).trans_lt (lintegral_sq_div_lt_top hP β))
  · -- small good parts
    have hsum : Summable fun s : ℕ ↦ 3 * Real.exp 1 * M ^ 5 * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
    refine lt_of_le_of_lt (tsum_le_tsum fun s ↦ (hsmall s).trans_eq ?_)
      (ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity) hsum ▸ ENNReal.ofReal_lt_top)
    rw [mul_one_div]

/-- [INC-P004, Theorem `thm:main`, the constants] For `ν ∈ 𝒮^α` with `m⋆ < 1`, an optimal arm `j`
with `ν_j ∈ 𝒮_2` and a suboptimal arm `i`: `0 < 𝒦_i < ∞`, and for `δ ∈ (0, (1 - m⋆)𝒦_i/2)`,
`Λ̃_i(δ) > 0` and `Γ(ν_j, m⋆ - δ) < ∞`. From [INC-P004, Lemma `lem:optimizer`(a)] (`dual_max`),
[INC-P004, Lemma `lem:subopt`] (`subopt_chernoff`, on the canonical space) and
[INC-P004, Proposition `prop:key`] (`devFunctional_lt_top`). The hypotheses `[Finite α]`,
`[Nontrivial α]` and `[MeasurableSingletonClass α]` are not used (`nolint unusedArguments`: the
signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem main_constants {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.StochasticBandits.semiBoundedLaws)
    (hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1)
    {j : α} (hj : Bandits.gap ν j = 0)
    (hj2 : ν j ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {i : α} (hi : 0 < Bandits.gap ν i) :
    0 < LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a)) ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
        (⨆ a, ∫ x, id x ∂(ν a)) < ⊤ ∧
      ∀ δ : ℝ, 0 < δ → δ < (1 - ⨆ a, ∫ x, id x ∂(ν a)) *
          (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal / 2 →
        0 < Incognita.StochasticBandits.chernoffRate (ν i) (⨆ a, ∫ x, id x ∂(ν a))
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws (ν i)
            (⨆ a, ∫ x, id x ∂(ν a))).toReal - δ / (1 - ⨆ a, ∫ x, id x ∂(ν a))) ∧
        Incognita.StochasticBandits.devFunctional (ν j) ((⨆ a, ∫ x, id x ∂(ν a)) - δ) < ⊤ := by
  have hi' : ∫ x, id x ∂(ν i) < ⨆ a, ∫ x, id x ∂(ν a) := by
    rw [Bandits.gap] at hi; linarith
  have hd := dual_max (hν i) hi' hm
  refine ⟨hd.2.2.2.2.2.1, hd.2.2.2.2.2.2, fun δ hδ0 _ ↦ ⟨?_, ?_⟩⟩
  · have hch := subopt_chernoff (hν i)
      (X := fun n (x : ℕ → ℝ) ↦ x n)
      (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν i) n).hasLaw)
      (iIndepFun_infinitePi (X := fun _ y ↦ y) fun _ ↦ measurable_id) hi' hm le_rfl
    exact hch.2 _ (sub_lt_self _ (div_pos hδ0 (by linarith)))
  · refine devFunctional_lt_top hj2 ?_
    rw [Bandits.gap] at hj; linarith

end Incognita.P004
