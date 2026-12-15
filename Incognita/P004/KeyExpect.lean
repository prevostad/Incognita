/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KeyPointwise

/-! # P004, Proposition `prop:key`: the expectations of the terms of the split

The expectations, under the law `P^ℕ` of an i.i.d. sequence, of the three terms of
`devWeight_le_split`, for `P ∈ 𝒮_2` and `μ < m(P)` (Steps 3, 4 and 6 of the proof of
[INC-P004, Proposition `prop:key`]). Write `Y = (μ - X)⁺`, `w = E Y²` and
`e_t = E[Y 1{Y > t}] ≤ w/t`.

* `tsum_lintegral_ite_le`: `∑_{l ≥ 0} e_{β(l+1)} ≤ E Y²/β` (Step 3).
* `sum_choose_mul_pow_le`: `s ∑_{2 ≤ k ≤ s} C(s, k) (k D ε/s)^k ≤ 2 s (e D ε)²` when
  `e D ε ≤ 1/2`, from `C(s, k) k^k / s^k ≤ k^k/k! ≤ e^k` (Step 4, for every number `k ≥ 2` of big
  jumps instead of `2 ≤ k < k₀`).
* `lintegral_bigJumps_eq`: the expectation of the middle term is
  `s ∑_{2 ≤ k ≤ s} C(s, k) (k D e_{βs}/s)^k`, by independence.
* `lintegral_indicator_prod_le`: `E[∏_{l<s} (1 - λ(X_l - μ)) 1_E] ≤ ℙ(E)^θ` for `λ ∈ [0, 1/(1-μ)]`,
  by Hölder's inequality with the exponents `γ = 1/(1-θ)` and `1/θ` ([INC-P004, Lemma
  `lem:moments`(b)]), independence and `lintegral_rpow_one_sub_mul_le_one`.
* `measure_goodPart_lt_le_of_le`: Bennett's inequality ([INC-P004, Lemma `lem:bennett`]) for the
  good part: once `βs ≥ 1 - μ` and `ρ = 2ev/(δβs) ≤ 1`, `ℙ(G_s < sδ/2) ≤ ρ^{δ/(4β)}`, with
  `δ = m(P) - μ` and any `v > 0` with `E(X-μ)² ≤ v` (Step 6); `measure_goodPart_lt_le` is the case
  `v = 2(1-μ)² + 2E(X-μ)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- Under a second moment, `(y - a)²` is integrable. -/
lemma integrable_sub_sq (hP : P ∈ semiBoundedMomentLaws 2) (a : ℝ) :
    Integrable (fun y ↦ (y - a) ^ 2) P := by
  have := hP.1.1
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) P :=
    hP.2.congr (ae_of_all _ fun y ↦ by simp only [Real.rpow_two, sq_abs])
  have := ((h2.sub (hP.1.2.2.const_mul (2 * a))).add (integrable_const (a ^ 2)))
  refine this.congr (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, id]
  ring

/-- The threshold function `y ↦ (μ - y) 1{t < μ - y}` is measurable. -/
lemma measurable_ite_sub (t μ : ℝ) :
    Measurable fun y : ℝ ↦ if t < μ - y then μ - y else 0 :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    (measurable_const.sub measurable_id) measurable_const

/-- **Step 3** [INC-P004, proof of Proposition `prop:key`]: `∑_{l ≥ 0} E[Y 1{Y > β(l+1)}] ≤ E Y²/β`
for `Y = μ - X` (`tsum_ofReal_ite_le` under the integral). -/
lemma tsum_lintegral_ite_le {β : ℝ} (hβ : 0 < β) :
    ∑' l : ℕ, ∫⁻ y, ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0) ∂P ≤
      ∫⁻ y, ENNReal.ofReal ((μ - y) ^ 2 / β) ∂P := by
  rw [← lintegral_tsum (f := fun (l : ℕ) y ↦
    ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0)) fun l ↦
    (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ)).aemeasurable]
  exact lintegral_mono fun y ↦ tsum_ofReal_ite_le hβ (μ - y)

/-- **The combinatorial bound of Step 4** [INC-P004, proof of Proposition `prop:key`]: for
`r = e D ε ≤ 1/2`, `s ∑_{2 ≤ k ≤ s} C(s, k) (k D ε/s)^k ≤ 2 s r²`, since
`C(s, k) (k/s)^k ≤ k^k/k! ≤ e^k` and `∑_{k ≥ 2} r^k ≤ r²/(1 - r)`. -/
lemma sum_choose_mul_pow_le {s : ℕ} (hs : 1 ≤ s) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hr : Real.exp 1 * D * ε ≤ 1 / 2) :
    (s : ℝ) * ∑ k ∈ Finset.Icc 2 s, (s.choose k : ℝ) * (k * D / s * ε) ^ k ≤
      2 * s * (Real.exp 1 * D * ε) ^ 2 := by
  set r := Real.exp 1 * D * ε with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hterm : ∀ k ∈ Finset.Icc 2 s, (s.choose k : ℝ) * (k * D / s * ε) ^ k ≤ r ^ k := by
    intro k _
    have hch : (s.choose k : ℝ) ≤ (s : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k s
    have hkk : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
      have := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (hx := Nat.cast_nonneg k) (n := k)
      rwa [← Real.exp_one_pow] at this
    have hpow : (k * D / s * ε) ^ k = (k : ℝ) ^ k / s ^ k * (D * ε) ^ k := by
      rw [show (k : ℝ) * D / s * ε = k / s * (D * ε) by ring, mul_pow, div_pow]
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    calc (s.choose k : ℝ) * (k * D / s * ε) ^ k
        ≤ (s : ℝ) ^ k / k.factorial * ((k : ℝ) ^ k / s ^ k * (D * ε) ^ k) := by
          rw [hpow]
          gcongr
      _ = (k : ℝ) ^ k / k.factorial * (D * ε) ^ k := by
          field_simp
      _ ≤ Real.exp 1 ^ k * (D * ε) ^ k := by gcongr
      _ = r ^ k := by rw [hrdef, ← mul_pow, mul_assoc]
  have hgeom : ∑ k ∈ Finset.Icc 2 s, r ^ k ≤ 2 * r ^ 2 := by
    have hIco : Finset.Icc 2 s = Finset.Ico 2 (s + 1) := rfl
    by_cases h2 : 2 ≤ s + 1
    · have := geom_sum_Ico_mul_neg r h2
      rw [hIco]
      have hpos : 0 ≤ r ^ (s + 1) := pow_nonneg hr0 _
      nlinarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.Ico 2 (s + 1)) ↦ pow_nonneg hr0 k)]
    · omega
  calc (s : ℝ) * ∑ k ∈ Finset.Icc 2 s, (s.choose k : ℝ) * (k * D / s * ε) ^ k
      ≤ s * ∑ k ∈ Finset.Icc 2 s, r ^ k := by gcongr with k hk; exact hterm k hk
    _ ≤ s * (2 * r ^ 2) := by gcongr
    _ = 2 * s * r ^ 2 := by ring

/-- **The expectation of the middle term** [INC-P004, proof of Proposition `prop:key`, Step 4]:
by independence, `E ∏_{l ∈ B} (k D/s) a(X_l) = ((k D/s) E a)^{|B|}`, and there are `C(s, k)` sets
`B` of size `k`. Here `a` is any measurable function with `E a⁺ = ε`. -/
lemma lintegral_bigJumps_eq [IsProbabilityMeasure P] {s : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {a : ℝ → ℝ} (ha : Measurable a) {ε : ℝ} (hε : 0 ≤ ε)
    (haε : ∫⁻ y, ENNReal.ofReal (a y) ∂P = ENNReal.ofReal ε) :
    ∫⁻ x, ∑ k ∈ Finset.Icc 2 s, ∑ B ∈ powersetCard k (range s), ENNReal.ofReal s *
        ∏ l ∈ B, ENNReal.ofReal (k * D / s * a (x l)) ∂(Measure.infinitePi fun _ : ℕ ↦ P) =
      ENNReal.ofReal (s * ∑ k ∈ Finset.Icc 2 s, (s.choose k : ℝ) * (k * D / s * ε) ^ k) := by
  have hm : ∀ k : ℕ, Measurable fun y ↦ ENNReal.ofReal (k * D / s * a y) := fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul ha)
  have hmP : ∀ k : ℕ, ∀ B : Finset ℕ, Measurable fun x : ℕ → ℝ ↦
      ∏ l ∈ B, ENNReal.ofReal (k * D / s * a (x l)) := fun k B ↦
    Finset.measurable_prod B fun l _ ↦ (hm k).comp (measurable_pi_apply l)
  have hmB : ∀ k : ℕ, ∀ B : Finset ℕ, Measurable fun x : ℕ → ℝ ↦
      ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (k * D / s * a (x l)) := fun k B ↦
    (hmP k B).const_mul _
  have hmk : ∀ k : ℕ, Measurable fun x : ℕ → ℝ ↦ ∑ B ∈ powersetCard k (range s),
      ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (k * D / s * a (x l)) := fun k ↦
    Finset.measurable_sum _ fun B _ ↦ hmB k B
  rw [lintegral_finsetSum _ fun k _ ↦ hmk k]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg s),
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_finsetSum _ fun B _ ↦ hmB k B]
  have hB : ∀ B ∈ powersetCard k (range s),
      ∫⁻ x, ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (k * D / s * a (x l))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) =
      ENNReal.ofReal s * ENNReal.ofReal ((k * D / s * ε) ^ k) := by
    intro B hB
    rw [lintegral_const_mul _ (hmP k B), lintegral_prod_infinitePi (hm k),
      (mem_powersetCard.1 hB).2]
    congr 1
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ k * D / s by positivity)]
    rw [lintegral_const_mul _
      (show Measurable fun y ↦ ENNReal.ofReal (a y) from ENNReal.measurable_ofReal.comp ha), haε,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [Finset.sum_congr rfl hB, Finset.sum_const, card_powersetCard, card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_natCast]
  ring

/-- **The Hölder bound** [INC-P004, proof of Lemma `lem:moments`(b), Step 3]: for a probability
`P`, `θ ∈ (0, 1)`, `γ = 1/(1-θ)` and `λ` with `E_P (1 - λ(X - μ))^γ ≤ 1` (in `[0, ∞]`, through
`ENNReal.ofReal`), and a measurable event `E` of the canonical space,
`E[∏_{l<s} (1 - λ(X_l - μ)) 1_E] ≤ (E ∏_{l<s} (1 - λ(X_l - μ))^γ)^{1/γ} ℙ(E)^θ ≤ ℙ(E)^θ`. -/
lemma lintegral_indicator_prod_le_of_lintegral [IsProbabilityMeasure P] {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {lam : ℝ}
    (hf1 : ∫⁻ y, ENNReal.ofReal (1 - lam * (y - μ)) ^ (1 - θ)⁻¹ ∂P ≤ 1)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) (s : ℕ) :
    ∫⁻ x, E.indicator (fun x ↦ ∏ l ∈ range s, ENNReal.ofReal (1 - lam * (x l - μ))) x
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ θ := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  set γ := (1 - θ)⁻¹ with hγdef
  have hγ0 : 0 ≤ γ := inv_nonneg.2 (by linarith)
  have hhol := Real.HolderConjugate.one_sub_inv_inv hθ0 hθ1
  set f : (ℕ → ℝ) → ℝ≥0∞ := fun x ↦ ∏ l ∈ range s, ENNReal.ofReal (1 - lam * (x l - μ)) with hf
  set g : (ℕ → ℝ) → ℝ≥0∞ := E.indicator 1 with hg
  have hbm : Measurable fun y : ℝ ↦ ENNReal.ofReal (1 - lam * (y - μ)) := by fun_prop
  have hfm : Measurable f := Finset.measurable_prod _ fun l _ ↦ hbm.comp (measurable_pi_apply l)
  have hgm : Measurable g := measurable_one.indicator hE
  have hfg : (fun x ↦ E.indicator f x) = f * g := by
    ext x
    by_cases hx : x ∈ E <;> simp [hg, hx]
  rw [hfg]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Q hhol hfm.aemeasurable hgm.aemeasurable).trans ?_
  -- the first factor is at most `1`
  have hfγ : ∫⁻ x, f x ^ γ ∂Q ≤ 1 := by
    have heq : (fun x ↦ f x ^ γ) =
        fun x ↦ ∏ l ∈ range s, ENNReal.ofReal (1 - lam * (x l - μ)) ^ γ := by
      ext x
      rw [hf, ENNReal.prod_rpow_of_nonneg hγ0]
    rw [heq, lintegral_prod_infinitePi (hbm.pow_const γ)]
    exact pow_le_one₀ bot_le hf1
  have hg1 : ∫⁻ x, g x ^ θ⁻¹ ∂Q = Q E := by
    have heq : (fun x ↦ g x ^ θ⁻¹) = g := by
      ext x
      by_cases hx : x ∈ E <;> simp [hg, hx, ENNReal.zero_rpow_of_pos (inv_pos.2 hθ0)]
    rw [heq, hg, lintegral_indicator_one hE]
  rw [hg1, show (1 : ℝ) / θ⁻¹ = θ by rw [one_div, inv_inv]]
  calc (∫⁻ x, f x ^ γ ∂Q) ^ (1 / γ) * Q E ^ θ ≤ 1 ^ (1 / γ) * Q E ^ θ := by
        gcongr
    _ = Q E ^ θ := by rw [ENNReal.one_rpow, one_mul]

/-- **The Hölder bound** [INC-P004, proof of Lemma `lem:moments`(b), Step 3]: for an exponent
`γ = 1/(1-θ) ∈ [1, 2]` as in `lintegral_rpow_one_sub_mul_le_one`, a measurable event `E` of the
canonical space and `λ ∈ [0, 1/(1-μ)]`, `E[∏_{l<s} (1 - λ(X_l - μ)) 1_E] ≤ ℙ(E)^θ`
(`lintegral_indicator_prod_le_of_lintegral`). -/
lemma lintegral_indicator_prod_le (hP : P ∈ semiBoundedLaws) (hμ : μ < ∫ x, id x ∂P)
    (h2 : Integrable (fun x ↦ (1 - x) ^ 2) P) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hγ2 : (1 - θ)⁻¹ ≤ 2)
    (hγ : ((1 - θ)⁻¹ - 1) * ∫ x, (1 - x) ^ 2 ∂P ≤ (1 - μ) * (∫ x, id x ∂P - μ))
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) {lam : ℝ} (hlam : lam ∈ Icc 0 (1 / (1 - μ)))
    (s : ℕ) :
    ∫⁻ x, E.indicator (fun x ↦ ∏ l ∈ range s, ENNReal.ofReal (1 - lam * (x l - μ))) x
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ θ := by
  have := hP.1
  have hγ1 : 1 ≤ (1 - θ)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by linarith)
  refine lintegral_indicator_prod_le_of_lintegral hθ0 hθ1 ?_ hE s
  refine le_trans (le_of_eq ?_) (lintegral_rpow_one_sub_mul_le_one hP hμ h2 hγ1 hγ2 hγ hlam)
  refine lintegral_congr_ae ?_
  filter_upwards [hP.2.1] with y hy
  have hc : 0 < 1 - μ := by linarith [integral_id_le_one hP]
  have hyc : lam * (y - μ) ≤ lam * (1 - μ) := mul_le_mul_of_nonneg_left (by linarith) hlam.1
  have h1 : lam * (1 - μ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  exact ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith)

/-- **A small good part** [INC-P004, proof of Proposition `prop:key`, Step 6]: for `P ∈ 𝒮` with a
second moment, `μ < m(P)`, `δ = m(P) - μ`, `v > 0` with `E(X-μ)² ≤ v`, `β > 0` and `s ≥ 1` with
`1 - μ ≤ βs` and `ρ = 2ev/(δβs) ≤ 1`: `ℙ(G_s < sδ/2) ≤ ρ^{δ/(4β)}`, where
`G_s = ∑_{l<s} Z_l 1{Z_l ≥ -βs}`. Bennett's inequality ([INC-P004, Lemma `lem:bennett`]) for
`ξ_l = E Z^{(s)} - Z_l^{(s)} ≤ (1 - μ) + βs`, with `E ξ_l² = Var Z^{(s)} ≤ E Z² ≤ v` and
`E Z^{(s)} ≥ δ`. -/
lemma measure_goodPart_lt_le_of_le (hP : P ∈ semiBoundedLaws)
    (h2 : Integrable (fun y ↦ (y - μ) ^ 2) P) (hμ : μ < ∫ x, id x ∂P) {δ v : ℝ}
    (hδ : δ = ∫ x, id x ∂P - μ) (hv : ∫ y, (y - μ) ^ 2 ∂P ≤ v) (hv0 : 0 < v)
    {β : ℝ} (hβ : 0 < β) {s : ℕ} (hs : 1 ≤ s) (hcs : 1 - μ ≤ β * s)
    (hρ : 2 * Real.exp 1 * v / (δ * β * s) ≤ 1) :
    Measure.infinitePi (fun _ : ℕ ↦ P)
        {x | ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2} ≤
      ENNReal.ofReal ((2 * Real.exp 1 * v / (δ * β * s)) ^ (δ / (4 * β))) := by
  have := hP.1
  set Q := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  set c := 1 - μ with hcdef
  have hc : 0 < c := by linarith [integral_id_le_one hP]
  have hδ0 : 0 < δ := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hβs : 0 < β * s := by positivity
  set g : ℝ → ℝ := fun y ↦ if β * s < μ - y then 0 else y - μ with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const (measurable_id.sub_const μ)
  have hg_ge : ∀ y, y - μ ≤ g y := fun y ↦ by
    simp only [hg]; split_ifs with h <;> linarith
  have hg_low : ∀ y, -(β * s) ≤ g y := fun y ↦ by
    simp only [hg]; split_ifs with h <;> linarith
  have hg_sq : ∀ y, g y ^ 2 ≤ (y - μ) ^ 2 := fun y ↦ by
    simp only [hg]; split_ifs with h <;> nlinarith
  have hint1 : Integrable (fun y ↦ y - μ) P := hP.2.2.sub (integrable_const μ)
  have hgint : Integrable g P := by
    refine hint1.abs.mono' hgm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact sq_le_sq.1 (hg_sq y)
  set m := ∫ y, g y ∂P with hm
  have hm_ge : δ ≤ m := by
    have := integral_mono hint1 hgint hg_ge
    have e := integral_sub (μ := P) hP.2.2 (integrable_const μ)
    simp only [id] at e hδ
    rw [e, integral_const, probReal_univ, one_smul, ← hδ] at this
    exact this
  have hm_le : m ≤ c := by
    have : ∫ y, g y ∂P ≤ ∫ _y, c ∂P := by
      refine integral_mono_ae hgint (integrable_const c) ?_
      filter_upwards [hP.2.1] with y hy
      simp only [hg]; split_ifs <;> linarith
    rwa [integral_const, probReal_univ, one_smul] at this
  -- Bennett's inequality for `ξ_l = m - g (X_l)`
  have hlaw : ∀ l : ℕ, HasLaw (fun x : ℕ → ℝ ↦ x l) P Q := fun l ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) l).hasLaw
  set ξ : Fin s → (ℕ → ℝ) → ℝ := fun l x ↦ m - g (x l) with hξ
  have hξm : ∀ l, Measurable (ξ l) := fun l ↦
    measurable_const.sub (hgm.comp (measurable_pi_apply _))
  have hind : iIndepFun ξ Q :=
    iIndepFun.precomp Fin.val_injective (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P)
      (X := fun _ y ↦ m - g y) fun _ ↦ measurable_const.sub hgm)
  have hcent : ∀ l, ∫ x, ξ l x ∂Q = 0 := by
    intro l
    have h1 := (hlaw l).integral_comp hgint.aestronglyMeasurable
    have h2' := (hlaw l).integrable_comp hgint
    simp only [Function.comp_def] at h1 h2'
    simp only [hξ]
    rw [integral_sub (integrable_const m) h2', h1, integral_const, probReal_univ, one_smul,
      sub_self]
  have hξb : ∀ l, ∀ᵐ x ∂Q, ξ l x ≤ c + β * s := fun l ↦ ae_of_all _ fun x ↦ by
    simp only [hξ]; linarith [hg_low (x l)]
  have hVar : ∑ l, ∫⁻ x, ENNReal.ofReal (ξ l x ^ 2) ∂Q ≤ ENNReal.ofReal (s * v) := by
    have hone : ∀ l : Fin s, ∫⁻ x, ENNReal.ofReal (ξ l x ^ 2) ∂Q ≤ ENNReal.ofReal v := by
      intro l
      have hmeas : Measurable fun y ↦ ENNReal.ofReal ((m - g y) ^ 2) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.sub hgm).pow_const 2)
      rw [show (fun x ↦ ENNReal.ofReal (ξ l x ^ 2)) =
          fun x ↦ ENNReal.ofReal ((m - g (x l)) ^ 2) from rfl,
        (hlaw l).lintegral_comp hmeas.aemeasurable]
      have hg2 : Integrable (fun y ↦ g y ^ 2) P :=
        h2.mono' (hgm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_sq y)
      have hlin : Integrable (fun y ↦ m ^ 2 - 2 * m * g y) P :=
        (integrable_const _).sub (hgint.const_mul _)
      have heq : (fun y ↦ (m - g y) ^ 2) = fun y ↦ (m ^ 2 - 2 * m * g y) + g y ^ 2 := by
        ext y; ring
      have hval : ∫ y, (m - g y) ^ 2 ∂P = ∫ y, g y ^ 2 ∂P - m ^ 2 := by
        rw [heq, integral_add hlin hg2, integral_sub (integrable_const _) (hgint.const_mul _),
          integral_const, integral_const_mul, ← hm, probReal_univ, one_smul]
        ring
      rw [← ofReal_integral_eq_lintegral_ofReal (heq ▸ hlin.add hg2)
        (ae_of_all _ fun y ↦ sq_nonneg _), hval]
      refine ENNReal.ofReal_le_ofReal ?_
      have := integral_mono hg2 h2 hg_sq
      nlinarith [sq_nonneg m]
    calc ∑ l, ∫⁻ x, ENNReal.ofReal (ξ l x ^ 2) ∂Q ≤ ∑ _l : Fin s, ENNReal.ofReal v :=
          Finset.sum_le_sum fun l _ ↦ hone l
      _ = ENNReal.ofReal (s * v) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul hs0.le, ENNReal.ofReal_natCast]
  have hben := bennett hξm hind hcent (by positivity : 0 < c + β * s) hξb
    (by positivity : 0 < s * v) hVar (by positivity : 0 < s * δ / 2)
  -- the event
  have hsub : {x : ℕ → ℝ | ∑ l ∈ range s, g (x l) < s * δ / 2} ⊆
      {x | s * δ / 2 ≤ ∑ l, ξ l x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp only [hξ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun l ↦ g (x l))]
    nlinarith
  refine (measure_mono hsub).trans (hben.trans (ENNReal.ofReal_le_ofReal ?_))
  -- the real inequality
  set ρ := 2 * Real.exp 1 * v / (δ * β * s) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hbase : Real.exp 1 * (s * v) / ((c + β * s) * (s * δ / 2)) ≤ ρ := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Real.exp 1 * (s * v) * (δ * β * s) ≤ 2 * Real.exp 1 * v * ((c + β * s) * (s * δ / 2))
      := by
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have : 0 ≤ Real.exp 1 * v * s * δ * c := by positivity
      nlinarith
    linarith
  have hexp : δ / (4 * β) ≤ s * δ / 2 / (c + β * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (Real.exp 1 * (s * v) / ((c + β * s) * (s * δ / 2))) ^ (s * δ / 2 / (c + β * s))
      ≤ ρ ^ (s * δ / 2 / (c + β * s)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ ≤ ρ ^ (δ / (4 * β)) := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ hexp

/-- **A small good part** [INC-P004, proof of Proposition `prop:key`, Step 6], with
`v = 2(1-μ)² + 2E(X-μ)²` (`measure_goodPart_lt_le_of_le`). -/
lemma measure_goodPart_lt_le (hP : P ∈ semiBoundedLaws)
    (h2 : Integrable (fun y ↦ (y - μ) ^ 2) P) (hμ : μ < ∫ x, id x ∂P) {δ v : ℝ}
    (hδ : δ = ∫ x, id x ∂P - μ) (hv : v = 2 * (1 - μ) ^ 2 + 2 * ∫ y, (y - μ) ^ 2 ∂P)
    {β : ℝ} (hβ : 0 < β) {s : ℕ} (hs : 1 ≤ s) (hcs : 1 - μ ≤ β * s)
    (hρ : 2 * Real.exp 1 * v / (δ * β * s) ≤ 1) :
    Measure.infinitePi (fun _ : ℕ ↦ P)
        {x | ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2} ≤
      ENNReal.ofReal ((2 * Real.exp 1 * v / (δ * β * s)) ^ (δ / (4 * β))) := by
  have hc : 0 < 1 - μ := by linarith [integral_id_le_one hP]
  have hW : 0 ≤ ∫ y, (y - μ) ^ 2 ∂P := integral_nonneg fun y ↦ sq_nonneg _
  exact measure_goodPart_lt_le_of_le hP h2 hμ hδ (by rw [hv]; nlinarith)
    (by rw [hv]; positivity) hβ hs hcs hρ

end Incognita.P004
