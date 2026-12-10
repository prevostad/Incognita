/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.XSup.Nets
public import Incognita.P000.BadEvents
public import Incognita.P000.Ranks

/-! # P000, `lem:tailA`: an explicit envelope of the accuracy events when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.tail_envelope_xsup`
([INC-P000, Lemma `lem:tailA`]) with exactly the frozen type, following the paper's proof:

* Step 0, the envelope: `T_A(y) e^(b_T y^(1/4)/2)` is bounded on `[1, ∞)`
  (`bddAbove_tail_mul_exp`), so `C_T` is a real supremum of a bounded family; `T̄_A` is
  non-increasing and `T_A ≤ T̄_A` on `[1, ∞)` by definition of `C_T`;
* Step 1, the range of `y = log t_i`: `y ≥ 1` by (R1), `y ≤ (2x)³ log t_(i-3)` and
  `y ≤ (2x)² log t_(i-2)` by [INC-P000, Lemma `lem:ranksA`] (`Incognita.P000.ranks_xsup`);
* Steps 2 and 3, the events: [INC-P000, Lemma `lem:probasA`](a) at `i - 2` and (c) at `i`
  (`Incognita.P000.bad_events_xsup`), whose constants are bounded by the deterministic bounds of
  `Incognita.BatchedBandits.HY.XSup.Nets` (`exp_neg_div_one_sub_le_rpow_mul_exp`,
  `ceil_add_one_le_mul_rpow_half`, `exp_neg_div_one_sub_le_rpow_quarter_exp_of_le`).
-/

@[expose] public section

open Incognita.BatchedBandits

namespace Incognita.P000

/-- [INC-P000, proof of Lemma `lem:tailA`, Step 0] For `A₁, A₂ ≥ 0` and `a, b > 0`,
`(A₁ y^(1/2) e^(-a y^(3/2)) + A₂ y^(5/4) e^(-b y^(1/4))) e^(b y^(1/4)/2)` is bounded on `[1, ∞)`:
with `s = y^(1/4) ≥ 1`, `b s/2 - a s⁶ ≤ b²/(8a) - (a/2) s`, and `s^p e^(-c s) ≤ (p/(c e))^p`. -/
lemma bddAbove_tail_mul_exp {A₁ A₂ a b : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha : 0 < a)
    (hb : 0 < b) :
    BddAbove (Set.range fun y : Set.Ici (1 : ℝ) ↦
      (A₁ * (y : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-(a * (y : ℝ) ^ (3 / 2 : ℝ))) +
        A₂ * (y : ℝ) ^ (5 / 4 : ℝ) * Real.exp (-(b * (y : ℝ) ^ (1 / 4 : ℝ)))) *
        Real.exp (b * (y : ℝ) ^ (1 / 4 : ℝ) / 2)) := by
  refine ⟨A₁ * (Real.exp (b ^ 2 / (8 * a)) * (2 / (a / 2 * Real.exp 1)) ^ (2 : ℝ)) +
    A₂ * (5 / (b / 2 * Real.exp 1)) ^ (5 : ℝ), ?_⟩
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  have hy : (1 : ℝ) ≤ y := hy
  have hy0 : 0 < y := by linarith
  dsimp only
  set s := y ^ (1 / 4 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow hy (by norm_num)
  have h2 : y ^ (1 / 2 : ℝ) = s ^ (2 : ℝ) := by rw [hs, ← Real.rpow_mul hy0.le]; norm_num
  have h5 : y ^ (5 / 4 : ℝ) = s ^ (5 : ℝ) := by rw [hs, ← Real.rpow_mul hy0.le]; norm_num
  have h6 : y ^ (3 / 2 : ℝ) = s ^ 6 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  rw [h2, h5, h6]
  -- the first term: `b s/2 ≤ (a/2) s² + b²/(8a)` and `s ≤ s² ≤ s⁶`
  have hexp1 : -(a * s ^ 6) + b * s / 2 ≤ b ^ 2 / (8 * a) + -(a / 2 * s) := by
    have hs2 : s ≤ s ^ 2 := by nlinarith
    have hs6 : s ^ 2 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
    have hsq : 0 ≤ (a * s - b / 2) ^ 2 / (2 * a) := by positivity
    have he : (a * s - b / 2) ^ 2 / (2 * a) = a / 2 * s ^ 2 + b ^ 2 / (8 * a) - b * s / 2 := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hs6 ha.le, mul_le_mul_of_nonneg_left hs2 ha.le]
  have hT1 : s ^ (2 : ℝ) * (Real.exp (-(a * s ^ 6)) * Real.exp (b * s / 2)) ≤
      Real.exp (b ^ 2 / (8 * a)) * (2 / (a / 2 * Real.exp 1)) ^ (2 : ℝ) := by
    rw [← Real.exp_add]
    calc s ^ (2 : ℝ) * Real.exp (-(a * s ^ 6) + b * s / 2)
        ≤ s ^ (2 : ℝ) * Real.exp (b ^ 2 / (8 * a) + -(a / 2 * s)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (by positivity)
      _ = Real.exp (b ^ 2 / (8 * a)) * (s ^ (2 : ℝ) * Real.exp (-(a / 2 * s))) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (rpow_mul_exp_neg_mul_le (by linarith) (by positivity) (by norm_num)) (Real.exp_pos _).le
  have hT2 : s ^ (5 : ℝ) * (Real.exp (-(b * s)) * Real.exp (b * s / 2)) ≤
      (5 / (b / 2 * Real.exp 1)) ^ (5 : ℝ) := by
    rw [← Real.exp_add, show -(b * s) + b * s / 2 = -(b / 2 * s) by ring]
    exact rpow_mul_exp_neg_mul_le (by linarith) (by positivity) (by norm_num)
  calc (A₁ * s ^ (2 : ℝ) * Real.exp (-(a * s ^ 6)) +
        A₂ * s ^ (5 : ℝ) * Real.exp (-(b * s))) * Real.exp (b * s / 2)
      = A₁ * (s ^ (2 : ℝ) * (Real.exp (-(a * s ^ 6)) * Real.exp (b * s / 2))) +
          A₂ * (s ^ (5 : ℝ) * (Real.exp (-(b * s)) * Real.exp (b * s / 2))) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hT1 hA₁) (mul_le_mul_of_nonneg_left hT2 hA₂)

/-- [INC-P000, Lemma `lem:tailA`] In the setting of the appendix "Upper bound when `x > 1`", on
independent reward stacks with `X_(c,k) ∼ ν_c`: for `ε₋ ∈ (0, ε̄]` and the constants `w`, `C_AM`,
`C_g`, `C_R`, `C_ρ`, `a_T`, `b_T`, `C_T` and the functions `T_A`, `T̄_A` of the statement,
`C_T < ∞`, `T̄_A` is non-increasing on `[0, ∞)`, `T_A ≤ T̄_A` on `[1, ∞)`, and for every `i` with
`i - 3 ≥ ℓ_A` and every `ε ∈ [ε₋ (log t_i)^(-1/4), ε̄]`, `log t_i ≥ 1` and
`P(𝒜_(i-2)(ε)ᶜ) + P(ℒ_i(ε)) + P(𝒰_i(ε)) ≤ T_A(log t_i) ≤ T̄_A(log t_i)`.

Proof (the paper's). Step 0: `bddAbove_tail_mul_exp`, and the definition of `C_T`. Step 1:
`log t_i ≥ 1` by (R1) at `i + 1`, `log t_i ≤ (2x)³ log t_(i-3)` and `log t_i ≤ (2x)² log t_(i-2)`
by Lemma `lem:ranksA`. Step 2: Lemma `lem:probasA`(a) at `i - 2`, with `U_(i-2) ≥ (log t_(i-3))²`
(`exp_neg_div_one_sub_le_rpow_mul_exp`). Step 3: Lemma `lem:probasA`(c) at `i`, with
`1 + n_ε ≤ C_g y^(1/2)` (`ceil_add_one_le_mul_rpow_half`) and
`e^(-ρ_ε u_i(ε)) / (1 - e^(-ρ_ε)) ≤ C_ρ y^(3/4) e^(-b_T y^(1/4))`
(`exp_neg_div_one_sub_le_rpow_quarter_exp_of_le` at `C₆ = C_R`). -/
theorem tail_envelope_xsup {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P) :
    ∀ εm : ℝ, 0 < εm → εm ≤ εb →
    ∀ (w CAM Cg CR Cρ aT bT CT : ℝ) (TA TAb : ℝ → ℝ),
      w = 1 - ms - εb →
      CAM = 2 * Fintype.card α * (1 + 1 / (2 * εm ^ 2)) →
      Cg = 3 + 64 / (εm ^ 2 * w) →
      CR = Real.log (1 / (1 - (ms + εb))) + |Real.log (8 / εm)| + 1 →
      Cρ = 1 + 2 * CR ^ 2 / εm ^ 2 →
      aT = εm ^ 2 / (2 * x) ^ 6 →
      bT = εm ^ 2 / (2 * CR ^ 2 * Real.log (1 / (1 - (ms + εb))) * (2 * x) ^ 2) →
      (∀ y, TA y = CAM * y ^ (1 / 2 : ℝ) * Real.exp (-(aT * y ^ (3 / 2 : ℝ))) +
        Cg * Cρ * y ^ (5 / 4 : ℝ) * Real.exp (-(bT * y ^ (1 / 4 : ℝ)))) →
      CT = ⨆ y : Set.Ici (1 : ℝ), TA y * Real.exp (bT * (y : ℝ) ^ (1 / 4 : ℝ) / 2) →
      (∀ y, TAb y = CT * Real.exp (-(bT / 2 * max y 1 ^ (1 / 4 : ℝ)))) →
      -- `C_T < ∞`, `T̄_A` non-increasing on `[0, ∞)`, `T_A ≤ T̄_A` on `[1, ∞)`
      BddAbove (Set.range fun y : Set.Ici (1 : ℝ) ↦
        TA y * Real.exp (bT * (y : ℝ) ^ (1 / 4 : ℝ) / 2)) ∧
      AntitoneOn TAb (Set.Ici 0) ∧ (∀ y : ℝ, 1 ≤ y → TA y ≤ TAb y) ∧
      -- the envelope of the accuracy events
      ∀ i : ℕ, lA + 3 ≤ i → ∀ ε : ℝ, εm * Real.log (g.t i) ^ (-(1 / 4 : ℝ)) ≤ ε → ε ≤ εb →
        1 ≤ Real.log (g.t i) ∧
        P {ω | (fun c j ↦ X c j ω) ∉
              Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (i - 2))} +
            P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.lowDiv a (ms - 2 * ε)
              ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                (ms - 2 * ε)).toReal - ε)
              (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + ε))))} +
            P {ω | (fun c j ↦ X c j ω) ∈ Incognita.BatchedBandits.EvA.highDiv a (ms + ε)
              (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε) +
                ENNReal.ofReal ε)
              (Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + ε))))} ≤
          ENNReal.ofReal (TA (Real.log (g.t i))) ∧
        TA (Real.log (g.t i)) ≤ TAb (Real.log (g.t i)) := by
  intro εm hεm hεmb w CAM Cg CR Cρ aT bT CT TA TAb hw hCAM hCg hCR hCρ haT hbT hTA hCT hTAb
  -- the instance and the constants
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hms1 : ms < 1 := hms ▸ hν.2
  have hms0 : 0 < ms := by
    have h := hgap a
    linarith [(integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1]
  have hεb1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεb0 : 0 < εb := hεm.trans_le hεmb
  have hw0 : 0 < w := by rw [hw]; linarith
  have hκb0 : 0 < Real.log (1 / (1 - (ms + εb))) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hx0 : 0 < 2 * x := by linarith
  have hCR0 : 0 < CR := by rw [hCR]; linarith [abs_nonneg (Real.log (8 / εm))]
  have haT0 : 0 < aT := by rw [haT]; positivity
  have hbT0 : 0 < bT := by
    rw [hbT]; exact div_pos (by positivity) (mul_pos (mul_pos (by positivity) hκb0) (by positivity))
  have hCAM0 : 0 ≤ CAM := by rw [hCAM]; positivity
  have hCg0 : 0 ≤ Cg := by
    rw [hCg]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 64) (mul_nonneg (sq_nonneg εm) hw0.le)]
  have hCρ0 : 0 ≤ Cρ := by rw [hCρ]; positivity
  -- Step 0: the envelope
  have hB : BddAbove (Set.range fun y : Set.Ici (1 : ℝ) ↦
      TA y * Real.exp (bT * (y : ℝ) ^ (1 / 4 : ℝ) / 2)) := by
    simp_rw [hTA]
    exact bddAbove_tail_mul_exp hCAM0 (mul_nonneg hCg0 hCρ0) haT0 hbT0
  have hTA0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ TA y := fun y hy ↦ by
    rw [hTA]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hCAM0 (Real.rpow_nonneg hy _)) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg hCg0 hCρ0) (Real.rpow_nonneg hy _)) (Real.exp_pos _).le)
  have hCT0 : 0 ≤ CT := by
    rw [hCT]
    refine le_trans ?_ (le_ciSup hB ⟨1, Set.self_mem_Ici⟩)
    exact mul_nonneg (hTA0 _ zero_le_one) (Real.exp_pos _).le
  have hanti : AntitoneOn TAb (Set.Ici 0) := fun y _ z _ hyz ↦ by
    rw [hTAb, hTAb]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (le_max_right _ _)) (max_le_max hyz le_rfl)
        (by norm_num)) (by positivity)))) hCT0
  have hle : ∀ y : ℝ, 1 ≤ y → TA y ≤ TAb y := by
    intro y hy
    have h : TA y * Real.exp (bT * y ^ (1 / 4 : ℝ) / 2) ≤ CT := by
      rw [hCT]; exact le_ciSup hB ⟨y, hy⟩
    rw [hTAb, max_eq_left hy]
    calc TA y = TA y * Real.exp (bT * y ^ (1 / 4 : ℝ) / 2) *
          Real.exp (-(bT / 2 * y ^ (1 / 4 : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add,
            show bT * y ^ (1 / 4 : ℝ) / 2 + -(bT / 2 * y ^ (1 / 4 : ℝ)) = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ CT * Real.exp (-(bT / 2 * y ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  refine ⟨hB, hanti, hle, fun i hi ε hεlo hεhi ↦ ?_⟩
  -- Step 1: the range of `y = log t_i`
  have hy1 : 1 ≤ Real.log (g.t i) := by
    have := (hlA (i + 1) (by omega)).1.1
    rwa [Nat.add_sub_cancel] at this
  have hy0 : 0 < Real.log (g.t i) := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (mul_pos hεm (Real.rpow_pos_of_pos hy0 _)) hεlo
  have hrk := ((ranks_xsup hK g hx hg hw₀ hβ hθ hγ hθ₀ hγ₀ ν hν ha hms hΔ hθc hcθ hεθ hεb
    hηg).2 lA hlA5 hlA).2
  have hy3 : Real.log (g.t i) ≤ (2 * x) ^ 3 * Real.log (g.t (i - 3)) := by
    have := hrk (i - 3) 3 (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hy2 : Real.log (g.t i) ≤ (2 * x) ^ 2 * Real.log (g.t (i - 2)) := by
    have := hrk (i - 2) 2 (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hL3 : 1 ≤ Real.log (g.t (i - 3)) := by
    have := (hlA (i - 2) (by omega)).1.1
    rwa [show i - 2 - 1 = i - 3 by omega] at this
  -- the bad events (Lemma `lem:probasA`)
  obtain ⟨hA, -, hLU⟩ := bad_events_xsup hK g hx hg hw₀ hβ hθ hγ hθ₀ hγ₀ ν hν has ha hms hΔ hθc
    hcθ hεθ hεb hηg rfl (fun k ↦ (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb)))) (fun _ ↦ rfl) P X hindep hlaw hε0 hεhi rfl rfl rfl
  refine ⟨hy1, ?_, hle _ hy1⟩
  rw [add_assoc]
  refine (add_le_add (hA (i - 2) (by omega)) (hLU i (by omega))).trans ?_
  have hq2 : 0 ≤ 1 - Real.exp (-(2 * ε ^ 2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hqρ : ∀ ρ : ℝ, 0 ≤ ρ → 0 ≤ 1 - Real.exp (-ρ) := fun ρ hρ ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ))
  rw [← ENNReal.ofReal_add (mul_nonneg (div_nonneg (by positivity) hq2) (Real.exp_pos _).le)
    (mul_nonneg (div_nonneg (by positivity) (hqρ _ (by positivity))) (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hTA]
  refine add_le_add ?_ ?_
  · -- Step 2: the event `𝒜_(i-2)ᶜ`
    have hU : (Real.log (g.t i) / (2 * x) ^ 3) ^ 2 ≤ g.netSize β (i - 2) := by
      have hLl : Real.log (g.t i) / (2 * x) ^ 3 ≤ Real.log (g.t (i - 3)) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc (Real.log (g.t i) / (2 * x) ^ 3) ^ 2 ≤ Real.log (g.t (i - 3)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hLl 2
        _ = Real.log (g.t (i - 3)) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ Real.log (g.t (i - 3)) ^ β := Real.rpow_le_rpow_of_exponent_le hL3 hβ
        _ ≤ g.netSize β (i - 2) := by
            rw [show i - 2 = i - 3 + 1 by omega, g.netSize_succ β (by omega)]
            exact Nat.le_ceil _
    have h := exp_neg_div_one_sub_le_rpow_mul_exp hy1 hεm hx0 hεlo hU
    rw [hCAM, haT]
    calc 2 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * ε ^ 2))) *
          Real.exp (-(ε ^ 2 * g.netSize β (i - 2)))
        = Fintype.card α * (2 * Real.exp (-(ε ^ 2 * g.netSize β (i - 2))) /
            (1 - Real.exp (-(2 * ε ^ 2)))) := by ring
      _ ≤ Fintype.card α * (2 * (1 + 1 / (2 * εm ^ 2)) * Real.log (g.t i) ^ (1 / 2 : ℝ) *
            Real.exp (-(εm ^ 2 / (2 * x) ^ 6 * Real.log (g.t i) ^ (3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  · -- Step 3: the events `ℒ_i` and `𝒰_i`
    have hκε0 : 0 < Real.log (1 / (1 - (ms + ε))) :=
      Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
    have hκε : Real.log (1 / (1 - (ms + ε))) ≤ Real.log (1 / (1 - (ms + εb))) :=
      Real.log_le_log (one_div_pos.mpr (by linarith))
        (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hL2 : 0 ≤ Real.log (g.t (i - 2)) := Real.log_natCast_nonneg _
    have hu : Real.log (g.t i) / ((2 * x) ^ 2 * Real.log (1 / (1 - (ms + εb)))) ≤
        Real.log (g.t (i - 2)) / Real.log (1 / (1 - (ms + ε))) := by
      rw [div_le_div_iff₀ (by positivity) hκε0]
      nlinarith [mul_le_mul_of_nonneg_right hy2 hκε0.le,
        mul_le_mul_of_nonneg_left hκε (by positivity : 0 ≤ (2 * x) ^ 2 * Real.log (g.t (i - 2)))]
    have hb := exp_neg_div_one_sub_le_rpow_quarter_exp_of_le hy1 hεm hκb0 hx0 (μ := ms + ε)
      (by linarith) (by linarith) hκε hεlo (by linarith) hu hCR.ge
    have hng := ceil_add_one_le_mul_rpow_half hy1 hεm hw0 (μ := ms + ε) (by rw [hw]; linarith)
      hεlo (by linarith)
    rw [show 1 - (ms + ε) = 1 - ms - ε by ring] at hng
    have h1y : 1 ≤ Real.log (g.t i) ^ (1 / 2 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have h1n : 1 + ((⌈8 / (ε * (1 - Real.exp (-(ε / 4))) * (1 - ms - ε))⌉₊ + 1 : ℕ) : ℝ) ≤
        Cg * Real.log (g.t i) ^ (1 / 2 : ℝ) := by
      rw [hCg]; linarith
    have hpow : Real.log (g.t i) ^ (1 / 2 : ℝ) * Real.log (g.t i) ^ (3 / 4 : ℝ) =
        Real.log (g.t i) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hy0]; norm_num
    rw [div_mul_eq_mul_div, mul_div_assoc, ← hpow, hCρ, hbT]
    refine (mul_le_mul h1n hb (div_nonneg (Real.exp_pos _).le (hqρ _ (by positivity)))
      ((by positivity : (0 : ℝ) ≤ 1 + _).trans h1n)).trans_eq ?_
    ring

end Incognita.P000
