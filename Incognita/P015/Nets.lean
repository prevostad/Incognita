/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Leader

/-! # P015, `lem:net`: the nets of a sub-optimal arm

Proof of the frozen statement `Incognita.Statements.P015.suboptimal_net` [INC-P015, Lemma
`lem:net`]. The logarithm of an open net is a budget minus the evidence (`log_net_of_one_lt`), and
Lemma `lem:alt` pays for the budget.

* `log_net_le`, `log_gap_mul_net_le`: items (i) and (ii) as inequalities between real numbers,
  Steps 1 to 3 and Steps 4 and 5 of the paper.
* `eventually_net_constants`: what "`ℓ` large" guarantees in these two lemmas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- The logarithm of a net larger than `1`, multiplied by its degree, is its budget minus the
evidence. -/
lemma log_net_of_one_lt {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ} (g : Grid K)
    (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) {s r lam : ℝ} (hr : 0 < r)
    (h1 : 1 < NAP.net g ℓ h a s r lam) :
    r * Real.log (NAP.net g ℓ h a s r lam) = lam * Real.log s - NAP.evidence g ℓ h a := by
  rw [NAP.net, Real.one_lt_exp_iff] at h1
  rw [NAP.net, Real.log_exp, ← mul_assoc, mul_one_div_cancel hr.ne', one_mul]
  refine max_eq_left (le_of_not_gt fun h2 ↦ ?_)
  rw [max_eq_right h2.le, mul_zero] at h1
  exact h1.false

section Algebra

/-! ### The two items, for real numbers

Here `L = log t_ℓ`, `S = log(2 t_{ℓ+1})`, `D = log Δ_c^{-2}`, `V` is the logarithm of the larger
net, `I` the evidence, and `d` is the error of Lemma `lem:alt`. -/

variable {x b w w' γ L D Z R I S d V : ℝ}

/-- [INC-P015, proof of Lemma `lem:net`, Steps 1 to 3]. -/
lemma log_net_le (hx : 1 < x) (hw : w ∈ Set.Ioc 0 1) (hbx : (1 + w) * x ≤ b) (hL : 0 < L)
    (hD : 0 ≤ D) (hI : 0 ≤ I) (h1 : R ≤ b * (R - γ * L))
    (h2 : R + b * (γ * L) + b * d ≤ (1 + w) * x ^ 2 * L) (h3 : (1 - w / 4) * S ≤ R - γ * L)
    (h4 : (1 - w / 4) * S + γ * L + d ≤ x * L) (hd : 0 ≤ d)
    (halt : Z < R → x * L - d ≤ Z + b * D ∨
      ((1 + w) * x ^ 2 * L - d ≤ I + b * Z ∧ x * L - d ≤ 2 * I + Z))
    (hV : b * V = R - I ∨ V = (1 - w / 4) * S - 2 * I) :
    V ≤ b * D + min Z R - γ * L := by
  obtain ⟨hw0, hw1⟩ := hw
  have hb1 : 1 < b := by nlinarith
  have hbD : 0 ≤ b * D := by positivity
  rcases le_or_gt R Z with hZ | hZ
  · -- Step 1: above the ceiling
    rw [min_eq_right hZ]
    rcases hV with hV | hV
    · refine le_of_mul_le_mul_left ?_ (by linarith : 0 < b)
      nlinarith [mul_nonneg (by linarith : 0 ≤ b) hbD]
    · linarith
  rw [min_eq_left hZ.le]
  rcases hV with hV | hV
  · -- Step 2: the net of degree `b`
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < b)
    rcases halt hZ with h | ⟨h, -⟩
    · have h5 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ b)
      have h6 := mul_le_mul_of_nonneg_right hbx (by positivity : 0 ≤ x * L)
      linarith
    · have h5 := mul_nonneg (by linarith : 0 ≤ b) hbD
      have h6 := mul_le_mul_of_nonneg_right hb1.le hd
      linarith
  · -- Step 3: the net of degree `1/2`
    rcases halt hZ with h | ⟨-, h⟩ <;> linarith

/-- [INC-P015, proof of Lemma `lem:net`, Steps 4 and 5]. -/
lemma log_gap_mul_net_le (hx : 1 < x) (hw : w ∈ Set.Ioc 0 1) (hww : w ≤ w')
    (hb : (1 + w) * x ^ 2 / (x - 1 / 2) ≤ b) (hb1 : 1 ≤ b) (hL : 0 < L) (hD : 0 ≤ D) (hI : 0 ≤ I)
    (hZ0 : 0 ≤ Z) (hR : L ≤ R) (hd : 0 ≤ d)
    (halt : Z < R → (1 / 2 - w' / 4) * L - d ≤ Z + 1 / 2 * D ∨ x * L - d ≤ 2 * I + Z)
    (hV : b * V = R - I ∨ V = (1 - w / 4) * S - 2 * I) :
    V - 1 / 2 * D ≤ min Z R + (x - 1 / 2 + (w' - w) / 4) * L +
      (d + |R - (1 + w / 4) * x ^ 2 * L| + |S - x * L|) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hww' : 0 ≤ (w' - w) / 4 * L := mul_nonneg (by linarith) hL.le
  have hxL : 0 ≤ (x - 1 / 2) * L := mul_nonneg (by linarith) hL.le
  have hwL := mul_pos hw0 hL
  have hwx : w * L ≤ w * x * L := by nlinarith
  have hR' := le_abs_self (R - (1 + w / 4) * x ^ 2 * L)
  have hS' := le_abs_self (S - x * L)
  have hS0 := abs_nonneg (S - x * L)
  have hR0 := abs_nonneg (R - (1 + w / 4) * x ^ 2 * L)
  have hS1 : (1 - w / 4) * S ≤ (1 - w / 4) * (x * L) + |S - x * L| := by
    nlinarith
  rcases hV with hV | hV
  · -- Step 4: the net of degree `b`
    have hm : 0 ≤ min Z R := le_min hZ0 (hL.le.trans hR)
    rw [div_le_iff₀ (by linarith)] at hb
    have h1 : (1 + w / 4) * x ^ 2 * L ≤ b * ((x - 1 / 2) * L) := by
      have h2 : (1 + w / 4) * x ^ 2 ≤ (1 + w) * x ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_right (h2.trans hb) hL.le]
    have h3 : V ≤ (x - 1 / 2) * L + |R - (1 + w / 4) * x ^ 2 * L| := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < b)
      nlinarith [mul_le_mul_of_nonneg_right hb1 hR0]
    linarith
  -- Step 5: the net of degree `1/2`
  rcases le_or_gt R Z with hZ | hZ
  · rw [min_eq_right hZ]
    linarith
  · rw [min_eq_left hZ.le]
    rcases halt hZ with h | h <;> linarith

end Algebra

/-- What "`ℓ` large" guarantees in the proof of Lemma `lem:net`, for an error `δ → 0`. -/
lemma eventually_net_constants {K : ℕ} (hK : 2 ≤ K) {x : ℝ} (hx : 1 < x) {g : Grid K}
    (hg : Tendsto g.ratio atTop (𝓝 x)) {b w : ℝ} (hw : w ∈ Set.Ioc 0 1) (hb : (1 + w) * x ≤ b)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ ℓ in atTop,
      NAP.ceiling g w ℓ ≤ b * (NAP.ceiling g w ℓ - NAP.driftRate x b w * Real.log (g.t ℓ)) ∧
      NAP.ceiling g w ℓ + b * (NAP.driftRate x b w * Real.log (g.t ℓ)) +
        b * (|δ ℓ| * Real.log (g.t ℓ)) ≤ (1 + w) * x ^ 2 * Real.log (g.t ℓ) ∧
      (1 - w / 4) * Real.log (2 * g.t (ℓ + 1)) ≤
        NAP.ceiling g w ℓ - NAP.driftRate x b w * Real.log (g.t ℓ) ∧
      (1 - w / 4) * Real.log (2 * g.t (ℓ + 1)) + NAP.driftRate x b w * Real.log (g.t ℓ) +
        |δ ℓ| * Real.log (g.t ℓ) ≤ x * Real.log (g.t ℓ) ∧
      Real.log (g.t ℓ) ≤ NAP.ceiling g w ℓ := by
  obtain ⟨c1, c2, -, c4, -, -, -⟩ := rank_constants hK hx g hg hw hb
  obtain ⟨hw0, hw1⟩ := hw
  have hb1 : 1 < b := by nlinarith
  have hwx : 0 < w * x := by positivity
  have hwx2 : 0 < w * x ^ 2 := by positivity
  have hxx : x < x ^ 2 := by nlinarith
  have hγ : 0 < NAP.driftRate x b w := by rw [NAP.driftRate]; positivity
  have hR := tendsto_ceiling_div_log_t hg w
  have hS := tendsto_log_mul_t_succ_div_log_t hg two_pos
  have hδ' := hδ.abs
  rw [abs_zero] at hδ'
  have e1 := hR.eventually_lt ((hR.sub_const (NAP.driftRate x b w)).const_mul b) (by
    have h := mul_lt_mul_of_pos_left c2 (by linarith : 0 < b)
    have h' : b * ((1 + w / 4) * (1 - 1 / b) * x ^ 2) = (1 + w / 4) * (b - 1) * x ^ 2 := by
      field_simp
    linarith)
  have e2 := ((hR.add_const (b * NAP.driftRate x b w)).add (hδ'.const_mul b)).eventually_le_const
    (u := (1 + w) * x ^ 2) (by linarith)
  have e3 := (hS.const_mul (1 - w / 4)).eventually_lt (hR.sub_const (NAP.driftRate x b w))
    (by nlinarith)
  have e4 := (((hS.const_mul (1 - w / 4)).add_const (NAP.driftRate x b w)).add
    hδ').eventually_le_const (u := x) (by linarith)
  have e5 := hR.eventually_const_le (u := 1) (by nlinarith)
  filter_upwards [e1, e2, e3, e4, e5, eventually_ge_atTop 1] with ℓ e1 e2 e3 e4 e5 hℓ
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have hRL := div_mul_cancel₀ (NAP.ceiling g w ℓ) hL.ne'
  have hSL := div_mul_cancel₀ (Real.log (2 * g.t (ℓ + 1))) hL.ne'
  set r := NAP.ceiling g w ℓ / Real.log (g.t ℓ)
  set s := Real.log (2 * g.t (ℓ + 1)) / Real.log (g.t ℓ)
  rw [← hRL, ← hSL]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right e1.le hL.le]
  · linarith [mul_le_mul_of_nonneg_right e2 hL.le]
  · linarith [mul_le_mul_of_nonneg_right e3.le hL.le]
  · linarith [mul_le_mul_of_nonneg_right e4 hL.le]
  · linarith [mul_le_mul_of_nonneg_right e5 hL.le]

/-- [INC-P015, Lemma `lem:net`] An open net of a sub-optimal arm requires noise or a small gap. -/
theorem suboptimal_net {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        ∀ v : ℝ, v =
          max (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) b ((1 + w / 4) * g.ratio ℓ))
            (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) (1 / 2) (1 / 2 - w / 8)) →
        1 < v →
          v ≤ ((⨆ i, μ i) - μ c) ^ (-2 * b) *
            Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
              (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
          ((1 + w) * x ^ 2 / (x - 1 / 2) ≤ b →
            Real.log (((⨆ i, μ i) - μ c) * v) ≤
              min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ) +
                (x - 1 / 2 + (w' - w) / 4) * Real.log (g.t ℓ) + δ ℓ * Real.log (g.t ℓ)) := by
  obtain ⟨δ₁, hδ₁, ℓ₁, halt⟩ := two_alternatives hK hx g hg b w b' w'
  obtain ⟨ℓ₂, hℓ₂⟩ := eventually_atTop.1 (eventually_imp_distrib_left.2
    fun hbw : w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b ↦
      eventually_net_constants hK hx hg hbw.1 hbw.2 hδ₁)
  have hδ : Tendsto (fun ℓ ↦ |δ₁ ℓ| + |NAP.ceiling g w ℓ / Real.log (g.t ℓ) - (1 + w / 4) * x ^ 2| +
      |Real.log (2 * g.t (ℓ + 1)) / Real.log (g.t ℓ) - x|) atTop (𝓝 0) := by
    have h := (hδ₁.abs.add ((tendsto_ceiling_div_log_t hg w).sub_const
      ((1 + w / 4) * x ^ 2)).abs).add
        ((tendsto_log_mul_t_succ_div_log_t hg two_pos).sub_const x).abs
    rwa [abs_zero, sub_self, sub_self, abs_zero, add_zero, add_zero] at h
  refine ⟨_, hδ, max 2 (max ℓ₁ ℓ₂), fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ c hc ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ0, hℓ1, hℓ2⟩ := hℓ
  have hℓ' : 1 ≤ ℓ := by omega
  have halt := halt ℓ hℓ1 e β ω hs hb hw hb' hw' μ hμ c hc
  have hw01 : w ∈ Set.Ioc 0 1 := ⟨hw ▸ hs.margin_pos ℓ hℓ', hw ▸ hs.margin_le_one ℓ hℓ'⟩
  have hww : w ≤ w' := hw ▸ hw' ▸ hs.margin_anti (ℓ - 1) ℓ (by omega) (Nat.sub_le ℓ 1)
  have hbx : (1 + w) * x ≤ b := hb ▸ hw ▸ hs.mul_le (by linarith) hℓ'
  have hb1 : 1 < b := by nlinarith [hw01.1]
  obtain ⟨c1, c2, c3, c4, c5⟩ := hℓ₂ ℓ hℓ2 ⟨hw01, hbx⟩
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ'
  have hΔ : 0 < (⨆ i, μ i) - μ c := sub_pos.2 hc
  have hD : 0 ≤ Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) :=
    Real.log_nonneg (one_le_one_div (by positivity)
      (pow_le_one₀ hΔ.le (by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1])))
  have hδL := mul_le_mul_of_nonneg_right (le_abs_self (δ₁ ℓ)) hL.le
  have hd := mul_nonneg (abs_nonneg (δ₁ ℓ)) hL.le
  filter_upwards [halt] with ω' halt v hv hv1
  have hv0 : 0 < v := by linarith
  have hI := evidence_nonneg g ℓ (IT.hist (g.t ℓ) ω') c
  have hZ0 := (dispersion_nonneg g ℓ (IT.hist (g.t ℓ) ω')).trans
    (dispersion_le_information g _ hℓ' μ)
  -- the larger net is open
  have hV : b * Real.log v = NAP.ceiling g w ℓ - NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ∨
      Real.log v = (1 - w / 4) * Real.log (2 * g.t (ℓ + 1)) -
        2 * NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c := by
    rcases max_choice (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) b
        ((1 + w / 4) * g.ratio ℓ))
      (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) (1 / 2) (1 / 2 - w / 8)) with h | h <;>
      rw [h] at hv <;> rw [hv] at hv1 ⊢
    · exact Or.inl (log_net_of_one_lt g ℓ _ c (by linarith) hv1)
    · have h1 := log_net_of_one_lt g ℓ _ c one_half_pos hv1
      exact Or.inr (by linarith)
  constructor
  · rw [rpow_mul_exp_mul_rpow_eq hΔ (g.t_pos hℓ'), ← Real.log_le_iff_le_exp hv0]
    refine log_net_le hx hw01 hbx hL hD hI c1 c2 c3 c4 hd (fun hZ ↦ ?_) hV
    rcases halt hZ with ⟨h, -⟩ | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · intro hb2
    rw [Real.log_mul hΔ.ne' hv0.ne', log_eq_neg_half_log, add_mul (|δ₁ ℓ| + _), add_mul |δ₁ ℓ|,
      ← abs_sub_mul_log_t hℓ', ← abs_sub_mul_log_t hℓ', neg_add_eq_sub]
    refine log_gap_mul_net_le hx hw01 hww hb2 hb1.le hL hD hI hZ0 c5 hd (fun hZ ↦ ?_) hV
    rcases halt hZ with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end Incognita.P015
