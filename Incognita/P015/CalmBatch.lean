/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Calm

/-! # P015, `lem:path`: the assembly

End of the proof of the frozen statement `Incognita.Statements.P015.calm_batch` [INC-P015, Lemma
`lem:path`], from the steps of `Incognita.P015.Calm`. For one history at `t_ℓ`, write
`L = log t_ℓ`, `T = log t_{ℓ+1}`, `D = Δ_c² / 2` and `N = N_c(t_ℓ)`.

* `calm_accuracy` (Step 4), `calm_plans` (Step 5): the quantities of the plans, for one history.
* `calm_of_history`: the lemma for one history.
* `eventually_calm_constants`: what "`ℓ` large" guarantees.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

section History

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] {n : ℕ}

/-- [INC-P015, proof of Lemma `lem:path`, Step 4] The normalised inverse count `L / (D N)`, the
empirical gap and the effective size, for one history. -/
lemma calm_accuracy (e : Fin K ≃ α) (g : Grid K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : Hist Unit α ℝ n)
    {μ : α → ℝ} {c : α} {x g₀ η ε M D L T N Nl : ℝ} (hD : D = (M - μ c) ^ 2 / 2)
    (hN : N = HY.count h (g.t ℓ) c) (hNl : Nl = HY.count h (g.t ℓ) (NAP.leader e g ℓ h))
    (hL : 0 < L) (hT : 0 < T) (hx : 1 < x) (hg₀ : 0 < g₀) (hΔ : g₀ ≤ M - μ c) (hΔ1 : M - μ c ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hηε : η ≤ ε) (hε2 : 8 / g₀ ^ 2 * √η ≤ ε)
    (hlead : μ (NAP.leader e g ℓ h) = M) (hn : x ^ 2 * L ≤ D * N)
    (hnb : L ≤ η * g₀ ^ 2 / (8 * x) * Nl) (hZ : NAP.information g ℓ h μ ≤ η * L)
    (hq : |T / L - x| ≤ η / 2) :
    (0 < D ∧ 0 < N ∧ L / (D * N) ≤ 1 / x ^ 2) ∧
      0 < NAP.effSize g ℓ h c (NAP.leader e g ℓ h) ∧
      |(HY.pseudoMean 0 h (g.t ℓ) (NAP.leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) c) ^ 2 / 2 / D -
        1| ≤ ε ∧
      |T / (D * NAP.effSize g ℓ h c (NAP.leader e g ℓ h)) - x * (L / (D * N))| ≤ ε := by
  have hx0 : 0 < x := by linarith
  have hΔ0 : 0 < M - μ c := by linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hD1 : D ≤ 1 / 2 := by rw [hD]; nlinarith
  have hDg : g₀ ^ 2 / 2 ≤ D := by rw [hD]; gcongr
  have hN0' : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  have hNl0' : 0 ≤ Nl := hNl ▸ Nat.cast_nonneg _
  have hx2 : L ≤ x ^ 2 * L := le_mul_of_one_le_left hL.le (one_le_pow₀ hx.le)
  have hc2 : 2 * L ≤ N := by linarith [mul_le_mul_of_nonneg_right hD1 hN0']
  have hl2 : 2 * L ≤ Nl := by
    have hδ : η * g₀ ^ 2 / (8 * x) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : g₀ ^ 2 ≤ 1 := pow_le_one₀ hg₀.le (by linarith)
      linarith [mul_le_mul (by linarith : η ≤ 1) h1 (by positivity) zero_le_one]
    linarith [mul_le_mul_of_nonneg_right hδ hNl0']
  have hN0 : 0 < N := by linarith
  have hNl0 : 0 < Nl := by linarith
  have hz : L / (D * N) ≤ 1 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hHeq : NAP.effSize g ℓ h c (NAP.leader e g ℓ h) = N * Nl / (N + Nl) := by
    rw [NAP.effSize, hN, hNl]
  refine ⟨⟨hD0, hN0, hz⟩, by rw [hHeq]; positivity, ?_, ?_⟩
  · have hac := abs_pseudoMean_sub_le g h hℓ hL hZ (hN ▸ hc2)
    have hal := abs_pseudoMean_sub_le g h hℓ hL hZ (hNl ▸ hl2)
    rw [hlead] at hal
    rw [← sub_sub_cancel M (μ c)] at hac
    rw [hD]
    exact (abs_sq_div_sub_one_le hg₀ hΔ hΔ1 (Real.sqrt_le_one.2 (by linarith)) hal hac).trans hε2
  · have h1 : T / (D * NAP.effSize g ℓ h c (NAP.leader e g ℓ h)) - x * (L / (D * N)) =
        (T / L - x) * (L / (D * N)) + T / (D * Nl) := by
      rw [hHeq]
      field_simp
      ring
    have h3 : T / (D * Nl) ≤ η / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : T ≤ 2 * x * L := (div_le_iff₀ hL).1 (by linarith [(abs_le.1 hq).2])
      have h5 : 2 * x * (η * g₀ ^ 2 / (8 * x) * Nl) = η / 2 * (g₀ ^ 2 / 2 * Nl) := by
        field_simp
        ring
      have h6 := mul_le_mul_of_nonneg_left hnb (by positivity : 0 ≤ 2 * x)
      have h7 : η / 2 * (g₀ ^ 2 / 2 * Nl) ≤ η / 2 * (D * Nl) := by gcongr
      linarith
    have hz1 : L / (D * N) ≤ 1 := hz.trans (div_le_one_of_le₀ (one_le_pow₀ hx.le) (by positivity))
    have hz0 : 0 < L / (D * N) := by positivity
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hz0, abs_of_pos (by positivity : 0 < T / (D * Nl))]
    linarith [mul_le_mul hq hz1 hz0.le (by linarith)]

/-- [INC-P015, proof of Lemma `lem:path`, Step 5] The three plans, for one history. The plans of
degree `b` are given by numbers `y₁`, `y₂` close to `F(z)`, and the plan of degree `1/2` is at most
`T / (D · 2/x)`. -/
lemma calm_plans (e : Fin K ≃ α) (g : Grid K) {ℓ : ℕ} (h : Hist Unit α ℝ n) {c : α}
    {x b w η ε D T z s s' : ℝ} (hx : 1 < x) (hw : w ∈ Set.Ioc 0 1) (hbx : (1 + w) * x ≤ b)
    (hT : 0 < T) (hD : 0 < D) (hz : z ≤ 1 / x ^ 2)
    (hε1 : 8 * (2 + b) * η ≤ ε) (hε : 14 * ε ≤ 1 / (8 * x ^ 3))
    (hW : NAP.dispersion g ℓ h ≤ η * T)
    (hH : 0 < NAP.effSize g ℓ h c (NAP.leader e g ℓ h))
    (hA : |(HY.pseudoMean 0 h (g.t ℓ) (NAP.leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) c) ^ 2 / 2 /
      D - 1| ≤ ε)
    (hX : |T / (D * NAP.effSize g ℓ h c (NAP.leader e g ℓ h)) - x * z| ≤ ε)
    (hB1 : |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log s' / T - (1 + w) * x ^ 2| ≤ η)
    (hB2 : |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log s / T - (1 + w) * x ^ 2| ≤ η)
    (hB3 : |1 / 2 * g.ratio ℓ * Real.log s / T - x / 2| ≤ η) :
    ∃ y₁ y₂, (1 / (8 * x ^ 3) ≤ y₁ ∧ y₁ ≤ NAP.recMap x (ENNReal.ofReal b) w z + 14 * ε) ∧
      (1 / (8 * x ^ 3) ≤ y₂ ∧ NAP.recMap x (ENNReal.ofReal b) w z - 14 * ε ≤ y₂) ∧
      NAP.plan e g ℓ h c s' b ((1 + w) * g.ratio ℓ) =
        min (T / (D * y₁)) (NAP.planCap g ℓ h c s') ∧
      NAP.plan e g ℓ h c s b ((1 + w) * g.ratio ℓ) ≤ T / (D * y₂) ∧
      NAP.plan e g ℓ h c s (1 / 2) (1 / 2) ≤ T / (D * (2 / x)) := by
  obtain ⟨hw0, hw1⟩ := hw
  have hx0 : 0 < x := by linarith
  have hb1 : 1 < b := by nlinarith
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx.le
  have hf8 : 1 / (8 * x ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hf0 : 0 < 1 / (8 * x ^ 3) := by positivity
  have hbη : (2 + b) * η ≤ 1 / 4 := by linarith
  have hP : 1 / 2 ≤ (1 + w) * x ^ 2 := by nlinarith
  obtain ⟨y₂, hy₂, hp₂⟩ := exists_plan_eq e g ℓ h c hT hD (by linarith) le_rfl hH hP hB2 hW hbη
    hε1 (by linarith) hA hX
  obtain ⟨y₁, hy₁, hp₁⟩ := exists_plan_eq e g ℓ h c hT hD (by linarith) le_rfl hH hP hB1 hW hbη
    hε1 (by linarith) hA hX
  obtain ⟨y₃, hy₃, hp₃⟩ := exists_plan_eq e g ℓ h c hT hD le_rfl (by linarith) hH
    (by linarith : 1 / 2 ≤ x / 2) hB3 hW hbη hε1 (by linarith) hA hX
  have hF : 1 / b * ((1 + b) * (1 / ((1 + w) * x ^ 2)) - x * z) =
      NAP.recMap x (ENNReal.ofReal b) w z := by
    rw [NAP.recMap, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
      mul_one_div]
  have hF0 := (rec_fixed_point hx (β := ENNReal.ofReal b)
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by nlinarith)) ⟨hw0.le, hw1⟩
    (ENNReal.ofReal_le_ofReal hbx) z).2 hz
  rw [hF] at hy₁ hy₂
  have hf : 1 / (4 * x ^ 3) = 2 * (1 / (8 * x ^ 3)) := by field_simp; norm_num
  rw [hf] at hF0
  rw [abs_le] at hy₁ hy₂ hy₃
  have hy₁' : 1 / (8 * x ^ 3) ≤ y₁ := by linarith
  have hy₂' : 1 / (8 * x ^ 3) ≤ y₂ := by linarith
  have hy₃' : 2 / x ≤ y₃ := by
    have h1 : 1 / (1 / 2 : ℝ) * ((1 + 1 / 2) * (1 / (x / 2)) - x * z) =
        2 * (3 * (1 / x) - x * z) := by
      field_simp
      ring
    have h2 : 1 / (8 * x ^ 3) ≤ 1 / x := one_div_le_one_div_of_le hx0 (by nlinarith)
    have h3 : 2 / x = 2 * (1 / x) := by ring
    have h4 : x * z ≤ 1 / x := by
      refine (mul_le_mul_of_nonneg_left hz hx0.le).trans_eq ?_
      field_simp
    rw [h1] at hy₃
    linarith
  refine ⟨y₁, y₂, ⟨hy₁', by linarith⟩, ⟨hy₂', by linarith⟩, hp₁ (hf0.trans_le hy₁'), ?_, ?_⟩
  · rw [hp₂ (hf0.trans_le hy₂')]
    exact min_le_left _ _
  · have h0 : 0 < 2 / x := by positivity
    rw [hp₃ (h0.trans_le hy₃')]
    refine (min_le_left _ _).trans ?_
    gcongr

/-- [INC-P015, Lemma `lem:path`] for one history at `t_ℓ` and a count `N'` of `c` at `t_{ℓ+1}`
between a plan at `t_{ℓ+1} / 2` and the bound of Lemma `lem:service`. Here `ε` bounds the errors of
Step 4, and `ϱ = 14 ε + 4 η`. -/
lemma calm_of_history (e : Fin K ≃ α) (g : Grid K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : Hist Unit α ℝ n)
    {μ : α → ℝ} {c : α} {x b w g₀ η ε N' M L T N D : ℝ}
    (hLdef : L = Real.log (g.t ℓ)) (hTdef : T = Real.log (g.t (ℓ + 1)))
    (hDdef : D = (M - μ c) ^ 2 / 2) (hN : N = HY.count h (g.t ℓ) c)
    (hx : 1 < x) (hw : w ∈ Set.Ioc 0 1)
    (hbx : (1 + w) * x ≤ b) (hg₀ : 0 < g₀) (hΔ : g₀ ≤ M - μ c) (hΔ1 : M - μ c ≤ 1) (hη : 0 < η)
    (hε1 : 8 * (2 + b) * η ≤ ε) (hε2 : 8 / g₀ ^ 2 * √η ≤ ε)
    (hε : 14 * ε + 4 * η ≤ 1 / (8 * x ^ 3))
    (hlead : μ (NAP.leader e g ℓ h) = M) (hn1 : 1 ≤ N) (hn : x ^ 2 * L ≤ D * N)
    (hnb : L ≤ η * g₀ ^ 2 / (8 * x) * HY.count h (g.t ℓ) (NAP.leader e g ℓ h))
    (hZ : NAP.information g ℓ h μ ≤ η * L)
    (hnet : max (NAP.net g ℓ h c (2 * g.t (ℓ + 1)) b ((1 + w / 4) * g.ratio ℓ))
      (NAP.net g ℓ h c (2 * g.t (ℓ + 1)) (1 / 2) (1 / 2 - w / 8)) ≤ 1)
    (hN1 : NAP.plan e g ℓ h c (g.t (ℓ + 1) / 2) b ((1 + w) * g.ratio ℓ) ≤ N')
    (hN2 : N' ≤ max N (NAP.target e g b w ℓ h c (2 * g.t (ℓ + 1))) + 1)
    (hq : |T / L - x| ≤ η / 2)
    (hB2 : |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1)) / T - (1 + w) * x ^ 2| ≤ η)
    (hB1 : |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log (g.t (ℓ + 1) / 2) / T - (1 + w) * x ^ 2| ≤ η)
    (hB3 : |1 / 2 * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1)) / T - x / 2| ≤ η)
    (hcap : 4 * x ≤ Real.log (g.t (ℓ + 1) / 2)) (hLη : 1 / η ≤ L) :
    L / (D * N) ≤ 1 / x ^ 2 ∧
    (min ((1 - (14 * ε + 4 * η)) * x * (L / (D * N)))
        (NAP.recMap x (ENNReal.ofReal b) w (L / (D * N)) - (14 * ε + 4 * η)) ≤ T / (D * N') ∧
      T / (D * N') ≤ NAP.recMap x (ENNReal.ofReal b) w (L / (D * N)) + (14 * ε + 4 * η)) ∧
    N' ≤ max N (8 * x ^ 3 * T / D) + 1 := by
  have hx0 : 0 < x := by linarith
  have hb1 : 1 < b := by nlinarith [hw.1]
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε1
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx.le
  have hf8 : 1 / (8 * x ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hf0 : 0 < 1 / (8 * x ^ 3) := by positivity
  have hηε : η ≤ ε := by nlinarith
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hLη
  have hLT : L ≤ T := hLdef ▸ hTdef ▸ g.logEnd_monotone ℓ.le_succ
  have hT : 0 < T := by linarith
  obtain ⟨⟨hD, hN0, hz⟩, hH, hA, hX⟩ := calm_accuracy e g hℓ h hDdef hN rfl hL hT hx hg₀ hΔ hΔ1
    hη (by linarith) hηε hε2 hlead hn hnb hZ hq
  have hW : NAP.dispersion g ℓ h ≤ η * T :=
    (dispersion_le_information g h hℓ μ).trans (hZ.trans (by gcongr))
  obtain ⟨y₁, y₂, ⟨hy₁, hF1⟩, ⟨hy₂, hF2⟩, hp₁, hp₂, hp₃⟩ := calm_plans e g h hx hw hbx hT hD hz
    hε1 (by linarith) hW hH hA hX hB1 hB2 hB3
  have hTL : T ≤ 2 * x * L := (div_le_iff₀ hL).1 (by linarith [(abs_le.1 hq).2])
  have hplan : ∀ y, 1 / (8 * x ^ 3) ≤ y → T / (D * y) ≤ 8 * x ^ 3 * T / D := fun y hy ↦ by
    have hy0 := hf0.trans_le hy
    rw [div_le_div_iff₀ (by positivity) hD]
    rw [div_le_iff₀ (by positivity)] at hy
    linarith [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ T * D)]
  -- the plan of degree `1/2` is below the count
  have hp₃' : T / (D * (2 / x)) ≤ N := by
    rw [div_le_iff₀ (by positivity)]
    calc T ≤ 2 * x * L := hTL
      _ = 2 / x * (x ^ 2 * L) := by field_simp
      _ ≤ 2 / x * (D * N) := by gcongr
      _ = _ := by ring
  have htgt : N' ≤ max N (T / (D * y₂)) + 1 := by
    refine hN2.trans (add_le_add_left (max_le (le_max_left _ _) ?_) 1)
    obtain ⟨hnet1, hnet2⟩ := max_le_iff.1 hnet
    exact max_le
      (max_le ((hnet1.trans hn1).trans (le_max_left _ _)) (hp₂.trans (le_max_right _ _)))
      (max_le ((hnet2.trans hn1).trans (le_max_left _ _))
        ((hp₃.trans hp₃').trans (le_max_left _ _)))
  -- the plan of degree `b` is not capped
  have hlow : T / (D * y₁) ≤ N' := by
    refine le_trans ?_ hN1
    rw [hp₁, NAP.planCap, ← hN]
    refine le_min le_rfl ((hplan y₁ hy₁).trans ?_)
    have h1 : (4 * x) ^ 2 ≤ max (Real.log (g.t (ℓ + 1) / 2)) 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hcap.trans (le_max_left _ _)) 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hN0.le)
    rw [div_le_iff₀ hD]
    calc 8 * x ^ 3 * T ≤ 8 * x ^ 3 * (2 * x * L) := by gcongr
      _ = 16 * x ^ 2 * (x ^ 2 * L) := by ring
      _ ≤ 16 * x ^ 2 * (D * N) := by gcongr
      _ = _ := by ring
  have hy₁0 := hf0.trans_le hy₁
  have hN'0 : 0 < N' := lt_of_lt_of_le (by positivity) hlow
  have hD1 : D ≤ 1 := by rw [hDdef]; nlinarith
  have hDT : D / T ≤ η := by
    rw [div_le_iff₀ hT]
    rw [div_le_iff₀ hη] at hLη
    linarith [mul_le_mul_of_nonneg_right hLT hη.le]
  exact ⟨hz, calm_step hx hD hL hT hN0 hN'0 hz hq (by linarith) hDT hy₁0
    (hf0.trans_le hy₂) hlow htgt hF1 hF2 le_rfl (by positivity),
    htgt.trans (add_le_add_left (max_le_max_left _ (hplan y₂ hy₂)) 1)⟩

end History

/-- What "`ℓ` large" guarantees in the proof of Lemma `lem:path`. -/
lemma eventually_calm_constants {K : ℕ} {x : ℝ} (hx : 1 < x) {g : Grid K}
    (hg : Tendsto g.ratio atTop (𝓝 x)) {w b' γ η δ : ℝ} (G : ℝ) (hw : 0 < w) (hb' : 0 < b')
    (hγ : 0 < γ) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ ℓ in atTop,
      (G * Real.exp (-(γ / 2) * Real.log (g.t ℓ)) ≤ 1 ∧
        ((1 + w / 4) * x ^ 2 - w / 16) * Real.log (g.t ℓ) ≤ NAP.ceiling g w ℓ ∧
        Real.log (g.t ℓ) ≤ δ * Real.exp (Real.log (g.t ℓ) / (4 * b')) ∧
        1 / η ≤ Real.log (g.t ℓ) ∧ 2 * Real.log 2 ≤ Real.log (g.t ℓ)) ∧
      |Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) - x| ≤ η / 2 ∧
      |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1)) / Real.log (g.t (ℓ + 1)) -
        (1 + w) * x ^ 2| ≤ η ∧
      |(1 + w) * g.ratio ℓ * g.ratio ℓ * Real.log (g.t (ℓ + 1) / 2) / Real.log (g.t (ℓ + 1)) -
        (1 + w) * x ^ 2| ≤ η ∧
      |1 / 2 * g.ratio ℓ * Real.log (2 * g.t (ℓ + 1)) / Real.log (g.t (ℓ + 1)) - x / 2| ≤ η ∧
      4 * x ≤ Real.log (g.t (ℓ + 1) / 2) := by
  have hx0 : 0 < x := by linarith
  have hL : Tendsto (fun ℓ ↦ Real.log (g.t ℓ)) atTop atTop := g.tendsto_logEnd_atTop
  have hq := tendsto_log_mul_t_succ_div_log_t hg one_pos
  simp only [one_mul] at hq
  -- `log(a t_{ℓ+1}) / log t_{ℓ+1} → 1`
  have ha : ∀ a : ℝ, 0 < a → Tendsto (fun ℓ ↦ Real.log (a * g.t (ℓ + 1)) /
      Real.log (g.t (ℓ + 1))) atTop (𝓝 1) := fun a ha ↦ by
    have h := (tendsto_log_mul_t_succ_div_log_t hg ha).div hq hx0.ne'
    rw [div_self hx0.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    exact div_div_div_cancel_right₀ (g.logEnd_pos hℓ).ne' _ _
  have hclose : ∀ {u : ℕ → ℝ} {l r : ℝ}, Tendsto u atTop (𝓝 l) → 0 < r →
      ∀ᶠ ℓ in atTop, |u ℓ - l| ≤ r := fun {_ l _} hu hr ↦ by
    have h := (hu.sub_const l).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_le_const hr
  have hB : ∀ a : ℝ, 0 < a → Tendsto (fun ℓ ↦ (1 + w) * g.ratio ℓ * g.ratio ℓ *
      (Real.log (a * g.t (ℓ + 1)) / Real.log (g.t (ℓ + 1)))) atTop (𝓝 ((1 + w) * x ^ 2)) :=
    fun a ha' ↦ by
      have h := ((hg.const_mul (1 + w)).mul hg).mul (ha a ha')
      rwa [mul_one, mul_assoc, ← sq] at h
  have hB3 := (hg.const_mul (1 / 2)).mul (ha 2 two_pos)
  rw [mul_one, one_div_mul_eq_div] at hB3
  have e1 : Tendsto (fun ℓ ↦ G * Real.exp (-(γ / 2) * Real.log (g.t ℓ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hL.const_mul_atTop_of_neg (by linarith : -(γ / 2) < 0))).const_mul G
    rwa [mul_zero] at h
  have e3 : Tendsto (fun ℓ ↦ Real.log (g.t ℓ) * Real.exp (-(1 / (4 * b') * Real.log (g.t ℓ))))
      atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (hL.const_mul_atTop (by positivity : 0 < 1 / (4 * b')))).const_mul (4 * b')
    rw [mul_zero] at h
    refine h.congr fun ℓ ↦ ?_
    simp only [Function.comp_apply]
    field_simp
  have e7 : Tendsto (fun ℓ ↦ Real.log (g.t (ℓ + 1) / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_iff_nat 1).2 g.strictMono.tendsto_atTop)).atTop_div_const two_pos)
  filter_upwards [e1.eventually_le_const one_pos,
    (tendsto_ceiling_div_log_t hg w).eventually_const_le
      (sub_lt_self _ (by positivity : 0 < w / 16)),
    e3.eventually_le_const hδ, hL.eventually_ge_atTop (1 / η),
    hL.eventually_ge_atTop (2 * Real.log 2), hclose hq (half_pos hη), hclose (hB 2 two_pos) hη,
    hclose (hB 2⁻¹ (by norm_num)) hη, hclose hB3 hη, e7.eventually_ge_atTop (4 * x),
    eventually_ge_atTop 1] with ℓ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hℓ
  have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  refine ⟨⟨h1, (le_div_iff₀ hL0).1 h2, ?_, h4, h5⟩, h6, ?_, ?_, ?_, h10⟩
  · rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_div_mul_eq_div] at h3
  · rwa [mul_div_assoc]
  · rwa [mul_div_assoc, div_eq_inv_mul (g.t (ℓ + 1) : ℝ)]
  · rwa [mul_div_assoc]

/-- [INC-P015, Lemma `lem:path`] One batch on a calm path. -/
theorem calm_batch {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) {g₀ : ℝ} (hg₀ : g₀ ∈ Set.Ioc 0 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ η ∈ Set.Ioc 0 η₀, ∃ ℓ₁ : ℕ, ∀ ℓ, ℓ₁ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ ≤ η * Real.log (g.t ℓ) →
        ∀ z : ℕ → ℝ, (∀ k, z k = Real.log (g.t k) /
            (((⨆ i, μ i) - μ c) ^ 2 / 2 * pullCount IT.action c (g.t k) ω')) →
          (μ (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) = ⨆ i, μ i ∧ z ℓ ≤ 1 / x ^ 2) ∧
          (min ((1 - C * √η) * x * z ℓ)
              (NAP.recMap x (ENNReal.ofReal b) w (z ℓ) - C * √η) ≤ z (ℓ + 1) ∧
            z (ℓ + 1) ≤ NAP.recMap x (ENNReal.ofReal b) w (z ℓ) + C * √η) ∧
          (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤
            max (pullCount IT.action c (g.t ℓ) ω' : ℝ)
              (16 * x ^ 3 / ((⨆ i, μ i) - μ c) ^ 2 * Real.log (g.t (ℓ + 1))) + 1 := by
  -- pairs that no schedule has
  by_cases hbw : (w ∈ Set.Ioc 0 1 ∧ (1 + w) * x ≤ b) ∧ 0 < w' ∧ 1 ≤ b'
  swap
  · refine ⟨1, one_pos, 1, le_rfl, fun η _ ↦ ⟨2, fun ℓ hℓ e β ω hs hb hw hb' hw' ↦ (hbw ?_).elim⟩⟩
    have h1 := hs.mul_le (by linarith) (show 1 ≤ ℓ - 1 by omega)
    have h2 := hs.margin_pos (ℓ - 1) (by omega)
    rw [← hb, ← hw, ← hb', ← hw']
    exact ⟨⟨⟨hs.margin_pos ℓ (by omega), hs.margin_le_one ℓ (by omega)⟩,
      hs.mul_le (by linarith) (by omega)⟩, h2, by nlinarith⟩
  obtain ⟨⟨⟨hw0, hw1⟩, hbx⟩, hw'0, hb'1⟩ := hbw
  obtain ⟨hg0, hg1⟩ := hg₀
  have hx0 : 0 < x := by linarith
  have hb1 : 1 < b := by nlinarith
  have hb0 : 0 < b := by linarith
  set γ := NAP.driftRate x b w with hγdef
  have hγ : 0 < γ := by rw [hγdef, NAP.driftRate]; positivity
  -- the constants
  set C₀ := 8 * (2 + b) + 8 / g₀ ^ 2 with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  set C := 14 * C₀ + 4 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (γ / 2) (min (w / 16 / (1 + 8 / w)) ((1 / (8 * x ^ 3 * C)) ^ 2)), by positivity,
    C, by linarith, fun η ⟨hη0, hη1⟩ ↦ ?_⟩
  obtain ⟨hηγ, hη2⟩ := le_min_iff.1 hη1
  obtain ⟨hηw, hηC⟩ := le_min_iff.1 hη2
  rw [le_div_iff₀ (by positivity), mul_comm] at hηw
  set s := √η with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hη0
  have hηs : η = s ^ 2 := (Real.sq_sqrt hη0.le).symm
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx.le
  have hCs : C * s ≤ 1 / (8 * x ^ 3) := by
    have h1 : s ≤ 1 / (8 * x ^ 3 * C) := Real.sqrt_le_iff.2 ⟨by positivity, hηC⟩
    refine (mul_le_mul_of_nonneg_left h1 hC0.le).trans_eq ?_
    field_simp
  have hf8 : 1 / (8 * x ^ 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs1 : s ≤ 1 / 4 := by nlinarith
  have hηs' : η ≤ s := by rw [hηs]; nlinarith
  have hϱ : 14 * (C₀ * s) + 4 * η ≤ C * s := by rw [hC]; linarith
  have hε1 : 8 * (2 + b) * η ≤ C₀ * s :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) hηs' hη0.le hC₀0.le
  have hε2 : 8 / g₀ ^ 2 * s ≤ C₀ * s :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs0.le
  -- the ranks
  obtain ⟨k₀, hk₀, hserved⟩ := exists_served (α := α) hx hg b w
  obtain ⟨k₁, -, hserved'⟩ := exists_served (α := α) hx hg b' w'
  obtain ⟨_, -, k₂, hleader⟩ := suboptimal_leader hK hx g hg b w b' w'
  obtain ⟨_, -, k₃, hnet⟩ := suboptimal_net hK hx g hg b w b' w'
  obtain ⟨k₄, hk₄⟩ := eventually_atTop.1 (eventually_calm_constants hx hg (g₀ ^ (-2 * b)) hw0
    (by linarith : 0 < b') hγ hη0 (by positivity : 0 < η * g₀ ^ 2 / (8 * x)))
  refine ⟨max 2 (max k₀ (max (k₁ + 1) (max k₂ (max k₃ k₄)))),
    fun ℓ hℓ e β ω hs hb hw hb' hw' μ hμ hgap c hc ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓ2, hℓ0, hℓ1, hℓ3, hℓ4, hℓ5⟩ := hℓ
  obtain ⟨⟨hG, hR, hδ, hLη, hL2⟩, hq, hB2, hB1, hB3, hcap⟩ := hk₄ ℓ hℓ5
  have hℓ' : 1 ≤ ℓ := by omega
  have hleader := ae_all_iff.2 fun i ↦ ae_all_iff.2
    (hleader ℓ hℓ3 e β ω hs hb hw hb' hw' μ hμ i)
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g β ω)
      (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic,
    hleader, hnet ℓ hℓ4 e β ω hs hb hw hb' hw' μ hμ c hc] with ω' hrun hleader hnet hZ z hz
  have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ'
  -- the noise is too small for a sub-optimal leader or an open net
  have hsmall : ∀ i, μ i < ⨆ j, μ j → ((⨆ j, μ j) - μ i) ^ (-2 * b) *
      Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
        (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ≤ 1 := fun i hi ↦ by
    refine le_trans ?_ hG
    rw [mul_assoc, Real.rpow_def_of_pos (g.t_pos hℓ'), ← Real.exp_add]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hg0 (hgap i hi) (by linarith))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have h1 := (min_le_left _ (NAP.ceiling g w ℓ)).trans hZ
    have h2 := mul_le_mul_of_nonneg_right hηγ hL0.le
    rw [← hγdef]
    linarith
  have hlead : μ (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) = ⨆ i, μ i := by
    by_contra hne
    have hlt := lt_of_le_of_ne (le_ciSup (Set.finite_range μ).bddAbove
      (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω'))) hne
    have h1 := (hleader _ hlt rfl).1.trans (hsmall _ hlt)
    have h2 : (2 : ℝ) ≤ g.t (ℓ + 1) := by exact_mod_cast g.two_le_t (by omega)
    linarith
  have hnet1 := not_lt.1 fun h ↦ ((hnet _ rfl h).1.trans (hsmall c hc)).not_gt h
  -- the counts at `t_ℓ`
  have hn := sq_le_count_of_net_le_one g _ hℓ' hx hb0 hw0 hL0
    ((le_max_left _ _).trans hnet1) hR hZ hηw
  have hcl : c ≠ NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') := fun h ↦
    hc.ne ((congrArg μ h).trans hlead)
  have hserve := (hserved ℓ hℓ0 e β ω hs hb hw ω' hrun).1 c hcl
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hserve' := hserved' k (by omega) e β ω hs hb' hw' ω' hrun
  have hnb := exp_le_count_leader e (by omega : 1 ≤ k) hb'1 hw'0 (by linarith : η ≤ 1 / 4) hL2 hZ
    ⟨fun a ha ↦ (hserve'.1 a ha).1, hserve'.2⟩
  have hnb' := hδ.trans (mul_le_mul_of_nonneg_left hnb (by positivity))
  have hn1 : (1 : ℝ) ≤ pullCount IT.action c (g.t (k + 1)) ω' := by
    exact_mod_cast one_le_pullCount hrun hℓ' c
  rw [count_hist] at hn
  rw [← count_hist] at hnb'
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := calm_of_history e g hℓ' _ rfl rfl rfl
    (congrArg Nat.cast (count_hist ω' _ c).symm) hx ⟨hw0, hw1⟩ hbx hg0 (hgap c hc)
    (by linarith [ciSup_le fun i ↦ (hμ i).2, (hμ c).1]) hη0 hε1 hε2 (hϱ.trans hCs) hlead hn1 hn hnb'
    hZ hnet1 (((le_max_right _ _).trans (le_max_left _ _)).trans hserve.1) hserve.2 hq hB2 hB1 hB3
    hcap hLη
  rw [← hz, ← hz] at h2 h3
  rw [← hz] at h1
  have hz0 : 0 ≤ z (k + 1) := by
    rw [hz]
    exact div_nonneg hL0.le (by positivity)
  refine ⟨⟨hlead, h1⟩, ⟨(min_le_min ?_ ?_).trans h2, h3.trans ?_⟩, h4.trans_eq ?_⟩
  · gcongr
  · linarith
  · linarith
  · congr 2
    field_simp
    ring

end Incognita.P015
