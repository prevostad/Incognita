/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.FragileGrid
public import Incognita.P019.FragileStage
public import Incognita.P019.ThreeLaws

/-! # P019, `thm:exact`(iii): one future end is not enough on a fragile class

* `exact_fragile_growth` (second claim). The instances are `κ⁻` and `κ⁺`: the arm `a` has the law
  `P⁻` or `P⁺` and the other arms have the law `Q`. They do not depend on `i`. For a grid `g` with
  limit `x` and an excess `δ > 0`, one takes `i` so large that the stage
  `eventually_forall_le_count_or` applies to the instance `ν` in which the arm `a` has the law
  `P_i`. The grid is then the limit grid of `exists_grid_frequently_of_excess`.
* `exact_fragile` (first claim). With `f(t) = exp(√(log t))` the second claim contradicts the bound
  `O(log t_ℓ)`. Here the logarithmic box is used: it gives `𝒦_c > 0` (`dInf_ne_zero_of_box`), so
  that the bound supposed for the arm `c` is finite. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open LMLExplore.Bandits (sub_le_gap)

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- If `limsup E(t_ℓ) / log t_ℓ < u`, then `E(t_ℓ) ≤ u log t_ℓ` for `ℓ` large. -/
lemma eventually_le_mul_logEnd {K : ℕ} (g : Grid K) {E : ℕ → ℝ} {u : ℝ}
    (h : limsup (fun ℓ ↦ ENNReal.ofReal (E ℓ / Real.log (g.t ℓ))) atTop < ENNReal.ofReal u) :
    ∀ᶠ ℓ in atTop, E ℓ ≤ u * g.logEnd ℓ := by
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_ge_atTop 1] with ℓ h1 h2
  exact ((div_lt_iff₀ (g.logEnd_pos h2)).1 (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1).le

/-- If `limsup d_i / I_i ≤ 1` and `I_i → ∞` with `I_i < ∞`, then `d_i ≤ (1 + ε) I_i` for `i`
large. -/
lemma eventually_le_ofReal_mul_toReal {d I : ℕ → ℝ≥0∞} (hI : ∀ i, I i ≠ ∞)
    (hlim : Tendsto I atTop (𝓝 ∞)) (h : limsup (fun i ↦ d i / I i) atTop ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ i in atTop, d i ≤ ENNReal.ofReal ((1 + ε) * (I i).toReal) := by
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ε) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt h1),
    hlim.eventually_const_lt ENNReal.zero_lt_top] with i h2 h3
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hI i)]
  exact (ENNReal.div_le_iff h3.ne' (hI i)).1 h2.le

/-- **The constants of a stage** [INC-P019, proof of Theorem `thm:exact`(iii), Step 3]: the bound on
the log-likelihood ratios, divided by `log t_ℓ`, is below `x² + (3/4) x δ` if `ε` is small and `D`
is large. The constants are not the paper's. -/
lemma fragile_constants {x δ ε D k : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hεδ : 44 * x * ε ≤ δ) (hD : 1 / ε ≤ D)
    (hD' : 4 * (2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) * (x + 1)) * (k + 1)) / (x * δ) ≤ D) :
    (1 + ε) * (x ^ 2 * (1 + ε) / D) * ((1 + ε) * D + 1) +
      2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) / D * (x + 1)) * (k + 1) < x ^ 2 + 3 / 4 * (x * δ) := by
  have hx0 : 0 < x := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hεδ
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have h1 : 1 / D ≤ ε := (one_div_le hD0 hε).2 hD
  have h2 : 2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) / D * (x + 1)) * (k + 1) ≤ x * δ / 4 := by
    rw [div_le_iff₀ (by positivity)] at hD'
    have h3 : 2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) / D * (x + 1)) * (k + 1) =
        2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) * (x + 1)) * (k + 1) / D := by ring
    rw [h3, div_le_iff₀ hD0]
    linarith
  have h4 : (1 + ε) * (x ^ 2 * (1 + ε) / D) * ((1 + ε) * D + 1) =
      x ^ 2 * ((1 + ε) ^ 2 * (1 + ε + 1 / D)) := by
    field_simp
  have h5 : (1 + ε) ^ 2 * (1 + ε + 1 / D) ≤ 1 + 11 * ε := by
    have h6 : (1 + ε) ^ 2 * (1 + ε + 1 / D) ≤ (1 + ε) ^ 2 * (1 + ε + ε) := by gcongr
    have h7 : ε ^ 2 ≤ ε := by nlinarith
    have h8 : ε ^ 3 ≤ ε := by nlinarith
    nlinarith
  have h9 : x ^ 2 * (11 * ε) ≤ x * δ / 4 := by nlinarith
  have h10 := mul_le_mul_of_nonneg_left h5 (sq_nonneg x)
  have h11 : 0 < x * δ := by positivity
  rw [h4]
  linarith

/-- **A fragile class: the cost of exactness** [INC-P019, Theorem `thm:exact`(iii), second claim].
See `Incognita.Statements.P019.exact_fragile_growth`. -/
theorem exact_fragile_growth {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (_hbox : IsLogarithmicBox F box)
    {x : ℝ} (hx : 1 ≤ x) {Q Pm Pp G : Measure ℝ} {P : ℕ → Measure ℝ} (hQ : Q ∈ F) (hPm : Pm ∈ F)
    (hPp : Pp ∈ F) (hmQ : Pm[id] < Q[id]) (hQp : Q[id] < Pp[id]) (hG : IsProbabilityMeasure G)
    (hGm : klDiv G Pm ≠ ⊤) (hGp : klDiv G Pp ≠ ⊤)
    (hP : ∀ i, P i ∈ F ∧ (P i)[id] < Q[id] ∧ LMLExplore.Bandits.dInf F (P i) Q[id] ≠ ⊤)
    (hlim : Tendsto (fun i ↦ LMLExplore.Bandits.dInf F (P i) Q[id]) atTop (nhds ⊤))
    (hm : limsup (fun i ↦ klDiv (P i) Pm / LMLExplore.Bandits.dInf F (P i) Q[id]) atTop ≤ 1)
    (hp : limsup (fun i ↦ klDiv (P i) Pp / LMLExplore.Bandits.dInf F (P i) Q[id]) atTop ≤ 1)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (1 : ℕ∞) π)
    (hbound : ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) → g.HasLongBatches →
      ∀ (i : ℕ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α), ν a = P i → (∀ b ≠ a, ν b = Q) →
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
            ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (P i) Q[id])⁻¹)
    (f : ℕ → ℝ) (hf : ∀ t, 1 ≤ t → 0 < f t)
    (hflog : (fun t : ℕ ↦ Real.log (f t)) =o[atTop] fun t : ℕ ↦ Real.log t) :
    ∃ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) ∧ g.HasLongBatches ∧
      ∃ (ν : Kernel α ℝ) (_ : IsMarkovKernel ν), ν ∈ productClass (fun _ ↦ F) ∧
        ∃ c : α, 0 < gap ν c ∧ ∃ᶠ ℓ in atTop, f (g.t ℓ) ≤
          ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν)) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hK
  obtain ⟨a, o, hao⟩ := exists_pair_ne α
  have hν₀ : Kernel.const α Q ∈ productClass (fun _ : α ↦ F) := fun _ ↦ by
    rw [Kernel.const_apply]
    exact hQ
  -- the two instances `κ⁻` and `κ⁺`
  obtain ⟨κm, _, hκmF, hκma, hκm⟩ := exists_kernel_update hF hν₀ a hPm
  obtain ⟨κp, _, hκpF, hκpa, hκp⟩ := exists_kernel_update hF hν₀ a hPp
  simp only [Kernel.const_apply] at hκm hκp
  set k₂ : ℝ≥0 := max (klDiv G Pm).toNNReal (klDiv G Pp).toNNReal
  have hGm' : klDiv G (κm a) ≤ k₂ := by
    rw [hκma, ← ENNReal.coe_toNNReal hGm]
    exact ENNReal.coe_le_coe.2 (le_max_left _ _)
  have hGp' : klDiv G (κp a) ≤ k₂ := by
    rw [hκpa, ← ENNReal.coe_toNNReal hGp]
    exact ENNReal.coe_le_coe.2 (le_max_right _ _)
  have hx0 : 0 < x := by linarith
  obtain ⟨g, hg, hglong, hfreq⟩ := exists_grid_frequently_of_excess hx
    (B := fun g ℓ ↦ f (g.t ℓ) ≤ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g) (Environment.bandit κm)) ∨
      ∃ b, b ≠ a ∧ f (g.t ℓ) ≤ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (π g) (Environment.bandit κp))) (by
    intro δ hδ g hg hglong
    set ε : ℝ := min 1 (δ / (44 * x))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hεδ : 44 * x * ε ≤ δ := (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
    -- the index `i`
    obtain ⟨i, hi1, hi2, hi3⟩ := ((eventually_le_ofReal_mul_toReal (fun i ↦ (hP i).2.2) hlim hm
      hε).and ((eventually_le_ofReal_mul_toReal (fun i ↦ (hP i).2.2) hlim hp hε).and
        (hlim.eventually_const_lt (ENNReal.ofReal_lt_top (r := max (1 / ε)
          (4 * (2 * (1 + ε) / ε * (x ^ 2 * (1 + ε) * (x + 1)) * (k₂ + 1)) / (x * δ))))))).exists
    have hfin := (hP i).2.2
    set D := (LMLExplore.Bandits.dInf F (P i) Q[id]).toReal
    have hDeq : LMLExplore.Bandits.dInf F (P i) Q[id] = ENNReal.ofReal D :=
      (ENNReal.ofReal_toReal hfin).symm
    have hDmax := ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_of_le_left (by positivity)) hfin).1
      hi3).le
    have hD0 : 0 < D := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hDmax)
    have hconst := fragile_constants hx hε (min_le_left _ _) hεδ
      ((le_max_left _ _).trans hDmax) ((le_max_right _ _).trans hDmax)
    -- the instance `ν` in which the arm `a` has the law `P_i`
    obtain ⟨ν, _, hνF, hνa, hν⟩ := exists_kernel_update hF hν₀ a (hP i).1
    simp only [Kernel.const_apply] at hν
    have hv := eventually_le_mul_logEnd g (u := x ^ 2 * (1 + ε) / D)
      ((hbound g hg hglong i ν a hνa hν).trans_lt (by
        rw [hDeq, ← ENNReal.ofReal_inv_of_pos hD0, ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
        rw [← div_eq_mul_inv]
        refine div_lt_div_of_pos_right ?_ hD0
        nlinarith [pow_pos hx0 2]))
    refine (eventually_forall_le_count_or hπ ν κm κp a (fun c hc ↦ (hκm c hc).trans (hν c hc).symm)
      (fun c hc ↦ (hκp c hc).trans (hν c hc).symm) G (k₁ := ((1 + ε) * D).toNNReal) (k₂ := k₂)
      ?_ ?_ hGm' hGp' (δ := δ) (A₁ := x ^ 2 + 3 / 4 * (x * δ)) hx (by positivity) hε ?_ ?_ hf hflog
      hg hv).frequently
    · rw [hνa, hκma]
      exact hi1
    · rw [hνa, hκpa]
      exact hi2
    · rw [Real.coe_toNNReal _ (by positivity)]
      exact hconst
    · nlinarith [mul_pos hx0 hδ])
  refine ⟨g, hg, hglong, ?_⟩
  rcases frequently_or_distrib.1 hfreq with h | h
  · refine ⟨κm, inferInstance, hκmF, a, ?_, h⟩
    refine lt_of_lt_of_le ?_ (sub_le_gap κm a o)
    rw [hκma, hκm o hao.symm]
    exact sub_pos.2 hmQ
  · obtain ⟨b, hb⟩ : ∃ b, ∃ᶠ ℓ in atTop, b ≠ a ∧ f (g.t ℓ) ≤
        ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit κp)) := by
      by_contra! hnot
      exact h ((eventually_all.2 hnot).mono fun ℓ hℓ ⟨b, hba, hb⟩ ↦ (hℓ b hba).not_ge hb)
    obtain ⟨-, hba, -⟩ := hb.exists
    refine ⟨κp, inferInstance, hκpF, b, ?_, hb.mono fun _ h ↦ h.2⟩
    refine lt_of_lt_of_le ?_ (sub_le_gap κp b a)
    rw [hκpa, hκp b hba]
    exact sub_pos.2 hQp

/-- **The information constants are positive** if the class has a logarithmic box: for `P, Q ∈ F`
with `m(P) < m(Q)`, `1 / 𝒦_F(P, m(Q))` is at most the rate of the box (Lai–Robbins), which is
finite. -/
lemma dInf_ne_zero_of_box {F : Set (Measure ℝ)} (hF : IsLawClass F) {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ} (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) : LMLExplore.Bandits.dInf F P Q[id] ≠ 0 := by
  have := hF.isProbabilityMeasure P hP
  have := hF.isProbabilityMeasure Q hQ
  obtain ⟨C, hC⟩ := (hbox P hP Q hQ hPQ).1
  have h1 : sequentialConstant F P Q ≤ ENNReal.ofReal C := by
    refine (iInf₂_le box hbox).trans (limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards [eventually_ge_atTop 2] with T hT
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.log_pos ?_)).2 (hC T hT))
    exact_mod_cast hT
  refine (lt_of_lt_of_le (ENNReal.inv_pos.2 (ENNReal.ofReal_ne_top (r := C)))
    (LMLExplore.Bandits.le_dInf_iff.2 fun R hR hQR ↦ ?_)).ne'
  have := hF.isProbabilityMeasure R hR
  by_cases hkl : klDiv P R = ∞
  · rw [hkl]
    exact le_top
  · exact ENNReal.inv_le_iff_inv_le.1 ((inv_klDiv_le_sequentialConstant hQ hR hPQ hQR hkl).trans h1)

/-- **One future end is not enough on a fragile class** [INC-P019, Theorem `thm:exact`(iii), first
claim]. See `Incognita.Statements.P019.exact_fragile`. -/
theorem exact_fragile {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    (hfr : IsFragile F) {x : ℝ} (hx : 1 ≤ x) :
    ¬ ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (1 : ℕ∞) π ∧
      ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) → g.HasLongBatches →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
                ENNReal.ofReal (x ^ 2) *
                  (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ := by
  rintro ⟨π, hπ, hbound⟩
  obtain ⟨Q, hQ, Pm, hPm, Pp, hPp, hmQ, hQp, ⟨G, hG, hGm, hGp⟩, P, hP, hlim, hm, hp⟩ := hfr
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hK
  have hsqrt : Tendsto (fun t : ℕ ↦ √(Real.log t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨g, hg, hglong, ν, _, hν, c, hc, hfreq⟩ := exact_fragile_growth hF hK hbox hx hQ hPm hPp
    hmQ hQp hG hGm hGp hP hlim hm hp π hπ (by
      intro g hg hglong i ν _ a hνa hνQ
      obtain ⟨o, hoa⟩ := exists_ne a
      have hsup : ⨆ b, (ν b)[id] = Q[id] := by
        refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
        · by_cases hb : b = a
          · rw [hb, hνa]
            exact (hP i).2.1.le
          · rw [hνQ b hb]
        · rw [← hνQ o hoa]
          exact le_ciSup (f := fun b ↦ (ν b)[id]) (Set.finite_range _).bddAbove o
      have h1 := hbound g hg hglong ν (fun b ↦ by
        by_cases hb : b = a
        · rw [hb, hνa]
          exact (hP i).1
        · rw [hνQ b hb]
          exact hQ) a (by
        refine lt_of_lt_of_le ?_ (sub_le_gap ν a o)
        rw [hνa, hνQ o hoa]
        exact sub_pos.2 (hP i).2.1)
      rwa [hsup, hνa] at h1)
    (fun t ↦ Real.exp √(Real.log t)) (fun _ _ ↦ Real.exp_pos _) (by
      simp only [Real.log_exp]
      refine Asymptotics.isLittleO_iff.2 fun r hr ↦ ?_
      filter_upwards [hsqrt.eventually_ge_atTop (1 / r)] with t ht
      have h0 : 0 ≤ Real.log t := Real.log_natCast_nonneg t
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg h0]
      nth_rw 2 [← Real.mul_self_sqrt h0]
      rw [div_le_iff₀' hr] at ht
      nlinarith [Real.sqrt_nonneg (Real.log t)])
  -- the bound supposed for the arm `c` is finite
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun b ↦ (ν b)[id])
  have hcb : (ν c)[id] < (ν b)[id] := by
    rw [hb]
    exact sub_pos.1 hc
  have hne := dInf_ne_zero_of_box hF hbox (hν c) (hν b) hcb
  have h1 := hbound g hg hglong ν hν c hc
  rw [← hb] at h1
  have hfin : ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (ν c) (ν b)[id])⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hne)
  obtain ⟨C, hC⟩ := exists_gt (ENNReal.toReal
    (ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (ν c) (ν b)[id])⁻¹))
  have h2 := eventually_le_mul_logEnd g (h1.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hC))
  have h3 := (hsqrt.comp g.strictMono.tendsto_atTop).eventually
    (((Real.tendsto_exp_div_pow_atTop 2).eventually_gt_atTop C).and (eventually_gt_atTop 0))
  obtain ⟨ℓ, h4, h5, h6, h7⟩ := (hfreq.and_eventually (h2.and h3)).exists
  simp only [Function.comp_apply] at h6 h7
  rw [lt_div_iff₀ (by positivity), Real.sq_sqrt (Real.log_natCast_nonneg _)] at h6
  exact absurd (h4.trans h5) (not_le.2 h6)

end Incognita.P019
