/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.LargestAtom
public import Incognita.P012.OneConfusing
public import Incognita.P019.OneSidedLearner
public import Incognita.P019.Witnesses

/-! # P019, `thm:between`(iii): three laws for which the price is `x`

For the class `F = {δ_0, δ_{1/2}, Q_h}`, `Q_h = (1 - h) δ_0 + h δ_1` with `1/2 < h < 1`, the best
sequential constant of the pair `(δ_0, δ_{1/2})` is `1 / D`, `D = log(1 / (1 - h))`, and the best
constant on a grid with limit `x` is `x / D` (`between_three_laws`).

* **Upper bounds** (`sequentialConstant_le_of_oneSided`, `gridConstant_le_of_oneSided`). Two laws of
  `F` with different means are separated by a one-sided test with error `e^{-D}`, so the learner of
  `exists_algorithm_of_oneSided` has the constant `(1 + ε) x / D`, for every `ε > 0`. On the
  sequential grid, `x = 1`.
* **Lower bounds** (`inv_klDiv_le_sequentialConstant`, `div_klDiv_le_gridConstant`). The instance
  `(Q_h, δ_{1/2})` is confusing for `(δ_0, δ_{1/2})` and differs from it on the first arm only, at
  the relative entropy `KL(δ_0, Q_h) = D`. A sequential learner pays `1 / D` (Lai–Robbins, in
  LMLExplore), and a batched one `x / D` (`P012.single_confusing_bound`, one batch ahead).

The paper obtains the lower bound on a grid from Proposition `prop:pair` and the item (i); here it
comes from the bound of [INC-P012] for one confusing instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open LMLExplore.Bandits (gap_eq_sub_of_card_eq_two sub_le_gap)

open scoped ENNReal Topology unitInterval

namespace Incognita.P019

/-! ### Upper bounds -/

/-- A sequence at most `c log T + C` for every `T` is at most `C' log T` for every `T ≥ 2`. -/
lemma exists_le_mul_log {E : ℕ → ℝ} {c C : ℝ} (h : ∀ T : ℕ, E T ≤ c * Real.log T + C) :
    ∃ C' : ℝ, ∀ T : ℕ, 2 ≤ T → E T ≤ C' * Real.log T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c + |C| / Real.log 2, fun T hT ↦ (h T).trans ?_⟩
  have hT' : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos (by exact_mod_cast hT)
  have h1 : |C| ≤ |C| / Real.log 2 * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    gcongr
  rw [add_mul]
  linarith [le_abs_self C]

/-- If `E T ≤ c log T + C` for every `T`, then `limsup E(t_ℓ) / log t_ℓ ≤ c` along every sequence
`t_ℓ → ∞`. -/
lemma limsup_ofReal_div_log_le {E : ℕ → ℝ} {c C : ℝ} (h : ∀ T : ℕ, E T ≤ c * Real.log T + C)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    limsup (fun ℓ ↦ ENNReal.ofReal (E (t ℓ) / Real.log (t ℓ))) atTop ≤ ENNReal.ofReal c := by
  have hlog : Tendsto (fun ℓ ↦ Real.log (t ℓ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h1 : Tendsto (fun ℓ ↦ ENNReal.ofReal (c + C / Real.log (t ℓ))) atTop
      (𝓝 (ENNReal.ofReal c)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (hlog.const_div_atTop C).const_add c
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with ℓ hℓ
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hℓ, add_mul, div_mul_cancel₀ _ hℓ.ne']
  exact h _

/-- A quantity at most `(1 + ε) x / D` for every `ε > 0` is at most `x / D`. -/
private lemma le_ofReal_div_of_forall {K : ℝ≥0∞} {x D : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → K ≤ ENNReal.ofReal ((1 + ε) * x / D)) : K ≤ ENNReal.ofReal (x / D) := by
  have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * x / D)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (x / D))) := by
    have h2 : Continuous fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * x / D) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε)

section Upper

variable {F : Set (Measure ℝ)} {D : ℝ} {P Q : Measure ℝ} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- **The sequential constant for one-sided tests** [INC-P019, proof of Theorem `thm:between`(iii)]:
if two laws of `F` with different means are separated by a one-sided test with error `e^{-D}`, then
`𝔠(P, Q) ≤ 1 / D`. -/
lemma sequentialConstant_le_of_oneSided (hD : 0 < D)
    (hF : ∀ P ∈ F, ∀ R ∈ F, P[id] < R[id] →
      ∃ c : ℝ, P (Set.Ioi c) = 0 ∧ R (Set.Iic c) ≤ ENNReal.ofReal (Real.exp (-D)))
    (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] < Q[id]) :
    sequentialConstant F P Q ≤ ENNReal.ofReal (1 / D) := by
  refine le_ofReal_div_of_forall fun ε hε ↦ ?_
  obtain ⟨π, -, hπ⟩ := exists_algorithm_of_oneSided hD hF (α := Fin 2)
    (Grid.sequential 2 (by simp)) le_rfl (Grid.tendsto_ratio_sequential _) hε
  have hbox : IsLogarithmicBox F π := fun P hP Q hQ _ _ h ↦ by
    constructor
    · obtain ⟨C, hC⟩ := hπ (pairBandit P Q) (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) 0
        ((sub_pos.2 h).trans_le (sub_le_gap (pairBandit P Q) 0 1))
      exact exists_le_mul_log hC
    · obtain ⟨C, hC⟩ := hπ (pairBandit Q P) (pairBandit_mem_productClass.2 ⟨hQ, hP⟩) 1
        ((sub_pos.2 h).trans_le (sub_le_gap (pairBandit Q P) 1 0))
      exact exists_le_mul_log hC
  obtain ⟨C, hC⟩ := hπ (pairBandit P Q) (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) 0
    ((sub_pos.2 hPQ).trans_le (sub_le_gap (pairBandit P Q) 0 1))
  exact (iInf₂_le π hbox).trans (limsup_ofReal_div_log_le hC tendsto_id)

/-- **Batched learners for one-sided tests** [INC-P019, proof of Theorem `thm:between`(iii)]: the
learner of `exists_algorithm_of_oneSided`, for two arms, is logarithmic on `g`. -/
lemma exists_isLogarithmicOnGrid_of_oneSided (hD : 0 < D)
    (hF : ∀ P ∈ F, ∀ R ∈ F, P[id] < R[id] →
      ∃ c : ℝ, P (Set.Ioi c) = 0 ∧ R (Set.Iic c) ≤ ENNReal.ofReal (Real.exp (-D)))
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Algorithm Unit (Fin 2) ℝ, IsLogarithmicOnGrid F g π ∧
      ∀ ν ∈ productClass (fun _ : Fin 2 ↦ F), ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a →
        ∃ C : ℝ, ∀ T : ℕ, ∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure π (Environment.bandit ν)) ≤ (1 + ε) * x / D * Real.log T + C := by
  obtain ⟨π, hb, hπ⟩ := exists_algorithm_of_oneSided hD hF (α := Fin 2) g hx hg hε
  refine ⟨π, ⟨hb, fun ν hν _ a ha ↦ ?_⟩, hπ⟩
  obtain ⟨C, hC⟩ := hπ ν hν a ha
  obtain ⟨C', hC'⟩ := exists_le_mul_log hC
  refine Asymptotics.IsBigO.of_bound C' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  exact hC' _ (g.two_le_t hℓ)

/-- **The batched constant for one-sided tests** [INC-P019, proof of Theorem `thm:between`(iii)]: if
two laws of `F` with different means are separated by a one-sided test with error `e^{-D}`, then
`𝔠_g(P, Q) ≤ x / D` on a grid with limit `x`. -/
lemma gridConstant_le_of_oneSided (hD : 0 < D)
    (hF : ∀ P ∈ F, ∀ R ∈ F, P[id] < R[id] →
      ∃ c : ℝ, P (Set.Ioi c) = 0 ∧ R (Set.Iic c) ≤ ENNReal.ofReal (Real.exp (-D)))
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x))
    (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] < Q[id]) :
    gridConstant F g P Q ≤ ENNReal.ofReal (x / D) := by
  refine le_ofReal_div_of_forall fun ε hε ↦ ?_
  obtain ⟨π, hlog, hπ⟩ := exists_isLogarithmicOnGrid_of_oneSided hD hF g hx hg hε
  obtain ⟨C, hC⟩ := hπ (pairBandit P Q) (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) 0
    ((sub_pos.2 hPQ).trans_le (sub_le_gap (pairBandit P Q) 0 1))
  exact (iInf₂_le π hlog).trans (limsup_ofReal_div_log_le hC g.strictMono.tendsto_atTop)

end Upper

/-! ### Lower bounds -/

section Lower

variable {F : Set (Measure ℝ)} {P Q R : Measure ℝ} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

/-- **The lower bound for a box from one law** (Lai–Robbins, [LS, Theorem 16.2]): if
`m(P) < m(Q) < m(R)` for three laws of `F`, then `liminf_T E_{P,Q}[N_1(T)] / log T ≥ 1 / KL(P, R)`
for every logarithmic box. -/
lemma inv_klDiv_le_liminf_of_box {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    (hQ : Q ∈ F) (hR : R ∈ F) (hPQ : P[id] < Q[id]) (hQR : Q[id] < R[id]) (hkl : klDiv P R ≠ ∞) :
    (klDiv P R)⁻¹ ≤ liminf (fun T : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 T ω : ℝ)
      ∂(trajMeasure box (Environment.bandit (pairBandit P Q)))) / Real.log T)) atTop := by
  have hc : LMLExplore.Bandits.IsConsistent box {pairBandit R Q} := by
    refine (isConsistentAtBatchEnds_of_isBigO (Grid.sequential (K := 2) 2 (by simp)) ?_)
      |>.isConsistent_of_sequential _
    rintro _ rfl _ c hc
    obtain rfl : c = 1 := by
      by_contra h
      obtain rfl : c = 0 := by omega
      exact hc.ne' ((gap_eq_sub_of_card_eq_two (a := 1) (b := 0) (Fintype.card_fin 2) hQR 0).trans
        (sub_self _))
    obtain ⟨C, hC⟩ := (hbox Q hQ R hR hQR).2
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact hC _ (Grid.two_le_t _ hℓ)
  refine ENNReal.le_of_forall_nnreal_lt fun c hc' ↦ ?_
  have hc1 : (c : ℝ) * (klDiv P R).toReal < 1 := by
    have h1 : (c : ℝ≥0∞) * klDiv P R < 1 := by
      rwa [← ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.coe_ne_top) (Or.inl hkl), one_div]
    have h2 := (ENNReal.toReal_lt_toReal h1.ne_top ENNReal.one_ne_top).2 h1
    simpa using h2
  have h := LMLExplore.Bandits.eventually_mul_log_le_integral_pullCount_of_klDiv
    (ν := pairBandit P Q) hc rfl (a := 0) (fun b hb ↦ by
      obtain rfl : b = 1 := by omega
      rfl) (by rw [iSup_pairBandit, max_eq_right hPQ.le]; exact hQR) hkl hc1
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, eventually_ge_atTop 2] with T hT hT2
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.log_pos ?_)).2 hT)
  exact_mod_cast hT2

/-- **The sequential lower bound from one law** (Lai–Robbins, [LS, Theorem 16.2]): if
`m(P) < m(Q) < m(R)` for three laws of `F`, then `𝔠(P, Q) ≥ 1 / KL(P, R)`. -/
lemma inv_klDiv_le_sequentialConstant (hQ : Q ∈ F) (hR : R ∈ F) (hPQ : P[id] < Q[id])
    (hQR : Q[id] < R[id]) (hkl : klDiv P R ≠ ∞) :
    (klDiv P R)⁻¹ ≤ sequentialConstant F P Q :=
  le_iInf₂ fun _ hbox ↦
    (inv_klDiv_le_liminf_of_box hbox hQ hR hPQ hQR hkl).trans liminf_le_limsup

omit [IsProbabilityMeasure R] in
/-- **The batched lower bound from one law**: if `m(P) < m(Q) < m(R) < 1` for three laws of `F` on
`[0, 1]`, then `𝔠_g(P, Q) ≥ x / KL(P, R)` on a grid with limit `x`. The instance `(R, Q)` is
confusing for `(P, Q)`, and differs from it on the first arm only: this is
`P012.single_confusing_bound`, divided by the gap. -/
lemma div_klDiv_le_gridConstant (g : Grid 2) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (hP : P ∈ F) (hQ : Q ∈ F) (hR : R ∈ F) (hP' : P ∈ unitLaws)
    (hQ' : Q ∈ unitLaws) (hR' : R ∈ unitLaws) (hPQ : P[id] < Q[id]) (hQR : Q[id] < R[id])
    (hR1 : R[id] < 1) (hkl : klDiv P R ≠ ∞) :
    ENNReal.ofReal x / klDiv P R ≤ gridConstant F g P Q := by
  refine le_iInf₂ fun π hπ ↦ ?_
  have hgapθ := gap_eq_sub_of_card_eq_two (ν := pairBandit P Q) (a := 0) (b := 1)
    (Fintype.card_fin 2) hPQ
  have hθ0 : gap (pairBandit P Q) 0 = Q[id] - P[id] := hgapθ 0
  have hθ1 : gap (pairBandit P Q) 1 = 0 := (hgapθ 1).trans (sub_self _)
  have hθ : ∀ b ≠ 1, 0 < gap (pairBandit P Q) b := fun b hb ↦ by
    obtain rfl : b = 0 := by omega
    exact (sub_pos.2 hPQ).trans_le (sub_le_gap (pairBandit P Q) 0 1)
  have hl : ∀ b ≠ 0, 0 < gap (pairBandit R Q) b := fun b hb ↦ by
    obtain rfl : b = 1 := by omega
    exact (sub_pos.2 hQR).trans_le (sub_le_gap (pairBandit R Q) 1 0)
  have hS : IsStructuredClass {pairBandit P Q, pairBandit R Q} := by
    refine ⟨?_, ?_⟩
    · rintro _ (rfl | rfl)
      · refine ⟨Fin.forall_fin_two.2 ⟨hP', hQ'⟩, ?_⟩
        rw [iSup_pairBandit, max_eq_right hPQ.le]
        exact hQR.trans hR1
      · refine ⟨Fin.forall_fin_two.2 ⟨hR', hQ'⟩, ?_⟩
        rw [iSup_pairBandit, max_eq_left hQR.le]
        exact hR1
    · rintro _ (rfl | rfl)
      exacts [⟨1, hθ⟩, ⟨0, hl⟩]
  have hsub : ({pairBandit P Q, pairBandit R Q} : Set (Kernel (Fin 2) ℝ)) ⊆
      productClass fun _ ↦ F :=
    Set.pair_subset (pairBandit_mem_productClass.2 ⟨hP, hQ⟩)
      (pairBandit_mem_productClass.2 ⟨hR, hQ⟩)
  have hbθ : bestArm (pairBandit P Q) = 1 := bestArm_eq_of_forall_gap_pos hθ
  have hconf : pairBandit R Q ∈ confusing {pairBandit P Q, pairBandit R Q} (pairBandit P Q) := by
    refine P012.mem_confusing_of hS (Or.inl rfl) (Or.inr rfl) (by rw [hbθ]; rfl) ?_
    rw [hbθ, bestArm_eq_of_forall_gap_pos hl]
    exact zero_ne_one
  have h := (P012.single_confusing_bound (α := Fin 2) hS g hx hg π hπ.isBatched
    ((isConsistentAtBatchEnds_of_isBigO g hπ.isBigO).mono hsub) (pairBandit P Q) (Or.inl rfl)
    hconf (b := 0) (fun h ↦ (hPQ.trans hQR).ne (by rw [show R = P from h]))
    (fun c hc ↦ by
      obtain rfl : c = 1 := by omega
      rfl) hkl).1
  have hgap : 0 < Q[id] - P[id] := sub_pos.2 hPQ
  simp only [Fin.sum_univ_two, hθ0, hθ1, zero_mul, add_zero, mul_div_assoc,
    ENNReal.ofReal_mul hgap.le] at h
  rw [mul_comm x, ENNReal.ofReal_mul hgap.le, mul_div_assoc] at h
  replace h := h.trans liminf_le_limsup
  rw [ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hgap).ne' ENNReal.ofReal_ne_top).1 h

end Lower

/-! ### The three laws -/

/-- Among `δ_0`, `δ_{1/2}` and `Q_h`, two laws with different means are separated by a one-sided
test with error `1 - h`: the worse one is a Dirac mass, whose atom is the threshold. -/
lemma threeLaws_oneSided {h : I} (hh : 1 / 2 < (h : ℝ)) (hh1 : (h : ℝ) < 1) :
    ∀ P ∈ ({Measure.dirac 0, Measure.dirac (1 / 2), Ber((1 : ℝ), 0, h)} : Set (Measure ℝ)),
      ∀ R ∈ ({Measure.dirac 0, Measure.dirac (1 / 2), Ber((1 : ℝ), 0, h)} : Set (Measure ℝ)),
        P[id] < R[id] → ∃ c : ℝ, P (Set.Ioi c) = 0 ∧
          R (Set.Iic c) ≤ ENNReal.ofReal (Real.exp (-Real.log (1 / (1 - h)))) := by
  have hq : Real.exp (-Real.log (1 / (1 - h))) = 1 - h := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log (by linarith)]
  have hB {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
      Ber((1 : ℝ), 0, h) (Set.Iic c) ≤ ENNReal.ofReal (1 - h) := by
    rw [← P005.twoPoint_eq_bernoulliMeasure h.property.1 h.property.2]
    simp [h0, h1]
  rw [hq]
  rintro P (rfl | rfl | rfl) R (rfl | rfl | rfl) hPR <;>
    try rw [integral_bernoulli] at hPR
  all_goals simp only [integral_dirac, id_eq, lt_self_iff_false] at hPR
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨0, by simp, hB le_rfl one_pos⟩
  · norm_num at hPR
  · exact ⟨1 / 2, by simp, hB (by norm_num) (by norm_num)⟩
  · linarith
  · linarith

/-- [INC-P019, Theorem `thm:between`(iii)] For the class of the three laws `δ_0`, `δ_{1/2}` and
`Q_h = (1 - h) δ_0 + h δ_1`, `1/2 < h < 1`, and every grid with limit `x ≥ 1`,
`𝔠(δ_0, δ_{1/2}) = 1 / log(1 / (1 - h))` and `𝔠_g(δ_0, δ_{1/2}) = x 𝔠(δ_0, δ_{1/2})`: the upper
bounds are those of the one-sided tests, and the lower bounds those of the alternative
`(Q_h, δ_{1/2})`. -/
theorem between_three_laws (g : Grid 2) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (nhds x)) {h : ℝ} (hh : h ∈ Set.Ioo (1 / 2) 1)
    {F : Set (Measure ℝ)} (hF : F = {Measure.dirac 0, Measure.dirac (1 / 2),
      ENNReal.ofReal (1 - h) • Measure.dirac 0 + ENNReal.ofReal h • Measure.dirac 1}) :
    sequentialConstant F (Measure.dirac 0) (Measure.dirac (1 / 2)) =
        ENNReal.ofReal (1 / Real.log (1 / (1 - h))) ∧
      gridConstant F g (Measure.dirac 0) (Measure.dirac (1 / 2)) =
        ENNReal.ofReal x * sequentialConstant F (Measure.dirac 0) (Measure.dirac (1 / 2)) := by
  obtain ⟨hh0, hh1⟩ := hh
  lift h to I using ⟨by linarith, hh1.le⟩
  rw [add_comm, P005.twoPoint_eq_bernoulliMeasure h.property.1 h.property.2] at hF
  have hone := threeLaws_oneSided hh0 hh1
  rw [← hF] at hone
  have hD : 0 < Real.log (1 / (1 - h)) :=
    Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  set D := Real.log (1 / (1 - h))
  have hP : Measure.dirac 0 ∈ F := by simp [hF]
  have hQ : Measure.dirac (1 / 2) ∈ F := by simp [hF]
  have hR : Ber((1 : ℝ), 0, h) ∈ F := by simp [hF]
  have hPQ : (Measure.dirac (0 : ℝ))[id] < (Measure.dirac (1 / 2 : ℝ))[id] := by simp
  have hQR : (Measure.dirac (1 / 2 : ℝ))[id] < Ber((1 : ℝ), 0, h)[id] := by
    rw [integral_bernoulli]
    simpa using hh0
  have hkl : klDiv (Measure.dirac 0) Ber((1 : ℝ), 0, h) = ENNReal.ofReal D := by
    rw [← bernoulliMeasure_zero (1 : ℝ) 0, LMLExplore.klDiv_bernoulliMeasure one_ne_zero]
    refine (LMLExplore.klBer_zero_left hh1).trans ?_
    rw [← Real.log_inv, ← one_div]
  have hkl' : klDiv (Measure.dirac 0) Ber((1 : ℝ), 0, h) ≠ ∞ := hkl ▸ ENNReal.ofReal_ne_top
  have hseq : sequentialConstant F (Measure.dirac 0) (Measure.dirac (1 / 2)) =
      ENNReal.ofReal (1 / D) := by
    refine le_antisymm (sequentialConstant_le_of_oneSided hD hone hP hQ hPQ) ?_
    have h1 := inv_klDiv_le_sequentialConstant hQ hR hPQ hQR hkl'
    rwa [hkl, ← ENNReal.ofReal_inv_of_pos hD, ← one_div] at h1
  refine ⟨hseq, ?_⟩
  rw [hseq, ← ENNReal.ofReal_mul (by linarith), mul_one_div]
  refine le_antisymm (gridConstant_le_of_oneSided hD hone g hx hg hP hQ hPQ) ?_
  have h1 := div_klDiv_le_gridConstant g hx hg hP hQ hR (dirac_mem_unitLaws (by simp))
    (dirac_mem_unitLaws (by norm_num)) (bernoulliMeasure_mem_unitLaws h) hPQ hQR
    (by rw [integral_bernoulli]; exact hh1) hkl'
  rwa [hkl, ← ENNReal.ofReal_div_of_pos hD] at h1

end Incognita.P019
