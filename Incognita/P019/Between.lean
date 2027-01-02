/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.GridRanks
public import Incognita.P019.Equivalence
public import Incognita.P019.RegularPairs
public import Incognita.P019.SequentialConstant
public import Incognita.P019.Unlift
public import Incognita.P019.WitnessesBoxes

/-! # P019, `thm:between`(i) and (ii): the price is between `x` and `x²`

For a grid with limit `x` and a pair `(P, Q)` of laws of a class, `m(P) < m(Q)`:

* `gridConstant_le`: `𝔠_g(P, Q) ≤ x² 𝔠(P, Q)`, from the learners `Lift_0^ε` (`main_no_end`);
* `mul_sequentialConstant_le`: `x 𝔠(P, Q) ≤ 𝔠_g(P, Q)`. For `x > 1` this is the reduction `unlift`.
  For `x = 1`, a learner that is logarithmic on the grid is itself a box of the same rate
  (`limsup_div_log_le_of_ends`);
* `between_bounds`, `between_regular`: the frozen statements. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open LMLExplore.Bandits (sub_le_gap)

open scoped ENNReal Topology

namespace Incognita.P019

/-- **From the ends to all the rounds** [INC-P019, proof of Theorem `thm:between`(i), `x = 1`]: on a
grid with limit `x`, if `u` is non-decreasing, then
`limsup_T u(T) / log T ≤ x limsup_ℓ u(t_ℓ) / log t_ℓ`: a round of the batch `ℓ` is between `t_{ℓ-1}`
and `t_ℓ`, and `log t_ℓ / log t_{ℓ-1} → x`. -/
lemma limsup_div_log_le_of_ends {K : ℕ} (g : Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) {u : ℕ → ℝ} (hu : Monotone u) :
    limsup (fun T : ℕ ↦ ENNReal.ofReal (u T / Real.log T)) atTop ≤
      ENNReal.ofReal x *
        limsup (fun ℓ ↦ ENNReal.ofReal (u (g.t ℓ) / Real.log (g.t ℓ))) atTop := by
  have hb : Tendsto g.batchOf atTop atTop := by
    refine tendsto_atTop.2 fun ℓ ↦ ?_
    filter_upwards [eventually_ge_atTop (g.t ℓ)] with n hn
    exact (g.strictMono.lt_iff_lt.1 (hn.trans_lt (g.lt_t_batchOf n))).le
  have hlog : ∀ᶠ T : ℕ in atTop, 0 < Real.log T := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact Real.log_pos (by exact_mod_cast hT)
  refine le_trans (limsup_le_limsup ?_) (limsup_ofReal_div_le hb (by linarith) le_rfl
    (.of_forall fun n ↦ g.logEnd_pos (g.one_le_batchOf n)) hlog ?_)
  · filter_upwards [hlog] with T hT
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hu (g.lt_t_batchOf T).le) hT.le)
  · refine le_trans (limsup_le_limsup ?_) (ENNReal.tendsto_ofReal (hg.comp hb)).limsup_eq.le
    filter_upwards [hb.eventually_ge_atTop 2] with T hT
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Function.comp_apply, g.ratio_of_two_le hT]
    exact div_le_div_of_nonneg_left (g.logEnd_nonneg _) (g.logEnd_pos (by omega))
      (Real.log_le_log (g.t_pos (by omega)) (by exact_mod_cast g.t_batchOf_sub_one_le T))

section Pair

variable {F : Set (Measure ℝ)} {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The first arm of `(P, Q)` is sub-optimal if `m(P) < m(Q)`. -/
lemma gap_pairBandit_zero_pos (hPQ : P[id] < Q[id]) : 0 < gap (pairBandit P Q) 0 :=
  (sub_pos.2 hPQ).trans_le (sub_le_gap (pairBandit P Q) 0 1)

/-- On the instance `(P, Q)` with `m(P) < m(Q)`, the constant `C_0` is the rate at `(P, Q)`. -/
lemma boxConstant_pairBandit_le (box : Algorithm Unit (Fin 2) ℝ) (hPQ : P[id] < Q[id]) :
    boxConstant box (pairBandit P Q) 0 ≤ boxRate box P Q := by
  refine iSup₂_le fun o ho ↦ ?_
  obtain rfl : o = 1 := by
    by_contra h
    obtain rfl : o = 0 := by omega
    exact (gap_pairBandit_zero_pos hPQ).ne' ho
  exact le_rfl

/-- [INC-P019, Theorem `thm:between`(i), right inequality] On a grid with limit `x`,
`𝔠_g(P, Q) ≤ x² 𝔠(P, Q)`: for a logarithmic box `ϖ`, the learner `Lift_0^ε` is logarithmic on the
grid, with constant at most `(1 + ε) x² C_ϖ(P, Q)` at `(P, Q)`. -/
lemma gridConstant_le (hF : IsLawClass F) (g : Grid 2) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] < Q[id]) :
    gridConstant F g P Q ≤ ENNReal.ofReal (x ^ 2) * sequentialConstant F P Q := by
  have hx2 : ENNReal.ofReal (x ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  unfold sequentialConstant
  simp_rw [ENNReal.mul_iInf_of_ne hx2 ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun box hbox ↦ ?_
  have hbox' : IsLogarithmicBox F box := hbox
  have key (ε : ℝ) (hε : 0 < ε) :
      gridConstant F g P Q ≤ ENNReal.ofReal ((1 + ε) * x ^ 2) * boxRate box P Q := by
    obtain ⟨hinfo, hup⟩ :=
      main_no_end hF (α := Fin 2) (by simp) (finCongr (by simp)) hbox' le_rfl hε
    have hends : Tendsto g.t atTop atTop := g.strictMono.tendsto_atTop
    have hlog : IsLogarithmicOnGrid F g (liftZero (finCongr (by simp)) box 1 ε g) := by
      refine ⟨hinfo.isBatched g, fun ν hν _ a ha ↦ ?_⟩
      have h := (hup x hx g hg ν hν a ha).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boxConstant_lt_top hbox' hν ha))
      exact (isBigO_of_limsup_ofReal_div_lt_top
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        ((eventually_ge_atTop 2).mono fun T hT ↦ Real.log_pos (by exact_mod_cast hT))
        h).comp_tendsto hends
    refine (iInf₂_le _ hlog).trans ?_
    refine le_trans (limsup_le_limsup_of_le (f := map g.t atTop) (u := fun T : ℕ ↦ ENNReal.ofReal
      ((∫ ω, (pullCount IT.action 0 T ω : ℝ) ∂(trajMeasure (liftZero (finCongr (by simp)) box 1 ε g)
        (Environment.bandit (pairBandit P Q)))) / Real.log T)) hends) ?_
    exact (hup x hx g hg _ (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) 0
      (gap_pairBandit_zero_pos hPQ)).trans
        (mul_le_mul_right (boxConstant_pairBandit_le box hPQ) _)
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * x ^ 2) * boxRate box P Q) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (x ^ 2) * boxRate box P Q)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_)
      (.inr (boxRate_lt_top hbox' hP hQ hPQ).ne)
    have h : Continuous fun ε : ℝ ↦ (1 + ε) * x ^ 2 := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- [INC-P019, Theorem `thm:between`(i), left inequality] On a grid with limit `x`,
`x 𝔠(P, Q) ≤ 𝔠_g(P, Q)`. -/
lemma mul_sequentialConstant_le (hF : IsLawClass F) (g : Grid 2) {x : ℝ} (hx : 1 ≤ x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] < Q[id]) :
    ENNReal.ofReal x * sequentialConstant F P Q ≤ gridConstant F g P Q := by
  refine le_iInf₂ fun π hπ ↦ ?_
  have hπ' : IsLogarithmicOnGrid F g π := hπ
  rcases hx.eq_or_lt with rfl | hx1
  · -- the learner is a box
    have hbox : IsLogarithmicBox F π := isLogarithmicBox_of_isBigO fun ν _ hν a ha ↦ by
      refine isBigO_of_limsup_ofReal_div_lt_top
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
        ((eventually_ge_atTop 2).mono fun T hT ↦ Real.log_pos (by exact_mod_cast hT))
        ((limsup_div_log_le_of_ends g le_rfl hg (P011.monotone_integral_pullCount
          (by fun_prop) _ a)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_))
      obtain ⟨C, hC⟩ := (hπ'.isBigO ν hν a ha).bound
      refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_)
        (ENNReal.ofReal_lt_top (r := C))
      filter_upwards [hC, eventually_ge_atTop 1] with ℓ hℓ h1
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (g.logEnd_pos h1)).2 ?_)
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at hℓ
    rw [ENNReal.ofReal_one, one_mul]
    refine (iInf₂_le π hbox).trans ((limsup_div_log_le_of_ends g le_rfl hg
      (P011.monotone_integral_pullCount (by fun_prop) _ 0)).trans_eq ?_)
    rw [ENNReal.ofReal_one, one_mul]
  · -- the reduction
    obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.1 (P012.Grid.eventually_two_mul_t_le g hx1 hg)
    obtain ⟨n₀, hn₀, hlong⟩ := exists_unliftBox_phase_long g (max 1 ℓ₁)
    obtain ⟨h1, h2⟩ := unlift hF hx1 hg hπ' (le_max_left 1 ℓ₁)
      (fun ℓ hℓ ↦ by linarith [hℓ₁ (ℓ + 1) (((le_max_right _ _).trans hℓ).trans ℓ.le_succ)])
      hn₀ hlong
    refine (mul_le_mul_right ((iInf₂_le _ h1).trans (h2 P hP Q hQ hPQ)) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_one_div_cancel (by linarith),
      ENNReal.ofReal_one, one_mul]

end Pair

/-- [INC-P019, Theorem `thm:between`(i)] Let `F` be a class, `g` a grid with limit `x ∈ [1, ∞)` and
`P, Q ∈ F` with `m(P) < m(Q)`. Then `x 𝔠(P, Q) ≤ 𝔠_g(P, Q) ≤ x² 𝔠(P, Q)`. -/
theorem between_bounds {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x))
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    ENNReal.ofReal x * sequentialConstant F P Q ≤ gridConstant F g P Q ∧
      gridConstant F g P Q ≤ ENNReal.ofReal (x ^ 2) * sequentialConstant F P Q :=
  ⟨mul_sequentialConstant_le hF g hx hg hP hQ hPQ, gridConstant_le hF g hx hg hP hQ hPQ⟩

/-- [INC-P019, Theorem `thm:between`(ii)] Let `F` be a class, `g` a grid with limit `x ∈ [1, ∞)` and
`P, Q ∈ F` with `m(P) < m(Q)`. If `(P, m(Q))` is regular in `F`, or if `F` is convex, then
`𝔠_g(P, Q) = x² 𝔠(P, Q)`. -/
theorem between_regular {F : Set (Measure ℝ)} (hF : IsLawClass F)
    (g : Grid 2) {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (nhds x))
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id])
    (h : IsRegularPair F P Q[id] ∨ Convex ℝ≥0∞ F) :
    gridConstant F g P Q = ENNReal.ofReal (x ^ 2) * sequentialConstant F P Q := by
  obtain ⟨hlow, hup⟩ := between_bounds hF g hx hg hP hQ hPQ
  refine le_antisymm hup ?_
  by_cases hbox : ∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box
  swap
  · rw [sequentialConstant_eq_top (not_exists.1 hbox),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne'] at hlow
    exact le_top.trans hlow
  rw [(sequential_constant hF hP hQ hPQ).2 hbox]
  rcases eq_or_ne (LMLExplore.Bandits.dInf F P Q[id]) ∞ with htop | htop
  · rw [htop, ENNReal.inv_top, mul_zero]
    exact zero_le
  have hreg : IsRegularPair F P Q[id] := h.elim id fun hc ↦ regular_convex hF hP hPQ hc htop
  have hsup : (⨆ b, (pairBandit P Q b)[id]) = Q[id] := by
    rw [iSup_pairBandit, max_eq_right hPQ.le]
  have hmem : pairBandit P Q ∈ productClass fun _ : Fin 2 ↦ F :=
    pairBandit_mem_productClass.2 ⟨hP, hQ⟩
  refine le_iInf₂ fun π hπ ↦ ?_
  have hπ' : IsLogarithmicOnGrid F g π := hπ
  have h1 := le_liminf_div_log_t (α := Fin 2) hF (by simp) hg hπ'.isBatched
    (isConsistentAtBatchEnds_of_isBigO g hπ'.isBigO) hmem (gap_pairBandit_zero_pos hPQ)
    (by rw [hsup]; exact hreg) (hπ'.isBigO _ hmem 0 (gap_pairBandit_zero_pos hPQ))
  rw [hsup] at h1
  exact h1.trans liminf_le_limsup

end Incognita.P019
