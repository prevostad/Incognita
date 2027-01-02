/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Optimal
public import Incognita.P019.KlucbExpFamily

/-! # P019, `cor:families`(a): IMED is an optimal box for bounded rewards

The bound of [HT15] on IMED is P004's `imed_limsup`, for the laws on `(-∞, 1]` and with the
information constant over these laws. For a law on `[0, 1]`, this constant is the one over the laws
on `[0, 1]` of mean smaller than `1`: the map `x ↦ max(x, 0)` sends a competitor on `(-∞, 1]` to a
competitor on `[0, 1]`, with a larger mean and a smaller divergence.

* `dInf_unitLaws_mean_lt_one`: the two information constants are equal.
* `isOptimalBox_of_isIMED`: IMED is an optimal box.
* `families_bounded`: the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal

namespace Incognita.P019

/-- For a law `P` on `[0, 1]` with mean smaller than `1`, the constant `𝒦_inf(P, u)` over the laws
on `[0, 1]` of mean smaller than `1` is the one of [HT15], over the laws on `(-∞, 1]`. -/
lemma dInf_unitLaws_mean_lt_one {P : Measure ℝ} (hP : P ∈ {P ∈ unitLaws | P[id] < 1}) (u : ℝ) :
    LMLExplore.Bandits.dInf {P ∈ unitLaws | P[id] < 1} P u =
      LMLExplore.Bandits.dInf semiBoundedLaws P u := by
  refine le_antisymm (LMLExplore.Bandits.le_dInf_iff.2 fun G hG hGu ↦ ?_)
    (LMLExplore.Bandits.dInf_anti fun Q hQ ↦ unitLaws_subset_semiBoundedLaws hQ.1)
  have := hP.1.1
  have := hG.1
  have hf : Measurable fun x : ℝ ↦ max x 0 := by fun_prop
  have hPf : P.map (fun x ↦ max x 0) = P := by
    conv_rhs => rw [← Measure.map_id (μ := P)]
    refine Measure.map_congr ?_
    filter_upwards [hP.1.2] with x hx
    exact max_eq_left hx.1
  have hH : G.map (fun x ↦ max x 0) ∈ unitLaws := by
    refine ⟨inferInstance, ?_⟩
    rw [ae_map_iff hf.aemeasurable (p := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    filter_upwards [hG.2.1] with x hx
    exact ⟨le_max_right _ _, max_le hx zero_le_one⟩
  have hle : klDiv P (G.map fun x ↦ max x 0) ≤ klDiv P G := by
    conv_lhs => rw [← hPf]
    exact klDiv_map_le _ _ hf
  have hu : u < (G.map fun x ↦ max x 0)[id] := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
    exact hGu.trans_le (integral_mono hG.2.2 hG.2.2.pos_part fun x ↦ le_max_left _ _)
  by_cases hH1 : G.map (fun x ↦ max x 0) = Measure.dirac 1
  · -- a law on `[0, 1]` that is absolutely continuous with respect to `δ_1` has mean `1`
    refine le_of_le_of_eq le_top (Eq.symm (top_le_iff.1 (le_of_eq_of_le ?_ hle)))
    rw [hH1, klDiv_of_not_ac]
    intro hac
    have h1 : ∀ᵐ x ∂P, x = 1 := hac.ae_le ((ae_dirac_iff (measurableSet_singleton 1)).2 rfl)
    have h2 : P[id] = 1 := by
      have h3 : (id : ℝ → ℝ) =ᵐ[P] fun _ ↦ 1 := h1
      rw [integral_congr_ae h3]
      simp
    exact hP.2.ne h2
  · have hmem : G.map (fun x ↦ max x 0) ∈ {P ∈ unitLaws | P[id] < 1} :=
      ⟨hH, P004.integral_id_lt_one_of_ne_dirac (unitLaws_subset_semiBoundedLaws hH) hH1⟩
    exact (LMLExplore.Bandits.dInf_le hmem hu).trans hle

/-- [INC-P019, Corollary `cor:families`(a)] IMED, with any rule on the ties, is an optimal box on
the laws on `[0, 1]` of mean smaller than `1`. -/
lemma isOptimalBox_of_isIMED {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsIMED box) :
    IsOptimalBox {P ∈ unitLaws | P[id] < 1} box := by
  refine isOptimalBox_of_eventually_le fun P hP Q hQ _ _ hPQ ↦ ?_
  have hPS := unitLaws_subset_semiBoundedLaws hP.1
  have hQS := unitLaws_subset_semiBoundedLaws hQ.1
  have hQ2 : Q ∈ semiBoundedMomentLaws 2 := by
    refine ⟨hQS, Integrable.of_bound (C := 1) (by fun_prop) ?_⟩
    filter_upwards [hQ.1.2] with x hx
    rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hx.1]
    exact Real.rpow_le_one hx.1 hx.2 (by norm_num)
  have hν : pairBandit P Q ∈ productClass fun _ ↦ semiBoundedLaws :=
    pairBandit_mem_productClass.2 ⟨hPS, hQS⟩
  have hν' : pairBandit Q P ∈ productClass fun _ ↦ semiBoundedLaws :=
    pairBandit_mem_productClass.2 ⟨hQS, hPS⟩
  have hs : (⨆ b, (pairBandit P Q b)[id]) = Q[id] := by
    rw [iSup_pairBandit, max_eq_right hPQ.le]
  have hs' : (⨆ b, (pairBandit Q P b)[id]) = Q[id] := by
    rw [iSup_pairBandit, max_eq_left hPQ.le]
  have hj : gap (pairBandit P Q) 1 = 0 := by rw [gap, hs, pairBandit_one, sub_self]
  have hj' : gap (pairBandit Q P) 0 = 0 := by rw [gap, hs', pairBandit_zero, sub_self]
  have hi : 0 < gap (pairBandit P Q) 0 := by rw [gap, hs, pairBandit_zero]; exact sub_pos.2 hPQ
  have hi' : 0 < gap (pairBandit Q P) 1 := by rw [gap, hs', pairBandit_one]; exact sub_pos.2 hPQ
  obtain ⟨hpos, htop, -⟩ := P004.main_constants hν (hs.trans_lt hQ.2) hj hQ2 hi
  rw [hs, pairBandit_zero] at hpos htop
  refine ⟨(LMLExplore.Bandits.dInf semiBoundedLaws P Q[id]).toReal,
    ENNReal.toReal_pos hpos.ne' htop.ne, ?_, fun c hc ↦ ⟨?_, ?_⟩⟩
  · rw [dInf_unitLaws_mean_lt_one hP, ENNReal.ofReal_toReal htop.ne]
  · refine P004.imed_limsup hν (hs.trans_lt hQ.2) hj hQ2 hi hbox ?_
    rwa [hs, pairBandit_zero, one_div]
  · refine P004.imed_limsup hν' (hs'.trans_lt hQ.2) hj' hQ2 hi' hbox ?_
    rwa [hs', pairBandit_one, one_div]

/-- [INC-P019, Corollary `cor:families`(a), with its sentence "In each case"] Let `F` be the class
of the laws on `[0, 1]` with mean smaller than `1`. All its pairs are regular, and IMED, which
exists, is an optimal box on `F`, whatever its rule on the ties. -/
theorem families_bounded :
    (∀ P ∈ {P ∈ unitLaws | P[id] < 1}, ∀ Q ∈ {P ∈ unitLaws | P[id] < 1}, P[id] < Q[id] →
      IsRegularPair {P ∈ unitLaws | P[id] < 1} P Q[id]) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIMED box) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIMED box →
      IsOptimalBox {P ∈ unitLaws | P[id] < 1} box :=
  ⟨fun _ hP _ hQ hPQ ↦ (isLawClass_mean_lt_and_isRegularPair isLawClass_unitLaws convex_unitLaws
      (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hP).2 _ hPQ hQ.2,
    families_bounded_satisfiable.2, fun _ ↦ isOptimalBox_of_isIMED⟩

end Incognita.P019
