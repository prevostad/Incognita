/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures
public import Incognita.P019.DuelParams
public import Incognita.P019.ExactFragile

/-! # P019, `lem:boxlower` and `lem:gain`(i): the guard does not disturb the right rejections

* `box_lower` [INC-P019, Lemma `lem:boxlower`]: a logarithmic box pays at least
  `log T / 𝒦_F(P, m(Q))` pulls of the worse arm (Lai–Robbins).
* `gain_size` [INC-P019, Lemma `lem:gain`(i)]: so a right rejection uses at least about
  `i_k / 𝒦_F(ν_c, m⋆)` samples (`eventually_mul_beta_le_expectedCost`), which are enough for the
  guard to consent: the size of the test is the cost of its duels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-- [INC-P019, Lemma `lem:boxlower`] The lower bound for a logarithmic box. See
`Incognita.Statements.P019.box_lower`. -/
theorem box_lower {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    (LMLExplore.Bandits.dInf F P Q[id])⁻¹ ≤
      liminf (fun T : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 T ω : ℝ)
        ∂(trajMeasure box (Environment.bandit (pairBandit P Q)))) / Real.log T)) atTop ∧
    0 < LMLExplore.Bandits.dInf F P Q[id] := by
  refine ⟨ENNReal.inv_le_iff_inv_le.1 (LMLExplore.Bandits.le_dInf_iff.2 fun R hR hQR ↦ ?_),
    pos_iff_ne_zero.2 (dInf_ne_zero_of_box hF hbox hP hQ hPQ)⟩
  have := hF.isProbabilityMeasure R hR
  by_cases hkl : klDiv P R = ∞
  · rw [hkl]
    exact le_top
  · exact ENNReal.inv_le_iff_inv_le.1 (inv_klDiv_le_liminf_of_box hbox hQ hR hPQ hQR hkl)

/-- [INC-P019, proof of Lemma `lem:gain`, Step 1] The mean cost of a duel between a worse arm `c`
and a better arm `o` is at least `L β_j`, for every `L < 1 / 𝒦_F(ν_c, m(ν_o))` and `j` large. -/
lemma eventually_mul_beta_le_expectedCost {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [MeasurableSpace α] {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν] {c o : α} (hc : ν c ∈ F)
    (ho : ν o ∈ F) (hco : (ν c)[id] < (ν o)[id]) {L : ℝ} (hL : 0 < L)
    (hLK : ENNReal.ofReal L < (LMLExplore.Bandits.dInf F (ν c) (ν o)[id])⁻¹) :
    ∀ᶠ j : ℕ in atTop, L * Lift.beta β₀ j ≤ Lift.expectedCost box β₀ ν j c o := by
  have hexp (j : ℕ) : Real.exp (Lift.beta β₀ j) ≤ Lift.duelLength β₀ j := Nat.le_ceil _
  have hT : Tendsto (Lift.duelLength β₀) atTop atTop := tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono hexp (Real.tendsto_exp_atTop.comp (tendsto_beta β₀)))
  have h1 := eventually_lt_of_lt_liminf
    (hLK.trans_le (box_lower hF hbox hc ho hco).1) (by isBoundedDefault)
  filter_upwards [hT.eventually h1] with j hj
  have hb := one_le_beta hβ₀ j
  have hlog : Lift.beta β₀ j ≤ Real.log (Lift.duelLength β₀ j) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hexp j))).2 (hexp j)
  have h2 := (lt_div_iff₀ (by linarith)).1 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL.le).1 hj)
  exact (mul_le_mul_of_nonneg_left hlog hL.le).trans h2.le

/-- [INC-P019, Definition `def:schedule`] The levels of the tests of an admissible schedule tend to
infinity, by (S3). -/
lemma tendsto_testLevel {K : ℕ} {g : Grid K} {D : LiftSchedule} (hD : D.IsSchedule g) {β₀ : ℝ}
    (hadm : D.IsAdmissible K β₀) : Tendsto D.testLevel atTop atTop := by
  refine tendsto_natCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos))
  filter_upwards [hadm.2 1 one_pos, eventually_ge_atTop 1] with k h1 hk
  have h2 : Real.log k ≤ Real.log (D.stop (k + 2)) := by
    refine Real.log_le_log (by exact_mod_cast hk) ?_
    exact_mod_cast (show k ≤ k + 2 by omega).trans (hD.lt_stop (by omega)).le
  have h3 := (hD.conf_mem k hk).2
  have h4 : (0 : ℝ) ≤ D.testLevel k := Nat.cast_nonneg _
  simp only [Function.comp_apply]
  nlinarith

/-- [INC-P019, proof of Lemma `lem:gain`, Step 2] The constant of the guard is large enough: for
some `L < 1 / 𝒦` and `δ > 0`, `φ_k + δ ≤ b L` for `k` large. -/
private lemma exists_guard_margin {κ : ℝ≥0∞} (hκ0 : κ ≠ 0) (hκ : κ ≠ ∞) {b : ℝ} (hb : 0 < b)
    {φ : ℕ → ℝ} (h : Tendsto φ atTop (𝓝 0) ∨ κ < ENNReal.ofReal b ∧ ∀ᶠ k in atTop, φ k ≤ 1) :
    ∃ L δ : ℝ, 0 < L ∧ ENNReal.ofReal L < κ⁻¹ ∧ 0 < δ ∧ ∀ᶠ k in atTop, φ k + δ ≤ b * L := by
  have hk : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκ
  have hiff {L : ℝ} (hL : 0 < L) (h : L < κ.toReal⁻¹) : ENNReal.ofReal L < κ⁻¹ := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal hL.le (ENNReal.inv_ne_top.2 hκ0), ENNReal.toReal_inv]
  rcases h with h | ⟨h1, h2⟩
  · have hL : 0 < κ.toReal⁻¹ / 2 := by positivity
    refine ⟨κ.toReal⁻¹ / 2, b * (κ.toReal⁻¹ / 2) / 2, hL, hiff hL (by linarith), by positivity, ?_⟩
    filter_upwards [h.eventually_le_const (show 0 < b * (κ.toReal⁻¹ / 2) / 2 by positivity)]
      with k hk
    linarith
  · have h3 : b⁻¹ < κ.toReal⁻¹ :=
      inv_strictAnti₀ hk ((ENNReal.lt_ofReal_iff_toReal_lt hκ).1 h1)
    obtain ⟨L, hL1, hL2⟩ := exists_between h3
    have hL : 0 < L := (inv_pos.2 hb).trans hL1
    have h4 : 1 < b * L := by
      rwa [inv_lt_iff_one_lt_mul₀' hb] at hL1
    exact ⟨L, b * L - 1, hL, hiff hL hL2, by linarith, h2.mono fun k hk ↦ by linarith⟩

/-- [INC-P019, Lemma `lem:gain`(i)] The guard does not disturb the right rejections. See
`Incognita.Statements.P019.gain_size`. The hypothesis `K ≥ 2` and the measurability of the
singletons are not used. -/
@[nolint unusedArguments]
theorem gain_size {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) (Ψ : TwoSampleStatistic)
    (hΨ : (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) (b : α → α → ℝ)
    (hb : ∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
      (IsStrongGuard F Ψ →
        LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) :
    ∀ᶠ k : ℕ in atTop, ∀ p : Lift.Seed α × (α → ℕ → ℝ),
      p ∉ Lift.guardFailure box β₀ Ψ ν b (D.testLevel k) →
        ∀ c o, 0 < gap ν c → gap ν o = 0 →
          Lift.testSize box β₀ Ψ p.1 p.2 (D.testLevel k) (D.conf k) c o =
            Lift.testCost box β₀ p.1 p.2 (D.testLevel k) c o := by
  have hlev := tendsto_testLevel hD hadm
  -- the samples of a right rejection are enough for the guard
  have key (c o : α) : ∀ᶠ k : ℕ in atTop, 0 < gap ν c → gap ν o = 0 →
      0 < Lift.numDuels β₀ (D.testLevel k) *
        (Lift.expectedCost box β₀ ν (D.testLevel k) c o - 1) ∧
      D.conf k * D.testLevel k ≤ b c o * (Lift.numDuels β₀ (D.testLevel k) *
        (Lift.expectedCost box β₀ ν (D.testLevel k) c o - 1)) := by
    by_cases hco : 0 < gap ν c ∧ gap ν o = 0
    swap
    · exact Eventually.of_forall fun k h1 h2 ↦ absurd ⟨h1, h2⟩ hco
    obtain ⟨hc, ho⟩ := hco
    obtain ⟨⟨hb0, -⟩, hbs⟩ := hb c o hc ho
    have hmo : ⨆ i, (ν i)[id] = (ν o)[id] := sub_eq_zero.1 ho
    have hlt : (ν c)[id] < (ν o)[id] := hmo ▸ sub_pos.1 hc
    rw [hmo] at hbs
    have hguard : IsGuard F Ψ := hΨ.elim And.left IsStrongGuard.toIsGuard
    obtain ⟨L, δ, hL, hLK, hδ, hφ⟩ := exists_guard_margin
      (dInf_ne_zero_of_box hF hbox (hν c) (hν o) hlt)
      (hguard.dInf_ne_top _ (hν c) _ (hν o) hlt) hb0
      (hΨ.imp And.right fun h ↦ ⟨hbs h, (eventually_ge_atTop 1).mono fun k hk ↦
        (hD.conf_mem k hk).2⟩)
    filter_upwards [hφ, hlev.eventually (eventually_mul_beta_le_expectedCost hF hbox hβ₀ ν (hν c)
        (hν o) hlt hL hLK), hlev.eventually ((tendsto_beta β₀).eventually_gt_atTop L⁻¹),
      hlev.eventually ((tendsto_beta β₀).eventually_ge_atTop (b c o / δ)),
      hlev.eventually_ge_atTop 1] with k h1 h2 h3 h4 h5 _ _
    set j := D.testLevel k
    have hβ := one_le_beta hβ₀ j
    have hj : (1 : ℝ) ≤ j := by exact_mod_cast h5
    have h6 : (j : ℝ) ≤ Lift.numDuels β₀ j * Lift.beta β₀ j :=
      (le_numDuels_mul_beta hβ₀ j).trans' (le_mul_of_one_le_left (by positivity)
        (by linarith [(eta_mem hβ₀ j).1]))
    have h7 : 0 < L * Lift.beta β₀ j - 1 := by
      rw [inv_lt_iff_one_lt_mul₀' hL] at h3
      linarith
    rw [div_le_iff₀ hδ] at h4
    -- `m_j (ξ_j - 1) ≥ j (L - 1 / β_j)`
    have h8 : j * (L * Lift.beta β₀ j - 1) ≤ Lift.numDuels β₀ j *
        (Lift.expectedCost box β₀ ν j c o - 1) * Lift.beta β₀ j := by
      calc j * (L * Lift.beta β₀ j - 1)
        _ ≤ Lift.numDuels β₀ j * Lift.beta β₀ j * (L * Lift.beta β₀ j - 1) := by gcongr
        _ ≤ Lift.numDuels β₀ j * Lift.beta β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) := by
          gcongr
        _ = _ := by ring
    constructor
    · exact pos_of_mul_pos_left ((by positivity : 0 < j * (L * Lift.beta β₀ j - 1)).trans_le h8)
        (by linarith)
    · refine le_of_mul_le_mul_right ?_ (show 0 < Lift.beta β₀ j by linarith)
      calc D.conf k * j * Lift.beta β₀ j
        _ ≤ (b c o * L - δ) * j * Lift.beta β₀ j := by gcongr; linarith
        _ = j * (b c o * (L * Lift.beta β₀ j) - Lift.beta β₀ j * δ) := by ring
        _ ≤ j * (b c o * (L * Lift.beta β₀ j) - b c o) := by gcongr
        _ = b c o * (j * (L * Lift.beta β₀ j - 1)) := by ring
        _ ≤ b c o * (Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) *
              Lift.beta β₀ j) := by gcongr
        _ = _ := by ring
  filter_upwards [eventually_all.2 fun c ↦ eventually_all.2 (key c)] with k hk p hp c o hc ho
  obtain ⟨h1, h2⟩ := hk c o hc ho
  set j := D.testLevel k
  set n := Lift.testCost box β₀ p.1 p.2 j c o with hn
  have hnot : ¬ ((n : ℝ) < Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j c o - 1) ∨
      n ≠ 0 ∧ (Ψ n (Lift.maxSamples β₀ j) (fun i ↦ p.2 c i) (fun i ↦ p.2 o i) : ℝ) <
        b c o * n) := fun h ↦ hp ⟨c, o, hc, ho, h⟩
  simp only [not_or, not_and, not_lt] at hnot
  have hn0 : 0 < n := by exact_mod_cast h1.trans_le hnot.1
  refine le_antisymm (Lift.testSize_le_iff box β₀ Ψ p.1 p.2 |>.2 ?_) ?_
  · split_ifs
    · exact le_rfl
    · refine ⟨n, le_rfl, max_le hn0 le_rfl, h2.trans (le_trans ?_ (hnot.2 hn0.ne'))⟩
      exact mul_le_mul_of_nonneg_left hnot.1 (hb c o hc ho).1.1.le
  · unfold Lift.testSize
    split_ifs
    · exact le_rfl
    · refine le_sInf ?_
      rintro _ ⟨m, hm, rfl⟩
      exact Nat.cast_le.2 ((le_max_right _ _).trans hm.1)

end Incognita.P019
