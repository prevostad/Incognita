/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.UpperBoundAssembly
public import Incognita.P014.PreparePath
public import Incognita.P014.PrepareSharing
public import Incognita.P014.SubGridPlan

/-! # P014, `thm:allgrids`(ii): one learner for any batch lengths

The learner is `Prepare` on the sub-grid, with `ψ_k = log t̃_{k+2}` and the full speed.

* `exists_pullCount_prepare_two_le`: the counts at the ends of a grid without hurried end, Step 3.
* `tendsto_measure_inaccurate`: the played arm is optimal and all the empirical means are accurate,
  with probability tending to 1, Step 5.
* `Prepare.sum_gap_mul_pullCount_le_of_mem`: Step 4 on a run. The minimum of the benchmark, slightly
  increased, is admissible in the program of `lem:sharing`.
* `eventually_sum_gap_mul_integral_pullCount_le`: the bound `Γ_ℓ(ϑ) + o(log t_ℓ)`, Step 6.
* `allgrids_upper`: Theorem `thm:allgrids`(ii), the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

section Learner

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 3] For `ψ_k = log t_{k+2}` no end is
hurried, and `prepare_count_le` bounds all the counts at `t_k` by `ψ_k / 𝒦_c + W_k`, with one
remainder `W_k` of expectation `o(ψ_k)`. -/
lemma exists_pullCount_prepare_two_le (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} {γ : ℕ → ℝ} (hplan : IsPlan (fun k ↦ Real.log (g.t (k + 2))) γ)
    (hfit : g.PlanFits (fun k ↦ Real.log (g.t (k + 2))) γ 1)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) :
    ∃ W : ℕ → (ℕ → Round Unit α ℝ) → ℝ,
      (∀ k, Integrable (W k) (trajMeasure (prepare e g (fun k ↦ Real.log (g.t (k + 2))) γ)
        (Environment.bandit ν))) ∧ (∀ k ω, 0 ≤ W k ω) ∧
      (fun k ↦ ∫ ω, W k ω ∂(trajMeasure (prepare e g (fun k ↦ Real.log (g.t (k + 2))) γ)
        (Environment.bandit ν))) =o[atTop] (fun k ↦ Real.log (g.t (k + 2))) ∧
      ∀ᵐ ω ∂(trajMeasure (prepare e g (fun k ↦ Real.log (g.t (k + 2))) γ)
        (Environment.bandit ν)), ∀ c, 0 < gap ν c → ∀ k, 1 ≤ k →
          (pullCount IT.action c (g.t k) ω : ℝ) ≤ Real.log (g.t (k + 2)) /
            (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal + W k ω := by
  set Q := trajMeasure (prepare e g (fun k ↦ Real.log (g.t (k + 2))) γ) (Environment.bandit ν)
  have h (c : α) : ∃ W : ℕ → (ℕ → Round Unit α ℝ) → ℝ, (∀ k, Integrable (W k) Q) ∧
      (∀ k ω, 0 ≤ W k ω) ∧
      (fun k ↦ ∫ ω, W k ω ∂Q) =o[atTop] (fun k ↦ Real.log (g.t (k + 2))) ∧
      (0 < gap ν c → ∀ᵐ ω ∂Q, ∀ k, 1 ≤ k →
        (pullCount IT.action c (g.t k) ω : ℝ) ≤ Real.log (g.t (k + 2)) /
          (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal + W k ω) := by
    by_cases hc : 0 < gap ν c
    · obtain ⟨W, h1, h2, h3, h4⟩ := prepare_count_le hK g hplan le_rfl hfit rfl ν hν hc e
        (prepare e g _ γ) (isBatched_prepare e g _ γ) (ae_follows_prepare e g _ γ ν)
      refine ⟨W, h1, h2, h3, fun _ ↦ h4.mono fun ω h5 k hk ↦ (h5 k hk).trans_eq ?_⟩
      rw [max_eq_left]
      rw [show {j | 1 < j ∧ j ≤ k ∧ g.IsHurried (fun k ↦ Real.log (g.t (k + 2))) (j - 1)} = ∅ from
        Set.eq_empty_of_forall_notMem fun j hj ↦ g.not_isHurried_two _ hj.2.2,
        Set.image_empty, Real.sSup_empty]
      exact div_nonneg (g.logEnd_nonneg (k + 2)) ENNReal.toReal_nonneg
    · exact ⟨fun _ _ ↦ 0, fun _ ↦ integrable_zero _ _ _, fun _ _ ↦ le_rfl, by simp,
        fun h ↦ absurd h hc⟩
  choose W h1 h2 h3 h4 using h
  refine ⟨fun k ω ↦ ∑ c, W c k ω, fun k ↦ integrable_finsetSum _ fun c _ ↦ h1 c k,
    fun k ω ↦ Finset.sum_nonneg fun c _ ↦ h2 c k ω, ?_, ?_⟩
  · simp_rw [integral_finsetSum _ fun c _ ↦ h1 c _]
    exact Asymptotics.IsLittleO.fun_sum fun c _ ↦ h3 c
  · have h5 (c : α) : ∀ᵐ ω ∂Q, 0 < gap ν c → ∀ k, 1 ≤ k →
        (pullCount IT.action c (g.t k) ω : ℝ) ≤ Real.log (g.t (k + 2)) /
          (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal + W c k ω := by
      by_cases hc : 0 < gap ν c
      exacts [(h4 c hc).mono fun _ h _ ↦ h, ae_of_all _ fun _ h ↦ absurd h hc]
    filter_upwards [ae_all_iff.2 h5] with ω h6 c hc k hk
    exact (h6 c hc k hk).trans (add_le_add_right
      (Finset.single_le_sum (f := fun c ↦ W c k ω) (fun c _ ↦ h2 c k ω) (Finset.mem_univ c)) _)

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 5] The probability that the played arm at
`t_k` is sub-optimal, or that an empirical mean at `t_k` is at distance more than `δ` from the mean,
tends to `0`. -/
lemma tendsto_measure_inaccurate (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {g : Grid (Fintype.card α)} {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k ↦ (trajMeasure (prepare e g ψ γ) (Environment.bandit ν)).real
      {ω | 0 < gap ν ((Prepare.gridInput g ψ γ 1).played e k (IT.hist (g.t k) ω)) ∨
        ∃ c, δ < |HY.pseudoMean 0 (IT.hist (g.t k) ω) (g.t k) c - ∫ y, id y ∂(ν c)|})
      atTop (𝓝 0) := by
  obtain ⟨C₁, -, hlead⟩ := prepare_leader_rare hK g hplan le_rfl hfit rfl ν hν hsub
  obtain ⟨C₂, c₂, -, hc₂, hcount⟩ := prepare_min_count hK g hplan le_rfl hfit rfl ν hν hsub
  replace hlead := hlead e _ (isBatched_prepare e g ψ γ) (ae_follows_prepare e g ψ γ ν)
  replace hcount := hcount e _ (isBatched_prepare e g ψ γ) (ae_follows_prepare e g ψ γ ν)
  have hΔ := (TwoAhead.minGap_pos_le_one hν hsub).1
  have hms0 : 0 ≤ ⨆ b, ∫ y, id y ∂(ν b) :=
    (integral_id_mem_Icc_of_mem_unitLaws (hν.1 (Classical.arbitrary α))).1.trans
      (le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove _)
  have hκ := TwoAhead.kappaBar_pos hms0 hν.2
  set κ := TwoAhead.kappaBar (⨆ b, ∫ y, id y ∂(ν b))
  set Q := trajMeasure (prepare e g ψ γ) (Environment.bandit ν)
  have hψ : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 1] with k hk using hfit.log_le_horizon k hk
  have hexp {c : ℝ} (hc : 0 < c) : Tendsto (fun x : ℝ ↦ Real.exp (-(c * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  -- the three causes
  have h1 : Tendsto (fun k ↦ C₁ * (g.t (k + 1) : ℝ) ^ (-(1 + minGap ν / 3))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 1 + minGap ν / 3 by linarith)).comp
      (tendsto_natCast_atTop_atTop.comp
        (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul C₁
  have h2 : Tendsto (fun k ↦ C₂ * Real.exp (-(c₂ * ψ (k - 1)))) atTop (𝓝 0) := by
    simpa using ((hexp hc₂).comp (hψ.comp (tendsto_sub_atTop_nat 1))).const_mul C₂
  set q := 1 - Real.exp (-(2 * δ ^ 2))
  have hq : 0 < q := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 (by positivity)))
  have h3 : Tendsto (fun k ↦ Fintype.card α * (2 / q) * Real.exp (-(2 * δ ^ 2 * (ψ k / κ))))
      atTop (𝓝 0) := by
    simpa using ((hexp (show 0 < 2 * δ ^ 2 by positivity)).comp
      (hψ.atTop_div_const hκ)).const_mul (Fintype.card α * (2 / q))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (h1.add h2).add h3)
  filter_upwards [eventually_ge_atTop 2] with k hk
  have h4 := measure_exists_mem_le_pullCount_abs_sub_gt_le (alg := prepare e g ψ γ) hν Set.univ
    (div_pos (hplan.horizon_pos k (by omega)) hκ) hδ
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h4
  have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h4
  refine (measureReal_mono (s₂ := ({ω | 0 < gap ν ((Prepare.gridInput g ψ γ 1).played e k
    (IT.hist (g.t k) ω))} ∪ {ω | ∃ c, ∃ j, k ≤ j ∧
      (pullCount IT.action c (g.t j) ω : ℝ) < ψ j / κ}) ∪
    {ω | ∃ c, ∃ s ∈ Set.univ, ψ k / κ ≤ pullCount IT.action c s ω ∧
      δ < |HY.pseudoMean 0 (IT.hist s ω) s c - ∫ y, id y ∂(ν c)|}) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (hlead k (by omega)).1 (hcount k (by omega)))) (h5.trans_eq (by ring))))
  rintro ω (h6 | ⟨c, h6⟩)
  · exact Or.inl (Or.inl h6)
  · rcases lt_or_ge (pullCount IT.action c (g.t k) ω : ℝ) (ψ k / κ) with h7 | h7
    · exact Or.inl (Or.inr ⟨c, k, le_rfl, h7⟩)
    · exact Or.inr ⟨c, g.t k, Set.mem_univ _, h7, h6⟩

end Learner

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 4] On a run where the played arm is optimal
and the means are accurate, the regret at `t` is at most the value of any vector `κ` that is
admissible for the counts at the two ends of the batch, up to the accuracy. -/
lemma Prepare.sum_gap_mul_pullCount_le_of_mem {K : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] {P : Prepare.Input} {e : Fin K ≃ α}
    {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ} {ν : Kernel α ℝ}
    (hω : P.Follows e ω) (hℓ : P.k₀ ≤ ℓ) {t : ℕ} (ht : P.t ℓ ≤ t) (ht' : t < P.t (ℓ + 1)) {η : ℝ}
    (hη : ∀ c, |HY.pseudoMean 0 (IT.hist (P.t ℓ) ω) (P.t ℓ) c - ∫ y, id y ∂(ν c)| ≤ η)
    (hd : gap ν (P.played e ℓ (IT.hist (P.t ℓ) ω)) = 0) (hη' : η < minGap ν / 2) {κ : α → ℝ}
    (hκ : κ ∈ sharingSet (Finset.univ.filter fun c ↦ 0 < gap ν c)
      (fun c ↦ (pullCount IT.action c (P.t ℓ) ω : ℝ))
      (fun (_ : Unit) c ↦ (pullCount IT.action c (P.t (ℓ + 1)) ω : ℝ))
      (fun _ ↦ (P.t (ℓ + 1) : ℝ) - t)) :
    ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c * (pullCount IT.action c t ω : ℝ) ≤
      ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c), gap ν c * κ c +
        η * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          (pullCount IT.action c (P.t (ℓ + 1)) ω : ℝ) :=
  (sum_gap_mul_pullCount_le hω hℓ ht ht' hη hd hη').trans (add_le_add_left
    ((isLeast_sharingValue (fun _ hc ↦ (Finset.mem_filter.1 hc).2) (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨κ, hκ⟩).2 ⟨κ, hκ, rfl⟩) _)

section Upper

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Steps 4 to 6] The regret at `t_ℓ` of `Prepare`
on the sub-grid is at most `Γ_ℓ(ϑ) + o(log t_ℓ)`. -/
lemma eventually_sum_gap_mul_integral_pullCount_le (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {g : Grid (Fintype.card α)}
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {θ : ℕ → ℝ} (hθ : g.IsWindow θ)
    (hθt : Tendsto θ atTop atTop) {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ ℓ in atTop, ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
      gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure (prepare e (g.subGrid θ)
        (fun k ↦ Real.log ((g.subGrid θ).t (k + 2))) (g.subGrid θ).fullSpeed)
          (Environment.bandit ν)) ≤ benchmark g ν θ ℓ + ε₀ * Real.log (g.t ℓ) := by
  obtain ⟨X, hX1, hX⟩ := exists_logEnd_subGrid_succ_le hratio hθ hθt
  have hfit := planFits_subGrid hratio hθ hθt
  have hreach {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :=
    eventually_logEnd_subGrid_le_windowLevel hratio hθ hθt hε hε1
  obtain ⟨-, hbench, -, -⟩ := benchmark_properties hK g hratio ν hν hsub hθ
  set s := g.subGrid θ with hs
  set ψ : ℕ → ℝ := fun k ↦ Real.log (s.t (k + 2))
  have hplan : IsPlan ψ s.fullSpeed := s.isPlan_two
  obtain ⟨W, hW, hW0, hWo, hcount⟩ := exists_pullCount_prepare_two_le hK e hplan hfit hν
  have hfol := ae_follows_prepare e s ψ s.fullSpeed ν
  have hbad {δ : ℝ} (hδ : 0 < δ) := tendsto_measure_inaccurate hK e hplan hfit hν hsub hδ
  have hΔ := (TwoAhead.minGap_pos_le_one hν hsub).1
  set Q := trajMeasure (prepare e s ψ s.fullSpeed) (Environment.bandit ν)
  set S := Finset.univ.filter fun c ↦ 0 < gap ν c
  have hS {c : α} (hc : c ∈ S) : 0 < gap ν c := (Finset.mem_filter.1 hc).2
  set d : α → ℝ := fun c ↦ (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hd : ∀ c ∈ S, 0 < d c := fun c hc ↦ P000.toReal_dInf_pos hν (hS hc)
  -- the constants
  set A := ∑ c ∈ S, gap ν c / d c
  set A' := ∑ c ∈ S, 1 / d c
  set B := ∑ c ∈ S, gap ν c
  set n : ℝ := (S.card : ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun c hc ↦ (div_pos (hS hc) (hd c hc)).le
  have hA' : 0 ≤ A' := Finset.sum_nonneg fun c hc ↦ (one_div_pos.2 (hd c hc)).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun c hc ↦ (hS hc).le
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set M := (2 * A + A' + 2 * (B + n) + 1) * X ^ 3
  have hM : 0 < M := by positivity
  set ε := min (min (ε₀ / M) (1 / 2)) (minGap ν / 4)
  have hε : 0 < ε := lt_min (lt_min (div_pos hε₀ hM) (by norm_num)) (by linarith)
  have hε1 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεM : ε * M ≤ ε₀ := (le_div_iff₀ hM).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hεΔ : ε < minGap ν / 2 := (min_le_right _ _).trans_lt (by linarith)
  -- the statement for `k` large
  have hk : ∀ᶠ k in atTop, ∀ ℓ, g.keptRank θ k ≤ ℓ → ℓ < g.keptRank θ (k + 1) →
      ∑ c ∈ S, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂Q ≤
        benchmark g ν θ ℓ + ε₀ * Real.log (g.t ℓ) := by
    filter_upwards [hreach hε (by linarith), (tendsto_add_atTop_nat 1).eventually
        (hreach hε (by linarith)), hWo.def hε, (tendsto_add_atTop_nat 1).eventually (hWo.def hε),
      (hbad hε).eventually_le_const hε, hX, (tendsto_add_atTop_nat 1).eventually hX,
      (tendsto_add_atTop_nat 2).eventually hX, eventually_ge_atTop 1]
      with k r1 r2 w1 w2 b1 x1 x2 x3 hk1 ℓ hℓ hℓ'
    have hℓ1 : 1 ≤ ℓ := by have := (g.keptRank_strictMono θ).le_apply (x := k); omega
    set L := Real.log (s.t (k + 3))
    set j := g.keptRank θ (k + 1)
    have hL : 0 ≤ L := s.logEnd_nonneg (k + 3)
    have hL2 : Real.log (s.t (k + 2)) ≤ L := s.logEnd_monotone (Nat.le_succ _)
    have hL20 : 0 ≤ Real.log (s.t (k + 2)) := s.logEnd_nonneg (k + 2)
    have hL3 : L ≤ X ^ 3 * Real.log (g.t ℓ) := by
      have h1 : s.logEnd k ≤ Real.log (g.t ℓ) := g.logEnd_monotone hℓ
      calc L ≤ X * (X * (X * Real.log (g.t ℓ))) := x3.trans (mul_le_mul_of_nonneg_left
            (x2.trans (mul_le_mul_of_nonneg_left (x1.trans (mul_le_mul_of_nonneg_left h1
              (by linarith))) (by linarith))) (by linarith))
        _ = _ := by ring
    obtain ⟨⟨⟨κ, ⟨hκ0, hκ⟩, hval⟩, -⟩, -⟩ := hbench ℓ hℓ1
    -- the constraints of ranks `ℓ` and `j`
    have c1 (c : α) (hc : c ∈ S) : Real.log (s.t (k + 2)) / d c ≤ κ c + ε * L / d c := by
      have h1 := (Finset.single_le_sum (f := fun a ↦ max (g.windowLevel θ ℓ / d a - κ a) 0)
        (fun _ _ ↦ le_max_right _ _) hc).trans (hκ ⟨ℓ, Set.self_mem_Ici⟩)
      have h2 : g.windowLevel θ ℓ / d c ≤ κ c := by
        have := (le_max_left _ _).trans h1
        linarith
      refine le_trans ?_ (add_le_add_left h2 _)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (hd c hc).le
      have h3 : (1 - ε) * Real.log (s.t (k + 2)) ≤ g.windowLevel θ ℓ := r1 ℓ hℓ hℓ'
      have h4 := mul_le_mul_of_nonneg_left hL2 hε.le
      linarith
    have c2 : ∑ c ∈ S, max (L / d c - (κ c + ε * L / d c)) 0 ≤ (s.t (k + 1) : ℝ) - g.t ℓ := by
      refine (Finset.sum_le_sum fun c hc ↦ max_le_max ?_ le_rfl).trans (hκ ⟨j, hℓ'.le⟩)
      have h3 : (1 - ε) * L ≤ g.windowLevel θ j :=
        r2 j le_rfl (g.keptRank_strictMono θ (Nat.lt_succ_self _))
      have h4 : (1 - ε) * L / d c ≤ g.windowLevel θ j / d c :=
        div_le_div_of_nonneg_right h3 (hd c hc).le
      have h5 : L / d c - (κ c + ε * L / d c) = (1 - ε) * L / d c - κ c := by ring
      rw [h5]
      exact sub_le_sub_right h4 _
    -- the bound along a run
    set V : (ℕ → Round Unit α ℝ) → ℝ := fun ω ↦ W k ω + W (k + 1) ω
    set E : Set (ℕ → Round Unit α ℝ) := {ω | 0 < gap ν ((Prepare.gridInput s ψ s.fullSpeed 1).played
      e k (IT.hist (s.t k) ω)) ∨ ∃ c, ε < |HY.pseudoMean 0 (IT.hist (s.t k) ω) (s.t k) c -
        ∫ y, id y ∂(ν c)|}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {c : α | 0 < gap ν c} := (Set.toFinite _).measurableSet
      have h2 : E = (fun ω ↦ (Prepare.gridInput s ψ s.fullSpeed 1).played e k
          (IT.hist (s.t k) ω)) ⁻¹' {c : α | 0 < gap ν c} ∪ ⋃ c, {ω | ε < |HY.pseudoMean 0
            (IT.hist (s.t k) ω) (s.t k) c - ∫ y, id y ∂(ν c)|} := by
        ext ω
        simp [E]
      rw [h2]
      exact (((Prepare.Input.measurable_played _ e k).comp (IT.measurable_hist _)) h1).union
        (MeasurableSet.iUnion fun c ↦ measurableSet_lt measurable_const
          ((((HY.measurable_pseudoMean 0 _ c).comp (IT.measurable_hist _)).sub_const _).abs))
    have hrun : ∀ᵐ ω ∂Q, ∑ c ∈ S, gap ν c * (pullCount IT.action c (g.t ℓ) ω : ℝ) ≤
        (benchmark g ν θ ℓ + (ε * A + ε * A') * L) + (B + n) * V ω +
          E.indicator 1 ω * (A * L) := by
      filter_upwards [hfol, hcount] with ω h1 h2
      have hV : 0 ≤ V ω := add_nonneg (hW0 _ _) (hW0 _ _)
      have n1 (c : α) (hc : c ∈ S) : (pullCount IT.action c (s.t k) ω : ℝ) ≤
          Real.log (s.t (k + 2)) / d c + V ω :=
        (h2 c (hS hc) k hk1).trans (add_le_add_right (le_add_of_nonneg_right (hW0 _ _)) _)
      have n2 (c : α) (hc : c ∈ S) : (pullCount IT.action c (s.t (k + 1)) ω : ℝ) ≤
          L / d c + V ω :=
        (h2 c (hS hc) (k + 1) (by omega)).trans
          (add_le_add_right (le_add_of_nonneg_left (hW0 _ _)) _)
      have hΓ : 0 ≤ benchmark g ν θ ℓ := hval ▸ Finset.sum_nonneg fun c hc ↦
        mul_nonneg (hS hc).le (hκ0 c hc)
      have hAL := mul_nonneg hA hL
      have hAL' := mul_nonneg hA' hL
      by_cases hE : ω ∈ E
      · -- the counts at the next kept end
        have h3 : ∑ c ∈ S, gap ν c * (pullCount IT.action c (g.t ℓ) ω : ℝ) ≤ A * L + B * V ω := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have h4 : (pullCount IT.action c (g.t ℓ) ω : ℝ) ≤ L / d c + V ω :=
            (Nat.cast_le.2 (pullCount_mono _ (g.strictMono.monotone hℓ'.le) ω)).trans (n2 c hc)
          exact (mul_le_mul_of_nonneg_left h4 (hS hc).le).trans_eq (by ring)
        rw [Set.indicator_of_mem hE, Pi.one_apply]
        nlinarith [mul_nonneg hn hV, mul_nonneg hε.le hAL, mul_nonneg hε.le hAL']
      · rw [Set.indicator_of_notMem hE]
        have hE' : ¬ (0 < gap ν _ ∨ ∃ c, ε < _) := hE
        push Not at hE'
        have h3 := Prepare.sum_gap_mul_pullCount_le_of_mem
          (P := Prepare.gridInput s ψ s.fullSpeed 1) (ν := ν) h1 hk1
          (g.strictMono.monotone hℓ) (g.strictMono hℓ') hE'.2 (le_antisymm hE'.1 gap_nonneg) hεΔ
          (κ := fun c ↦ κ c + ε * L / d c + V ω)
          ⟨fun c hc ↦ (n1 c hc).trans (add_le_add_left (c1 c hc) _), fun _ ↦
            (Finset.sum_le_sum fun c hc ↦ max_le_max (by
              have := n2 c hc
              change (pullCount IT.action c (s.t (k + 1)) ω : ℝ) - _ ≤ _
              linarith) le_rfl).trans c2⟩
        have h4 : ∑ c ∈ S, gap ν c * (κ c + ε * L / d c + V ω) =
            benchmark g ν θ ℓ + ε * A * L + B * V ω := by
          rw [← hval, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        have h5 : ∑ c ∈ S, (pullCount IT.action c (s.t (k + 1)) ω : ℝ) ≤ A' * L + n * V ω := by
          refine (Finset.sum_le_sum n2).trans_eq ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          exact congrArg (· + _) (Finset.sum_congr rfl fun c _ ↦ by ring)
        have h6 := mul_le_mul_of_nonneg_left h5 hε.le
        have h7 : ε * (n * V ω) ≤ n * V ω :=
          mul_le_of_le_one_left (mul_nonneg hn hV) (by linarith)
        refine h3.trans ?_
        rw [h4]
        change _ + ε * ∑ c ∈ S, (pullCount IT.action c (s.t (k + 1)) ω : ℝ) ≤ _
        linarith
    -- the expectation
    have hVi : Integrable V Q := (hW k).add (hW (k + 1))
    have hEi : Integrable (fun ω ↦ E.indicator (1 : (ℕ → Round Unit α ℝ) → ℝ) ω * (A * L)) Q :=
      ((integrable_const (1 : ℝ)).indicator hEm).mul_const _
    have hint := integral_mono_ae (integrable_finsetSum S fun c _ ↦
      (integrable_pullCount (P := Q) IT.measurable_action c (g.t ℓ)).const_mul (gap ν c))
      (((integrable_const _).add (hVi.const_mul (B + n))).add hEi) hrun
    rw [integral_finsetSum _ fun c _ ↦ (integrable_pullCount IT.measurable_action c
      (g.t ℓ)).const_mul (gap ν c)] at hint
    simp_rw [integral_const_mul] at hint
    refine hint.trans ?_
    have hI : ∫ ω, ((benchmark g ν θ ℓ + (ε * A + ε * A') * L) + (B + n) * V ω +
        E.indicator 1 ω * (A * L)) ∂Q = (benchmark g ν θ ℓ + (ε * A + ε * A') * L) +
          (B + n) * (∫ ω, W k ω ∂Q + ∫ ω, W (k + 1) ω ∂Q) + Q.real E * (A * L) := by
      have i1 := integral_add (integrable_const (μ := Q)
        (benchmark g ν θ ℓ + (ε * A + ε * A') * L)) (hVi.const_mul (B + n))
      have i2 := integral_add ((integrable_const (μ := Q)
        (benchmark g ν θ ℓ + (ε * A + ε * A') * L)).add (hVi.const_mul (B + n))) hEi
      rw [integral_const, probReal_univ, one_smul, integral_const_mul,
        show ∫ ω, V ω ∂Q = _ from integral_add (hW k) (hW (k + 1))] at i1
      rw [integral_mul_const, integral_indicator_one hEm] at i2
      exact i2.trans (congrArg (· + _) i1)
    refine hI.le.trans ?_
    have v1 : ∫ ω, W k ω ∂Q ≤ ε * L := by
      refine (le_abs_self _).trans (w1.trans ?_)
      rw [Real.norm_of_nonneg hL20]
      exact mul_le_mul_of_nonneg_left hL2 hε.le
    have v2 : ∫ ω, W (k + 1) ω ∂Q ≤ ε * L := by
      refine (le_abs_self _).trans (w2.trans ?_)
      change ε * ‖L‖ ≤ _
      rw [Real.norm_of_nonneg hL]
    have v3 := mul_le_mul_of_nonneg_left (add_le_add v1 v2) (add_nonneg hB hn)
    have v4 := mul_le_mul_of_nonneg_right b1 (mul_nonneg hA hL)
    have v5 : ε * ((2 * A + A' + 2 * (B + n) + 1) * L) ≤ ε₀ * Real.log (g.t ℓ) := by
      calc _ ≤ ε * ((2 * A + A' + 2 * (B + n) + 1) * (X ^ 3 * Real.log (g.t ℓ))) := by gcongr
        _ = ε * M * Real.log (g.t ℓ) := by simp only [M]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hεM (g.logEnd_nonneg ℓ)
    have v6 := mul_nonneg hε.le hL
    linarith
  -- every large end is between two kept ends of large ranks
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  filter_upwards [eventually_ge_atTop (g.keptRank θ (N + 1))] with ℓ hℓ
  have h1 := s.t_batchOf_sub_one_le (g.t ℓ)
  have h2 := s.lt_t_batchOf (g.t ℓ)
  have h3 := s.one_le_batchOf (g.t ℓ)
  obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le' h3
  rw [hk'] at h1 h2
  have h4 : ℓ < g.keptRank θ (k + 1) := g.strictMono.lt_iff_lt.1 h2
  refine hN k ?_ ℓ (g.strictMono.le_iff_le.1 h1) h4
  have := (g.keptRank_strictMono θ).lt_iff_lt.1 (hℓ.trans_lt h4)
  omega

end Upper

/-- **One learner for any batch lengths** [INC-P014, Theorem `thm:allgrids`(ii)]: `Prepare` on the
sub-grid, by `eventually_sum_gap_mul_integral_pullCount_le` and the lower bound
`Γ_ℓ(ϑ) ≥ S(ν) log t_ℓ` of `benchmark_properties`. -/
theorem allgrids_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (hϑtop : Tendsto ϑ atTop atTop) :
    ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        ∀ c' > (1 : ℝ), ∀ᶠ ℓ in atTop,
          (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν ϑ ℓ < c' := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  set e := (Fintype.equivFin α).symm
  set alg := prepare e (g.subGrid ϑ) (fun k ↦ Real.log ((g.subGrid ϑ).t (k + 2)))
    (g.subGrid ϑ).fullSpeed
  have hup (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
      (hsub : ∃ a : α, 0 < gap ν a) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ℓ in atTop,
        ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤
            benchmark g ν ϑ ℓ + ε * Real.log (g.t ℓ) := by
    filter_upwards [eventually_sum_gap_mul_integral_pullCount_le hK e hratio hϑ hϑtop hν hsub hε]
      with ℓ h
    refine le_of_eq_of_le (Finset.sum_filter_of_ne fun c _ hc ↦ ?_).symm h
    exact gap_nonneg.lt_of_ne' (left_ne_zero_of_mul hc)
  refine ⟨alg, (isBatched_prepare _ _ _ _).of_isFiner (g.isFiner_subGrid ϑ),
    isConsistentAtBatchEnds_of_isBigO g fun ν hν _ a ha ↦ ?_, fun ν _ hν hsub c' hc' ↦ ?_⟩
  · -- the regret is `O(log t_ℓ)`
    obtain ⟨-, -, ⟨C, hC⟩, -⟩ := benchmark_properties hK g hratio ν hν ⟨a, ha⟩ hϑ
    refine Asymptotics.IsBigO.of_bound ((C + 1) / gap ν a) ?_
    filter_upwards [hC, hup ν hν ⟨a, ha⟩ one_pos] with ℓ h1 h2
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ Real.log (g.t ℓ) from g.logEnd_nonneg ℓ), div_mul_eq_mul_div,
      le_div_iff₀' ha]
    refine (Finset.single_le_sum (f := fun c ↦ gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))) (fun c _ ↦ mul_nonneg gap_nonneg
        (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) (Finset.mem_univ a)).trans (h2.trans ?_)
    linarith
  · obtain ⟨-, hbench, -, -⟩ := benchmark_properties hK g hratio ν hν hsub hϑ
    set Sν := ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
      gap ν a / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
    have hSν : 0 < Sν := by
      obtain ⟨a, ha⟩ := hsub
      exact Finset.sum_pos (fun b hb ↦ div_pos (Finset.mem_filter.1 hb).2
        (P000.toReal_dInf_pos hν (Finset.mem_filter.1 hb).2))
        ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
    filter_upwards [hup ν hν hsub (show 0 < (c' - 1) / 2 * Sν from
      mul_pos (by linarith) hSν), eventually_ge_atTop 1] with ℓ h1 h2
    have h3 := (hbench ℓ h2).2
    have h4 : 0 < benchmark g ν ϑ ℓ := (mul_pos hSν (g.logEnd_pos h2)).trans_le h3
    rw [div_lt_iff₀ h4]
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (c' - 1) / 2 by linarith)
    have h6 := mul_pos (show 0 < (c' - 1) / 2 by linarith) h4
    linarith

end Incognita.P014
