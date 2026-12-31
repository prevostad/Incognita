/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.RelationsP014
public import Incognita.P014.AllGridsLower
public import Incognita.P014.AllGridsUpper
public import Incognita.P014.HurriedPlans
public import Incognita.P014.InfiniteRatioUpper
public import Incognita.P014.LowerBounds

/-! # P014: the claims of the text after `thm:main`, `thm:allgrids` and `cor:infinite`

Proofs of four frozen statements, for the entries SC1, SC3 and SC4 of
`papers/P014-grid-by-grid/statement-corrections.md`. The entry SC2 is
`Incognita.P014.horizon_lower_long_batches` (`Incognita.P014.HorizonLower`).

* `main_limsup_lower`: the lower bound of `thm:main`(i) without logarithmic counts, with a `limsup`.
* `infinite_ratio_no_benchmark`: on the grids of `cor:infinite`, no sequence is both a lower bound
  for all learners and attained by one of them.
* `allgrids_benchmarks_agree`: when every group of batches is short or much longer, the benchmarks
  of a constant window and of a diverging one are equal at large ranks.
* `allgrids_common_value`: when the two benchmarks agree, their common value is optimal. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

/-- **The lower bound without logarithmic counts** [INC-P014, Theorem `thm:main`, the paragraph
"Scope" after it]: if the `limsup` were smaller, the counts would be logarithmic and `main_lower`
would apply (`Relations.limsup_lower_of_main_lower`). -/
theorem main_limsup_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) :=
  Relations.limsup_lower_of_main_lower hratio (main_lower hK g hratio alg hb hc ν hν ha)

/-- **No sequence is both a lower bound and attained** [INC-P014, Corollary `cor:infinite`, the end
of the text after it]. The two learners of `infinite_ratio_parity`, one at the even ranks and the
other at the odd ones, give `s_ℓ ≤ 4 log t_{ℓ+1} / 𝒦_a` for large `ℓ`. A learner that attains `s`
then has `E[N_a(t_ℓ)] = O(log t_{ℓ+1})`, which `infinite_ratio_lower` excludes. -/
theorem infinite_ratio_no_benchmark {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ¬ ∃ s : ℕ → ℝ,
      (∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        ∀ c < (1 : ℝ), ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / s ℓ) ∧
      ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
        IsConsistentAtBatchEnds alg g (unitBandits α) ∧
        ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / s ℓ < c := by
  rintro ⟨s, hlow, alg, hb, hc, hup⟩
  have hd := P000.toReal_dInf_pos hν ha
  obtain ⟨⟨π₀, hb₀, hc₀, h₀⟩, π₁, hb₁, hc₁, h₁⟩ := infinite_ratio_parity hK g hratio hlen hloglog
  replace h₀ := (h₀ ν hν a ha).1
  replace h₁ := (h₁ ν hν a ha).1
  set d := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hlt : 1 / d < 2 / d := div_lt_div_of_pos_right one_lt_two hd
  -- a learner that attains the least value at the rank `ℓ` bounds `s ℓ`
  have hs {N L σ : ℝ} (hN : 0 ≤ N) (hL : 0 < L) (h1 : 1 / 2 < N / σ) (h2 : N / L < 2 / d) :
      0 < σ ∧ σ ≤ 4 / d * L := by
    have hσ : 0 < σ := by
      by_contra h
      exact absurd (h1.trans_le (div_nonpos_of_nonneg_of_nonpos hN (not_lt.1 h))) (by norm_num)
    have h3 := (lt_div_iff₀ hσ).1 h1
    have h4 := (div_lt_iff₀ hL).1 h2
    refine ⟨hσ, ?_⟩
    rw [show 4 / d * L = 2 * (2 / d * L) by ring]
    linarith
  have hN (π : Algorithm Unit α ℝ) (ℓ : ℕ) : 0 ≤ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν)) := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hbound : ∀ᶠ ℓ in atTop, 0 < s ℓ ∧ s ℓ ≤ 4 / d * Real.log (g.t (ℓ + 1)) := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlow π₀ hb₀ hc₀ (1 / 2) (by norm_num))
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hlow π₁ hb₁ hc₁ (1 / 2) (by norm_num))
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h₀.eventually_lt_const hlt)
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (h₁.eventually_lt_const hlt)
    filter_upwards [eventually_ge_atTop (n₀ + n₁ + 2 * m₀ + 2 * m₁ + 1)] with ℓ hℓ
    obtain ⟨m, rfl | rfl⟩ := ℓ.even_or_odd'
    · exact hs (hN π₀ _) (g.logEnd_pos (by omega)) (hn₀ _ (by omega)) (hm₀ m (by omega))
    · exact hs (hN π₁ _) (g.logEnd_pos (by omega)) (hn₁ _ (by omega)) (hm₁ m (by omega))
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := (((infinite_ratio_lower hK g hratio hlen hloglog alg hb hc ν hν a
    ha).2 (8 / d)).and_eventually ((hup 2 one_lt_two).and hbound)).exists
  have h5 := (lt_div_iff₀ (g.logEnd_pos (ℓ := ℓ + 1) (by omega))).1 h1
  have h6 := (div_lt_iff₀ h3).1 h2
  rw [show 8 / d * g.logEnd (ℓ + 1) = 2 * (4 / d * Real.log (g.t (ℓ + 1))) by
    rw [Grid.logEnd]; ring] at h5
  linarith

/-! ### The two benchmarks of `thm:allgrids` -/

/-- `Γ_ℓ(ϑ)` depends only on the numbers `β_j(ϑ)`, `j ≥ ℓ`: two windows with the same `β_j` at large
ranks have the same benchmark at large ranks. -/
lemma eventually_benchmark_eq {α : Type*} [Fintype α] [MeasurableSpace α] {K : ℕ} {g : Grid K}
    {θ θ' : ℕ → ℝ} (h : ∀ᶠ j in atTop, g.windowLevel θ j = g.windowLevel θ' j) (ν : Kernel α ℝ) :
    ∀ᶠ ℓ in atTop, benchmark g ν θ ℓ = benchmark g ν θ' ℓ := by
  filter_upwards [eventually_forall_ge_atTop.2 h] with ℓ hℓ
  unfold benchmark
  congr 1
  funext j a
  rw [hℓ j j.property]

/-- The benchmark is positive at the ranks `ℓ ≥ 1` (`benchmark_properties`). -/
lemma benchmark_pos {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
    {θ : ℕ → ℝ} (hθ : g.IsWindow θ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < benchmark g ν θ ℓ := by
  refine (mul_pos (Finset.sum_pos (fun a ha ↦ ?_) ?_) (g.logEnd_pos hℓ)).trans_le
    ((benchmark_properties hK g hratio ν hν hsub hθ).2.1 ℓ hℓ).2
  · have ha' : 0 < gap ν a := (Finset.mem_filter.1 ha).2
    exact div_pos ha' (P000.toReal_dInf_pos hν ha')
  · obtain ⟨a, ha⟩ := hsub
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩

/-- **When the two benchmarks agree** [INC-P014, Theorem `thm:allgrids`, the paragraph
"Interpretation" after it]. Let `v ≤ ω` be non-decreasing with `v_ℓ → ∞`; the window is
`ϑ_ℓ = min(log t_ℓ, max(1, v_ℓ - 1))`. When `C ≤ ϑ_ℓ < ω_ℓ`, no group that follows `t_ℓ` has a
length in `(C log t_ℓ, ϑ_ℓ log t_ℓ]`, so that the windows of `C` and of `ϑ` contain the same
ends. -/
theorem allgrids_benchmarks_agree {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {C : ℝ} (hC : 0 < C)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hgroup : ∀ ℓ, 1 ≤ ℓ → ∀ q, ℓ < q → (g.t q : ℝ) - g.t ℓ ≤ C * Real.log (g.t ℓ) ∨
      ω ℓ * Real.log (g.t ℓ) ≤ (g.t q : ℝ) - g.t ℓ) :
    ∃ ϑ : ℕ → ℝ, g.IsWindow ϑ ∧ Tendsto ϑ atTop atTop ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∀ᶠ ℓ in atTop, benchmark g ν ϑ ℓ = benchmark g ν (fun _ ↦ C) ℓ) ∧
        Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ C) ℓ) atTop (nhds 1) := by
  obtain ⟨v, hv, hvtop, hvω⟩ := exists_monotone_tendsto_atTop_le hω
  set ϑ : ℕ → ℝ := fun ℓ ↦ min (g.logEnd ℓ) (max 1 (v ℓ - 1))
  have hpos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 0 < ϑ ℓ :=
    lt_min (g.logEnd_pos hℓ) (one_pos.trans_le (le_max_left _ _))
  have hvtop' : Tendsto (fun ℓ ↦ v ℓ - 1) atTop atTop := tendsto_atTop_add_const_right _ (-1) hvtop
  have htop : Tendsto ϑ atTop atTop := tendsto_atTop.2 fun b ↦
    ((g.tendsto_logEnd_atTop.eventually_ge_atTop b).and (hvtop'.eventually_ge_atTop b)).mono
      fun _ h ↦ le_min h.1 (h.2.trans (le_max_right _ _))
  have hwin : g.IsWindow ϑ := by
    refine ⟨Monotone.monotoneOn (g.logEnd_monotone.min fun i j h ↦
      max_le_max le_rfl (sub_le_sub_right (hv h) 1)) _, hpos, Asymptotics.IsBigO.of_bound 1 ?_⟩
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [one_mul, Real.norm_of_nonneg (hpos ℓ hℓ).le,
      Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact min_le_left _ _
  have hlevel : ∀ᶠ ℓ in atTop, g.windowLevel ϑ ℓ = g.windowLevel (fun _ ↦ C) ℓ := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (htop.eventually_ge_atTop C),
      (tendsto_add_atTop_nat 1).eventually (hvtop'.eventually_ge_atTop 1)] with ℓ h1 h2
    have hL : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (by omega)
    have hlt : ϑ (ℓ + 1) < ω (ℓ + 1) := by
      have h3 : ϑ (ℓ + 1) ≤ v (ℓ + 1) - 1 := (min_le_right _ _).trans_eq (max_eq_right h2)
      linarith [hvω (ℓ + 1)]
    have hranks : g.windowRanks ϑ ℓ = g.windowRanks (fun _ ↦ C) ℓ := by
      ext q
      refine and_congr_right fun hq ↦ ⟨fun h ↦ ?_, fun h ↦ h.trans
        (add_le_add_right (mul_le_mul_of_nonneg_right h1 hL.le) _)⟩
      rcases hq.eq_or_lt with rfl | hq
      · exact le_add_of_nonneg_right (mul_pos hC hL).le
      · rcases hgroup (ℓ + 1) (by omega) q hq with h3 | h3
        · linarith
        · linarith [mul_lt_mul_of_pos_right hlt hL]
    rw [Grid.windowLevel, hranks, Grid.windowLevel]
  refine ⟨ϑ, hwin, htop, fun ν _ hν hsub ↦ ?_⟩
  have heq := eventually_benchmark_eq hlevel ν
  refine ⟨heq, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [heq, eventually_ge_atTop 1] with ℓ h1 h2
  rw [h1, div_self (benchmark_pos hK g hratio hν hsub (g.isWindow_const hC) h2).ne']

/-- **The common value of the two benchmarks is optimal** [INC-P014, Theorem `thm:allgrids`, the
paragraph "Interpretation" after it]: the learner of `allgrids_upper` has a logarithmic regret by
`benchmark_properties`, and `allgrids_lower` gives the lower bounds. -/
theorem allgrids_common_value {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {w : ℝ} (hw : 0 < w)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (hϑtop : Tendsto ϑ atTop atTop) :
    (∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) ∧
        (Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ w) ℓ) atTop (nhds 1) →
          ∀ θ : ℕ → ℝ, θ = (fun _ ↦ w) ∨ θ = ϑ →
            Tendsto (fun ℓ ↦ (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν θ ℓ) atTop (nhds 1))) ∧
    ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
      Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ w) ℓ) atTop (nhds 1) →
      ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
        ∀ θ : ℕ → ℝ, θ = (fun _ ↦ w) ∨ θ = ϑ → ∀ c' < (1 : ℝ), ∀ᶠ ℓ in atTop,
          c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν θ ℓ := by
  have hw' := g.isWindow_const hw
  refine (and_iff_right_of_imp fun hlow ↦ ?_).2 ?_
  · obtain ⟨alg, hb, hc, hup⟩ := allgrids_upper hK g hratio hϑ hϑtop
    refine ⟨alg, hb, hc, fun ν _ hν hsub ↦ ?_⟩
    have hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ) := by
      obtain ⟨-, -, ⟨C, hC⟩, -⟩ := benchmark_properties hK g hratio ν hν hsub hϑ
      refine ⟨2 * C, ?_⟩
      filter_upwards [hup ν hν hsub 2 one_lt_two, hC, eventually_ge_atTop 1] with ℓ h1 h2 h3
      have h4 := (div_lt_iff₀ (benchmark_pos hK g hratio hν hsub hϑ h3)).1 h1
      linarith
    refine ⟨hlog, fun hagree θ hθ ↦ ?_⟩
    have h1 := tendsto_order.2 ⟨hlow ν hν hsub hagree alg hb hc hlog ϑ (Or.inr rfl),
      hup ν hν hsub⟩
    rcases hθ with rfl | rfl
    · rw [← mul_one (1 : ℝ)]
      refine (h1.mul hagree).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      exact div_mul_div_cancel₀ (benchmark_pos hK g hratio hν hsub hϑ hℓ).ne'
    · exact h1
  · intro ν _ hν hsub hagree alg hb hc hlog θ hθ
    have h1 := allgrids_lower hK g hratio alg hb hc ν hν hsub hlog hw
    rcases hθ with rfl | rfl
    · exact h1
    · have h2 := hagree.inv₀ one_ne_zero
      rw [inv_one] at h2
      intro c' hc'
      filter_upwards [eventually_lt_mul_of_tendsto one_pos ((h1 0 one_pos).mono fun _ ↦ le_of_lt)
        h1 h2 c' (by rwa [one_mul]), eventually_ge_atTop 1] with ℓ h3 hℓ
      rwa [inv_div, div_mul_div_cancel₀ (benchmark_pos hK g hratio hν hsub hw' hℓ).ne'] at h3

end Incognita.P014
