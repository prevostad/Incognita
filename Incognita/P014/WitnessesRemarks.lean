/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.LogBatch
public import Incognita.P014.Witnesses

/-! # P014: joint satisfiability of the statements on the text after the results

The lemma `<name>_satisfiable` gives explicit objects satisfying all the hypotheses of
`Incognita.Statements.P014.<name>` at once (AGENTS.md §6.4), for the claims made in the text that
follows Theorems `thm:main`, `thm:horizon` and `thm:allgrids` and Corollary `cor:infinite` (entries
SC1 to SC4 of `papers/P014-grid-by-grid/statement-corrections.md`). The arms, the instance and the
grids are those of `Incognita.P014.Witnesses`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P014

open Incognita.BatchedBandits Incognita.P006 Incognita.P000 Incognita.P011

/-- `Incognita.Statements.P014.main_limsup_lower`: `main_lower_satisfiable` (its hypotheses are
among those of that lemma). -/
alias main_limsup_lower_satisfiable := main_lower_satisfiable

/-- `Incognita.Statements.P014.horizon_lower_long_batches`, for every `Y ≥ 1`: `X = 1`, HY, the
example instance and its sub-optimal arm `false`, as in `units_lower_satisfiable`. -/
lemma horizon_lower_long_batches_satisfiable :
    ∃ (X : ℝ) (π : Grid (Fintype.card Bool) → Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ X ∧
      (∀ Y : ℝ, 1 ≤ Y → SeesUpToPower Y π) ∧
      (∀ g ∈ gridClass (Fintype.card Bool) X,
        IsConsistentAtBatchEnds (π g) g (unitBandits Bool)) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a := by
  obtain ⟨X, π, ν, hm, a, hK, hX, -, hπ, hc, hν, ha⟩ := units_lower_satisfiable
  exact ⟨X, π, ν, hm, a, hK, hX, hπ, fun g hg ↦ hc g (gridClass_subset_groupedGridClass _ X hg),
    hν, ha⟩

/-- `Incognita.Statements.P014.allgrids_common_value`: the doubly exponential grid, the constant
window `1` and the window `ϑ_ℓ = log t_ℓ`. The condition of its claims, that the two benchmarks
agree at first order, holds too, for the example instance: the batches are long, so that
`β_ℓ = log t_{ℓ+2}` for both windows. -/
lemma allgrids_common_value_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (w : ℝ) (ϑ : ℕ → ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ 0 < w ∧ g.IsWindow ϑ ∧
      Tendsto ϑ atTop atTop ∧ ν ∈ unitBandits Bool ∧ (∃ a : Bool, 0 < gap ν a) ∧
      Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ w) ℓ) atTop (nhds 1) := by
  refine ⟨dexpTwo, 1, dexpTwo.logEnd, exampleBandit, inferInstance, two_le_card_bool,
    dexpTwo_ratio_le, one_pos, dexpTwo.isWindow_logEnd, dexpTwo.tendsto_logEnd_atTop,
    example_instance.1, ⟨false, example_instance.2.2⟩, ?_⟩
  -- the windows contain no other end than `t_{ℓ+1}`
  have hlong : ∀ᶠ ℓ in atTop, (dexpTwo.t (ℓ + 1) : ℝ) +
      (1 + dexpTwo.logEnd (ℓ + 1)) * dexpTwo.logEnd (ℓ + 1) < dexpTwo.t (ℓ + 2) := by
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (dexpTwo.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).eventually
        (eventually_add_log_lt_rpow one_lt_two)] with ℓ hℓ
    have hsq : dexpTwo.t (ℓ + 2) = dexpTwo.t (ℓ + 1) ^ 2 := by
      rw [Grid.doublyExp_t (by omega), Grid.doublyExp_t (by omega),
        show ℓ + 2 - 1 = ℓ + 1 by omega, Nat.add_sub_cancel, pow_succ, pow_mul]
    rw [hsq]
    simpa [Grid.logEnd] using hℓ.1
  have hlevel : ∀ᶠ ℓ in atTop,
      dexpTwo.windowLevel dexpTwo.logEnd ℓ = dexpTwo.windowLevel (fun _ ↦ 1) ℓ := by
    filter_upwards [hlong] with ℓ hℓ
    have h0 := dexpTwo.logEnd_nonneg (ℓ + 1)
    have h1 := mul_nonneg h0 h0
    unfold Grid.logEnd at hℓ h0 h1
    rw [Grid.windowLevel_eq_log_t_add_two _ (dexpTwo.logEnd_nonneg _)
        (by unfold Grid.logEnd; linarith),
      Grid.windowLevel_eq_log_t_add_two _ zero_le_one (by linarith)]
  obtain ⟨L, hL⟩ := eventually_atTop.1 hlevel
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 1] with ℓ hℓ hℓ1
  have heq : benchmark dexpTwo exampleBandit dexpTwo.logEnd ℓ =
      benchmark dexpTwo exampleBandit (fun _ ↦ 1) ℓ := by
    unfold benchmark
    congr 1
    funext j a
    rw [hL j (hℓ.trans j.property)]
  have hpos : 0 < benchmark dexpTwo exampleBandit (fun _ ↦ 1) ℓ := by
    refine lt_of_lt_of_le (mul_pos ?_ (dexpTwo.logEnd_pos hℓ1))
      ((benchmark_properties two_le_card_bool dexpTwo dexpTwo_ratio_le exampleBandit
        example_instance.1 ⟨false, example_instance.2.2⟩ (dexpTwo.isWindow_const one_pos)).2.1
          ℓ hℓ1).2
    refine Finset.sum_pos (fun a ha ↦ ?_) ⟨false,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, example_instance.2.2⟩⟩
    have ha' : 0 < gap exampleBandit a := (Finset.mem_filter.1 ha).2
    exact div_pos ha' (P000.toReal_dInf_pos example_instance.1 ha')
  rw [heq, div_self hpos.ne']

/-- `Incognita.Statements.P014.allgrids_benchmarks_agree`: the grid of Corollary `cor:logbatch` for
two arms, `c = 1` and `x = 2`, with `C = 2` and `ω_ℓ = t_ℓ / log t_ℓ` ("the next corollary gives an
example"). Both cases occur: the batch that follows `u_n` is at most `2 log u_n` long, and every
other group of batches that follows an end `t_ℓ` is at least `t_ℓ` long. -/
lemma allgrids_benchmarks_agree_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (C : ℝ) (ω : ℕ → ℝ), 2 ≤ Fintype.card Bool ∧
      (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ 0 < C ∧ Tendsto ω atTop atTop ∧
      (∀ ℓ, 1 ≤ ℓ → ∀ q, ℓ < q → (g.t q : ℝ) - g.t ℓ ≤ C * Real.log (g.t ℓ) ∨
        ω ℓ * Real.log (g.t ℓ) ≤ (g.t q : ℝ) - g.t ℓ) ∧
      ∃ᶠ ℓ in atTop, (g.t (ℓ + 1) : ℝ) - g.t ℓ ≤ C * Real.log (g.t ℓ) := by
  obtain ⟨g, m, hm, h1, hblock⟩ := exists_logBatchGrid (Fintype.card Bool) one_pos one_lt_two
  have hm' (n : ℕ) (hn : 1 ≤ n) : n ≤ m n :=
    le_rank_logBatchGrid hm (fun n hn ↦ (hblock n hn).1) hn
  have hshort (n : ℕ) (hn : 1 ≤ n) :
      (g.t (m n + 1) : ℝ) - g.t (m n) ≤ 2 * Real.log (g.t (m n)) := by
    have h8 : 8 ≤ g.t (m n) := by
      have := g.strictMono.monotone (hn.trans (hm' n hn))
      omega
    have h2 : 1 ≤ Real.log (g.t (m n)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (8 : ℝ) ≤ g.t (m n) := by exact_mod_cast h8
      linarith [Real.exp_one_lt_d9]
    have h3 := (Nat.ceil_lt_add_one (zero_le_one.trans h2)).le
    rw [(hblock n hn).2.1, one_mul]
    push_cast
    linarith
  have hsq (v : ℕ) (hv : 2 ≤ v) : 2 * v ≤ ⌈(v : ℝ) ^ (2 : ℝ)⌉₊ := by
    have h2 : (v : ℝ) ^ (2 : ℝ) = ((v ^ 2 : ℕ) : ℝ) := by push_cast; exact Real.rpow_two _
    rw [h2, Nat.ceil_natCast, sq]
    exact Nat.mul_le_mul_right v hv
  refine ⟨g, 2, fun ℓ ↦ (g.t ℓ : ℝ) / Real.log (g.t ℓ), two_le_card_bool,
    exists_ratio_logBatchGrid_le one_pos one_lt_two hm hblock, two_pos, ?_,
    fun ℓ hℓ q hq ↦ ?_, ?_⟩
  · have hlim : Tendsto (fun y : ℝ ↦ y / Real.log y) atTop atTop := by
      refine ((Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      simp only [Function.comp_apply, Real.exp_log hy, pow_one]
    exact hlim.comp (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop)
  · have hlog : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
    beta_reduce
    rw [div_mul_cancel₀ _ hlog.ne']
    -- it is enough that some end at most `t_q` is at least `2 t_ℓ`
    have hlong {p : ℕ} (hp : p ≤ q) (h : 2 * g.t ℓ ≤ g.t p) :
        (g.t ℓ : ℝ) ≤ (g.t q : ℝ) - g.t ℓ := by
      have h2 : ((2 * g.t ℓ : ℕ) : ℝ) ≤ g.t q := by
        exact_mod_cast h.trans (g.strictMono.monotone hp)
      push_cast at h2
      linarith
    obtain ⟨n, hn, i, hi, rfl⟩ := exists_block_logBatchGrid hm (fun n hn ↦ (hblock n hn).1) hℓ
    obtain ⟨-, -, h2, h3, h4⟩ := hblock n hn
    have h5 (j : ℕ) : 2 ≤ g.t (m n + j) := g.two_le_t (by have := hm' n hn; omega)
    match i with
    | 0 =>
      rcases (show q = m n + 1 ∨ m n + 2 ≤ q by omega) with rfl | hq2
      · exact Or.inl (hshort n hn)
      · refine Or.inr (hlong hq2 ?_)
        rw [h2]
        exact (Nat.mul_le_mul_left 2 (g.strictMono.monotone (Nat.le_succ (m n)))).trans
          (hsq _ (h5 1))
    | 1 => exact Or.inr (hlong hq (by rw [h2]; exact hsq _ (h5 1)))
    | 2 => exact Or.inr (hlong hq (by rw [h3]; exact hsq _ (h5 2)))
    | i + 3 =>
      refine Or.inr (hlong hq ?_)
      have h6 := h4 i (by omega)
      rw [show (m n + (i + 3)).succ = m n + 4 + i by omega,
        show m n + (i + 3) = m n + 3 + i by omega, h6]
  · refine frequently_atTop.2 fun N ↦ ⟨m (N + 1), ?_, hshort _ (by omega)⟩
    exact (Nat.le_succ N).trans (hm' (N + 1) (by omega))

/-- `Incognita.Statements.P014.infinite_ratio_no_benchmark`: `factorialGrid`, the example instance
and its sub-optimal arm `false`. The learners are quantified in the conclusion of the statement;
that consistent learners batched on such a grid exist is a part of
`Incognita.Statements.P014.infinite_ratio_parity`. -/
lemma infinite_ratio_no_benchmark_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (ν : Kernel Bool ℝ) (_ : IsMarkovKernel ν) (a : Bool),
      2 ≤ Fintype.card Bool ∧ Tendsto g.ratio atTop atTop ∧
      Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop ∧
      Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop (nhds 0) ∧
      ν ∈ unitBandits Bool ∧ 0 < gap ν a :=
  ⟨factorialGrid, exampleBandit, inferInstance, false, two_le_card_bool, factorialGrid_spec.1,
    factorialGrid_spec.2.1, factorialGrid_spec.2.2, example_instance.1, example_instance.2.2⟩

end Incognita.P014
