/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.P014.BenchmarkBounds
public import Incognita.P014.Groups

/-! # P014, `thm:allgrids`(i): the lower bound on the regret for any batch lengths

* `eventually_windowLevel_le_count`: for a constant window, the count of a sub-optimal arm at `t_j`
  is at least `(1 - ε) β_j(ϑ) / 𝒦_a` for `j` large, by `skip_short_batches`.
* `sum_integral_pullCount_sub_le`: the counts of a set of arms increase together by at most the
  number of rounds.
* `allgrids_lower`: Theorem `thm:allgrids`(i), the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

section Counts

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- The expected counts of the arms of `S` increase together by at most the number of rounds. -/
lemma sum_integral_pullCount_sub_le [Finite α] (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (S : Finset α) {s t : ℕ} (h : s ≤ t) :
    ∑ a ∈ S, (∫ ω, (pullCount IT.action a t ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) -
      ∫ ω, (pullCount IT.action a s ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) ≤
        (t : ℝ) - s := by
  have := Fintype.ofFinite α
  have hsum (n : ℕ) : ∑ a, ∫ ω, (pullCount IT.action a n ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) = n := by
    rw [← integral_finsetSum _ fun a _ ↦ integrable_pullCount IT.measurable_action a n]
    simp_rw [← Nat.cast_sum, sum_pullCount]
    simp
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ ↦
    sub_nonneg.2 (P011.monotone_integral_pullCount IT.measurable_action
      (trajMeasure alg (Environment.bandit ν)) a h)).trans_eq ?_
  rw [Finset.sum_sub_distrib, hsum, hsum]

/-- [INC-P014, proof of Theorem `thm:allgrids`(i)] For a constant window, `skip_short_batches` with
`q_j` the last rank of the window: `E_ν[N_a(t_j)] ≥ c β_j(ϑ)` for `c < 1 / 𝒦_a` and `j` large. -/
lemma eventually_windowLevel_le_count (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {alg : Algorithm Unit α ℝ} (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ))
    {w : ℝ} (hw : 0 < w) {c : ℝ}
    (hcd : c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) :
    ∀ᶠ j in atTop, c * g.windowLevel (fun _ ↦ w) j ≤
      ∫ ω, (pullCount IT.action a (g.t j) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) := by
  obtain ⟨C, hC⟩ := hlog
  choose q hq hq' using fun j ↦ g.exists_windowLevel_eq (θ := fun _ ↦ w) (ℓ := j) hw.le
  have hle (j : ℕ) : g.logEnd (j + 1) ≤ g.logEnd (q j + 1) :=
    g.logEnd_monotone (by have := (hq j).1; omega)
  have h := skip_short_batches hK g alg hb hc ν hν ha (Set.Ici_infinite 1) (fun _ h ↦ h) (q := q)
    (fun j _ ↦ (hq j).1) ⟨w, Eventually.of_forall fun j _ ↦ ?_⟩ ⟨max C 0, ?_⟩ c hcd
  · filter_upwards [h, eventually_ge_atTop 1] with j h1 h2
    rw [hq' j]
    exact ((lt_div_iff₀ (g.logEnd_pos (by omega))).1 (h1 h2)).le
  · have h1 := mul_le_mul_of_nonneg_left (hle j) hw.le
    have h2 := (hq j).2
    simp only [Grid.logEnd] at h1
    linarith
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually hC] with j h1 _
    exact h1.trans (mul_le_mul (le_max_left _ _) (hle j) (g.logEnd_nonneg _) (le_max_right _ _))

end Counts

/-- **The lower bound on the regret for any batch lengths** [INC-P014, Theorem `thm:allgrids`(i)]:
the paper's proof. The counts at `t_ℓ`, increased by `ε O(log t_ℓ)`, satisfy the constraints of the
benchmark. -/
theorem allgrids_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
    (hlog : ∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ))
    {w : ℝ} (hw : 0 < w) :
    ∀ c' < (1 : ℝ), ∀ᶠ ℓ in atTop,
      c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν (fun _ ↦ w) ℓ := by
  intro c' hc'
  have hθ := g.isWindow_const hw
  set θ : ℕ → ℝ := fun _ ↦ w
  set S := Finset.univ.filter fun a ↦ 0 < gap ν a
  have hS {a : α} (ha : a ∈ S) : 0 < gap ν a := (Finset.mem_filter.1 ha).2
  set k : α → ℝ := fun a ↦
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hk : ∀ a ∈ S, 0 < k a := fun a ha ↦ P000.toReal_dInf_pos hν (hS ha)
  set N : α → ℕ → ℝ := fun a ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit ν))
  have hN (a : α) (ℓ : ℕ) : 0 ≤ N a ℓ := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  obtain ⟨C, hC0, hC⟩ := exists_windowLevel_le hratio hθ
  obtain ⟨-, hbench, -, -⟩ := benchmark_properties hK g hratio ν hν hsub hθ
  -- the counts of every sub-optimal arm are logarithmic
  have hlog' (a : α) (ha : a ∈ S) : ∃ C : ℝ, ∀ᶠ ℓ in atTop, N a ℓ ≤ C * Real.log (g.t ℓ) := by
    obtain ⟨D, hD⟩ := hlog
    refine ⟨D / gap ν a, hD.mono fun ℓ hℓ ↦ ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀' (hS ha)]
    exact (Finset.single_le_sum (f := fun a ↦ gap ν a * N a ℓ)
      (fun b _ ↦ mul_nonneg gap_nonneg (hN b ℓ)) (Finset.mem_univ a)).trans hℓ
  set ε := (1 - c') / (4 * C)
  have hε : 0 < ε := div_pos (sub_pos.2 hc') (by positivity)
  have hcount : ∀ᶠ j in atTop, ∀ a ∈ S, (1 - ε) / k a * g.windowLevel θ j ≤ N a j :=
    (Finset.eventually_all S).2 fun a ha ↦ eventually_windowLevel_le_count hK g hb hc hν (hS ha)
      (hlog' a ha) hw (div_lt_div_of_pos_right (by linarith) (hk a ha))
  filter_upwards [eventually_forall_ge_atTop.2 hcount,
    eventually_forall_ge_atTop.2 (eventually_sum_max_le hθ hk hC), eventually_ge_atTop 1]
    with ℓ h1 h2 h3
  obtain ⟨⟨-, hmin⟩, hS'⟩ := hbench ℓ h3
  have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos h3
  -- an admissible vector
  have hadd (a : α) (ha : a ∈ S) : 0 ≤ ε * (C * (2 * Real.log (g.t ℓ)) / k a) :=
    mul_nonneg hε.le (div_nonneg (by positivity) (hk a ha).le)
  have hmem : (fun a ↦ N a ℓ + ε * (C * (2 * Real.log (g.t ℓ)) / k a)) ∈ sharingSet S 0
      (fun (j : Set.Ici ℓ) a ↦ g.windowLevel θ j / k a) fun j ↦ (g.t j : ℝ) - g.t ℓ := by
    have h0 (a : α) (ha : a ∈ S) := add_nonneg (hN a ℓ) (hadd a ha)
    refine ⟨h0, fun ⟨j, hj⟩ ↦ ?_⟩
    rcases le_or_gt (2 * g.t ℓ) (g.t j) with h | h
    · exact h2 j hj _ h0 ℓ h
    refine le_trans (Finset.sum_le_sum fun a ha ↦ max_le ?_ ?_)
      (sum_integral_pullCount_sub_le alg ν S (g.strictMono.monotone hj))
    · -- `β_j ≤ 2 C log t_ℓ`, so that `β_j / 𝒦_a ≤ E[N_a(t_j)] + 2 ε C log t_ℓ / 𝒦_a`
      have h4 : Real.log (g.t j) ≤ 2 * Real.log (g.t ℓ) := by
        have h5 : Real.log (g.t j) ≤ Real.log (2 * g.t ℓ) := Real.log_le_log
          (g.t_pos (by have : ℓ ≤ j := hj; omega)) (by exact_mod_cast h.le)
        rw [Real.log_mul two_ne_zero (g.t_pos (by omega)).ne'] at h5
        linarith [show Real.log 2 ≤ Real.log (g.t ℓ) from g.log_two_le_logEnd h3]
      have h5 : g.windowLevel θ j / k a ≤ C * (2 * Real.log (g.t ℓ)) / k a :=
        div_le_div_of_nonneg_right ((hC j (h3.trans hj)).trans
          (mul_le_mul_of_nonneg_left h4 hC0.le)) (hk a ha).le
      have h6 := mul_le_mul_of_nonneg_left h5 hε.le
      have h7 := h1 j hj a ha
      have h8 : (1 - ε) / k a * g.windowLevel θ j =
        g.windowLevel θ j / k a - ε * (g.windowLevel θ j / k a) := by ring
      rw [h8] at h7
      change _ ≤ N a j - N a ℓ
      linarith
    · exact sub_nonneg.2 (P011.monotone_integral_pullCount IT.measurable_action
        (trajMeasure alg (Environment.bandit ν)) a (g.strictMono.monotone hj))
  have h4 := hmin ⟨_, hmem, rfl⟩
  -- its value is at most the regret plus `(1 - c') / 2` times the benchmark
  have h5 : ∑ a ∈ S, gap ν a * (N a ℓ + ε * (C * (2 * Real.log (g.t ℓ)) / k a)) =
      ∑ a ∈ S, gap ν a * N a ℓ +
        (1 - c') / 2 * ((∑ a ∈ S, gap ν a / k a) * Real.log (g.t ℓ)) := by
    have h6 : ε * C * 2 = (1 - c') / 2 := by
      simp only [ε]
      field_simp
      ring
    rw [← h6, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h6 : ∑ a ∈ S, gap ν a * N a ℓ ≤ ∑ a, gap ν a * N a ℓ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ ↦
      mul_nonneg gap_nonneg (hN a ℓ)
  have hB : 0 < benchmark g ν θ ℓ := by
    obtain ⟨a, ha⟩ := hsub
    have ha' : a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩
    exact (mul_pos (Finset.sum_pos (fun b hb ↦ div_pos (hS hb) (hk b hb)) ⟨a, ha'⟩) hL).trans_le hS'
  rw [lt_div_iff₀ hB]
  have h7 := mul_le_mul_of_nonneg_left hS' (show 0 ≤ (1 - c') / 2 by linarith)
  have h8 : benchmark g ν θ ℓ ≤ _ := h4.trans_eq h5
  have h9 := mul_pos (sub_pos.2 hc') hB
  change c' * benchmark g ν θ ℓ < ∑ a, gap ν a * N a ℓ
  linarith

end Incognita.P014
