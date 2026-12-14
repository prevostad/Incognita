/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.UpperBound

/-! # P004, Theorem `thm:counter`(i): IMED fails under power-law lower tails `κ y^(-q)`

Proof of the frozen statement `Incognita.Statements.P004.counter_power`
([INC-P004, Theorem `thm:counter`(i)]): on `{a₁, a₂}` with `ν a₂ = δ_0`, `ν a₁ = P ∈ 𝒮` of mean
in `(0, 1)`, and `P(X ≤ -y) ≥ κ y^(-q)` (`1 < q < 2`), there is `T₀` (uniform in the tie rule)
such that `E N₂(T) ≥ κ 2^q / (64 e^q) T^(2-q)` for every `T ≥ T₀`.

The proof follows Appendix `sec:proofs-counter` in LML's array model:
`jump_index_le` (`lem:jump`), `sum_sub_sum_min_le_fold_max` (`lem:pairs`), Step 1
(`indepFun_snd_apply_pullCount_ge`), Step 2 (`min_div_exp_le_pullCount_of_jump`), and Step 3
(`dichotomy_pullCount_half`). These shared steps also serve Theorem `thm:counter`(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Bandits.ArrayModel
  LMLExplore.Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P004

/-! ### Elementary lemmas (`lem:jump` and `lem:pairs`) -/

/-- [INC-P004, Lemma `lem:jump`] For `s ≥ 1`, `x₀, …, x_{s-2} ≤ 1`, and `x_{s-1} = -y` with
`y > 0`, the empirical law `P̂` of `(x₀, …, x_{s-1})` satisfies
`log y - 1 ≤ s 𝒦_inf(P̂, 0) + log s`.

We evaluate the empirical dual formula (`kinf_empirical_dual`) at `λ = 1/s ∈ [0, 1]`, using
`(1 - 1/s)^(s - 1) ≥ exp (-1)` (from `1 + 1/(s - 1) ≤ exp (1/(s - 1))`). -/
lemma jump_index_le {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ} {y : ℝ} (hy : 0 < y)
    (hx : ∀ l < s - 1, x l ≤ 1) (hlast : x (s - 1) = -y) :
    Real.log y - 1 ≤
      (s : ℝ) * (dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) 0).toReal + Real.log s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hxall : ∀ l < s, x l ≤ 1 := fun l hl ↦ by
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hl) with h | h
    · exact hx l h
    · rw [h, hlast]; linarith
  obtain ⟨_, hgr⟩ := kinf_empirical_dual (μ := 0) zero_lt_one hs hxall
  set D := (dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) 0).toReal
  have hlam : (1 / (s : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / (1 - 0)) := by
    refine ⟨by positivity, ?_⟩
    rw [sub_zero, div_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hs) hs0.le
  have hprod_le : ∏ l ∈ range s, (1 - (1 / (s : ℝ)) * (x l - 0)) ≤ Real.exp ((s : ℝ) * D) :=
    hgr.2 ⟨1 / (s : ℝ), hlam, rfl⟩
  have hsplit : ∏ l ∈ range s, (1 - (1 / (s : ℝ)) * (x l - 0)) =
      (∏ l ∈ range (s - 1), (1 - (1 / (s : ℝ)) * x l)) * (1 + y / (s : ℝ)) := by
    have hrange : range s = range ((s - 1) + 1) := by congr 1; omega
    rw [hrange, prod_range_succ]
    simp only [sub_zero, hlast, mul_neg, sub_neg_eq_add, one_div_mul_eq_div]
  -- Each earlier factor is at least `1 - 1/s`, and `(1 - 1/s)^(s - 1) ≥ exp (-1)`.
  have hpow : Real.exp (-1) ≤ (1 - 1 / (s : ℝ)) ^ (s - 1) := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · simp [Real.exp_neg, inv_le_one_iff₀]
    · have hsm : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (show 0 < s - 1 by omega)
      have hs1 : (1 : ℝ) < s := by exact_mod_cast hs2
      have hratio : (1 - 1 / (s : ℝ))⁻¹ = 1 + 1 / ((s - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hs, Nat.cast_one]
        have h1 : (s : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h1 : (1 - 1 / (s : ℝ))⁻¹ ^ (s - 1) ≤ Real.exp 1 := by
        calc (1 - 1 / (s : ℝ))⁻¹ ^ (s - 1)
            = (1 + 1 / ((s - 1 : ℕ) : ℝ)) ^ (s - 1) := by rw [hratio]
          _ ≤ (Real.exp (1 / ((s - 1 : ℕ) : ℝ))) ^ (s - 1) := by
              gcongr
              linarith [Real.add_one_le_exp (1 / ((s - 1 : ℕ) : ℝ))]
          _ = Real.exp ((s - 1 : ℕ) * (1 / ((s - 1 : ℕ) : ℝ))) := by
              rw [← Real.exp_natCast_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hsm.ne']
      have hpos : 0 < 1 - 1 / (s : ℝ) := by
        have : 1 / (s : ℝ) < 1 := (div_lt_one hs0).2 hs1
        linarith
      rw [inv_pow] at h1
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (pow_pos hpos _)).2 h1
  have hprod_ge : Real.exp (-1) * (y / (s : ℝ)) ≤
      ∏ l ∈ range s, (1 - (1 / (s : ℝ)) * (x l - 0)) := by
    rw [hsplit]
    have h1 : (1 - 1 / (s : ℝ)) ^ (s - 1) ≤ ∏ l ∈ range (s - 1), (1 - (1 / (s : ℝ)) * x l) := by
      have hnn : 0 ≤ 1 - 1 / (s : ℝ) := by
        have : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hs) hs0.le
        linarith
      calc (1 - 1 / (s : ℝ)) ^ (s - 1)
          = ∏ _l ∈ range (s - 1), (1 - 1 / (s : ℝ)) := by simp
        _ ≤ ∏ l ∈ range (s - 1), (1 - (1 / (s : ℝ)) * x l) := by
            gcongr with l hl
            have := hx l (mem_range.1 hl)
            have hinv : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
            nlinarith
    exact mul_le_mul (hpow.trans h1) (by linarith) (by positivity)
      (le_trans (Real.exp_pos _).le (hpow.trans h1))
  have hlog : Real.log (Real.exp (-1) * (y / (s : ℝ))) ≤ (s : ℝ) * D := by
    calc Real.log (Real.exp (-1) * (y / (s : ℝ)))
        ≤ Real.log (Real.exp ((s : ℝ) * D)) :=
          Real.log_le_log (by positivity) (hprod_ge.trans hprod_le)
      _ = (s : ℝ) * D := Real.log_exp _
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_div hy.ne' hs0.ne'] at hlog
  linarith

/-- [INC-P004, Lemma `lem:pairs`] For nonnegative reals `u₀, …, u_{n-1}`, the maximum (with `0`
for `n = 0`) is at least `∑_{k < n} u_k - ∑_{k < n} ∑_{j < k} min (u_j) (u_k)`. -/
lemma sum_sub_sum_min_le_fold_max (u : ℕ → ℝ) :
    ∀ n : ℕ, (∀ k < n, 0 ≤ u k) →
      (∑ k ∈ range n, u k) - ∑ k ∈ range n, ∑ j ∈ range k, min (u j) (u k) ≤
        (range n).fold max 0 u := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hu
    have hprev := ih fun k hk ↦ hu k (Nat.lt_succ_of_lt hk)
    set M := (range n).fold max 0 u
    have hfold : (range (n + 1)).fold max 0 u = max M (u n) := by
      rw [range_add_one, fold_insert notMem_range_self, max_comm]
    have hmin_le : min M (u n) ≤ ∑ j ∈ range n, min (u j) (u n) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [M, hu 0 Nat.zero_lt_one]
      · have hne : (range n).Nonempty := nonempty_range_iff.2 hn.ne'
        obtain ⟨j₀, hj₀, hM⟩ : ∃ j₀ ∈ range n, M = u j₀ := by
          have hMle : ∀ k ∈ range n, u k ≤ M := fun k hk ↦
            (Finset.le_fold_max (u k)).2 (Or.inr ⟨k, hk, le_rfl⟩)
          obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (range n) u hne
          refine ⟨j₀, hj₀, le_antisymm ?_ (hMle j₀ hj₀)⟩
          have : M ≤ max 0 (u j₀) := by
            refine (Finset.fold_max_le _).2 ⟨le_max_left _ _, fun k hk ↦ ?_⟩
            exact (hmax k hk).trans (le_max_right _ _)
          rwa [max_eq_right (hu j₀ (Nat.lt_succ_of_lt (mem_range.1 hj₀)))] at this
        rw [hM]
        exact Finset.single_le_sum (fun j hj ↦ le_min (hu j (Nat.lt_succ_of_lt (mem_range.1 hj)))
          (hu n (Nat.lt_succ_self n))) hj₀
    rw [hfold, sum_range_succ, sum_range_succ]
    have hmaxmin : max M (u n) + min M (u n) = M + u n := max_add_min M (u n)
    linarith

/-! ### Step 1: independence of `{τ_s < h}` and `X_{1,s}` -/

/-- The event `{N_a(h) ≥ m + 1}` (the `(m + 1)`-th pull of arm `a` occurs before round `h`) equals
the disjoint union over `t < h` of `{A_t = a ∧ N_a(t) = m}`. -/
lemma pullCount_ge_succ_iff_exists {α Ω : Type*} [DecidableEq α] (A : ℕ → Ω → α) (a : α)
    (m h : ℕ) (ω : Ω) :
    m + 1 ≤ pullCount A a h ω ↔ ∃ t < h, A t ω = a ∧ pullCount A a t ω = m := by
  induction h with
  | zero => simp
  | succ h ih =>
    constructor
    · intro hle
      by_cases ha : A h ω = a
      · rw [pullCount_add_one, ite_eq_left ha] at hle
        rcases lt_or_eq_of_le (Nat.le_of_succ_le_succ hle) with hlt | heq
        · obtain ⟨t, ht, hAt, hpc⟩ := ih.1 hlt
          exact ⟨t, Nat.lt_succ_of_lt ht, hAt, hpc⟩
        · exact ⟨h, Nat.lt_succ_self h, ha, heq.symm⟩
      · rw [pullCount_add_one, ite_eq_right ha] at hle
        obtain ⟨t, ht, hAt, hpc⟩ := ih.1 hle
        exact ⟨t, Nat.lt_succ_of_lt ht, hAt, hpc⟩
    · rintro ⟨t, ht, hAt, hpc⟩
      have h1 : m + 1 ≤ pullCount A a (t + 1) ω := by
        rw [pullCount_add_one, ite_eq_left hAt, hpc]
      exact h1.trans (pullCount_mono a (Nat.succ_le_of_lt ht) ω)

section ArraySteps

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
  [Nonempty α] [StandardBorelSpace α]

/-- [INC-P004, proof of Theorem `thm:counter`, Step 1] In the array model, the `(m + 1)`-th reward
`ω.2 m a` of arm `a` is independent of the indicator of `{N_a(h) ≥ m + 1}` (`{τ_{m+1} < h}`):
the event is the disjoint union over `t < h` of `{A_t = a, N_a(t) = m}`, each determined by
`truncRow a m`. -/
lemma indepFun_snd_apply_pullCount_ge (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (a : α) (m h : ℕ) :
    (fun ω : ProbSpace α ℝ ↦ ω.2 m a) ⟂ᵢ[arrayMeasure ν]
      ({ω : ProbSpace α ℝ | m + 1 ≤ pullCount (action alg) a h ω}).indicator (fun _ ↦ (1 : ℝ)) := by
  have hind_eq : ({ω : ProbSpace α ℝ | m + 1 ≤ pullCount (action alg) a h ω}).indicator
      (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ((∑ t ∈ range h,
        ({ω : ProbSpace α ℝ | action alg t ω = a ∧ pullCount (action alg) a t ω = m}).indicator
          (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) := by
    ext ω
    by_cases hmem : m + 1 ≤ pullCount (action alg) a h ω
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨t₀, ht₀, hAt₀, hpc₀⟩ := (pullCount_ge_succ_iff_exists (action alg) a m h ω).1 hmem
      have huniq : ∀ t ∈ range h, t ≠ t₀ →
          ¬ (action alg t ω = a ∧ pullCount (action alg) a t ω = m) := by
        intro t _ hne ⟨hAt, hpct⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : pullCount (action alg) a (t + 1) ω ≤ pullCount (action alg) a t₀ ω :=
            pullCount_mono a (Nat.succ_le_of_lt hlt) ω
          rw [pullCount_add_one, ite_eq_left hAt, hpct, hpc₀] at this
          omega
        · have : pullCount (action alg) a (t₀ + 1) ω ≤ pullCount (action alg) a t ω :=
            pullCount_mono a (Nat.succ_le_of_lt hgt) ω
          rw [pullCount_add_one, ite_eq_left hAt₀, hpct, hpc₀] at this
          omega
      rw [Finset.sum_eq_single t₀ (fun t ht hne ↦ Set.indicator_of_notMem (huniq t ht hne) _)
        (fun hnot ↦ absurd (mem_range.2 ht₀) hnot),
        Set.indicator_of_mem (show action alg t₀ ω = a ∧ pullCount (action alg) a t₀ ω = m
          from ⟨hAt₀, hpc₀⟩), Nat.cast_one]
    · rw [Set.indicator_of_notMem hmem]
      symm
      rw [Nat.cast_eq_zero]
      refine Finset.sum_eq_zero fun t ht ↦ Set.indicator_of_notMem (fun h' ↦ hmem ?_) _
      exact (pullCount_ge_succ_iff_exists (action alg) a m h ω).2
        ⟨t, mem_range.1 ht, h'.1, h'.2⟩
  rw [hind_eq]
  have : Countable α := Finite.to_countable
  refine (indepFun_snd_apply_truncRow ν a m).of_measurable_right ?_
  refine measurable_from_top.comp ?_
  exact Finset.measurable_sum (range h) fun t _ ↦
    measurable_indicator_action_eq_and_pullCount_eq alg a m t

/-! ### Step 2: frozen index on two arms with `ν a₂ = δ_0` -/

/-- [INC-P004, proof of Theorem `thm:counter`, Step 2] On a two-arm array-model run where IMED
minimizes the index at every round, arm `a₁` rewards are at most `1`, and arm `a₂` rewards are `0`:
if `m + 1 ≤ N_{a₁}(h)` (with `h = T / 2`) and `-(ω.2 m a₁) ≥ m`, then
`min (-(ω.2 m a₁) / e) (T / 2) ≤ N_{a₂}(T)`. -/
lemma min_div_exp_le_pullCount_of_jump {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (hα : ∀ a, a = a₁ ∨ a = a₂)
    {alg : Algorithm Unit α ℝ} {ω : ProbSpace α ℝ}
    (hω : ∀ n b, imedIndex n (hist alg ω n) (action alg n ω) ≤ imedIndex n (hist alg ω n) b)
    (hle1 : ∀ l, ω.2 l a₁ ≤ 1) (hzero2 : ∀ l, ω.2 l a₂ = 0)
    {T m : ℕ} (hm : m + 1 ≤ pullCount (action alg) a₁ (T / 2) ω)
    (hjump : (m : ℝ) ≤ -ω.2 m a₁) :
    min (-ω.2 m a₁ / Real.exp 1) ((T : ℝ) / 2) ≤ (pullCount (action alg) a₂ T ω : ℝ) := by
  have : Fintype α := Fintype.ofFinite α
  have hcard : Fintype.card α = 2 := by
    have huniv : (Finset.univ : Finset α) = {a₁, a₂} := by
      ext a; simp [hα a]
    rw [Fintype.card, huniv, Finset.card_pair h12]
  set y := -ω.2 m a₁
  rcases le_or_gt y 0 with hy0 | hypos
  · exact (min_le_left _ _).trans (le_trans (div_nonpos_of_nonpos_of_nonneg hy0
      (Real.exp_pos 1).le) (Nat.cast_nonneg _))
  obtain ⟨τ, hτh, hAτ, hpcτ⟩ :=
    (pullCount_ge_succ_iff_exists (action alg) a₁ m (T / 2) ω).1 hm
  have hpcτ1 : pullCount (action alg) a₁ (τ + 1) ω = m + 1 := by
    rw [pullCount_add_one, ite_eq_left hAτ, hpcτ]
  set S := (Ico (τ + 1) T).filter fun t ↦ action alg t ω = a₁
  by_cases hS : S.Nonempty
  · -- First round `t₀ > τ` at which arm `a₁` is pulled again
    set t₀ := S.min' hS
    have ht₀S : t₀ ∈ S := Finset.min'_mem S hS
    have ht₀_range : τ + 1 ≤ t₀ ∧ t₀ < T := mem_Ico.1 (mem_filter.1 ht₀S).1
    have hAt₀ : action alg t₀ ω = a₁ := (mem_filter.1 ht₀S).2
    have hno1 : ∀ t, τ + 1 ≤ t → t < t₀ → action alg t ω ≠ a₁ := fun t h1 h2 hA ↦
      not_lt.2 (Finset.min'_le S t (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2.trans ht₀_range.2⟩, hA⟩)) h2
    -- `N_{a₁}(t₀) = m + 1`
    have hpc1_t₀ : pullCount (action alg) a₁ t₀ ω = m + 1 := by
      have hdiff : ∀ k, τ + 1 + k ≤ t₀ →
          pullCount (action alg) a₁ (τ + 1 + k) ω = m + 1 := by
        intro k
        induction k with
        | zero => intro _; simpa using hpcτ1
        | succ k ih =>
          intro hk
          rw [show τ + 1 + (k + 1) = (τ + 1 + k) + 1 by omega, pullCount_add_one,
            ite_eq_right (hno1 _ (by omega) (by omega))]
          exact ih (by omega)
      simpa [Nat.add_sub_of_le ht₀_range.1] using hdiff (t₀ - (τ + 1)) (by omega)
    -- `t₀ ≥ 2`: otherwise `τ = 0` and `t₀ = 1`, contradicting `pullCount_card_eq_one`
    have ht₀_ge2 : 2 ≤ t₀ := by
      by_contra hlt
      have hτ0 : τ = 0 := by omega
      have ht₀1 : t₀ = 1 := by omega
      have h2 := pullCount_card_eq_one hω a₁
      rw [hcard] at h2
      have : pullCount (action alg) a₁ 2 ω = 2 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, pullCount_add_one, ite_eq_left (ht₀1 ▸ hAt₀),
          show (1 : ℕ) = 0 + 1 from rfl, pullCount_add_one, ite_eq_left (hτ0 ▸ hAτ),
          pullCount_zero]
        rfl
      omega
    have hpc2_pos : 1 ≤ pullCount (action alg) a₂ t₀ ω := by
      have h2 := pullCount_card_eq_one hω a₂
      rw [hcard] at h2
      exact h2 ▸ pullCount_mono a₂ ht₀_ge2 ω
    -- Means at round `t₀`: `m̂_2 = 0` and `m̂_1 ≤ 0`, so `m̂⋆ = 0`
    have hm2 : empMean' t₀ (hist alg ω t₀) a₂ = 0 := by
      rw [empMean'_hist_eq]
      simp [hzero2]
    have hm1 : empMean' t₀ (hist alg ω t₀) a₁ ≤ 0 := by
      rw [empMean'_hist_eq, hpc1_t₀, sum_range_succ]
      have hsum : ∑ l ∈ range m, ω.2 l a₁ ≤ (m : ℝ) := by
        calc ∑ l ∈ range m, ω.2 l a₁ ≤ ∑ _l ∈ range m, (1 : ℝ) :=
              Finset.sum_le_sum fun l _ ↦ hle1 l
          _ = m := by simp
      refine div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hbest : imedBestMean t₀ (hist alg ω t₀) = 0 := by
      rw [imedBestMean]
      refine le_antisymm (ciSup_le fun a ↦ ?_) ?_
      · rcases hα a with rfl | rfl
        · exact hm1
        · exact hm2.le
      · rw [← hm2]
        exact le_ciSup (Set.finite_range _).bddAbove a₂
    -- `I_2(t₀) = log N_2(t₀)`
    have hI2 : imedIndex t₀ (hist alg ω t₀) a₂ =
        ((Real.log (pullCount (action alg) a₂ t₀ ω) : ℝ) : EReal) := by
      have hne : pullCount' t₀ (hist alg ω t₀) a₂ ≠ 0 := by
        rw [← pullCount_action_eq]; omega
      rw [imedIndex_of_leader hne (by rw [hm2, hbest]), ← pullCount_action_eq]
    -- `D_1(t₀) = 𝒦_inf(ν̂_{1,m+1}, 0)` whether or not `a₁` is also a leader
    set Phat := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ l ∈ range (m + 1), Measure.dirac (ω.2 l a₁)
    have hD1 : imedDiv t₀ (hist alg ω t₀) a₁ = dInf semiBoundedLaws Phat 0 := by
      rw [imedDiv, hbest]
      by_cases hlead : empMean' t₀ (hist alg ω t₀) a₁ = 0
      · rw [ite_eq_left hlead]
        symm
        have hPhat : Phat ∈ semiBoundedLaws :=
          empirical_mem_semiBoundedLaws (Nat.succ_pos m) fun l _ ↦ hle1 l
        have hmean0 : ∫ x, id x ∂Phat = 0 := by
          have hs0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
          rw [integral_smul_measure,
            integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
          simp only [integral_dirac, id, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          rw [inv_mul_eq_div]
          simpa [empMean'_hist_eq, hpc1_t₀] using hlead
        exact (kinf_eq_zero_or_top hPhat).1 (Or.inr ⟨hmean0, zero_lt_one⟩)
      · rw [ite_eq_right hlead, imedKinf_hist_eq_dInf alg ω (by omega) (fun l _ ↦ hle1 l) 0,
          hpc1_t₀]
    -- `log (y / e) ≤ I_1(t₀) ≤ I_2(t₀) = log N_2(t₀)`
    have hD1_ne : dInf semiBoundedLaws Phat 0 ≠ ⊤ :=
      (kinf_empirical_dual zero_lt_one (Nat.succ_pos m) (fun l _ ↦ hle1 l)).1
    have hjump_ineq := jump_index_le (s := m + 1) (Nat.succ_pos m) (x := fun l ↦ ω.2 l a₁)
      hypos (fun l _ ↦ hle1 l) (by simp [y])
    have hI1_ge : ((Real.log (y / Real.exp 1) : ℝ) : EReal) ≤ imedIndex t₀ (hist alg ω t₀) a₁ := by
      have hne : pullCount' t₀ (hist alg ω t₀) a₁ ≠ 0 := by
        rw [← pullCount_action_eq]; omega
      rw [imedIndex, ite_eq_right hne, ← pullCount_action_eq, hpc1_t₀, hD1,
        ← ENNReal.ofReal_toReal hD1_ne, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
        ← EReal.coe_add, EReal.coe_le_coe_iff, Real.log_div hypos.ne' (Real.exp_pos 1).ne',
        Real.log_exp]
      exact hjump_ineq
    have hle_I : imedIndex t₀ (hist alg ω t₀) a₁ ≤ imedIndex t₀ (hist alg ω t₀) a₂ := by
      simpa [hAt₀] using hω t₀ a₂
    have hlog_le : Real.log (y / Real.exp 1) ≤ Real.log (pullCount (action alg) a₂ t₀ ω) :=
      EReal.coe_le_coe_iff.1 ((hI1_ge.trans hle_I).trans_eq hI2)
    have hye_le : y / Real.exp 1 ≤ (pullCount (action alg) a₂ t₀ ω : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by exact_mod_cast hpc2_pos)).1 hlog_le
    refine (min_le_left _ _).trans (hye_le.trans ?_)
    exact_mod_cast pullCount_mono a₂ ht₀_range.2.le ω
  · -- Arm `a₁` is never pulled in `[τ + 1, T)`: every such round pulls arm `a₂`
    have hall2 : ∀ t ∈ Ico (τ + 1) T, action alg t ω = a₂ := fun t ht ↦ by
      rcases hα (action alg t ω) with h | h
      · exact absurd ⟨t, mem_filter.2 ⟨ht, h⟩⟩ hS
      · exact h
    have hpc2_ge : T - (τ + 1) ≤ pullCount (action alg) a₂ T ω := by
      calc T - (τ + 1) = (Ico (τ + 1) T).card := (Nat.card_Ico _ _).symm
        _ = ∑ _t ∈ Ico (τ + 1) T, 1 := by simp
        _ = ∑ t ∈ Ico (τ + 1) T, if action alg t ω = a₂ then 1 else 0 :=
            Finset.sum_congr rfl fun t ht ↦ by rw [ite_eq_left (hall2 t ht)]
        _ ≤ ∑ t ∈ range T, if action alg t ω = a₂ then 1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht ↦ mem_range.2 (mem_Ico.1 ht).2) (fun _ _ _ ↦ by positivity)
        _ = pullCount (action alg) a₂ T ω := by
            simp [pullCount, Finset.sum_boole]
    refine (min_le_right _ _).trans ?_
    have hτ1 : τ + 1 ≤ T / 2 := hτh
    have h2 : T / 2 ≤ T - (τ + 1) := by omega
    have hT2 : (T : ℝ) / 2 ≤ (T - (τ + 1) : ℕ) := by
      have : (T : ℕ) ≤ 2 * (T - (τ + 1)) := by omega
      have : (T : ℝ) ≤ 2 * ((T - (τ + 1) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact hT2.trans (by exact_mod_cast hpc2_ge)

/-! ### Step 3: dichotomy on arm-1 pulls in the first half -/

/-- [INC-P004, proof of Theorem `thm:counter`, Step 3] On two arms `{a₁, a₂}`, for any `T` with
`h = T / 2`, either `E N₂(T) ≥ (T - 1) / 8`, or for every `m < T / 4` we have
`P(N₁(h) ≥ m + 1) ≥ 1 / 2`. -/
lemma dichotomy_pullCount_half {a₁ a₂ : α} (h12 : a₁ ≠ a₂) (hα : ∀ a, a = a₁ ∨ a = a₂)
    (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    ((T : ℝ) - 1) / 8 ≤
        ∫ ω, (pullCount (action alg) a₂ T ω : ℝ) ∂(arrayMeasure ν) ∨
      ∀ m < T / 4, (1 / 2 : ℝ) ≤
        (arrayMeasure ν).real {ω | m + 1 ≤ pullCount (action alg) a₁ (T / 2) ω} := by
  have : Fintype α := Fintype.ofFinite α
  set h := T / 2
  set μ := arrayMeasure ν
  have hmeas2 : Measurable (fun ω : ProbSpace α ℝ ↦ (pullCount (action alg) a₂ h ω : ℝ)) :=
    measurable_from_top.comp (measurable_pullCount (measurable_action alg) a₂ h)
  have hint2 : Integrable (fun ω : ProbSpace α ℝ ↦ (pullCount (action alg) a₂ h ω : ℝ)) μ :=
    (integrable_const (h : ℝ)).mono' hmeas2.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast pullCount_le a₂ h ω)
  have hint2T : Integrable (fun ω : ProbSpace α ℝ ↦ (pullCount (action alg) a₂ T ω : ℝ)) μ :=
    (integrable_const (T : ℝ)).mono'
      (measurable_from_top.comp
        (measurable_pullCount (measurable_action alg) a₂ T)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast pullCount_le a₂ T ω)
  set A := {ω : ProbSpace α ℝ | (h : ℝ) / 2 < (pullCount (action alg) a₂ h ω : ℝ)}
  have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hmeas2
  by_cases hcase : (1 / 2 : ℝ) < μ.real A
  · left
    have hmarkov : (h : ℝ) / 2 * μ.real A ≤
        ∫ ω, (pullCount (action alg) a₂ h ω : ℝ) ∂μ := by
      calc (h : ℝ) / 2 * μ.real A
          = ∫ ω, A.indicator (fun _ ↦ (h : ℝ) / 2) ω ∂μ := by
              rw [integral_indicator_const _ hA_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, (pullCount (action alg) a₂ h ω : ℝ) ∂μ := by
              refine integral_mono ((integrable_const _).indicator hA_meas) hint2 fun ω ↦ ?_
              by_cases hωA : ω ∈ A
              · rw [Set.indicator_of_mem hωA]; exact hωA.le
              · rw [Set.indicator_of_notMem hωA]; exact Nat.cast_nonneg _
    have hmono : ∫ ω, (pullCount (action alg) a₂ h ω : ℝ) ∂μ ≤
        ∫ ω, (pullCount (action alg) a₂ T ω : ℝ) ∂μ :=
      integral_mono hint2 hint2T fun ω ↦ by
        exact_mod_cast pullCount_mono a₂ (Nat.div_le_self T 2) ω
    have hT1 : ((T : ℝ) - 1) / 2 ≤ (h : ℝ) := by
      have : T ≤ 2 * h + 1 := by omega
      have : (T : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h4 : (h : ℝ) / 4 ≤ (h : ℝ) / 2 * μ.real A := by
      have : (0 : ℝ) ≤ (h : ℝ) / 2 := by positivity
      nlinarith
    linarith
  · right
    intro m hm
    have hsum : ∀ ω : ProbSpace α ℝ,
        pullCount (action alg) a₁ h ω + pullCount (action alg) a₂ h ω = h := fun ω ↦ by
      have huniv : (Finset.univ : Finset α) = {a₁, a₂} := by ext a; simp [hα a]
      have := sum_pullCount (A := action alg) (t := h) (ω := ω)
      rwa [huniv, Finset.sum_pair h12] at this
    have hsub : Aᶜ ⊆ {ω : ProbSpace α ℝ | m + 1 ≤ pullCount (action alg) a₁ h ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, A] at hω ⊢
      have h12sum : (pullCount (action alg) a₁ h ω : ℝ) +
          (pullCount (action alg) a₂ h ω : ℝ) = (h : ℝ) := by exact_mod_cast hsum ω
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (h : ℝ) / 2 := by
        have : 2 * (m + 1) ≤ h := by omega
        have : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast this
        linarith
      exact_mod_cast (by linarith : ((m + 1 : ℕ) : ℝ) ≤ (pullCount (action alg) a₁ h ω : ℝ))
    have hAc : (1 / 2 : ℝ) ≤ μ.real Aᶜ := by
      rw [probReal_compl_eq_one_sub hA_meas]
      linarith
    exact hAc.trans (measureReal_mono hsub)

/-- Expected pull counts in `trajMeasure` equal expected pull counts in `arrayMeasure`. -/
lemma integral_pullCount_eq_arrayMeasure (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (a : α) (T : ℕ) :
    ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) =
      ∫ ω, (pullCount (action alg) a T ω : ℝ) ∂(arrayMeasure ν) := by
  have : Countable α := Finite.to_countable
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (measurable_from_top.comp
        (measurable_pullCount hseq.measurable_action a T)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (measurable_from_top.comp
        (measurable_pullCount (measurable_action alg) a T)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [hseq.lintegral_pullCount_eq_arrayMeasure alg ν a T]

omit [Finite α] [DecidableEq α] [Nonempty α] [StandardBorelSpace α] in
/-- If `ν a = δ_0`, then along almost every array-model run every entry of row `a` is `0`. -/
lemma ae_rewards_eq_zero_of_dirac_zero {ν : Kernel α ℝ} [IsMarkovKernel ν] {a : α}
    (ha : ν a = Measure.dirac 0) :
    ∀ᵐ ω : ProbSpace α ℝ ∂(arrayMeasure ν), ∀ l, ω.2 l a = 0 := by
  rw [ae_all_iff]
  intro l
  have hlaw := hasLaw_snd_apply_arrayMeasure ν l a
  exact ae_of_ae_map hlaw.aemeasurable
    (hlaw.map_eq.symm ▸ ha ▸ (ae_dirac_iff (measurableSet_singleton 0)).2 rfl)

end ArraySteps

/-! ### Theorem `thm:counter`(i) (`counter_power`) -/

/-- For an integrable real random variable `X ∼ P`, `T * P(X ≤ -e T / 2) → 0` as `T → ∞`. -/
lemma tendsto_mul_tail_zero {P : Measure ℝ} [IsProbabilityMeasure P] (hP : Integrable id P) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * P.real (Set.Iic (-(Real.exp 1 * (T : ℝ) / 2)))) atTop (𝓝 0) := by
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) P := hP.abs
  have hlim_int : Tendsto (fun T : ℕ ↦
      ∫ x, (Set.Iic (-(Real.exp 1 * (T : ℝ) / 2))).indicator (fun x : ℝ ↦ |x|) x ∂P)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |x|) ?_ ?_ hint_abs ?_
    · exact .of_forall fun T ↦
        (measurable_abs.indicator measurableSet_Iic).aestronglyMeasurable
    · exact .of_forall fun T ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ abs_nonneg _) x
    · refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
      have hev : ∀ᶠ T : ℕ in atTop, -(Real.exp 1 * (T : ℝ) / 2) < x := by
        have hT : Tendsto (fun T : ℕ ↦ Real.exp 1 * (T : ℝ) / 2) atTop atTop :=
          (Tendsto.const_mul_atTop (Real.exp_pos 1) tendsto_natCast_atTop_atTop).atTop_div_const
            two_pos
        filter_upwards [hT.eventually_gt_atTop (-x)] with T hT
        linarith
      filter_upwards [hev] with T hT
      exact (Set.indicator_of_notMem (not_le.2 hT) _).symm
  have hup : Tendsto (fun T : ℕ ↦ (2 / Real.exp 1) *
      ∫ x, (Set.Iic (-(Real.exp 1 * (T : ℝ) / 2))).indicator (fun x : ℝ ↦ |x|) x ∂P)
      atTop (𝓝 0) := by
    simpa using hlim_int.const_mul (2 / Real.exp 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (.of_forall fun T ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    (.of_forall fun T ↦ ?_)
  set c := Real.exp 1 * (T : ℝ) / 2
  have hc : 0 ≤ c := by positivity
  have hle : c * P.real (Set.Iic (-c)) ≤
      ∫ x, (Set.Iic (-c)).indicator (fun x : ℝ ↦ |x|) x ∂P := by
    calc c * P.real (Set.Iic (-c))
        = ∫ x, (Set.Iic (-c)).indicator (fun _ ↦ c) x ∂P := by
            rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, (Set.Iic (-c)).indicator (fun x : ℝ ↦ |x|) x ∂P := by
            refine integral_mono ((integrable_const c).indicator measurableSet_Iic)
              (hint_abs.indicator measurableSet_Iic) fun x ↦ ?_
            by_cases hx : x ∈ Set.Iic (-c)
            · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
              exact (le_neg.2 hx).trans (neg_le_abs x)
            · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hT_eq : (T : ℝ) * P.real (Set.Iic (-c)) =
      (2 / Real.exp 1) * (c * P.real (Set.Iic (-c))) := by
    simp only [c]; field_simp
  rw [hT_eq]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- [INC-P004, Theorem `thm:counter`(i)] On `{a₁, a₂}` with `ν a₂ = δ_0`, `ν a₁ = P ∈ 𝒮` of mean
in `(0, 1)`, and lower tail `P(X ≤ -y) ≥ κ y^(-q)` (`1 < q < 2`), there is `T₀` (independent of
the tie rule) such that every IMED learner satisfies `E N₂(T) ≥ κ 2^q / (64 e^q) T^(2 - q)` for
every `T ≥ T₀`.

The hypotheses `hm0`, `hm1`, `_hq2` and `_hy₀` are not used in the proof (`nolint unusedArguments`:
the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem counter_power {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {a₁ a₂ : α} (h12 : a₁ ≠ a₂)
    (hα : ∀ a, a = a₁ ∨ a = a₂)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (h1 : ν a₁ ∈ Incognita.StochasticBandits.semiBoundedLaws)
    (hm0 : 0 < ∫ x, id x ∂(ν a₁)) (hm1 : ∫ x, id x ∂(ν a₁) < 1)
    (h2 : ν a₂ = MeasureTheory.Measure.dirac 0)
    {q κ y₀ : ℝ} (hq1 : 1 < q) (_hq2 : q < 2) (hκ : 0 < κ) (_hy₀ : 0 < y₀)
    (htail : ∀ y, y₀ ≤ y → κ * y ^ (-q) ≤ (ν a₁).real (Set.Iic (-y))) :
    ∃ T₀ : ℕ, ∀ alg : Learning.Algorithm Unit α ℝ, Incognita.StochasticBandits.IsIMED alg →
      ∀ T : ℕ, T₀ ≤ T →
        κ * 2 ^ q / (64 * Real.exp q) * (T : ℝ) ^ (2 - q) ≤
          ∫ ω, (Learning.pullCount Learning.IT.action a₂ T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) := by
  have : Fintype α := Fintype.ofFinite α
  have : DiscreteMeasurableSpace α := inferInstance
  have : StandardBorelSpace α := inferInstance
  have : Nonempty α := ⟨a₁⟩
  -- Thresholds depending only on `ν a₁`, `q`, `κ`, `y₀` (uniform in `alg`)
  have h1_prob : IsProbabilityMeasure (ν a₁) := h1.1
  have htail0 := tendsto_mul_tail_zero h1.2.2
  obtain ⟨T₁, hT₁⟩ :=
    eventually_atTop.1 (htail0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2)))
  set C := κ * 2 ^ q / (64 * Real.exp q)
  have hCpos : 0 < C := by positivity
  have hrpow0 : Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ (-(q - 1))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < q - 1)).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul C
  obtain ⟨T₂, hT₂⟩ :=
    eventually_atTop.1 (hrpow0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  set T₃ := ⌈2 * y₀ / Real.exp 1⌉₊
  refine ⟨max 8 (max T₁ (max T₂ T₃)), fun alg halg T hT ↦ ?_⟩
  have hT8 : 8 ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT2 : T₂ ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have hT3 : T₃ ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  rw [integral_pullCount_eq_arrayMeasure alg ν a₂ T]
  -- Dichotomy of Step 3
  rcases dichotomy_pullCount_half h12 hα alg ν T with hcase1 | hcase2
  · -- Case 1: `E N₂(T) ≥ (T - 1) / 8 ≥ T / 16 ≥ C * T^(2 - q)`
    have hC_le : C * (T : ℝ) ^ (-(q - 1)) ≤ 1 / 16 := (hT₂ T hT2).le
    have hpow_eq : (T : ℝ) ^ (2 - q) = (T : ℝ) ^ (-(q - 1)) * (T : ℝ) := by
      rw [← Real.rpow_add_one hTpos.ne']
      congr 1; ring
    have h16 : (T : ℝ) / 16 ≤ ((T : ℝ) - 1) / 8 := by
      have : (8 : ℝ) ≤ T := by exact_mod_cast hT8
      linarith
    calc C * (T : ℝ) ^ (2 - q) = (C * (T : ℝ) ^ (-(q - 1))) * (T : ℝ) := by rw [hpow_eq]; ring
      _ ≤ (1 / 16) * (T : ℝ) := mul_le_mul_of_nonneg_right hC_le hTpos.le
      _ = (T : ℝ) / 16 := by ring
      _ ≤ ((T : ℝ) - 1) / 8 := h16
      _ ≤ _ := hcase1
  · -- Case 2: `P(N₁(h) ≥ m + 1) ≥ 1 / 2` for every `m < g = T / 4`
    set h := T / 2
    set g := T / 4
    set c := Real.exp 1 * (T : ℝ) / 2
    set μ := arrayMeasure ν
    set p := (ν a₁).real (Set.Iic (-c))
    set A : ℕ → Set (ProbSpace α ℝ) := fun m ↦ {ω | m + 1 ≤ pullCount (action alg) a₁ h ω}
    set B : ℕ → Set (ProbSpace α ℝ) := fun m ↦ {ω | ω.2 m a₁ ≤ -c}
    set E : ℕ → Set (ProbSpace α ℝ) := fun m ↦ A m ∩ B m
    set u : ℕ → ProbSpace α ℝ → ℝ := fun m ω ↦ (E m).indicator (fun _ ↦ (1 : ℝ)) ω
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
      measurableSet_le measurable_const (measurable_pullCount (measurable_action alg) a₁ h)
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
      measurableSet_le ((measurable_pi_apply a₁).comp ((measurable_pi_apply m).comp measurable_snd))
        measurable_const
    have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦ (hA_meas m).inter (hB_meas m)
    have hu_int : ∀ m, Integrable (u m) μ := fun m ↦
      (integrable_const (1 : ℝ)).indicator (hE_meas m)
    have hmin_int : ∀ j m, Integrable (fun ω ↦ min (u j ω) (u m ω)) μ := fun j m ↦
      (hu_int j).inf (hu_int m)
    have hpc2_int : Integrable (fun ω : ProbSpace α ℝ ↦ (pullCount (action alg) a₂ T ω : ℝ)) μ :=
      (integrable_const (T : ℝ)).mono'
        (measurable_from_top.comp
          (measurable_pullCount (measurable_action alg) a₂ T)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast pullCount_le a₂ T ω)
    have hνS : ∀ a, ν a ∈ semiBoundedLaws := fun a ↦ by
      rcases hα a with rfl | rfl
      · exact h1
      · rw [h2]; exact dirac_mem_semiBoundedLaws zero_le_one
    -- Pathwise lower bound from Step 2 and Lemma `lem:pairs`
    have h_ae : ∀ᵐ ω ∂μ,
        ((T : ℝ) / 2) * ((∑ m ∈ range g, u m ω) -
            ∑ m ∈ range g, ∑ j ∈ range m, min (u j ω) (u m ω)) ≤
          (pullCount (action alg) a₂ T ω : ℝ) := by
      filter_upwards [ae_imedIndex_le_arrayMeasure halg ν, ae_rewards_le_one_arrayMeasure hνS,
        ae_rewards_eq_zero_of_dirac_zero h2] with ω hω hle1 hzero2
      have hpairs := sum_sub_sum_min_le_fold_max (fun m ↦ u m ω) g
        (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      refine (mul_le_mul_of_nonneg_left hpairs (by positivity)).trans ?_
      by_cases hex : ∃ m ∈ range g, ω ∈ E m
      · obtain ⟨m, hm, hωE⟩ := hex
        have hfold_le : (range g).fold max 0 (fun m ↦ u m ω) ≤ 1 :=
          (Finset.fold_max_le 1).2 ⟨zero_le_one, fun k _ ↦ by
            by_cases hk : ω ∈ E k <;> simp [u, hk]⟩
        have hge : (T : ℝ) / 2 ≤ (pullCount (action alg) a₂ T ω : ℝ) := by
          have hm_lt : (m : ℝ) < (T : ℝ) / 4 := by
            have : 4 * m < T := by have := mem_range.1 hm; omega
            have : (4 : ℝ) * (m : ℝ) < (T : ℝ) := by exact_mod_cast this
            linarith
          have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          have hjump : (m : ℝ) ≤ -ω.2 m a₁ := by
            have hB : ω.2 m a₁ ≤ -c := hωE.2
            have : (T : ℝ) / 4 ≤ c := by simp only [c]; nlinarith
            linarith
          have hstep2 := min_div_exp_le_pullCount_of_jump h12 hα hω
            (fun l ↦ hle1 l a₁) hzero2 hωE.1 hjump
          have hc_div : (T : ℝ) / 2 ≤ -ω.2 m a₁ / Real.exp 1 := by
            rw [le_div_iff₀ (Real.exp_pos 1)]
            have hB : ω.2 m a₁ ≤ -c := hωE.2
            simp only [c] at hB
            linarith
          exact (le_min hc_div le_rfl).trans hstep2
        calc ((T : ℝ) / 2) * (range g).fold max 0 (fun m ↦ u m ω)
            ≤ ((T : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hfold_le (by positivity)
          _ = (T : ℝ) / 2 := mul_one _
          _ ≤ (pullCount (action alg) a₂ T ω : ℝ) := hge
      · push Not at hex
        have hfold0 : (range g).fold max 0 (fun m ↦ u m ω) ≤ 0 :=
          (Finset.fold_max_le 0).2 ⟨le_rfl, fun k hk ↦ by
            simp only [u, Set.indicator_of_notMem (hex k hk), le_rfl]⟩
        calc ((T : ℝ) / 2) * (range g).fold max 0 (fun m ↦ u m ω)
            ≤ ((T : ℝ) / 2) * 0 := mul_le_mul_of_nonneg_left hfold0 (by positivity)
          _ = 0 := mul_zero _
          _ ≤ (pullCount (action alg) a₂ T ω : ℝ) := Nat.cast_nonneg _
    -- Integrate the pathwise bound
    have hint_lhs : Integrable (fun ω ↦
        ((T : ℝ) / 2) * ((∑ m ∈ range g, u m ω) -
            ∑ m ∈ range g, ∑ j ∈ range m, min (u j ω) (u m ω))) μ :=
      ((integrable_finsetSum _ fun m _ ↦ hu_int m).sub
        (integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦
          hmin_int j m)).const_mul _
    have hE_ge : ((T : ℝ) / 2) * ((∑ m ∈ range g, ∫ ω, u m ω ∂μ) -
        ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ) ≤
        ∫ ω, (pullCount (action alg) a₂ T ω : ℝ) ∂μ := by
      have h1 := integral_mono_ae hint_lhs hpc2_int h_ae
      rwa [integral_const_mul, integral_sub (integrable_finsetSum _ fun m _ ↦ hu_int m)
          (integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦ hmin_int j m),
        integral_finsetSum _ fun m _ ↦ hu_int m,
        integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦ hmin_int j m,
        Finset.sum_congr rfl fun m _ ↦ integral_finsetSum _ fun j _ ↦ hmin_int j m] at h1
    have hBval : ∀ k, μ.real (B k) = p := fun k ↦ by
      rw [measureReal_def, show p = ((ν a₁) (Set.Iic (-c))).toReal from rfl,
        show B k = (fun ω : ProbSpace α ℝ ↦ ω.2 k a₁) ⁻¹' Set.Iic (-c) from rfl,
        ← Measure.map_apply (by fun_prop) measurableSet_Iic,
        (hasLaw_snd_apply_arrayMeasure ν k a₁).map_eq]
    -- Lower bound on each single term `∫ u m ≥ p / 2` (Steps 1 and 3)
    have hsingle : ∀ m ∈ range g, p / 2 ≤ ∫ ω, u m ω ∂μ := fun m hm ↦ by
      have hind := indepFun_snd_apply_pullCount_ge alg ν a₁ m h
      have hpreA : ((A m).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1} = A m := by
        ext ω; simp [Set.indicator_apply]
      have hinter : μ.real (B m ∩ A m) = μ.real (B m) * μ.real (A m) := by
        have h' := hind.measure_inter_preimage_eq_mul (Set.Iic (-c)) {1}
          measurableSet_Iic (measurableSet_singleton 1)
        change μ (B m ∩ ((A m).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1}) =
          μ (B m) * μ (((A m).indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1}) at h'
        rw [hpreA] at h'
        simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h'
      have hInt : ∫ ω, u m ω ∂μ = μ.real (E m) := by
        simpa [u] using integral_indicator_const (1 : ℝ) (μ := μ) (hE_meas m)
      rw [hInt, show E m = B m ∩ A m from Set.inter_comm _ _, hinter, hBval m]
      have hAm := hcase2 m (mem_range.1 hm)
      have hp0 : 0 ≤ p := measureReal_nonneg
      nlinarith
    -- Upper bound on each pair term `∫ min (u j) (u m) ≤ p ^ 2`
    have hpair : ∀ m ∈ range g, ∀ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ ≤ p ^ 2 := by
      intro m _ j hj
      have hne : j ≠ m := (mem_range.1 hj).ne
      have hle_ind : ∀ ω, min (u j ω) (u m ω) ≤ (B j ∩ B m).indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω
        by_cases hω : ω ∈ B j ∩ B m
        · rw [Set.indicator_of_mem hω]
          refine (min_le_left _ _).trans ?_
          by_cases hjE : ω ∈ E j <;> simp [u, hjE]
        · rw [Set.indicator_of_notMem hω]
          rcases not_and_or.1 hω with hnj | hnm
          · have : u j ω = 0 := Set.indicator_of_notMem (s := E j) (fun h' ↦ hnj h'.2) _
            rw [this, min_eq_left (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
          · have : u m ω = 0 := Set.indicator_of_notMem (s := E m) (fun h' ↦ hnm h'.2) _
            rw [this, min_eq_right (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
      have h1 := integral_mono (hmin_int j m)
        ((integrable_const (1 : ℝ)).indicator ((hB_meas j).inter (hB_meas m))) hle_ind
      have hIntB : ∫ x, (B j ∩ B m).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real (B j ∩ B m) := by
        simpa using integral_indicator_const (1 : ℝ) (μ := μ) ((hB_meas j).inter (hB_meas m))
      rw [hIntB] at h1
      have hind := ((iIndepFun_snd_apply_prod_streamMeasure
            (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).indepFun
          (i := (j, a₁)) (j := (m, a₁)) (by simp [hne])).measure_inter_preimage_eq_mul
        (Set.Iic (-c)) (Set.Iic (-c)) measurableSet_Iic measurableSet_Iic
      change μ (B j ∩ B m) = μ (B j) * μ (B m) at hind
      have hindR : μ.real (B j ∩ B m) = μ.real (B j) * μ.real (B m) := by
        simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hind
      rw [hindR, hBval j, hBval m, ← sq] at h1
      exact h1
    -- Combine single and pair bounds (Bonferroni)
    have hsum_single : (g : ℝ) * p / 2 ≤ ∑ m ∈ range g, ∫ ω, u m ω ∂μ := by
      calc (g : ℝ) * p / 2 = ∑ _m ∈ range g, p / 2 := by simp; ring
        _ ≤ ∑ m ∈ range g, ∫ ω, u m ω ∂μ := Finset.sum_le_sum hsingle
    have hsum_pairs : ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ ≤
        (g : ℝ) ^ 2 * p ^ 2 / 2 := by
      have h1 : ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ ≤
          ∑ m ∈ range g, (m : ℝ) * p ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        calc ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ
            ≤ ∑ _j ∈ range m, p ^ 2 := Finset.sum_le_sum fun j hj ↦ hpair m hm j hj
          _ = (m : ℝ) * p ^ 2 := by simp
      have h2 : ∑ m ∈ range g, (m : ℝ) ≤ (g : ℝ) ^ 2 / 2 := by
        have hnat : 2 * ∑ m ∈ range g, m = g * (g - 1) := by
          rw [mul_comm, Finset.sum_range_id_mul_two]
        have hnat_le : 2 * ∑ m ∈ range g, m ≤ g * g := hnat ▸ Nat.mul_le_mul_left g (Nat.sub_le g 1)
        have hR : (2 : ℝ) * ∑ m ∈ range g, (m : ℝ) ≤ (g : ℝ) * (g : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hnat_le
        linarith [sq (g : ℝ)]
      calc ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ
          ≤ (∑ m ∈ range g, (m : ℝ)) * p ^ 2 := by rw [Finset.sum_mul]; exact h1
        _ ≤ ((g : ℝ) ^ 2 / 2) * p ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg p)
        _ = (g : ℝ) ^ 2 * p ^ 2 / 2 := by ring
    have hgp_le : (g : ℝ) * p ≤ 1 / 2 := by
      have hg4 : (g : ℝ) ≤ (T : ℝ) / 4 := by
        have : 4 * g ≤ T := by omega
        have : (4 : ℝ) * (g : ℝ) ≤ (T : ℝ) := by exact_mod_cast this
        linarith
      have hTp : (T : ℝ) * p ≤ 2 := (hT₁ T hT1).le
      have hp0 : 0 ≤ p := measureReal_nonneg
      nlinarith
    have hbonf : (g : ℝ) * p / 4 ≤
        (∑ m ∈ range g, ∫ ω, u m ω ∂μ) -
          ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ := by
      have hgp0 : 0 ≤ (g : ℝ) * p := mul_nonneg (Nat.cast_nonneg g) measureReal_nonneg
      have hsq : (g : ℝ) ^ 2 * p ^ 2 / 2 ≤ (g : ℝ) * p / 4 := by nlinarith
      linarith
    have hg8 : (T : ℝ) / 8 ≤ (g : ℝ) := by
      have : T ≤ 8 * g := by omega
      have : (T : ℝ) ≤ 8 * (g : ℝ) := by exact_mod_cast this
      linarith
    have hc_ge : y₀ ≤ c := by
      have hT3_le : 2 * y₀ / Real.exp 1 ≤ (T : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hT3)
      have := (div_le_iff₀ (Real.exp_pos 1)).1 hT3_le
      simp only [c]; linarith
    have hp_ge : κ * c ^ (-q) ≤ p := htail c hc_ge
    have hpow_c : (T : ℝ) ^ 2 * c ^ (-q) = (2 ^ q / Real.exp q) * (T : ℝ) ^ (2 - q) := by
      have hc_eq : c = (Real.exp 1 / 2) * (T : ℝ) := by simp only [c]; ring
      rw [hc_eq, Real.mul_rpow (by positivity) hTpos.le,
        Real.div_rpow (Real.exp_pos 1).le two_pos.le,
        ← Real.exp_mul, one_mul, Real.exp_neg, Real.rpow_neg two_pos.le]
      have hT2q : (T : ℝ) ^ (2 : ℕ) * (T : ℝ) ^ (-q) = (T : ℝ) ^ (2 - q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hTpos, Nat.cast_ofNat, sub_eq_add_neg]
      calc (T : ℝ) ^ 2 * ((Real.exp q)⁻¹ / (2 ^ q)⁻¹ * (T : ℝ) ^ (-q))
          = ((Real.exp q)⁻¹ / (2 ^ q)⁻¹) * ((T : ℝ) ^ (2 : ℕ) * (T : ℝ) ^ (-q)) := by ring
        _ = (2 ^ q / Real.exp q) * (T : ℝ) ^ (2 - q) := by
            rw [hT2q, div_inv_eq_mul, inv_mul_eq_div]
    calc C * (T : ℝ) ^ (2 - q)
        = κ / 64 * ((2 ^ q / Real.exp q) * (T : ℝ) ^ (2 - q)) := by simp only [C]; ring
      _ = (T : ℝ) ^ 2 * (κ * c ^ (-q)) / 64 := by rw [← hpow_c]; ring
      _ ≤ (T : ℝ) ^ 2 * p / 64 := by gcongr
      _ = ((T : ℝ) / 2) * (((T : ℝ) / 8) * p / 4) := by ring
      _ ≤ ((T : ℝ) / 2) * ((g : ℝ) * p / 4) := by gcongr
      _ ≤ ((T : ℝ) / 2) * ((∑ m ∈ range g, ∫ ω, u m ω ∂μ) -
            ∑ m ∈ range g, ∑ j ∈ range m, ∫ ω, min (u j ω) (u m ω) ∂μ) :=
            mul_le_mul_of_nonneg_left hbonf (by positivity)
      _ ≤ ∫ ω, (pullCount (action alg) a₂ T ω : ℝ) ∂μ := hE_ge

end Incognita.P004
