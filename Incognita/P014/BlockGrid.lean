/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.InformedFit

/-! # P014: grids with blocks of batches of one round

The grids of the proof of [INC-P014, Theorem `thm:units`, lower bound]. The paper adds the ends
`u + 1, …, u + k + 1` after each end `u` of a grid. Here each end `h_j` of a grid `h` is replaced by
the block `N h_j, N h_j + 1, …, N h_j + N - 1`: the factor `N` makes this sequence increasing for
every `h`, and changes the logarithms by `log N` only.

* `exists_blockGrid`: these grids; the block of `h_j` has the ranks `(j - 1) N + 1, …, j N`;
* `blockGrid_mem_groupedGridClass`: if `h ∈ 𝒢_X`, this grid is in `𝒢°_X`;
* `eventually_longEnd_blockGrid`: the ends `r_k` of large rank are the last ends of the blocks. -/

@[expose] public section

open Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

variable {K : ℕ}

/-! ### The ends `r_k` -/

/-- The rank of `r_{k+1}` is the first rank after that of `r_k` that is followed by a long batch. -/
lemma longRank_succ_eq {g : Grid K} (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) {k n : ℕ} (hk : 1 ≤ k)
    (hn : g.IsLongEnd n) (hkn : g.longRank k < n)
    (h : ∀ j, g.longRank k < j → j < n → ¬ g.IsLongEnd j) : g.longRank (k + 1) = n := by
  have hlt : g.longRank k < g.longRank (k + 1) :=
    Nat.nth_strictMono hg (show k - 1 < k + 1 - 1 by omega)
  refine le_antisymm ?_ (not_lt.1 fun h' ↦ h _ hlt h' (g.isLongEnd_longRank hg _))
  refine (Nat.isLeast_nth_of_infinite hg (k + 1 - 1)).2 ⟨hn, fun j hj ↦ ?_⟩
  exact ((Nat.nth_strictMono hg).monotone (show j ≤ k - 1 by omega)).trans_lt hkn

/-- The rank of `r_{k(ℓ)}` is the first rank from `ℓ` on that is followed by a long batch. -/
lemma longRank_groupIndex_eq {g : Grid K} (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) {ℓ n : ℕ}
    (hn : g.IsLongEnd n) (hℓn : ℓ ≤ n) (h : ∀ j, ℓ ≤ j → j < n → ¬ g.IsLongEnd j) :
    g.longRank (g.groupIndex ℓ) = n := by
  classical
  have h1 := g.strictMono.le_iff_le.1 (g.groupIndex_spec hg ℓ).2
  refine le_antisymm ?_ (not_lt.1 fun h' ↦ h _ h1 h' (g.isLongEnd_longRank hg _))
  have h2 : g.longRank (Nat.count g.IsLongEnd n + 1) = n := Nat.nth_count hn
  have h3 : g.groupIndex ℓ ≤ Nat.count g.IsLongEnd n + 1 :=
    Nat.sInf_le ⟨by omega, by rw [Grid.longEnd, h2]; exact g.strictMono.monotone hℓn⟩
  exact ((Nat.nth_strictMono hg).monotone (Nat.sub_le_sub_right h3 1)).trans_eq h2

/-! ### The block grid -/

/-- The grid whose ends are `N h_j + i`, `j ≥ 1`, `i < N`. -/
lemma exists_blockGrid (K : ℕ) {N : ℕ} (hN : 1 ≤ N) : ∃ B : Grid K → Grid K,
    ∀ h j i, i < N → (B h).t (j * N + i + 1) = N * h.t (j + 1) + i := by
  have hdiv (j i : ℕ) (hi : i < N) : (j * N + i) / N = j ∧ (j * N + i) % N = i :=
    (Nat.div_mod_unique hN).2 ⟨by ring, hi⟩
  let t : Grid K → ℕ → ℕ := fun h ℓ ↦
    if ℓ = 0 then 0 else N * h.t ((ℓ - 1) / N + 1) + (ℓ - 1) % N
  have ht (h : Grid K) (j i : ℕ) (hi : i < N) : t h (j * N + i + 1) = N * h.t (j + 1) + i := by
    simp [t, hdiv j i hi]
  refine ⟨fun h ↦ ⟨t h, rfl, strictMono_nat_of_lt_succ fun ℓ ↦ ?_, ?_⟩, ht⟩
  · rcases ℓ with _ | p
    · have h1 := ht h 0 0 hN
      have h2 := h.two_le_t_one
      simp only [zero_mul, zero_add, add_zero] at h1 ⊢
      rw [h1]
      exact Nat.mul_pos hN (by omega)
    · have hp : p = p / N * N + p % N := (Nat.div_add_mod' p N).symm
      have hi := Nat.mod_lt p hN
      have h1 := ht h (p / N) (p % N) hi
      rw [← hp] at h1
      rw [h1]
      rcases Nat.lt_or_ge (p % N + 1) N with h2 | h2
      · have h3 := ht h (p / N) (p % N + 1) h2
        rw [show p / N * N + (p % N + 1) + 1 = p + 1 + 1 by omega] at h3
        omega
      · have h3 := ht h (p / N + 1) 0 hN
        rw [show (p / N + 1) * N + 0 + 1 = p + 1 + 1 by rw [add_mul, one_mul]; omega] at h3
        rw [h3]
        have h4 : h.t (p / N + 1) + 1 ≤ h.t (p / N + 1 + 1) := h.strictMono (Nat.lt_succ_self _)
        have h5 := Nat.mul_le_mul_left N h4
        rw [mul_add] at h5
        omega
  · have h1 := ht h 0 0 hN
    simp only [zero_mul, zero_add, add_zero] at h1
    exact h.le_t_one.trans ((Nat.le_mul_of_pos_left _ hN).trans_eq h1.symm)

section Block

variable {N : ℕ} {h g : Grid K} {X : ℝ}

/-- What holds at every rank of every large block holds at every large rank. -/
lemma eventually_of_blocks (hN : 1 ≤ N) {P : ℕ → Prop}
    (hP : ∀ᶠ j in atTop, ∀ i < N, P (j * N + i + 1)) : ∀ᶠ ℓ in atTop, P ℓ := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_ge_atTop (j₀ * N + 1)] with ℓ hℓ
  have h1 := hj₀ ((ℓ - 1) / N) ((Nat.le_div_iff_mul_le hN).2 (by omega)) _ (Nat.mod_lt (ℓ - 1) hN)
  rwa [Nat.div_add_mod', Nat.sub_add_cancel (by omega)] at h1

/-- The logarithm of an end of a block: `log h_j ≤ log (N h_j + i) ≤ log (2 N) + log h_j`. -/
lemma log_block_mem (hN : 1 ≤ N) (h : Grid K) (j : ℕ) {i : ℕ} (hi : i < N) :
    h.logEnd (j + 1) ≤ Real.log ((N * h.t (j + 1) + i : ℕ) : ℝ) ∧
      Real.log ((N * h.t (j + 1) + i : ℕ) : ℝ) ≤ Real.log (2 * N) + h.logEnd (j + 1) := by
  have h0 := h.t_pos (ℓ := j + 1) (by omega)
  have h1 : 1 ≤ h.t (j + 1) := (h.two_le_t (by omega)).trans' one_le_two
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : h.t (j + 1) ≤ N * h.t (j + 1) + i :=
    (Nat.le_mul_of_pos_left _ hN).trans (Nat.le_add_right _ _)
  refine ⟨Real.log_le_log h0 (by exact_mod_cast h2), ?_⟩
  rw [Grid.logEnd, ← Real.log_mul (by positivity) h0.ne']
  refine Real.log_le_log (by exact_mod_cast h1.trans h2) ?_
  have h3 : N * h.t (j + 1) + i ≤ 2 * N * h.t (j + 1) := by nlinarith
  exact_mod_cast h3

variable (hN : 1 ≤ N) (hg : ∀ j i, i < N → g.t (j * N + i + 1) = N * h.t (j + 1) + i)

include hN hg

/-- The last end of a large block is followed by a batch much longer than its logarithm. -/
lemma eventually_long_block (hh : h ∈ gridClass K X) (M : ℝ) : ∀ᶠ j in atTop,
    M * Real.log (g.t ((j + 1) * N)) < (g.t ((j + 1) * N + 1) : ℝ) - g.t ((j + 1) * N) := by
  have h1 := (h.tendsto_length_succ_div_log hh.2).eventually_gt_atTop (2 * max M 0)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h1,
    (h.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop
      (Real.log (2 * N))] with j h2 h3
  have hL := h.logEnd_pos (ℓ := j + 1) (by omega)
  have h4 : g.t ((j + 1) * N) = N * h.t (j + 1) + (N - 1) := by
    rw [← hg j (N - 1) (by omega), add_mul]
    congr 1
    omega
  have h5 : g.t ((j + 1) * N + 1) = N * h.t (j + 1 + 1) := hg (j + 1) 0 hN
  have h6 := (log_block_mem hN h j (show N - 1 < N by omega)).2
  have h7 := (lt_div_iff₀ hL).1 h2
  have h8 : (1 : ℝ) ≤ (h.t (j + 1 + 1) : ℝ) - h.t (j + 1) := by
    have : h.t (j + 1) + 1 ≤ h.t (j + 1 + 1) := h.strictMono (Nat.lt_succ_self _)
    have : (h.t (j + 1) : ℝ) + 1 ≤ h.t (j + 1 + 1) := by exact_mod_cast this
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [Function.comp_apply] at h3
  rw [h4, h5]
  calc M * Real.log ((N * h.t (j + 1) + (N - 1) : ℕ) : ℝ)
      ≤ max M 0 * (2 * h.logEnd (j + 1)) :=
        mul_le_mul (le_max_left _ _) (by linarith) (Real.log_natCast_nonneg _) (le_max_right _ _)
    _ < (h.t (j + 1 + 1) : ℝ) - h.t (j + 1) := by linarith
    _ ≤ ((N * h.t (j + 1 + 1) : ℕ) : ℝ) - ((N * h.t (j + 1) + (N - 1) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hN]
        nlinarith

/-- From some rank on, the ends followed by a long batch are the last ends of the blocks. -/
lemma eventually_isLongEnd_iff (hh : h ∈ gridClass K X) :
    ∀ᶠ ℓ in atTop, g.IsLongEnd ℓ ↔ N ∣ ℓ := by
  refine eventually_of_blocks hN ?_
  filter_upwards [eventually_long_block hN hg hh 1, eventually_ge_atTop 1] with j h1 hj i hi
  rcases Nat.lt_or_ge (i + 1) N with h2 | h2
  · refine iff_of_false (fun h3 ↦ ?_) fun h3 ↦ ?_
    · have h4 := h3.2
      rw [show j * N + i + 1 + 1 = j * N + (i + 1) + 1 by ring, hg j i hi, hg j _ h2] at h4
      push_cast at h4
      have h5 : (3 : ℝ) ≤ N * h.t (j + 1) + i := by
        have h6 : 3 ≤ h.t (j + 1) :=
          (Nat.succ_le_succ h.two_le_t_one).trans (h.strictMono (show 1 < j + 1 by omega))
        exact_mod_cast h6.trans ((Nat.le_mul_of_pos_left _ hN).trans (Nat.le_add_right _ _))
      have h7 : 1 ≤ Real.log (N * h.t (j + 1) + i) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      linarith
    · rw [add_assoc, Nat.dvd_add_right (Dvd.intro_left j rfl)] at h3
      exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
  · have h3 : j * N + i + 1 = (j + 1) * N := by rw [add_mul]; omega
    rw [h3]
    exact iff_of_true ⟨Nat.mul_pos (by omega) hN, by simpa using h1⟩ (Dvd.intro_left _ rfl)

/-- If the rank of `r_k` is the last one of a large block, that of `r_{k+1}` is the last one of the
next block. -/
lemma eventually_longRank_blockGrid (hh : h ∈ gridClass K X) :
    {ℓ | g.IsLongEnd ℓ}.Infinite ∧ (∀ᶠ k in atTop, N ∣ g.longRank k ∧
      g.longRank (k + 1) = g.longRank k + N) ∧
    ∀ᶠ j in atTop, ∀ i ≤ 2, g.longRank (g.groupIndex (j * N + 1) + i) = (j + 1 + i) * N := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 (eventually_isLongEnd_iff hN hg hh)
  have hinf : {ℓ | g.IsLongEnd ℓ}.Infinite := Nat.frequently_atTop_iff_infinite.1
    (frequently_atTop.2 fun n ↦ ⟨(max L n) * N, (le_max_right L n).trans
      (Nat.le_mul_of_pos_right _ hN), (hL _ ((le_max_left L n).trans
        (Nat.le_mul_of_pos_right _ hN))).2 (Dvd.intro_left _ rfl)⟩)
  -- between two multiples of `N` there is no other one
  have hno (a j : ℕ) (h1 : a * N < j) (h2 : j < (a + 1) * N) : ¬ N ∣ j := by
    rintro ⟨b, rfl⟩
    rw [mul_comm N b] at h1 h2
    have := Nat.lt_of_mul_lt_mul_right h1
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  have hnext (k a : ℕ) (hk : 1 ≤ k) (ha : L ≤ a * N) (h1 : g.longRank k = a * N) :
      g.longRank (k + 1) = (a + 1) * N := by
    have h2 : a * N < (a + 1) * N := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self a) hN
    refine longRank_succ_eq hinf hk ((hL _ (by omega)).2 (Dvd.intro_left _ rfl)) (h1 ▸ h2)
      fun j h3 h4 ↦ ?_
    rw [h1] at h3
    rw [hL j (by omega)]
    exact hno a j h3 h4
  refine ⟨hinf, ?_, ?_⟩
  · filter_upwards [(g.tendsto_longRank hinf).eventually_ge_atTop L, eventually_ge_atTop 1]
      with k h1 h2
    have h3 := (hL _ h1).1 (g.isLongEnd_longRank hinf k)
    obtain ⟨a, ha⟩ := h3
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [mul_comm] at ha
    rw [hnext k a h2 (ha ▸ h1) ha, ha, add_mul, one_mul]
  · filter_upwards [eventually_ge_atTop L] with j hj i _
    have hjN (b : ℕ) : L ≤ (j + b) * N :=
      hj.trans ((Nat.le_add_right j b).trans (Nat.le_mul_of_pos_right _ hN))
    have h0 := (g.groupIndex_spec hinf (j * N + 1)).1
    induction i with
    | zero =>
      refine longRank_groupIndex_eq hinf ((hL _ (hjN 1)).2 (Dvd.intro_left _ rfl)) ?_
        fun b h1 h2 ↦ ?_
      · rw [add_zero, add_mul]; omega
      · rw [hL b (by have := hjN 0; rw [add_zero] at this; omega)]
        exact hno j b (by omega) h2
    | succ i ih =>
      rw [← add_assoc, hnext _ (j + 1 + i) (by omega) (by rw [add_assoc]; exact hjN _)
        (ih (by omega))]
      ring

/-- On the block grid of `h`, for the first end `N h_j` of a large block, `r_{k(ℓ)+2}` is the last
end `N h_{j+2} + N - 1` of the second next block. -/
lemma eventually_longEnd_blockGrid (hh : h ∈ gridClass K X) : ∀ᶠ j in atTop,
    g.longEnd (g.groupIndex (j * N + 1) + 2) = N * h.t (j + 3) + (N - 1) := by
  filter_upwards [(eventually_longRank_blockGrid hN hg hh).2.2] with j h1
  rw [Grid.longEnd, h1 2 le_rfl, ← hg (j + 2) (N - 1) (by omega)]
  congr 1
  rw [show j + 1 + 2 = j + 2 + 1 by ring, add_mul (j + 2)]
  omega

/-- [INC-P014, proof of Theorem `thm:units`, Steps 1 and 3] The block grid of a grid of `𝒢_X` is in
`𝒢°_X`. -/
lemma blockGrid_mem_groupedGridClass (hX : 1 ≤ X) (hh : h ∈ gridClass K X) :
    g ∈ groupedGridClass K X := by
  obtain ⟨hinf, hrank, -⟩ := eventually_longRank_blockGrid hN hg hh
  have hr := g.tendsto_longRank hinf
  -- `log t_ℓ ≤ b log t_{ℓ-1}` for `b > X`
  have hratio (b : ℝ) (hb : X < b) : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ b := by
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have h1 := TwoAhead.eventually_logEnd_succ_le_mul (eventually_ratio_le_of_mem_gridClass hh hb1)
    refine eventually_of_blocks hN ?_
    filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually
      ((tendsto_add_atTop_nat 1).eventually h1), (h.tendsto_logEnd_atTop.const_mul_atTop
        (sub_pos.2 hb2)).eventually_ge_atTop (Real.log (2 * N))] with j hj h2 h3 i hi
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1] at h2
    rw [g.ratio_of_two_le (by have := Nat.mul_pos (show 0 < j by omega) hN; omega),
      Nat.add_sub_cancel, div_le_iff₀ (g.logEnd_pos (by
        have := Nat.mul_pos (show 0 < j by omega) hN; omega))]
    have h5 : h.logEnd j ≤ h.logEnd (j + 1) := h.logEnd_monotone (Nat.le_succ j)
    have h7 : (b - b') * h.logEnd j ≤ (b - b') * h.logEnd (j + 1) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    rcases i with _ | i
    · -- the first end of a block, after the last end of the previous one
      have h4 := (log_block_mem hN h j hi).2
      have h6 := (log_block_mem hN h (j - 1) (show N - 1 < N by omega)).1
      rw [← hg _ _ hi] at h4
      rw [← hg _ _ (by omega : N - 1 < N), hj1, show (j - 1) * N + (N - 1) + 1 = j * N by
        conv_rhs => rw [← hj1, add_mul]
        omega] at h6
      calc g.logEnd (j * N + 0 + 1) ≤ Real.log (2 * N) + h.logEnd (j + 1) := h4
        _ ≤ (b - b') * h.logEnd j + b' * h.logEnd j := add_le_add h3 h2
        _ = b * h.logEnd j := by ring
        _ ≤ b * g.logEnd (j * N + 0) := mul_le_mul_of_nonneg_left h6 (by linarith)
    · -- two consecutive ends
      have h4 := (log_block_mem hN h j (show i < N by omega)).1
      rw [← hg _ _ (by omega : i < N)] at h4
      have h8 : g.logEnd (j * N + (i + 1) + 1) ≤
          Real.log (2 * N) + g.logEnd (j * N + (i + 1)) := by
        have h9 := g.t_pos (ℓ := j * N + i + 1) (by omega)
        have h10 := (g.two_le_t (ℓ := j * N + i + 1) (by omega)).trans' one_le_two
        rw [Grid.logEnd, Grid.logEnd, ← add_assoc (j * N), ← Real.log_mul (by positivity) h9.ne',
          show j * N + i + 1 + 1 = j * N + (i + 1) + 1 by ring, hg _ _ hi]
        have h11 := hg j i (by omega)
        refine Real.log_le_log (by
          have : 1 ≤ N * h.t (j + 1) + (i + 1) := by omega
          exact_mod_cast this) ?_
        have h12 : N * h.t (j + 1) + (i + 1) ≤ 2 * N * g.t (j * N + i + 1) := by
          rw [show N * h.t (j + 1) + (i + 1) = g.t (j * N + i + 1) + 1 by omega]
          nlinarith
        exact_mod_cast h12
      have h9 : 1 ≤ b' := hX.trans hb1.le
      have h10 : (b - b') * h.logEnd (j + 1) ≤ (b - b') * g.logEnd (j * N + (i + 1)) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h11 := le_mul_of_one_le_left (g.logEnd_nonneg (j * N + (i + 1))) h9
      linarith
  refine ⟨le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_, hinf, ?_, ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hb2.le
    filter_upwards [hratio b (EReal.coe_lt_coe_iff.1 hb1)] with ℓ hℓ
    exact EReal.coe_le_coe_iff.2 hℓ
  · refine tendsto_atTop.2 fun M ↦ ?_
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (eventually_long_block hN hg hh M)
    filter_upwards [hrank, hr.eventually_ge_atTop ((j₀ + 1) * N)] with k ⟨⟨a, ha⟩, _⟩ h2
    rw [mul_comm] at ha
    rw [ha] at h2
    have h3 := Nat.le_of_mul_le_mul_right h2 hN
    have h4 := hj₀ (a - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), ← ha] at h4
    exact (le_div_iff₀ (g.logEnd_pos (g.isLongEnd_longRank hinf k).1)).2 h4.le
  · have h1 : Tendsto (fun k ↦ ((N - 1 : ℕ) : ℝ) / g.logEnd (g.longRank k + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (g.tendsto_logEnd_atTop.comp ((tendsto_add_atTop_nat 1).comp hr))
    refine h1.congr' ?_
    filter_upwards [hrank] with k ⟨⟨a, ha⟩, h2⟩
    rw [mul_comm] at ha
    have h3 : g.t (a * N + 1) = N * h.t (a + 1) := hg a 0 hN
    have h4 := hg a (N - 1) (by omega)
    rw [show a * N + (N - 1) + 1 = a * N + N by omega] at h4
    rw [Grid.longEnd, h2, ha, h4, h3, Grid.logEnd, h3]
    push_cast
    ring

end Block

end Incognita.P014
