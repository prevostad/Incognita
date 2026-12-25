/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.GoodBatch
public import Incognita.BatchedBandits.Queue
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014: the runs of TwoAhead

The pathwise lemmas of [INC-P014, Appendix `sec:pf-upper`] about a run of `TwoAhead`, whose levels
fit the grid from rank `i₀` (`TwoAhead.LevelFits`).

* `TwoAhead.leader_history`, `TwoAhead.target_history`: along a run, the leader and the targets of
  batch `ℓ + 1` are those of the history of length `t ℓ`.
* `TwoAhead.batch_rule`: at a round of batch `ℓ + 1`, either the pulled arm is below its target, or
  the leader is pulled and every arm has reached its target.
* `TwoAhead.net_le_pullCount_leader`, `TwoAhead.net_or_le_pullCount`: Lemma `lem:service`.
* `TwoAhead.pullCount_le_add_sum_add`: Lemma `lem:decomp`.
* `TwoAhead.target_le`: Lemma `lem:targets`.
-/

@[expose] public section

open Learning Finset Incognita.BatchedBandits Incognita.BatchedBandits.TwoAhead

open scoped ENNReal

namespace Incognita.P014.TwoAhead

variable {K : ℕ} {α Ω : Type*} [DecidableEq α] [Nonempty α]
  {e : Fin K ≃ α} {g : Grid K} {lev : ℕ → ℝ} {U : ℕ → ℕ}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- The leader `b_ℓ` of a history of length `n ≥ t ℓ` is that of the history of length `t ℓ`. -/
lemma leader_history {n ℓ : ℕ} (hn : g.t ℓ ≤ n) :
    leader e g U ℓ (history O A Y n ω) = leader e g U ℓ (history O A Y (g.t ℓ) ω) := by
  have h : HY.pseudoMean 0 (history O A Y n ω) (g.t ℓ) =
      HY.pseudoMean 0 (history O A Y (g.t ℓ) ω) (g.t ℓ) :=
    funext fun c ↦ HY.pseudoMean_history hn 0 c
  have h' : HY.count (history O A Y n ω) (g.t ℓ) = HY.count (history O A Y (g.t ℓ) ω) (g.t ℓ) :=
    funext fun c ↦ HY.count_history_eq hn c
  rw [leader, leader, bestSampled, bestSampled, h, h']

/-- The targets of batch `ℓ + 1` of a history of length `n ≥ t ℓ` are those of the history of
length `t ℓ`. -/
lemma target_history {n ℓ : ℕ} (hn : g.t ℓ ≤ n) (t : ℕ) (c : α) :
    target e g lev U ℓ (history O A Y n ω) t c =
      target e g lev U ℓ (history O A Y (g.t ℓ) ω) t c := by
  have h : kinfHat e g U ℓ (history O A Y n ω) c =
      kinfHat e g U ℓ (history O A Y (g.t ℓ) ω) c := by
    simp only [kinfHat, empKinf, leader_history hn, HY.pseudoMean_history hn,
      HY.pseudoKinf_history hn]
  have h' : IsRejected e g lev U ℓ (history O A Y n ω) c =
      IsRejected e g lev U ℓ (history O A Y (g.t ℓ) ω) c := by
    rw [IsRejected, IsRejected, leader_history hn, HY.count_history_eq hn, h]
  rw [target, target, h, h']

/-- The targets are at most `U_{ℓ+1}`. -/
lemma target_le_net {n : ℕ} (h : Hist Unit α ℝ n) (ℓ t : ℕ) (c : α) :
    target e g lev U ℓ h t c ≤ U (ℓ + 1) := by
  unfold target
  split_ifs
  exacts [min_le_left _ _, le_rfl]

section Batch

variable (hrun : ∀ n, A n ω = next e g lev U n (history O A Y n ω))

include hrun

/-- **The rule at a round of batch `ℓ + 1`** [INC-P014, Definition `def:algo`, (d)]: either the
pulled arm is not the leader and is below its target, or the leader is pulled and the other arms
have reached their targets. -/
lemma batch_rule {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {n : ℕ} (h1 : g.t ℓ ≤ n) (h2 : n < g.t (ℓ + 1)) :
    (A n ω ≠ leader e g U ℓ (history O A Y (g.t ℓ) ω) ∧ pullCount A (A n ω) n ω <
        target e g lev U ℓ (history O A Y (g.t ℓ) ω) (n + 1) (A n ω)) ∨
      (A n ω = leader e g U ℓ (history O A Y (g.t ℓ) ω) ∧
        ∀ c, c ≠ leader e g U ℓ (history O A Y (g.t ℓ) ω) →
          target e g lev U ℓ (history O A Y (g.t ℓ) ω) (n + 1) c ≤ pullCount A c n ω) := by
  have hb : g.batchOf n - 1 = ℓ := by rw [g.batchOf_eq_iff.mpr ⟨h1, h2⟩, Nat.add_sub_cancel]
  have hn : g.t 1 ≤ n := (g.strictMono.monotone hℓ).trans h1
  have hiff (c : α) : IsBelowTarget e g lev U ℓ (history O A Y n ω) c ↔
      c ≠ leader e g U ℓ (history O A Y (g.t ℓ) ω) ∧
      pullCount A c n ω < target e g lev U ℓ (history O A Y (g.t ℓ) ω) (n + 1) c := by
    rw [IsBelowTarget, leader_history h1, target_history h1, ← pullCount_eq_pullCount']
  by_cases hex : ∃ c, IsBelowTarget e g lev U (g.batchOf n - 1) (history O A Y n ω) c
  · have h := (next_of_exists e g lev U hn _ hex).1
    rw [hb, ← hrun n, hiff] at h
    exact Or.inl h
  · have h := next_of_forall_not e g lev U hn _ (not_exists.mp hex)
    rw [hb, ← hrun n, leader_history h1] at h
    refine Or.inr ⟨h, fun c hc ↦ ?_⟩
    have := not_exists.mp hex c
    rw [hb, hiff] at this
    exact not_lt.mp fun hlt ↦ this ⟨hc, hlt⟩

/-- [INC-P014, proof of Lemma `lem:service`] In a stretch `[s, t_{ℓ+1})` of batch `ℓ + 1`, the arms
other than the leader are pulled at most `(K - 1) U_{ℓ+1}` times. -/
private lemma sub_le_card_leader [Fintype α] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {s : ℕ} (hs : g.t ℓ ≤ s)
    (hs' : s ≤ g.t (ℓ + 1)) :
    (g.t (ℓ + 1) - s) - (Fintype.card α - 1) * U (ℓ + 1) ≤ ((Finset.Ico s (g.t (ℓ + 1))).filter
      fun n ↦ A n ω = leader e g U ℓ (history O A Y (g.t ℓ) ω)).card := by
  have h := card_le_card_filter_not_mem (A := A) (ω := ω)
    (univ.erase (leader e g U ℓ (history O A Y (g.t ℓ) ω))) hs' (B := U (ℓ + 1)) fun c hc ↦ by
      refine pullCount_sub_le_target (n := fun _ ↦ U (ℓ + 1)) monotoneOn_const
        (fun _ _ _ ↦ le_rfl) (fun t ht1 ht2 hA ↦ ?_) hs' le_rfl
      have h := (batch_rule hrun hℓ (n := t - 1) (by omega) (by omega)).resolve_right
        fun h ↦ Finset.ne_of_mem_erase hc (hA ▸ h.1)
      exact hA ▸ h.2.trans_le (target_le_net _ _ _ _)
  simpa [card_erase_of_mem] using h

variable [Finite α] {Δ X : ℝ} {i₀ : ℕ}

/-- [INC-P014, Lemma `lem:service`(i)] At the end of batch `ℓ + 1`, the leader `b_ℓ` has at least
`U_{ℓ+1}` pulls. -/
lemma net_le_pullCount_leader (hfit : LevelFits g lev U Δ X i₀)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ) :
    U (ℓ + 1) ≤ pullCount A (leader e g U ℓ (history O A Y (g.t ℓ) ω)) (g.t (ℓ + 1)) ω := by
  have := Fintype.ofFinite α
  have hlt : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone ℓ.le_succ
  have h1 := sub_le_card_leader hrun hℓ le_rfl hlt
  have h2 := card_filter_mem_eq_sum (A := A) (ω := ω)
    {leader e g U ℓ (history O A Y (g.t ℓ) ω)} hlt
  simp only [mem_singleton, sum_singleton] at h2
  have h3 := hfit.net_le_length ℓ hi
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 1 := ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  rw [hk, Nat.add_sub_cancel] at h1
  have hK : K = k + 1 := by rw [← hk, ← Fintype.card_congr e, Fintype.card_fin]
  have h4 : 2 * K * U (ℓ + 1) = 2 * (k * U (ℓ + 1)) + 2 * U (ℓ + 1) := by rw [hK]; ring
  omega

/-- [INC-P014, Lemma `lem:service`] At the end of batch `ℓ + 1`, an arm `c ≠ b_ℓ` has at least
`U_{ℓ+1}` pulls, or it was rejected at `t_ℓ` and has at least `(1 + ω_ℓ) h_{ℓ+1} / K̂_ℓ(c)`
pulls. -/
lemma net_or_le_pullCount (hfit : LevelFits g lev U Δ X i₀) (hin : IsInput g lev U)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hi : i₀ ≤ ℓ) {c : α}
    (hc : c ≠ leader e g U ℓ (history O A Y (g.t ℓ) ω)) :
    U (ℓ + 1) ≤ pullCount A c (g.t (ℓ + 1)) ω ∨
      (IsRejected e g lev U ℓ (history O A Y (g.t ℓ) ω) c ∧
        (1 + margin g lev ℓ) * lev (g.t (ℓ + 1)) /
          (kinfHat e g U ℓ (history O A Y (g.t ℓ) ω) c).toReal ≤
            pullCount A c (g.t (ℓ + 1)) ω) := by
  have := Fintype.ofFinite α
  have hU := hin.one_le_net (ℓ + 1) (by omega)
  have h3 := hfit.net_le_length ℓ hi
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 1 := ⟨_, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  have hK : K = k + 1 := by rw [← hk, ← Fintype.card_congr e, Fintype.card_fin]
  have h4 : 2 * K * U (ℓ + 1) = 2 * (k * U (ℓ + 1)) + 2 * U (ℓ + 1) := by rw [hK]; ring
  rw [h4] at h3
  -- a late round `n` where the leader is pulled
  have h1 := sub_le_card_leader hrun hℓ (s := g.t (ℓ + 1) - (k * U (ℓ + 1) + 1)) (by omega)
    (Nat.sub_le _ _)
  rw [hk, Nat.add_sub_cancel] at h1
  obtain ⟨n, hn⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) h1)
  obtain ⟨hn, hA⟩ := mem_filter.mp hn
  obtain ⟨hn1, hn2⟩ := mem_Ico.mp hn
  have h5 := ((batch_rule hrun hℓ (by omega) hn2).resolve_left fun h ↦ h.1 hA).2 c hc
  have h6 : pullCount A c n ω ≤ pullCount A c (g.t (ℓ + 1)) ω := pullCount_mono _ hn2.le _
  by_cases hrej : IsRejected e g lev U ℓ (history O A Y (g.t ℓ) ω) c
  swap
  · rw [target, ite_eq_right hrej] at h5
    exact Or.inl (h5.trans h6)
  rw [target, ite_eq_left hrej] at h5
  set κ := (kinfHat e g U ℓ (history O A Y (g.t ℓ) ω) c).toReal
  set x := (1 + margin g lev ℓ) * lev (n + 1) / κ with hx
  rcases le_total (U (ℓ + 1)) (⌈x⌉₊ + 2) with h7 | h7
  · exact Or.inl ((min_eq_left h7 ▸ h5).trans h6)
  refine Or.inr ⟨hrej, ?_⟩
  rw [min_eq_right h7] at h5
  -- condition (C4)
  have h8 := hfit.level_le_of_near_end ℓ hi (n + 1) (by omega) (by omega)
    (by have : K * U (ℓ + 1) = k * U (ℓ + 1) + U (ℓ + 1) := by rw [hK]; ring
        omega)
  have hω : 0 ≤ margin g lev ℓ :=
    Real.rpow_nonneg (zero_le_one.trans (hin.one_le_level _ (g.strictMono.monotone hℓ))) _
  have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
  have h9 : x + 2 ≤ U (ℓ + 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr h7
    push_cast at h
    linarith [Nat.le_ceil x]
  have h10 : x + 2 ≤ pullCount A c (g.t (ℓ + 1)) ω := by
    have h := (Nat.cast_le (α := ℝ)).mpr (h5.trans h6)
    push_cast at h
    linarith [Nat.le_ceil x]
  have hU0 : (0 : ℝ) < U (ℓ + 1) := by exact_mod_cast hU
  calc (1 + margin g lev ℓ) * lev (g.t (ℓ + 1)) / κ
      ≤ (1 + margin g lev ℓ) * ((1 + 2 / (U (ℓ + 1) : ℝ)) * lev (n + 1)) / κ := by gcongr
    _ = x + 2 * (x / U (ℓ + 1)) := by rw [hx]; ring
    _ ≤ x + 2 * 1 := by
        gcongr
        rw [div_le_one hU0]
        linarith
    _ ≤ _ := by linarith

omit [Finite α] in
/-- [INC-P014, Lemma `lem:decomp`] Let `t_{i₁} ≤ t ≤ t_j`, `i₁ ≥ 1`, and let `M` be an upper bound
of the targets of `a` at the rounds `u ≤ t` of the batches `i + 1`, `i₁ ≤ i`, that `a` does not
lead. Then `N_a(t) ≤ t_{i₁} + ∑_{i₁ ≤ i < j} B_{i+1} 1(b_i = a) + M`. -/
lemma pullCount_le_add_sum_add {i₁ : ℕ} (hi₁ : 1 ≤ i₁) {j : ℕ} (hj : i₁ ≤ j) {a : α} {t M : ℕ}
    (hM : ∀ i, i₁ ≤ i → a ≠ leader e g U i (history O A Y (g.t i) ω) →
      ∀ u, g.t i < u → u ≤ g.t (i + 1) → u ≤ t →
        target e g lev U i (history O A Y (g.t i) ω) u a ≤ M) :
    ∀ s ≤ t, s ≤ g.t j → pullCount A a s ω ≤ g.t i₁ + ∑ i ∈ Finset.Ico i₁ j,
      (if leader e g U i (history O A Y (g.t i) ω) = a then g.t (i + 1) - g.t i else 0) + M := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro s _ hs
    have := pullCount_le (A := A) a s ω
    omega
  | succ j hj ih =>
    intro s hst hs
    rw [sum_Ico_succ_top hj]
    rcases le_or_gt s (g.t j) with hsj | hsj
    · exact (ih s hst hsj).trans (by omega)
    have h := ih (g.t j) (hsj.le.trans hst) le_rfl
    split_ifs with hL
    · have := pullCount_le_add_sub (A := A) (ω := ω) (c := a) hsj.le
      omega
    · have h1 := pullCount_le_max_target (A := A) (ω := ω) (c := a) (n := fun _ ↦ M) (σ := g.t j)
        (T := s) monotoneOn_const (fun u hu1 hu2 hA ↦ ?_) hsj.le le_rfl
      · omega
      have h2 := (batch_rule hrun (by omega) (n := u - 1) (by omega) (by omega)).resolve_right
        fun h ↦ hL (hA ▸ h.1).symm
      rw [hA, Nat.sub_add_cancel (by omega)] at h2
      exact h2.2.trans_le (hM j hj (Ne.symm hL) u hu1 (hu2.trans hs) (hu2.trans hst))

/-- [INC-P014, Lemma `lem:targets`] Let `ℓ ≥ i₀` and let `a` have a divergence `k ≥ 2 Δ²`. If
`a ≠ b_{ℓ+1}` and the estimates `K̂_{ℓ+1}(a)` and (if `a ≠ b_ℓ`) `K̂_ℓ(a)` are `k` up to the factors
`1 ± ω / 4`, then `a` is rejected at `t_{ℓ+1}` and its target at a round `u` of batch `ℓ + 2` is at
most `lev_u / k + 2 X^(1/3) lev_u^(2/3) / k + 3`. After a wrong estimate the target is at most
`U_{ℓ+2}` (`target_le_net`). -/
lemma target_le (hfit : LevelFits g lev U Δ X i₀) (hin : IsInput g lev U)
    (hΔ : 0 < Δ) {k : ℝ} (hk : 2 * Δ ^ 2 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hi : i₀ ≤ ℓ) {a : α}
    (ha : a ≠ leader e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω))
    (hG : ∀ j, j = ℓ ∨ j = ℓ + 1 → a ≠ leader e g U j (history O A Y (g.t j) ω) →
      kinfHat e g U j (history O A Y (g.t j) ω) a ≠ ⊤ ∧
      |(kinfHat e g U j (history O A Y (g.t j) ω) a).toReal - k| ≤ margin g lev j / 4 * k)
    {u : ℕ} (hu : g.t (ℓ + 1) < u) (hu' : u ≤ g.t (ℓ + 2)) :
    (target e g lev U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) u a : ℝ) ≤
      lev u / k + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / k + 3 := by
  have ht1 : g.t 1 ≤ g.t ℓ := g.strictMono.monotone hℓ
  have hmono : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone ℓ.le_succ
  have hl := hin.one_le_level _ ht1
  have hl' := hin.level_mono _ _ ht1 hmono
  have hlu := hin.one_le_level u (by omega)
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hω1 : margin g lev (ℓ + 1) ≤ margin g lev ℓ :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hl' (by norm_num)
  have hω0 : 0 < margin g lev (ℓ + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hωl : margin g lev ℓ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  obtain ⟨htop, hE⟩ := hG (ℓ + 1) (Or.inr rfl) ha
  set κ := kinfHat e g U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) a with hκdef
  set w := margin g lev (ℓ + 1)
  set w' := margin g lev ℓ
  have hκ : (1 - w / 4) * k ≤ κ.toReal := by linarith [(abs_le.mp hE).1]
  have hκ0 : 0 < κ.toReal := lt_of_lt_of_le (mul_pos (by linarith) hk0) hκ
  -- `a` is not open
  have hN : lev (g.t (ℓ + 1)) ≤ pullCount A a (g.t (ℓ + 1)) ω * κ.toReal := by
    have hnet : U (ℓ + 1) ≤ pullCount A a (g.t (ℓ + 1)) ω →
        lev (g.t (ℓ + 1)) ≤ pullCount A a (g.t (ℓ + 1)) ω * κ.toReal := fun h ↦ by
      have h1 := (hfit.le_net ℓ hi).trans (Nat.cast_le.mpr h)
      have h2 : 3 / 4 * (2 * Δ ^ 2) ≤ κ.toReal := by nlinarith
      calc lev (g.t (ℓ + 1)) ≤ 21 / 2 * lev (g.t (ℓ + 1)) := by linarith
        _ = 7 * lev (g.t (ℓ + 1)) / Δ ^ 2 * (3 / 4 * (2 * Δ ^ 2)) := by field_simp; ring
        _ ≤ _ := by gcongr
    by_cases hb : a = leader e g U ℓ (history O A Y (g.t ℓ) ω)
    · exact hnet (hb ▸ net_le_pullCount_leader hrun hfit hℓ hi)
    rcases net_or_le_pullCount hrun hfit hin hℓ hi hb with h | ⟨hrej, h⟩
    · exact hnet h
    obtain ⟨htop', hE'⟩ := hG ℓ (Or.inl rfl) hb
    have hκ'0 := ENNReal.toReal_pos
      (kinfHat_pos_of_isRejected e g lev U (by linarith) hrej).ne' htop'
    set κ' := (kinfHat e g U ℓ (history O A Y (g.t ℓ) ω) a).toReal
    have hκ' : κ' ≤ (1 + w' / 4) * k := by linarith [(abs_le.mp hE').2]
    have h1 : κ' ≤ (1 + w') * κ.toReal := by
      refine hκ'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hκ (by linarith)))
      rw [← mul_assoc]
      gcongr
      nlinarith
    calc lev (g.t (ℓ + 1)) = κ' * (lev (g.t (ℓ + 1)) / κ') := by field_simp
      _ ≤ (1 + w') * κ.toReal * (lev (g.t (ℓ + 1)) / κ') :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg (by linarith) hκ'0.le)
      _ = (1 + w') * lev (g.t (ℓ + 1)) / κ' * κ.toReal := by ring
      _ ≤ _ := by gcongr
  have hrej : IsRejected e g lev U (ℓ + 1) (history O A Y (g.t (ℓ + 1)) ω) a := by
    refine ⟨ha, ?_⟩
    rw [HY.count_history le_rfl, ← hκdef, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hN
  rw [target, ite_eq_left hrej, ← hκdef]
  have h1 : 0 ≤ (1 + w) * lev u / κ.toReal := by positivity
  have h2 : (1 + w) * lev u / κ.toReal ≤ (1 + 2 * w) * lev u / k := by
    rw [div_le_div_iff₀ hκ0 hk0]
    have h3 : (1 + w) * k ≤ (1 + 2 * w) * κ.toReal := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hκ (by linarith))
      rw [← mul_assoc]
      gcongr
      nlinarith
    calc (1 + w) * lev u * k = (1 + w) * k * lev u := by ring
      _ ≤ (1 + 2 * w) * κ.toReal * lev u := by gcongr
      _ = _ := by ring
  have h4 : ((min (U (ℓ + 1 + 1)) (⌈(1 + w) * lev u / κ.toReal⌉₊ + 2) : ℕ) : ℝ) ≤
      ⌈(1 + w) * lev u / κ.toReal⌉₊ + 2 := by exact_mod_cast min_le_right _ _
  -- the margin, by (C1)
  have h5 : w * lev u ≤ X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) := by
    have hl1 : 0 < lev (g.t (ℓ + 1)) := by linarith
    have h6 : lev u ≤ X * lev (g.t (ℓ + 1)) :=
      (hin.level_mono _ _ (by omega) hu').trans (hfit.level_succ_le _ (by omega))
    have hX : 0 ≤ X := (pos_of_mul_pos_left (by linarith) hl1.le).le
    rw [show w = (lev (g.t (ℓ + 1)) ^ (1 / 3 : ℝ))⁻¹ from Real.rpow_neg hl1.le _,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hl1 _)]
    calc lev u = lev u ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ (X * lev (g.t (ℓ + 1))) ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) := by gcongr
      _ = _ := by rw [Real.mul_rpow hX hl1.le]; ring
  have h6 : (1 + 2 * w) * lev u / k ≤
      lev u / k + 2 * X ^ (1 / 3 : ℝ) * lev u ^ (2 / 3 : ℝ) / k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hk0.le
  linarith [(Nat.ceil_lt_add_one h1).le]

end Batch

end Incognita.P014.TwoAhead
