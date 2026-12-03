/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Run

/-! # P000: deterministic properties of a run of HY

Proofs of the frozen statements of [INC-P000] about every run of HY on every sequence of rewards
in `[0, 1]` (the appendix "Deterministic properties of HY"), with exactly the frozen types. A run
is a trajectory `(O, A, Y)` at an outcome `ω` whose every action is HY's rule applied to the
history (`hrun`). The proofs are those of the "almost every run" forms of
`Incognita.BatchedBandits.HY.Run` and `HY.Structure`, with `hrun` in place of
`hyAlg_ae_action_eq`:

* `one_le_pullCount_of_run`: every arm is pulled in batch 1, so every count at `t_ℓ`, `ℓ ≥ 1`,
  is at least `1`;
* `imed_round` (Lemma `lem:imedround`), from `HY.mul_toReal_imedKinf_add_lt` and
  `pullCount_le_max_of_forall`;
* `paced_rule_of_run`: the rule of the paced phase, with the statistics frozen at `t_ℓ`;
* `paced_service` (Lemma `lem:service`), from the queue lemmas `pullCount_le_max_target`,
  `pullCount_sub_le_target`, `backlog_le`, `target_sub_le_pullCount` and
  `card_le_card_filter_not_mem`, with the slow arrivals of `HY.two_mul_target_sub_le`.
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, Definition `def:hy-vocab`, "every arm is observed"] Along every run of HY on a grid
for `K = card α` arms, batch 1 pulls every arm, so every count at a batch end `t_ℓ`, `ℓ ≥ 1`, is
at least `1`. -/
lemma one_le_pullCount_of_run {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (g : Grid (Fintype.card α)) (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ) {Ω : Type*} (O : ℕ → Ω → Unit)
    (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : α) : 1 ≤ pullCount A c (g.t ℓ) ω := by
  obtain ⟨n, hn, hnext⟩ := hy_exists_next_eq w₀ β ωs θ γ g c
  have hA : A n ω = c := (hrun n).trans (hnext _)
  have h1 : pullCount A c (n + 1) ω = pullCount A c n ω + 1 := by
    rw [pullCount_add_one, ite_eq_left hA]
  have h2 : pullCount A c (n + 1) ω ≤ pullCount A c (g.t ℓ) ω :=
    pullCount_mono _ ((Nat.succ_le_of_lt hn).trans (g.strictMono.monotone hℓ)) _
  omega

/-- [INC-P000, Lemma `lem:imedround`] For every run of `HY(w₀, β, ω, ϑ, γ)` on rewards in
`[0, 1]` and `ℓ ≥ 1`: an arm `c ≠ ĉ_ℓ` pulled at an IMED round `t` of batch `ℓ + 1` has
`K̃_ℓ(c) < ∞` and `N_c(t - 1) K̃_ℓ(c) + x_ℓ² log N_c(t - 1) < x_ℓ² log t`
(`HY.imedKinf_imedArm_ne_top`, `HY.mul_toReal_imedKinf_add_lt`); if `K̃_ℓ(c) ≥ D > 0`, every
round `t'` of batch `ℓ + 1` with `t' ≤ s_ℓ` has `N_c(t') ≤ max(N_c(t_ℓ), 1 + x_ℓ² log t' / D)`
(`pullCount_le_max_of_forall`; such a `c` is not the leader, whose `K̃` is `0`). The hypotheses
`β ≥ 2`, `K ≥ 2` and those on `ω`, `ϑ`, `γ` are not used. -/
theorem imed_round {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (_hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (_hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (_hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ n : ℕ, g.batchOf n = ℓ + 1 → n + 1 ≤ g.imedEnd θ ℓ →
      A n ω ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) →
        Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (A n ω) ≠ ⊤ ∧
          (Learning.pullCount A (A n ω) n ω : ℝ) *
              (Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω)
                (g.t ℓ) (A n ω)).toReal +
            g.ratio ℓ ^ 2 * Real.log (Learning.pullCount A (A n ω) n ω) <
          g.ratio ℓ ^ 2 * Real.log ((n : ℝ) + 1)) ∧
    ∀ (c : α) (D : ℝ), 0 < D →
      ENNReal.ofReal D ≤
        Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) c →
      ∀ t' : ℕ, g.t ℓ < t' → t' ≤ g.t (ℓ + 1) → t' ≤ g.imedEnd θ ℓ →
        (Learning.pullCount A c t' ω : ℝ) ≤
          max (Learning.pullCount A c (g.t ℓ) ω : ℝ) (1 + g.ratio ℓ ^ 2 * Real.log t' / D) := by
  have hℓ0 : ℓ ≠ 0 := by omega
  have hN1 : ∀ c, 1 ≤ pullCount A c (g.t ℓ) ω :=
    one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun hℓ
  have hy0 : 0 < g.ratio ℓ ^ 2 := by
    have : 1 ≤ g.ratio ℓ ^ 2 := one_le_pow₀ (g.one_le_ratio _)
    linarith
  -- an IMED round `n` of batch `ℓ + 1` that pulls a non-leader
  have hround : ∀ n : ℕ, g.batchOf n = ℓ + 1 → n + 1 ≤ g.imedEnd θ ℓ →
      A n ω ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) →
        HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (A n ω) ≠ ⊤ ∧
          (pullCount A (A n ω) n ω : ℝ) *
              (HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) (A n ω)).toReal +
            g.ratio ℓ ^ 2 * Real.log (pullCount A (A n ω) n ω) <
          g.ratio ℓ ^ 2 * Real.log ((n : ℝ) + 1) := by
    intro n hb himed hne
    have hk1 : g.t ℓ ≤ n := (g.batchOf_eq_iff.mp hb).1
    have hA := hrun n
    rw [HY.next_of_imedPhase w₀ β ωs θ γ g hb hℓ0 himed] at hA
    have hfbk : ∀ i, (history O A Y n ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
    have hlead := HY.leader_history (O := O) (A := A) (Y := Y) (ω := ω) hk1 w₀
    have hpos : 0 < (HY.count (history O A Y n ω) (g.t ℓ)
        (HY.leader w₀ (history O A Y n ω) (g.t ℓ)) : ℝ) + w₀ := by
      rw [HY.count_history hk1]
      have : (1 : ℝ) ≤ pullCount A (HY.leader w₀ (history O A Y n ω) (g.t ℓ)) (g.t ℓ) ω := by
        exact_mod_cast hN1 _
      linarith
    have hne' : HY.imedArm w₀ (g.ratio ℓ ^ 2) (history O A Y n ω) (g.t ℓ) ≠
        HY.leader w₀ (history O A Y n ω) (g.t ℓ) := by
      rw [← hA, hlead]
      exact hne
    have hNk : 1 ≤ pullCount' n (history O A Y n ω)
        (HY.imedArm w₀ (g.ratio ℓ ^ 2) (history O A Y n ω) (g.t ℓ)) := by
      rw [← hA, ← pullCount_eq_pullCount']
      exact (hN1 _).trans (pullCount_mono _ hk1 _)
    have hk1' : 1 ≤ n := by
      have := g.two_le_t hℓ
      omega
    have hfin := HY.imedKinf_imedArm_ne_top hw₀ hy0 hfbk hpos hk1' hne' hNk
    have hlt := HY.mul_toReal_imedKinf_add_lt hw₀ hy0 hfbk hpos hk1' hne' hNk
    rw [← hA, ← pullCount_eq_pullCount', HY.imedKinf_history hk1] at hlt
    rw [← hA, HY.imedKinf_history hk1] at hfin
    exact ⟨hfin, hlt⟩
  refine ⟨hround, fun c D hD hDK t' ht'1 ht'2 ht'3 ↦ ?_⟩
  -- `c` is not the leader, whose IMED divergence is `0`
  have hc : c ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) := by
    rintro rfl
    have hfb : ∀ i, (history O A Y (g.t ℓ) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
    have hpos : 0 < (HY.count (history O A Y (g.t ℓ) ω) (g.t ℓ)
        (HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ)) : ℝ) + w₀ := by
      rw [HY.count_history le_rfl]
      have : (1 : ℝ) ≤ pullCount A (HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ)) (g.t ℓ) ω :=
        by exact_mod_cast hN1 _
      linarith
    rw [HY.imedKinf_leader hw₀ hfb hpos, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hDK
    linarith
  have hg : Monotone fun k : ℕ ↦ g.ratio ℓ ^ 2 * Real.log ((k : ℝ) + 1) := by
    intro k k' hkk'
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hy0.le
    exact_mod_cast Nat.add_le_add_right hkk' 1
  -- at each IMED round `k` pulling `c`, `N_c(k) D ≤ N_c(k) K̃_ℓ(c) < y_ℓ log (k + 1)`
  have h := pullCount_le_max_of_forall (A := A) (ω := ω) (c := c) hD hg ht'1.le
    (fun k hk1 hk2 hAk ↦ by
      have hb : g.batchOf k = ℓ + 1 := g.batchOf_eq_iff.mpr ⟨hk1, by omega⟩
      have himed : k + 1 ≤ g.imedEnd θ ℓ := by omega
      obtain ⟨hfin, hlt⟩ := hround k hb himed (by rw [hAk]; exact hc)
      rw [hAk] at hfin hlt
      have hDK' : D ≤ (HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) c).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hfin).mp hDK
      have hNk' : (1 : ℝ) ≤ pullCount A c k ω := by
        exact_mod_cast (hN1 c).trans (pullCount_mono _ hk1 _)
      have hlogN : 0 ≤ g.ratio ℓ ^ 2 * Real.log (pullCount A c k ω) :=
        mul_nonneg hy0.le (Real.log_nonneg hNk')
      have hmul : (pullCount A c k ω : ℝ) * D ≤ (pullCount A c k ω : ℝ) *
          (HY.imedKinf w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) c).toReal :=
        mul_le_mul_of_nonneg_left hDK' (by linarith)
      linarith)
  -- the bound at `t' - 1`, with `log ((t' - 1) + 1) = log t'`
  have hcast : g.ratio ℓ ^ 2 * Real.log (((t' - 1 : ℕ) : ℝ) + 1) =
      g.ratio ℓ ^ 2 * Real.log t' := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [hcast] at h
  exact h

/-- [INC-P000, Definition `def:hy`, (7), along a run] At a round `n` of the paced phase of batch
`ℓ + 1` (`ℓ ≥ 1`) of a run of HY, with the leader `ĉ_ℓ` and the targets `n_{ℓ,c}(n + 1)` frozen at
`t_ℓ`: a pulled arm other than `ĉ_ℓ` is below its target, and if `ĉ_ℓ` is pulled, no other arm
is (`HY.pullCount'_pacedArm_lt_target`, `HY.target_le_pullCount'_of_pacedArm_eq`). -/
lemma paced_rule_of_run {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {K : ℕ}
    (g : Grid K) (w₀ β : ℝ) (ωs θ γ : ℕ → ℝ) {Ω : Type*} (O : ℕ → Ω → Unit)
    (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = HY.next w₀ β ωs θ γ g n (history O A Y n ω)) {ℓ n : ℕ} (hℓ : ℓ ≠ 0)
    (hb : g.batchOf n = ℓ + 1) (hpaced : ¬ n + 1 ≤ g.imedEnd θ ℓ) :
    (A n ω ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) →
      pullCount A (A n ω) n ω <
        HY.target w₀ ((1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 * (if ℓ = 1 then g.logEnd 1 else
          HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2) (history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.t (ℓ - 1)) (g.netSize β ℓ) (g.netSize β (ℓ - 1))))
          (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log (n + 1)) (history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) (g.netSize β (ℓ + 1)) (A n ω)) ∧
    (A n ω = HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) →
      ∀ c, c ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) →
        HY.target w₀ ((1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 * (if ℓ = 1 then g.logEnd 1 else
          HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2) (history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.t (ℓ - 1)) (g.netSize β ℓ) (g.netSize β (ℓ - 1))))
          (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log (n + 1)) (history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) (g.netSize β (ℓ + 1)) c ≤ pullCount A c n ω) := by
  have hn : g.t ℓ ≤ n := (g.batchOf_eq_iff.mp hb).1
  have hA := hrun n
  rw [HY.next_of_pacedPhase w₀ β ωs θ γ g hb hℓ hpaced, HY.pacedThr_history w₀ β γ g hn] at hA
  have hlead := HY.leader_history (O := O) (A := A) (Y := Y) (ω := ω) hn w₀
  have htgt : ∀ thr c, HY.target w₀ thr (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log (n + 1))
      (history O A Y n ω) (g.t ℓ) (g.netSize β ℓ) (g.netSize β (ℓ + 1)) c =
      HY.target w₀ thr (ωs ℓ) (g.ratio ℓ ^ 2) (Real.log (n + 1))
      (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) (g.netSize β (ℓ + 1)) c :=
    fun thr c ↦ HY.target_history hn _ _ _ _ _ _ _ c
  constructor
  · intro hne
    rw [hA] at hne ⊢
    rw [← hlead] at hne
    have := HY.pullCount'_pacedArm_lt_target hne
    rw [← pullCount_eq_pullCount', htgt] at this
    exact this
  · intro heq c hc
    rw [hA, ← hlead] at heq
    rw [← hlead] at hc
    have := HY.target_le_pullCount'_of_pacedArm_eq heq hc
    rw [← pullCount_eq_pullCount', htgt] at this
    exact this

/-- [INC-P000, Lemma `lem:service`] For every run of `HY(w₀, β, ω, ϑ, γ)` on rewards in `[0, 1]`,
`ℓ ∈ Act`, the leader `L = ĉ_ℓ`, the threshold `h_ℓ` and the paced targets `n_{ℓ,c}` frozen at
`t_ℓ`, and the paced rounds `t ∈ (s_ℓ, t_(ℓ+1)]`, with `B = U_(ℓ+1) + K - 1`:
(a) `N_c(t) ≤ max(N_c(s_ℓ), n_{ℓ,c}(t))` for `c ≠ L` (`pullCount_le_max_target`), and `c` is
pulled at most `B` times in the paced phase (`pullCount_sub_le_target`);
(b) if `s_ℓ log s_ℓ ≥ 2(K - 1) U_(ℓ+1)`, the backlog is at most `max((K - 1) B - (t - s_ℓ), K - 1)`
(`backlog_le`, with the slow arrivals `HY.two_mul_target_sub_le`), and
`N_c(t) ≥ n_{ℓ,c}(t) - (K - 1)` once `t - s_ℓ ≥ (K - 1) B` (`target_sub_le_pullCount`);
(c) `L` is pulled at least `(t - s_ℓ) - (K - 1) B` times in `(s_ℓ, t]`
(`card_le_card_filter_not_mem`). The hypotheses `w₀ ≥ 0`, `β ≥ 2`, `ω` non-increasing,
`γ ∈ (0, 1/2]` and the rewards in `[0, 1]` are not used. -/
theorem paced_service {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {w₀ β : ℝ} (_hw₀ : 0 ≤ w₀) (_hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (_hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (_hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hact : g.imedEnd θ ℓ < g.t (ℓ + 1))
    (L : α) (hL : L = Incognita.BatchedBandits.HY.leader w₀
      (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ))
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1))))
    (tgt : α → ℕ → ℕ) (htgt : ∀ c t, tgt c t = Incognita.BatchedBandits.HY.target w₀ thr (ωs ℓ)
      (g.ratio ℓ ^ 2) (Real.log t) (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)
      (g.netSize β (ℓ + 1)) c) :
    (∀ c, c ≠ L →
      (∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        Learning.pullCount A c t ω ≤ max (Learning.pullCount A c (g.imedEnd θ ℓ) ω) (tgt c t)) ∧
      Learning.pullCount A c (g.t (ℓ + 1)) ω - Learning.pullCount A c (g.imedEnd θ ℓ) ω ≤
        g.netSize β (ℓ + 1) + Fintype.card α - 1) ∧
    (2 * ((Fintype.card α : ℝ) - 1) * g.netSize β (ℓ + 1) ≤
        (g.imedEnd θ ℓ : ℝ) * Real.log (g.imedEnd θ ℓ) →
      ∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
        (∑ c ∈ Finset.univ.erase L, (tgt c t - Learning.pullCount A c t ω) ≤
          max ((Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) -
            (t - g.imedEnd θ ℓ)) (Fintype.card α - 1)) ∧
        ((Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) ≤
            t - g.imedEnd θ ℓ →
          ∀ c, c ≠ L → tgt c t - (Fintype.card α - 1) ≤ Learning.pullCount A c t ω)) ∧
    ∀ t : ℕ, g.imedEnd θ ℓ < t → t ≤ g.t (ℓ + 1) →
      t - g.imedEnd θ ℓ - (Fintype.card α - 1) * (g.netSize β (ℓ + 1) + Fintype.card α - 1) ≤
        Learning.pullCount A L t ω - Learning.pullCount A L (g.imedEnd θ ℓ) ω := by
  have hℓ0 : ℓ ≠ 0 := by omega
  set σ := g.imedEnd θ ℓ with hσdef
  set T := g.t (ℓ + 1) with hTdef
  set B := g.netSize β (ℓ + 1) + Fintype.card α - 1 with hBdef
  set C := Finset.univ.erase L with hCdef
  have hC : C.card = Fintype.card α - 1 := Finset.card_erase_of_mem (Finset.mem_univ L)
  have hσℓ : g.t ℓ ≤ σ := g.t_le_imedEnd (hθ ℓ hℓ).1.le
  have htℓ : 2 ≤ g.t ℓ := g.two_le_t hℓ
  have hωy : 0 ≤ (1 + ωs ℓ) * g.ratio ℓ ^ 2 :=
    mul_nonneg (by linarith [(hωs ℓ hℓ).1]) (sq_nonneg _)
  -- the round `t - 1` of the paced phase
  have hround : ∀ t, σ < t → t ≤ T →
      g.batchOf (t - 1) = ℓ + 1 ∧ ¬ t - 1 + 1 ≤ σ ∧
      Real.log (((t - 1 : ℕ) : ℝ) + 1) = Real.log t := by
    intro t ht1 ht2
    refine ⟨g.batchOf_eq_iff.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  have hmono : ∀ c, MonotoneOn (tgt c) (Set.Icc σ T) := by
    intro c u hu v _ huv
    rw [htgt, htgt]
    refine HY.target_mono_logt hωy (Real.log_le_log ?_ (by exact_mod_cast huv)) _ _ _ _ c
    have : 2 ≤ u := htℓ.trans (hσℓ.trans hu.1)
    exact_mod_cast (show 0 < u by omega)
  have hBle : ∀ c t, tgt c t ≤ B := fun c t ↦ by
    have := HY.target_le (w₀ := w₀) (thr := thr) (ω' := ωs ℓ) (y := g.ratio ℓ ^ 2)
      (logt := Real.log t) (history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)
      (g.netSize β (ℓ + 1)) c
    rw [htgt]
    omega
  -- (rule) and (idle) of the queue lemmas
  have hrule : ∀ t, σ < t → t ≤ T → A (t - 1) ω ∈ C →
      pullCount A (A (t - 1) ω) (t - 1) ω < tgt (A (t - 1) ω) t := by
    intro t ht1 ht2 hmem
    obtain ⟨hb, hpaced, hlog⟩ := hround t ht1 ht2
    have hne : A (t - 1) ω ≠ L := Finset.ne_of_mem_erase hmem
    rw [hL] at hne
    have h1 := (paced_rule_of_run g w₀ β ωs θ γ O A Y ω hrun hℓ0 hb hpaced).1 hne
    rw [htgt, hthr, ← hlog]
    exact h1
  have hidle : ∀ t, σ < t → t ≤ T → A (t - 1) ω ∉ C → ∀ c ∈ C,
      tgt c t ≤ pullCount A c (t - 1) ω := by
    intro t ht1 ht2 hnot c hc
    obtain ⟨hb, hpaced, hlog⟩ := hround t ht1 ht2
    have heq : A (t - 1) ω = L := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    rw [hL] at heq
    have hcL : c ≠ HY.leader w₀ (history O A Y (g.t ℓ) ω) (g.t ℓ) := by
      rw [← hL]
      exact Finset.ne_of_mem_erase hc
    have h2 := (paced_rule_of_run g w₀ β ωs θ γ O A Y ω hrun hℓ0 hb hpaced).2 heq c hcL
    rw [htgt, hthr, ← hlog]
    exact h2
  have hrule1 : ∀ c, c ≠ L → ∀ t, σ < t → t ≤ T → A (t - 1) ω = c →
      pullCount A c (t - 1) ω < tgt c t := by
    intro c hc t ht1 ht2 hAc
    have := hrule t ht1 ht2 (by rw [hAc]; exact Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
    rwa [hAc] at this
  have hsub : ∀ c, c ≠ L → ∀ t, σ ≤ t → t ≤ T → pullCount A c t ω - pullCount A c σ ω ≤ B :=
    fun c hc t h1 h2 ↦
      pullCount_sub_le_target (hmono c) (fun t _ _ ↦ hBle c t) (hrule1 c hc) h1 h2
  refine ⟨fun c hc ↦ ⟨fun t h1 h2 ↦ pullCount_le_max_target (hmono c) (hrule1 c hc) h1.le h2,
    hsub c hc T hact.le le_rfl⟩, fun hσU t h1 h2 ↦ ?_, fun t h1 h2 ↦ ?_⟩
  · -- (b): the slow arrivals, then the backlog
    have hσ2 : 2 ≤ σ := htℓ.trans hσℓ
    have hk1 : 1 ≤ Fintype.card α - 1 := by omega
    have hσU' : 2 * ((Fintype.card α - 1 : ℕ) : ℝ) * g.netSize β (ℓ + 1) ≤ σ * Real.log σ := by
      rwa [Nat.cast_sub (by omega), Nat.cast_one]
    have harr : ∀ u t, σ ≤ u → u ≤ t → t ≤ T →
        2 * ∑ c ∈ C, (tgt c t - tgt c u) ≤ 2 * C.card + (t - u) := by
      intro u t hu hut _
      rw [hC]
      set k := Fintype.card α - 1 with hk
      have hper : ∀ c ∈ C, 2 * k * (tgt c t - tgt c u) ≤ 2 * k + (t - u) := by
        intro c _
        rw [htgt, htgt]
        exact HY.two_mul_target_sub_le hωy _ _ _ _ c hk1 hσ2 hσU' hu hut
      have hsum : k * (2 * ∑ c ∈ C, (tgt c t - tgt c u)) ≤ k * (2 * k + (t - u)) := by
        calc k * (2 * ∑ c ∈ C, (tgt c t - tgt c u))
            = ∑ c ∈ C, 2 * k * (tgt c t - tgt c u) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
          _ ≤ ∑ _c ∈ C, (2 * k + (t - u)) := Finset.sum_le_sum hper
          _ = k * (2 * k + (t - u)) := by rw [Finset.sum_const, hC, smul_eq_mul]
      exact Nat.le_of_mul_le_mul_left hsum (by omega)
    have hQ := backlog_le C (fun c _ ↦ hmono c) (fun c _ t _ _ ↦ hBle c t) hrule hidle harr
      h1.le h2
    rw [hC] at hQ
    refine ⟨hQ, fun hlong c hc ↦ ?_⟩
    have := target_sub_le_pullCount C (fun c _ ↦ hmono c) (fun c _ t _ _ ↦ hBle c t) hrule hidle
      harr h1.le h2 (by rwa [hC]) (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩)
    rwa [hC] at this
  · -- (c): the rounds of `(σ, t]` that pull no arm of `C` pull the leader
    have h := card_le_card_filter_not_mem C h1.le (B := B)
      fun c hc ↦ hsub c (Finset.ne_of_mem_erase hc) t h1.le h2
    have hfil : ((Finset.Ico σ t).filter fun u ↦ A u ω ∉ C) =
        (Finset.Ico σ t).filter fun u ↦ A u ω ∈ ({L} : Finset α) := by
      refine Finset.filter_congr fun u _ ↦ ?_
      simp [hCdef, Finset.mem_erase]
    rw [hfil, card_filter_mem_eq_sum {L} h1.le, Finset.sum_singleton, hC] at h
    exact h

end Incognita.P000
