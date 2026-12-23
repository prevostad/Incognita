/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.BatchedBandits.HY.GoodBatch

/-! # P012: deterministic bounds on the counts of BSP

The pathwise lemmas of [INC-P012, Appendix `sec:pf-struct-upper`] about a run of `BSP(ε)`.

* `BSP.leader_history`, `BSP.isCertified_history`, `BSP.target_history`: along a run, the leader,
  the verdict and the targets of batch `ℓ + 1` are those of the history of length `t ℓ`.
* `BSP.batch_rule`: at a round of batch `ℓ + 1`, either the pulled arm is below its target, or the
  leader is pulled and no arm is below its target.
* `BSP.exists_idle_round`: a stretch of more than `K (K + U_{ℓ+1})` rounds of the batch has a round
  of the second kind.
* `bsp_batch_bounds`: [INC-P012, Lemma `lem:bsp-service`].
* `bsp_count_decomposition`: [INC-P012, Lemma `lem:bsp-decomp`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P012

namespace BSP

variable {K : ℕ} {α Ω : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  {Θ : Set (Kernel α ℝ)} {e : Fin K ≃ α} {ε : ℝ} {g : Grid K}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-! ### The statistics frozen at a batch end -/

omit [MeasurableSpace α] in
/-- The leader `ĉ_ℓ` of a history of length `n ≥ t ℓ` is that of the history of length `t ℓ`. -/
lemma leader_history {n ℓ : ℕ} (hn : g.t ℓ ≤ n) :
    BSP.leader e g ℓ (history O A Y n ω) = BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) := by
  have h : HY.pseudoMean 0 (history O A Y n ω) (g.t ℓ) =
      HY.pseudoMean 0 (history O A Y (g.t ℓ) ω) (g.t ℓ) :=
    funext fun c ↦ HY.pseudoMean_history hn 0 c
  simp only [BSP.leader, HY.IsWellSampled, HY.count_history_eq hn, h]
  congr
  funext c
  congr

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] in
lemma isBinary_history {n r : ℕ} (hn : r ≤ n) :
    BSP.IsBinary (history O A Y n ω) r ↔ ∀ i < r, Y i ω = 0 ∨ Y i ω = 1 :=
  ⟨fun h i hi ↦ h ⟨i, hi.trans_le hn⟩ hi, fun h i hi ↦ h i hi⟩

/-- The verdict at `t ℓ` of a history of length `n ≥ t ℓ` is that of the history of length `t ℓ`. -/
lemma isCertified_history {n ℓ : ℕ} (hn : g.t ℓ ≤ n) :
    BSP.IsCertified Θ e ε g ℓ (history O A Y n ω) ↔
      BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) := by
  simp only [BSP.isCertified_iff, BSP.testStat, leader_history hn, isBinary_history hn,
    isBinary_history le_rfl, HY.count_history_eq hn, HY.pseudoMean_history hn]

/-- The targets of batch `ℓ + 1` of a history of length `n ≥ t ℓ` are those of the history of
length `t ℓ`. -/
lemma target_history {n ℓ : ℕ} (hn : g.t ℓ ≤ n) (t : ℕ) (b : α) :
    BSP.target Θ e ε g ℓ (history O A Y n ω) t b =
      BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) t b := by
  have h : HY.pseudoMean 0 (history O A Y n ω) (g.t ℓ) =
      HY.pseudoMean 0 (history O A Y (g.t ℓ) ω) (g.t ℓ) :=
    funext fun c ↦ HY.pseudoMean_history hn 0 c
  have hC := isCertified_history (Θ := Θ) (e := e) (ε := ε) (O := O) (A := A) (Y := Y) (ω := ω) hn
  by_cases hc : BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω)
  · simp only [BSP.target, BSP.batchAllocation, hC.mpr hc, hc, leader_history hn, h]
  · rw [BSP.target, BSP.target, ite_eq_right (mt hC.mp hc), ite_eq_right hc]

/-! ### The targets -/

omit [Nonempty α] in
/-- An allocation is non-negative. -/
lemma allocation_nonneg [Nonempty α] (Θ : Set (Kernel α ℝ)) (σ : ℝ) (v : α → ℝ) (a : α) (ρ : ℝ)
    (b : α) : 0 ≤ BSP.allocation Θ σ v a ρ b := by
  unfold BSP.allocation
  split_ifs with h
  · exact h.choose_spec.1.1 b
  · exact le_rfl

/-- The targets are at most `K + U_{ℓ+1}`. -/
lemma target_le {n : ℕ} (h : Hist Unit α ℝ n) (ℓ t : ℕ) (b : α) :
    BSP.target Θ e ε g ℓ h t b ≤ K + g.netSize 2 (ℓ + 1) := by
  unfold BSP.target
  split_ifs
  · exact Nat.add_le_add_left (min_le_left _ _) _
  · exact le_rfl

/-- The targets are non-decreasing in the round. -/
lemma target_mono (hε : 0 ≤ ε) {n : ℕ} (h : Hist Unit α ℝ n) (ℓ : ℕ) (b : α) :
    Monotone fun t ↦ BSP.target Θ e ε g ℓ h t b := by
  intro u t hut
  have hlog : Real.log u ≤ Real.log t := Real.log_natCast_le_log_natCast hut
  have h0 : 0 ≤ BSP.batchAllocation Θ e ε g ℓ h b := allocation_nonneg _ _ _ _ _ b
  have hu : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  simp only [BSP.target]
  split_ifs
  · gcongr
  · exact le_rfl

/-! ### The rounds of a batch -/

variable (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)

include hrun hℓ

/-- **The rule at a round of batch `ℓ + 1`** [INC-P012, Definition `def:bsp`]: either the pulled arm
is below its target (a round with a demand), or the leader is pulled and every arm the rule looks
at has reached its target (an idle round). -/
lemma batch_rule {n : ℕ} (h1 : g.t ℓ ≤ n) (h2 : n < g.t (ℓ + 1)) :
    ((BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
        A n ω ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) ∧
      pullCount A (A n ω) n ω <
        BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) (A n ω)) ∨
    (A n ω = BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) ∧
      ∀ b, (BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
          b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) →
        BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) b ≤ pullCount A b n ω) := by
  have hb : g.batchOf n - 1 = ℓ := by rw [g.batchOf_eq_iff.mpr ⟨h1, h2⟩, Nat.add_sub_cancel]
  have hn : g.t 1 ≤ n := (g.strictMono.monotone hℓ).trans h1
  have hiff (b : α) : BSP.IsBelowTarget Θ e ε g ℓ (history O A Y n ω) b ↔
      (BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
        b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) ∧
      pullCount A b n ω < BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) b := by
    rw [BSP.IsBelowTarget, isCertified_history h1, leader_history h1, target_history h1,
      ← pullCount_eq_pullCount']
  by_cases hex : ∃ b, BSP.IsBelowTarget Θ e ε g (g.batchOf n - 1) (history O A Y n ω) b
  · have h := (BSP.next_of_exists Θ e ε g hn _ hex).1
    rw [hb, ← hrun n, hiff] at h
    exact Or.inl h
  · have h := BSP.next_of_forall_not Θ e ε g hn _ (not_exists.mp hex)
    rw [hb, ← hrun n, leader_history h1] at h
    refine Or.inr ⟨h, fun b hbc ↦ ?_⟩
    have := not_exists.mp hex b
    rw [hb, hiff] at this
    exact not_lt.mp fun hlt ↦ this ⟨hbc, hlt⟩

open Classical in
/-- [INC-P012, proof of Lemma `lem:bsp-service`, Step 2] The rounds of batch `ℓ + 1` with a demand
are at most `K (K + U_{ℓ+1})`: each one adds a pull to an arm with fewer than `K + U_{ℓ+1}`
pulls. -/
lemma card_demand_le {s : ℕ} (hs : g.t ℓ ≤ s) :
    (g.t (ℓ + 1) - s) - Fintype.card α * (K + g.netSize 2 (ℓ + 1)) ≤
      ((Finset.Ico s (g.t (ℓ + 1))).filter fun n ↦
        A n ω = BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) ∧
        ∀ b, (BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
            b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) →
          BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) b ≤ pullCount A b n ω).card := by
  set P : ℕ → Prop := fun n ↦ A n ω = BSP.leader e g ℓ (history O A Y (g.t ℓ) ω) ∧
    ∀ b, (BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
        b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) →
      BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) b ≤ pullCount A b n ω
  change _ ≤ ((Finset.Ico s (g.t (ℓ + 1))).filter P).card
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Ico s (g.t (ℓ + 1))) P
  rw [Nat.card_Ico] at hsum
  have hle : ((Finset.Ico s (g.t (ℓ + 1))).filter fun n ↦ ¬ P n).card ≤
      ((Finset.univ : Finset α) ×ˢ Finset.range (K + g.netSize 2 (ℓ + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun n ↦ (A n ω, pullCount A (A n ω) n ω)) ?_ ?_
    · intro n hn
      obtain ⟨hn, hP⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
      have h := (batch_rule hrun hℓ (hs.trans hn1) hn2).resolve_right hP
      simpa using h.2.trans_le (target_le _ _ _ _)
    · intro u _ v _ huv
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp huv
      simp only at h1 h2
      have key : ∀ u v : ℕ, A u ω = A v ω →
          pullCount A (A u ω) u ω = pullCount A (A v ω) v ω → ¬ u < v := by
        intro u v h1 h2 hlt
        have h3 : pullCount A (A u ω) (u + 1) ω = pullCount A (A u ω) u ω + 1 := by
          rw [pullCount_add_one, ite_eq_left rfl]
        have h4 : pullCount A (A u ω) (u + 1) ω ≤ pullCount A (A u ω) v ω := pullCount_mono _ hlt _
        rw [← h1] at h2
        omega
      exact le_antisymm (not_lt.mp (key v u h1.symm h2.symm)) (not_lt.mp (key u v h1 h2))
  rw [Finset.card_product, Finset.card_univ, Finset.card_range] at hle
  omega

/-- A stretch `[s, t_{ℓ+1})` of batch `ℓ + 1` of more than `K (K + U_{ℓ+1})` rounds has an idle
round. -/
lemma exists_idle_round {s : ℕ} (hs : g.t ℓ ≤ s)
    (hlong : Fintype.card α * (K + g.netSize 2 (ℓ + 1)) < g.t (ℓ + 1) - s) :
    ∃ n, s ≤ n ∧ n < g.t (ℓ + 1) ∧
      ∀ b, (BSP.IsCertified Θ e ε g ℓ (history O A Y (g.t ℓ) ω) →
          b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) →
        BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (n + 1) b ≤ pullCount A b n ω := by
  classical
  have h := card_demand_le hrun hℓ hs
  obtain ⟨n, hn⟩ := Finset.card_pos.mp ((Nat.sub_pos_of_lt hlong).trans_le h)
  obtain ⟨hn, -, hP⟩ := Finset.mem_filter.mp hn
  exact ⟨n, (Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2, hP⟩

/-- [INC-P012, Lemma `lem:bsp-service`(i), the first bound]. -/
lemma pullCount_le_max (hε : 0 ≤ ε) {b : α}
    (hb : b ≠ BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)) :
    pullCount A b (g.t (ℓ + 1)) ω ≤ max (pullCount A b (g.t ℓ) ω)
      (BSP.target Θ e ε g ℓ (history O A Y (g.t ℓ) ω) (g.t (ℓ + 1)) b) := by
  refine pullCount_le_max_target ((target_mono hε _ ℓ b).monotoneOn _) (fun t ht1 ht2 hA ↦ ?_)
    (g.strictMono.monotone ℓ.le_succ) le_rfl
  have h := batch_rule hrun hℓ (n := t - 1) (by omega) (by omega)
  rw [hA, Nat.sub_add_cancel (by omega)] at h
  exact (h.resolve_right fun h' ↦ hb h'.1).2

end BSP

/-- [INC-P012, Lemma `lem:bsp-service`] Let `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, run `BSP(ε)` on a grid, and
let `ℓ ≥ 1`. Pathwise:
(i) for every `b ≠ ĉ_ℓ`, `N_b(t_{ℓ+1}) ≤ max(N_b(t_ℓ), n_{ℓ,b}(t_{ℓ+1}))` and
`N_b(t_{ℓ+1}) - N_b(t_ℓ) ≤ K + U_{ℓ+1}`.
If moreover `B_{ℓ+1} ≥ 2K(K + U_{ℓ+1})`:
(ii) `N_{ĉ_ℓ}(t_{ℓ+1}) ≥ B_{ℓ+1}/2 ≥ U_{ℓ+1}`, so `ĉ_ℓ ∈ 𝒲_{ℓ+1}`;
(iii) if `ĉ_ℓ` is ambiguous, `N_b(t_{ℓ+1}) ≥ K + U_{ℓ+1}` for every `b`, so `𝒲_{ℓ+1}` is the set of
all the arms;
(iv) if `ĉ_ℓ` is certified, `N_b(t_{ℓ+1}) ≥ n_{ℓ,b}(⌈t_{ℓ+1}/2⌉)` for every `b ≠ ĉ_ℓ`.

The proof counts the rounds with a demand (`BSP.card_demand_le`), at most `K (K + U_{ℓ+1})`. It uses
neither `Θ ⊆ Θ_B` nor `ε < 1`. -/
theorem bsp_batch_bounds {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (_hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.BSP.next Θ e ε g n (Learning.history O A Y n ω))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : α}
    (hc : c = Incognita.BatchedBandits.BSP.leader e g ℓ (Learning.history O A Y (g.t ℓ) ω)) :
    (∀ b, b ≠ c →
      Learning.pullCount A b (g.t (ℓ + 1)) ω ≤ max (Learning.pullCount A b (g.t ℓ) ω)
        (Incognita.BatchedBandits.BSP.target Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω)
          (g.t (ℓ + 1)) b) ∧
      Learning.pullCount A b (g.t (ℓ + 1)) ω ≤ Learning.pullCount A b (g.t ℓ) ω +
        (Fintype.card α + g.netSize 2 (ℓ + 1))) ∧
    (2 * Fintype.card α * (Fintype.card α + g.netSize 2 (ℓ + 1)) ≤ (g.t (ℓ + 1) : ℝ) - g.t ℓ →
      (((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 ≤ Learning.pullCount A c (g.t (ℓ + 1)) ω ∧
        (g.netSize 2 (ℓ + 1) : ℝ) ≤ ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 ∧
        Incognita.BatchedBandits.HY.IsWellSampled (Learning.history O A Y (g.t (ℓ + 1)) ω)
          (g.t (ℓ + 1)) (g.netSize 2 (ℓ + 1)) c) ∧
      (¬ Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω) →
        ∀ b, Fintype.card α + g.netSize 2 (ℓ + 1) ≤ Learning.pullCount A b (g.t (ℓ + 1)) ω ∧
          Incognita.BatchedBandits.HY.IsWellSampled (Learning.history O A Y (g.t (ℓ + 1)) ω)
            (g.t (ℓ + 1)) (g.netSize 2 (ℓ + 1)) b) ∧
      (Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω) →
        ∀ b, b ≠ c →
          Incognita.BatchedBandits.BSP.target Θ e ε g ℓ (Learning.history O A Y (g.t ℓ) ω)
            ⌈(g.t (ℓ + 1) : ℝ) / 2⌉₊ b ≤ Learning.pullCount A b (g.t (ℓ + 1)) ω)) := by
  classical
  subst hc
  have hε0 : 0 ≤ ε := hε.1.le
  have hlt : g.t ℓ < g.t (ℓ + 1) := g.strictMono ℓ.lt_succ_self
  refine ⟨fun b hb ↦ ?_, fun hlong ↦ ?_⟩
  · have h := BSP.pullCount_le_max hrun hℓ hε0 hb
    refine ⟨h, h.trans (max_le (Nat.le_add_right _ _) ?_)⟩
    exact (BSP.target_le _ _ _ _).trans (Nat.le_add_left _ _)
  set U := g.netSize 2 (ℓ + 1)
  set D := Fintype.card α * (Fintype.card α + U) with hD
  set c := BSP.leader e g ℓ (history O A Y (g.t ℓ) ω)
  have hK : 1 ≤ Fintype.card α := Fintype.card_pos
  have hUD : Fintype.card α + U ≤ D := Nat.le_mul_of_pos_left _ hK
  have hlongN : 2 * D ≤ g.t (ℓ + 1) - g.t ℓ := by
    have h : ((2 * D + g.t ℓ : ℕ) : ℝ) ≤ g.t (ℓ + 1) := by
      rw [hD]
      push_cast
      linarith
    have := Nat.cast_le.mp h
    omega
  -- the leader takes the idle rounds
  have hcount : (g.t (ℓ + 1) - g.t ℓ) - D ≤ pullCount A c (g.t (ℓ + 1)) ω := by
    refine (BSP.card_demand_le hrun hℓ le_rfl).trans ?_
    refine (Finset.card_le_card (t := (Finset.Ico (g.t ℓ) (g.t (ℓ + 1))).filter
      fun n ↦ A n ω ∈ ({c} : Finset α)) fun n hn ↦ ?_).trans ?_
    · obtain ⟨hn, hA, -⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn, Finset.mem_singleton.mpr hA⟩
    · rw [card_filter_mem_eq_sum {c} hlt.le, Finset.sum_singleton]
      exact Nat.sub_le _ _
  have hcast : ((g.t (ℓ + 1) - g.t ℓ : ℕ) : ℝ) = (g.t (ℓ + 1) : ℝ) - g.t ℓ := Nat.cast_sub hlt.le
  have hhalf : ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 ≤ pullCount A c (g.t (ℓ + 1)) ω := by
    have h : ((g.t (ℓ + 1) - g.t ℓ : ℕ) : ℝ) ≤ ((2 * pullCount A c (g.t (ℓ + 1)) ω : ℕ) : ℝ) := by
      exact_mod_cast (show g.t (ℓ + 1) - g.t ℓ ≤ 2 * pullCount A c (g.t (ℓ + 1)) ω by omega)
    rw [hcast] at h
    push_cast at h
    linarith
  have hUhalf : (U : ℝ) ≤ ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / 2 := by
    have h : ((2 * U : ℕ) : ℝ) ≤ ((g.t (ℓ + 1) - g.t ℓ : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * U ≤ g.t (ℓ + 1) - g.t ℓ by omega)
    rw [hcast] at h
    push_cast at h
    linarith
  refine ⟨⟨hhalf, hUhalf, ?_⟩, fun hamb b ↦ ?_, fun hcert b hb ↦ ?_⟩
  · rw [HY.isWellSampled_history_iff_le_pullCount le_rfl]
    omega
  · obtain ⟨n, hn1, hn2, hP⟩ := BSP.exists_idle_round hrun hℓ le_rfl
      (show D < _ by omega)
    have h1 := hP b fun h ↦ absurd h hamb
    rw [BSP.target, ite_eq_right hamb] at h1
    have h2 : pullCount A b n ω ≤ pullCount A b (g.t (ℓ + 1)) ω := pullCount_mono _ hn2.le _
    refine ⟨h1.trans h2, ?_⟩
    rw [HY.isWellSampled_history_iff_le_pullCount le_rfl]
    omega
  · obtain ⟨n, hn1, hn2, hP⟩ := BSP.exists_idle_round hrun hℓ (s := g.t (ℓ + 1) - D - 1)
      (by omega) (show D < _ by omega)
    refine le_trans (BSP.target_mono hε0 _ ℓ b ?_) ((hP b fun _ ↦ hb).trans
      (pullCount_mono _ hn2.le _))
    rw [Nat.ceil_le, div_le_iff₀ two_pos]
    exact_mod_cast (show g.t (ℓ + 1) ≤ (n + 1) * 2 by omega)

/-- [INC-P012, Lemma `lem:bsp-decomp`] Under the assumptions of Lemma `lem:bsp-good`, let
`ℓ_3 ≥ ℓ_2` and `X ≥ 1` with `x_j ≤ X` for every `j ≥ ℓ_3`. Pathwise, for every `L ≥ ℓ_3` and
`b ≠ a = a⋆(θ)`, `N_b(t_L) ≤ t_{ℓ_3} + M_b(L) + ∑_{j=ℓ_3}^{L-1} (K + U_{j+1}) 1(ĉ_j = a, 𝒢_jᶜ) +
∑_{j=ℓ_3}^{L-1} B_{j+1} 1(ĉ_j ≠ a)`, where
`M_b(L) = K + max(⌈(log t_L)^{3/4}⌉, ⌈(1 + 3ε/4) X² (η⋆_b + δ_1) log t_L⌉)`.

The proof is the paper's induction on `L`. It uses neither the ratio limit `x`, nor the regularity
of `θ`, nor the bound of `δ_1` by `η⋆` (only `δ_1 ≥ 0`). -/
theorem bsp_count_decomposition {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (_hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (_hx : 1 < x) (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {θ : ProbabilityTheory.Kernel α ℝ} (_hθ : θ ∈ Θ)
    (_hr : Incognita.BatchedBandits.IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ
      (Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
      (Incognita.BatchedBandits.meanVec θ) (Bandits.bestArm θ) 0) {δ₁ : ℝ}
    (hδ : (Incognita.BatchedBandits.confusing Θ θ).Nonempty →
      0 < δ₁ ∧ ∀ b, b ≠ Bandits.bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : Incognita.BatchedBandits.confusing Θ θ = ∅ → δ₁ = 0)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.BSP.next Θ e ε g n (Learning.history O A Y n ω))
    {ℓ₃ : ℕ} (hℓ₃ : 3 ≤ ℓ₃) {X : ℝ} (hX : 1 ≤ X) (hX' : ∀ j, ℓ₃ ≤ j → g.ratio j ≤ X)
    {L : ℕ} (hL : ℓ₃ ≤ L) {b : α} (hb : b ≠ Bandits.bestArm θ) :
    (Learning.pullCount A b (g.t L) ω : ℝ) ≤
      g.t ℓ₃ + (Fintype.card α + max ⌈Real.log (g.t L) ^ (3 / 4 : ℝ)⌉₊
          ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L)⌉₊ : ℕ) +
        ∑ j ∈ Finset.Ico ℓ₃ L, Set.indicator
          {j | Incognita.BatchedBandits.BSP.leader e g j (Learning.history O A Y (g.t j) ω) =
              Bandits.bestArm θ ∧
            ¬ Incognita.BatchedBandits.BSP.IsGood Θ e ε g θ δ₁ j (Learning.history O A Y (g.t j) ω)}
          (fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ)) j +
        ∑ j ∈ Finset.Ico ℓ₃ L, Set.indicator
          {j | Incognita.BatchedBandits.BSP.leader e g j (Learning.history O A Y (g.t j) ω) ≠
            Bandits.bestArm θ}
          (fun j ↦ (g.t (j + 1) : ℝ) - g.t j) j := by
  have hε0 : 0 ≤ ε := hε.1.le
  have hδ0 : 0 ≤ δ₁ := (confusing Θ θ).eq_empty_or_nonempty.elim (fun h ↦ (hδ' h).ge)
    fun h ↦ (hδ h).1.le
  have hη0 : 0 ≤ η b := hη ▸ BSP.allocation_nonneg _ _ _ _ _ b
  set F := {j | BSP.leader e g j (history O A Y (g.t j) ω) = bestArm θ ∧
    ¬ BSP.IsGood Θ e ε g θ δ₁ j (history O A Y (g.t j) ω)}
  set W := {j | BSP.leader e g j (history O A Y (g.t j) ω) ≠ bestArm θ}
  have hmono (j : ℕ) : g.t j ≤ g.t (j + 1) := g.strictMono.monotone j.le_succ
  have hF (j : ℕ) : 0 ≤ F.indicator (fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ)) j :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) j
  have hW (j : ℕ) : 0 ≤ W.indicator (fun j ↦ (g.t (j + 1) : ℝ) - g.t j) j :=
    Set.indicator_nonneg (fun i _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (hmono i))) j
  have hFs (L : ℕ) := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico ℓ₃ L) ↦ hF j
  have hWs (L : ℕ) := Finset.sum_nonneg fun j (_ : j ∈ Finset.Ico ℓ₃ L) ↦ hW j
  have ht3 : (0 : ℝ) ≤ g.t ℓ₃ := Nat.cast_nonneg _
  induction L, hL using Nat.le_induction with
  | base =>
    have h : (pullCount A b (g.t ℓ₃) ω : ℝ) ≤ g.t ℓ₃ := Nat.cast_le.mpr (pullCount_le _ _ _)
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  | succ L hL ih =>
    have hL1 : 1 ≤ L := by omega
    rw [Finset.sum_Ico_succ_top hL, Finset.sum_Ico_succ_top hL]
    -- the main term is non-decreasing in `L`
    have hM : ((Fintype.card α + max ⌈Real.log (g.t L) ^ (3 / 4 : ℝ)⌉₊
          ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L)⌉₊ : ℕ) : ℝ) ≤
        (Fintype.card α + max ⌈Real.log (g.t (L + 1)) ^ (3 / 4 : ℝ)⌉₊
          ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t (L + 1))⌉₊ : ℕ) := by
      have h0 : 0 ≤ Real.log (g.t L) := Real.log_natCast_nonneg _
      have h1 : Real.log (g.t L) ≤ Real.log (g.t (L + 1)) :=
        Real.log_natCast_le_log_natCast (hmono L)
      rw [Nat.cast_le]
      gcongr
    by_cases hlead : BSP.leader e g L (history O A Y (g.t L) ω) = bestArm θ
    · have hb' : b ≠ BSP.leader e g L (history O A Y (g.t L) ω) := hlead ▸ hb
      by_cases hgood : BSP.IsGood Θ e ε g θ δ₁ L (history O A Y (g.t L) ω)
      · -- a good batch: the count is at most the target, at most `M_b(L + 1)`
        have h := BSP.pullCount_le_max hrun hL1 hε0 hb'
        have htgt : BSP.target Θ e ε g L (history O A Y (g.t L) ω) (g.t (L + 1)) b ≤
            Fintype.card α + max ⌈Real.log (g.t (L + 1)) ^ (3 / 4 : ℝ)⌉₊
              ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t (L + 1))⌉₊ := by
          have h1 := hgood.2.2 b hb
          rw [← hη] at h1
          have h2 := BSP.allocation_nonneg Θ (BSP.exponent (Fintype.card α) ε)
            (HY.pseudoMean 0 (history O A Y (g.t L) ω) (g.t L))
            (BSP.leader e g L (history O A Y (g.t L) ω)) (BSP.radius g L) b
          have h3 : 0 ≤ Real.log (g.t (L + 1)) := Real.log_natCast_nonneg _
          have h4 := hX' L hL
          have h5 : 0 ≤ g.ratio L := zero_le_one.trans (g.one_le_ratio L)
          rw [BSP.target, ite_eq_left hgood.2.1]
          refine Nat.add_le_add_left ((min_le_right _ _).trans ?_) _
          have h6 : 0 ≤ BSP.batchAllocation Θ e ε g L (history O A Y (g.t L) ω) b := h2
          gcongr
        rcases le_max_iff.mp h with h | h
        · have h' : (pullCount A b (g.t (L + 1)) ω : ℝ) ≤ pullCount A b (g.t L) ω :=
            Nat.cast_le.mpr h
          linarith [hF L, hW L]
        · have h' := (Nat.cast_le (α := ℝ)).mpr (h.trans htgt)
          linarith [hF L, hW L, hFs L, hWs L]
      · -- the leader is right and the batch is not good
        have h := ((bsp_batch_bounds _hΘ e hε g O A Y ω hrun hL1 rfl).1 b hb').2
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        have hi : F.indicator (fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ)) L =
            Fintype.card α + g.netSize 2 (L + 1) := Set.indicator_of_mem (s := F) ⟨hlead, hgood⟩ _
        push_cast at h'
        linarith [hW L]
    · -- the leader is wrong: at most the size of the batch
      have h := (Nat.cast_le (α := ℝ)).mpr
        (pullCount_le_add_sub (A := A) (ω := ω) (c := b) (hmono L))
      rw [Nat.cast_add, Nat.cast_sub (hmono L)] at h
      have hi : W.indicator (fun j ↦ (g.t (j + 1) : ℝ) - g.t j) L = (g.t (L + 1) : ℝ) - g.t L :=
        Set.indicator_of_mem (s := W) hlead _
      linarith [hF L]

end Incognita.P012
