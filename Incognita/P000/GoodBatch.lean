/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.GoodBatch
public import Incognita.P000.Counts

/-! # P000: a good batch when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.good_batch_xsup`
([INC-P000, Lemma `lem:goodA`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it.

* `dInf_stack_le_pseudoKinf_zero_history`: the bridge "primal ≤ dual" from the stacks to the run
  ([INC-P000, Lemma `lem:primal`], `dInf_unitLaws_eq_iSup_dual`): the primal `𝒦_inf` of the first
  `N_c(r)` values of the stack of `c` is at most HY's dual `𝒦_inf(ν̂_c(r), μ)` (the converse of
  `pseudoKinf_zero_history_le_dInf_stack`). It carries the event `ℒ_ℓᶜ` to the run.
* `good_batch_xsup`: Step 1 of the paper's proof from `leader_xsup` (at `ℓ - 1` and `ℓ`),
  `counts_xsup` and the traces of `ℒ_ℓᶜ`, `𝒰_ℓᶜ` on the run; Steps 2–4 as in
  `hyAlg_ae_le_mul_testKinf_and_pullCount_le_max` (the "almost every run" form), with the
  every-run statements `batch_structure_xsup`, `threshold_xsup` and `imed_round` in place of their
  "almost every run" forms.
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, Lemma `lem:stacks`(ii) with Lemma `lem:primal`, the direction "primal ≤ dual"]
Along a run whose rewards are read on the stacks `X` (values in `[0, 1]`), at a cutoff `r` with
`N = N_c(r) ≥ 1` and a level `μ ∈ [0, 1)`, the primal `𝒦_inf(ν̂_(c,N), μ)` of the empirical law of
the first `N` values of the stack of `c` is at most HY's dual formula `𝒦_inf(ν̂_c(r), μ)`
(`HY.pseudoKinf 0`): the primal is the supremum of the dual terms (`dInf_unitLaws_eq_iSup_dual`),
each the term `E_(ν̂_c(r))[log (1 - λ (X - μ))]` of HY. -/
lemma dInf_stack_le_pseudoKinf_zero_history {α : Type*} [DecidableEq α] {Ω : Type*}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω} {X : α → ℕ → ℝ}
    (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω)) {r : ℕ} {c : α} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : μ < 1) (hN : 1 ≤ pullCount A c r ω) :
    LMLExplore.Bandits.dInf unitLaws ((pullCount A c r ω : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range (pullCount A c r ω), Measure.dirac (X c k)) μ ≤
      HY.pseudoKinf 0 (history O A Y r ω) r c μ := by
  rw [dInf_unitLaws_eq_iSup_dual (empirical_mem_unitLaws hN fun k _ ↦ hX c k) hμ]
  refine iSup₂_le fun q hq ↦ ?_
  have hF : HY.pseudoLogMean 0 (history O A Y r ω) r c q μ =
      ∫ x, Real.log (1 - q * (x - μ)) ∂((pullCount A c r ω : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range (pullCount A c r ω), Measure.dirac (X c k)) := by
    unfold HY.pseudoLogMean
    rw [HY.sum_ind_mul_history le_rfl c (fun x ↦ Real.log (1 - q * (x - μ))),
      HY.count_history le_rfl, ← Finset.sum_filter,
      sum_filter_eq_sum_range_pullCount X hXY (fun x ↦ Real.log (1 - q * (x - μ))),
      integral_empirical, zero_mul, add_zero, add_zero, div_eq_inv_mul]
  rw [← hF]
  refine HY.ofReal_pseudoLogMean_le_pseudoKinf hμ hμ0 (fun i ↦ ?_) hq.1 hq.2
  change Y i ω ≤ 1
  rw [hXY i]
  exact (hX _ _).2

/-- [INC-P000, Lemma `lem:goodA`] In the setting of the appendix "Upper bound when `x > 1`", for
every outcome `X` of the reward stacks and every run of HY on it, a sub-optimal arm `a`,
`ε ∈ (0, ε̄]` with `D = D_ε > 0`, `ℓ ≥ ℓ₁(ε, ε')` and the margin
`𝒦_inf(ν_a, m⋆ + ε) + 2ε ≤ (1 + ω_(ℓ-1)) D`: on `𝒢_ℓ(ε)`, the leaders `ĉ_(ℓ-1)`, `ĉ_ℓ` are
optimal, `a` is rejected at `t_ℓ` with `K̂_ℓ(a) ≥ D`, and
`N_a(t) ≤ max(N_a(t_ℓ), K + (1 + ω_ℓ) x_ℓ² log t / D)` for `t ∈ (t_ℓ, t_(ℓ+1)]`.

Proof. Step 1: `leader_xsup` at `ℓ - 1` and `ℓ` (with `2 w₀ ≤ ε U` from (T3)) gives the optimal
leaders and `m⋆ - 2ε ≤ μ̂_ℓ ≤ m⋆ + ε`, `μ̂_(ℓ-1) ≤ m⋆ + ε`; `counts_xsup` gives
`N_a(t_(ℓ-1)), N_a(t_ℓ) ≥ u_ℓ(ε)`, so `ℒ_ℓᶜ` gives `𝒦_inf(ν̂_a(t_ℓ), m⋆ - 2ε) ≥ D` (bridge
`dInf_stack_le_pseudoKinf_zero_history`) and `𝒰_ℓᶜ` gives
`𝒦_inf(ν̂_a(t_(ℓ-1)), m⋆ + ε) ≤ 𝒦_inf(ν_a, m⋆ + ε) + ε` (bridge
`pseudoKinf_zero_history_le_dInf_stack`), with `w₀ κ(m⋆ + ε) ≤ ε N_a(t_(ℓ-1))` from (T3) and
`κ(m⋆ + ε) ≤ κ(m⋆ + ε̄)`. Steps 2–4 as in `hyAlg_ae_le_mul_testKinf_and_pullCount_le_max`:
(T2) or (S3) at `ℓ - 1` (`batch_structure_xsup`) with the margin give `N_a(t_ℓ) D ≥ x_(ℓ-1)² L_ℓ`,
so `a` is rejected against `h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² L_ℓ` (`threshold_xsup`); the IMED rounds
(`imed_round`) and the paced rounds ((S1) at `ℓ`, `HY.target_le_of_rejected`) bound the counts
(`le_max_of_imed_of_paced`). The hypotheses on the limits of `θ`, `γ`, on `η_g` beyond (R2) of
`hlA`, and on the margins beyond `ω_ℓ ≥ 0` are not used directly. -/
@[nolint unusedArguments]
theorem good_batch_xsup {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    {lA : ℕ} (hlA5 : 5 ≤ lA)
    (hlA : ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb)))))
    (z : ℕ → ℝ) (hz : ∀ k, z k = (1 - γ (k - 1)) * g.ratio (k - 2) ^ 2 * Real.log (g.t (k - 1)) -
      w₀ * Real.log (1 / (1 - (ms + εb))))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs θ γ g n
      (Learning.history O A Y n ω))
    {ε ε' : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) (hε' : 0 < ε') (hε'b_le : ε' ≤ εb)
    {D : ℝ} (hDdef : D = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε) (hD : 0 < D)
    {l1 : ℕ} (hl1A : lA + 3 ≤ l1)
    (hl1 : ∀ ℓ' : ℕ, l1 ≤ ℓ' →
      -- (T1)
      1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
      -- (T2)
      2 * (2 * x) ^ 3 ≤ D * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
      -- (T3)
      2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
      w₀ * Real.log (1 / (1 - (ms + εb))) ≤
        ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
      -- (T4)
      (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
        g.netSize β (ℓ' + 1))
    {ℓ : ℕ} (hℓ : l1 ≤ ℓ)
    (hmargin : (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms + ε)).toReal + 2 * ε ≤ (1 + ωs (ℓ - 1)) * D)
    (thr : ℝ) (hthr : thr = (1 - γ ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    X ∈ Incognita.BatchedBandits.EvA.good ν as a ms (ms - Δ) ε D
        (Real.log (g.t (ℓ - 2)) / Real.log (1 / (1 - (ms + ε)))) (fun k ↦ (g.netSize β k : ℝ))
        z ℓ →
      -- the leaders at `t_(ℓ-1)` and `t_ℓ` are optimal
      (Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t (ℓ - 1)) ω) (g.t (ℓ - 1))) = 0 ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)) = 0) ∧
      -- `a` is rejected at `t_ℓ`, and `K̂_ℓ(a) ≥ D_ε`
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) a ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) a) ∧
      ENNReal.ofReal D ≤ Incognita.BatchedBandits.HY.testKinf w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a ∧
      -- the counts of `a` in batch `ℓ + 1`
      ∀ t : ℕ, g.t ℓ < t → t ≤ g.t (ℓ + 1) →
        (Learning.pullCount A a t ω : ℝ) ≤ max (Learning.pullCount A a (g.t ℓ) ω : ℝ)
          (Fintype.card α + (1 + ωs ℓ) * g.ratio ℓ ^ 2 * Real.log t / D) := by
  -- the instance: means, gaps, the constants
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfb : ∀ r i, (history O A Y r ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ i ↦ hY i
  have hle_ms : ∀ c, (∫ y, id y ∂(ν c)) ≤ ms := fun c ↦
    hms ▸ le_ciSup (f := fun b ↦ ∫ y, id y ∂(ν b)) (Set.finite_range _).bddAbove c
  have hms1 : ms < 1 := hms ▸ hν.2
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hma0 : 0 ≤ ∫ y, id y ∂(ν a) := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1
  have hΔa : Δ ≤ Bandits.gap ν a := hΔ.2 a ha
  have hεΔ : εb ≤ Δ / 5 := hεb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hms2 : 0 ≤ ms - 2 * ε := by rw [hgap] at hΔa; linarith
  have hmε : ms + ε < 1 := by linarith
  set κ := Real.log (1 / (1 - (ms + ε))) with hκ
  have hκpos : 0 < κ := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hκb : κ ≤ Real.log (1 / (1 - (ms + εb))) :=
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hN : ∀ k, 1 ≤ k → ∀ c, 1 ≤ pullCount A c (g.t k) ω :=
    fun _ hk c ↦ one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun hk c
  set Kp := (LMLExplore.Bandits.dInf unitLaws (ν a) (ms + ε)).toReal with hKp
  have hKp0 : 0 ≤ Kp := ENNReal.toReal_nonneg
  -- write `ℓ = k + 2`
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have hthr₀ := hthr
  simp only [show k + 2 - 1 = k + 1 from rfl, show k + 2 - 2 = k from rfl] at hmargin hthr ⊢
  intro hG
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hV1⟩, hV2⟩, hP1⟩, hP2⟩, hLo⟩, hUp⟩ := hG
  -- (T3): `2 w₀ ≤ ε U_(k+1)` and `2 w₀ ≤ ε U_(k+2)`
  have hw : ∀ j, k + 1 ≤ j → 2 * w₀ ≤ ε * g.netSize β j := by
    intro j hj
    have h := (hl1 (j + 2) (by omega)).2.2.1
    simp only [Nat.add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  -- Step 1: the leaders (Lemma `lem:leaderA` at `k + 1` and `k + 2`)
  obtain ⟨hL2, hlast2⟩ := leader_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν has hms
    hΔ hθc hcθ hεθ hεb hηg hlA5 hlA z hz X hX O A Y ω hXY hrun hε hεb_le (ℓ := k + 2) (by omega)
    (hw _ (by omega))
  obtain ⟨hL1, -⟩ := leader_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν has hms
    hΔ hθc hcθ hεθ hεb hηg hlA5 hlA z hz X hX O A Y ω hXY hrun hε hεb_le (ℓ := k + 1) (by omega)
    (hw _ le_rfl)
  simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel] at hL2 hlast2 hL1
  obtain ⟨⟨-, -, hμ₁lo, hμ₁hi⟩, -, hlead2⟩ := hL2 ⟨⟨⟨hA1, hA2⟩, hV2⟩, hP2⟩
  have hlead1 := (hL1 ⟨⟨⟨hA0, hA1⟩, hV1⟩, hP1⟩).2.2
  have hμ₀hi := hlast2 hA1
  -- Step 1: the counts of `a` (Lemma `lem:countsA`)
  obtain ⟨hcnt2, hcnt1⟩ := counts_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν ha hms
    hΔ hθc hcθ hεθ hεb hηg hlA5 hlA X hX O A Y ω hXY hrun hε hεb_le hε' hε'b_le
    (by rw [← hDdef]; exact hD) hl1A (fun ℓ' h ↦ by rw [← hDdef]; exact hl1 ℓ' h) hℓ
  simp only [show k + 2 - 1 = k + 1 from rfl, show k + 2 - 2 = k from rfl] at hcnt2 hcnt1
  have hu2 := hcnt2 hA1
  have hu1 := hcnt1 hA0
  -- notation
  set h₀ := history O A Y (g.t (k + 1)) ω with hh₀
  set h₁ := history O A Y (g.t (k + 2)) ω with hh₁
  set N₀ := pullCount A a (g.t (k + 1)) ω with hN₀
  set N₁ := pullCount A a (g.t (k + 2)) ω with hN₁
  have hN₀1 : 1 ≤ N₀ := hN (k + 1) (by omega) a
  have hN₁1 : 1 ≤ N₁ := hN (k + 2) (by omega) a
  have hc₀ : HY.count h₀ (g.t (k + 1)) a = N₀ := HY.count_history le_rfl a
  have hc₁ : HY.count h₁ (g.t (k + 2)) a = N₁ := HY.count_history le_rfl a
  replace hμ₀hi : HY.pseudoMean w₀ h₀ (g.t (k + 1))
      (HY.reference w₀ h₀ (g.t (k + 1)) (g.netSize β (k + 1))) ≤ ms + ε := hμ₀hi
  -- Step 1, `ℒ_ℓᶜ`: `𝒦_inf(ν̂_a(t_ℓ), m⋆ - 2ε) ≥ D`
  have hLo' : ENNReal.ofReal D ≤ HY.pseudoKinf 0 h₁ (g.t (k + 2)) a (ms - 2 * ε) := by
    refine le_trans ?_ (dInf_stack_le_pseudoKinf_zero_history hX hXY hms2 (by linarith) hN₁1)
    by_contra hlt
    exact hLo ⟨N₁, hu2, not_le.mp hlt⟩
  -- Step 1, `𝒰_ℓᶜ`: `𝒦_inf(ν̂_a(t_(ℓ-1)), m⋆ + ε) ≤ K⁺ + ε`
  have hUp' : HY.pseudoKinf 0 h₀ (g.t (k + 1)) a (ms + ε) ≤ ENNReal.ofReal (Kp + ε) := by
    refine (pseudoKinf_zero_history_le_dInf_stack hX hXY hmε hN₀1).trans ?_
    have h := not_lt.mp fun hlt ↦ hUp ⟨N₀, hu1, hlt⟩
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hKp0 hε.le, hKp,
      ENNReal.ofReal_toReal (dInf_unitLaws_ne_top (hν.1 a) hmε)]
  -- (T3) at the count of `a`: `w₀ κ(m⋆ + ε) ≤ ε N_a(t_(ℓ-1))`
  have hT3 : w₀ * κ ≤ ε * HY.count h₀ (g.t (k + 1)) a := by
    rw [hc₀]
    have h := (hl1 (k + 2) hℓ).2.2.2.1
    simp only [show k + 2 - 2 = k from rfl] at h
    have hlog0 : 0 ≤ Real.log (g.t k) := Real.log_natCast_nonneg _
    have hκb0 : 0 < Real.log (1 / (1 - (ms + εb))) := hκpos.trans_le hκb
    calc w₀ * κ ≤ w₀ * Real.log (1 / (1 - (ms + εb))) := mul_le_mul_of_nonneg_left hκb hw₀
      _ ≤ ε * Real.log (g.t k) / Real.log (1 / (1 - (ms + εb))) := h
      _ = ε * (Real.log (g.t k) / Real.log (1 / (1 - (ms + εb)))) := by ring
      _ ≤ ε * (Real.log (g.t k) / κ) := by gcongr
      _ ≤ ε * N₀ := by gcongr
  -- Step 1, last item: `K̂_ℓ(a) ≥ D`
  have hK₁ : ENNReal.ofReal D ≤ HY.testKinf w₀ h₁ (g.t (k + 2)) (g.netSize β (k + 2)) a := by
    refine hLo'.trans ((HY.pseudoKinf_mono le_rfl hms2 hμ₁lo (by linarith) (hfb _)).trans ?_)
    exact HY.pseudoKinf_zero_le hw₀ (by linarith) (hms2.trans hμ₁lo) (hfb _)
      (by rw [hc₁]; exact hN₁1)
  -- (R1) at `k + 1`, `k + 2`, `k + 3`; (R2) at `k + 3`; (T2) at `k + 2`
  have hx0 : g.ratio (k + 1) ≤ 2 * x := (hlA (k + 1) (by omega)).1.2.2
  have hx1 : g.ratio (k + 2) ≤ 2 * x := (hlA (k + 2) (by omega)).1.2.2
  have hσT : g.imedEnd θ (k + 2) ≤ g.t (k + 3) := (hlA (k + 3) (by omega)).2.1.1.le
  have hT2 : 2 * (2 * x) ^ 3 ≤ D * g.logEnd (k + 1) ^ (β - 1) := (hl1 (k + 2) hℓ).2.1
  have hω1 : 0 ≤ ωs (k + 1) := (hωs (k + 1) (by omega)).1.le
  have hω2 : 0 ≤ ωs (k + 2) := (hωs (k + 2) (by omega)).1.le
  -- Step 2: `N_a(t_ℓ) D ≥ x_(ℓ-1)² L_ℓ`, so `a` is rejected at `t_ℓ`
  have hND : g.ratio (k + 1) ^ 2 * g.logEnd (k + 2) ≤ N₁ * D := by
    by_cases hW : g.netSize β (k + 2) ≤ 2 * N₁
    · -- `a` is well sampled at `t_ℓ`: (T2) and (R1)
      exact ratio_sq_mul_logEnd_le_mul_of_netSize_le g (ℓ := k + 1) (by omega) hD hW hT2 hx0 hx1
    · -- `a` is poorly sampled: (S3) at `ℓ - 1`, and `K̂_(ℓ-1)(a) ≤ K⁺ + 2ε` by `𝒰ᶜ` and (T3)
      obtain ⟨-, -, hS3, -, -⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
        hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 1) (by omega)
        _ rfl _ rfl _ (fun _ _ ↦ rfl)
      obtain ⟨-, -, hS3a⟩ := hS3 a hW
      have hK₀ := HY.testKinf_le_ofReal_add hw₀ (hfb _) (by rw [hc₀]; exact hN₀1) hμ₀hi hmε
        (by linarith) hε.le hUp' hT3
      exact mul_le_mul_of_ofReal_le_mul hω1 (by linarith) hS3a hK₀ (by linarith)
  have hrej := pos_and_ofReal_le_mul_of_le_mul hD (hγ (k + 2) (by omega)).1.le
    (mul_nonneg (sq_nonneg _) (g.logEnd_pos (by omega)).le) hND hK₁
  -- the threshold `h_ℓ = (1 - γ_ℓ) x_(ℓ-1)² L_ℓ` (Lemma `lem:thrA`)
  have hthrA := (threshold_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν hms hΔ hθc hcθ
    hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 2) (by omega) thr hthr₀).2
  simp only [show k + 2 - 1 = k + 1 from rfl] at hthrA
  have hrej' : 0 < HY.testKinf w₀ h₁ (g.t (k + 2)) (g.netSize β (k + 2)) a ∧
      ENNReal.ofReal thr ≤ (N₁ : ℝ≥0∞) *
        HY.testKinf w₀ h₁ (g.t (k + 2)) (g.netSize β (k + 2)) a := by
    rw [hthrA]
    exact hrej
  refine ⟨⟨hlead1, hlead2⟩, hrej', hK₁, ?_⟩
  -- Steps 3–4: the IMED phase (Lemma `lem:imedround`) and the paced phase ((S1) at `ℓ`)
  have haL : a ≠ HY.leader w₀ h₁ (g.t (k + 2)) := by
    intro he
    rw [← he] at hlead2
    exact ha.ne' hlead2
  have hpos₁ : 0 < (HY.count h₁ (g.t (k + 2)) a : ℝ) + w₀ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁1
    rw [hc₁]
    linarith
  have hKt : ENNReal.ofReal D ≤ HY.imedKinf w₀ h₁ (g.t (k + 2)) a :=
    hK₁.trans (HY.testKinf_le_imedKinf hw₀ (hfb _) hpos₁)
  have himed := (imed_round hK g hw₀ hβ hωs hωs_anti hθ hγ O A Y ω hY hrun (ℓ := k + 2)
    (by omega)).2 a D hD hKt
  obtain ⟨hS1, -, -, -, -⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
    hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 2) (by omega)
    _ rfl thr hthr₀ _ (fun _ _ ↦ rfl)
  have hrej'' := hrej'
  rw [← hc₁] at hrej''
  have hK1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hθ2 : 0 ≤ θ (k + 2) := (hθ (k + 2) (by omega)).1.le
  intro t ht1 ht2
  refine le_max_of_imed_of_paced (N := fun t ↦ pullCount A a t ω)
    (n := fun t ↦ HY.target w₀ thr (ωs (k + 2)) (g.ratio (k + 2) ^ 2) (Real.log t) h₁
      (g.t (k + 2)) (g.netSize β (k + 2)) (g.netSize β (k + 2 + 1)) a) hK1 hω2 (sq_nonneg _) hD
    (g.two_le_t (by omega)) (g.t_le_imedEnd hθ2) hσT (fun t' h1 h2 h3 ↦ ?_)
    (fun t' h1 h2 ↦ ?_) (fun t' h1 _ ↦ ?_) t ht1.le ht2
  · rcases h1.lt_or_eq with h1 | rfl
    · exact himed t' h1 h3 h2
    · exact le_max_left _ _
  · rcases h1.lt_or_eq with h1 | rfl
    · exact (hS1 a haL).1 t' h1 h2
    · exact le_max_left _ _
  · exact HY.target_le_of_rejected
      (mul_nonneg (by positivity) (Real.log_nonneg (by
        have := g.two_le_t (show 1 ≤ k + 2 by omega)
        have : g.t (k + 2) ≤ t' := (g.t_le_imedEnd hθ2).trans h1
        exact_mod_cast (show 1 ≤ t' by omega)))) hD hrej'' hK₁

end Incognita.P000
