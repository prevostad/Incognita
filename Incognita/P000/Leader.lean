/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StackEvents
public import Incognita.P000.Deviations
public import Incognita.P000.Stacks
public import Incognita.P000.Structure

/-! # P000: the leader when `x > 1`

Proof of the frozen statement `Incognita.Statements.P000.leader_xsup`
([INC-P000, Lemma `lem:leaderA`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it (its reward at the round `n` is
`X (A n) (pullCount A (A n) n)`).

The bridges from the run to the stacks ([INC-P000, Lemma `lem:stacks`(ii)]): at a cutoff `r`, with
`N = N_c(r)`,
* `pseudoMean_zero_history_eq_stack`: the empirical mean of `c` is `(∑_(k < N) X c k) / N`;
* `pseudoKinf_zero_history_le_dInf_stack`: the dual formula of `𝒦_inf(ν̂_c(r), μ)` is at most the
  primal `𝒦_inf(ν̂_(c,N), μ)` of the first `N` values of the stack (Lemma `lem:primal`, the
  direction "dual ≤ primal");
* `abs_pseudoMean_zero_sub_le_of_mem_accurate`: on the event `𝒜` of the stacks, every arm well
  sampled at `r` has an accurate empirical mean (the trace of `𝒜` on the run).

`leader_xsup` then follows the steps of `hyAlg_ae_integral_leader_eq_iSup` (the "almost every
run" form) with the every-run statements `batch_structure_xsup` (Lemma `lem:structA`) and
`threshold_xsup` (Lemma `lem:thrA`) in place of their "almost every run" forms, and the events of
the stacks in place of their traces.
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

section Bridges

variable {α : Type*} [DecidableEq α] {Ω : Type*} {O : ℕ → Ω → Unit}
  {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- [INC-P000, Lemma `lem:stacks`(ii), the empirical means] Along a run whose rewards are read on
the stacks `X`, the empirical mean of `c` at a cutoff `r` (`HY.pseudoMean 0` of the history of the
rounds `< r`) is the mean `(∑_(k < N) X c k) / N` of the first `N = N_c(r)` values of the stack of
`c`. -/
lemma pseudoMean_zero_history_eq_stack (X : α → ℕ → ℝ)
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω)) (r : ℕ) (c : α) :
    HY.pseudoMean 0 (history O A Y r ω) r c =
      (∑ k ∈ Finset.range (pullCount A c r ω), X c k) / pullCount A c r ω := by
  unfold HY.pseudoMean
  rw [HY.sum_ind_mul_feedback_history le_rfl, HY.count_history le_rfl, add_zero,
    ← Finset.sum_filter, sum_filter_eq_sum_range_pullCount X hXY (fun y ↦ y)]

/-- [INC-P000, Lemma `lem:stacks`(ii), the empirical divergences] Along a run whose rewards are
read on the stacks `X` (values in `[0, 1]`), at a cutoff `r` with `N = N_c(r) ≥ 1` and a level
`μ < 1`, the dual formula `𝒦_inf(ν̂_c(r), μ)` of HY (`HY.pseudoKinf 0`) is at most the primal
`𝒦_inf(ν̂_(c,N), μ)` of the empirical law of the first `N` values of the stack of `c`: each term
of the dual supremum is `E_(ν̂_(c,N))[log (1 - λ (X - μ))]` (`integral_empirical`), at most the
primal by `ofReal_dual_le_dInf`. -/
lemma pseudoKinf_zero_history_le_dInf_stack {X : α → ℕ → ℝ}
    (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω)) {r : ℕ} {c : α} {μ : ℝ}
    (hμ : μ < 1) (hN : 1 ≤ pullCount A c r ω) :
    HY.pseudoKinf 0 (history O A Y r ω) r c μ ≤
      LMLExplore.Bandits.dInf unitLaws ((pullCount A c r ω : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range (pullCount A c r ω), Measure.dirac (X c k)) μ := by
  refine HY.pseudoKinf_le_of_forall hμ fun q hq0 hq1 ↦ ?_
  have hF : HY.pseudoLogMean 0 (history O A Y r ω) r c q μ =
      ∫ x, Real.log (1 - q * (x - μ)) ∂((pullCount A c r ω : ℝ≥0∞)⁻¹ •
        ∑ k ∈ Finset.range (pullCount A c r ω), Measure.dirac (X c k)) := by
    unfold HY.pseudoLogMean
    rw [HY.sum_ind_mul_history le_rfl c (fun x ↦ Real.log (1 - q * (x - μ))),
      HY.count_history le_rfl, ← Finset.sum_filter,
      sum_filter_eq_sum_range_pullCount X hXY (fun x ↦ Real.log (1 - q * (x - μ))),
      integral_empirical, zero_mul, add_zero, add_zero, div_eq_inv_mul]
  rw [hF]
  exact ofReal_dual_le_dInf (empirical_mem_unitLaws hN fun k _ ↦ hX c k) hq0 hq1

/-- [INC-P000, Definition `def:evA`, the trace of `𝒜` on the run] Along a run whose rewards are
read on the stacks `X`, if `X ∈ 𝒜 = EvA.accurate ν ε U` and every count at the cutoff `r` is
positive, then every arm well sampled at `r` (`U ≤ 2 N_c(r)`) has `|m̂_c(r) - m_c| ≤ ε`. -/
lemma abs_pseudoMean_zero_sub_le_of_mem_accurate [MeasurableSpace α]
    {ν : ProbabilityTheory.Kernel α ℝ} {ε : ℝ} {U : ℕ} {X : α → ℕ → ℝ}
    (hXY : ∀ n, Y n ω = X (A n ω) (pullCount A (A n ω) n ω))
    (hacc : X ∈ EvA.accurate ν ε U) {r : ℕ} (hN : ∀ c, 1 ≤ pullCount A c r ω) (c : α)
    (hc : U ≤ 2 * pullCount A c r ω) :
    |HY.pseudoMean 0 (history O A Y r ω) r c - ∫ y, id y ∂(ν c)| ≤ ε := by
  rw [pseudoMean_zero_history_eq_stack X hXY]
  exact hacc c _ (hN c) (by exact_mod_cast hc)

end Bridges

/-- [INC-P000, Lemma `lem:leaderA`] In the setting of the appendix "Upper bound when `x > 1`", for
every outcome `X` of the reward stacks and every run of HY on it, `ε ∈ (0, ε̄]` and `ℓ ≥ ℓ_A` with
`2 w₀ ≤ ε U_ℓ`: on `𝒜_(ℓ-1) ∩ 𝒜_ℓ ∩ 𝒱_ℓᶜ ∩ Π_ℓᶜ`, (i) some optimal arm is well sampled at `t_ℓ`,
the reference `r_ℓ` is optimal and `m⋆ - 2ε ≤ μ̂_ℓ ≤ m⋆ + ε`; (ii) every sub-optimal `c` has
`m̂_c(t_ℓ) < m⋆ - 3ε` and `K̃_ℓ(c) ≥ K̂_ℓ(c) ≥ ε²/8`; (iii) the leader `ĉ_ℓ` is optimal; and on
`𝒜_(ℓ-1)` alone, `μ̂_(ℓ-1) ≤ m⋆ + ε`.

Proof: (S2) at `ℓ - 2` (`batch_structure_xsup`) makes the leader `ĉ_(ℓ-2)` well sampled at
`t_(ℓ-1)`, so on `𝒜_(ℓ-1)` the reference `r_(ℓ-1)` is accurate and `μ̂_(ℓ-1) ≤ m⋆ + ε` (the last
claim). (S3) at `ℓ - 1` and `h_(ℓ-1) = h̄_(ℓ-1)` (`threshold_xsup`) give (eq:rejA): every arm `c`
poorly sampled at `t_ℓ` has `N_c(t_(ℓ-1)) 𝒦_inf(ν̂_c(t_(ℓ-1)), ρ) ≥ z_ℓ` for every
`ρ ∈ [μ̂_(ℓ-1), 1)`, which the bridge `pseudoKinf_zero_history_le_dInf_stack` carries to the
stacks. (i): if no optimal arm were well sampled at `t_ℓ`, the reference `r_(ℓ-1)`, well sampled
at `t_ℓ` by (S3), would be sub-optimal, so `μ̂_(ℓ-1) ≤ m₂ + ε` and the stacks would be in `𝒱_ℓ`.
(ii), (iii): the step `reference_and_leader_optimal_of_accurate`, with the arms poorly sampled at
`t_ℓ` of empirical mean at least `m⋆ - 3ε` excluded by `Π_ℓᶜ`. The hypotheses on the limit `x`,
on the limits of `θ`, `γ`, on the tilts and on `η_g` are not used beyond (R2) of `hlA`. -/
@[nolint unusedArguments]
theorem leader_xsup {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs θ γ : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as : α} (has : Bandits.gap ν as = 0)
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
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb)
    {ℓ : ℕ} (hℓ : lA ≤ ℓ) (hw : 2 * w₀ ≤ ε * g.netSize β ℓ) :
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) ∩
        Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β ℓ) ∩
        (Incognita.BatchedBandits.EvA.rejectedOpt as (ms - Δ + ε) (z ℓ) (g.netSize β ℓ))ᶜ ∩
        (Incognita.BatchedBandits.EvA.climbs ν ms ε (z ℓ) (g.netSize β ℓ))ᶜ →
      -- (i)
      ((∃ c, Bandits.gap ν c = 0 ∧ g.netSize β ℓ ≤ 2 * Learning.pullCount A c (g.t ℓ) ω) ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.reference w₀
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ)) = 0 ∧
        ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω)
          (g.t ℓ) (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω)
            (g.t ℓ) (g.netSize β ℓ)) ∧
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ)) ≤ ms + ε) ∧
      -- (ii)
      (∀ c, 0 < Bandits.gap ν c →
        (∑ i ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω), X c i) /
            Learning.pullCount A c (g.t ℓ) ω < ms - 3 * ε ∧
          ENNReal.ofReal (ε ^ 2 / 8) ≤ Incognita.BatchedBandits.HY.testKinf w₀
            (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) c ∧
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              (g.netSize β ℓ) c ≤
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
              c) ∧
      -- (iii)
      Bandits.gap ν (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)) = 0) ∧
    -- the last claim
    (X ∈ Incognita.BatchedBandits.EvA.accurate ν ε (g.netSize β (ℓ - 1)) →
      Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (ℓ - 1)) ω)
          (g.t (ℓ - 1)) (Incognita.BatchedBandits.HY.reference w₀
            (Learning.history O A Y (g.t (ℓ - 1)) ω) (g.t (ℓ - 1)) (g.netSize β (ℓ - 1))) ≤
        ms + ε) := by
  -- the instance: means, gaps, the constants
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfb : ∀ r i, (history O A Y r ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ i ↦ hY i
  set m : α → ℝ := fun c ↦ ∫ y, id y ∂(ν c) with hm
  have hle_ms : ∀ c, m c ≤ ms := fun c ↦ hms ▸ le_ciSup (Set.finite_range _).bddAbove c
  have hms1 : ms < 1 := hms ▸ hν.2
  have hm0 : ∀ c, 0 ≤ m c := fun c ↦ (integral_id_mem_Icc_of_mem_unitLaws (hν.1 c)).1
  have hgap : ∀ c, Bandits.gap ν c = ms - m c := fun c ↦ by rw [hms]; rfl
  have hopt : ∀ c, Bandits.gap ν c = 0 ↔ m c = ms := fun c ↦ by
    rw [hgap]; constructor <;> intro h <;> linarith
  have hsubopt : ∀ c, m c < ms → m c ≤ ms - Δ := fun c hc ↦ by
    have := hΔ.2 c (by rw [hgap]; linarith)
    rw [hgap] at this
    linarith
  have hεΔ : εb ≤ Δ / 5 := hεb ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : εb ≤ (1 - ms) / 2 := hεb ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hN : ∀ k, 1 ≤ k → ∀ c, 1 ≤ pullCount A c (g.t k) ω :=
    fun _ hk c ↦ one_le_pullCount_of_run g w₀ β ωs θ γ O A Y ω hrun hk c
  -- write `ℓ = k + 2`
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  have hzk : z (k + 2) + w₀ * Real.log (1 / (1 - (ms + εb))) =
      (1 - γ (k + 1)) * g.ratio k ^ 2 * g.logEnd (k + 1) := by
    rw [hz, Grid.logEnd]
    simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel]
    ring
  simp only [show k + 2 - 1 = k + 1 from rfl]
  -- (S2) at `k` and (S3) at `k + 1`, with the threshold `h_(k+1) = h̄_(k+1)`
  obtain ⟨-, ⟨-, hW₀⟩, -, -, -⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
    hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k) (by omega) _ rfl _
    rfl _ (fun _ _ ↦ rfl)
  obtain ⟨-, -, hS3, hRef, -⟩ := batch_structure_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ
    hθ₀ hγ₀ ν hν hms hΔ hθc hcθ hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 1) (by omega) _
    rfl _ rfl _ (fun _ _ ↦ rfl)
  have hthr := (threshold_xsup hK g hx hg hw₀ hβ hωs hωs_anti hθ hγ hθ₀ hγ₀ ν hν hms hΔ hθc hcθ
    hεθ hεb hηg hlA5 hlA O A Y ω hY hrun (ℓ := k + 1) (by omega) _ rfl).2
  simp only [Nat.add_sub_cancel] at hS3 hRef hthr
  -- the reference at `t_(k+1)`, on `𝒜_(k+1)`
  set r₁ := HY.reference w₀ (history O A Y (g.t (k + 1)) ω) (g.t (k + 1)) (g.netSize β (k + 1))
    with hr₁
  set μ₁ := HY.pseudoMean w₀ (history O A Y (g.t (k + 1)) ω) (g.t (k + 1)) r₁ with hμ₁
  have hlast : X ∈ EvA.accurate ν ε (g.netSize β (k + 1)) → μ₁ ≤ m r₁ + ε := fun hA ↦
    (netSize_le_two_mul_pullCount_reference_and_le hw₀ m (hfb _) hW₀
      (abs_pseudoMean_zero_sub_le_of_mem_accurate hXY hA (hN (k + 1) (by omega)))).2
  -- (eq:rejA): the arms poorly sampled at `t_(k+2)` were rejected at `t_(k+1)`
  have hrejA : ∀ c, ¬ g.netSize β (k + 2) ≤ 2 * pullCount A c (g.t (k + 2)) ω →
      μ₁ ≤ ms + εb → ∀ ρ, μ₁ ≤ ρ → ρ < 1 →
      ENNReal.ofReal (z (k + 2)) ≤ (pullCount A c (g.t (k + 1)) ω : ℝ≥0∞) *
        LMLExplore.Bandits.dInf unitLaws ((pullCount A c (g.t (k + 1)) ω : ℝ≥0∞)⁻¹ •
          ∑ i ∈ Finset.range (pullCount A c (g.t (k + 1)) ω), Measure.dirac (X c i)) ρ := by
    intro c hc hμ ρ hμρ hρ
    obtain ⟨-, ⟨-, hrej⟩, -⟩ := hS3 c hc
    rw [hthr] at hrej
    refine (ofReal_le_pullCount_mul_pseudoKinf_zero hw₀ (hfb _) (hN (k + 1) (by omega) c) hrej
      hμ (by linarith) hzk.le hμρ hρ).trans ?_
    gcongr
    exact pseudoKinf_zero_history_le_dInf_stack hX hXY hρ (hN (k + 1) (by omega) c)
  refine ⟨fun ⟨⟨⟨hA₁, hA₂⟩, hV⟩, hPi⟩ ↦ ?_, fun hA ↦ (hlast hA).trans (by linarith [hle_ms r₁])⟩
  have hμ₁m : μ₁ ≤ m r₁ + ε := hlast hA₁
  have hμ₁ms : μ₁ ≤ ms + ε := hμ₁m.trans (by linarith [hle_ms r₁])
  have hμ₁b : μ₁ ≤ ms + εb := hμ₁ms.trans (by linarith)
  -- (i): some optimal arm is well sampled at `t_(k+2)`, else the stacks are in `𝒱_(k+2)`
  have hi : ∃ a, m a = ms ∧ g.netSize β (k + 2) ≤ 2 * pullCount A a (g.t (k + 2)) ω := by
    by_contra hno
    push Not at hno
    have hr₁sub : m r₁ < ms := lt_of_le_of_ne (hle_ms r₁) fun he ↦ (hno r₁ he).not_ge hRef
    have has' : ¬ g.netSize β (k + 2) ≤ 2 * pullCount A as (g.t (k + 2)) ω :=
      (hno as ((hopt as).1 has)).not_ge
    have hrej := hrejA as has' hμ₁b (ms - Δ + ε) (hμ₁m.trans (by linarith [hsubopt r₁ hr₁sub]))
      (by linarith)
    refine hV ⟨pullCount A as (g.t (k + 1)) ω, hN (k + 1) (by omega) as, ?_, hrej⟩
    have hmono := pullCount_mono (A := A) as (g.strictMono.monotone (by omega : k + 1 ≤ k + 2)) ω
    have : 2 * pullCount A as (g.t (k + 1)) ω < g.netSize β (k + 2) := by omega
    exact_mod_cast this
  -- the arms poorly sampled at `t_(k+2)` have a low mean, else the stacks are in `Π_(k+2)`
  have hpoor : ∀ c, m c < ms → 2 * pullCount A c (g.t (k + 2)) ω < g.netSize β (k + 2) →
      HY.pseudoMean 0 (history O A Y (g.t (k + 2)) ω) (g.t (k + 2)) c < ms - 3 * ε := by
    intro c hc hcW
    by_contra hge
    push Not at hge
    have hrej := hrejA c (by omega) hμ₁b (ms + ε) hμ₁ms (by linarith)
    have hmono := pullCount_mono (A := A) c (g.strictMono.monotone (by omega : k + 1 ≤ k + 2)) ω
    refine hPi ⟨c, hc, pullCount A c (g.t (k + 1)) ω, pullCount A c (g.t (k + 2)) ω,
      hN (k + 1) (by omega) c, hmono, by exact_mod_cast hcW, hrej, ?_⟩
    rwa [← pseudoMean_zero_history_eq_stack X hXY]
  -- (i)–(iii) at `t_(k+2)`
  obtain ⟨h1, h2, h3⟩ := reference_and_leader_optimal_of_accurate hw₀ hε m (hfb _)
    (g.one_le_netSize β _) hw hle_ms hm0 (hN (k + 2) (by omega)) (m₂ := ms - Δ) hsubopt
    (by linarith) (fun c hc ↦ by linarith [hsubopt c hc]) (by linarith)
    (abs_pseudoMean_zero_sub_le_of_mem_accurate hXY hA₂ (hN (k + 2) (by omega))) hi hpoor
  obtain ⟨a, ha, haW⟩ := hi
  refine ⟨⟨⟨a, (hopt a).2 ha, haW⟩, (hopt _).2 h1.1, h1.2.1, h1.2.2⟩, fun c hc ↦ ?_,
    (hopt _).2 h3⟩
  have hc' : m c < ms := by rw [hgap] at hc; linarith
  obtain ⟨h2a, h2b, h2c⟩ := h2 c hc'
  rw [pseudoMean_zero_history_eq_stack X hXY] at h2a
  exact ⟨h2a, h2b, h2c⟩

end Incognita.P000
