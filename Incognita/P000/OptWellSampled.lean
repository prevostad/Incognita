/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.GoodHigh

/-! # P000: an optimal arm is well sampled when `x = 1`

Proof of the frozen statement `Incognita.Statements.P000.opt_well_sampled_xone`
([INC-P000, Lemma `lem:optW`]), with exactly the frozen type, for every outcome `X` of the reward
stacks and every run of HY on it. The proof is that of the "almost every run" form
`hyAlg_ae_integral_reference_eq_iSup` (`HY/HighBatches.lean`), with `hrun` in place of
`hyAlg_ae_action_eq`, the water level of Definition `def:water` in place of the IMED index
(`good_high_batches_xone`), and the events `𝒟_j`, `𝒱⋆_j` of the stacks in place of their traces
on the run:

* `exists_le_two_mul_pullCount_opt_of_run`: Steps 1–3 of the paper's proof, some optimal arm is
  well sampled at `t_(j-1)` (else the chain `exists_mem_le_mul_dInf_stack_of_run`, on `S_go,j`
  without its largest batch, puts the stacks in `𝒱⋆_j`);
* `opt_well_sampled_xone`: Step 4, the reference and the test level.
-/

@[expose] public section

open Learning
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, proof of Lemma `lem:optW`, Steps 1–3] In the setting of `opt_well_sampled_xone`
(with only the conditions `U_(j-1)/2 ≤ t_j^(1-δ)` on the net size `U_(j-1)`): on `𝒟_jᶜ ∩ (𝒱⋆_j)ᶜ`,
some optimal arm `a'` has `U_(j-1) ≤ 2 N_(a')(t_(j-1))`.

Proof, by contradiction: if every optimal arm has `2 N(t_(j-1)) < U_(j-1)`, Step 1: the leaders of
the high batches have `N(t_(j-1)) ≥ t_j^(1-δ) ≥ U_(j-1)/2` (`good_high_batches_xone`), so they are
sub-optimal and the levels of the good high batches are at most `m₂ + ε`; Step 2: `a⋆` has fewer
than `u_j` observations at the start of every good high batch (else its pseudo-mean, hence the
leader's, is at least `m⋆ - 2ε > m₂ + ε`, `HY.sub_two_mul_le_pseudoMean_leader`); Step 3: the
chain `exists_mem_le_mul_dInf_stack_of_run` on `S_go,j` without its largest batch `i_m` (at least
`M_ε + 1` batches, `N_(a⋆)(t_(i_m - 1)) < u_j` by Step 2) puts the stacks in `𝒱⋆_j`. -/
lemma exists_le_two_mul_pullCount_opt_of_run {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j)
    (hU₁ : (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ))
    (hacc : X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))))
    (hV : X ∉ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) :
    ∃ c, ∫ y, id y ∂(ν c) = ms ∧
      g.netSize β (j - 1) ≤ 2 * Learning.pullCount A c (g.t (j - 1)) ω := by
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfbH : ∀ r k, (history O A Y r ω k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ k ↦ hY k
  have hj2 : 2 ≤ j := hlW.trans hjW
  -- the instance: means and gaps
  set m : α → ℝ := fun c ↦ ∫ y, id y ∂(ν c) with hm
  have hle_ms : ∀ c, m c ≤ ms := fun c ↦ hms ▸ le_ciSup (Set.finite_range _).bddAbove c
  have hgap : ∀ c, Bandits.gap ν c = ms - m c := fun c ↦ by rw [hms]; rfl
  have hsubopt : ∀ c, m c < ms → m c ≤ ms - Δ := fun c hc ↦ by
    have := hΔ.2 c (by rw [hgap]; linarith)
    rw [hgap] at this
    linarith
  have has' : m as = ms := by rw [hgap] at has; linarith
  have hεΔ : ε ≤ Δ / 5 := hεε₀.trans (hε₀ ▸ (min_le_left _ _).trans (min_le_left _ _))
  -- the constants (Lemma `lem:constC`)
  obtain ⟨hca, -, hcc, hcd⟩ := constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀
    hη₀ hδ rfl hε hεε₀
  obtain ⟨-, ⟨hgap2, hpos2⟩, hMeu, -, hwu⟩ := hca j hj₀
  obtain ⟨-, -, -, hm2pos, -, hms1, hκ2, -, -, -, -, -⟩ := hcc
  obtain ⟨-, -, -, -, hδ0, hδ12, hδprod⟩ := hcd
  rw [← hMe] at hMeu
  set u := (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) with hu_def
  set Lj := Real.log (g.t j) with hLj
  have hLj0 : 0 < Lj := pos_of_mul_pos_right hpos2 (by linarith)
  have hYv : 0 < (1 - δ) * Lj - Real.log u := hpos2.trans_le hgap2
  -- the good high batches (Lemma `lem:goodhigh`)
  set Shi : Finset ℕ := (Finset.Ico 2 j).filter fun i ↦
      (((1 - δ) * Real.log (g.t j) : ℝ) : EReal) ≤
        ⨅ c, ((((Learning.pullCount A c (g.t i) ω : ENNReal) *
            Incognita.BatchedBandits.HY.imedKinf w₀ (Learning.history O A Y (g.t (i - 1)) ω)
              (g.t (i - 1)) c / ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
          ((Real.log (Learning.pullCount A c (g.t i) ω) : ℝ) : EReal)) with hShi
  set Sgo : Finset ℕ := Shi.filter fun i ↦ (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤
      Learning.pullCount A (Incognita.BatchedBandits.HY.leader w₀
        (Learning.history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) (g.t (i - 1)) ω with hSgo
  obtain ⟨⟨-, hstep1, -⟩, hgo, hlead⟩ := good_high_batches_xone hK g hg hw₀ hβ hωs hωs_anti
    hωs_lim ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun hj₀ hjy
    hlW hW hjW hl10 hjl10 Shi Sgo hShi hSgo
  have hlev := hlead hacc
  have hSne : Sgo.Nonempty := Finset.card_pos.mp ((Nat.succ_pos _).trans_le hgo)
  have hSJ : ∀ i ∈ Sgo, 2 ≤ i ∧ i ≤ j - 1 := fun i hi ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
    omega
  have hmonoN : ∀ c k k', k ≤ k' →
      (pullCount A c (g.t k) ω : ℝ) ≤ pullCount A c (g.t k') ω :=
    fun c k k' hkk' ↦ by exact_mod_cast pullCount_mono (A := A) c (g.strictMono.monotone hkk') ω
  have hκpos : ∀ r', 0 < r' → r' < 1 → 0 < Real.log (1 / (1 - r')) := fun r' h0 h1 ↦
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  by_contra hno
  push Not at hno
  -- Step 1: the leaders of the good high batches are sub-optimal, with levels at most `m₂ + ε`
  have hlv : ∀ i ∈ Sgo, HY.pseudoMean w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))
      (HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1))) ≤ ms - Δ + ε := by
    intro i hi
    set L := HY.leader w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) with hL
    have hNL := hstep1 i (Finset.mem_filter.mp hi).1
    have hsub : m L < ms := lt_of_le_of_ne (hle_ms L) fun heq ↦ by
      have h1 : ((2 * pullCount A L (g.t (j - 1)) ω : ℕ) : ℝ) < g.netSize β (j - 1) := by
        exact_mod_cast hno L heq
      push_cast at h1
      linarith [hmonoN L i (j - 1) (hSJ i hi).2]
    linarith [hlev i hi, hsubopt L hsub]
  -- Step 2: `a⋆` is poorly observed at the starts of the good high batches
  have hpoor : ∀ i ∈ Sgo, (pullCount A as (g.t (i - 1)) ω : ℝ) < u := by
    intro i hi
    by_contra hge
    have hge := not_lt.mp hge
    have hcnt : HY.count (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) as =
        pullCount A as (g.t (i - 1)) ω := HY.count_history le_rfl as
    have hN1i := one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun
      (show 1 ≤ i - 1 by have := (hSJ i hi).1; omega) as
    have hdev : |HY.pseudoMean 0 (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) as - m as| ≤ ε := by
      rw [pseudoMean_zero_history_eq_stack X hXY]
      exact hacc as _ hN1i (by linarith)
    have hlow := HY.sub_two_mul_le_pseudoMean_leader
      (h := history O A Y (g.t (i - 1)) ω) (r := g.t (i - 1)) (c := as) hw₀ hε.le (hfbH _)
      (by rw [hcnt]; exact hN1i) (by rw [hcnt]; exact hge) hwu hdev
    rw [has'] at hlow
    linarith [hlv i hi]
  -- Step 3: the chain on `S_go,j` without its largest batch
  set im := Sgo.max' hSne with him
  have himS : im ∈ Sgo := Sgo.max'_mem hSne
  set S' := Sgo.erase im with hS'
  have hS'card : S'.card = Sgo.card - 1 := Finset.card_erase_of_mem himS
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS'J : ∀ i ∈ S', 2 ≤ i ∧ i ≤ im - 1 := by
    intro i hi
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    have hle : i ≤ im := Sgo.le_max' i hiS
    exact ⟨(hSJ i hiS).1, by omega⟩
  have hcardM : Me ≤ S'.card - 1 := by omega
  -- the evidence of a high batch (Lemma `lem:highC`)
  have hev : ∀ i ∈ S',
      0 < HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) as (ms - Δ + ε) ∧
      HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) as (ms - Δ + ε) ≤
        ENNReal.ofReal (Real.log (1 / (1 - (ms - Δ + ε)))) ∧
      ENNReal.ofReal ((1 - δ) * Lj - Real.log u) ≤ (pullCount A as (g.t i) ω : ℝ≥0∞) *
        HY.pseudoKinf w₀ (history O A Y (g.t (i - 1)) ω) (g.t (i - 1)) as (ms - Δ + ε) := by
    intro i hi
    have hiS := Finset.mem_of_mem_erase hi
    obtain ⟨-, hiv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hiS).1
    exact high_batch_evidence hK g hg hw₀ hβ hωs hωs_anti hωs_lim O A Y ω hY hrun i
      (hSJ i hiS).1 _ hiv _ hm2pos.le (by linarith) (hlv i hiS) as u
      ((hmonoN as _ _ (hS'J i hi).2).trans (hpoor im himS).le) hYv
  obtain ⟨i, -, hn1, hnu, hn⟩ := exists_mem_le_mul_dInf_stack_of_run g hw₀ ωs g.hyTheta
    g.hyGamma O A Y ω hX hXY hrun hS'ne hS'J (hpoor im himS) hYv hm2pos.le (by linarith)
    (by linarith)
    (le_inv_pow_mul_div_of_le hδ0.le (by linarith) hcardM hpos2.le hgap2
      (hκpos _ hm2pos (by linarith)) hκ2 hMeu) hev
  -- the first case is `𝒱⋆_j`: `(1 - 4δ) L_j ≤ (1 - δ)((1 - δ) L_j - log u) - w₀ κ(m₂ + ε)`
  have hfinal : (1 - 4 * δ) * Lj ≤ (1 - δ) * ((1 - δ) * Lj - Real.log u) -
      w₀ * Real.log (1 / (1 - (ms - Δ + ε))) := by
    have h1 : (1 - δ) * ((1 - 2 * δ) * Lj) ≤ (1 - δ) * ((1 - δ) * Lj - Real.log u) :=
      mul_le_mul_of_nonneg_left hgap2 (by linarith)
    have h2 : (1 - 3 * δ) * Lj ≤ (1 - δ) * (1 - 2 * δ) * Lj :=
      mul_le_mul_of_nonneg_right hδprod hLj0.le
    have h3 := mul_le_mul_of_nonneg_left hκ2 hw₀
    obtain ⟨-, -, -, hwκ, -⟩ := hca j hj₀
    nlinarith
  exact hV ⟨_, hn1, hnu.le, (ENNReal.ofReal_le_ofReal hfinal).trans hn⟩

/-- [INC-P000, Lemma `lem:optW`] In the setting of the appendix "Upper bound when `x = 1`", for
every outcome `X` of the reward stacks and every run of HY on it, every optimal arm `a⋆`,
`ε ∈ (0, ε₀]` and `j ≥ ℓ₀(ε)` with `U_(j-1)/2 ≤ t_j^(1-δ)`, `u_j ≤ U_(j-1)/2` and
`2 w₀ ≤ ε U_(j-1)`: on `𝒟_jᶜ ∩ (𝒱⋆_j)ᶜ`, some optimal arm is in `W_(j-1)` and the reference
`r_(j-1)` is optimal, `m⋆ - 2ε ≤ μ̂_(j-1) ≤ m⋆ + ε`, and every sub-optimal `c ∈ W_(j-1)` has
`m̃_c(t_(j-1)) < m⋆ - 2ε`.

Proof: Steps 1–3 are `exists_le_two_mul_pullCount_opt_of_run`. Step 4: every arm of `W_(j-1)` has
at least `U_(j-1)/2 ≥ u_j` observations, hence an `ε`-accurate empirical mean on `𝒟_jᶜ`; a
sub-optimal one has `m̃_c ≤ m̂_c ≤ m₂ + ε < m⋆ - 2ε` (`ε ≤ Δ/5`), the optimal `a'` has
`m̃_(a') ≥ m̂_(a') - 2w₀/U_(j-1) ≥ m⋆ - 2ε` (Lemma `lem:pseudo`(iii)), and the reference, the best
pseudo-mean of `W_(j-1)` (`HY.reference_spec`), is optimal with `m⋆ - 2ε ≤ μ̂_(j-1) ≤ m⋆ + ε`. As
the paper notes, the last condition `t_(j-1) ≥ K U_(j-1)` is not used. -/
@[nolint unusedArguments]
theorem opt_well_sampled_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    {j : ℕ}
    -- `j ≥ ℓ₀'(ε)`
    (hj₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j))
    -- `j ≥ ℓ_y(ε)`
    (hjy : ∀ j' : ℕ, j ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε)
    -- `j ≥ ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    (hjW : lW ≤ j)
    -- `j ≥ ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    (hjl10 : l10 ≤ j)
    (hU₁ : (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ))
    (hU₂ : (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2)
    (hU₃ : 2 * w₀ ≤ ε * g.netSize β (j - 1))
    (_hU₄ : (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) :
    X ∈ Incognita.BatchedBandits.EvA.accurate ν ε
        (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      X ∉ Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
        ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      -- an optimal arm in `W_(j-1)`, and the reference is optimal
      ((∃ c, Bandits.gap ν c = 0 ∧
          g.netSize β (j - 1) ≤ 2 * Learning.pullCount A c (g.t (j - 1)) ω) ∧
        Bandits.gap ν (Incognita.BatchedBandits.HY.reference w₀
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1))) = 0) ∧
      -- the test level is accurate
      (ms - 2 * ε ≤ Incognita.BatchedBandits.HY.pseudoMean w₀
          (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
          (Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (g.netSize β (j - 1))) ∧
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
            (g.t (j - 1)) (Incognita.BatchedBandits.HY.reference w₀
              (Learning.history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1))) ≤
          ms + ε) ∧
      -- the sub-optimal arms of `W_(j-1)` look sub-optimal
      ∀ c, 0 < Bandits.gap ν c →
        g.netSize β (j - 1) ≤ 2 * Learning.pullCount A c (g.t (j - 1)) ω →
        Incognita.BatchedBandits.HY.pseudoMean w₀ (Learning.history O A Y (g.t (j - 1)) ω)
          (g.t (j - 1)) c < ms - 2 * ε := by
  intro hacc hV
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  have hfbH : ∀ r k, (history O A Y r ω k).feedback ∈ Set.Icc (0 : ℝ) 1 := fun _ k ↦ hY k
  have hj2 : 2 ≤ j := hlW.trans hjW
  -- the instance: means and gaps
  set m : α → ℝ := fun c ↦ ∫ y, id y ∂(ν c) with hm
  have hle_ms : ∀ c, m c ≤ ms := fun c ↦ hms ▸ le_ciSup (Set.finite_range _).bddAbove c
  have hgap : ∀ c, Bandits.gap ν c = ms - m c := fun c ↦ by rw [hms]; rfl
  have hsubopt : ∀ c, m c < ms → m c ≤ ms - Δ := fun c hc ↦ by
    have := hΔ.2 c (by rw [hgap]; linarith)
    rw [hgap] at this
    linarith
  have hεΔ : ε ≤ Δ / 5 := hεε₀.trans (hε₀ ▸ (min_le_left _ _).trans (min_le_left _ _))
  -- Steps 1–3: some optimal arm is well sampled at `t_(j-1)`
  obtain ⟨a', ha'm, ha'W⟩ := exists_le_two_mul_pullCount_opt_of_run hK g hg hw₀ hβ hωs hωs_anti
    hωs_lim ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun hj₀
    hjy hlW hW hjW hl10 hjl10 hU₁ hacc hV
  -- Step 4: the arms of `W_(j-1)` have accurate means (`u_j ≤ U_(j-1)/2`)
  set h := history O A Y (g.t (j - 1)) ω with hh
  have hcnt : ∀ c, HY.count h (g.t (j - 1)) c = pullCount A c (g.t (j - 1)) ω :=
    fun c ↦ HY.count_history le_rfl c
  have hU1 : 1 ≤ g.netSize β (j - 1) := g.one_le_netSize β _
  have haccW : ∀ c, g.netSize β (j - 1) ≤ 2 * pullCount A c (g.t (j - 1)) ω →
      |HY.pseudoMean 0 h (g.t (j - 1)) c - m c| ≤ ε := by
    intro c hc
    have hN1 := one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun
      (show 1 ≤ j - 1 by omega) c
    rw [hh, pseudoMean_zero_history_eq_stack X hXY]
    refine hacc c _ hN1 ?_
    have : ((g.netSize β (j - 1) : ℕ) : ℝ) ≤ ((2 * pullCount A c (g.t (j - 1)) ω : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at this
    linarith
  -- the sub-optimal arms of `W_(j-1)` have pseudo-means below `m₂ + ε < m⋆ - 2ε`
  have hsubW : ∀ c, m c < ms → g.netSize β (j - 1) ≤ 2 * pullCount A c (g.t (j - 1)) ω →
      HY.pseudoMean w₀ h (g.t (j - 1)) c < ms - 2 * ε := by
    intro c hc hcW
    have := HY.pseudoMean_le_add_of_abs_sub_le hw₀ (haccW c hcW) (fun k ↦ (hfbH _ k).1)
    linarith [hsubopt c hc]
  -- the optimal arm `a'` has a pseudo-mean at least `m⋆ - 2ε` (`2 w₀ ≤ ε U_(j-1)`)
  have hws' : HY.IsWellSampled h (g.t (j - 1)) (g.netSize β (j - 1)) a' :=
    (HY.isWellSampled_history_iff_le_pullCount le_rfl _ _).mpr ha'W
  have ha'low : ms - 2 * ε ≤ HY.pseudoMean w₀ h (g.t (j - 1)) a' := by
    have h1 := HY.pseudoMean_zero_sub_le_of_two_mul_le hw₀ (hfbH _) hU1
      (by rw [hcnt]; exact ha'W) hU₃
    have h2 := (abs_le.mp (haccW a' ha'W)).1
    linarith
  -- the reference is well sampled, at least as good as `a'`, hence optimal
  obtain ⟨hrefws, hrefge⟩ := HY.reference_spec (w₀ := w₀) hws'
  rw [HY.isWellSampled_history_iff_le_pullCount le_rfl] at hrefws
  set ref := HY.reference w₀ h (g.t (j - 1)) (g.netSize β (j - 1)) with href
  have hrefopt : m ref = ms :=
    le_antisymm (hle_ms ref) (not_lt.mp fun hlt ↦ by linarith [hsubW ref hlt hrefws])
  have hrefup : HY.pseudoMean w₀ h (g.t (j - 1)) ref ≤ ms + ε := by
    have := HY.pseudoMean_le_add_of_abs_sub_le hw₀ (haccW ref hrefws) (fun k ↦ (hfbH _ k).1)
    linarith [hle_ms ref]
  refine ⟨⟨⟨a', by rw [hgap]; linarith, ha'W⟩, by rw [hgap]; linarith⟩,
    ⟨ha'low.trans hrefge, hrefup⟩, fun c hc hcW ↦ hsubW c (by rw [hgap] at hc; linarith) hcW⟩

end Incognita.P000
