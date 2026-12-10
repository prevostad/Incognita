/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Amb.Basic
public import Incognita.P000.GoodHigh
public import Incognita.P000.PullsXOne

/-! # P000: a sub-optimal arm passes the consistency test when `x = 1`

Proof of the frozen statement `Incognita.Statements.P000.consistency_test_xone`
([INC-P000, Lemma `lem:amb`], the deterministic part, Steps 1–4 of its proof), with exactly the
frozen type, for every outcome `X` of the reward stacks and every run of HY on it.

The proof is the one of the "almost every run" form
`hyAlg_ae_ofReal_mul_threshold_le_count_mul_testKinf` (`HY/Amb/Basic.lean`), with the every-run
statements of the appendix in place of their "almost every run" forms:

* Step 1 at `j = ℓ + 1` and Step 2 at `j = ℓ`: Lemma `lem:fewC` (`few_observations_xone`) outside
  `𝒱⋆_j`, `𝒱^a_j` puts the outcome in `𝒢_j ∪ 𝒪_j`, so Lemma `lem:pullsC`(i) (`pulls_xone`) gives
  `a ∉ {ĉ_(j-1), r_(j-1)}` and `K̂_(j-1)(a) ≥ ε²/8`;
* Lemma `lem:optW` (`opt_well_sampled_xone`) at `j = ℓ + 1`: an optimal arm is well sampled at
  `t_ℓ` and the test level is below `m⋆ + ε`;
* Lemma `lem:logcountC` (`log_count_xone`) at `j = ℓ + 1` and `j = ℓ`: `N_a(t_ℓ) ≥ n_ℓ` and
  `N_a(t_(ℓ-1)) ≥ n_ℓ`;
* Steps 3–4: the test levels are accurate on `Acc_ℓ`, the divergences of `a` on `KC_ℓ`
  (`HY.testKinf_le_old`, `HY.le_testKinf_new`, through the bridges between HY's dual `𝒦_inf` and
  the primal `𝒦_inf` of the stacks), and `HY.ofReal_mul_threshold_le_count_mul_testKinf` gives the
  rejection.
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, Lemma `lem:amb`, the deterministic part] With `ε ∈ (0, ε₀]`, `ℓ ≥ ℓ₄(ε)` (the
rank unfolded into every `l4` with its properties) and an outcome `X` of the stacks outside
`E^amb_ℓ(ε)`, along every run of HY reading `X`: `a` is neither the leader `ĉ_ℓ` nor the reference
`r_ℓ`, `K̂_ℓ(a) ≥ ε²/8`, and `a` is rejected at `t_ℓ` (`K̂_ℓ(a) > 0` and `N_a(t_ℓ) K̂_ℓ(a) ≥ h_ℓ`).

Proof: Steps 1–2 of the paper (`lem:fewC`, `lem:pullsC`(i), `lem:optW`, `lem:logcountC` at
`j = ℓ + 1` and `j = ℓ`), then the accurate test levels (`Acc_ℓ`) and divergences (`KC_ℓ`) bound
the old and new test divergences, and Steps 3–4 are
`HY.ofReal_mul_threshold_le_count_mul_testKinf`. -/
theorem consistency_test_xone {α : Type*} [Fintype α] [DecidableEq α]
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
    {cs ε₀ η₀ δ C0 yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    (_hC0 : C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)))
    (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (n : ℕ → ℕ) (hn : ∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (g.t ℓ) /
      (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊)
    -- the failure event `E^amb_ℓ(ε)`
    (Eamb : ℕ → Set (α → ℕ → ℝ))
    (hEamb : ∀ ℓ, Eamb ℓ =
      (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν (g.hyGamma ℓ * da * (1 - ms) / 64)
          (g.netSize β (ℓ - 1)))ᶜ ∪
        (Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
          Incognita.BatchedBandits.EvA.highDiv a ms
            (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`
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
    -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
    {l4 : ℕ}
    (hl4₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t (l4 - 1)) ∧
      (∀ j' : ℕ, l4 - 1 ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
      lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1)
    -- and (a)–(f) at every `ℓ' ≥ l4`
    (hl4 : ∀ ℓ' : ℕ, l4 ≤ ℓ' →
      -- (a)
      (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
        (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2 ∧
        2 * w₀ ≤ ε * g.netSize β (j - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) ∧
      -- (b)
      yb * Real.log (g.t ℓ') ≤ (g.netSize β ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
      -- (c)
      Real.exp 1 ≤ (n ℓ' : ℝ) ∧
      16 * yb / (g.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
      -- (d)
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ g.hyGamma ℓ' * da / 32 * n ℓ' ∧
      2 * w₀ / g.netSize β ℓ' ≤ g.hyGamma ℓ' * da * (1 - ms) / 64 ∧
      2 * (g.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
      -- (e)
      16 ≤ Real.log (g.t ℓ') ∧ Real.log (g.t ℓ') / 4 ≤ Real.log (g.t (ℓ' - 2)) ∧
      -- (f)
      AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
        (Set.Ici (Real.log (g.t ℓ'))))
    {ℓ : ℕ} (hℓ : l4 ≤ ℓ)
    -- the threshold `h_ℓ`
    (thr : ℝ) (hthr : thr = (1 - g.hyGamma ℓ) * g.ratio (ℓ - 1) ^ 2 *
      (if ℓ = 1 then g.logEnd 1 else
        Incognita.BatchedBandits.HY.threshold w₀ (g.logEnd ℓ) (g.ratio (ℓ - 1) ^ 2)
          (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.t (ℓ - 1)) (g.netSize β ℓ)
          (g.netSize β (ℓ - 1)))) :
    X ∉ Eamb ℓ →
      a ≠ Incognita.BatchedBandits.HY.leader w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) ∧
      a ≠ Incognita.BatchedBandits.HY.reference w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
        (g.netSize β ℓ) ∧
      ENNReal.ofReal (ε ^ 2 / 8) ≤ Incognita.BatchedBandits.HY.testKinf w₀
        (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ) (g.netSize β ℓ) a ∧
      -- `a` is rejected at `t_ℓ`
      (0 < Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
          (g.netSize β ℓ) a ∧
        ENNReal.ofReal thr ≤ (Learning.pullCount A a (g.t ℓ) ω : ENNReal) *
          Incognita.BatchedBandits.HY.testKinf w₀ (Learning.history O A Y (g.t ℓ) ω) (g.t ℓ)
            (g.netSize β ℓ) a) := by
  intro hE
  rw [hEamb ℓ] at hE
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨hDℓ, hVℓ⟩, hVaℓ⟩, hDℓ1⟩, hVℓ1⟩, hVaℓ1⟩, hAcc⟩, hlow, hhigh⟩ := hE
  simp only [EvA.highDiv, EvA.lowDiv, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hlow hhigh
  obtain ⟨hj0', hjy', hlW4, hl104⟩ := hl4₀
  have hℓ3 : 3 ≤ ℓ := by omega
  obtain ⟨ha4, hb4, hc4, hc4', hd4, hd4', hd4'', -, -, -⟩ := hl4 ℓ hℓ
  -- the constants (Lemma `lem:constC`(c), (d))
  obtain ⟨-, -, ⟨-, h2ε, -, -, -, hmsε1, -⟩, ⟨hda1, hda2, -, -, -, hδ1, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε hεε₀
  have hda0 : 0 < da := lt_of_lt_of_le hda2 hda1
  have hms1 : ms < 1 := by linarith
  have hms0 : 0 < ms := by linarith
  have hgap : ∀ c, Bandits.gap ν c = ms - ∫ y, id y ∂(ν c) := fun c ↦ by rw [hms]; rfl
  have hle_ms : ∀ c, (∫ y, id y ∂(ν c)) ≤ ms := fun c ↦ by
    have := hgap c
    have h0 : 0 ≤ Bandits.gap ν c := by
      rw [hgap, hms]
      exact sub_nonneg.mpr (le_ciSup (Finite.bddAbove_range fun b ↦ ∫ y, id y ∂(ν b)) c)
    linarith
  -- the ranks at every batch `j ≥ ℓ`
  have hj0 : ∀ j, l4 - 1 ≤ j → max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j) :=
    fun j hj ↦ hj0'.trans (g.logEnd_monotone hj)
  have hjy : ∀ j, l4 - 1 ≤ j → ∀ j' : ℕ, j ≤ j' →
      (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε :=
    fun j hj j' hj' ↦ hjy' j' (hj.trans hj')
  -- Steps 1–2: Lemmas `lem:fewC` and `lem:pullsC`(i) at `j ∈ {ℓ, ℓ + 1}`
  have key : ∀ j, ℓ ≤ j → j ≤ ℓ + 1 →
      X ∈ EvA.accurate ν ε (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      X ∉ EvC.optExplored as (ms - Δ + ε) ((1 - 4 * δ) * Real.log (g.t j))
        ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      X ∉ EvC.exploredClimbs a ms ε ((1 - 4 * δ) * Real.log (g.t j))
        ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) →
      a ≠ HY.leader w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) ∧
      a ≠ HY.reference w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1)) ∧
      ENNReal.ofReal (ε ^ 2 / 8) ≤ HY.testKinf w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
        (g.netSize β (j - 1)) a := by
    intro j hj1 hj2 hD hV hVa
    obtain ⟨hU1, hU2, hU3, hU4⟩ := ha4 j hj1 hj2
    have hfew := few_observations_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha
      hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun (hj0 j (by omega))
      (hjy j (by omega)) hlW hW (by omega) hl10 (by omega) hD
    have hlead := not_lt.mp fun h ↦ hV (hfew.1 h)
    have hmean := not_le.mp fun h ↦ hVa (hfew.2 h)
    obtain ⟨⟨hnl, hnr, -, hDt, hD8, -⟩, -, -⟩ := pulls_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti
      hωs_lim ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hyb hε hεε₀ rfl hMe X hX O A Y ω hXY
      hrun (hj0 j (by omega)) (hjy j (by omega)) hlW hW (by omega) hl10 (by omega) hU1 hU2 hU3 hU4
      _ rfl hD hV hlead ((lt_or_ge _ _).imp_right fun h ↦ ⟨h, hmean⟩)
    exact ⟨hnl, hnr, hD8.trans hDt⟩
  obtain ⟨hnl, hnr, hK8⟩ := key (ℓ + 1) (by omega) le_rfl hDℓ1 hVℓ1 hVaℓ1
  obtain ⟨hnl', -, -⟩ := key ℓ le_rfl (by omega) hDℓ hVℓ hVaℓ
  -- Lemma `lem:optW` at `j = ℓ + 1`: an optimal arm in `W_ℓ`, the test level below `m⋆ + ε`
  obtain ⟨hU1, hU2, hU3, hU4⟩ := ha4 (ℓ + 1) (by omega) le_rfl
  obtain ⟨⟨⟨a', ha'gap, ha'ws⟩, -⟩, ⟨-, hμhi⟩, -⟩ := opt_well_sampled_xone (j := ℓ + 1) hK g hg
    hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX
    O A Y ω hXY hrun (hj0 _ (by omega)) (hjy _ (by omega)) hlW hW (by omega) hl10 (by omega)
    hU1 hU2 hU3 hU4 hDℓ1 hVℓ1
  -- Lemma `lem:logcountC` at `j ∈ {ℓ, ℓ + 1}`: `N_a(t_(j-1)) ≥ n_ℓ`
  have hκ0 : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hlc : ∀ j, ℓ ≤ j → j ≤ ℓ + 1 →
      X ∈ EvA.accurate ν ε (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) →
      (n ℓ : ℝ) ≤ pullCount A a (g.t (j - 1)) ω := by
    intro j hj1 hj2 hD
    have h := log_count_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν ha hms hΔ hda
      hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun (hj0 j (by omega))
      (hjy j (by omega)) hlW hW (by omega) hl10 (by omega) hD a
    have hle : (1 - δ) * Real.log (g.t ℓ) / (Real.log (1 / (1 - (ms + ε))) + 1) ≤
        pullCount A a (g.t (j - 1)) ω := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 - δ) * Real.log (g.t ℓ) ≤ (1 - δ) * Real.log (g.t j) :=
        mul_le_mul_of_nonneg_left (g.logEnd_monotone hj1) (by linarith)
      linarith
    rw [hn ℓ]
    exact_mod_cast Nat.ceil_le.mpr hle
  have hnN := hlc (ℓ + 1) (by omega) le_rfl hDℓ1
  have hnN' := hlc ℓ le_rfl (by omega) hDℓ
  simp only [Nat.add_sub_cancel] at hnl hnr hK8 ha'ws hμhi hnN
  -- the histories at `t_ℓ` and `t_(ℓ-1)`
  have hY : ∀ n, Y n ω ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by rw [hXY n]; exact hX _ _
  set h := history O A Y (g.t ℓ) ω with hh
  set h' := history O A Y (g.t (ℓ - 1)) ω with hh'
  have hfbh : ∀ i, (h i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hfbh' : ∀ i, (h' i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hrr : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
  have hcnt : ∀ c, HY.count h (g.t ℓ) c = pullCount A c (g.t ℓ) ω :=
    fun c ↦ HY.count_history le_rfl c
  have hcnt' : ∀ c, HY.count h' (g.t (ℓ - 1)) c = pullCount A c (g.t (ℓ - 1)) ω :=
    fun c ↦ HY.count_history le_rfl c
  have hN1 : 1 ≤ pullCount A a (g.t ℓ) ω :=
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) a
  have hN1' : 1 ≤ pullCount A a (g.t (ℓ - 1)) ω :=
    one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun (by omega) a
  -- the accuracy `ζ_ℓ`, the divergence accuracy `ζ'_ℓ` (Definition `def:amb`)
  obtain ⟨hγ0, hγ1⟩ := g.hyGamma_mem ℓ
  set γ := g.hyGamma ℓ with hγ
  set ζ := γ * da * (1 - ms) / 64 with hζ
  set ζ' := γ * da / 32 with hζ'
  have hζ0 : 0 < ζ := div_pos (mul_pos (mul_pos hγ0 hda0) (by linarith)) (by norm_num)
  have hζ'0 : 0 ≤ ζ' := div_nonneg (mul_nonneg hγ0.le hda0.le) (by norm_num)
  have hζζ' : ζ = ζ' * (1 - ms) / 2 := by rw [hζ, hζ']; ring
  obtain ⟨h2ζε, h2ζm⟩ := le_min_iff.mp hd4''
  obtain ⟨h2ζms, h2ζ1⟩ := le_min_iff.mp h2ζm
  -- `Acc_ℓ` along the run
  have hAccH : ∀ (k : ℕ) (c : α), 1 ≤ k →
      g.netSize β (ℓ - 1) ≤ 2 * pullCount A c (g.t k) ω →
      |HY.pseudoMean 0 (history O A Y (g.t k) ω) (g.t k) c - ∫ y, id y ∂(ν c)| ≤ ζ := by
    intro k c hk hU
    rw [pseudoMean_zero_history_eq_stack X hXY]
    exact hAcc c _ (one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun hk c)
      (by exact_mod_cast hU)
  -- `U_(ℓ-1) ≤ U_ℓ`
  have hUmono : g.netSize β (ℓ - 1) ≤ g.netSize β ℓ := by
    have e1 : g.netSize β (ℓ - 1) = ⌈g.logEnd (ℓ - 2) ^ β⌉₊ := by
      rw [show ℓ - 1 = ℓ - 2 + 1 by omega]
      exact g.netSize_succ β (by omega)
    have e2 : g.netSize β ℓ = ⌈g.logEnd (ℓ - 1) ^ β⌉₊ := by
      conv_lhs => rw [show ℓ = ℓ - 1 + 1 by omega]
      exact g.netSize_succ β (by omega)
    rw [e1, e2]
    exact Nat.ceil_le_ceil (Real.rpow_le_rpow (g.logEnd_nonneg _)
      (g.logEnd_monotone (by omega)) (by linarith))
  -- the test level at `t_ℓ`: `μ̂_ℓ ≥ m⋆ - 2ζ_ℓ` (on `Acc_ℓ`, with the optimal arm `a'` of `W_ℓ`)
  have hws' : HY.IsWellSampled h (g.t ℓ) (g.netSize β ℓ) a' := by
    unfold HY.IsWellSampled
    rw [hcnt]
    exact ha'ws
  obtain ⟨-, hrefge⟩ := HY.reference_spec (w₀ := w₀) hws'
  have hU1' : 1 ≤ g.netSize β ℓ := g.one_le_netSize β ℓ
  have hμlo : ms - 2 * ζ ≤
      HY.pseudoMean w₀ h (g.t ℓ) (HY.reference w₀ h (g.t ℓ) (g.netSize β ℓ)) := by
    have hdev := abs_le.mp (hAccH ℓ a' (by omega) (hUmono.trans ha'ws))
    have h1 := HY.pseudoMean_zero_sub_le_of_le hw₀ hfbh hU1' hws'
    have hma' : ∫ y, id y ∂(ν a') = ms := by have := hgap a'; linarith
    linarith
  -- the test level at `t_(ℓ-1)`: `μ̂_(ℓ-1) ≤ m⋆ + ζ_ℓ` (on `Acc_ℓ`; `W_(ℓ-1)` is nonempty)
  obtain ⟨-, -, -, hU4ℓ⟩ := ha4 ℓ le_rfl (by omega)
  obtain ⟨c₀, hc₀⟩ := exists_le_pullCount_of_card_mul_le (A := A) (ω := ω)
    (show Fintype.card α * g.netSize β (ℓ - 1) ≤ g.t (ℓ - 1) by exact_mod_cast hU4ℓ)
  have hc₀ws : HY.IsWellSampled h' (g.t (ℓ - 1)) (g.netSize β (ℓ - 1)) c₀ := by
    unfold HY.IsWellSampled
    rw [hcnt']
    omega
  obtain ⟨hrefws₀, -⟩ := HY.reference_spec (w₀ := w₀) hc₀ws
  have hμ'up : HY.pseudoMean w₀ h' (g.t (ℓ - 1))
      (HY.reference w₀ h' (g.t (ℓ - 1)) (g.netSize β (ℓ - 1))) ≤ ms + ζ := by
    have hws0 : g.netSize β (ℓ - 1) ≤ 2 * pullCount A
        (HY.reference w₀ h' (g.t (ℓ - 1)) (g.netSize β (ℓ - 1))) (g.t (ℓ - 1)) ω := by
      have := hrefws₀
      unfold HY.IsWellSampled at this
      rwa [hcnt'] at this
    have hm := HY.pseudoMean_le_add_of_abs_sub_le hw₀ (hAccH (ℓ - 1) _ (by omega) hws0)
      (fun k ↦ (hfbh' k).1)
    linarith [hle_ms (HY.reference w₀ h' (g.t (ℓ - 1)) (g.netSize β (ℓ - 1)))]
  -- the old divergence: `K̂_(ℓ-1)(a) ≤ d_a (1 + 3γ/32)` (on `KC_ℓ` at `N_a(t_(ℓ-1)) ≥ n_ℓ`)
  have hmsζ : ms + ζ < 1 := by linarith
  have hq1 : ζ / (1 - (ms + ζ)) ≤ ζ' := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left h2ζ1 hζ'0
    linarith
  have hq2 : 2 * ζ / (1 - ms) ≤ ζ' := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hκζ : Real.log (1 / (1 - (ms + ζ))) ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_le_log (div_pos one_pos (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hold : HY.testKinf w₀ h' (g.t (ℓ - 1)) (g.netSize β (ℓ - 1)) a ≤
      ENNReal.ofReal (da * (1 + 3 * γ / 32)) := by
    have hK := HY.testKinf_le_old (U' := g.netSize β (ℓ - 1)) (ζ := ζ) (ζ' := ζ') hw₀ hfbh'
      (by rw [hcnt']; exact hN1') hζ0 hms0.le hmsζ hda0.le hζ'0 hμ'up
      (by
        rw [hcnt']
        calc w₀ * Real.log (1 / (1 - (ms + ζ))) ≤ w₀ * Real.log (1 / (1 - (ms + ε))) :=
              mul_le_mul_of_nonneg_left hκζ hw₀
          _ ≤ ζ' * n ℓ := hd4
          _ ≤ ζ' * pullCount A a (g.t (ℓ - 1)) ω := mul_le_mul_of_nonneg_left hnN' hζ'0)
      ((pseudoKinf_zero_history_le_dInf_stack hX hXY hms1 hN1').trans (hhigh _ hnN')) hq1
    refine hK.trans_eq ?_
    congr 1
    rw [hζ']
    ring
  -- the new divergence: `K̂_ℓ(a) ≥ d_a (1 - γ/16)` (on `KC_ℓ` at `N_a(t_ℓ) ≥ n_ℓ`)
  have hnew : ENNReal.ofReal (da * (1 - γ / 16)) ≤
      HY.testKinf w₀ h (g.t ℓ) (g.netSize β ℓ) a := by
    have hK := HY.le_testKinf_new (U := g.netSize β ℓ) (ζ := ζ) (ζ' := ζ') hw₀ hfbh
      (by rw [hcnt]; exact hN1) hζ0 h2ζms hms1 hμlo (by
        have hμhi' : HY.pseudoMean w₀ h (g.t ℓ)
            (HY.reference w₀ h (g.t ℓ) (g.netSize β ℓ)) ≤ ms + ε := hμhi
        linarith)
      ((hlow _ hnN).trans (dInf_stack_le_pseudoKinf_zero_history hX hXY hms0.le hms1 hN1)) hq2
    refine le_of_eq_of_le ?_ hK
    congr 1
    rw [hζ']
    ring
  -- condition (c) at the count `N_a(t_ℓ) ≥ n_ℓ`
  have hy1 : 1 ≤ g.ratio (ℓ - 1) ^ 2 := one_le_pow₀ (g.one_le_ratio _)
  have hy : g.ratio (ℓ - 1) ^ 2 ≤ yb := hyb ▸ le_ciSup ((hg.pow 2).bddAbove_range) (ℓ - 1)
  have hyb0 : 0 < yb := by linarith
  have hlogN : 2 * yb * Real.log (HY.count h (g.t ℓ) a) ≤
      γ * (ε ^ 2 / 8) * HY.count h (g.t ℓ) a := by
    rw [hcnt]
    have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hn1 : 0 < Real.log (n ℓ) := Real.log_pos (he1.trans_le hc4)
    have hcn : 16 * yb * Real.log (n ℓ) ≤ γ * ε ^ 2 * n ℓ := by
      rw [div_le_div_iff₀ (mul_pos hγ0 (by positivity)) hn1] at hc4'
      linarith
    have := mul_log_le_mul_of_le (C := 16 * yb) (D := γ * ε ^ 2) (by linarith) hc4 hnN hcn
    linarith
  -- Steps 3–4
  have hne' : a ≠ HY.leader w₀ h (g.t (ℓ - 1)) := by
    rw [hh, HY.leader_history hrr]
    exact hnl'
  have hold' : HY.testKinf w₀ h (g.t (ℓ - 1)) (g.netSize β (ℓ - 1)) a ≤
      ENNReal.ofReal (da * (1 + 3 * γ / 32)) := by
    rw [hh, HY.testKinf_history hrr]
    exact hold
  have hres := HY.ofReal_mul_threshold_le_count_mul_testKinf (L := g.logEnd ℓ)
    (y' := g.ratio (ℓ - 1) ^ 2) (yb := yb) (Δ := da) (g.logEnd_pos (by omega)).le (by linarith)
    hy hγ0 hγ1 hda0.le hε hne' hK8 hb4 hlogN hold' hnew
  rw [hcnt] at hres
  refine ⟨hnl, hnr, hK8, hres.1, ?_⟩
  rw [hthr, ite_eq_right (by omega)]
  exact hres.2

end Incognita.P000
