/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.WitnessesProbXOne

/-! # Joint satisfiability of the consistency test and the decomposition of P000 when `x = 1`

The continuation of `Incognita.P000.WitnessesProbXOne` for the frozen statements of
[INC-P000, Lemma `lem:amb`] and [INC-P000, Lemma `lem:decompC`]. Their hypotheses are those of
`Incognita.Statements.P000.divergence_tail_xone` (the setting, the constants and the ranks up to
`ℓ₄(ε)`), with, for the two statements along a run, an outcome of the reward stacks and a run of HY
reading it in place of the random stacks; the failure event `E^amb_ℓ(ε)`, the threshold `h_ℓ` and
the constants `D'_ε`, `C_ε`, `C₁` are given by their defining equations, so any instance defines
them. The instance is the Dirac instance `(δ_(7/10), δ_(1/2))` on the grid `𝖲_2` with the setting
of `hy_x_one_setting_satisfiable`.

## Main statements

* `stacks_amb_xone_satisfiable`: the hypotheses of `stacks_prob_xone_satisfiable` hold together
  with a run of HY (with the same parameters) on the constant stacks `X c k = m_c`, whose values
  lie in `[0, 1]`; the run does not depend on the accuracy nor on the ranks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006

/-- The hypotheses of `Incognita.Statements.P000.consistency_test_xone` and
`Incognita.Statements.P000.decomposition_xone` hold together: those of
`stacks_prob_xone_satisfiable` (the grid `𝖲_2`, `w₀ = 1`, `β = 2`, the default margins `ω^dy`,
`ϑ`, `γ`, the Dirac instance, a tilt of Lemma `lem:theta`, the constants of Definition `def:constC`
and of Lemma `lem:KCtail`, `ε = ε₀ > 0`, `M_ε`, `n_ℓ`, the ranks `lW`, `l10` for the runs on LML's
space of trajectories, and a rank `l4` with the property of `ℓ₄(ε)`), the constant stacks
`X c k = m_c` (values in `[0, 1]`) and a run of HY on that space of trajectories whose rewards are
read on them (as in `stacks_xone_satisfiable`); the batch `ℓ = l4` in `consistency_test_xone`. The
random stacks of `stacks_prob_xone_satisfiable` are those of
`Incognita.Statements.P000.consistency_test_sum_xone`. -/
lemma stacks_amb_xone_satisfiable :
    (2 ≤ Fintype.card Bool ∧ Filter.Tendsto seqTwo.ratio Filter.atTop (nhds 1) ∧
        (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧ (∀ ℓ, 1 ≤ ℓ → seqTwo.hyOmega ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
        (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → seqTwo.hyOmega ℓ' ≤ seqTwo.hyOmega ℓ) ∧
        Filter.Tendsto seqTwo.hyOmega Filter.atTop (nhds 0) ∧
        diracBandit ∈ unitBandits Bool ∧ gap diracBandit true = 0 ∧ 0 < gap diracBandit false ∧
        ((∃ c, 0 < gap diracBandit c ∧ gap diracBandit c = 1 / 5) ∧
          ∀ c, 0 < gap diracBandit c → 1 / 5 ≤ gap diracBandit c) ∧
        iIndepFun (fun (p : Bool × ℕ) (ω : Bool × ℕ → ℝ) ↦ ω p)
          (Measure.infinitePi fun p : Bool × ℕ ↦ diracBandit p.1) ∧
        (∀ c k, HasLaw (fun ω : Bool × ℕ → ℝ ↦ ω (c, k)) (diracBandit c)
          (Measure.infinitePi fun p : Bool × ℕ ↦ diracBandit p.1)) ∧
        ∃ (ms da θ cθ εθ cs ε₀ η₀ δ C0 yb ε adv Adv cdv Cdv cu : ℝ) (Me lW l10 l4 : ℕ)
          (n : ℕ → ℕ),
          ms = ⨆ b, ∫ y, id y ∂(diracBandit b) ∧
          da = (dInf unitLaws (diracBandit false) ms).toReal ∧
          (0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(diracBandit false) < 1 ∧
            ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(diracBandit false) < 1 - ms) ∧
          cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(diracBandit false)))
            (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(diracBandit false))) ∧
          εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))) ∧
          cs = (2 - ms) / (1 - ms) ∧ ε₀ = min (min (1 / 5 / 5) εθ) (da / (4 * cs)) ∧
          η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
            ((ms - (ms - 1 / 5) - ε₀) / (2 * (ms - 1 / 5 + ε₀))) ∧
          δ = η₀ / (6 * (1 + 2 * η₀)) ∧
          C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)) ∧
          yb = ⨆ ℓ, seqTwo.ratio ℓ ^ 2 ∧ 0 < ε ∧ ε ≤ ε₀ ∧
          (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
            (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉ ∧
          (∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (seqTwo.t ℓ) /
            (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊) ∧
          adv = min (da / 128) 1 ∧
          Adv = 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / adv)) / Real.log 16 ∧
          cdv = da ^ 2 / (2048 * Adv ^ 2) ∧ Cdv = 3 + 512 / (da * adv * (1 - ms)) ∧
          cu = (1 - δ) / (Real.log (1 / (1 - (ms + ε))) + 1) ∧
          -- the rank `ℓ_W`
          2 ≤ lW ∧
          (∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (seqTwo.t (j' - 1) : ℝ) ∧
            (seqTwo.netSize 2 j' : ℝ) + Fintype.card Bool ≤ seqTwo.t (j' - 1) ∧
            (Fintype.card Bool : ℝ) * seqTwo.t (j' - 1) ≤
              (seqTwo.t (j' - 1) : ℝ) ^ (1 + seqTwo.hyTheta (j' - 1)) - seqTwo.t (j' - 1) - 1) ∧
          -- the rank `ℓ_(1,0)(ε)`
          (∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
            (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
            ∀ (O' : ℕ → (ℕ → Unit × Bool × ℝ) → Unit) (A' : ℕ → (ℕ → Unit × Bool × ℝ) → Bool)
              (Y' : ℕ → (ℕ → Unit × Bool × ℝ) → ℝ) (ω' : ℕ → Unit × Bool × ℝ),
            (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
            (∀ n, A' n ω' = HY.next w₀' 2 ωs' seqTwo.hyTheta seqTwo.hyGamma seqTwo n
              (history O' A' Y' n ω')) →
            ∀ L : ℕ, l10 ≤ L →
              Me + Fintype.card Bool + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
                (((1 - δ) * Real.log (seqTwo.t L) : ℝ) : EReal) ≤
                  ⨅ c, ((((pullCount A' c (seqTwo.t i) ω' : ENNReal) *
                      HY.imedKinf w₀' (history O' A' Y' (seqTwo.t (i - 1)) ω')
                        (seqTwo.t (i - 1)) c /
                      ENNReal.ofReal (seqTwo.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
                    ((Real.log (pullCount A' c (seqTwo.t i) ω') : ℝ) : EReal))).card) ∧
          -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
          (max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
              (max (1 * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * 1)) ≤
                Real.log (seqTwo.t (l4 - 1)) ∧
            (∀ j' : ℕ, l4 - 1 ≤ j' →
              (1 + seqTwo.hyOmega (j' - 1)) * seqTwo.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
            lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1) ∧
          -- and (a)–(f) at every `ℓ' ≥ l4`
          ∀ ℓ' : ℕ, l4 ≤ ℓ' →
            (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
              (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ≤ (seqTwo.t j : ℝ) ^ (1 - δ) ∧
              (1 + η₀) * Real.log (seqTwo.t j) / (2 * ε ^ 2) ≤ (seqTwo.netSize 2 (j - 1) : ℝ) / 2 ∧
              2 * 1 ≤ ε * seqTwo.netSize 2 (j - 1) ∧
              (Fintype.card Bool : ℝ) * seqTwo.netSize 2 (j - 1) ≤ seqTwo.t (j - 1)) ∧
            yb * Real.log (seqTwo.t ℓ') ≤ (seqTwo.netSize 2 ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
            Real.exp 1 ≤ (n ℓ' : ℝ) ∧
            16 * yb / (seqTwo.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
            1 * Real.log (1 / (1 - (ms + ε))) ≤ seqTwo.hyGamma ℓ' * da / 32 * n ℓ' ∧
            2 * 1 / seqTwo.netSize 2 ℓ' ≤ seqTwo.hyGamma ℓ' * da * (1 - ms) / 64 ∧
            2 * (seqTwo.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
            16 ≤ Real.log (seqTwo.t ℓ') ∧
            Real.log (seqTwo.t ℓ') / 4 ≤ Real.log (seqTwo.t (ℓ' - 2)) ∧
            AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card Bool / (1 - Real.exp (-(2 * ε ^ 2))) +
                2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
              (Set.Ici (Real.log (seqTwo.t ℓ')))) ∧
      (∀ c (k : ℕ), (fun c (_ : ℕ) ↦ diracMean c) c k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ,
        (∀ n, IT.feedback n ω = (fun c (_ : ℕ) ↦ diracMean c) (IT.action n ω)
          (pullCount IT.action (IT.action n ω) n ω)) ∧
        ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
          (history IT.obs IT.action IT.feedback n ω) := by
  refine ⟨stacks_prob_xone_satisfiable, fun c _ ↦ by cases c <;> norm_num [diracMean], ?_⟩
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω : ℕ → Unit × Bool × ℝ,
      (∀ n, IT.feedback n ω = diracMean (IT.action n ω)) ∧
      ∀ n, IT.action n ω = HY.next 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo n
        (history IT.obs IT.action IT.feedback n ω) :=
    ((IT.isAlgEnvSeq_trajMeasure
      (hyAlg 1 2 seqTwo.hyOmega seqTwo.hyTheta seqTwo.hyGamma seqTwo)
      (Environment.ofSeq (fun _ ↦ ()) (fun _ ↦ diracMean) fun _ ↦ measurable_of_countable _)
      ).feedback_ofSeq_ae_all_eq.and (hyAlg_ae_action_eq _ _ _ _ _ _ _)).exists
  exact ⟨ω, hω1, hω2⟩

/-- `Incognita.Statements.P000.consistency_test_xone`: `stacks_amb_xone_satisfiable`, at the batch
`ℓ = l4`. -/
alias consistency_test_xone_satisfiable := stacks_amb_xone_satisfiable

/-- `Incognita.Statements.P000.decomposition_xone`: `stacks_amb_xone_satisfiable`. -/
alias decomposition_xone_satisfiable := stacks_amb_xone_satisfiable

/-- `Incognita.Statements.P000.consistency_test_sum_xone`: `stacks_prob_xone_satisfiable` (its
hypotheses are those of `divergence_tail_xone`, and `E^amb_ℓ(ε)` is given by its defining
equation). -/
alias consistency_test_sum_xone_satisfiable := stacks_prob_xone_satisfiable

/-- `Incognita.Statements.P000.fixed_accuracy_explicit`: `stacks_prob_xone_satisfiable` (its
hypotheses are those of `consistency_test_sum_xone`; `C₁`, `C_ε`, `R_ε`, `r_ε`, `C_π(ε)`,
`E^amb_ℓ(ε)` and `C₄(ε)` are given by their defining equations, so any instance defines them). -/
alias fixed_accuracy_explicit_satisfiable := stacks_prob_xone_satisfiable

end Incognita.P000
