/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Witnesses

/-! # Joint satisfiability of the probabilistic lemmas of P000 on the reward stacks

The continuation of `Incognita.P000.Witnesses` (kept under the length limit of a file): for the
frozen statements of P000 that bound probabilities of events on the reward stacks, the lemma
`Incognita.P000.<name>_satisfiable` exhibits an explicit instance satisfying all their hypotheses
at once. The stacks are the coordinates of the infinite product
`infinitePi (fun p ↦ ν p.1)` on `α × ℕ → ℝ` (`iid_stacks`): independent, with `X c k ∼ ν c`.

## Main statements

* `stacks_prob_xsup_satisfiable`: the hypotheses of `Incognita.Statements.P000.bad_events_xsup`,
  `summable_costs_xsup` and `tail_envelope_xsup` (`lem:probasA`, `lem:sumsA`, `lem:tailA`).
* `stacks_realization_satisfiable`, `stacks_hy_run_satisfiable`: the hypotheses of
  `Incognita.Statements.P000.stacks_realization` and `stacks_hy_run` (`lem:stacks`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits LMLExplore.Bandits

namespace Incognita.P000

open Incognita.BatchedBandits Incognita.P006

/-- The coordinates of `infinitePi (fun p ↦ ν p.1)` on `α × ℕ → ℝ` are reward stacks
([INC-P000, Definition `def:stacks`]): independent, and the coordinate `(c, k)` has the law
`ν c`. -/
lemma iid_stacks {α : Type*} [MeasurableSpace α] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    iIndepFun (fun (p : α × ℕ) (ω : α × ℕ → ℝ) ↦ ω p)
        (Measure.infinitePi fun p : α × ℕ ↦ ν p.1) ∧
      ∀ c k, HasLaw (fun ω : α × ℕ → ℝ ↦ ω (c, k)) (ν c)
        (Measure.infinitePi fun p : α × ℕ ↦ ν p.1) :=
  ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id,
    fun c k ↦ ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ (c, k)⟩⟩

/-- The hypotheses of `Incognita.Statements.P000.bad_events_xsup`,
`Incognita.Statements.P000.summable_costs_xsup` and
`Incognita.Statements.P000.tail_envelope_xsup` hold together: the grid `𝖣_2` (`x = 2`), `w₀ = 1`,
`β = 2`, the default `ϑ` and `γ` (in their ranges, tending to `0`), the example instance
`(Ber(0.7), Ber(0.5))` (`a⋆ = true`, `a = false`) with `m⋆ = ⨆ m_b`, `Δ = 1/5` and tilts of
Lemma `lem:theta` for its sub-optimal arm, the constants `c_θ`, `ε_θ`, `ε̄`, `η_g` given by their
formulas, a rank `lA` with the property of `ℓ_A` (`exists_rankA`, with `η_g > 0`: `etaG_pos`), the
stacks of `iid_stacks` and the accuracy `ε = ε̄ > 0` (`epsBar_pos`). The other quantities of the
statements (`C_η`, the levels `z_k`, `R_ε`, `ρ_ε`, `n_ε`, `S_ε`) are given by their defining
equations, so any instance defines them. -/
lemma stacks_prob_xsup_satisfiable :
    2 ≤ Fintype.card Bool ∧ (1 : ℝ) < 2 ∧ Filter.Tendsto dExpTwo.ratio Filter.atTop (nhds 2) ∧
      (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      Filter.Tendsto dExpTwo.hyTheta Filter.atTop (nhds 0) ∧
      Filter.Tendsto dExpTwo.hyGamma Filter.atTop (nhds 0) ∧
      exampleBandit ∈ unitBandits Bool ∧ gap exampleBandit true = 0 ∧
      0 < gap exampleBandit false ∧
      iIndepFun (fun (p : Bool × ℕ) (ω : Bool × ℕ → ℝ) ↦ ω p)
        (Measure.infinitePi fun p : Bool × ℕ ↦ exampleBandit p.1) ∧
      (∀ c k, HasLaw (fun ω : Bool × ℕ → ℝ ↦ ω (c, k)) (exampleBandit c)
        (Measure.infinitePi fun p : Bool × ℕ ↦ exampleBandit p.1)) ∧
      ∃ (ms Δ : ℝ) (θc cθ εθ : Bool → ℝ) (εb ηg : ℝ) (lA : ℕ),
        ms = ⨆ b, ∫ y, id y ∂(exampleBandit b) ∧
        ((∃ c, 0 < gap exampleBandit c ∧ gap exampleBandit c = Δ) ∧
          ∀ c, 0 < gap exampleBandit c → Δ ≤ gap exampleBandit c) ∧
        (∀ c, 0 < gap exampleBandit c → 0 < θc c ∧
          ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c) < 1 ∧
          ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c) < 1 - ms) ∧
        (∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))
          (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))) ∧
        (∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))) ∧
        εb = min (min (Δ / 5) ((1 - ms) / 2))
          (⨅ c : {c : Bool // 0 < gap exampleBandit c}, εθ c) ∧
        ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
          (⨅ c : {c : Bool // 0 < gap exampleBandit c},
            cθ c / (2 * Real.log (1 / (1 - (ms + εb))))) ∧
        5 ≤ lA ∧
        (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
          (1 ≤ Real.log (dExpTwo.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (dExpTwo.t (ℓ' - 1) : ℝ) ∧
            dExpTwo.ratio ℓ' ≤ 2 * 2) ∧
          (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) < dExpTwo.t ℓ' ∧
            (Fintype.card Bool : ℝ) * ((dExpTwo.netSize 2 ℓ' : ℝ) + Fintype.card Bool) ≤
              (dExpTwo.t ℓ' : ℝ) - dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) ∧
            2 * ((Fintype.card Bool : ℝ) - 1) * dExpTwo.netSize 2 ℓ' ≤
              (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1) : ℝ) *
                Real.log (dExpTwo.imedEnd dExpTwo.hyTheta (ℓ' - 1)) ∧
            (Fintype.card Bool : ℝ) * dExpTwo.netSize 2 ℓ' ≤ dExpTwo.t ℓ') ∧
          (1 + ηg) * Real.log (dExpTwo.t (ℓ' + 2)) ≤
            (1 + 2 * ηg) * ((1 - dExpTwo.hyGamma ℓ') * dExpTwo.ratio (ℓ' - 1) ^ 2 *
              Real.log (dExpTwo.t ℓ') - 1 * Real.log (1 / (1 - (ms + εb))))) ∧
        0 < εb := by
  have hν := example_instance.1
  have hm1 : (⨆ b, ∫ y, id y ∂(exampleBandit b)) < 1 := iSup_lt_one hν
  choose! θc hθc hpos using fun c (hc : 0 < gap exampleBandit c) ↦
    exists_tilt_of_gap_pos hν rfl hc
  set ms := ⨆ b, ∫ y, id y ∂(exampleBandit b) with hms
  set cθ : Bool → ℝ := fun c ↦ 1 / 2 * min
    (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(exampleBandit c)))
    (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(exampleBandit c))) with hcθ
  set εθ : Bool → ℝ := fun c ↦ min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2))))
    with hεθ
  set εb := min (min ((1 / 5 : ℝ) / 5) ((1 - ms) / 2))
    (⨅ c : {c : Bool // 0 < gap exampleBandit c}, εθ c) with hεb
  set ηg := min (min 1 ((1 / 5 - εb) / (2 * (ms - 1 / 5 + εb))))
    (⨅ c : {c : Bool // 0 < gap exampleBandit c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))
    with hηg
  have hΔ := example_min_gap
  have hεb0 : 0 < εb :=
    epsBar_pos hm1 (by norm_num) ⟨false, example_instance.2.2⟩ fun c hc ↦ (hpos c hc).2
  have hηg0 : 0 < ηg :=
    etaG_pos hν rfl hΔ.1 (fun c hc ↦ (hpos c hc).1) hεb0
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨lA, hlA5, hlA⟩ := exists_rankA (K := Fintype.card Bool) (by simp) dExpTwo one_lt_two
    tendsto_ratio_dExpTwo 2 hηg0 (1 * Real.log (1 / (1 - (ms + εb))))
  exact ⟨two_le_card_bool, one_lt_two, tendsto_ratio_dExpTwo, zero_le_one, le_rfl,
    fun ℓ _ ↦ dExpTwo.hyTheta_mem ℓ, fun ℓ _ ↦ dExpTwo.hyGamma_mem ℓ, dExpTwo.tendsto_hyTheta,
    dExpTwo.tendsto_hyGamma, hν, example_instance.2.1, example_instance.2.2,
    (iid_stacks exampleBandit).1, (iid_stacks exampleBandit).2, ms, 1 / 5, θc, cθ, εθ, εb, ηg, lA,
    rfl, hΔ, hθc, fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, hlA5, hlA, hεb0⟩

/-- `Incognita.Statements.P000.bad_events_xsup`: `stacks_prob_xsup_satisfiable`, with `ε = ε̄`. -/
alias bad_events_xsup_satisfiable := stacks_prob_xsup_satisfiable

/-- `Incognita.Statements.P000.summable_costs_xsup`: `stacks_prob_xsup_satisfiable`, with
`ε = ε̄`. -/
alias summable_costs_xsup_satisfiable := stacks_prob_xsup_satisfiable

/-- `Incognita.Statements.P000.tail_envelope_xsup`: `stacks_prob_xsup_satisfiable` (its accuracy
`ε₋`, its constants and the accuracy `ε` of its envelope are quantified in its conclusion). -/
alias tail_envelope_xsup_satisfiable := stacks_prob_xsup_satisfiable

/-! ### The reward stacks (`lem:stacks`) -/

/-- `Incognita.Statements.P000.stacks_realization`: the grid `𝖲_2`, KL-UCB (batched on it:
`klucb_isBatched_sequential_two`) and the example instance `(Ber(0.7), Ber(0.5))`. -/
lemma stacks_realization_satisfiable :
    ∃ (g : Grid (Fintype.card Bool)) (alg : Algorithm Unit Bool ℝ) (ν : Kernel Bool ℝ)
      (_ : IsMarkovKernel ν), 2 ≤ Fintype.card Bool ∧ IsBatched alg g ∧ ν ∈ unitBandits Bool :=
  ⟨seqTwo, klucb, exampleBandit, inferInstance, two_le_card_bool, klucb_isBatched_sequential_two,
    example_instance.1⟩

/-- `Incognita.Statements.P000.stacks_hy_run`: the grid `𝖣_2`, `w₀ = 1`, `β = 2`, the margins
`ω_ℓ = 1`, the default `ϑ` and `γ`, the constant stacks `X c k = m_c` of the Dirac instance (values
in `[0, 1]`), and, twice, a run of HY whose rewards are read on them: a trajectory of HY against
the environment that answers `m_c` to the arm `c` (`Environment.ofSeq`). -/
lemma stacks_hy_run_satisfiable :
    2 ≤ Fintype.card Bool ∧ (0 : ℝ) ≤ 1 ∧ (2 : ℝ) ≤ 2 ∧
      (∀ ℓ, 1 ≤ ℓ → (fun _ : ℕ ↦ (1 : ℝ)) ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → (fun _ : ℕ ↦ (1 : ℝ)) ℓ' ≤ (fun _ : ℕ ↦ (1 : ℝ)) ℓ) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyTheta ℓ ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ ℓ, 1 ≤ ℓ → dExpTwo.hyGamma ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∧
      (∀ c (k : ℕ), (fun c (_ : ℕ) ↦ diracMean c) c k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ ω : ℕ → Unit × Bool × ℝ,
        (∀ n, IT.feedback n ω = (fun c (_ : ℕ) ↦ diracMean c) (IT.action n ω)
          (pullCount IT.action (IT.action n ω) n ω)) ∧
        ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo n
          (history IT.obs IT.action IT.feedback n ω) := by
  obtain ⟨ω, hω1, hω2⟩ : ∃ ω : ℕ → Unit × Bool × ℝ,
      (∀ n, IT.feedback n ω = diracMean (IT.action n ω)) ∧
      ∀ n, IT.action n ω = HY.next 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo n
        (history IT.obs IT.action IT.feedback n ω) :=
    ((IT.isAlgEnvSeq_trajMeasure (hyAlg 1 2 (fun _ ↦ 1) dExpTwo.hyTheta dExpTwo.hyGamma dExpTwo)
      (Environment.ofSeq (fun _ ↦ ()) (fun _ ↦ diracMean) fun _ ↦ measurable_of_countable _)
      ).feedback_ofSeq_ae_all_eq.and (hyAlg_ae_action_eq _ _ _ _ _ _ _)).exists
  exact ⟨two_le_card_bool, zero_le_one, le_rfl, fun _ _ ↦ ⟨zero_lt_one, le_rfl⟩,
    fun _ _ _ _ ↦ le_rfl, fun ℓ _ ↦ dExpTwo.hyTheta_mem ℓ, fun ℓ _ ↦ dExpTwo.hyGamma_mem ℓ,
    fun c _ ↦ by cases c <;> norm_num [diracMean], ω, hω1, hω2⟩

end Incognita.P000
