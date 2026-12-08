/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStaircase
public import Incognita.StochasticBandits.LimitGameStrong
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace
public import Mathlib.Probability.Process.Stopping

/-! # Simulated allocations and policies in the strong model

The objects of [INC-P001, Appendix `sec:app-low-setting` and Definition `def:lowsim`]: the arm
filtrations `𝒢^k_u = σ(U) ∨ σ(Y_k(v) : v ≤ u)`, the simulated reward array `Z_{k,j}`, the
simulated allocation `τ`, observation process `X`, and limit policy `Q` obtained by running a
`T`-round bandit learner (LML's `Learning.Algorithm Unit α ℝ`, via LML's `Bandits.ArrayModel`) on
rewards read at `𝒢^k`-stopping times `ϱ^k_j`.

## Main definitions

* `armFiltration U Y hU hY k`: the filtration `𝒢^k_u = σ(U) ∨ σ(Y_k(v) : v ≤ u)` on `ℝ≥0`.
* `simReward`: the reward array `Z_{k,j+1} = z(√T (Y_k(ϱ^k_{j+1}) - Y_k(ϱ^k_j)), U'_{k,j+1})`
  on `{ϱ^k_{j+1} < ∞}` and `0` otherwise, 0-based in `j`.
* `simArms`: the arm sequence `(A_1, …, A_T, k₀)` produced by running `alg` in LML's
  `Bandits.ArrayModel`, with fallback arm `k₀` for round `T + 1`.
* `simLengths`: the round lengths `ℓ_n = ϱ^k_{N_k(n)+1} - ϱ^k_{N_k(n)}` (`k = A_{n+1}`, `n < T`).
* `simAlloc`, `simObs`, `simRun`, `simLaw`: the simulated allocation `τ`, observation process `X`,
  pair `(X, τ) ∈ Ω`, and law `Q` under `ℙ_0`.

## Checks

* `armFiltration_eq`: `armFiltration` equals `σ(U) ∨ ⨆ v ≤ u, σ(Y_k(v))`.
* `simAlloc_of_marks_zero`: when all marks are `0`, `simAlloc` is `singleArm α k₀`.
* `simAlloc_of_not_finite`: off the event that all marks up to `T` are finite, `simAlloc` is
  `singleArm α k₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

/-- The filtration `𝒢^k_u = σ(U) ∨ σ(Y_k(v) : v ≤ u)` of arm `k`'s own path and of the
randomization `U` [INC-P001, Appendix `sec:app-low-setting`]. -/
noncomputable def armFiltration {α Ω : Type*} {mΩ : MeasurableSpace Ω} (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (hU : Measurable U) (hY : Measurable Y) (k : α) :
    Filtration ℝ≥0 mΩ :=
  Filtration.natural (fun v ω ↦ (U ω, Y ω k v)) fun v ↦
    (hU.prodMk ((ContinuousMap.measurable_eval v).comp
      ((measurable_pi_apply k).comp hY))).stronglyMeasurable

/-- The simulated reward array
`Z_{k,j+1} = z(√T (Y_k(ϱ^k_{j+1}) - Y_k(ϱ^k_j)), U'_{k,j+1})` on `{ϱ^k_{j+1} < ∞}` and `0`
otherwise [INC-P001, Definition `def:lowsim`], 0-based in `j` to match LML's
`Bandits.ArrayModel.ProbSpace`. -/
noncomputable def simReward {α Ω : Type*} (T : ℕ) (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ))
    (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (z : ℝ × ℝ → ℝ) (u' : α → ℕ → ℝ → ℝ)
    (ω : Ω) (j : ℕ) (k : α) : ℝ :=
  if ϱ k (j + 1) ω ≠ ⊤ then
    z (Real.sqrt T *
      (Y ω k (WithTop.untopD 0 (ϱ k (j + 1) ω)) - Y ω k (WithTop.untopD 0 (ϱ k j ω))),
      u' k j (U ω))
  else 0

/-- The sequence of arms `(A_1, …, A_T, k₀)` chosen by running the LML learner `alg` on the
simulated reward array in LML's array model, with the fallback arm `k₀` for round `T + 1`
[INC-P001, Definition `def:lowsim`]. -/
noncomputable def simArms {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) : Fin (T + 1) → α :=
  fun r ↦
    if r.val < T then
      Bandits.ArrayModel.action alg r.val (u₀ (U ω), simReward T U Y ϱ z u' ω)
    else k₀

/-- The simulated round lengths `ℓ_n = ϱ^k_{N_k(n)+1} - ϱ^k_{N_k(n)}` with `k = A_{n+1}`
(`0 ≤ n < T`) [INC-P001, Definition `def:lowsim`]. -/
noncomputable def simLengths {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) : Fin T → ℝ :=
  fun n ↦
    let ap : Bandits.ArrayModel.ProbSpace α ℝ := (u₀ (U ω), simReward T U Y ϱ z u' ω)
    let k := Bandits.ArrayModel.action alg n.val ap
    let cnt := Learning.pullCount (Bandits.ArrayModel.action alg) k n.val ap
    ((WithTop.untopD 0 (ϱ k (cnt + 1) ω) : ℝ≥0) : ℝ) -
      ((WithTop.untopD 0 (ϱ k cnt ω) : ℝ≥0) : ℝ)

/-- The **simulated allocation** `τ` [INC-P001, Definition `def:lowsim`]: the staircase path
`Γ(A, ℓ)|_{[0, 1]}` on the event `F` that all marks `ϱ^k_j` (`j ≤ T`) are finite (and the
staircase path is continuous, which holds automatically when the marks are nondecreasing by
`lem:staircase`), and `t ↦ t e_{k₀}` (`singleArm α k₀`) off `F`. -/
noncomputable def simAlloc {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) : C(I, α → ℝ) :=
  let a := simArms T alg k₀ U Y ϱ z u₀ u' ω
  let ℓ := simLengths T alg U Y ϱ z u₀ u' ω
  open scoped Classical in
  if h : (∀ (k : α) (j : ℕ), j ≤ T → ϱ k j ω ≠ ⊤) ∧
      Continuous (fun t : I ↦ staircase a ℓ t) then
    ⟨fun t ↦ staircase a ℓ t, h.2⟩
  else
    singleArm α k₀

/-- The **simulated observation process** `X_k(t) = Y_k(τ_k(t))` [INC-P001, Definition
`def:lowsim`]. -/
noncomputable def simObs {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) : C(I, α → ℝ) :=
  let τ := simAlloc T alg k₀ U Y ϱ z u₀ u' ω
  ⟨fun t k ↦ Y ω k (Real.toNNReal (τ t k)), by
    refine continuous_pi fun k ↦ (Y ω k).continuous.comp ?_
    exact continuous_real_toNNReal.comp ((continuous_apply k).comp τ.continuous)⟩

/-- The pair `(X, τ) ∈ Ω` of the simulated observation process and allocation [INC-P001, Definition
`def:lowsim`]. -/
noncomputable def simRun {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω) : Omega α :=
  (simObs T alg k₀ U Y ϱ z u₀ u' ω, simAlloc T alg k₀ U Y ϱ z u₀ u' ω)

/-- The **simulated limit policy** `Q`, the law of `(X, τ)` under `ℙ_0` [INC-P001, Definition
`def:lowsim`]. -/
noncomputable def simLaw {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) : Measure (Omega α) :=
  P.map (simRun T alg k₀ U Y ϱ z u₀ u')

section Checks

/-- **Known case**: `armFiltration` is the paper's `𝒢^k_u = σ(U) ∨ σ(Y_k(v) : v ≤ u)`. -/
lemma armFiltration_eq {α Ω : Type*} {mΩ : MeasurableSpace Ω} (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (hU : Measurable U) (hY : Measurable Y) (k : α) (u : ℝ≥0) :
    armFiltration U Y hU hY k u =
      MeasurableSpace.comap U inferInstance ⊔
        ⨆ (v : ℝ≥0) (_ : v ≤ u), MeasurableSpace.comap (fun ω ↦ Y ω k v) inferInstance := by
  simp only [armFiltration, Filtration.natural]
  have hprod : ∀ v : ℝ≥0,
      MeasurableSpace.comap (fun ω ↦ (U ω, Y ω k v)) inferInstance =
        MeasurableSpace.comap U inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ Y ω k v) inferInstance := fun v ↦ by
    change MeasurableSpace.comap (fun ω ↦ (U ω, Y ω k v))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance) = _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  apply le_antisymm
  · refine iSup₂_le fun v hv ↦ ?_
    calc MeasurableSpace.comap (fun ω ↦ (U ω, Y ω k v)) inferInstance
      _ = MeasurableSpace.comap U inferInstance ⊔
            MeasurableSpace.comap (fun ω ↦ Y ω k v) inferInstance := hprod v
      _ ≤ _ := sup_le le_sup_left (le_sup_of_le_right (le_iSup₂_of_le v hv le_rfl))
  · refine sup_le ?_ (iSup₂_le fun v hv ↦ ?_)
    · refine le_iSup₂_of_le (0 : ℝ≥0) (zero_le : (0 : ℝ≥0) ≤ u) ?_
      rw [hprod 0]
      exact le_sup_left
    · refine le_iSup₂_of_le v hv ?_
      rw [hprod v]
      exact le_sup_right

/-- **Known case**: when all marks are `0`, the simulated allocation is `singleArm α k₀`. -/
lemma simAlloc_of_marks_zero {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I)
    (u' : α → ℕ → ℝ → ℝ) (ω : Ω) :
    simAlloc T alg k₀ U Y (fun _ _ _ ↦ 0) z u₀ u' ω = singleArm α k₀ := by
  simp only [simAlloc]
  have hℓ : ∀ r : Fin T, simLengths T alg U Y (fun _ _ _ ↦ 0) z u₀ u' ω r = 0 := by
    intro r
    simp [simLengths]
  have hlast : simArms T alg k₀ U Y (fun _ _ _ ↦ 0) z u₀ u' ω (Fin.last T) = k₀ := by
    simp [simArms]
  have hfun : (fun t : I ↦ staircase (simArms T alg k₀ U Y (fun _ _ _ ↦ 0) z u₀ u' ω)
      (simLengths T alg U Y (fun _ _ _ ↦ 0) z u₀ u' ω) t) = singleArm α k₀ := by
    ext t k
    rw [staircase_eq_singleArm _ hℓ t, hlast]
  split_ifs with h
  · ext t k
    exact congrFun (congrFun hfun t) k
  · rfl

/-- **Known case**: off the event that all marks up to `T` are finite, the simulated allocation is
`singleArm α k₀`. -/
lemma simAlloc_of_not_finite {α Ω : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (T : ℕ) (alg : Learning.Algorithm Unit α ℝ) (k₀ : α)
    (U : Ω → ℝ) (Y : Ω → α → C(ℝ≥0, ℝ)) (ϱ : α → ℕ → Ω → WithTop ℝ≥0)
    (z : ℝ × ℝ → ℝ) (u₀ : ℝ → ℕ → I) (u' : α → ℕ → ℝ → ℝ) (ω : Ω)
    (h : ¬ ∀ (k : α) (j : ℕ), j ≤ T → ϱ k j ω ≠ ⊤) :
    simAlloc T alg k₀ U Y ϱ z u₀ u' ω = singleArm α k₀ := by
  simp [simAlloc, h]

end Checks

end Incognita.StochasticBandits.LimitGame
