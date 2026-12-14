/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameVariance
public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.P001.RiskContinuous

/-! # P001, `thm:u-transfer`(i): the risk with variances is continuous

The proof of the frozen statement `Incognita.Statements.P001.transfer_continuous`, following
Step 5 of the paper's proof of `thm:u-transfer`: run the policy for all `(h, v)` on the same
Brownian paths `W` and the same randomization `U`.

* **Pathwise continuity** (the induction of Step 3 on the cells): for a randomization `u` at
  which every rule is continuous in the stopped observed path, the proportions of the first `n`
  cells are continuous in the arm paths (`continuous_propsUpTo`), hence so is the run `(X, τ)`
  (`continuous_run`); the paths `h_k s + √v_k W_k(s)` are continuous in `(h, v)`
  (`continuous_varDrift`), and the regret `∑_k (max h - h_k) τ_k(1)` is continuous in `h` and `τ`
  (`continuous_loss`).
* **Dominated convergence**: `U ∈ [0, 1]` almost surely, and near `(h₀, v₀)` the regret is at most
  `max h₀ - min h₀ + 1` (`loss_le`); so the risk is continuous (`continuous_riskVar`), on all of
  `ℝ^K × ℝ^K` (`√` is continuous on `ℝ`).

## Main statements

* `Incognita.P001.continuous_riskVar`: `(h, v) ↦ r(π, h; v)` is continuous.
* `Incognita.P001.transfer_continuous` [INC-P001, Theorem `thm:u-transfer`(i)].
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Continuity

variable {α : Type*} [Fintype α]

/-- The allocation of the first `n` cells, `(q, s) ↦ allocFrom q n s`, is jointly continuous in
the proportions (product topology) and the time. -/
lemma continuous_allocFrom_uncurry (π : DiscretePolicy α) (n : ℕ) :
    Continuous fun p : (ℕ → α → ℝ) × ℝ ↦ π.allocFrom p.1 n p.2 := by
  unfold DiscretePolicy.allocFrom TimeGrid.cellTime
  refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (by fun_prop : Continuous fun p : (ℕ → α → ℝ) × ℝ ↦
    max (π.grid.time j) (min p.2 (π.grid.time (j + 1))) - π.grid.time j).smul
    ((continuous_apply j).comp continuous_fst)

/-- The observed path of the first `n` cells, `(y, q) ↦ obsFrom y q n`, is jointly continuous in
the arm paths and the proportions (compact-open topologies). -/
lemma continuous_obsFrom (π : DiscretePolicy α) (n : ℕ) :
    Continuous fun z : (α → C(ℝ≥0, ℝ)) × (ℕ → α → ℝ) ↦ π.obsFrom z.1 z.2 n := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : ((α → C(ℝ≥0, ℝ)) × (ℕ → α → ℝ)) × I ↦
    fun k ↦ p.1.1 k (Real.toNNReal (π.allocFrom p.1.2 n p.2 k))
  refine continuous_pi fun k ↦ ?_
  have ha : Continuous fun p : ((α → C(ℝ≥0, ℝ)) × (ℕ → α → ℝ)) × I ↦
      Real.toNNReal (π.allocFrom p.1.2 n p.2 k) :=
    continuous_real_toNNReal.comp ((continuous_apply k).comp
      ((continuous_allocFrom_uncurry π n).comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))))
  exact continuous_eval.comp
    (((continuous_apply k).comp (continuous_fst.comp continuous_fst)).prodMk ha)

/-- **Step 3 of the paper, by induction on the cells**: for a randomization `u` at which every
rule is continuous in the stopped observed path, the proportions of the first `n` cells are
continuous in the arm paths. -/
lemma continuous_propsUpTo (π : DiscretePolicy α) {u : ℝ}
    (hu : ∀ i : Fin π.grid.m, Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩))
    (n : ℕ) : Continuous fun y : α → C(ℝ≥0, ℝ) ↦ π.propsUpTo u y n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine continuous_pi fun j ↦ ?_
    simp only [DiscretePolicy.propsUpTo]
    split_ifs with hj hn
    · have hobs : Continuous fun y ↦ π.obsFrom y (π.propsUpTo u y n) n :=
        (continuous_obsFrom π n).comp (continuous_id.prodMk ih)
      have heq : ∀ y, π.rule ⟨n, hn⟩ (u, π.obsFrom y (π.propsUpTo u y n) n) =
          π.rule ⟨n, hn⟩ (u, (π.obsFrom y (π.propsUpTo u y n) n).comp
            ⟨fun s ↦ min s (π.grid.t (⟨n, hn⟩ : Fin π.grid.m).castSucc), by fun_prop⟩) := by
        intro y
        conv_lhs => rw [obsFrom_eq_stop π y (π.propsUpTo u y n) le_rfl hn.le]
        rfl
      simp_rw [heq]
      exact (hu ⟨n, hn⟩).comp hobs
    · exact continuous_const
    · exact (continuous_apply j).comp ih

/-- The run `(X, τ)` is continuous in the arm paths, for a randomization `u` at which every rule
is continuous in the stopped observed path. -/
lemma continuous_run (π : DiscretePolicy α) {u : ℝ}
    (hu : ∀ i : Fin π.grid.m, Continuous fun x : C(I, α → ℝ) ↦
      π.rule i (u, x.comp ⟨fun s ↦ min s (π.grid.t i.castSucc), by fun_prop⟩)) :
    Continuous fun y : α → C(ℝ≥0, ℝ) ↦ π.run u y := by
  have hp : Continuous fun y : α → C(ℝ≥0, ℝ) ↦ π.props u y := continuous_propsUpTo π hu _
  refine ((continuous_obsFrom π _).comp (continuous_id.prodMk hp)).prodMk ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (continuous_allocFrom_uncurry π _).comp
    ((hp.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))

omit [Fintype α] in
/-- The paths `Y_k(s) = h_k s + √v_k y_k(s)` are continuous in `(h, v)`, for all `v ∈ ℝ^α`
(`√` is continuous on `ℝ`). -/
lemma continuous_varDrift (y : α → C(ℝ≥0, ℝ)) :
    Continuous fun p : (α → ℝ) × (α → ℝ) ↦ varDrift α p.1 p.2 y := by
  refine continuous_pi fun k ↦ ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : ((α → ℝ) × (α → ℝ)) × ℝ≥0 ↦
    q.1.1 k * (q.2 : ℝ) + √(q.1.2 k) * y k q.2
  fun_prop

/-- The regret `∑_k (max h - h_k) τ_k(1)` is jointly continuous in `h` and `(X, τ)`. -/
lemma continuous_loss [Nonempty α] : Continuous fun p : (α → ℝ) × Omega α ↦ loss α p.1 p.2 := by
  have hsup : Continuous fun h : α → ℝ ↦ ⨆ k, h k := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  have hsup' : Continuous fun p : (α → ℝ) × Omega α ↦ ⨆ k, p.1 k := hsup.comp continuous_fst
  unfold loss
  fun_prop

/-- For a fixed `h`, the regret is a Borel function of `(X, τ)`. -/
lemma measurable_loss (h : α → ℝ) : Measurable fun ω : Omega α ↦ loss α h ω := by
  unfold loss
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
    ((measurable_pi_apply k).comp ((continuous_eval_const (1 : I)).measurable.comp measurable_snd))

end Continuity

/-- **The risk with variances is continuous** [INC-P001, Theorem `thm:u-transfer`(i), Step 5]:
for a continuous batched policy, `(h, v) ↦ r(π, h; v)` is continuous on `ℝ^α × ℝ^α` (the paper's
domain `ℝ^K × [0, ∞)^K` is not needed: `√` is continuous on `ℝ`). The run is continuous in
`(h, v)` for each `ω` with `U ∈ [0, 1]` (almost every `ω`), and the regret is bounded near each
point by the spread, so dominated convergence applies. -/
lemma continuous_riskVar {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y)
    (π : DiscretePolicy α) (hπ : π.IsPathContinuous) :
    Continuous fun p : (α → ℝ) × (α → ℝ) ↦ π.riskVar P U Y p.1 p.2 := by
  have := hM.isProbabilityMeasure
  rw [continuous_iff_continuousAt]
  intro p₀
  set c : ℝ := (⨆ k, p₀.1 k) - (⨅ k, p₀.1 k) + 1 with hc
  have hU : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1 := by
    have h0 : P (U ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
      rw [hM.uniform.measure_preimage measurableSet_Icc.compl]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    simpa using hω
  have hcont : ∀ ω, U ω ∈ Set.Icc (0 : ℝ) 1 → Continuous fun p : (α → ℝ) × (α → ℝ) ↦
      ENNReal.ofReal (loss α p.1 (π.run (U ω) (varDrift α p.1 p.2 (Y ω)))) := fun ω hω ↦
    ENNReal.continuous_ofReal.comp (continuous_loss.comp (continuous_fst.prodMk
      ((continuous_run π fun i ↦ hπ i (U ω) hω).comp (continuous_varDrift (Y ω)))))
  have hmeas : ∀ p : (α → ℝ) × (α → ℝ), Measurable fun ω ↦
      ENNReal.ofReal (loss α p.1 (π.run (U ω) (varDrift α p.1 p.2 (Y ω)))) := by
    intro p
    have hV : Measurable fun ω ↦ varDrift α p.1 p.2 (Y ω) :=
      measurable_pi_continuousMap_of_eval fun k s ↦ measurable_const.mul measurable_const |>.add
        (measurable_const.mul ((continuous_eval_const s).measurable.comp
          ((measurable_pi_apply k).comp hM.measurable_Y)))
    exact ENNReal.measurable_ofReal.comp ((measurable_loss p.1).comp
      (π.measurable_run.comp (hM.measurable_U.prodMk hV)))
  have hnear : ∀ᶠ p in 𝓝 p₀, (⨆ k, p.1 k) - (⨅ k, p.1 k) < c :=
    (continuous_spread.comp continuous_fst).continuousAt.eventually
      (eventually_lt_nhds (lt_add_one _))
  have hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ ω ∂P,
      ENNReal.ofReal (loss α p.1 (π.run (U ω) (varDrift α p.1 p.2 (Y ω)))) ≤ ENNReal.ofReal c :=
    hnear.mono fun p hp ↦ Eventually.of_forall fun ω ↦ ENNReal.ofReal_le_ofReal
      ((loss_le (alloc_mem_allocations π _ _) p.1).trans hp.le)
  unfold ContinuousAt DiscretePolicy.riskVar
  exact tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal c)
    (Eventually.of_forall hmeas) hbound (by simp) (hU.mono fun ω hω ↦ (hcont ω hω).continuousAt)

/-- [INC-P001, Theorem `thm:u-transfer`(i)] Let `π` be a continuous batched policy (Definition
`def:u-batched`). Then `(h, v) ↦ r(π, h; v)` is continuous on `ℝ^K × [0, ∞)^K`.

As in the paper (Step 5 of its proof), with dominated convergence; the risk is in fact
continuous on all of `ℝ^K × ℝ^K` (`continuous_riskVar`). -/
theorem transfer_continuous
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α) (hπ : π.IsPathContinuous) :
    ContinuousOn (fun p : (α → ℝ) × (α → ℝ) ↦ π.riskVar P U Y p.1 p.2)
      (Set.univ ×ˢ {v | ∀ k, 0 ≤ v k}) :=
  (continuous_riskVar hM π hπ).continuousOn

end Incognita.P001
