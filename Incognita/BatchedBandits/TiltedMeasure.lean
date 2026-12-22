/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
public import LMLExplore.SequentialLearning.HistoryDensity

/-! # The tilted measure of a batch and the log-likelihood ratios

The objects of [INC-P012, Definition `def:tilted`]: the rewards of the first `ℓ - 1` batches are
drawn from an instance `θ` and the later ones from a tilt `λ⁰`; the log-likelihood ratios compare
this law with an instance `ρ`. Processes are LML's: at the round `n` (numbered from `0`) the action
is `A n` and the reward is `Y n`; on the space of trajectories they are `IT.action n` and
`IT.feedback n`.

## Main definitions

* `batchObs A Y r M`: the observation `O_ℓ` of [INC-P012, Lemma `lem:censored`] at `r = t_ℓ`,
  `M = t_{ℓ+1}`: the actions and rewards of the rounds `< r`, then the actions of the rounds
  `r, …, M - 1`.
* `tiltedMeasure alg g ℓ θ l0`: the tilted measure `𝐐_ℓ`.
* `IsTiltComparable θ l0 ρ a gd hd`: the instance `ρ` and the versions `g^ρ`, `h^ρ` of the densities
  `dθ_c/dρ_c`, `dλ⁰_c/dρ_c` with which the log-likelihood ratios are formed.
* `logLikelihoodRatio A Y f s`: the sum of `log f_{A_u}(Y_u)` over the rounds `u ∈ s`, in `EReal`;
  for the Radon–Nikodym derivatives and the first `n` rounds it is the logarithm of LMLExplore's
  `histLikelihoodRatio` (`logLikelihoodRatio_eq_log_histLikelihoodRatio`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning

open scoped ENNReal NNReal

namespace Incognita.BatchedBandits

variable {α Ω : Type*}

/-- The **observations of the next decision** `O_ℓ` [INC-P012, Lemma `lem:censored`], at `r = t_ℓ`
and `M = t_{ℓ+1}`: the actions and rewards of the rounds `0, …, r - 1` (the paper's rounds
`1, …, t_ℓ`), followed by the actions, without the rewards, of the rounds `r, …, M - 1` (the paper's
`t_ℓ + 1, …, t_{ℓ+1}`). -/
def batchObs (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (r M : ℕ) (ω : Ω) :
    (Fin r → α × ℝ) × (Fin (M - r) → α) :=
  (fun i ↦ (A i ω, Y i ω), fun j ↦ A (r + j) ω)

/-- The **log-likelihood ratio** `∑_{u ∈ s} log f_{A_u}(Y_u)` of the rewards of the rounds of `s`
[INC-P012, Definition `def:tilted`], for a family `f` of densities with values in `[0, ∞)`. The
logarithm is Mathlib's `ENNReal.log`, with `log 0 = -∞`, so that the sum is in `[-∞, ∞)`. The
paper's `S^ρ_1` is the value at `f = g^ρ` and the rounds `< t_{ℓ-1}`, its `S^ρ_2` the value at
`f = h^ρ` and the rounds `t_{ℓ-1}, …, t_ℓ - 1` (rounds numbered from `0`). -/
noncomputable def logLikelihoodRatio (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (f : α → ℝ → ℝ≥0)
    (s : Finset ℕ) (ω : Ω) : EReal :=
  ∑ u ∈ s, ENNReal.log (f (A u ω) (Y u ω))

/-- **Known case**: where the density is `1`, the log-likelihood ratio is `0`. -/
lemma logLikelihoodRatio_one (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (s : Finset ℕ) (ω : Ω) :
    logLikelihoodRatio A Y (fun _ _ ↦ 1) s ω = 0 := by
  simp [logLikelihoodRatio]

/-- **Exclusion**: a reward at which the density vanishes gives the value `-∞`, not the junk value
`Real.log 0 = 0`. -/
lemma logLikelihoodRatio_singleton_eq_bot {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {f : α → ℝ → ℝ≥0} {u : ℕ}
    {ω : Ω} (h : f (A u ω) (Y u ω) = 0) : logLikelihoodRatio A Y f {u} ω = ⊥ := by
  simp [logLikelihoodRatio, h]

variable [MeasurableSpace α]

/-- **Known case** (link with LMLExplore's likelihood ratio of the history): for the
Radon–Nikodym derivatives `dθ_c/dρ_c`, taken finite, and the first `n` rounds, the log-likelihood
ratio is the logarithm of `histLikelihoodRatio θ ρ n` at the history of these rounds. -/
lemma logLikelihoodRatio_eq_log_histLikelihoodRatio (O : ℕ → Ω → Unit) (A : ℕ → Ω → α)
    (Y : ℕ → Ω → ℝ) (θ ρ : Kernel α ℝ) (n : ℕ) (ω : Ω) :
    logLikelihoodRatio A Y (fun c y ↦ ((θ c).rnDeriv (ρ c) y).toNNReal) (Finset.range n) ω =
      ENNReal.log (LMLExplore.histLikelihoodRatio θ ρ n (history O A Y n ω)) := by
  rw [LMLExplore.histLikelihoodRatio_def, ENNReal.log_prod, logLikelihoodRatio, Finset.sum_range]
  simp only [LMLExplore.armLikelihoodRatio_def]
  rfl

/-- One of two Markov kernels, chosen by a condition, is a Markov kernel. -/
instance isMarkovKernel_ite_prop (p : Prop) [Decidable p] (κ η : Kernel α ℝ) [IsMarkovKernel κ]
    [IsMarkovKernel η] : IsMarkovKernel (if p then κ else η) := by
  split_ifs <;> infer_instance

/-- The **tilted measure** `𝐐_ℓ` [INC-P012, Definition `def:tilted`]: the law of the trajectory of
the learner `alg` when the reward of the arm `c` has the law `θ_c` at the rounds `n < t_{ℓ-1}` (the
paper's rounds `u ≤ t_{ℓ-1}`) and the law `λ⁰_c` afterwards. LML's `banditSeq` is the bandit whose
reward laws depend on the round. -/
noncomputable def tiltedMeasure {K : ℕ} (alg : Algorithm Unit α ℝ) (g : Grid K) (ℓ : ℕ)
    (θ l0 : Kernel α ℝ) [IsMarkovKernel θ] [IsMarkovKernel l0] : Measure (ℕ → Round Unit α ℝ) :=
  trajMeasure alg (Environment.banditSeq fun n ↦ if n < g.t (ℓ - 1) then θ else l0)

instance {K : ℕ} (alg : Algorithm Unit α ℝ) (g : Grid K) (ℓ : ℕ) (θ l0 : Kernel α ℝ)
    [IsMarkovKernel θ] [IsMarkovKernel l0] : IsProbabilityMeasure (tiltedMeasure alg g ℓ θ l0) := by
  unfold tiltedMeasure
  infer_instance

/-- **Known case**: when the tilt is `θ` itself, the tilted measure is `P_θ`. -/
lemma tiltedMeasure_self {K : ℕ} (alg : Algorithm Unit α ℝ) (g : Grid K) (ℓ : ℕ) (θ : Kernel α ℝ)
    [IsMarkovKernel θ] : tiltedMeasure alg g ℓ θ θ = trajMeasure alg (Environment.bandit θ) := by
  unfold tiltedMeasure
  congr 1
  simp only [ite_self]
  rfl

/-- **An instance `ρ` compared with `θ` and the tilt `λ⁰`**, with versions of the densities
[INC-P012, Definition `def:tilted`]: `ρ` is an instance (laws on `[0, 1]`) with `ρ_a = θ_a`,
`KL(θ_c, ρ_c) < ∞` and `KL(λ⁰_c, ρ_c) < ∞` for every arm `c`; `gd c` and `hd c` are measurable
versions, with values in `[0, ∞)`, of the densities `g^ρ_c = dθ_c/dρ_c` and `h^ρ_c = dλ⁰_c/dρ_c`,
equal to `1` at the arm `a`. The paper takes `a = a⋆(θ)`. -/
structure IsTiltComparable (θ l0 ρ : Kernel α ℝ) (a : α) (gd hd : α → ℝ → ℝ≥0) : Prop where
  /-- `ρ` is an instance: its laws are on `[0, 1]`. -/
  mem_unitLaws : ∀ c, ρ c ∈ unitLaws
  /-- `ρ` gives `a` the law of `θ`. -/
  apply_eq : ρ a = θ a
  /-- `KL(θ_c, ρ_c) < ∞`. -/
  klDiv_ne_top : ∀ c, klDiv (θ c) (ρ c) ≠ ∞
  /-- `KL(λ⁰_c, ρ_c) < ∞`. -/
  klDiv_tilt_ne_top : ∀ c, klDiv (l0 c) (ρ c) ≠ ∞
  /-- The densities `g^ρ_c` are measurable. -/
  measurable_density : ∀ c, Measurable (gd c)
  /-- The densities `h^ρ_c` are measurable. -/
  measurable_tilt_density : ∀ c, Measurable (hd c)
  /-- `g^ρ_c` is a version of `dθ_c/dρ_c`. -/
  eq_withDensity : ∀ c, θ c = (ρ c).withDensity fun y ↦ gd c y
  /-- `h^ρ_c` is a version of `dλ⁰_c/dρ_c`. -/
  tilt_eq_withDensity : ∀ c, l0 c = (ρ c).withDensity fun y ↦ hd c y
  /-- `g^ρ_a = 1`. -/
  density_eq_one : ∀ y, gd a y = 1
  /-- `h^ρ_a = 1`. -/
  tilt_density_eq_one : ∀ y, hd a y = 1

/-- **Witness** for `IsTiltComparable`: the densities exist for every instance `ρ` with `ρ_a = θ_a`
and finite divergences, when the tilt satisfies `λ⁰_a = θ_a`. -/
lemma exists_isTiltComparable {θ l0 ρ : Kernel α ℝ} [IsMarkovKernel θ] [IsMarkovKernel l0]
    [IsMarkovKernel ρ] {a : α} (hρ : ∀ c, ρ c ∈ unitLaws) (hl0 : l0 a = θ a) (ha : ρ a = θ a)
    (h1 : ∀ c, klDiv (θ c) (ρ c) ≠ ∞) (h2 : ∀ c, klDiv (l0 c) (ρ c) ≠ ∞) :
    ∃ gd hd : α → ℝ → ℝ≥0, IsTiltComparable θ l0 ρ a gd hd := by
  classical
  have hm (κ : Kernel α ℝ) (c : α) : Measurable fun y ↦ ((κ c).rnDeriv (ρ c) y).toNNReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  have hd (κ : Kernel α ℝ) [IsMarkovKernel κ] (h : ∀ c, klDiv (κ c) (ρ c) ≠ ∞) (c : α) :
      κ c = (ρ c).withDensity fun y ↦ (((κ c).rnDeriv (ρ c) y).toNNReal : ℝ≥0∞) := by
    simpa only [LMLExplore.armLikelihoodRatio_def] using
      (LMLExplore.withDensity_armLikelihoodRatio κ ρ (klDiv_ne_top_iff.1 (h c)).1).symm
  have key (f : α → ℝ → ℝ≥0) (hf : ∀ c, Measurable (f c)) (c : α) :
      Measurable (Function.update f a (fun _ ↦ 1) c) := by
    by_cases hc : c = a
    · subst hc
      simp [measurable_const]
    · simp [hc, hf c]
  have key' (κ : Kernel α ℝ) (hκ : κ a = θ a) (f : α → ℝ → ℝ≥0)
      (hf : ∀ c, κ c = (ρ c).withDensity fun y ↦ f c y) (c : α) :
      κ c = (ρ c).withDensity fun y ↦ (Function.update f a (fun _ ↦ 1) c y : ℝ≥0∞) := by
    by_cases hc : c = a
    · subst hc
      simp only [Function.update_self, ENNReal.coe_one, hκ, ← ha]
      exact withDensity_one.symm
    · simpa [hc] using hf c
  exact ⟨Function.update _ a fun _ ↦ 1, Function.update _ a fun _ ↦ 1, hρ, ha, h1, h2,
    key _ (hm θ), key _ (hm l0), key' θ rfl _ (hd θ h1), key' l0 hl0 _ (hd l0 h2), by simp, by simp⟩

end Incognita.BatchedBandits
