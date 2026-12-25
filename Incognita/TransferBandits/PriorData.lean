/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB

/-! # Bandits with arbitrary prior data

The model of [INC-P016, def:model and prop:general] (paper `P016-value-of-source-data`): before a
bandit game the learner receives a random variable `Z` with values in a measurable space `𝒵`,
independent of the rewards. For `𝒵 = Source ι` these are source stacks indexed by any finite type
`ι` (one stack per arm for `ι = α`, `m` per arm for `ι = α × Fin m`); for `ι = α` the learners and
the law of the game are those of [INC-P003] (`Incognita.TransferBandits.Setting`).

## Conventions

* Those of `Incognita.TransferBandits.Setting`: arms are a type `α`, an instance is a kernel
  `ν : Kernel α ℝ`, rounds and stacks are indexed from `0`, the history of `n` rounds is an element
  of `Fin n → α × ℝ`.
* A learner is a family of Markov kernels (its randomisation `V` is in the kernels), as in
  [INC-P003]. The **stack model** keeps `V` and the reward stacks explicit: it is needed for the
  events that read values of the stacks that the learner may not have observed.

## Main definitions

* `PriorDataAlgorithm 𝒵 α`, `PriorDataAlgorithm.onlineKernel`, `priorGame P ν π T`: the learners
  with prior data in `𝒵` and the law of (prior data, online history) when `Z ∼ P`.
* `TransferAlgorithm.toPriorData`, `PriorDataAlgorithm.ofAlgorithm`.
* `priorStackMeasure P Q ν`, `priorStackHist f T`: the law of `(Z, V, stacks)`, and the history of
  the learner with choice functions `f`.
* `priorLogRatio P P'`: the log-likelihood ratio `λ` of the prior data, `⊤` on the singular part.

## Main statements

* `priorGame_toPriorData` (known case): the law of the game of [INC-P003].
* `PriorDataAlgorithm.onlineKernel_ofAlgorithm`: a learner that ignores the prior data plays as in
  [INC-P003].
* `priorLogRatio_ae_eq`, `priorLogRatio_ae_eq_top` (known cases).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.TransferBandits

variable {𝒵 𝒱 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒱] [MeasurableSpace α]

/-! ### Learners with prior data and the law of the game -/

/-- A **learner with prior data** in `𝒵` [INC-P016, def:model and prop:general]: for each round `n`
(0-based), a Markov kernel from the prior data and the online history of the `n` previous rounds to
the arms. The transfer learners of [INC-P003] are the case `𝒵 = Source α`
(`TransferAlgorithm.toPriorData`). -/
structure PriorDataAlgorithm (𝒵 α : Type*) [MeasurableSpace 𝒵] [MeasurableSpace α] where
  /-- Law of the action of round `n` given the prior data and the first `n` rounds. -/
  policy : (n : ℕ) → Kernel (𝒵 × (Fin n → α × ℝ)) α
  /-- The policy is a Markov kernel. -/
  [isMarkovKernel_policy : ∀ n, IsMarkovKernel (policy n)]

attribute [instance] PriorDataAlgorithm.isMarkovKernel_policy

namespace PriorDataAlgorithm

/-- The law of the round `n` (action, reward) given the prior data and the first `n` rounds. -/
noncomputable def stepKernel (π : PriorDataAlgorithm 𝒵 α) (ν : Kernel α ℝ) (n : ℕ) :
    Kernel (𝒵 × (Fin n → α × ℝ)) (α × ℝ) :=
  π.policy n ⊗ₖ ν.comap Prod.snd measurable_snd

/-- The law of the online history of `T` rounds of the learner `π` against the bandit `ν`, given
the prior data: the recursion of `Incognita.TransferBandits.onlineKernel` [INC-P003, def:game]. -/
noncomputable def onlineKernel (π : PriorDataAlgorithm 𝒵 α) (ν : Kernel α ℝ) :
    (T : ℕ) → Kernel 𝒵 (Fin T → α × ℝ)
  | 0 => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | T + 1 => (onlineKernel π ν T ⊗ₖ stepKernel π ν T).map
      (MeasurableEquiv.finSuccProd (α × ℝ) T).symm

/-- The learner that ignores its prior data and plays the bandit algorithm `alg` of LML. -/
noncomputable def ofAlgorithm (𝒵 : Type*) [MeasurableSpace 𝒵] (alg : Algorithm Unit α ℝ) :
    PriorDataAlgorithm 𝒵 α where
  policy n := (alg.policy n).comap (fun p ↦ (pairsHist p.2, ())) (by fun_prop)

instance isMarkovKernel_stepKernel (π : PriorDataAlgorithm 𝒵 α) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (n : ℕ) : IsMarkovKernel (stepKernel π ν n) := by
  unfold stepKernel
  infer_instance

instance isMarkovKernel_onlineKernel (π : PriorDataAlgorithm 𝒵 α) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] : ∀ T, IsMarkovKernel (onlineKernel π ν T)
  | 0 => by
    unfold onlineKernel
    infer_instance
  | T + 1 => by
    have := isMarkovKernel_onlineKernel π ν T
    unfold onlineKernel
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

end PriorDataAlgorithm

/-- The **law of the game with prior data** at horizon `T` [INC-P016, def:model]: the law of the
pair (prior data, online history) when the prior data have the law `P`. With source stacks indexed
by `ι` and sizes `N`, `P` is `sourceLaw ν' N`, the law of the source data `Z_T`. -/
noncomputable def priorGame (P : Measure 𝒵) (ν : Kernel α ℝ) (π : PriorDataAlgorithm 𝒵 α) (T : ℕ) :
    Measure (𝒵 × (Fin T → α × ℝ)) :=
  P ⊗ₘ π.onlineKernel ν T

instance isProbabilityMeasure_priorGame (P : Measure 𝒵) [IsProbabilityMeasure P] (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (π : PriorDataAlgorithm 𝒵 α) (T : ℕ) :
    IsProbabilityMeasure (priorGame P ν π T) := by
  unfold priorGame
  infer_instance

/-- A transfer learner of [INC-P003] as a learner whose prior data are the source data. -/
def TransferAlgorithm.toPriorData (π : TransferAlgorithm α) : PriorDataAlgorithm (Source α) α where
  policy := π.policy

/-- Known case: the online kernels are those of [INC-P003]. -/
lemma onlineKernel_toPriorData (π : TransferAlgorithm α) (ν : Kernel α ℝ) (T : ℕ) :
    π.toPriorData.onlineKernel ν T = onlineKernel π ν T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [PriorDataAlgorithm.onlineKernel, onlineKernel, ih]; rfl

/-- Known case: with one source stack per arm, the law of the game is that of [INC-P003]. -/
lemma priorGame_toPriorData (ν' ν : Kernel α ℝ) (N : SourceSpace α → α → ℕ)
    (π : TransferAlgorithm α) (T : ℕ) :
    priorGame (sourceLaw ν' N) ν π.toPriorData T = gameMeasure ν' N ν π T := by
  rw [priorGame, gameMeasure, onlineKernel_toPriorData]

/-- A learner that ignores its prior data has the online law of the source-ignoring learner of
[INC-P003], whatever the prior data and the source data. -/
lemma PriorDataAlgorithm.onlineKernel_ofAlgorithm (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (T : ℕ) (z : 𝒵) (s : Source α) :
    (ofAlgorithm 𝒵 alg).onlineKernel ν T z =
      TransferBandits.onlineKernel (TransferAlgorithm.ofAlgorithm alg) ν T s := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have h : ((ofAlgorithm 𝒵 alg).stepKernel ν T).sectR z =
        (TransferBandits.stepKernel (TransferAlgorithm.ofAlgorithm alg) ν T).sectR s := by
      ext h A hA
      simp only [Kernel.sectR_apply, stepKernel, TransferBandits.stepKernel,
        Kernel.compProd_apply hA]
      rfl
    rw [onlineKernel, TransferBandits.onlineKernel,
      Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.compProd_apply_eq_compProd_sectR, ih, h]

/-! ### The stack model with prior data -/

/-- The law of `(Z, V, (X_{k,i}))` in the **stack model** [INC-P016, def:model and prop:general]:
the prior data `Z ∼ P`, the online randomisation `V ∼ Q` and the target stacks, i.i.d. of law `ν k`
for the arm `k`, are independent. -/
noncomputable def priorStackMeasure (P : Measure 𝒵) (Q : Measure 𝒱) (ν : Kernel α ℝ) :
    Measure (𝒵 × 𝒱 × (α → ℕ → ℝ)) :=
  P.prod (Q.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))

instance isProbabilityMeasure_priorStackMeasure (P : Measure 𝒵) [IsProbabilityMeasure P]
    (Q : Measure 𝒱) [IsProbabilityMeasure Q] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    IsProbabilityMeasure (priorStackMeasure P Q ν) := by
  unfold priorStackMeasure
  infer_instance

omit [MeasurableSpace 𝒵] [MeasurableSpace 𝒱] [MeasurableSpace α] in
/-- The online history `(A_1, Y_1, …, A_T, Y_T)` in the stack model [INC-P016, def:model]: the arm
of the round `n` is `f n (Z, V, history of the rounds < n)`, and the pull of `k` that follows `u`
earlier pulls of `k` returns the value of index `u` of its stack (`stackHist` of [INC-P010]). -/
noncomputable def priorStackHist (f : (n : ℕ) → 𝒵 × 𝒱 × (Fin n → α × ℝ) → α) (T : ℕ)
    (x : 𝒵 × 𝒱 × (α → ℕ → ℝ)) : Fin T → α × ℝ :=
  stackHist (fun n h ↦ f n (x.1, x.2.1, h)) x.2.2 T

/-! ### The likelihood ratio of the prior data -/

open Classical in
/-- The **log-likelihood ratio of the prior data** `λ = log (dP/dP')(z)` [INC-P016, prop:general],
in `EReal` with `log 0 = -∞`, and `λ = +∞` where `P` is singular to `P'`: on the complement of a set
that carries `P'` and is null for the singular part of `P` (Mathlib's `nullSet`; two such sets give
the same function up to a null set of `P + P'`). -/
noncomputable def priorLogRatio (P P' : Measure 𝒵) (z : 𝒵) : EReal :=
  if z ∈ (Measure.mutuallySingular_singularPart P P').nullSet then ENNReal.log (P.rnDeriv P' z)
  else ⊤

/-- Known case: if `P ≪ P'`, then `λ` is the logarithm of the density, `P`-almost surely. -/
lemma priorLogRatio_ae_eq {P P' : Measure 𝒵} (h : P ≪ P') :
    priorLogRatio P P' =ᵐ[P] fun z ↦ ENNReal.log (P.rnDeriv P' z) := by
  have h0 := h (Measure.mutuallySingular_singularPart P P').measure_compl_nullSet
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
  simp only [priorLogRatio, Set.notMem_compl_iff.1 hz, ite_true]

/-- Known case: if `P` is singular to `P'`, then `λ = +∞`, `P`-almost surely. -/
lemma priorLogRatio_ae_eq_top {P P' : Measure 𝒵} (h : P ⟂ₘ P') :
    priorLogRatio P P' =ᵐ[P] fun _ ↦ ⊤ := by
  have h0 : P (Measure.mutuallySingular_singularPart P P').nullSet = 0 :=
    (congrArg (fun μ : Measure 𝒵 ↦ μ (Measure.mutuallySingular_singularPart P P').nullSet)
      (Measure.singularPart_eq_self.2 h)).symm.trans (Measure.MutuallySingular.measure_nullSet _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
  simp only [priorLogRatio, hz, ite_false]

end Incognita.TransferBandits
