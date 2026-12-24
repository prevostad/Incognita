/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift
public import LMLExplore.Identification.Task.RealLaws
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Drift measured between laws on `[0, 1]`

The objects of [INC-P013, sec:setting] (paper `P013-transfer-on-unit-interval`, direction C1 of
the roadmap TransferBandits): the integral probability metrics `d_𝓕` between laws on `[0, 1]`
and the four distances of the paper, the class `Θ` of instances with `d(ν_k, ν'_k) < L_k`, the
consistency class `Cons(N')` for one sequence of deterministic source sizes, and the programme
`J_a(x, c)` and the constant `D_a(c)` of the transfer setting, with laws on `[0, 1]` in place of
the laws on a finite set `S` of [INC-P002] (`Incognita.TransferBandits.LawDrift`).

## Conventions

* A law of the game is a measure on `ℝ`; an instance is a kernel of `unitBandits α` of [INC-P003]
  (Markov, every law carried by `[0, 1]`), and the mean of arm `k` is `(ν k)[id]`.
* The alternative laws `Q, Q'` of the programme range over LMLExplore's `unitIntervalLaws`
  (probability measures on `ℝ` carried by `[0, 1]`), the paper's `𝒫`.
* A test function is a function `ℝ → ℝ`; the conditions of the paper on `f : [0,1] → [0,1]` are
  asked on `[0, 1]` only (a law of `𝒫` does not see the values outside), with measurability on
  `ℝ` (every measurable function on `[0, 1]` has a measurable extension, so the suprema are the
  paper's).
* `KL` is Mathlib's `klDiv` (in `ℝ≥0∞`, `∞` unless `P ≪ Q` and the log-likelihood ratio is
  integrable; for probability measures this is the paper's convention). Products `x · KL` are
  products in `ℝ≥0∞` of `ENNReal.ofReal x`, so `0 · ∞ = 0`, and `inf ∅ = ∞`, as in the paper.

## Main definitions

* `unitIpm 𝓕 P Q` (`d_𝓕`) and the four classes `unitTvClass`, `unitKsClass`, `unitW1Class`,
  `unitMeanClass`, gathered in `unitDistanceClasses` (def:distances).
* `unitDriftClass 𝓕 L` (`Θ`) (def:class).
* `IsConsistentOnSizes I N' π`, the consistency class `Cons(N')` on a set `I` of pairs for one
  sequence of deterministic sizes (def:class, with `I = Θ`).
* `unitAltPairs`, `unitProgramme`, `unitDriftConstant`, `unitArmConstant` (the alternative pairs,
  `J_a(x, c)` and `D_a(c)`) (def:constant).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter InformationTheory LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-! ### Integral probability metrics on `[0, 1]` -/

/-- The integral probability metric `d_𝓕(P, Q) = sup_{f ∈ 𝓕} |∫ f dP - ∫ f dQ|` between laws on
`[0, 1]` [INC-P013, def:distances]: a real supremum over the subtype `𝓕` (`0` when `𝓕` is empty;
the four classes of the paper are nonempty and bounded). On laws carried by a finite set it is the
metric `ipm` of [INC-P002] between vectors (`unitIpm_eq_ipm_lawVec`). -/
noncomputable def unitIpm (𝓕 : Set (ℝ → ℝ)) (P Q : Measure ℝ) : ℝ :=
  ⨆ f : 𝓕, |∫ x, (f : ℝ → ℝ) x ∂P - ∫ x, (f : ℝ → ℝ) x ∂Q|

/-- The test functions of the total variation [INC-P013, def:distances]: the measurable functions
with values in `[0, 1]` on `[0, 1]`. On laws of `[0, 1]`, `unitIpm unitTvClass` is half of Mathlib's
`MeasureTheory.tvDist`, which takes values in `[0, 2]` (`unitIpm_unitTvClass_eq_tvDist_div_two`). -/
def unitTvClass : Set (ℝ → ℝ) :=
  {f | Measurable f ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1}

/-- The test functions of the Kolmogorov distance [INC-P013, def:distances]: the indicators of
`(-∞, s]`, `s ∈ [0, 1]` (on `[0, 1]`, the indicators `𝟙_{[0, s]}` of the paper). -/
noncomputable def unitKsClass : Set (ℝ → ℝ) :=
  Set.range fun s : Set.Icc (0 : ℝ) 1 ↦ (Set.Iic (s : ℝ)).indicator 1

/-- The test functions of the Wasserstein distance `W₁` [INC-P013, def:distances]: the measurable
functions with values in `[0, 1]` on `[0, 1]` that are `1`-Lipschitz on `[0, 1]`. On laws of
`[0, 1]`, `unitIpm unitW1Class` is Tau Ceti's `TauCeti.wassersteinEDist 1`, the usual `W₁`
(`unitIpm_unitW1Class_eq_toReal_wassersteinEDist`). -/
def unitW1Class : Set (ℝ → ℝ) :=
  {f | Measurable f ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    LipschitzOnWith 1 f (Set.Icc 0 1)}

/-- The test function of the mean gap [INC-P013, def:distances]: `{x ↦ x}`, so that
`d(P, Q) = |m(P) - m(Q)|` (`unitIpm_unitMeanClass`). -/
def unitMeanClass : Set (ℝ → ℝ) :=
  {id}

/-- The four classes of test functions of [INC-P013, def:distances] (total variation, Kolmogorov,
Wasserstein, mean gap): the paper's "`d` is one of them". -/
noncomputable def unitDistanceClasses : Set (Set (ℝ → ℝ)) :=
  {unitTvClass, unitKsClass, unitW1Class, unitMeanClass}

/-! ### The class `Θ` and consistency -/

variable {α : Type*} [MeasurableSpace α]

/-- The class of instances `Θ` [INC-P013, def:class]: the pairs `(ν, ν')` of instances with laws
on `[0, 1]` (`unitBandits α`) such that `d_𝓕(ν_k, ν'_k) < L_k` for every arm `k`. For the mean gap
it is `strictMeanBand L` of [INC-P008] (`unitDriftClass_unitMeanClass`). -/
def unitDriftClass (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) : Set (Kernel α ℝ × Kernel α ℝ) :=
  {p | p.1 ∈ unitBandits α ∧ p.2 ∈ unitBandits α ∧ ∀ k, unitIpm 𝓕 (p.1 k) (p.2 k) < L k}

/-- The consistency class `Cons(N')` on a set `I` of pairs of instances, for one sequence
`N' = (N'(T))_T` of deterministic source sizes [INC-P013, def:class; INC-P002, def:class]: for
every `(ν, ν') ∈ I`, every arm `k` with `μ_k < μ⋆` and every `c > 0`, `E[N_k(T)] / T ^ c → 0`
(that is, `E[N_k(T)] = o(T^c)`), the expectation being under the law of the game of [INC-P003] at
horizon `T` with the constant size rule `N'(T)`. With `I = unitDriftClass 𝓕 L` it is the class
`𝒞(N')` of [INC-P013]; with `I = lawDriftClass 𝓕 L` it is `IsLawConsistent` of [INC-P002]
(`isLawConsistent_iff_isConsistentOnSizes`). The classes `IsConsistentOn` of [INC-P008] (every
source strategy) and `IsConsistentAgainst` of [INC-P010] (a set of strategies, on `meanBand L`) are
related to it by `IsConsistentOn.isConsistentOnSizes` and
`isConsistentAgainst_iff_isConsistentOnSizes`. -/
def IsConsistentOnSizes (I : Set (Kernel α ℝ × Kernel α ℝ)) (N' : ℕ → α → ℕ)
    (π : TransferAlgorithm α) : Prop :=
  ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ I →
    ∀ k, (ν k)[id] < bestMean ν → ∀ c : ℝ, 0 < c →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount k p.2 : ℝ) ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
            (T : ℝ) ^ c)
        atTop (𝓝 0)

/-! ### The constant -/

/-- The alternative pairs `{(Q, Q') ∈ 𝒫² : m(Q) ≥ μ, d(Q, Q') ≤ l}` of the programme
[INC-P013, def:constant], with `l = L_a` and `μ = μ⋆`. -/
def unitAltPairs (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) :
    Set (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) :=
  {p | p.1 ∈ unitIntervalLaws ∧ p.2 ∈ unitIntervalLaws ∧ μ ≤ (p.1 : Measure ℝ)[id] ∧
    unitIpm 𝓕 p.1 p.2 ≤ l}

/-- The programme `J_a(x, c) = inf {x KL(ν_a, Q) + c KL(ν'_a, Q') : (Q, Q') ∈ 𝒫², m(Q) ≥ μ⋆,
d(Q, Q') ≤ L_a}` [INC-P013, def:constant], with `P = ν_a`, `P' = ν'_a`, `l = L_a` and `μ = μ⋆`;
in `ℝ≥0∞`, with `inf ∅ = ∞` and `0 · ∞ = 0`. -/
noncomputable def unitProgramme (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ x c : ℝ) :
    ℝ≥0∞ :=
  ⨅ p ∈ unitAltPairs 𝓕 l μ, ENNReal.ofReal x * klDiv P p.1 + ENNReal.ofReal c * klDiv P' p.2

/-- The constant `D_a(c) = inf {x > 0 : J_a(x, c) ≥ 1}` [INC-P013, def:constant], with `P = ν_a`,
`P' = ν'_a`, `l = L_a` and `μ = μ⋆`. A real infimum: for a suboptimal arm the set is nonempty
(it contains every `x ≥ 1/𝒦_inf(ν_a, μ⋆)`, and every `x > 0` when `𝒦_inf(ν_a, μ⋆) = ∞`), so no
junk value of `sInf ∅` enters the statements about suboptimal arms. -/
noncomputable def unitDriftConstant (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ) (μ c : ℝ) :
    ℝ :=
  sInf {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c}

/-- The constant `D_a(c)` of an arm `a` of the pair of instances `(ν, ν')` with laws on `[0, 1]`,
with the drift bound `L_a` and the best mean `μ⋆` of `ν` [INC-P013, def:constant]. -/
noncomputable def unitArmConstant (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (ν ν' : Kernel α ℝ) (a : α)
    (c : ℝ) : ℝ :=
  unitDriftConstant 𝓕 (L a) (ν a) (ν' a) (bestMean ν) c

end Incognita.TransferBandits
