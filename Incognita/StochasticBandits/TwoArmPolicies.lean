/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrongChecks
public import Incognita.StochasticBandits.TwoArmData
public import Incognita.StochasticBandits.TwoArmTest

/-! # Policies of the two-armed limit game: the Bayes recursion and test-then-commit

The policies of [INC-P001, Appendix `sec:app-K2`] that are evaluated exactly:

* the Bayes recursion `R_{ij}` of a two-point prior on the half-gap, its value `B_ε(d)` and the
  class `Π_ε` of batched policies on the grid `0, 2ε, 3ε, …, 1` that pull one arm per block, as a
  Borel function of `ζ` and of the values of `Ū` at the previous decision times (Definition
  `def:K2-rec`, Lemma `lem:K2-dp`);
* the policy `TC(b, S)` (test, then commit, in continuous time) and its risk, and its batched
  version `TC_δ(b, S)` with `δ = 1/N`, a batched `DiscretePolicy` (Definition `def:K2-tc`).

## Conventions

* Two arms `Fin 2`: arm `1` of the paper is `0`, arm `2` is `1`. Policies are run on a strong
  model of the limit game (`LimitGame.IsStrongModel`, Definition `def:g-pol`), as the discrete
  policies of `LimitGame.DiscretePolicy`; the risk under the instance `h` is the expected loss of
  the run on the drifted paths `LimitGame.drift (Fin 2) h Y` (as `LimitGame.DiscretePolicy.risk`).
* `ε = 1/n` with `n : ℕ`. The recursion `R_{ij}` is the recursion `TwoArm.revealAux` of the
  block-revealing relaxation with the flat prior `λ = 0`, stopped one diagonal earlier: `R_{ij} = 0`
  on the diagonal `i + j = n` (and, as a junk value, beyond it). Its variances `(s^{(l)}_{ij})²`
  are the increments of the clock `Ī` (`latticeClock_succ_sub`, formula `(eq:K2-clock)`).
* `Ū` at an observation point `o` is `TwoArm.statU 0 o` of the observed paths.
* `TC_δ(b, S)` has the uniform grid `(j/N)_{j ≤ N}` (`δ = 1/N`) and tests during the first
  `L = ⌊4SN⌋` batches; the paper's batch lengths are those with `4S/δ = 4SN ∈ ℕ`, for which
  `L = 4SN`.

## Main definitions

* `TwoArm.bayesRec`, `TwoArm.bayesStep1`, `TwoArm.bayesStep2`, `TwoArm.bayesRiskEps`.
* `TwoArm.decisionStat`, `TwoArm.IsLatticePolicy` (the class `Π_ε`), `TwoArm.IsBayesLatticePolicy`.
* `TwoArm.balancedStat`, `TwoArm.tcStop`, `TwoArm.tcArm`, `TwoArm.tcAlloc`, `TwoArm.tcRun`,
  `TwoArm.tcPolicyRisk` (the policy `TC(b, S)` and its risk `r(TC(b, S), h)`).
* `TwoArm.tcState`, `TwoArm.tcVec`, `TwoArm.tcBatchStat`, `TwoArm.tcBatched` (`TC_δ(b, S)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

open scoped NNReal ENNReal unitInterval

namespace Incognita.StochasticBandits.TwoArm

open LimitGame

/-! ### The Bayes recursion of a two-point prior -/

/-- The **Bayes recursion** `R_{ij} : ℝ → [0, ∞)` of the two-point prior `v = ±d` on the half-gap,
flat in the common mean, with blocks of length `ε = 1/n` [INC-P001, Definition `def:K2-rec`]:
`R_{ij} = 0` if `i + j = n`, and otherwise
`R_{ij}(u) = min_{l ∈ {1, 2}} {ε g_l(u, I_{ij}) + E[R_{(i,j)+e_l}(u + s^{(l)}_{ij} Z)]}`, with
`I_{ij} = Ī(iε, jε)`. It is the recursion `revealAux` with `λ = 0` and `n - (i + j)` diagonals left
(`bayesRec_eq_min`, `bayesRec_of_le`). -/
noncomputable def bayesRec (d : ℝ) (n i j : ℕ) : ℝ → ℝ :=
  revealAux d 0 n (n - (i + j)) i j

/-- The first term of the minimum of the Bayes recursion, a block on arm `1`:
`ε g_1(u, I_{ij}) + E[R_{i+1,j}(u + s^{(1)}_{ij} Z)]`, `ε = 1/n` [INC-P001, Definition
`def:K2-rec`]; the variance `(s^{(1)}_{ij})²` is `I_{i+1,j} - I_{ij}` (`latticeClock_succ_sub`). -/
noncomputable def bayesStep1 (d : ℝ) (n i j : ℕ) (u : ℝ) : ℝ :=
  (1 / n : ℝ) * costRate1 d u (latticeClock 0 n i j) +
    ∫ y, bayesRec d n (i + 1) j y ∂gaussianReal u
      (latticeClock 0 n (i + 1) j - latticeClock 0 n i j).toNNReal

/-- The second term of the minimum of the Bayes recursion, a block on arm `2`:
`ε g_2(u, I_{ij}) + E[R_{i,j+1}(u + s^{(2)}_{ij} Z)]`, `ε = 1/n` [INC-P001, Definition
`def:K2-rec`]; the variance `(s^{(2)}_{ij})²` is `I_{i,j+1} - I_{ij}`. -/
noncomputable def bayesStep2 (d : ℝ) (n i j : ℕ) (u : ℝ) : ℝ :=
  (1 / n : ℝ) * costRate2 d u (latticeClock 0 n i j) +
    ∫ y, bayesRec d n i (j + 1) y ∂gaussianReal u
      (latticeClock 0 n i (j + 1) - latticeClock 0 n i j).toNNReal

/-- The **Bayes risk of the recursion** `B_ε(d) = 2dε + E[R_{11}(√(ε/2) Z)]`, `ε = 1/n`
[INC-P001, Definition `def:K2-rec`]: `√(ε/2) Z` has the law `𝒩(0, ε/2)`. -/
noncomputable def bayesRiskEps (d : ℝ) (n : ℕ) : ℝ :=
  2 * d / n + ∫ y, bayesRec d n 1 1 y ∂gaussianReal 0 (1 / (2 * n) : ℝ≥0)

/-! ### The class `Π_ε` -/

/-- The value `Ū(τ(t_k))` of the statistic `Ū = U^0` at the decision time `t_k` of a discrete
policy on two arms, run with the randomization `u` on the paths `y`: `TwoArm.statU 0` at the
observation point `τ(t_k)` (the allocation of the policy at `t_k`). -/
noncomputable def decisionStat (pol : DiscretePolicy (Fin 2)) (u : ℝ) (y : Fin 2 → C(ℝ≥0, ℝ))
    (k : Fin (pol.grid.m + 1)) : ℝ :=
  statU 0 (fun a ↦ (pol.alloc u y (pol.grid.t k) a).toNNReal) y

/-- The class `Π_ε`, `ε = 1/n` [INC-P001, Definition `def:K2-rec`]: the batched policies with the
grid `0, 2ε, 3ε, …, 1` (`t_0 = 0` and `t_i = (i + 1)ε` for `1 ≤ i ≤ n - 1`, so `n - 1` cells) that
give `ε` to each arm on `[0, 2ε]` (proportions `(½, ½)` on the first cell) and then, on each
`[kε, (k + 1)ε]`, `2 ≤ k ≤ n - 1` (the cell `i = k - 1`), pull one arm, chosen as a Borel function
`f_i` of `ζ` and of the values of `Ū` at the previous decision times `t_1, …, t_i`
(`decisionStat`). The property is asserted for every randomization `u` and all paths `y`. -/
def IsLatticePolicy (n : ℕ) (pol : DiscretePolicy (Fin 2)) : Prop :=
  pol.IsBatched ∧ pol.grid.m + 1 = n ∧
    (∀ i, (pol.grid.t i : ℝ) = if (i : ℕ) = 0 then 0 else ((i : ℝ) + 1) / n) ∧
    ∃ f : (i : ℕ) → ℝ × (Fin i → ℝ) → Fin 2, (∀ i, Measurable (f i)) ∧
      ∀ u y, pol.props u y 0 = (fun _ ↦ 1 / 2) ∧
        ∀ i : Fin pol.grid.m, 1 ≤ (i : ℕ) →
          pol.props u y i = Pi.single (f i (u, fun j ↦ decisionStat pol u y ⟨j + 1, by omega⟩)) 1

/-- The decisions of the **Bayes policy** of [INC-P001, Lemma `lem:K2-dp`]: at the decision time
`t_i`, `i ≥ 1`, where the allocation is the lattice point `(aε, bε)` and `Ū = u`, the policy pulls
arm `1` (the arm `0`, proportions `Pi.single 0 1`) if and only if the first term of the minimum of
the recursion is at most the second one, `bayesStep1 ≤ bayesStep2`. -/
def IsBayesLatticePolicy (d : ℝ) (n : ℕ) (pol : DiscretePolicy (Fin 2)) : Prop :=
  ∀ u y, ∀ i : Fin pol.grid.m, 1 ≤ (i : ℕ) → ∀ a b : ℕ,
    pol.alloc u y (pol.grid.t i.castSucc) = ![(a : ℝ) / n, (b : ℝ) / n] →
      (pol.props u y i = Pi.single 0 1 ↔
        bayesStep1 d n a b (decisionStat pol u y i.castSucc) ≤
          bayesStep2 d n a b (decisionStat pol u y i.castSucc))

/-! ### Test, then commit -/

/-- The statistic of balanced sampling at the clock `s`, `Ū_s = (y_1(2s) - y_2(2s))/2`
[INC-P001, Definition `def:K2-tc`]: with `τ_1 = τ_2 = t/2` the clock is `Ī = t/4 = s` and each arm
has been observed during `t/2 = 2s`. -/
noncomputable def balancedStat (s : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : ℝ :=
  (y 0 (2 * s) - y 1 (2 * s)) / 2

/-- Known case: `balancedStat` is the statistic `Ū = TwoArm.statU 0` at the balanced observation
point `o = (2s, 2s)` [INC-P001, Definition `def:K2-tc`: under balanced sampling `Ū = Ū(τ)`]; the
correction term `(y_1 + y_2)(o_1 - o_2)/(o_1 + o_2)` vanishes, also at `s = 0`. -/
lemma balancedStat_eq_statU (s : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) :
    balancedStat s y = statU 0 (fun _ ↦ 2 * s) y := by
  simp [balancedStat, statU]

/-- The commitment clock `H ∧ S` of `TC(b, S)` [INC-P001, Definition `def:K2-tc`]: the first clock
`s ∈ [0, S]` at which `|Ū_s| ≥ b`, and `S` if there is none; `tcClock` with the process
`balancedStat` and no added drift. -/
noncomputable def tcStop (b : ℝ) (S : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : ℝ≥0 :=
  tcClock (fun s y ↦ balancedStat s y) 0 b S y

/-- The arm to which `TC(b, S)` commits [INC-P001, Definition `def:K2-tc`]: arm `1` (the arm `0`)
if `Ū ≥ 0` at the commitment clock, arm `2` (the arm `1`) otherwise. -/
noncomputable def tcArm (b : ℝ) (S : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : Fin 2 :=
  if 0 ≤ balancedStat (tcStop b S y) y then 0 else 1

/-- The allocation of `TC(b, S)` [INC-P001, Definition `def:K2-tc`]: both arms at equal rates until
the time `4(H ∧ S)`, then the committed arm until `t = 1`:
`τ_k(t) = min(t, 4c)/2 + 1{k = committed arm} max(t - 4c, 0)`, `c = H ∧ S`. -/
noncomputable def tcAlloc (b : ℝ) (S : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : C(I, Fin 2 → ℝ) :=
  ⟨fun t k ↦ min (t : ℝ) (4 * tcStop b S y) / 2 +
      if k = tcArm b S y then max ((t : ℝ) - 4 * tcStop b S y) 0 else 0, by
    refine continuous_pi fun k ↦ ?_
    split_ifs <;> fun_prop⟩

/-- The run `(X, τ)` of `TC(b, S)` on the paths `y` [INC-P001, Definition `def:K2-tc`]: the
allocation `tcAlloc` and the observed paths `X_k(t) = y_k(τ_k(t))` (`Real.toNNReal` only makes the
composition typecheck: `τ_k ≥ 0`). -/
noncomputable def tcRun (b : ℝ) (S : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) : Omega (Fin 2) :=
  (⟨fun t k ↦ y k (Real.toNNReal (tcAlloc b S y t k)), by
      refine continuous_pi fun k ↦ (y k).continuous.comp ?_
      exact continuous_real_toNNReal.comp ((continuous_apply k).comp (tcAlloc b S y).continuous)⟩,
    tcAlloc b S y)

/-- The **risk** `r(TC(b, S), h) = 𝔼_h[∑_k (max_i h_i - h_k) τ_k(1)]` of test-then-commit in the
instance `h` [INC-P001, Lemma `lem:K2-rho`], on a strong model `(P, U, Y)` (the policy uses no
randomization): the policy is run on the drifted paths `drift (Fin 2) h Y`, whose law is `ℙ_h`, as
in `LimitGame.DiscretePolicy.risk`. In `ℝ≥0∞`. -/
noncomputable def tcPolicyRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) (b : ℝ) (S : ℝ≥0) (h : Fin 2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (loss (Fin 2) h (tcRun b S (drift (Fin 2) h (Y ω)))) ∂P

/-! ### The batched version `TC_δ(b, S)` -/

/-- The state of the batched test after the batch ends `1, …, j`, from the values `z j` of the
statistic at the batch ends [INC-P001, Definition `def:K2-tc`]: `0` while the test goes on, `1`
after a commitment to arm `1` (the arm `0`), `-1` after a commitment to arm `2`. The test stops at
the first batch end `j ≤ L` with `|z j| ≥ b`, or at the batch end `L`, and commits to the sign of
`z j`. -/
noncomputable def tcState (b : ℝ) (L : ℕ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    if tcState b L z j ≠ 0 then tcState b L z j
    else if b ≤ |z (j + 1)| ∨ j + 1 = L then (if 0 ≤ z (j + 1) then 1 else -1) else 0

/-- The proportions of a state of the batched test: `(½, ½)` during the test, the vertex of the
committed arm after it. -/
noncomputable def tcVec (s : ℝ) : Fin 2 → ℝ :=
  if s = 0 then fun _ ↦ 1 / 2 else if 0 < s then Pi.single 0 1 else Pi.single 1 1

/-- The statistic `Ū = (x_1(t_j) - x_2(t_j))/2` read by `TC_δ(b, S)` at the batch end
`t_j = j/N` of the observed path `x` (the value of `Ū` at the clock `t_j/4` while both arms are
pulled at equal rates); `0` for `j > N`. -/
noncomputable def tcBatchStat (N : ℕ) (hN : 0 < N) (x : C(I, Fin 2 → ℝ)) (j : ℕ) : ℝ :=
  if h : j ≤ N then
    (x ((TimeGrid.uniform N hN).t ⟨j, by simp [TimeGrid.uniform]; omega⟩) 0 -
      x ((TimeGrid.uniform N hN).t ⟨j, by simp [TimeGrid.uniform]; omega⟩) 1) / 2
  else 0

lemma measurable_tcState (b : ℝ) (L : ℕ) (j : ℕ) :
    Measurable fun z : ℕ → ℝ ↦ tcState b L z j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    simp only [tcState]
    refine Measurable.ite ?_ ih (Measurable.ite ?_ (Measurable.ite ?_ measurable_const
      measurable_const) measurable_const)
    · exact ih (measurableSet_singleton 0).compl
    · exact (measurableSet_le measurable_const
        (continuous_abs.measurable.comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) (j + 1)))).union
        (MeasurableSet.const _)
    · exact measurableSet_le measurable_const (measurable_pi_apply _)

lemma measurable_tcVec : Measurable tcVec := by
  unfold tcVec
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma tcVec_mem_simplex (s : ℝ) : tcVec s ∈ LMLExplore.simplex (Fin 2) := by
  unfold tcVec
  split_ifs
  · rw [LMLExplore.mem_simplex_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    simp only [Fin.sum_univ_two]
    norm_num
  · rw [LMLExplore.mem_simplex_iff]
    exact ⟨fun a ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  · rw [LMLExplore.mem_simplex_iff]
    exact ⟨fun a ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

lemma measurable_tcBatchStat (N : ℕ) (hN : 0 < N) :
    Measurable fun x : C(I, Fin 2 → ℝ) ↦ tcBatchStat N hN x := by
  refine Measurable.of_eval fun j ↦ ?_
  unfold tcBatchStat
  split_ifs with h
  · have h0 := (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousMap.measurable_eval ((TimeGrid.uniform N hN).t ⟨j, by
        simp [TimeGrid.uniform]; omega⟩))
    have h1 := (measurable_pi_apply (X := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousMap.measurable_eval ((TimeGrid.uniform N hN).t ⟨j, by
        simp [TimeGrid.uniform]; omega⟩))
    exact (h0.sub h1).div_const 2
  · exact measurable_const

/-- The batched policy **`TC_δ(b, S)`**, `δ = 1/N` [INC-P001, Definition `def:K2-tc`]: the uniform
grid `(j/N)_{j ≤ N}`; on the cell `[t_i, t_{i+1}]` the proportions are `(½, ½)` while the test goes
on and the vertex of the committed arm after it, the test reading `Ū` at the batch ends
`t_1, …, t_i` (`tcBatchStat`) and stopping at the first batch end of clock `t_j/4 ≤ S` where
`|Ū| ≥ b`, or at the clock `S` (the batch end `L = ⌊4SN⌋`, which is `4SN` for the paper's batch
lengths), then committing to arm `1` if `Ū ≥ 0` and to arm `2` otherwise. -/
noncomputable def tcBatched (b : ℝ) (S : ℝ≥0) (N : ℕ) (hN : 0 < N) : DiscretePolicy (Fin 2) where
  grid := TimeGrid.uniform N hN
  rule i z := tcVec (tcState b ⌊4 * (S : ℝ) * N⌋₊ (tcBatchStat N hN z.2) i)
  measurable_rule _ :=
    measurable_tcVec.comp ((measurable_tcState _ _ _).comp
      ((measurable_tcBatchStat N hN).comp measurable_snd))
  rule_mem _ _ := tcVec_mem_simplex _

/-- The state of the batched test after the batch end `j` depends only on the statistic at the
batch ends `1, …, j`. -/
lemma tcState_congr (b : ℝ) (L : ℕ) {z z' : ℕ → ℝ} (j : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ j → z k = z' k) : tcState b L z j = tcState b L z' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [tcState, ih fun k hk1 hk2 ↦ h k hk1 (by omega), h (j + 1) (by omega) le_rfl]

/-- **Known case**: `TC_δ(b, S)` is a batched policy (the paper's remark after Definition
`def:K2-tc`): the rule of the cell `i` reads only the values of the observed path at the batch ends
`t_1, …, t_i`. -/
lemma isBatched_tcBatched (b : ℝ) (S : ℝ≥0) (N : ℕ) (hN : 0 < N) :
    (tcBatched b S N hN).IsBatched := by
  intro i
  have hi : (i : ℕ) < N := i.isLt
  set g : ℝ × (Fin i → Fin 2 → ℝ) → ℕ → ℝ := fun p j ↦
    if h : 1 ≤ j ∧ j ≤ i then (p.2 ⟨j - 1, by omega⟩ 0 - p.2 ⟨j - 1, by omega⟩ 1) / 2 else 0
    with hg
  have hgm : Measurable g := by
    refine Measurable.of_eval fun j ↦ ?_
    simp only [hg]
    split_ifs with h
    · have h0 : Measurable fun p : ℝ × (Fin i → Fin 2 → ℝ) ↦ p.2 ⟨j - 1, by omega⟩ 0 :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      have h1 : Measurable fun p : ℝ × (Fin i → Fin 2 → ℝ) ↦ p.2 ⟨j - 1, by omega⟩ 1 :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
      exact (h0.sub h1).div_const 2
    · exact measurable_const
  refine ⟨fun p ↦ tcVec (tcState b ⌊4 * (S : ℝ) * N⌋₊ (g p) i),
    measurable_tcVec.comp ((measurable_tcState _ _ _).comp hgm), fun u x ↦ ?_⟩
  change tcVec (tcState b _ (tcBatchStat N hN x) i) = _
  congr 1
  refine tcState_congr _ _ _ fun k hk1 hk2 ↦ ?_
  have hkN : k ≤ N := by omega
  have hk : (⟨k - 1 + 1, by simp [tcBatched, TimeGrid.uniform]; omega⟩ :
      Fin ((tcBatched b S N hN).grid.m + 1)) = ⟨k, by simp [tcBatched, TimeGrid.uniform]; omega⟩ :=
    Fin.ext (by simp; omega)
  simp only [tcBatchStat, hkN, hg, hk1, hk2, and_self, ↓reduceDIte, hk]
  rfl

/-! ### Checks (AGENTS.md §6.4) -/

/-- **Known case**: the variances of the recursion are the increments of the clock `Ī` along a
block on arm `1`, `(s^{(1)}_{ij})² = I_{i+1,j} - I_{ij} = εj²/((i + j)(i + j + 1))`, `ε = 1/n`
(formula `(eq:K2-clock)` of [INC-P001]). -/
lemma latticeClock_succ_sub (n i j : ℕ) (hn : 0 < n) (hij : 0 < i + j) :
    latticeClock 0 n (i + 1) j - latticeClock 0 n i j =
      (1 / n : ℝ) * j ^ 2 / ((i + j) * (i + j + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hij' : (0 : ℝ) < i + j := by exact_mod_cast hij
  simp only [latticeClock, infoClock]
  push_cast
  field_simp
  ring

/-- **Known case**: `R_{ij} = 0` on the diagonal `i + j = n` [INC-P001, Definition `def:K2-rec`]
(and beyond it). -/
lemma bayesRec_of_le (d : ℝ) {n i j : ℕ} (h : n ≤ i + j) (u : ℝ) : bayesRec d n i j u = 0 := by
  simp [bayesRec, Nat.sub_eq_zero_of_le h, revealAux]

/-- **Known case**: below the diagonal, `R_{ij}` is the minimum of the two terms of
[INC-P001, Definition `def:K2-rec`]. -/
lemma bayesRec_eq_min (d : ℝ) {n i j : ℕ} (h : i + j < n) (u : ℝ) :
    bayesRec d n i j u = min (bayesStep1 d n i j u) (bayesStep2 d n i j u) := by
  have h1 : n - (i + j) = (n - (i + 1 + j)) + 1 := by omega
  have h2 : n - (i + (j + 1)) = n - (i + 1 + j) := by omega
  simp only [bayesRec, bayesStep1, bayesStep2, h1, revealAux, h2]

/-- **Known case**: without gap, `h = (m, m)`, test-then-commit has risk `0`. -/
lemma tcPolicyRisk_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → Fin 2 → C(ℝ≥0, ℝ)) (b : ℝ) (S : ℝ≥0) (m : ℝ) :
    tcPolicyRisk P Y b S (fun _ ↦ m) = 0 := by
  simp [tcPolicyRisk, loss]

/-- **Known case**: the allocation of `TC(b, S)` splits the time, `τ_1(t) + τ_2(t) = t`. -/
lemma tcAlloc_sum (b : ℝ) (S : ℝ≥0) (y : Fin 2 → C(ℝ≥0, ℝ)) (t : I) :
    ∑ k, tcAlloc b S y t k = t := by
  simp only [tcAlloc, ContinuousMap.coe_mk, Fin.sum_univ_two]
  rcases min_cases (t : ℝ) (4 * (tcStop b S y : ℝ)) with ⟨h, hle⟩ | ⟨h, hlt⟩ <;>
    rcases max_cases ((t : ℝ) - 4 * tcStop b S y) 0 with ⟨h', _⟩ | ⟨h', _⟩ <;>
    unfold tcArm <;> split_ifs <;> simp_all <;> linarith

end Incognita.StochasticBandits.TwoArm
