/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses
public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.BatchedBandits.HY.Structure

/-! # The learner BSP (batched structured pacing)

The learner `BSP(ε)` of [INC-P012, Definition `def:bsp`, Algorithm 2] for a class `Θ ⊆ Θ_B` of
Bernoulli instances, as a deterministic LML algorithm on a grid `g`, with the strictly convex
allocation problem of [INC-P012, Definition `def:bsp-feasible`].

**Rounds are numbered from `0`** (LML, [INC-P006]): the paper's round `t` is the round `n = t - 1`,
whose policy sees the history `h` of the rounds `0, …, n - 1`. The quantities at the batch end `t_ℓ`
are functions of a history `h` of at least `t_ℓ` rounds and only use its rounds `< t ℓ`: the counts
`N_b(t_ℓ)` are P000's `HY.count h (g.t ℓ) b` and the empirical means `m̂_b(t_ℓ)` are P000's
`HY.pseudoMean 0 h (g.t ℓ) b` (pseudo-count `0`). The order of the arms is an enumeration
`e : Fin K ≃ α`. The net `U_j` is P000's `g.netSize 2 j` (`U_1 = 1`, `U_{ℓ+1} = ⌈(log t_ℓ)²⌉`) and
the well-sampled set `𝒲_ℓ` is P000's `HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ)`.

## Main definitions

* `BSP.localAlternatives Θ v a ρ`, `BSP.feasible Θ v a ρ`, `BSP.objective σ v a`,
  `BSP.allocation Θ σ v a ρ`: the localised alternatives `Λ_ρ(ϑ, a)`, the feasible allocations
  `𝓕(ϑ, a, ρ)`, the objective `F_σ(·; ϑ, a)` and its minimiser `η_σ(ϑ, a, ρ)`.
* `BSP.exponent K ε`, `BSP.threshold ε g ℓ`, `BSP.radius g ℓ`: `σ`, `h_ℓ` and `ρ_ℓ`.
* `BSP.leader`, `BSP.testStat`, `BSP.IsCertified`, `BSP.batchAllocation`, `BSP.target`: the leader
  `ĉ_ℓ`, the test statistic `Z_ℓ`, the verdict, the allocation `η̂_ℓ` and the targets `n_{ℓ,b}(t)`.
* `BSP.next`, `bsp`: the arm pulled at a round, and the learner `BSP(ε)`.
* `BSP.IsGood`: the event `𝒢_ℓ` of [INC-P012, Lemma `lem:bsp-good`].

## Main statements

* `BSP.leader_of_exists`, `BSP.leader_of_forall_not`: the leader is the first maximiser of the
  empirical means over the well-sampled arms, over all the arms if there is none.
* `BSP.pseudoMean_leader_eq_reference`: the leader has the empirical mean of P000's `HY.reference 0`
  at the same cutoff and net size; only the choice between tied arms differs.
* `BSP.next_of_lt`, `BSP.next_of_exists`, `BSP.next_of_forall_not`: the three cases of the rule.
* `BSP.next_congr`: the rule uses the actions and the rewards of the rounds `< t_ℓ` only.
* `BSP.measurable_next`: the arm pulled is a measurable function of the history.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset

open scoped ENNReal

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace BSP

/-! ### The strictly convex allocation -/

section Allocation

variable {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]

/-- The **localised alternatives** `Λ_ρ(ϑ, a) = {λ ∈ Θ : a⋆(λ) ≠ a, |m_a(λ) - ϑ_a| ≤ ρ}`
[INC-P012, Definition `def:bsp-feasible`]. -/
def localAlternatives (Θ : Set (Kernel α ℝ)) (v : α → ℝ) (a : α) (ρ : ℝ) : Set (Kernel α ℝ) :=
  {l | l ∈ Θ ∧ bestArm l ≠ a ∧ |meanVec l a - v a| ≤ ρ}

variable [DecidableEq α]

/-- The **feasible allocations** `𝓕(ϑ, a, ρ)` [INC-P012, Definition `def:bsp-feasible`]: the
`η ∈ [0, ∞)^α` with `η_a = 0` and `∑_{b ≠ a} η_b kl(ϑ_b, m_b(λ)) ≥ 1` for every `λ ∈ Λ_ρ(ϑ, a)`. The
sums are in `ℝ≥0∞`, `kl` is LMLExplore's `klBer`. -/
def feasible (Θ : Set (Kernel α ℝ)) (v : α → ℝ) (a : α) (ρ : ℝ) : Set (α → ℝ) :=
  {η | (∀ b, 0 ≤ η b) ∧ η a = 0 ∧ ∀ l ∈ localAlternatives Θ v a ρ,
    1 ≤ ∑ b ∈ univ.erase a, ENNReal.ofReal (η b) * LMLExplore.klBer (v b) (meanVec l b)}

omit [MeasurableSpace α] [Nonempty α] in
/-- The **strictly convex objective** `F_σ(η; ϑ, a) = ∑_{b ≠ a} (η_b (ϑ_a - ϑ_b))^{1 + σ}`
[INC-P012, Definition `def:bsp-feasible`]. -/
noncomputable def objective (σ : ℝ) (v : α → ℝ) (a : α) (η : α → ℝ) : ℝ :=
  ∑ b ∈ univ.erase a, (η b * (v a - v b)) ^ (1 + σ)

open Classical in
/-- The **allocation** `η_σ(ϑ, a, ρ)` [INC-P012, Lemma `lem:bsp-alloc`]: the minimiser of
`F_σ(·; ϑ, a)` over `𝓕(ϑ, a, ρ)`. It exists and is unique under the hypotheses of that lemma; when
there is no minimiser, a case the paper does not use, the value is `0`. -/
noncomputable def allocation (Θ : Set (Kernel α ℝ)) (σ : ℝ) (v : α → ℝ) (a : α) (ρ : ℝ) : α → ℝ :=
  if h : ∃ η ∈ feasible Θ v a ρ, IsMinOn (objective σ v a) (feasible Θ v a ρ) η then h.choose
  else 0

/-- **Known case**: without localised alternative, the allocation `0` is feasible. -/
lemma zero_mem_feasible {Θ : Set (Kernel α ℝ)} {v : α → ℝ} {a : α} {ρ : ℝ}
    (h : localAlternatives Θ v a ρ = ∅) : 0 ∈ feasible Θ v a ρ :=
  ⟨fun _ ↦ le_rfl, rfl, by simp [h]⟩

/-- **Exclusion**: with a localised alternative, the allocation `0` is not feasible. -/
lemma zero_notMem_feasible {Θ : Set (Kernel α ℝ)} {v : α → ℝ} {a : α} {ρ : ℝ}
    (h : (localAlternatives Θ v a ρ).Nonempty) : 0 ∉ feasible Θ v a ρ := by
  rintro ⟨-, -, h0⟩
  obtain ⟨l, hl⟩ := h
  simpa using h0 l hl

omit [DecidableEq α] in
/-- **Known case**: at the means of `θ ∈ Θ ⊆ Θ_B` and `ρ = 0`, a confusing instance of `θ` is a
localised alternative. -/
lemma confusing_subset_localAlternatives (Θ : Set (Kernel α ℝ)) (θ : Kernel α ℝ) :
    confusing Θ θ ⊆ localAlternatives Θ (meanVec θ) (bestArm θ) 0 := by
  rintro l ⟨⟨hl, hla⟩, h⟩
  refine ⟨hl, fun heq ↦ ?_, by simp [meanVec, hla]⟩
  have := h (bestArm θ) gap_bestArm
  rw [← heq, gap_bestArm] at this
  exact this.false

end Allocation

/-! ### The quantities of the grid -/

/-- The **exponent** `σ = log(1 + ε/10) / log K` [INC-P012, Definition `def:bsp`]. -/
noncomputable def exponent (K : ℕ) (ε : ℝ) : ℝ := Real.log (1 + ε / 10) / Real.log K

/-- The **threshold** `h_ℓ = (1 + ε/4) x_{ℓ-1}² log t_ℓ`, `x_0 = 1` [INC-P012, Definition
`def:bsp`]. -/
noncomputable def threshold (ε : ℝ) (g : Grid K) (ℓ : ℕ) : ℝ :=
  (1 + ε / 4) * g.ratio (ℓ - 1) ^ 2 * Real.log (g.t ℓ)

/-- The **radius** `ρ_ℓ = (log t_ℓ)^{-1/4}` [INC-P012, Definition `def:bsp`]. -/
noncomputable def radius (g : Grid K) (ℓ : ℕ) : ℝ := Real.log (g.t ℓ) ^ (-(1 / 4 : ℝ))

/-! ### The verdict at a batch end -/

variable {α : Type*} {n : ℕ}

/-- The rewards of the rounds `< r` of the history are all in `{0, 1}`. -/
def IsBinary (h : Hist Unit α ℝ n) (r : ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < r → (h i).feedback = 0 ∨ (h i).feedback = 1

variable [Fintype α] [DecidableEq α] [Nonempty α]

open Classical in
/-- The **leader** `ĉ_ℓ` [INC-P012, Definition `def:bsp`]: the first maximiser, in the order `e`, of
the empirical means `m̂_b(t_ℓ)` over the well-sampled set `𝒲_ℓ = {b : N_b(t_ℓ) ≥ U_ℓ / 2}`, over all
the arms if `𝒲_ℓ` is empty. The arms out of a non-empty `𝒲_ℓ` get a score below all the empirical
means, so that they are never maximisers (`leader_of_exists`). P000's `HY.reference 0` at the cutoff
`t_ℓ` and the net size `U_ℓ` is the same notion with LML's `argmax` instead of the first maximiser:
the two arms have the same empirical mean (`pseudoMean_leader_eq_reference`). -/
noncomputable def leader (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) : α :=
  if ∃ c, HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c then
    firstArgmax e fun c ↦ if HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c
      then HY.pseudoMean 0 h (g.t ℓ) c else (⨅ b, HY.pseudoMean 0 h (g.t ℓ) b) - 1
  else firstArgmax e (HY.pseudoMean 0 h (g.t ℓ))

/-- If some arm is well sampled, the leader is well sampled, it maximises the empirical mean over
the well-sampled arms, and every well-sampled arm before it has a smaller empirical mean. -/
lemma leader_of_exists (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (hW : ∃ c, HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c) :
    HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) (leader e g ℓ h) ∧
      (∀ c, HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c →
        HY.pseudoMean 0 h (g.t ℓ) c ≤ HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h)) ∧
      ∀ j < e.symm (leader e g ℓ h), HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) (e j) →
        HY.pseudoMean 0 h (g.t ℓ) (e j) < HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h) := by
  classical
  have hdef := (ite_eq_left hW).symm.trans (show _ = leader e g ℓ h from rfl)
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hdef
  have hinf (c : α) : (⨅ b, HY.pseudoMean 0 h (g.t ℓ) b) ≤ HY.pseudoMean 0 h (g.t ℓ) c :=
    ciInf_le (Set.finite_range _).bddBelow c
  have hL : HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) (leader e g ℓ h) := by
    by_contra hne
    obtain ⟨c, hc⟩ := hW
    have := h1 (e.symm c)
    simp only [Equiv.apply_symm_apply, hc, hne, ite_true, ite_false] at this
    linarith [hinf c]
  refine ⟨hL, fun c hc ↦ ?_, fun j hj hjW ↦ ?_⟩
  · simpa [hc, hL] using h1 (e.symm c)
  · simpa [hjW, hL] using h2 j hj

/-- If no arm is well sampled, the leader is the first maximiser of the empirical means. -/
lemma leader_of_forall_not (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (hW : ∀ c, ¬ HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c) :
    leader e g ℓ h = firstArgmax e (HY.pseudoMean 0 h (g.t ℓ)) := by
  simp [leader, hW]

/-- **Known case**: the leader and P000's reference `HY.reference 0` at the cutoff `t_ℓ` and the net
size `U_ℓ` have the same empirical mean. They may differ when it is attained by several arms: the
leader is the first one in the order `e`, the reference is chosen by LML's `argmax`. -/
lemma pseudoMean_leader_eq_reference (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) :
    HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h) =
      HY.pseudoMean 0 h (g.t ℓ) (HY.reference 0 h (g.t ℓ) (g.netSize 2 ℓ)) := by
  by_cases hW : ∃ c, HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c
  · obtain ⟨hL, hmax, -⟩ := leader_of_exists e g ℓ h hW
    exact le_antisymm (HY.reference_spec hL).2 (hmax _ (HY.reference_spec hL).1)
  · rw [leader_of_forall_not e g ℓ h (not_exists.mp hW), HY.reference, ite_eq_right hW, HY.leader]
    exact apply_firstArgmax_eq_apply_argmax e _

variable [MeasurableSpace α]

open Classical in
/-- The **test statistic** `Z_ℓ` [INC-P012, Definition `def:bsp`]: if the rewards up to `t_ℓ` are in
`{0, 1}`, the infimum of `∑_b N_b(t_ℓ) kl(m̂_b(t_ℓ), m_b(λ))` over the `λ ∈ Θ` with `a⋆(λ) ≠ ĉ_ℓ`
(`inf ∅ = ∞`), and `0` otherwise; in `ℝ≥0∞`. -/
noncomputable def testStat (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) : ℝ≥0∞ :=
  if IsBinary h (g.t ℓ) then
    ⨅ l ∈ {l : Kernel α ℝ | l ∈ Θ ∧ bestArm l ≠ leader e g ℓ h},
      ∑ b, (HY.count h (g.t ℓ) b : ℝ≥0∞) *
        LMLExplore.klBer (HY.pseudoMean 0 h (g.t ℓ) b) (meanVec l b)
  else 0

/-- The leader `ĉ_ℓ` is **certified** at `t_ℓ` [INC-P012, Definition `def:bsp`, (V1)–(V3)];
otherwise it is ambiguous. The minimum of (V3) is a bound for every `b ≠ ĉ_ℓ`. -/
@[mk_iff]
structure IsCertified (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) : Prop where
  /-- (V1): the rewards up to `t_ℓ` are in `{0, 1}`. -/
  isBinary : IsBinary h (g.t ℓ)
  /-- (V1): `Z_ℓ ≥ h_ℓ`. -/
  threshold_le : ENNReal.ofReal (threshold ε g ℓ) ≤ testStat Θ e g ℓ h
  /-- (V2): the empirical means are in `(0, 1)`. -/
  mem_Ioo : ∀ b, HY.pseudoMean 0 h (g.t ℓ) b ∈ Set.Ioo (0 : ℝ) 1
  /-- (V2): the leader is the unique maximiser of the empirical means. -/
  lt_leader : ∀ b, b ≠ leader e g ℓ h →
    HY.pseudoMean 0 h (g.t ℓ) b < HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h)
  /-- (V3): the radius is smaller than half the smallest empirical gap. -/
  radius_lt : ∀ b, b ≠ leader e g ℓ h → radius g ℓ <
    1 / 2 * (HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) b)

/-- The **allocation** `η̂_ℓ = η_σ(m̂(t_ℓ), ĉ_ℓ, ρ_ℓ)` [INC-P012, Definition `def:bsp`], used when
the leader is certified. -/
noncomputable def batchAllocation (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K)
    (ℓ : ℕ) (h : Hist Unit α ℝ n) : α → ℝ :=
  allocation Θ (exponent K ε) (HY.pseudoMean 0 h (g.t ℓ)) (leader e g ℓ h) (radius g ℓ)

open Classical in
/-- The **targets** `n_{ℓ,b}(t)` [INC-P012, Definition `def:bsp`], at the paper's round `t ≥ 1`:
`K + min(U_{ℓ+1}, max(⌈(log t)^{3/4}⌉, ⌈(1 + 3ε/4) x_ℓ² η̂_{ℓ,b} log t⌉))` if the leader is
certified (the paper uses it for `b ≠ ĉ_ℓ`), and `K + U_{ℓ+1}` if it is ambiguous. -/
noncomputable def target (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (t : ℕ) (b : α) : ℕ :=
  if IsCertified Θ e ε g ℓ h then
    K + min (g.netSize 2 (ℓ + 1)) (max ⌈Real.log t ^ (3 / 4 : ℝ)⌉₊
      ⌈(1 + 3 * ε / 4) * g.ratio ℓ ^ 2 * batchAllocation Θ e ε g ℓ h b * Real.log t⌉₊)
  else K + g.netSize 2 (ℓ + 1)

/-- The **good event** `𝒢_ℓ` [INC-P012, Lemma `lem:bsp-good`] at the instance `θ`: `ĉ_ℓ = a⋆(θ)`,
the leader is certified at `t_ℓ`, and `η̂_{ℓ,b} ≤ η⋆_b + δ₁` for every `b ≠ a⋆(θ)`, where
`η⋆ = η_σ(μ(θ), a⋆(θ), 0)`. -/
def IsGood (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (θ : Kernel α ℝ) (δ₁ : ℝ)
    (ℓ : ℕ) (h : Hist Unit α ℝ n) : Prop :=
  leader e g ℓ h = bestArm θ ∧ IsCertified Θ e ε g ℓ h ∧ ∀ b, b ≠ bestArm θ →
    batchAllocation Θ e ε g ℓ h b ≤ allocation Θ (exponent K ε) (meanVec θ) (bestArm θ) 0 b + δ₁

/-! ### One round of BSP -/

/-- The arm `b` is **below its target** at the round `n` (the paper's `t = n + 1`), in batch
`ℓ + 1`: `N_b(t - 1) < n_{ℓ,b}(t)`, and `b ≠ ĉ_ℓ` if `ĉ_ℓ` is certified [INC-P012, Definition
`def:bsp`, the rule]. -/
def IsBelowTarget (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (b : α) : Prop :=
  (IsCertified Θ e ε g ℓ h → b ≠ leader e g ℓ h) ∧
    pullCount' n h b < target Θ e ε g ℓ h (n + 1) b

open Classical in
/-- The arm pulled by `BSP(ε)` on the grid `g` at the round `n` (the paper's `t = n + 1`), from the
history `h` of the rounds `0, …, n - 1` [INC-P012, Definition `def:bsp`, Algorithm 2]:
* batch 1 (`n < t 1`): the arm of rank `(n mod K) + 1` (`roundRobinArm e n`);
* batch `ℓ + 1`, `ℓ = g.batchOf n - 1 ≥ 1`: the first arm below its target if there is one, and
  otherwise the leader `ĉ_ℓ`.
The first arm satisfying a condition is the first maximiser of its indicator. -/
noncomputable def next (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if n < g.t 1 then roundRobinArm e n
  else if ∃ b, IsBelowTarget Θ e ε g (g.batchOf n - 1) h b then
    firstArgmax e fun b ↦ if IsBelowTarget Θ e ε g (g.batchOf n - 1) h b then 1 else 0
  else leader e g (g.batchOf n - 1) h

variable (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K)

/-- **Known case**: in the first batch BSP plays round robin. -/
lemma next_of_lt (hn : n < g.t 1) (h : Hist Unit α ℝ n) : next Θ e ε g n h = roundRobinArm e n := by
  simp [next, hn]

/-- **Known case**: after the first batch, if some arm is below its target, BSP pulls the first
one. -/
lemma next_of_exists (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hb : ∃ b, IsBelowTarget Θ e ε g (g.batchOf n - 1) h b) :
    IsBelowTarget Θ e ε g (g.batchOf n - 1) h (next Θ e ε g n h) ∧
      ∀ j < e.symm (next Θ e ε g n h), ¬ IsBelowTarget Θ e ε g (g.batchOf n - 1) h (e j) := by
  classical
  have hnext : next Θ e ε g n h = firstArgmax e fun b ↦
      if IsBelowTarget Θ e ε g (g.batchOf n - 1) h b then (1 : ℝ) else 0 := by
    simp only [next, not_lt.mpr hn, ite_false, hb, ite_true]
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hnext.symm
  obtain ⟨b, hb'⟩ := hb
  have hU : IsBelowTarget Θ e ε g (g.batchOf n - 1) h (next Θ e ε g n h) := by
    by_contra hne
    have := h1 (e.symm b)
    simp only [Equiv.apply_symm_apply, hb', hne, ite_true, ite_false] at this
    linarith
  refine ⟨hU, fun j hj hne ↦ ?_⟩
  have := h2 j hj
  simp [hU, hne] at this

/-- **Known case**: after the first batch, if no arm is below its target, BSP pulls the leader. -/
lemma next_of_forall_not (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n)
    (hb : ∀ b, ¬ IsBelowTarget Θ e ε g (g.batchOf n - 1) h b) :
    next Θ e ε g n h = leader e g (g.batchOf n - 1) h := by
  simp [next, not_lt.mpr hn, hb]

/-- The rule of BSP depends on the history only through the actions and the rewards of the rounds
before the last batch end. -/
lemma next_congr {h h' : Hist Unit α ℝ n} (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < g.t (g.batchOf n - 1) → (h i).feedback = (h' i).feedback) :
    next Θ e ε g n h = next Θ e ε g n h' := by
  classical
  set r := g.t (g.batchOf n - 1) with hr
  have h1 : HY.count h r = HY.count h' r := by
    funext c
    simp only [HY.count, ha]
  have h2 : HY.pseudoMean 0 h r = HY.pseudoMean 0 h' r := by
    funext c
    simp only [HY.pseudoMean, h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < r
    · simp only [HY.ind, ha, hy i hi]
    · simp [HY.ind, hi]
  have h3 : IsBinary h r ↔ IsBinary h' r :=
    forall₂_congr fun i hi ↦ by rw [hy i hi]
  have h4 : pullCount' n h = pullCount' n h' := by
    funext c
    simp only [pullCount', ha]
  have h5 : leader e g (g.batchOf n - 1) h = leader e g (g.batchOf n - 1) h' := by
    simp only [leader, HY.IsWellSampled, ← hr, h1, h2]
  have h6 : IsCertified Θ e ε g (g.batchOf n - 1) h ↔
      IsCertified Θ e ε g (g.batchOf n - 1) h' := by
    simp only [isCertified_iff, testStat, ← hr, h1, h2, h3, h5]
  have h7 (b : α) : IsBelowTarget Θ e ε g (g.batchOf n - 1) h b ↔
      IsBelowTarget Θ e ε g (g.batchOf n - 1) h' b := by
    simp only [IsBelowTarget, target, batchAllocation, ← hr, h2, h4, h5, h6]
  simp only [next, h5, h7]

/-! ### Measurability -/

variable [MeasurableSingletonClass α]

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSingletonClass α] in
lemma measurableSet_isBinary (r : ℕ) : MeasurableSet {h : Hist Unit α ℝ n | IsBinary h r} := by
  simp only [IsBinary, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_eq_fun (HY.measurable_feedback_apply i) measurable_const).union
    (measurableSet_eq_fun (HY.measurable_feedback_apply i) measurable_const)

omit [MeasurableSpace α] in
lemma measurable_leader [MeasurableSpace α] [MeasurableSingletonClass α] (ℓ : ℕ) :
    Measurable fun h : Hist Unit α ℝ n ↦ leader e g ℓ h := by
  classical
  have hm (c : α) := HY.measurable_pseudoMean (n := n) 0 (g.t ℓ) c
  have hW (c : α) := HY.measurableSet_isWellSampled (n := n) (g.t ℓ) (g.netSize 2 ℓ) c
  unfold leader
  refine Measurable.ite ?_ (measurable_firstArgmax e fun c ↦
    Measurable.ite (hW c) (hm c) ((Measurable.iInf hm).sub_const 1)) (measurable_firstArgmax e hm)
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion hW

/-- The arm pulled by BSP is a measurable function of the history. On the histories whose rewards
before the last batch end are in `{0, 1}`, it is a function of the actions and of these rewards,
which take finitely many values; on the others, the leader is ambiguous. -/
lemma measurable_next (n : ℕ) : Measurable (next Θ e ε g n) := by
  classical
  by_cases hn : n < g.t 1
  · simp only [funext fun h ↦ next_of_lt Θ e ε g hn h, measurable_const]
  set ℓ := g.batchOf n - 1 with hℓ
  set B : Set (Hist Unit α ℝ n) := {h | IsBinary h (g.t ℓ)}
  have hB : MeasurableSet B := measurableSet_isBinary (g.t ℓ)
  -- the rule off `B`
  set G : Hist Unit α ℝ n → α := fun h ↦
    if ∃ b, pullCount' n h b < K + g.netSize 2 (ℓ + 1) then
      firstArgmax e fun b ↦ if pullCount' n h b < K + g.netSize 2 (ℓ + 1) then 1 else 0
    else leader e g ℓ h
  have hlt (b : α) : MeasurableSet {h : Hist Unit α ℝ n |
      pullCount' n h b < K + g.netSize 2 (ℓ + 1)} :=
    measurableSet_lt (measurable_pullCount' n b) measurable_const
  have hG : Measurable G := by
    refine Measurable.ite ?_ (measurable_firstArgmax e fun b ↦
      Measurable.ite (hlt b) measurable_const measurable_const) (measurable_leader e g ℓ)
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion hlt
  have hGB (h : Hist Unit α ℝ n) (hh : h ∉ B) : next Θ e ε g n h = G h := by
    have hC : ¬ IsCertified Θ e ε g ℓ h := fun hC ↦ hh hC.isBinary
    simp only [next, hn, ite_false, ← hℓ, IsBelowTarget, target, hC, false_imp_iff, true_and, G]
  -- the actions and the binary rewards on `B`
  set T : Hist Unit α ℝ n → Fin n → α × Bool := fun h i ↦
    ((h i).action, decide ((h i).feedback = 1))
  have hT : Measurable T := Measurable.of_eval fun i ↦
    (Round.measurable_action.comp (measurable_pi_apply i)).prodMk
      (measurable_to_bool (by
        simpa [Set.preimage] using
          measurableSet_eq_fun (HY.measurable_feedback_apply (α := α) i) measurable_const))
  have hTB {h h' : Hist Unit α ℝ n} (hh : h ∈ B) (hh' : h' ∈ B) (hTT : T h = T h') :
      next Θ e ε g n h = next Θ e ε g n h' := by
    have hi (i : Fin n) := Prod.ext_iff.mp (congrFun hTT i)
    refine next_congr Θ e ε g (fun i ↦ (hi i).1) fun i hir ↦ ?_
    have h1 : (h i).feedback = 1 ↔ (h' i).feedback = 1 := decide_eq_decide.mp (hi i).2
    rcases hh i hir with h0 | h0 <;> rcases hh' i hir with h0' | h0' <;> simp_all
  refine measurable_to_countable' fun a ↦ ?_
  have : next Θ e ε g n ⁻¹' {a} =
      (B ∩ T ⁻¹' (T '' (B ∩ next Θ e ε g n ⁻¹' {a}))) ∪ (Bᶜ ∩ G ⁻¹' {a}) := by
    ext h
    by_cases hh : h ∈ B
    · simp only [Set.mem_union, Set.mem_inter_iff, hh, true_and, Set.mem_compl_iff, not_true,
        false_and, or_false, Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun h1 ↦ ⟨h, ⟨hh, h1⟩, rfl⟩, fun ⟨h', ⟨hh', h1⟩, h2⟩ ↦ (hTB hh hh' h2.symm).trans h1⟩
    · simp [hh, hGB h hh]
  rw [this]
  exact (hB.inter (hT .of_discrete)).union (hB.compl.inter (hG (measurableSet_singleton a)))

end BSP

/-- The learner **`BSP(ε)`** on the grid `g` [INC-P012, Definition `def:bsp`]: the deterministic LML
algorithm whose action at the round `n` is `BSP.next Θ e ε g n h` for the history `h` of the rounds
`0, …, n - 1`. Its parameters are the class `Θ` (the paper takes `Θ ⊆ Θ_B`), the order `e` of the
arms and a margin `ε` (the paper takes `ε ∈ (0, 1)`). The paper's learner for imposed grids is the
family `g ↦ bsp Θ e ε g`; it has no parameter `x`. -/
noncomputable def bsp {α : Type*} [MeasurableSpace α] [DecidableEq α] [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) (g : Grid K) :
    Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ BSP.next Θ e ε g n x.1)
    fun n ↦ (BSP.measurable_next Θ e ε g n).comp measurable_fst

end Incognita.BatchedBandits
