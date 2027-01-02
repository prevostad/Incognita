/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Witnesses
public import Incognita.P016.Witnesses
public import Incognita.TransferBandits.RobustExponent
public import Incognita.TransferBandits.RobustRuns
public import Incognita.TransferBandits.UnitStacksChecks

/-! # P021: witnesses

The hypotheses of [INC-P021, Theorem `thm:main`] hold together, on one instance: two arms of laws
`δ_0` and `Ber(1/2)`, one source with the same laws, and the profile `0`, the most demanding. The
source-ignoring KL-UCB of [INC-P016] is robust for every profile and every source strategy
(`klucbLearner_isRobustUnder`), and Robust-Transfer exists for every profile
(`exists_isRobustTransfer`).

For each frozen statement `Incognita.Statements.P021.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance that satisfies all its hypotheses at once (AGENTS.md §6.4): that of
`main_hypotheses` for the parts of thm:main, the profile `β_k(z) = z`, which is continuous, for
lem:constant, a step at the drift `0` for cor:levels, and two sources for cor:count. The lemmas on
one law use the i.i.d. sequence of law `Ber(1/2)`, and prop:paid and cor:perfect a learner that
pulls one arm only (`constLearner`). The results on the exact exponents use the instance of
`nuAlt_hypotheses`, whose best arm has the law `Ber(3/4)`; a learner that never pulls it satisfies
the hypotheses of thm:exponent (i) and thm:logsize (iii), (iv).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
open Incognita.P016 Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

/-- The instance `(nuHalf, nuHalfSource)` is in `Θ`, with one source. -/
lemma nuHalf_mem_unitSourceInstances :
    (nuHalf, nuHalfSource) ∈ unitSourceInstances Bool (Fin 1) :=
  ⟨nuHalf_mem, ⟨inferInstance, fun j ↦ nuHalf_mem.2 j.1⟩, by rw [bestMean_nuHalf]; norm_num⟩

/-- Witness of `IsRobustUnder`: the source-ignoring KL-UCB is in `𝒞(β, N')` for every profile and
every source strategy, since it is consistent. -/
lemma klucbLearner_isRobustUnder {σ : Type*} [MeasurableSpace σ] {β : Bool → (σ → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) (ρ : ℕ → SourceSpace (Bool × σ) → Bool × σ → ℕ) :
    IsRobustUnder β ρ (klucbLearner (Bool × σ)) := by
  refine (isRobustUnder_zero_iff.2 ?_).mono fun k z hz ↦ (hβ.mem_Icc k z hz).1
  refine klucbLearner_isConsistentUnder_any (fun p hp ↦ ?_) ρ
  exact ⟨hp.1.1, hp.1.2.1⟩

/-- The sources of `nuHalfSource` have no drift. -/
lemma meanDrift_nuHalfSource (k : Bool) : meanDrift nuHalf nuHalfSource k = 0 :=
  meanDrift_eq_zero_of_le fun _ ↦ by rw [Kernel.comap_apply]

/-- The hypotheses of the three parts of [INC-P021, Theorem `thm:main`] hold together: a profile, a
size rule, a learner of the class, a Robust-Transfer, an instance of `Θ`, a suboptimal arm `a` that
satisfies ass:regular, and a best arm `j` with `β_j(δ_j) = 0`. -/
lemma main_hypotheses : ∃ (β : Bool → (Fin 1 → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool)
    (π' : PriorDataAlgorithm (Source (Bool × Fin 1)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin 1) ℝ) (a j : Bool), 2 ≤ Fintype.card Bool ∧ IsRobustnessProfile β ∧
      IsSourceStrategy ρ ∧ IsRobustUnder β ρ π ∧ IsRobustTransfer β π' ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin 1) ∧ (ν a)[id] < bestMean ν ∧
      IsTightOrNoJump β ν ν' ρ a ∧ (ν j)[id] = bestMean ν ∧ β j (meanDrift ν ν' j) = 0 := by
  have hβ : IsRobustnessProfile fun (_ : Bool) (_ : Fin 1 → ℝ) ↦ (0 : ℝ) :=
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩
  obtain ⟨π', hπ'⟩ := exists_isRobustTransfer hβ
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (nuHalf k)[id])
  exact ⟨_, fun _ ↦ constSize 0, klucbLearner _, π', nuHalf, nuHalfSource, false, j, P002.card_bool,
    hβ, fun _ ↦ isSizeRule_constSize 0, klucbLearner_isRobustUnder hβ _, hπ',
    nuHalf_mem_unitSourceInstances, false_suboptimal,
    fun i ↦ .inl (hasTightRatio_constSize_zero nuHalfSource (false, i)), hj, rfl⟩

/-! ### Theorem `thm:main` -/

/-- Hypotheses of `lower_bound` (thm:main (i)). -/
lemma lower_bound_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (ε : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ IsSourceStrategy ρ ∧ IsRobustUnder β ρ π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      IsTightOrNoJump β ν ν' ρ a ∧ 0 < ε :=
  let ⟨β, ρ, π, _, ν, ν', a, _, hK, hβ, hρ, hπ, _, hI, ha, hr, _⟩ := main_hypotheses
  ⟨1, β, ρ, π, ν, ν', a, 1, hK, le_rfl, hβ, hρ, hπ, hI, ha, hr, one_pos⟩

/-- Hypotheses of `lower_bound_mean` (after thm:main): those of `lower_bound`. -/
lemma lower_bound_mean_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (ε : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ IsSourceStrategy ρ ∧ IsRobustUnder β ρ π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      IsTightOrNoJump β ν ν' ρ a ∧ 0 < ε :=
  lower_bound_satisfiable

/-- Hypotheses of `transfer_robust` (thm:main (ii), the class). -/
lemma transfer_robust_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (∀ T, Measurable (ρ T)) ∧ IsRobustTransfer β π :=
  let ⟨β, ρ, _, π, _, _, _, _, hK, hβ, hρ, _, hπ, _⟩ := main_hypotheses
  ⟨1, β, ρ, π, hK, le_rfl, hβ, fun T ↦ (hρ T).measurable, hπ⟩

/-- Hypotheses of `exact_pulls` (thm:main, last sentence), those of its two claims included. -/
lemma exact_pulls_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ IsSourceStrategy ρ ∧ IsRobustTransfer β π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν j)[id] = bestMean ν ∧
      (ν a)[id] < bestMean ν ∧ IsTightOrNoJump β ν ν' ρ a ∧ β j (meanDrift ν ν' j) < 1 ∧
      β j (meanDrift ν ν' j) = 0 :=
  let ⟨β, ρ, _, π, ν, ν', a, j, hK, hβ, hρ, _, hπ, hI, ha, hr, hj, h0⟩ := main_hypotheses
  ⟨1, β, ρ, π, ν, ν', j, a, hK, le_rfl, hβ, hρ, hπ, hI, hj, ha, hr, h0.trans_lt one_pos, h0⟩

/-- Hypotheses of `upper_bound` (thm:main (ii), the bound). -/
lemma upper_bound_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool) (ε : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (∀ T, Measurable (ρ T)) ∧ IsRobustTransfer β π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν j)[id] = bestMean ν ∧
      β j (meanDrift ν ν' j) < 1 ∧ (ν a)[id] < bestMean ν ∧ IsTightOrNoJump β ν ν' ρ a ∧ 0 < ε :=
  let ⟨M, β, ρ, π, ν, ν', j, a, hK, hM, hβ, hρ, hπ, hI, hj, ha, hr, h1, _⟩ :=
    exact_pulls_satisfiable
  ⟨M, β, ρ, π, ν, ν', j, a, 1, hK, hM, hβ, fun T ↦ (hρ T).measurable, hπ, hI, hj, h1, ha, hr,
    one_pos⟩

/-- Hypotheses of `upper_bound_mean` (thm:main (iii)). -/
lemma upper_bound_mean_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (∀ T, Measurable (ρ T)) ∧ IsRobustTransfer β π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν j)[id] = bestMean ν ∧
      β j (meanDrift ν ν' j) = 0 ∧ (ν a)[id] < bestMean ν ∧ IsTightOrNoJump β ν ν' ρ a :=
  let ⟨M, β, ρ, π, ν, ν', j, a, hK, hM, hβ, hρ, hπ, hI, hj, ha, hr, _, h0⟩ :=
    exact_pulls_satisfiable
  ⟨M, β, ρ, π, ν, ν', j, a, hK, hM, hβ, fun T ↦ (hρ T).measurable, hπ, hI, hj, h0, ha, hr⟩

/-! ### Lemma `lem:constant` -/

/-- Hypotheses of `constant_lipschitz`, `constant_truncated`, `constant_large_sources` and
`constant_perturbed` (lem:constant): the profile `β_k(z) = z`, which has no jump, and `J = [M]`. -/
lemma constant_hypotheses : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (ν a)[id] < bestMean ν ∧
      ∀ i, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0) :=
  ⟨1, fun _ z ↦ z 0, nuHalf, nuHalfSource, false, P002.card_bool, le_rfl,
    ⟨fun _ _ hz ↦ ⟨hz.1 0, hz.2 0⟩, fun _ _ _ _ _ h ↦ h 0⟩, nuHalf_mem_unitSourceInstances,
    false_suboptimal, fun i ↦ noJumpAt_of_continuousOn (continuous_apply 0).continuousOn i _⟩

/-- Hypotheses of `constant_lipschitz` (lem:constant (a)). -/
lemma constant_lipschitz_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (ν a)[id] < bestMean ν :=
  let ⟨M, β, ν, ν', a, hK, hM, hβ, hI, ha, _⟩ := constant_hypotheses
  ⟨M, β, ν, ν', a, hK, hM, hβ, hI, ha⟩

/-- Hypotheses of `constant_perturbed` (lem:constant (d)). -/
lemma constant_perturbed_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (J : Finset (Fin M)) (ζ B : ℝ),
      2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      (∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) ∧ 0 < ζ ∧ 0 < B :=
  let ⟨M, β, ν, ν', a, hK, hM, hβ, hI, ha, hJ⟩ := constant_hypotheses
  ⟨M, β, ν, ν', a, Finset.univ, 1, 1, hK, hM, hβ, hI, ha, fun i _ ↦ hJ i, one_pos, one_pos⟩

/-- Hypotheses of `constant_truncated` (lem:constant (b)). -/
lemma constant_truncated_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (J : Finset (Fin M)) (ζ : ℝ),
      2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      (∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) ∧ 0 < ζ :=
  let ⟨M, β, ν, ν', a, J, ζ, _, hK, hM, hβ, hI, ha, hJ, hζ, _⟩ := constant_perturbed_satisfiable
  ⟨M, β, ν, ν', a, J, ζ, hK, hM, hβ, hI, ha, hJ, hζ⟩

/-- Hypotheses of `constant_large_sources` (lem:constant (c)). -/
lemma constant_large_sources_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool), 2 ≤ Fintype.card Bool ∧
      1 ≤ M ∧ IsRobustnessProfile β ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (ν a)[id] < bestMean ν ∧
      ∀ i, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0) :=
  constant_hypotheses

/-! ### Corollaries `cor:levels` and `cor:count` -/

/-- Hypotheses of `step_profile` (cor:levels): `J = 1`, `L = (0, 1)`, `b = (0, 1/2)` and `c = 1`, an
insurance at the level `1/2` against any drift. -/
lemma step_profile_satisfiable : ∃ (J : ℕ) (L b : Fin (J + 1) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin 1) ℝ) (a : Bool) (β : Bool → (Fin 1 → ℝ) → ℝ) (c : ℝ),
      2 ≤ Fintype.card Bool ∧ 0 ≤ L 0 ∧ StrictMono L ∧ L (Fin.last J) = 1 ∧ 0 ≤ b 0 ∧ Monotone b ∧
      b (Fin.last J) ≤ 1 ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin 1) ∧ (ν a)[id] < bestMean ν ∧
      (∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, z 0 ≤ L 0 → β a z = b 0) ∧
      (∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) 1, ∀ l : Fin J, L l.castSucc < z 0 → z 0 ≤ L l.succ →
        β a z = b l.succ) ∧ 0 ≤ c := by
  refine ⟨1, ![0, 1], ![0, 1 / 2], nuHalf, nuHalfSource, false,
    fun _ z ↦ if z 0 ≤ 0 then 0 else 1 / 2, 1, P002.card_bool, le_rfl,
    Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, rfl, le_rfl, Fin.monotone_iff_le_succ.2 fun i ↦ ?_,
    ?_, nuHalf_mem_unitSourceInstances, false_suboptimal, fun z _ hz ↦ ?_, fun z _ l hz _ ↦ ?_,
    zero_le_one⟩
  · fin_cases i; simp
  · fin_cases i; simp
  · simp only [Fin.last]; norm_num
  · simpa using hz
  · fin_cases l
    simpa using hz

/-- Two sources with the laws of the target. -/
lemma nuHalf_two_sources_mem : (nuHalf, (nuHalf.comap Prod.fst measurable_fst :
    Kernel (Bool × Fin 2) ℝ)) ∈ unitSourceInstances Bool (Fin 2) :=
  ⟨nuHalf_mem, ⟨inferInstance, fun j ↦ nuHalf_mem.2 j.1⟩, by rw [bestMean_nuHalf]; norm_num⟩

/-- Hypotheses of `corrupted_sources` (cor:count): two sources, the bounds `0` and the levels
`b_q = q/2`. -/
lemma corrupted_sources_satisfiable : ∃ (M : ℕ) (L : Bool → Fin M → ℝ) (b : ℕ → ℝ)
    (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool)
    (c : Fin M → ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ (∀ k i, L k i ∈ Set.Icc (0 : ℝ) 1) ∧
      0 ≤ b 0 ∧ MonotoneOn b (Set.Iic M) ∧ b M ≤ 1 ∧
      (∀ k, ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1,
        β k z = b (Finset.univ.filter fun i ↦ L k i < z i).card) ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧ 0 ≤ c :=
  ⟨2, fun _ _ ↦ 0, fun q ↦ q / 2, _, nuHalf, _, false, 1, P002.card_bool, one_le_two,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by norm_num, fun p _ q _ hpq ↦ by dsimp only; gcongr,
    by norm_num, fun _ _ _ ↦ rfl, nuHalf_two_sources_mem, false_suboptimal, zero_le_one⟩

/-- Hypotheses of `corrupted_sources_trim` (eq:trim): two sources, one of which may be corrupted. -/
lemma corrupted_sources_trim_satisfiable : ∃ (M : ℕ) (L : Bool → Fin M → ℝ) (q : ℕ)
    (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool)
    (c : Fin M → ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ (∀ k i, L k i ∈ Set.Icc (0 : ℝ) 1) ∧ q ≤ M ∧
      (∀ k, ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1,
        β k z = if (Finset.univ.filter fun i ↦ L k i < z i).card ≤ q then 0 else 1) ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧ 0 ≤ c :=
  ⟨2, fun _ _ ↦ 0, 1, _, nuHalf, _, false, 1, P002.card_bool, one_le_two,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, one_le_two, fun _ _ _ ↦ rfl, nuHalf_two_sources_mem,
    false_suboptimal, zero_le_one⟩

/-! ### Proposition `prop:paid`, Corollary `cor:perfect` and Proposition `prop:exchange` -/

/-- The learner that pulls the arm `b` at every round, whatever the source data. -/
noncomputable abbrev constLearner (b : Bool) :
    ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool :=
  fun _ ↦ .ofAlgorithm _ (Learning.Algorithm.const (Measure.dirac b))

/-- The learner `constLearner b` never pulls another arm. -/
lemma ae_onlineCount_constLearner {b k : Bool} (hk : k ≠ b) (ν' : Kernel (Bool × Fin 1) ℝ)
    (ν : Kernel Bool ℝ) [IsMarkovKernel ν]
    (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ) (T : ℕ) :
    ∀ᵐ x ∂(sourceGame ν' ρ ν (constLearner b) T), onlineCount k x.2 = 0 := by
  refine Measure.ae_compProd_of_ae_ae ((measurable_onlineCount k).comp measurable_snd
    (measurableSet_singleton 0)) (ae_of_all _ fun s ↦ ?_)
  rw [PriorDataAlgorithm.onlineKernel_ofAlgorithm _ ν T s (0 : Source Bool),
    ← TransferAlgorithm.constArm_eq_ofAlgorithm]
  filter_upwards [ae_onlineKernel_constArm b ν T 0] with h hh
  simp [onlineCount, hh, hk.symm]

/-- Hypotheses of `saving_paid` (prop:paid): a learner that never pulls `false`, with `x = 0`. -/
lemma saving_paid_satisfiable : ∃ (M : ℕ) (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν νt : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (x c : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      (∀ T, Measurable (ρ T)) ∧ ν ∈ unitBandits Bool ∧ ν' ∈ unitBandits (Bool × Fin M) ∧
      νt ∈ unitBandits Bool ∧ (∀ k, k ≠ a → νt k = ν k) ∧ 0 < klDiv (ν a) (νt a) ∧
      klDiv (ν a) (νt a) < ∞ ∧ 0 ≤ x ∧ 0 < liminf (fun T : ℕ ↦ sourceGame ν' ρ ν π T
        {y | (onlineCount a y.2 : ℝ) ≤ x * Real.log T}) atTop ∧
      c < 1 - x * (klDiv (ν a) (νt a)).toReal := by
  have hI := nuHalf_mem_unitSourceInstances
  have := hI.2.1.1
  refine ⟨1, fun _ ↦ constSize 0, constLearner true, nuHalf, nuAlt, nuHalfSource, false, 0, 0,
    P002.card_bool, le_rfl, fun _ ↦ (isSizeRule_constSize 0).measurable, hI.1, hI.2.1, nuAlt_mem,
    fun k hk ↦ nuAlt_eq_of_ne hk, klDiv_nuHalf_nuAlt_pos, klDiv_nuHalf_nuAlt_lt_top, le_rfl, ?_,
    by simp⟩
  have h (T : ℕ) : sourceGame nuHalfSource (fun _ ↦ constSize 0) nuHalf (constLearner true) T
      {y | (onlineCount false y.2 : ℝ) ≤ 0 * Real.log T} = 1 := by
    have : IsProbabilityMeasure (sourceGame nuHalfSource (fun _ ↦ constSize 0) nuHalf
        (constLearner true) T) := isProbabilityMeasure_priorGame _ _ _ _
    refine (measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ
    filter_upwards [ae_onlineCount_constLearner Bool.false_ne_true nuHalfSource nuHalf
      (fun _ ↦ constSize 0) T] with y hy
    simp [hy]
  simp only [h, liminf_const, zero_lt_one]

/-- Hypotheses of `full_adaptation` (cor:perfect), that on the learner included: `h = 1/2`, and the
learner that never pulls the second arm. -/
lemma full_adaptation_satisfiable : ∃ (a₁ a₂ : Bool) (h : ℝ) (p q : Bool → unitInterval)
    (ν' : Kernel (Bool × Fin 1) ℝ) (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool), Fintype.card Bool = 2 ∧ a₁ ≠ a₂ ∧
      h ∈ Set.Ioo (0 : ℝ) 1 ∧ (p a₁ : ℝ) = 1 / 2 ∧ (p a₂ : ℝ) = (1 - h) / 2 ∧
      (q a₁ : ℝ) = 1 / 2 ∧ (q a₂ : ℝ) = (1 + h) / 2 ∧
      ν' = (bernoulliBandit p).comap Prod.fst measurable_fst ∧ (∀ T, Measurable (ρ T)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ (bernoulliBandit p) π T
        {x | ε ≤ onlineCount a₂ x.2 / Real.log T}) atTop (𝓝 0) := by
  refine ⟨false, true, 1 / 2,
    fun k ↦ if k then ⟨1 / 4, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩,
    fun k ↦ if k then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 2, by norm_num, by norm_num⟩,
    _, fun _ ↦ constSize 0, constLearner false, Fintype.card_bool, Bool.false_ne_true,
    by norm_num, rfl, by norm_num, rfl, by norm_num, rfl,
    fun _ ↦ (isSizeRule_constSize 0).measurable, fun ε hε ↦ ?_⟩
  refine tendsto_const_nhds.congr fun T ↦ (measure_eq_zero_iff_ae_notMem.2 ?_).symm
  filter_upwards [ae_onlineCount_constLearner Bool.false_ne_true.symm _ _ _ T] with x hx
  simpa [hx] using hε

/-- Hypotheses of `one_alternative` (prop:exchange): the source-ignoring KL-UCB, whose exponent is
`0` at every instance, and no information in the source data. -/
lemma one_alternative_satisfiable : ∃ (M : ℕ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν νt : Kernel Bool ℝ)
    (ν' νt' : Kernel (Bool × Fin M) ℝ) (a : Bool) (b γ : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsSourceStrategy ρ ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (νt, νt') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      (∀ k, k ≠ a → νt k = ν k) ∧ (∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i)) ∧
      bestMean ν < (νt a)[id] ∧ klDiv (ν a) (νt a) < ∞ ∧
      (∀ i, klDiv (ν' (a, i)) (νt' (a, i)) < ∞) ∧ b ∈ Set.Icc (0 : ℝ) 1 ∧
      regretExponent νt' ρ νt π ≤ b ∧ 0 < γ := by
  have hI := nuHalf_mem_unitSourceInstances
  have := hI.2.1.1
  have hlt : bestMean nuAlt < 1 := (ciSup_le (Bool.forall_bool.2
    ⟨mean_lawAlt.le, P013.mean_lawHalf.trans_le (by norm_num)⟩)).trans_lt
      (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨1, fun _ ↦ constSize 0, klucbLearner _, nuHalf, nuAlt, nuHalfSource, nuHalfSource, false,
    0, 1, P002.card_bool, le_rfl, fun _ ↦ isSizeRule_constSize 0, hI, ⟨nuAlt_mem, hI.2.1, hlt⟩,
    false_suboptimal, fun k hk ↦ nuAlt_eq_of_ne hk, fun _ _ _ ↦ rfl, bestMean_lt_nuAlt,
    klDiv_nuHalf_nuAlt_lt_top, fun i ↦ by simp, ⟨le_rfl, zero_le_one⟩,
    (regretExponent_nonpos_iff nuAlt_mem hI.2.1).2 (klucbLearner_isConsistentUnder_any ?_ _),
    one_pos⟩
  rintro _ rfl
  exact ⟨nuAlt_mem, hI.2.1⟩

/-! ### Lemmas `lem:finite`, `lem:uniform`, `lem:moment` and `lem:typical` -/

/-- Hypotheses of `finite_alternatives` (lem:finite): those of `constant_perturbed`. -/
lemma finite_alternatives_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (a : Bool) (J : Finset (Fin M)) (ζ B : ℝ),
      2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν a)[id] < bestMean ν ∧
      (∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) ∧ 0 < ζ ∧ 0 < B :=
  constant_perturbed_satisfiable

/-- An i.i.d. sequence of law `Ber(1/2)`. -/
lemma iid_lawHalf : ∃ (P : Measure ℝ) (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ), P ∈ unitLaws ∧
    P[id] = 1 / 2 ∧ IsProbabilityMeasure μ ∧ (∀ n, HasLaw (X n) P μ) ∧ iIndepFun X μ :=
  ⟨P013.lawHalf, _, _, BatchedBandits.bernoulliMeasure_mem_unitLaws _, P013.mean_lawHalf,
    inferInstance, (P000.iid_coord _).2, (P000.iid_coord _).1⟩

/-- Hypotheses of `true_mean_evidence` (lem:uniform). -/
lemma true_mean_evidence_satisfiable : ∃ (P : Measure ℝ) (μ : Measure (ℕ → ℝ))
    (X : ℕ → (ℕ → ℝ) → ℝ) (u : ℝ), P ∈ unitLaws ∧ P[id] ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsProbabilityMeasure μ ∧ (∀ n, HasLaw (X n) P μ) ∧ iIndepFun X μ ∧ 0 ≤ u :=
  let ⟨P, μ, X, hP, hm, hμ, hX, hind⟩ := iid_lawHalf
  ⟨P, μ, X, 0, hP, by rw [hm]; norm_num, hμ, hX, hind, le_rfl⟩

/-- Hypotheses of `divergence_moment` (lem:moment), with `ε = 1/2`. -/
lemma divergence_moment_satisfiable : ∃ (P : Measure ℝ) (μ : Measure (ℕ → ℝ))
    (X : ℕ → (ℕ → ℝ) → ℝ) (ε r C : ℝ), P ∈ unitLaws ∧ IsProbabilityMeasure μ ∧
      (∀ n, HasLaw (X n) P μ) ∧ iIndepFun X μ ∧ ε ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      r = ε ^ 2 / Real.log (1 / ε) ∧ C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r) :=
  let ⟨P, μ, X, hP, _, hμ, hX, hind⟩ := iid_lawHalf
  ⟨P, μ, X, 1 / 2, _, _, hP, hμ, hX, hind, ⟨by norm_num, le_rfl⟩, rfl, rfl⟩

/-- Hypotheses of `false_mean_evidence` (lem:typical), with `x = 1/2` and `η = 1`. -/
lemma false_mean_evidence_satisfiable : ∃ (P : Measure ℝ) (μ : Measure (ℕ → ℝ))
    (X : ℕ → (ℕ → ℝ) → ℝ) (x η : ℝ), P ∈ unitLaws ∧ IsProbabilityMeasure μ ∧
      (∀ n, HasLaw (X n) P μ) ∧ iIndepFun X μ ∧ x ∈ Set.Ico (0 : ℝ) 1 ∧ 0 < η :=
  let ⟨P, μ, X, hP, _, hμ, hX, hind⟩ := iid_lawHalf
  ⟨P, μ, X, 1 / 2, 1, hP, hμ, hX, hind, ⟨by norm_num, by norm_num⟩, one_pos⟩

/-! ### Lemmas `lem:best` and `lem:sub` -/

/-- The arm `true` is the best arm of `nuHalf`. -/
lemma true_best : (nuHalf true)[id] = bestMean nuHalf :=
  P013.mean_lawHalf.trans bestMean_nuHalf.symm

/-- Hypotheses of `best_arm_index` (lem:best), those on the run included: the profile `0`, and
`ε = 1/4`. -/
lemma best_arm_index_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j : Bool) (b ε r C : ℝ) (Q : Measure Unit)
    (f : (n : ℕ) → Source (Bool × Fin M) × Unit × (Fin n → Bool × ℝ) → Bool)
    (N : SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (ν j)[id] = bestMean ν ∧ b = β j (meanDrift ν ν' j) ∧ b < 1 ∧ ε ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      ε < bestMean ν ∧ r = ε ^ 2 / Real.log (1 / ε) ∧ C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r) ∧
      IsProbabilityMeasure Q ∧ (∀ n, Measurable (f n)) ∧ IsRobustTransferRule β f ∧
      Measurable N := by
  have hβ : IsRobustnessProfile fun (_ : Bool) (_ : Fin 1 → ℝ) ↦ (0 : ℝ) :=
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩
  obtain ⟨f, hfm, hf⟩ := exists_isRobustTransferRule (𝒱 := Unit) hβ
  exact ⟨1, _, nuHalf, nuHalfSource, true, _, 1 / 4, _, _, Measure.dirac (), f, constSize 0,
    P002.card_bool, le_rfl, hβ, nuHalf_mem_unitSourceInstances, true_best, rfl, one_pos,
    by norm_num, by rw [bestMean_nuHalf]; norm_num, rfl, rfl, inferInstance, hfm, hf,
    (isSizeRule_constSize 0).measurable⟩

/-- Hypotheses of `suboptimal_arm_pulls` (lem:sub): the profile `0`, `ε = 1/8`, half the divergence
for `η`, null stacks and `T = 3`. -/
lemma suboptimal_arm_pulls_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool) (ε η : ℝ)
    (f : (n : ℕ) → Source (Bool × Fin M) × Unit × (Fin n → Bool × ℝ) → Bool)
    (N : SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ) (ω' : SourceSpace (Bool × Fin M))
    (X : Bool → ℕ → ℝ) (T : ℕ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν j)[id] = bestMean ν ∧ 0 < ε ∧
      (ν a)[id] < bestMean ν - 2 * ε ∧ 0 < η ∧
      η < (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal ∧ (∀ n, Measurable (f n)) ∧
      IsRobustTransferRule β f ∧ Measurable N ∧ ω' ∈ unitSourceSpace (Bool × Fin M) ∧
      (∀ k l, X k l ∈ Set.Icc (0 : ℝ) 1) ∧ Fintype.card Bool < T := by
  have hβ : IsRobustnessProfile fun (_ : Bool) (_ : Fin 1 → ℝ) ↦ (0 : ℝ) :=
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩
  obtain ⟨f, hfm, hf⟩ := exists_isRobustTransferRule (𝒱 := Unit) hβ
  have hm : bestMean nuHalf - 2 * (1 / 8) = 1 / 4 := by rw [bestMean_nuHalf]; norm_num
  have hpos : 0 < (dInf unitLaws (nuHalf false) (bestMean nuHalf - 2 * (1 / 8))).toReal := by
    have h : dInf unitLaws (nuHalf false) (1 / 4) = ENNReal.ofReal (-Real.log (1 - 1 / 4)) :=
      (BatchedBandits.dInf_unitLaws_bernoulliMeasure (p := 0) (by norm_num) (by norm_num)).trans
        (LMLExplore.klBer_zero_left (by norm_num))
    have hlog : 0 < -Real.log (1 - 1 / 4) := neg_pos.2 (Real.log_neg (by norm_num) (by norm_num))
    rw [hm, h, ENNReal.toReal_ofReal hlog.le]
    exact hlog
  exact ⟨1, _, nuHalf, nuHalfSource, true, false, 1 / 8, _, f, constSize 0, _, fun _ _ ↦ 0, 3,
    P002.card_bool, le_rfl, hβ, nuHalf_mem_unitSourceInstances, true_best, by norm_num,
    by rw [hm]; exact P013.mean_lawZero.trans_lt (by norm_num), half_pos hpos, half_lt_self hpos,
    hfm, hf, (isSizeRule_constSize 0).measurable, const_mem_unitSourceSpace ⟨le_rfl, zero_le_one⟩,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩

/-! ### Corollary `cor:complete` -/

/-- Hypotheses of `complete_class` (cor:complete (i)): the learner `π` is the source-ignoring
KL-UCB. -/
lemma complete_class_satisfiable : ∃ (M : ℕ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool)
    (π' : PriorDataAlgorithm (Source (Bool × Fin M)) Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsSourceStrategy ρ ∧ IsRobustTransfer (ownProfile ρ π) π' :=
  let ⟨π', hπ'⟩ := exists_isRobustTransfer
    (isRobustnessProfile_ownProfile (fun _ ↦ constSize 0) (klucbLearner (Bool × Fin 1)))
  ⟨1, _, _, π', P002.card_bool, le_rfl, fun _ ↦ isSizeRule_constSize 0, hπ'⟩

/-- Two learners can be run on the same source data. -/
lemma exists_coupling {ν : Kernel Bool ℝ} [IsMarkovKernel ν] {ν' : Kernel (Bool × Fin 1) ℝ}
    [IsMarkovKernel ν'] (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ)
    (π π' : ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool) (T : ℕ) :
    ∃ Q : Measure (Source (Bool × Fin 1) × (Fin T → Bool × ℝ) × (Fin T → Bool × ℝ)),
      Q.map (fun x ↦ (x.1, x.2.1)) = sourceGame ν' ρ ν π T ∧
      Q.map (fun x ↦ (x.1, x.2.2)) = sourceGame ν' ρ ν π' T := by
  refine ⟨sourceLaw ν' (ρ T) ⊗ₘ ((π T).onlineKernel ν T ×ₖ (π' T).onlineKernel ν T), ?_, ?_⟩
  · refine (Measure.compProd_map measurable_fst).symm.trans ?_
    rw [← Kernel.fst_eq, Kernel.fst_prod, sourceGame, priorGame]
  · refine (Measure.compProd_map measurable_snd).symm.trans ?_
    rw [← Kernel.snd_eq, Kernel.snd_prod, sourceGame, priorGame]

/-- Hypotheses of `complete_class_pulls` (cor:complete (ii)): that of `complete_class`, whose own
profile is `0` since KL-UCB is consistent. -/
lemma complete_class_pulls_satisfiable : ∃ (M : ℕ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool)
    (π' : PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool)
    (Q : (T : ℕ) → Measure (Source (Bool × Fin M) × (Fin T → Bool × ℝ) × (Fin T → Bool × ℝ)))
    (ε : ℝ), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsSourceStrategy ρ ∧
      IsRobustTransfer (ownProfile ρ π) π' ∧ (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧
      (ν j)[id] = bestMean ν ∧ ownProfile ρ π j (meanDrift ν ν' j) < 1 ∧
      (ν a)[id] < bestMean ν ∧ IsTightOrNoJump (ownProfile ρ π) ν ν' ρ a ∧
      (∀ T, (Q T).map (fun x ↦ (x.1, x.2.1)) = sourceGame ν' ρ ν π T) ∧
      (∀ T, (Q T).map (fun x ↦ (x.1, x.2.2)) = sourceGame ν' ρ ν (fun _ ↦ π') T) ∧ 0 < ε := by
  have hI := nuHalf_mem_unitSourceInstances
  have := hI.2.1.1
  have hβ : IsRobustnessProfile fun (_ : Bool) (_ : Fin 1 → ℝ) ↦ (0 : ℝ) :=
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩
  let ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ := fun _ ↦ constSize 0
  obtain ⟨π', hπ'⟩ := exists_isRobustTransfer
    (isRobustnessProfile_ownProfile ρ (klucbLearner (Bool × Fin 1)))
  choose Q hQ hQ' using exists_coupling (ν := nuHalf) (ν' := nuHalfSource) ρ
    (klucbLearner (Bool × Fin 1)) fun _ ↦ π'
  exact ⟨1, ρ, klucbLearner _, π', nuHalf, nuHalfSource, true, false, Q, 1, P002.card_bool, le_rfl,
    fun _ ↦ isSizeRule_constSize 0, hπ', hI, true_best,
    (ownProfile_le hβ (klucbLearner_isRobustUnder hβ ρ) true
      (meanDrift_mem_Icc hI.1 hI.2.1 true)).trans_lt one_pos, false_suboptimal,
    fun i ↦ .inl (hasTightRatio_constSize_zero nuHalfSource (false, i)), hQ, hQ', one_pos⟩

/-! ### Theorem `thm:exponent`, Lemma `lem:low` and Corollary `cor:sharp` -/

/-- A Bernoulli law of mean below `1` gives the value `0` with positive probability. -/
lemma bernoulli_Ico_pos {p : unitInterval} (hp : (p : ℝ) < 1) {m : ℝ} (hm : 0 < m) :
    0 < Ber((1 : ℝ), 0, p) (Set.Ico 0 m) := by
  have h0 : 0 < Ber((1 : ℝ), 0, p) {0} := by
    have h : 0 < unitInterval.toNNReal (unitInterval.symm p) := by
      rw [← NNReal.coe_pos, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      exact sub_pos.2 hp
    simpa [bernoulliMeasure_def] using h
  exact h0.trans_le (measure_mono (Set.singleton_subset_iff.2 ⟨le_rfl, hm⟩))

/-- The instance of the exact exponents: the single best arm `false` has the law `Ber(3/4)`, the
second best mean is `1/2`, and the arm `false` gives the value `0` with positive probability. -/
lemma nuAlt_hypotheses : (nuAlt, nuHalfSource) ∈ unitSourceInstances Bool (Fin 1) ∧
    (∀ j, j ≠ false → (nuAlt j)[id] < (nuAlt false)[id]) ∧
    IsGreatest ((fun j ↦ (nuAlt j)[id]) '' {false}ᶜ) (1 / 2) ∧ 0 < nuAlt false (Set.Ico 0 (1 / 2)) ∧
    (nuAlt true)[id] = 1 / 2 := by
  have h1 : (nuAlt true)[id] = 1 / 2 := P013.mean_lawHalf
  have hc : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  have hlt : bestMean nuAlt < 1 := (ciSup_le (Bool.forall_bool.2
    ⟨mean_lawAlt.le, h1.trans_le (by norm_num)⟩)).trans_lt (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨⟨nuAlt_mem, nuHalf_mem_unitSourceInstances.2.1, hlt⟩, fun j hj ↦ ?_, ?_, ?_, h1⟩
  · rw [Bool.eq_true_of_not_eq_false hj, h1]
    exact lt_of_lt_of_eq (by norm_num) mean_lawAlt.symm
  · rw [hc, Set.image_singleton, h1]
    exact isGreatest_singleton
  · exact bernoulli_Ico_pos (by norm_num) (by norm_num)

/-- The learner `constLearner true` never pulls `false`: a nonnegative bound on the number of pulls
of `false` holds with probability `1`. -/
lemma constLearner_tendsto_one {ν' : ℕ → Kernel (Bool × Fin 1) ℝ} [∀ T, IsMarkovKernel (ν' T)]
    {ν : Kernel Bool ℝ} [IsMarkovKernel ν]
    (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun T : ℕ ↦ sourceGame (ν' T) ρ ν (constLearner true) T
      {x | (onlineCount false x.2 : ℝ) ≤ C * Real.log T}) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun T ↦ ?_
  have : IsProbabilityMeasure (sourceGame (ν' T) ρ ν (constLearner true) T) :=
    isProbabilityMeasure_priorGame _ _ _ _
  refine ((measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ).symm
  filter_upwards [ae_onlineCount_constLearner Bool.false_ne_true (ν' T) ν ρ T] with y hy
  simpa [hy] using mul_nonneg hC (Real.log_natCast_nonneg T)

/-- Witness of `HasLargeSourceBound`: a learner that never pulls the arm. -/
lemma constLearner_hasLargeSourceBound {ν' : Kernel (Bool × Fin 1) ℝ} [IsMarkovKernel ν']
    (ν : Kernel Bool ℝ) (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ) (m : ℝ) {b : ℝ}
    (hb : b ≤ 1) : HasLargeSourceBound ν' ρ ν (constLearner true) false m b := by
  intro νt hνt _ _ _ ε hε
  have := hνt.1
  exact constLearner_tendsto_one (ν' := fun _ ↦ ν') ρ
    (add_nonneg (div_nonneg (sub_nonneg.2 hb) ENNReal.toReal_nonneg) hε.le)

/-- Witness of `HasLogSourceBound`: a learner that never pulls the arm. -/
lemma constLearner_hasLogSourceBound (ν' : Kernel (Bool × Fin 1) ℝ) (ν : Kernel Bool ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ) (m : ℝ) {c : Fin 1 → ℝ} (hc : 0 ≤ c) :
    HasLogSourceBound (fun _ _ ↦ 0) ν' ρ ν (constLearner true) false m c := by
  intro νt hνt νt' hνt' _ _ _ _ _ ε hε
  have := hνt.1
  have := hνt'.1
  refine constLearner_tendsto_one (ν' := fun _ ↦ νt') ρ (add_nonneg ?_ hε.le)
  have h0 : 0 ≤ bestMean νt := (BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws
    ⟨inferInstance, hνt.2 false⟩).1.trans (le_ciSup (f := fun k ↦ (νt k)[id])
      (Set.finite_range _).bddAbove false)
  refine le_trans ?_ (le_robustConstant (isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩)
    (P008.bestMean_le_one hνt) false hc (s := 0) ⟨le_rfl, fun _ ↦ h0⟩)
  have h1 : ∀ i, dInf unitLaws (νt' (false, i)) 0 = 0 := fun i ↦
    dInf_unitLaws_zero ⟨inferInstance, hνt'.2 (false, i)⟩
  simp [h1]

/-- The hypotheses common to `exponent_lower` and `exponent_exact`: all those of thm:exponent before
its items. -/
abbrev LargeHypotheses {M : ℕ} (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m b : ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ) (g : ℕ → ℝ) : Prop :=
  2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
    (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) ∧
    IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m ∧ 0 < ν k (Set.Ico 0 m) ∧
    (b = β k fun i ↦ max (m - (ν' (k, i))[id]) 0) ∧
    (∀ i, NoJumpAt (β k) i (max (m - (ν' (k, i))[id]) 0)) ∧ (∀ T, Measurable (ρ T)) ∧
    Tendsto g atTop atTop ∧ ∀ i T, ∀ᵐ ω ∂(sourceMeasure ν'), g T * Real.log T ≤ ρ T ω (k, i)

/-- The sizes `⌈(log T)²⌉`, at least `g(T) log T` with `g = log`. -/
noncomputable abbrev squareSizes : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ :=
  fun T ↦ constSize fun _ ↦ ⌈Real.log T ^ 2⌉₊

/-- The profile `0` and the sizes `⌈(log T)²⌉` satisfy `LargeHypotheses` at the instance
`(nuAlt, nuHalfSource)`. -/
lemma largeHypotheses_nuAlt : LargeHypotheses (fun _ (_ : Fin 1 → ℝ) ↦ 0) nuAlt nuHalfSource false
    (1 / 2) 0 squareSizes fun T ↦ Real.log T := by
  obtain ⟨hI, hk, hm, hlow, _⟩ := nuAlt_hypotheses
  exact ⟨P002.card_bool, le_rfl, isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩, hI, hk, hm, hlow,
    rfl, fun i ↦ noJumpAt_of_continuousOn continuousOn_const i _,
    fun _ ↦ (isSizeRule_constSize _).measurable,
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop,
    fun _ T ↦ ae_of_all _ fun _ ↦ (sq (Real.log T)).symm.trans_le (Nat.le_ceil _)⟩

/-- Hypotheses of `exponent_lower` (thm:exponent (i)): the profile `0`, sizes `⌈(log T)²⌉`, and a
learner that never pulls the best arm. -/
lemma exponent_lower_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m b : ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ) (g : ℕ → ℝ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool), LargeHypotheses β ν ν' k m b ρ g ∧
      HasLargeSourceBound ν' ρ ν π k m b :=
  have := nuHalf_mem_unitSourceInstances.2.1.1
  ⟨1, _, nuAlt, nuHalfSource, false, _, 0, _, _, _, largeHypotheses_nuAlt,
    constLearner_hasLargeSourceBound _ _ _ zero_le_one⟩

/-- Hypotheses of `exponent_exact` (thm:exponent (ii)): those of `exponent_lower`, with
Robust-Transfer. -/
lemma exponent_exact_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m b : ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ) (g : ℕ → ℝ) (j : Bool)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool), LargeHypotheses β ν ν' k m b ρ g ∧
      j ≠ k ∧ (ν j)[id] = m ∧ β j (meanDrift ν ν' j) < 1 ∧ IsRobustTransfer β π :=
  let ⟨π, hπ⟩ := exists_isRobustTransfer largeHypotheses_nuAlt.2.2.1
  ⟨1, _, nuAlt, nuHalfSource, false, _, 0, _, _, true, π, largeHypotheses_nuAlt,
    Bool.false_ne_true.symm, nuAlt_hypotheses.2.2.2.2, one_pos, hπ⟩

/-- Hypotheses of `low_start` (lem:low): the law `Ber(1/2)`, `x = 1/4` and `ρ = θ = 1/2`. -/
lemma low_start_satisfiable : ∃ (P₁ : Measure ℝ) (x ρ θ : ℝ) (μ : Measure (ℕ → ℝ))
    (X : ℕ → (ℕ → ℝ) → ℝ), P₁ ∈ unitLaws ∧ x ∈ Set.Ioo 0 P₁[id] ∧ 0 < P₁ (Set.Ico 0 x) ∧ 0 < ρ ∧
      θ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ P ∈ unitLaws, P[id] < x →
        ENNReal.ofReal ρ * dInf unitLaws P x ≤ ENNReal.ofReal (1 - θ) * klDiv P P₁) ∧
      IsProbabilityMeasure μ ∧ (∀ n, HasLaw (X n) P₁ μ) ∧ iIndepFun X μ := by
  have hP : (P013.lawHalf : Measure ℝ) ∈ unitLaws := BatchedBandits.bernoulliMeasure_mem_unitLaws _
  have hx : (1 / 4 : ℝ) < (P013.lawHalf : Measure ℝ)[id] :=
    lt_of_lt_of_eq (by norm_num) P013.mean_lawHalf.symm
  refine ⟨P013.lawHalf, 1 / 4, 1 / 2, 1 / 2, _, _, hP, ⟨by norm_num, hx⟩,
    bernoulli_Ico_pos (by norm_num) (by norm_num), by norm_num, by norm_num,
    fun P _ _ ↦ ?_, inferInstance, (P000.iid_coord _).2, (P000.iid_coord _).1⟩
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  gcongr
  exact dInf_le hP hx

/-- Hypotheses of `bernoulli_ratio` (cor:sharp (i)): `p = 1/2` and `m = 1/4`. -/
lemma bernoulli_ratio_satisfiable : ∃ (p : unitInterval) (m : ℝ), 0 < m ∧ m < p ∧ (p : ℝ) < 1 :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, 1 / 4, by norm_num, by norm_num, by norm_num⟩

/-- Hypotheses of `profile_sharp` (cor:sharp (ii)): the profile `0`. Those on the sizes and the
learner, in its conclusion, hold together at every instance. -/
lemma profile_sharp_satisfiable : ∃ (k j : Bool) (β : Bool → (Fin 1 → ℝ) → ℝ) (x η : ℝ),
    Fintype.card Bool = 2 ∧ j ≠ k ∧ IsRobustnessProfile β ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      (ContinuousWithinAt (β k) (Set.Icc 0 1) fun _ ↦ x) ∧ 0 < η ∧
      ∀ (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin 1) ℝ),
        (ν, ν') ∈ unitSourceInstances Bool (Fin 1) →
        ∃ (ρ : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ)
          (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin 1)) Bool), (∀ T, Measurable (ρ T)) ∧
          (∀ T : ℕ, ∀ᵐ ω ∂(sourceMeasure ν'), Real.log T ^ 2 ≤ ρ T ω (k, 0)) ∧
          HasLargeSourceBound ν' ρ ν π k (ν j)[id]
            (β k fun i ↦ max ((ν j)[id] - (ν' (k, i))[id]) 0) := by
  refine ⟨false, true, fun _ _ ↦ 0, 1 / 2, 1, Fintype.card_bool, Bool.false_ne_true.symm,
    isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩, by norm_num, continuousWithinAt_const,
    one_pos, fun ν ν' hI ↦ ?_⟩
  have := hI.2.1.1
  exact ⟨squareSizes, constLearner true, fun _ ↦ (isSizeRule_constSize _).measurable,
    fun T ↦ ae_of_all _ fun _ ↦ Nat.le_ceil _, constLearner_hasLargeSourceBound _ _ _ zero_le_one⟩

/-! ### Theorem `thm:logsize` and Lemma `lem:sanov` -/

/-- The sizes `⌊c log T⌋` with `c = 1`. -/
noncomputable abbrev logSizes : ℕ → SourceSpace (Bool × Fin 1) → Bool × Fin 1 → ℕ :=
  fun T ↦ constSize fun _ ↦ ⌊1 * Real.log T⌋₊

/-- The hypotheses common to the four items of thm:logsize. -/
abbrev LogHypotheses {M : ℕ} (β : Bool → (Fin M → ℝ) → ℝ) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m : ℝ) (j : Bool) (c : Fin M → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ) : Prop :=
  2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧ IsRobustnessProfile β ∧
    (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) ∧
    IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m ∧ 0 < ν k (Set.Ico 0 m) ∧ j ≠ k ∧ (ν j)[id] = m ∧
    β j (meanDrift ν ν' j) < 1 ∧ (∀ i, 0 < c i) ∧ IsSourceStrategy ρ ∧
    ∀ T ω i, ρ T ω (k, i) = ⌊c i * Real.log T⌋₊

/-- The profile `0` and the sizes `⌊log T⌋` satisfy `LogHypotheses` at `(nuAlt, nuHalfSource)`. -/
lemma logHypotheses_nuAlt : LogHypotheses (fun _ (_ : Fin 1 → ℝ) ↦ 0) nuAlt nuHalfSource false
    (1 / 2) true (fun _ ↦ 1) logSizes :=
  let ⟨hI, hk, hm, hlow, h1⟩ := nuAlt_hypotheses
  ⟨P002.card_bool, le_rfl, isRobustnessProfile_const ⟨le_rfl, zero_le_one⟩, hI, hk, hm, hlow,
    Bool.false_ne_true.symm, h1, one_pos, fun _ ↦ one_pos, fun _ ↦ isSizeRule_constSize _,
    fun _ _ _ ↦ rfl⟩

/-- Hypotheses of `log_sources_exponent` (thm:logsize (i)). -/
lemma log_sources_exponent_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m : ℝ) (j : Bool)
    (c : Fin M → ℝ) (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool), LogHypotheses β ν ν' k m j c ρ ∧
      IsRobustTransfer β π :=
  let ⟨π, hπ⟩ := exists_isRobustTransfer logHypotheses_nuAlt.2.2.1
  ⟨1, _, nuAlt, nuHalfSource, false, _, true, _, _, π, logHypotheses_nuAlt, hπ⟩

/-- Hypotheses of `horizon_exponent` (thm:logsize (ii), the exponent). -/
lemma horizon_exponent_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m : ℝ) (j : Bool)
    (c : Fin M → ℝ) (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool),
      LogHypotheses β ν ν' k m j c ρ ∧ IsRobustTransferT β π :=
  let ⟨π, hπ⟩ := exists_isRobustTransferT logHypotheses_nuAlt.2.2.1
  ⟨1, _, nuAlt, nuHalfSource, false, _, true, _, _, π, logHypotheses_nuAlt, hπ⟩

/-- Hypotheses of `log_sources_lower` (thm:logsize (iii)): a learner that never pulls `false`. -/
lemma log_sources_lower_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m : ℝ) (j : Bool)
    (c : Fin M → ℝ) (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool),
      LogHypotheses β ν ν' k m j c ρ ∧ HasLogSourceBound β ν' ρ ν π k m c :=
  ⟨1, _, nuAlt, nuHalfSource, false, _, true, _, _, _, logHypotheses_nuAlt,
    constLearner_hasLogSourceBound _ _ _ _ zero_le_one⟩

/-- Hypotheses of `log_sources_lower_anytime` (thm:logsize (iv)): the learner of
`log_sources_lower_satisfiable`, which is the same for all the horizons. -/
lemma log_sources_lower_anytime_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ν : Kernel Bool ℝ) (ν' : Kernel (Bool × Fin M) ℝ) (k : Bool) (m : ℝ) (j : Bool)
    (c : Fin M → ℝ) (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : PriorDataAlgorithm (Source (Bool × Fin M)) Bool), LogHypotheses β ν ν' k m j c ρ ∧
      ∀ cb : Fin M → ℝ, (∀ i, 0 < cb i) →
        ∀ ρ' : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ, IsSourceStrategy ρ' →
        ∀ n : ℕ → Fin M → ℕ, (∀ T ω i, ρ' T ω (k, i) = n T i) →
          (∀ i, Tendsto (fun T : ℕ ↦ (n T i : ℝ) / Real.log T) atTop (𝓝 (cb i))) →
          HasLogSourceBound β ν' ρ' ν (fun _ ↦ π) k m cb :=
  ⟨1, _, nuAlt, nuHalfSource, false, _, true, _, _, constLearner true 0, logHypotheses_nuAlt,
    fun _ hcb ρ' _ _ _ _ ↦ constLearner_hasLogSourceBound _ _ ρ' _ fun i ↦ (hcb i).le⟩

/-- Hypotheses of `horizon_conclusions` (thm:logsize (ii), the conclusions of thm:main), those of
its claims included. -/
lemma horizon_conclusions_satisfiable : ∃ (M : ℕ) (β : Bool → (Fin M → ℝ) → ℝ)
    (ρ : ℕ → SourceSpace (Bool × Fin M) → Bool × Fin M → ℕ)
    (π : ℕ → PriorDataAlgorithm (Source (Bool × Fin M)) Bool) (ν : Kernel Bool ℝ)
    (ν' : Kernel (Bool × Fin M) ℝ) (j a : Bool), 2 ≤ Fintype.card Bool ∧ 1 ≤ M ∧
      IsRobustnessProfile β ∧ (∀ T, Measurable (ρ T)) ∧ IsRobustTransferT β π ∧
      (ν, ν') ∈ unitSourceInstances Bool (Fin M) ∧ (ν j)[id] = bestMean ν ∧
      β j (meanDrift ν ν' j) < 1 ∧ (ν a)[id] < bestMean ν ∧ IsTightOrNoJump β ν ν' ρ a ∧
      β j (meanDrift ν ν' j) = 0 ∧ IsSourceStrategy ρ :=
  let ⟨β, ρ, _, _, ν, ν', a, j, hK, hβ, hρ, _, _, hI, ha, hr, hj, h0⟩ := main_hypotheses
  let ⟨π, hπ⟩ := exists_isRobustTransferT hβ
  ⟨1, β, ρ, π, ν, ν', j, a, hK, le_rfl, hβ, fun T ↦ (hρ T).measurable, hπ, hI, hj,
    h0.trans_lt one_pos, ha, hr, h0, hρ⟩

/-- Hypotheses of `empirical_functional` (lem:sanov): one source of law `Ber(1/2)`, `c = 1`, the
functional `F = 1` and `A = 1/2`. -/
lemma empirical_functional_satisfiable : ∃ (M : ℕ) (c : Fin M → ℝ) (Q : Fin M → Measure ℝ)
    (μ : Measure (ℕ → ℝ)) (X : Fin M → ℕ → (ℕ → ℝ) → ℝ)
    (Qhat : ℕ → (ℕ → ℝ) → Fin M → ProbabilityMeasure ℝ)
    (F : (Fin M → ProbabilityMeasure ℝ) → ℝ) (A : ℝ), 1 ≤ M ∧ (∀ i, 0 < c i) ∧
      (∀ i, Q i ∈ unitLaws) ∧ IsProbabilityMeasure μ ∧ (∀ i l, HasLaw (X i l) (Q i) μ) ∧
      iIndepFun (fun p : Fin M × ℕ ↦ X p.1 p.2) μ ∧
      (∀ᶠ T : ℕ in atTop, ∀ ω i, (Qhat T ω i : Measure ℝ) =
        (⌊c i * Real.log T⌋₊ : ℝ≥0∞)⁻¹ •
          ∑ l ∈ Finset.range ⌊c i * Real.log T⌋₊, Measure.dirac (X i l ω)) ∧
      (∀ P ∈ Set.univ.pi fun _ ↦ LMLExplore.Identification.unitIntervalLaws, 0 ≤ F P) ∧
      LowerSemicontinuousOn F (Set.univ.pi fun _ ↦ LMLExplore.Identification.unitIntervalLaws) ∧
      ENNReal.ofReal A <
        ⨅ P ∈ Set.univ.pi fun _ : Fin M ↦ LMLExplore.Identification.unitIntervalLaws,
          ENNReal.ofReal (F P) + ∑ i, ENNReal.ofReal (c i) * klDiv (P i : Measure ℝ) (Q i) := by
  classical
  let E : ℕ → (ℕ → ℝ) → Measure ℝ := fun T ω ↦ (⌊1 * Real.log T⌋₊ : ℝ≥0∞)⁻¹ •
    ∑ l ∈ Finset.range ⌊1 * Real.log T⌋₊, Measure.dirac (ω l)
  refine ⟨1, fun _ ↦ 1, fun _ ↦ P013.lawHalf, _, fun _ l ω ↦ ω l,
    fun T ω _ ↦ if h : IsProbabilityMeasure (E T ω) then ⟨E T ω, h⟩ else P013.lawHalf, fun _ ↦ 1,
    1 / 2, le_rfl, fun _ ↦ one_pos, fun _ ↦ BatchedBandits.bernoulliMeasure_mem_unitLaws _,
    inferInstance, fun _ ↦ (P000.iid_coord _).2,
    (P000.iid_coord _).1.precomp (g := Prod.snd) fun p q h ↦ Prod.ext (Subsingleton.elim _ _) h,
    ?_, fun _ _ ↦ zero_le_one, lowerSemicontinuousOn_const, ?_⟩
  · filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (1 : ℝ)] with T hT ω i
    have hn : ⌊1 * Real.log T⌋₊ ≠ 0 := (Nat.floor_pos.2 (by simpa using hT)).ne'
    have h : IsProbabilityMeasure (E T ω) := ⟨by
      simpa [E] using ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top _)⟩
    exact congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) (dite_eq_left h)
  · exact ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)).trans_le
      (le_iInf₂ fun _ _ ↦ le_self_add)

end Incognita.P021
