/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.Witnesses
public import Incognita.TransferBandits.RobustTransfer

/-! # P021: witnesses

The hypotheses of [INC-P021, Theorem `thm:main`] hold together, on one instance: two arms of laws
`δ_0` and `Ber(1/2)`, one source with the same laws, and the profile `0`, the most demanding. The
source-ignoring KL-UCB of [INC-P016] is robust for every profile and every source strategy
(`klucbLearner_isRobustUnder`), and Robust-Transfer exists for every profile
(`exists_isRobustTransfer`).

For each frozen statement `Incognita.Statements.P021.<name>`, the lemma `<name>_satisfiable` gives
an explicit instance that satisfies all its hypotheses at once (AGENTS.md §6.4): that of
`main_hypotheses` for the parts of thm:main, the profile `β_k(z) = z`, which is continuous, for
lem:constant, a step at the drift `0` for cor:levels, and two sources for cor:count.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.P016 Incognita.TransferBandits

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

end Incognita.P021
