/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TruncatedArray
public import Incognita.BatchedBandits.UnliftBox
public import Incognita.P019.DuelErrors
public import Incognita.P019.PairBoxRate

/-! # P019, `lem:unlift`: from batched to sequential

The box `ϖ_π` of a learner `π` batched on a grid with limit `x > 1` is logarithmic, and its rate is
at most `1/x` times the one of `π` [INC-P019, Lemma `lem:unlift`].

* `iIndepFun_verdict`: the verdicts of a level are i.i.d., with the law of the verdict computed on
  the actions of the batch `ℓ + 2` in a run of `π`.
* `measureReal_verdict_eq_le`: a verdict is wrong with probability at most `4 c b e^{-b}`.
* `measureReal_chainRead_ge_le`: the number of samples that the trials read.
* `unlift_play_cases`: the arm pulled in a phase is read by the trials, or it is the leader.
* `exists_unlift_count_le`: in a phase of level `j`, the count of the worse arm is at most `c' j`,
  except on events whose total cost tends to `0` (`eventually_unlift_exponents`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.BatchedBandits.UnliftBox

open Finset (range Ico card_filter card_filter_add_card_filter_not card_le_card card_range
  filter_congr filter_subset_filter mem_Ico mem_range sum_congr)

open LMLExplore.Bandits (sub_le_gap)

open scoped ENNReal Topology Finset

namespace Incognita.P019

variable {g : Grid 2} {π : Algorithm Unit (Fin 2) ℝ} {ℓ₀ : ℕ}

/-! ### The law of the verdicts -/

/-- [INC-P019, proof of Lemma `lem:unlift`, Step 1] The verdicts of the trials of a level are
independent, with the law of the verdict given by the actions of the batch `ℓ + 2` in a run of `π`
on the two arms. -/
lemma iIndepFun_verdict (hπ : IsBatched π g) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ℓ j : ℕ) :
    iIndepFun (fun κ (p : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) ↦
        verdict g π ℓ (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) κ)
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))) ∧
    ∀ κ, IdentDistrib (fun p : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) ↦
        verdict g π ℓ (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) κ)
      (fun ω ↦ if (#{s ∈ Ico (g.t (ℓ + 1)) (g.t (ℓ + 2)) | IT.action s ω = 0} : ℝ) ≤
        ((g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) / 2 then 1 else 0)
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q)))
      (trajMeasure π (Environment.bandit (pairBandit P Q))) := by
  set T := g.t (ℓ + 1)
  set T' := g.t (ℓ + 2)
  set Λ := arrayLaw (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (pairBandit P Q) with hΛ
  let φ : (Fin T' → Fin 2) → ℕ := fun a ↦
    if (#{s ∈ Ico T T' | (if h : s < T' then a ⟨s, h⟩ else 1) = 0} : ℝ) ≤ ((T' : ℝ) - T) / 2
      then 1 else 0
  have hφ (f : ℕ → Fin 2) : φ (fun i ↦ f i) =
      if (#{s ∈ Ico T T' | f s = 0} : ℝ) ≤ ((T' : ℝ) - T) / 2 then 1 else 0 := by
    have h1 : {s ∈ Ico T T' | (if h : s < T' then f s else 1) = 0} = {s ∈ Ico T T' | f s = 0} :=
      filter_congr fun s hs ↦ by simp [(mem_Ico.1 hs).2]
    simp only [φ, h1]
  let r : ℕ → (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ℕ × ℕ := fun n ω ↦
    chainRead π T ω.1 (ω.2 · 0) (ω.2 · 1) n
  have hVm (κ) : Measurable fun ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) ↦
      verdict g π ℓ ω.1 (ω.2 · 0) (ω.2 · 1) κ :=
    measurable_verdict g π ℓ (fun κ ↦ by fun_prop) (by fun_prop) (by fun_prop) κ
  -- a trial is a round on a table: its verdict is a function of its seed and of what it reads
  obtain ⟨σ, hσm, hσ, hσ0, hsh⟩ := exists_duelShape π T
  have hσ1 (ω) : σ ω = (1, ![(r 1 ω).1, (r 1 ω).2]) := by
    have h := (hsh ω 1).1
    rwa [restartShape_succ, restartShape_zero, zero_add, restartPoint_zero] at h
  let Y : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ArrayModel.ProbSpace (Fin 2) ℝ :=
    fun ω ↦ (ω.1 0, fun i b ↦ if i < (σ ω).2 b then ω.2 i b else 0)
  let V : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ℕ := fun ω ↦
    φ fun i ↦ ArrayModel.action π i (Y ω)
  have hVκ (κ) (ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ)) :
      verdict g π ℓ ω.1 (ω.2 · 0) (ω.2 · 1) κ = V (restartPoint σ κ ω) := by
    have h1 := (hsh ω (κ + 1)).1
    rw [restartShape_succ, (hsh ω κ).1] at h1
    have e0 : (r κ ω).1 + (σ (restartPoint σ κ ω)).2 0 = (r (κ + 1) ω).1 :=
      congrFun (congrArg Prod.snd h1) 0
    have e1 : (r κ ω).2 + (σ (restartPoint σ κ ω)).2 1 = (r (κ + 1) ω).2 :=
      congrFun (congrArg Prod.snd h1) 1
    have h2 : (ω.1 κ, duelArray ((Set.Iio (r (κ + 1) ω).1).indicator (ω.2 · 0))
        ((Set.Iio (r (κ + 1) ω).2).indicator (ω.2 · 1)) (r κ ω)) = Y (restartPoint σ κ ω) := by
      simp only [Y, ← e0, ← e1]
      generalize (σ (restartPoint σ κ ω)).2 = q
      rw [restartPoint_def, (hsh ω κ).1]
      refine Prod.ext (by rw [shiftArray_fst_apply, zero_add]) (funext fun i ↦ funext fun b ↦ ?_)
      fin_cases b <;> simp [r, duelArray, Set.indicator_apply, shiftArray_snd_apply, add_comm]
    simp only [V, ← h2]
    exact (hφ fun s ↦ ArrayModel.action π s _).symm
  have hVσ : DependsOnBelow σ V := dependsOnBelow_iff.2 fun ω ω' h ↦ by
    have h1 := hσ.eq_of_agreeBelow h
    obtain ⟨h2, h3⟩ := agreeBelow_iff.1 h
    have h4 : Y ω' = Y ω := by
      refine Prod.ext (h2 0 (by simp [hσ1])).symm (funext fun i ↦ funext fun b ↦ ?_)
      simp only [Y, h1]
      exact ite_congr rfl (fun h ↦ (h3 b i h).symm) fun _ ↦ rfl
    simp only [V, h4]
  have hVm0 : Measurable V := by simpa only [hVκ, restartPoint_zero] using hVm 0
  -- the law of the verdict of the first trial
  have hp : MeasurePreserving (fun ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) ↦ (ω.1 0, ω.2)) Λ
      (ArrayModel.arrayMeasure (pairBandit P Q)) := by
    rw [hΛ, arrayLaw_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
      (volume : Measure unitInterval)) 0).prod (MeasurePreserving.id _)
  have h1 := (identDistrib_action_truncate π (pairBandit P Q) (r := T) (M := T')
    (fun n hn ↦ hπ.seesRewardsUpTo_of_lt hn) 0 rfl).comp (Measurable.of_discrete (f := φ))
  have hlaw : HasLaw V ((trajMeasure π (Environment.bandit (pairBandit P Q))).map
      (φ ∘ fun ω (i : Fin T') ↦ IT.action i ω)) Λ := by
    convert HasLaw.comp ⟨h1.aemeasurable_fst, h1.map_eq⟩ hp.hasLaw using 1
    refine funext fun ω ↦ ?_
    have h2 (b : Fin 2) : (σ ω).2 b = pullCount (ArrayModel.action π) b T (ω.1 0, ω.2) := by
      have h3 : (r 1 ω).1 + (r 1 ω).2 = 1 * T := chainRead_fst_add_snd ..
      have h4 := sum_pullCount (A := ArrayModel.action π) (t := T) (ω := (ω.1 0, ω.2))
      have h5 : (σ ω).2 0 = (r 1 ω).1 ∧ (σ ω).2 1 = (r 1 ω).2 := by simp [hσ1]
      rw [Fin.sum_univ_two, ← hσ0] at h4
      fin_cases b
      exacts [hσ0 ω, by dsimp only [Fin.mk_one]; omega]
    simp only [V, Y, h2, Function.comp_def]
  -- from the table to the seeds and the stacks
  let Φ : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) :=
    Prod.map (fun u κ ↦ u (j, 0, 1, κ)) id
  have hΦ : MeasurePreserving Φ
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))) Λ := by
    rw [hΛ, arrayLaw_def]
    exact MeasurePreserving.prod ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (f := fun κ : ℕ ↦ (j, (0 : Fin 2), (1 : Fin 2), κ)) fun a b h ↦ by simpa using h⟩
        (MeasurePreserving.id _)
  refine ⟨?_, fun κ ↦ ?_⟩
  · have hind := iIndepFun_comp_restartPoint (Measure.infinitePi fun _ : ℕ ↦ volume)
      (pairBandit P Q) hσm hσ hVm0 hVσ
    simp only [← hVκ] at hind
    rw [← hΛ, ← hΦ.map_eq] at hind
    exact (iIndepFun_map_iff hΦ.measurable.aemeasurable fun κ ↦ (hVm κ).aemeasurable).1 hind
  · have h2 := ((hlaw.comp ⟨(measurable_restartPoint hσm κ).aemeasurable,
      map_restartPoint _ _ hσm hσ κ⟩).comp hΦ.hasLaw).identDistrib ⟨h1.aemeasurable_snd, rfl⟩
    have h3 (ω : ℕ → Round Unit (Fin 2) ℝ) := hφ fun s ↦ IT.action s ω
    simp only [Function.comp_def, ← hVκ, h3] at h2
    exact h2

/-- [INC-P019, proof of Lemma `lem:unlift`, Step 1] Let the worse arm `a` have at most `c b` pulls
in expectation in a run of `π` up to `t_{ℓ+2}`, with `b = log t_{ℓ+2}`. The verdict of a trial is
wrong, that is, designates the other arm as worse, with probability at most `4 c b e^{-b}`. -/
lemma measureReal_verdict_eq_le (hπ : IsBatched π g) (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (a : Fin 2) {ℓ : ℕ}
    (hbatch : (g.t (ℓ + 2) : ℝ) / 2 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) {c : ℝ}
    (hc : ∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit (pairBandit P Q))) ≤ c * g.logEnd (ℓ + 2)) (j κ : ℕ) :
    ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))).real {p |
      verdict g π ℓ (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) κ = (a : ℕ)} ≤
        4 * c * g.logEnd (ℓ + 2) * Real.exp (-g.logEnd (ℓ + 2)) := by
  set ρ := trajMeasure π (Environment.bandit (pairBandit P Q))
  set T := g.t (ℓ + 1)
  set T' := g.t (ℓ + 2) with hT'
  have hT0 : (0 : ℝ) < T' := g.t_pos (by omega)
  have hTT : T ≤ T' := g.strictMono.monotone (by omega)
  -- a wrong verdict needs many pulls of `a`
  have hsub : {ω : ℕ → Round Unit (Fin 2) ℝ |
      (if (#{s ∈ Ico T T' | IT.action s ω = 0} : ℝ) ≤ ((T' : ℝ) - T) / 2 then 1 else 0) =
        (a : ℕ)} ⊆ {ω | (T' : ℝ) / 4 ≤ pullCount IT.action a T' ω} := by
    intro ω hω
    have h2 : ((T' : ℝ) - T) / 2 ≤ #{s ∈ Ico T T' | IT.action s ω = a} := by
      have h3 := card_filter_add_card_filter_not (s := Ico T T') fun s ↦ IT.action s ω = 0
      simp only [show ∀ s, ¬ IT.action s ω = 0 ↔ IT.action s ω = 1 by omega, Nat.card_Ico] at h3
      have h5 := congrArg (Nat.cast (R := ℝ)) h3
      rw [Nat.cast_add, Nat.cast_sub hTT] at h5
      rw [Set.mem_ofPred_eq] at hω
      fin_cases a
      · split_ifs at hω with h6
        exact (not_le.1 h6).le
      · split_ifs at hω with h6
        change _ ≤ (#{s ∈ Ico T T' | IT.action s ω = 1} : ℝ)
        linarith
    have h3 : (#{s ∈ Ico T T' | IT.action s ω = a} : ℝ) ≤ pullCount IT.action a T' ω :=
      Nat.cast_le.2 (card_le_card (filter_subset_filter _ fun s hs ↦ mem_range.2 (mem_Ico.1 hs).2))
    rw [Set.mem_ofPred_eq]
    linarith
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := ρ) (ae_of_all _ fun ω ↦ Nat.cast_nonneg
    (pullCount IT.action a T' ω)) (integrable_pullCount IT.measurable_action a T') (T' / 4 : ℝ)
  have h2 := ((iIndepFun_verdict hπ P Q ℓ j).2 κ).measure_mem_eq (measurableSet_singleton (a : ℕ))
  refine (congrArg ENNReal.toReal h2).trans_le ((measureReal_mono hsub).trans ?_)
  rw [Real.exp_neg, g.exp_logEnd (by omega), ← hT', ← div_eq_mul_inv, le_div_iff₀ hT0]
  linarith [h1.trans hc]

/-! ### The samples read by the trials -/

/-- [INC-P019, proof of Lemma `lem:unlift`, Step 3] The first `n` trials read at least `n (ξ + 1)`
samples of the arm `a` with probability at most `exp(-2 n / T²)`, `ξ` being the expected number of
pulls of `a` in a run of `T` rounds. -/
lemma measureReal_chainRead_ge_le (π : Algorithm Unit (Fin 2) ℝ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : Fin 2) {T n : ℕ} (hT : 0 < T)
    (hn : 0 < n) (j : ℕ) :
    ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))).real {p |
      n * (∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure π (Environment.bandit (pairBandit P Q))) + 1) ≤
      (![(chainRead π T (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) n).1,
        (chainRead π T (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) n).2] a : ℕ)} ≤
      Real.exp (-2 * n / (T : ℝ) ^ 2) := by
  set ρ := trajMeasure π (Environment.bandit (pairBandit P Q))
  let C (p : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) : ℕ × ℕ :=
    chainRead π T (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) n
  -- the trials are duels of `π`, for the parameter `β₀` that gives the length `T`
  let β₀ : ℝ := Real.log T - Real.log j / 16
  have hβ : Lift.duelLength β₀ j = T := by
    rw [Lift.duelLength, Lift.beta, sub_add_cancel, Real.exp_log (by exact_mod_cast hT),
      Nat.ceil_natCast]
  obtain ⟨h0, h1⟩ := measureReal_sum_duelPulls_le (box := π) (β₀ := β₀) (ν := pairBandit P Q)
    (zero_ne_one (α := Fin 2)) j hn
  simp only [Lift.expectedCost, Lift.duelPulls, hβ, ← Nat.cast_sum, ← chainRead_fst] at h0 h1
  fin_cases a
  · exact h0
  · refine (measureReal_mono fun p hp ↦ ?_).trans h1
    have h2 : ((C p).1 : ℝ) + (C p).2 = n * T := by
      exact_mod_cast chainRead_fst_add_snd π T (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) n
    have h3 := congrArg ((n : ℝ) * ·)
      (LMLExplore.sum_integral_pullCount (P := ρ) IT.measurable_action T)
    have h4 : n * (∫ ω, (pullCount IT.action 1 T ω : ℝ) ∂ρ + 1) ≤ (C p).2 := hp
    change ((C p).1 : ℝ) ≤ n * (∫ ω, (pullCount IT.action 0 T ω : ℝ) ∂ρ - 1)
    simp only [Fin.sum_univ_two] at h3
    linarith

/-! ### The decisions -/

/-- The verdicts of the first `n` trials depend only on the samples that they read. -/
lemma verdict_congr (ℓ : ℕ) {w : ℕ → ℕ → unitInterval} {x y x' y' : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < (chainRead π (g.t (ℓ + 1)) w x y n).1, x i = x' i)
    (hy : ∀ i < (chainRead π (g.t (ℓ + 1)) w x y n).2, y i = y' i) {κ : ℕ} (hκ : κ < n) :
    verdict g π ℓ w x' y' κ = verdict g π ℓ w x y κ := by
  set T := g.t (ℓ + 1)
  have hread {r : ℕ} (hr : r ≤ n) : chainRead π T w x' y' r = chainRead π T w x y r := by
    have h2 : (chainRead π T w x' y' r).1 = (chainRead π T w x y r).1 := by
      rw [chainRead_fst, chainRead_fst]
      exact sum_congr rfl fun κ hκ ↦ chainCost_congr π T hx hy ((mem_range.1 hκ).trans_le hr)
    have h3 := chainRead_fst_add_snd π T w x y r
    have h4 := chainRead_fst_add_snd π T w x' y' r
    exact Prod.ext h2 (by omega)
  have hmono : chainRead π T w x y (κ + 1) ≤ chainRead π T w x y n :=
    monotone_nat_of_le_succ (f := chainRead π T w x y)
      (fun κ ↦ Prod.le_def.2 ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩) hκ
  have e {z z' : ℕ → ℝ} {k l : ℕ} (hkl : k ≤ l) (h : ∀ i < l, z i = z' i) :
      (Set.Iio k).indicator z' = (Set.Iio k).indicator z :=
    Set.indicator_congr fun i hi ↦ (h i (lt_of_lt_of_le hi hkl)).symm
  simp only [verdict]
  rw [hread hκ, hread hκ.le, e hmono.1 hx, e hmono.2 hy]

/-- **The pulls of a phase** [INC-P019, proof of Lemma `lem:unlift`, Steps 2 and 3]. The observed
stacks `X'` agree with the true ones `X` on the samples already read. An arm `a` pulled in a phase
of level `j` has a count smaller than the number of its samples that the first `m'_j` trials read,
or than the one that `4 m'_j` trials read, and then more than `η'_j m'_j` of the first verdicts
designate the other arm as worse; or `a` is the leader, and then at least `(1 - η'_j) m'_j` of the
first verdicts do, or at least `2 m'_j` of the `4 m'_j` ones. -/
lemma unlift_play_cases {X X' : Fin 2 → ℕ → ℝ} {N : Fin 2 → ℕ}
    (h : ∀ c, ∀ i < N c, X c i = X' c i) {j : ℕ} {u : Lift.Seed (Fin 2)} {a : Fin 2}
    (ha : play g π ℓ₀ j u X' N = a) {C : ℕ → ℕ × ℕ} {V W : ℕ → ℕ}
    (hC : C = chainRead π (trialLength g ℓ₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1))
    (hV : V = verdict g π (rank g ℓ₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1))
    (hW : W = fun n ↦ #{κ ∈ range n | V κ = (a : ℕ)}) :
    N a < ![(C (numTrials g ℓ₀ j)).1, (C (numTrials g ℓ₀ j)).2] a ∨
    (N a < ![(C (4 * numTrials g ℓ₀ j)).1, (C (4 * numTrials g ℓ₀ j)).2] a ∧
      margin g ℓ₀ j * numTrials g ℓ₀ j < W (numTrials g ℓ₀ j)) ∨
    (1 - margin g ℓ₀ j) * numTrials g ℓ₀ j ≤ W (numTrials g ℓ₀ j) ∨
    2 * numTrials g ℓ₀ j ≤ W (4 * numTrials g ℓ₀ j) := by
  set m := numTrials g ℓ₀ j with hm
  have hT : 0 < trialLength g ℓ₀ j := two_pos.trans_le (g.two_le_t (Nat.le_add_left 1 _))
  have hcount {n : ℕ} (h1 : (C n).1 ≤ N 0 ∧ (C n).2 ≤ N 1) :
      (a = 1 → worseTrials g π ℓ₀ j u X' n = W n) ∧
        (a = 0 → worseTrials g π ℓ₀ j u X' n + W n = n) := by
    have h01 (κ : ℕ) : V κ = 0 ∨ V κ = 1 := by
      rw [hV, verdict]
      split_ifs <;> simp
    have h2 : worseTrials g π ℓ₀ j u X' n = #{κ ∈ range n | ¬ V κ = 0} := by
      rw [card_filter]
      refine sum_congr rfl fun κ hκ ↦ ?_
      rw [verdict_congr _ (fun i hi ↦ h 0 i (hi.trans_le (hC ▸ h1.1)))
        (fun i hi ↦ h 1 i (hi.trans_le (hC ▸ h1.2))) (mem_range.1 hκ), ← hV]
      rcases h01 κ with h3 | h3 <;> simp [h3]
    rw [h2, hW]
    refine ⟨fun h3 ↦ congrArg Finset.card (filter_congr fun κ _ ↦ ?_), fun h3 ↦ ?_⟩
    · rcases h01 κ with h4 | h4 <;> simp [h3, h4]
    · rw [h3, add_comm]
      exact (card_filter_add_card_filter_not _).trans (card_range n)
  subst hC
  rcases nextRequest_chainArm π (fun κ ↦ u (j, 0, 1, κ)) hT (h 0) (h 1) _ _ ha with h1 | h1
  · exact .inl h1
  obtain ⟨c1, c0⟩ := hcount ⟨h1.1, h1.2.1⟩
  have h2 := h1.2.2
  have c0' (h3 : a = 0) : (worseTrials g π ℓ₀ j u X' m : ℝ) + W m = m := by exact_mod_cast c0 h3
  split at h2
  next hA =>
    rw [c1 h2] at hA
    exact .inr (.inr (.inl hA))
  next hA =>
  split at h2
  next hB =>
    have := c0' h2
    exact .inr (.inr (.inl (by linarith)))
  next hB =>
  rcases nextRequest_chainArm π (fun κ ↦ u (j, 0, 1, κ)) hT (h 0) (h 1) _ _ h2.symm with h3 | h3
  · refine .inr (.inl ⟨h3, ?_⟩)
    rcases (show a = 0 ∨ a = 1 by omega) with h4 | h4
    · have := c0' h4
      linarith
    · rw [c1 h4] at hB
      linarith
  · obtain ⟨d1, d0⟩ := hcount ⟨h3.1, h3.2.1⟩
    have h4 := h3.2.2
    refine .inr (.inr (.inr ?_))
    change 2 * numTrials g ℓ₀ j ≤ W (4 * numTrials g ℓ₀ j)
    split_ifs at h4 with hC
    · have := d1 h4
      omega
    · have := d0 h4
      omega

/-! ### The levels -/

/-- The rank `ℓ(j)` tends to infinity, and `t_{ℓ(j)+2} ≤ j^{1/16}` for `j` large. -/
lemma tendsto_rank (g : Grid 2) (ℓ₀ : ℕ) : Tendsto (rank g ℓ₀) atTop atTop ∧
    ∀ᶠ j : ℕ in atTop, (g.t (rank g ℓ₀ j + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ) := by
  have key (L : ℕ) : ∀ᶠ j : ℕ in atTop, L ≤ Nat.findGreatest
      (fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) j := by
    filter_upwards [eventually_ge_atTop L, ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 16 by
      norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (g.t (L + 2) : ℝ)] with
        j h h' using Nat.le_findGreatest h h'
  refine ⟨tendsto_atTop.2 fun L ↦ (key L).mono fun j h ↦ h.trans (le_max_right _ _), ?_⟩
  filter_upwards [key (ℓ₀ + 1)] with j hj
  rw [rank, max_eq_right (by omega)]
  exact Nat.findGreatest_of_ne_zero (P := fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) rfl
    (by omega)

/-- [INC-P019, proof of Lemma `lem:unlift`, Step 4] The price of the first `m'_j` trials. -/
lemma eventually_unlift_price {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x)) {c c' : ℝ}
    (hc0 : 0 ≤ c) (hc' : c / x < c') : ∀ᶠ j : ℕ in atTop,
      numTrials g ℓ₀ j * (c * g.logEnd (rank g ℓ₀ j + 1) + 1) ≤ c' * j := by
  obtain ⟨hr, hq⟩ := tendsto_rank g ℓ₀
  let b : ℕ → ℝ := fun j ↦ g.logEnd (rank g ℓ₀ j + 2)
  let ρ : ℕ → ℝ := fun j ↦ c / g.ratio (rank g ℓ₀ j + 2)
  have hb : Tendsto b atTop atTop := g.tendsto_logEnd_atTop.comp ((tendsto_add_atTop_nat 2).comp hr)
  have hρ : Tendsto ρ atTop (𝓝 (c / x)) :=
    tendsto_const_nhds.div (hg.comp ((tendsto_add_atTop_nat 2).comp hr)) (by linarith)
  have hη : Tendsto (fun j ↦ b j ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hb
  have hbj : Tendsto (fun j : ℕ ↦ b j / j) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun j ↦ div_nonneg (g.logEnd_nonneg _) j.cast_nonneg) ?_
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hq, eventually_ge_atTop 1] with j h1 h2
    refine div_le_div_of_nonneg_right (Real.log_le_log (g.t_pos (by omega)) (h1.trans ?_))
      j.cast_nonneg
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast h2) (by norm_num)
  have hlim : Tendsto (fun j : ℕ ↦ (1 + 2 * b j ^ (-(1 / 2 : ℝ))) * (ρ j + (b j)⁻¹) +
      ρ j * (b j / j) + (j : ℝ)⁻¹) atTop (𝓝 (c / x)) := by
    simpa using (((hη.const_mul 2).const_add 1).mul (hρ.add hb.inv_tendsto_atTop)).add
      (hρ.mul hbj) |>.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hlim.eventually_lt_const hc', eventually_ge_atTop 1] with j h1 h2
  have hj : (0 : ℝ) < j := by exact_mod_cast h2
  have hb0 : 0 < b j := g.logEnd_pos (by omega)
  have hx0 : 0 < g.ratio (rank g ℓ₀ j + 2) := zero_lt_one.trans_le (g.one_le_ratio _)
  have h3 : c * g.logEnd (rank g ℓ₀ j + 1) = ρ j * b j := by
    simp only [ρ, b, g.logEnd_succ_eq (show 1 ≤ rank g ℓ₀ j + 1 by omega)]
    field_simp
  have h4 : (numTrials g ℓ₀ j : ℝ) ≤ (1 + 2 * b j ^ (-(1 / 2 : ℝ))) * (j / b j) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two
      (Real.rpow_nonneg hb0.le _))) (div_nonneg hj.le hb0.le))).le
  have hρ0 : 0 ≤ ρ j := div_nonneg hc0 hx0.le
  rw [h3]
  calc _ ≤ ((1 + 2 * b j ^ (-(1 / 2 : ℝ))) * (j / b j) + 1) * (ρ j * b j + 1) := by gcongr
    _ = ((1 + 2 * b j ^ (-(1 / 2 : ℝ))) * (ρ j + (b j)⁻¹) + ρ j * (b j / j) + (j : ℝ)⁻¹) * j := by
        field_simp
        ring
    _ ≤ c' * j := by gcongr

/-- [INC-P019, proof of Lemma `lem:unlift`, Steps 2 and 3] The total cost of the exceptional events
of a phase tends to `0`. -/
lemma eventually_unlift_exponents (g : Grid 2) (ℓ₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, 0 < numTrials g ℓ₀ j ∧
      (Real.exp (-2 * numTrials g ℓ₀ j / (trialLength g ℓ₀ j : ℝ) ^ 2) +
        Real.exp (-(numTrials g ℓ₀ j / (2 * g.logEnd (rank g ℓ₀ j + 2))))) *
          (4 * numTrials g ℓ₀ j * trialLength g ℓ₀ j) +
      (Real.exp (-((1 + margin g ℓ₀ j / 4) * j)) + Real.exp (-(3 * j / 2))) *
        ⌈Real.exp j⌉₊ ≤ ε := by
  obtain ⟨hr, hq⟩ := tendsto_rank g ℓ₀
  filter_upwards [hq, eventually_ge_atTop 1, (g.tendsto_logEnd_atTop.comp
    ((tendsto_add_atTop_nat 2).comp hr)).eventually_ge_atTop 1,
    eventually_sq_mul_exp_neg_rpow_le (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < ε / 36 by positivity)] with j h1 h2 hb1 h3
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast h2
  set q : ℝ := (j : ℝ) ^ (1 / 16 : ℝ)
  have hpow (n : ℕ) : q ^ n = (j : ℝ) ^ (1 / 16 * n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have hq1 : 1 ≤ q := Real.one_le_rpow hj (by norm_num)
  have hq16 : q ^ 16 = j := by rw [hpow]; norm_num
  have hq8 : (j : ℝ) ^ (1 / 2 : ℝ) = q ^ 8 := by rw [hpow]; norm_num
  change 1 ≤ g.logEnd (rank g ℓ₀ j + 2) at hb1
  set b := g.logEnd (rank g ℓ₀ j + 2) with hb
  set m := numTrials g ℓ₀ j with hm
  set T := trialLength g ℓ₀ j with hT
  have hT0 : (0 : ℝ) < T := g.t_pos (by omega)
  have hTq : (T : ℝ) ≤ q := (g.t_le_t (by omega)).trans h1
  have hbq : b ≤ q := (Real.log_le_self (Nat.cast_nonneg _)).trans h1
  have hη0 : b⁻¹ ≤ margin g ℓ₀ j := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hη1 : margin g ℓ₀ j ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
  have hjb : q ^ 15 ≤ j / b := by
    rw [le_div_iff₀ (by linarith), ← hq16, pow_succ q 15]
    gcongr
  have hbi : 0 < b⁻¹ := by positivity
  have hjb0 : j / b ≤ j := div_le_self (by linarith) hb1
  have hm0 : j / b ≤ m :=
    (le_mul_of_one_le_left (by positivity) (by linarith)).trans (Nat.le_ceil _)
  have hm1 : (m : ℝ) ≤ 4 * j := by
    have h4 : (m : ℝ) ≤ (1 + 2 * margin g ℓ₀ j) * (j / b) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by positivity))).le
    nlinarith
  have hq0 : q ^ 8 ≤ q ^ 15 ∧ q ^ 8 ≤ q ^ 16 :=
    ⟨pow_le_pow_right₀ hq1 (by norm_num), pow_le_pow_right₀ hq1 (by norm_num)⟩
  have hq8' : 0 < q ^ 8 := by positivity
  set e := Real.exp (-(1 / 4) * (j : ℝ) ^ (1 / 2 : ℝ)) with he
  have e1 : Real.exp (-2 * m / (T : ℝ) ^ 2) ≤ e := by
    have h5 : q ^ 8 * (T : ℝ) ^ 2 ≤ q ^ 15 :=
      (show _ ≤ q ^ 13 * q ^ 2 by gcongr; norm_num).trans_eq (by ring)
    rw [he, hq8, Real.exp_le_exp, div_le_iff₀ (by positivity)]
    linarith [pow_pos (zero_lt_one.trans_le hq1) 15]
  have e2 : Real.exp (-(m / (2 * b))) ≤ e := by
    have h5 : q ^ 8 * b ≤ q ^ 15 :=
      (show _ ≤ q ^ 14 * q by gcongr; norm_num).trans_eq (by ring)
    rw [he, hq8, Real.exp_le_exp, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith [pow_pos (zero_lt_one.trans_le hq1) 15]
  have hce : (⌈Real.exp j⌉₊ : ℝ) ≤ 2 * Real.exp j := by
    have h4 := (Nat.ceil_lt_add_one (Real.exp_pos j).le).le
    linarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) j)]
  have e3 {s : ℝ} (hs : j + q ^ 8 / 4 ≤ s) : Real.exp (-s) * ⌈Real.exp j⌉₊ ≤ 2 * e := by
    calc _ ≤ Real.exp (-(j + q ^ 8 / 4)) * (2 * Real.exp j) := by gcongr
      _ = 2 * e := by rw [he, hq8, mul_left_comm, ← Real.exp_add]; ring_nf
  have e4 := e3 (s := (1 + margin g ℓ₀ j / 4) * j) (by
    have h5 : b⁻¹ * j ≤ margin g ℓ₀ j * j := by gcongr
    rw [inv_mul_eq_div] at h5
    linarith [hq0.1])
  have e5 := e3 (s := 3 * j / 2) (by linarith [hq0.2])
  have hqj : q ≤ j := Real.rpow_le_self_of_one_le hj (by norm_num)
  have e6 : (Real.exp (-2 * m / (T : ℝ) ^ 2) + Real.exp (-(m / (2 * b)))) * (4 * m * T) ≤
      (e + e) * (4 * (4 * j) * j) := by gcongr; exact_mod_cast hTq.trans hqj
  refine ⟨Nat.cast_pos.1 ((by positivity : (0 : ℝ) < j / b).trans_le hm0), ?_⟩
  have e7 : e ≤ (j : ℝ) ^ 2 * e := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hj)
  rw [add_mul (Real.exp (-((1 + margin g ℓ₀ j / 4) * j)))]
  linarith

/-- **The exceptional events of a phase** [INC-P019, proof of Lemma `lem:unlift`]. In a phase of
level `j`, the count of an arm pulled is at most `m'_j (ξ'_j + 1)`, or at most the number of samples
of `4 m'_j` trials on an event `A`, or it is the leader, on an event `B`. If `a` is the worse arm
and `b_j` is large, the events `A` and `B` have small probabilities. -/
lemma exists_unlift_events (hπ : IsBatched π g) (ℓ₀ : ℕ) (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : Fin 2) (c : ℝ) {ξ : ℕ → ℝ}
    (hξ : ξ = fun t ↦ ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure π (Environment.bandit (pairBandit P Q)))) : ∃ b₀ : ℝ, ∀ j : ℕ,
    ∃ A B : Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)), MeasurableSet A ∧ MeasurableSet B ∧
      (∀ p (X' : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ), (∀ c, ∀ i < N c, p.2 i c = X' c i) →
        play g π ℓ₀ j p.1 X' N = a →
          (N a : ℝ) ≤ numTrials g ℓ₀ j * (ξ (trialLength g ℓ₀ j) + 1) ∨
          p ∈ A ∧ (N a : ℝ) ≤ 4 * numTrials g ℓ₀ j * trialLength g ℓ₀ j ∨ p ∈ B) ∧
      (max b₀ 0 ≤ g.logEnd (rank g ℓ₀ j + 2) → 0 < numTrials g ℓ₀ j →
        (g.t (rank g ℓ₀ j + 2) : ℝ) / 2 ≤ (g.t (rank g ℓ₀ j + 2) : ℝ) - g.t (rank g ℓ₀ j + 1) →
        ξ (g.t (rank g ℓ₀ j + 2)) ≤ c * g.logEnd (rank g ℓ₀ j + 2) →
        ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))).real A ≤
          Real.exp (-2 * numTrials g ℓ₀ j / (trialLength g ℓ₀ j : ℝ) ^ 2) +
            Real.exp (-(numTrials g ℓ₀ j / (2 * g.logEnd (rank g ℓ₀ j + 2)))) ∧
        ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))).real B ≤
          Real.exp (-((1 + margin g ℓ₀ j / 4) * j)) + Real.exp (-(3 * j / 2))) := by
  obtain ⟨b₀, hvotes⟩ := exists_votes_le (le_max_left 1 c)
  refine ⟨b₀, fun j ↦ ?_⟩
  subst hξ
  have hT0 : 0 < trialLength g ℓ₀ j := lt_of_lt_of_le two_pos (g.two_le_t (Nat.le_add_left 1 _))
  let V : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℕ := fun κ p ↦
    verdict g π (rank g ℓ₀ j) (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) κ
  let C : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℕ × ℕ := fun n p ↦
    chainRead π (trialLength g ℓ₀ j) (fun κ ↦ p.1 (j, 0, 1, κ)) (p.2 · 0) (p.2 · 1) n
  let R : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℕ := fun n p ↦ ![(C n p).1, (C n p).2] a
  let W : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℕ := fun n p ↦
    Finset.card {κ ∈ range n | V κ p = (a : ℕ)}
  have hRT (n p) : R n p ≤ n * trialLength g ℓ₀ j := by
    have h : (C n p).1 + (C n p).2 = n * trialLength g ℓ₀ j := chainRead_fst_add_snd ..
    simp only [R]
    fin_cases a
    exacts [(Nat.le_add_right _ _).trans_eq h, (Nat.le_add_left _ _).trans_eq h]
  set m := numTrials g ℓ₀ j
  let μ := (Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))
  let A₁ := {p | m * (∫ ω, (pullCount IT.action a (trialLength g ℓ₀ j) ω : ℝ)
    ∂(trajMeasure π (Environment.bandit (pairBandit P Q))) + 1) ≤ R m p}
  refine ⟨toMeasurable μ (A₁ ∪ {p | margin g ℓ₀ j * m < W m p}),
    toMeasurable μ ({p | (1 - margin g ℓ₀ j) * m ≤ W m p} ∪ {p | 2 * m ≤ W (4 * m) p}),
    measurableSet_toMeasurable _ _, measurableSet_toMeasurable _ _, fun p X' N hX hact ↦ ?_,
    fun hb hm0 hbatch hc ↦ ?_⟩
  · have hle {n : ℕ} (hn : n ≤ 4 * m) (h : N a < R n p) :
        (N a : ℝ) ≤ 4 * m * trialLength g ℓ₀ j := by
      exact_mod_cast h.le.trans ((hRT _ _).trans (Nat.mul_le_mul_right _ hn))
    rcases unlift_play_cases (X := fun a i ↦ p.2 i a) hX hact rfl rfl rfl with
      h3 | ⟨h3, h4⟩ | h3 | h3
    · exact or_iff_not_imp_left.2 fun h4 ↦ .inl ⟨subset_toMeasurable _ _
        (.inl ((not_le.1 h4).le.trans (Nat.cast_le.2 h3.le))), hle (by omega) h3⟩
    · exact .inr (.inl ⟨subset_toMeasurable _ _ (.inr h4), hle le_rfl h3⟩)
    · exact .inr (.inr (subset_toMeasurable _ _ (.inl h3)))
    · exact .inr (.inr (subset_toMeasurable _ _ (.inr h3)))
  have hq (κ : ℕ) := (measureReal_verdict_eq_le hπ P Q a hbatch hc j κ).trans
    (show _ ≤ 4 * max 1 c * g.logEnd (rank g ℓ₀ j + 2) * Real.exp (-g.logEnd (rank g ℓ₀ j + 2)) by
      have := (le_max_right _ _).trans hb
      gcongr
      exact le_max_right _ _)
  obtain ⟨v1, v2, v3⟩ := hvotes _ ((le_max_left _ _).trans hb) j m (Nat.le_ceil _)
    (p := fun κ p ↦ V κ p = (a : ℕ)) (iIndepSet_preimage ((iIndepFun_verdict hπ P Q
      (rank g ℓ₀ j) j).1.precomp Fin.val_injective) (S := fun _ ↦ {(a : ℕ)}) fun _ ↦ .of_discrete)
    fun κ _ ↦ hq κ
  have hull (S) : μ.real (toMeasurable μ S) = μ.real S :=
    congrArg ENNReal.toReal (measure_toMeasurable S)
  exact ⟨(hull _).trans_le ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_chainRead_ge_le π P Q a hT0 hm0 j) v3)),
      (hull _).trans_le ((measureReal_union_le _ _).trans (add_le_add v1 v2))⟩

/-- **The count of the worse arm of `ϖ_π`** [INC-P019, proof of Lemma `lem:unlift`]: if `π` pulls
the arm `a` at most `c log t_ℓ` times in expectation up to `t_ℓ`, for `ℓ` large, then `ϖ_π` pulls it
at most `c' log t + O(1)` times up to `t`, for every `c' > c / x`. -/
lemma exists_unlift_count_le (hπ : IsBatched π g) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x))
    (hbatch : ∀ ℓ, ℓ₀ ≤ ℓ → (g.t (ℓ + 2) : ℝ) / 2 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) (n₀ : ℕ)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (a : Fin 2) {c c' : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ᶠ ℓ in atTop, ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit (pairBandit P Q))) ≤ c * g.logEnd ℓ) (hc' : c / x < c') :
    ∃ C : ℝ, ∀ t : ℕ, ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (unliftBox g π ℓ₀ n₀) (Environment.bandit (pairBandit P Q))) ≤
        c' * Real.log t + C := by
  set μ := (Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between hc'
  have hc₁0 : 0 ≤ c₁ := (div_nonneg hc0 (by linarith)).trans hc₁.le
  have hr := (tendsto_rank g ℓ₀).1
  obtain ⟨b₀, hAB⟩ := exists_unlift_events hπ ℓ₀ P Q a c rfl
  choose A B hA hB hcases hprob using hAB
  let G : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ := fun j p ↦
    (A j).indicator (fun _ ↦ (4 * numTrials g ℓ₀ j * trialLength g ℓ₀ j : ℝ)) p +
      (B j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p
  have hGA (j p) : 0 ≤ (A j).indicator
      (fun _ ↦ (4 * numTrials g ℓ₀ j * trialLength g ℓ₀ j : ℝ)) p :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hGB (j : ℕ) (p) : 0 ≤ (B j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) p
  have hiA (j) := (integrable_const (μ := μ)
    (4 * numTrials g ℓ₀ j * trialLength g ℓ₀ j : ℝ)).indicator (hA j)
  have hiB (j : ℕ) := (integrable_const (μ := μ) (⌈Real.exp j⌉₊ : ℝ)).indicator (hB j)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((eventually_unlift_price (ℓ₀ := ℓ₀) hx hg hc0 hc₁).and
    ((eventually_unlift_exponents g ℓ₀ (sub_pos.2 hc₁')).and
      (((g.tendsto_logEnd_atTop.comp ((tendsto_add_atTop_nat 2).comp hr)).eventually_ge_atTop
        (max b₀ 0)).and ((((tendsto_add_atTop_nat 1).comp hr).eventually hc).and
          (((tendsto_add_atTop_nat 2).comp hr).eventually hc)))))
  have hGε {j : ℕ} (hj : J ≤ j) : ∫ p, G j p ∂μ ≤ c' - c₁ := by
    obtain ⟨-, ⟨hm0, h1⟩, hb, -, h2⟩ := hJ j hj
    obtain ⟨h3, h4⟩ := hprob j hb hm0 (hbatch _ (le_max_left _ _)) h2
    simp only [G]
    rw [integral_add (hiA j) (hiB j), integral_indicator_const _ (hA j),
      integral_indicator_const _ (hB j), smul_eq_mul, smul_eq_mul]
    refine le_trans ?_ h1
    gcongr
  have hmono : Monotone phaseEnd := fun _ _ h ↦ Nat.ceil_mono (Real.exp_le_exp.2 (Nat.cast_le.2 h))
  have hE : Tendsto phaseEnd atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  set k₀ := max n₀ J
  have hmain := integral_pullCount_le_of_phases (Lift.seedLaw (Fin 2))
    (measurable_next g π ℓ₀ n₀) (pairBandit P Q) a hE k₀ (g := fun k ↦ c₁ * (k + 1 : ℕ))
    (fun k l h ↦ by dsimp only; gcongr) (fun k ↦ by positivity) (G := fun k ↦ G (k + 1))
    (fun k ↦ (measurable_const.indicator (hA _)).add (measurable_const.indicator (hB _)))
    (fun k p ↦ add_nonneg (hGA _ p) (hGB _ p)) (fun k ↦ (hiA _).add (hiB _))
    fun k hk n h1 h2 p X' N hX hN hact ↦ by
      rw [next, ite_eq_right (not_lt.2 ((hmono ((le_max_left _ _).trans hk)).trans h1)),
        phaseIndex_eq hmono h1 h2] at hact
      have hN' : (N a : ℝ) ≤ ⌈Real.exp (k + 1 : ℕ)⌉₊ := Nat.cast_le.2 (hN.trans h2.le)
      have hc1 : 0 ≤ c₁ * (k + 1 : ℕ) := by positivity
      have hA' := hGA (k + 1) p
      have hB' := hGB (k + 1) p
      simp only [G]
      rcases hcases _ p X' N hX hact with h3 | ⟨h3, h4⟩ | h3
      · obtain ⟨h5, -, -, h6, -⟩ := hJ (k + 1) (((le_max_right _ _).trans hk).trans k.le_succ)
        have h7 := h3.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h6 1)
          (Nat.cast_nonneg _)).trans h5)
        linarith
      all_goals
        rw [Set.indicator_of_mem h3]
        linarith
  refine ⟨phaseEnd k₀ + 1 + c', fun t ↦ ?_⟩
  have hc0' : 0 ≤ c' := hc₁0.trans hc₁'.le
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using by positivity
  refine (hmain t).trans ?_
  set K := phaseIndex phaseEnd t
  have hK : (K : ℝ) ≤ Real.log t := (Real.le_log_iff_exp_le (by exact_mod_cast ht)).2
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (phaseIndex_spec hE (k := 0)
      (by simpa [phaseEnd] using Nat.succ_le_of_lt ht)).2.1))
  have h1 : ∑ k ∈ Ico k₀ (K + 1), ∫ p, G (k + 1) p ∂μ ≤ (K + 1) * (c' - c₁) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ hGε (((le_max_right _ _).trans
      (mem_Ico.1 hk).1).trans (Nat.le_succ k))).trans ?_
    rw [nsmul_eq_mul, Nat.card_Ico]
    have h2 : ((K + 1 - k₀ : ℕ) : ℝ) ≤ K + 1 := by exact_mod_cast Nat.sub_le _ _
    exact mul_le_mul_of_nonneg_right h2 (sub_pos.2 hc₁').le
  have h2 : c' * K ≤ c' * Real.log t := mul_le_mul_of_nonneg_left hK hc0'
  push_cast
  linarith

/-- [INC-P019, Lemma `lem:unlift`] From batched to sequential. See
`Incognita.Statements.P019.unlift`. The bounds hold for every `ℓ₀` and every `n₀`: in a phase too
short for the trials, a count is still at most the end of the phase, so that the proof does not use
`_hℓ₀`, `_hn₀` and `_hlong`; it does not use that `F` is a class. -/
@[nolint unusedArguments]
theorem unlift {F : Set (Measure ℝ)} (_hF : IsLawClass F) {g : Grid 2}
    {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (nhds x)) {π : Algorithm Unit (Fin 2) ℝ}
    (hπ : IsLogarithmicOnGrid F g π) {ℓ₀ : ℕ} (_hℓ₀ : 1 ≤ ℓ₀)
    (hbatch : ∀ ℓ, ℓ₀ ≤ ℓ → (g.t (ℓ + 2) : ℝ) / 2 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) {n₀ : ℕ}
    (_hn₀ : 1 ≤ n₀)
    (_hlong : ∀ n, n₀ ≤ n → UnliftBox.phaseEnd n + 4 * UnliftBox.numTrials g ℓ₀ (n + 1) *
      UnliftBox.trialLength g ℓ₀ (n + 1) ≤ UnliftBox.phaseEnd (n + 1)) :
    IsLogarithmicBox F (unliftBox g π ℓ₀ n₀) ∧
      ∀ P ∈ F, ∀ Q ∈ F, ∀ [IsProbabilityMeasure P] [IsProbabilityMeasure Q], P[id] < Q[id] →
        boxRate (unliftBox g π ℓ₀ n₀) P Q ≤ ENNReal.ofReal (1 / x) *
          limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 (g.t ℓ) ω : ℝ)
            ∂(trajMeasure π (Environment.bandit (pairBandit P Q)))) / Real.log (g.t ℓ))) atTop := by
  have hx0 : 0 < x := by linarith
  have hlog {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F)
      (hQ : Q ∈ F) (a : Fin 2) (ha : 0 < gap (pairBandit P Q) a) :
      ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure
        (unliftBox g π ℓ₀ n₀) (Environment.bandit (pairBandit P Q))) ≤ C * Real.log T := by
    obtain ⟨c, hc0, hc⟩ := (hπ.isBigO _ (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) a ha).exists_nonneg
    obtain ⟨C, hC⟩ := exists_unlift_count_le (ℓ₀ := ℓ₀) hπ.isBatched hx hg hbatch n₀ P Q a hc0
      (hc.bound.mono fun ℓ h ↦ by
        rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
          Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at h) (lt_add_one _)
    exact exists_le_mul_log hC
  refine ⟨fun P hP Q hQ _ _ h ↦ ⟨hlog hP hQ 0 ((sub_pos.2 h).trans_le
    (sub_le_gap (pairBandit P Q) 0 1)), hlog hQ hP 1 ((sub_pos.2 h).trans_le
      (sub_le_gap (pairBandit Q P) 1 0))⟩, fun P hP Q hQ _ _ h ↦ ?_⟩
  set L := limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action 0 (g.t ℓ) ω : ℝ)
    ∂(trajMeasure π (Environment.bandit (pairBandit P Q)))) / Real.log (g.t ℓ))) atTop with hL
  rcases eq_or_ne L ∞ with hL' | hL'
  · rw [hL', ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hrate (c' : ℝ) (hc' : 1 / x * L.toReal < c') :
      boxRate (unliftBox g π ℓ₀ n₀) P Q ≤ ENNReal.ofReal c' := by
    rw [one_div, inv_mul_lt_iff₀ hx0] at hc'
    obtain ⟨c, hc1, hc2⟩ := exists_between hc'
    have h1 : L < ENNReal.ofReal c := (ENNReal.lt_ofReal_iff_toReal_lt hL').2 hc1
    obtain ⟨C, hC⟩ := exists_unlift_count_le (ℓ₀ := ℓ₀) hπ.isBatched hx hg hbatch n₀ P Q 0
      (ENNReal.toReal_nonneg.trans hc1.le) (by
        filter_upwards [eventually_lt_of_limsup_lt h1, eventually_ge_atTop 1] with ℓ h2 h3
        exact (div_le_iff₀ (g.logEnd_pos h3)).1 ((ENNReal.ofReal_lt_ofReal_iff'.1 h2).1.le))
      ((div_lt_iff₀' hx0).2 hc2)
    exact limsup_ofReal_div_log_le hC tendsto_id
  rw [← ENNReal.ofReal_toReal hL', ← ENNReal.ofReal_mul (by positivity)]
  exact ge_of_tendsto (ENNReal.tendsto_ofReal (tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi _))))
    (eventually_mem_nhdsWithin.mono fun c' h ↦ hrate c' h)

end Incognita.P019
