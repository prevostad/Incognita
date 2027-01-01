/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures
public import Incognita.ForLML.Probability.RestartIndep
public import Incognita.P019.DuelParams

/-! # P019, `lem:chain`: the duels of a chain are independent runs of the box

A chain of duels is a round restarted on the unread entries of a table with two sources, in the
sense of LMLExplore's `ProbabilityTheory.restartPoint`: the seeds of a duel are one seed of the
table, and the two stacks are its two columns (`exists_duelShape`). So the costs of the duels are
i.i.d., with the law of the cost of a run of the box (`iIndepFun_duelPulls`), and the first `n` of
them depend only on the samples that they read (`chainCost_congr`).

The three parts of the lemma are `chain_law`, `chain_samples` and `chain_cost_mono`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Incognita.BatchedBandits
  Incognita.BatchedBandits.Lift

namespace Incognita.P019

variable (box : Algorithm Unit (Fin 2) ℝ) (T : ℕ)

/-- **A duel is a round on a table**: the shape read by a duel is determined by the entries that it
reads, and the chain is made of the rounds restarted on the unread entries. -/
lemma exists_duelShape :
    ∃ σ : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ℕ × (Fin 2 → ℕ),
      Measurable σ ∧ DependsOnBelow σ σ ∧
      (∀ ω, (σ ω).2 0 = pullCount (ArrayModel.action box) 0 T (ω.1 0, ω.2)) ∧
      ∀ ω n, restartShape σ n ω = (n, ![(chainRead box T ω.1 (ω.2 · 0) (ω.2 · 1) n).1,
          (chainRead box T ω.1 (ω.2 · 0) (ω.2 · 1) n).2]) ∧
        chainCost box T ω.1 (ω.2 · 0) (ω.2 · 1) n = (σ (restartPoint σ n ω)).2 0 := by
  let N : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ℕ := fun ω ↦
    pullCount (ArrayModel.action box) 0 T (ω.1 0, ω.2)
  have hN : Measurable N :=
    (measurable_pullCount (ArrayModel.measurable_action box) 0 T).comp
      (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  let σ : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) → ℕ × (Fin 2 → ℕ) := fun ω ↦
    (1, ![N ω, T - N ω])
  have hσm : Measurable σ := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun b ↦ ?_)
    fin_cases b
    exacts [hN, measurable_const.sub hN]
  -- a duel reads the unread entries
  have hcost (ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ)) (n : ℕ) (p : ℕ × ℕ) :
      duelCost box T (ω.1 n) (ω.2 · 0) (ω.2 · 1) p = N (shiftArray (n, ![p.1, p.2]) ω) := by
    have h : duelArray (ω.2 · 0) (ω.2 · 1) p = (shiftArray (n, ![p.1, p.2]) ω).2 := by
      funext i b
      rw [shiftArray_snd_apply]
      fin_cases b <;> simp [duelArray, add_comm]
    simp only [N, duelCost, h, ArrayModel.pullCount_action_eq, shiftArray_fst_apply, zero_add]
  have hshape (ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ)) (n : ℕ) :
      restartShape σ n ω = (n, ![(chainRead box T ω.1 (ω.2 · 0) (ω.2 · 1) n).1,
          (chainRead box T ω.1 (ω.2 · 0) (ω.2 · 1) n).2]) := by
    induction n with
    | zero =>
      rw [restartShape_zero]
      refine Prod.ext rfl (funext fun b ↦ ?_)
      fin_cases b <;> rfl
    | succ n ih =>
      rw [restartShape_succ, restartPoint_def, ih]
      refine Prod.ext rfl (funext fun b ↦ ?_)
      fin_cases b <;> simp [σ, chainRead, hcost]
  refine ⟨σ, hσm, dependsOnBelow_iff.2 fun ω ω' h ↦ ?_, fun ω ↦ rfl, fun ω n ↦ ⟨hshape ω n, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := agreeBelow_iff.1 h
    have hsum : N ω + pullCount (ArrayModel.action box) 1 T (ω.1 0, ω.2) = T := by
      simpa using sum_pullCount (A := ArrayModel.action box) (t := T) (ω := (ω.1 0, ω.2))
    have hh : ArrayModel.hist box (ω.1 0, ω.2) T = ArrayModel.hist box (ω'.1 0, ω'.2) T := by
      refine ArrayModel.hist_congr box T (fun i _ ↦ congrFun (h1 0 one_pos) i) fun i b hi ↦ ?_
      refine h2 b i ?_
      fin_cases b
      · exact hi
      · change i < T - N ω
        have : i < pullCount (ArrayModel.action box) 1 T (ω.1 0, ω.2) := hi
        omega
    have : N ω' = N ω := by simp only [N, ArrayModel.pullCount_action_eq, hh]
    simp only [σ, this]
  · rw [restartPoint_def, hshape]
    exact hcost ω n _

/-- [INC-P019, Lemma `lem:chain`(ii)] The costs of the first `n` duels of a chain depend only on
the samples that they read. -/
lemma chainCost_congr {w : ℕ → ℕ → unitInterval} {x y x' y' : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < (chainRead box T w x y n).1, x i = x' i)
    (hy : ∀ i < (chainRead box T w x y n).2, y i = y' i) {κ : ℕ} (hκ : κ < n) :
    chainCost box T w x' y' κ = chainCost box T w x y κ := by
  obtain ⟨σ, -, hσ, -, hsh⟩ := exists_duelShape box T
  let ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) := (w, fun i ↦ ![x i, y i])
  let ω' : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) := (w, fun i ↦ ![x' i, y' i])
  have h : AgreeBelow (restartShape σ n ω) ω ω' := by
    rw [(hsh ω n).1]
    refine agreeBelow_iff.2 ⟨fun _ _ ↦ rfl, fun b i hi ↦ ?_⟩
    fin_cases b
    exacts [hx i hi, hy i hi]
  have h2 := (dependsOnBelow_restartShape_comp_restartPoint hσ hσ hκ).eq_of_agreeBelow h
  exact ((hsh ω' κ).2.trans (by rw [h2])).trans (hsh ω κ).2.symm

/-- [INC-P019, Lemma `lem:chain`(i)] The costs of the duels of a chain are i.i.d., with the law of
the cost of a run of the box on the two laws, when the chain reads two columns of a table. -/
lemma iIndepFun_chainCost (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    iIndepFun (fun κ (ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ)) ↦
        chainCost box T ω.1 (ω.2 · 0) (ω.2 · 1) κ)
      (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit P Q)) ∧
    ∀ κ, (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit P Q)).map
        (fun ω ↦ chainCost box T ω.1 (ω.2 · 0) (ω.2 · 1) κ) =
      (trajMeasure box (Environment.bandit (pairBandit P Q))).map (pullCount IT.action 0 T) := by
  obtain ⟨σ, hσm, hσ, hσ0, hsh⟩ := exists_duelShape box T
  have hf : Measurable fun ω ↦ (σ ω).2 0 := (measurable_pi_apply 0).comp hσm.snd
  simp only [fun ω κ ↦ (hsh ω κ).2]
  refine ⟨iIndepFun_comp_restartPoint _ _ hσm hσ hf (dependsOnBelow_iff.2 fun ω ω' h ↦ by
    rw [hσ.eq_of_agreeBelow h]), fun κ ↦ ?_⟩
  have h1 := map_restartPoint (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (pairBandit P Q) hσm hσ κ
  have h2 : MeasurePreserving (fun ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) ↦ (ω.1 0, ω.2))
      (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit P Q))
      (ArrayModel.arrayMeasure (pairBandit P Q)) := by
    rw [arrayLaw_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦
      (volume : Measure unitInterval)) 0).prod (MeasurePreserving.id _)
  -- in LMLExplore's newest `main`: `Learning.IsAlgEnvSeq.map_pullCount_eq_arrayMeasure`
  have h3 := (((IT.isAlgEnvSeq_trajMeasure box
      (Environment.bandit (pairBandit P Q))).identDistrib_pullCount_sumRewards
    (ArrayModel.isAlgEnvSeq_arrayMeasure box (pairBandit P Q))).comp
      (u := fun z : ℕ → Fin 2 → ℕ × ℝ ↦ (z T 0).1) (by fun_prop)).map_eq
  calc (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit P Q)).map
        (fun ω ↦ (σ (restartPoint σ κ ω)).2 0)
    _ = (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit P Q)).map
        fun ω ↦ (σ ω).2 0 := by
        conv_rhs => rw [← h1, Measure.map_map hf (measurable_restartPoint hσm κ)]
        rfl
    _ = (ArrayModel.arrayMeasure (pairBandit P Q)).map (pullCount (ArrayModel.action box) 0 T) := by
        simp only [hσ0]
        rw [← h2.map_eq, Measure.map_map
          (measurable_pullCount (ArrayModel.measurable_action box) 0 T) h2.measurable]
        rfl
    _ = _ := h3.symm

section Stacks

variable {α : Type*} [MeasurableSpace α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (β₀ : ℝ)

/-- [INC-P019, Lemma `lem:chain`(i)] The variables `Ξ_{j,κ}(c, d)` of the chain `(c, d)` of level
`j` are i.i.d., with the law of `N_1(T_j)` when the box plays `(ν_c, ν_d)`. -/
lemma iIndepFun_duelPulls {c d : α} (hcd : c ≠ d) (j : ℕ) :
    iIndepFun (fun κ (p : Seed α × (ℕ → α → ℝ)) ↦
        duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ) ((seedLaw α).prod (streamMeasure ν)) ∧
    ∀ κ, ((seedLaw α).prod (streamMeasure ν)).map
        (fun p ↦ duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ) =
      (trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d)))).map
        (pullCount IT.action 0 (duelLength β₀ j)) := by
  let Φ : Seed α × (ℕ → α → ℝ) → (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) :=
    Prod.map (fun u κ ↦ u (j, c, d, κ)) fun x i b ↦ x i (![c, d] b)
  have hinj : Function.Injective ![c, d] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have h1 : MeasurePreserving (fun (u : Seed α) κ ↦ u (j, c, d, κ)) (seedLaw α)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ volume) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (f := fun κ : ℕ ↦ (j, c, d, κ))
      fun a b h ↦ by simpa using h⟩
  have h2 : MeasurePreserving (fun (y : α → ℝ) b ↦ y (![c, d] b)) (Measure.infinitePi ν)
      (Measure.infinitePi (pairBandit (ν c) (ν d))) := by
    refine ⟨by fun_prop, (Measure.map_infinitePi_infinitePi_of_inj hinj).trans ?_⟩
    congr 1
    funext b
    fin_cases b <;> rfl
  have hΦ : MeasurePreserving Φ ((seedLaw α).prod (streamMeasure ν))
      (arrayLaw (Measure.infinitePi fun _ : ℕ ↦ volume) (pairBandit (ν c) (ν d))) := by
    rw [arrayLaw_def]
    refine h1.prod ⟨by fun_prop, ?_⟩
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ Measure.infinitePi ν)
      (f := fun _ (y : α → ℝ) b ↦ y (![c, d] b)) fun _ ↦ h2.measurable
    simp only [h2.map_eq] at h
    exact h
  have hm (κ : ℕ) : Measurable fun ω : (ℕ → ℕ → unitInterval) × (ℕ → Fin 2 → ℝ) ↦
      chainCost box (duelLength β₀ j) ω.1 (ω.2 · 0) (ω.2 · 1) κ :=
    measurable_chainCost (fun κ ↦ by fun_prop) (by fun_prop) (by fun_prop) κ
  obtain ⟨hi, he⟩ := iIndepFun_chainCost box (duelLength β₀ j) (ν c) (ν d)
  constructor
  · refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hs ↦ ?_
    have h := hi.measure_inter_preimage_eq_mul S hs
    rw [← hΦ.measure_preimage (S.measurableSet_biInter fun i hi ↦
      hm i (hs i hi)).nullMeasurableSet, Set.preimage_iInter₂] at h
    refine h.trans (prod_congr rfl fun i hi ↦ ?_)
    exact (hΦ.measure_preimage (hm i (hs i hi)).nullMeasurableSet).symm
  · intro κ
    rw [← he κ, ← hΦ.map_eq, Measure.map_map (hm κ) hΦ.measurable]
    rfl

end Stacks

/-! ### The frozen statements -/

/-- [INC-P019, Lemma `lem:chain`(i)] Let `c ≠ d` be arms and `j ≥ 1`. The pairs
`(Ξ_{j,κ}(c, d), Z_{j,κ}(c, d))`, `κ ≥ 1`, are i.i.d., with the law of
`(N_1(T_j), 𝟙(N_1(T_j) ≤ T_j / 2))` when the box plays `(ν_c, ν_d)`. The hypotheses `β₀ ≥ 1` and
`j ≥ 1` are not used. -/
theorem chain_law {α : Type*} [MeasurableSpace α]
    (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (_hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {c d : α} (hcd : c ≠ d) {j : ℕ} (_hj : 1 ≤ j) :
    iIndepFun (fun (κ : ℕ) (p : Lift.Seed α × (ℕ → α → ℝ)) ↦
        (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ,
          chainVerdict box (Lift.duelLength β₀ j) (fun κ ↦ p.1 (j, c, d, κ)) (fun i ↦ p.2 i c)
            (fun i ↦ p.2 i d) κ))
      ((Lift.seedLaw α).prod (streamMeasure ν)) ∧
    ∀ κ : ℕ, ((Lift.seedLaw α).prod (streamMeasure ν)).map (fun p ↦
        (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ,
          chainVerdict box (Lift.duelLength β₀ j) (fun κ ↦ p.1 (j, c, d, κ)) (fun i ↦ p.2 i c)
            (fun i ↦ p.2 i d) κ)) =
      (trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d)))).map (fun ω ↦
        (pullCount IT.action 0 (Lift.duelLength β₀ j) ω,
          if (pullCount IT.action 0 (Lift.duelLength β₀ j) ω : ℝ) ≤ Lift.duelLength β₀ j / 2
            then 1 else 0)) := by
  obtain ⟨hi, he⟩ := iIndepFun_duelPulls box ν β₀ hcd j
  have hX : Measurable fun (p : Lift.Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  let g : ℕ → ℕ × ℕ := fun n ↦ (n, if (n : ℝ) ≤ Lift.duelLength β₀ j / 2 then 1 else 0)
  have hg : Measurable g := measurable_from_nat
  refine ⟨hi.comp (fun _ ↦ g) fun _ ↦ hg, fun κ ↦ ?_⟩
  have h := congrArg (Measure.map g) (he κ)
  rw [Measure.map_map hg (measurable_duelPulls box β₀ measurable_fst hX j c d κ),
    Measure.map_map hg (measurable_pullCount IT.measurable_action 0 _)] at h
  exact h

/-- [INC-P019, Lemma `lem:chain`(ii)] Let `c ≠ d` be arms and `j ≥ 1`. The first `n` duels of the
chain `(c, d)` of level `j` read the first `r = ∑_{κ ≤ n} Ξ_{j,κ}(c, d)` elements of the stack of
`c` and the first `n T_j - r` elements of the stack of `d`; both numbers are at most `n T_j`. The
hypotheses `β₀ ≥ 1`, `c ≠ d` and `j ≥ 1` are not used. -/
theorem chain_samples {α : Type*} (box : Algorithm Unit (Fin 2) ℝ)
    {β₀ : ℝ} (_hβ₀ : 1 ≤ β₀) {c d : α} (_hcd : c ≠ d) {j : ℕ} (_hj : 1 ≤ j) (u : Lift.Seed α)
    (X : α → ℕ → ℝ) (n : ℕ) {r : ℕ}
    (hr : r = ∑ κ ∈ Finset.range n, Lift.duelPulls box β₀ u X j c d κ) :
    chainRead box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n =
        (r, n * Lift.duelLength β₀ j - r) ∧
      r ≤ n * Lift.duelLength β₀ j ∧ n * Lift.duelLength β₀ j - r ≤ n * Lift.duelLength β₀ j ∧
      ∀ X' : α → ℕ → ℝ, (∀ i < r, X' c i = X c i) →
        (∀ i < n * Lift.duelLength β₀ j - r, X' d i = X d i) →
          ∀ κ < n, Lift.duelPulls box β₀ u X' j c d κ = Lift.duelPulls box β₀ u X j c d κ := by
  have h1 := chainRead_fst box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n
  have h2 := chainRead_fst_add_snd box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n
  have h3 : (chainRead box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n).1 = r :=
    h1.trans hr.symm
  have h4 : (chainRead box (Lift.duelLength β₀ j) (fun κ ↦ u (j, c, d, κ)) (X c) (X d) n).2 =
      n * Lift.duelLength β₀ j - r := by omega
  refine ⟨Prod.ext h3 h4, by omega, Nat.sub_le _ _, fun X' hc hd κ hκ ↦ ?_⟩
  exact chainCost_congr box _ (fun i hi ↦ (hc i (h3 ▸ hi)).symm)
    (fun i hi ↦ (hd i (h4 ▸ hi)).symm) hκ

/-- [INC-P019, Lemma `lem:chain`(iii)] For two arms `c ≠ d`, `j ↦ ξ_j(c, d)` is non-decreasing on
the levels `j ≥ 1`: the box is one learner for all horizons. The hypotheses `β₀ ≥ 1` and `c ≠ d` are
not used. -/
theorem chain_cost_mono {α : Type*} [MeasurableSpace α]
    (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (_hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {c d : α} (_hcd : c ≠ d) :
    MonotoneOn (fun j ↦ Lift.expectedCost box β₀ ν j c d) (Set.Ici 1) := by
  intro i _ j _ hij
  exact integral_mono (integrable_pullCount IT.measurable_action 0 _)
    (integrable_pullCount IT.measurable_action 0 _) fun ω ↦ by
    exact_mod_cast pullCount_mono 0 (duelLength_mono β₀ hij) ω

end Incognita.P019
