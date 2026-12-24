/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Independence.Prod
public import Incognita.TransferBandits.LawTransferReduction
public import Incognita.TransferBandits.LawTransferUpper
public import Incognita.TransferBandits.RoundedTransfer

/-! # P013: the rounded data along a run

The rounded learner reads its data through a seed `w = (W', W)` [INC-P013, def:algo, def:schedule].
This file gives the two facts that its analysis needs, for a fixed grid `S_m`:

* the reward of a pull of `k` that follows `s` earlier pulls is rounded with `W k s`, so, along a
  run, the rounded rewards of an arm are its observations, in the order of the pulls, rounded with
  `W k 0, W k 1, …` (`sum_ite_roundHist_history`), and the index is that of these observations
  (`gridIndex_history`);
* when the seed is drawn, the rounded values of an i.i.d. sequence of law `P` are i.i.d. of law
  `P ρ_m` (`map_roundPoint_stack`, `iIndepFun_roundPoint_stack`): the step of
  [INC-P013, Lemma `lem:reduction`(a)] used in the proofs of `lem:opt-sched` and `lem:opt-fast`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P013

variable {α : Type*}

section Run

variable [DecidableEq α] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}

/-- Along a run, the number of pulls of `a` whose rounded reward is `y` is the number of
observations of `a`, in the order of the pulls, that the variables `W a 0, W a 1, …` round to
`y`. -/
lemma sum_ite_roundHist_history (m : ℕ) (W : α → ℕ → I) (a : α) (t : ℕ) (ω : Ω) (y : ℝ) :
    (∑ i, if (roundHist m W (histPairs (history O A R t ω)) i).1 = a ∧
        (roundHist m W (histPairs (history O A R t ω)) i).2 = y then 1 else 0) =
      ∑ j : Fin (pullCount A a t ω),
        if roundPoint m (LMLExplore.armObs A R a t ω j) (W a j) = y then 1 else 0 := by
  -- the reward of round `i`, replaced by `𝟙(its rounding is y)`
  set Y : ℕ → Ω → ℕ := fun i ω ↦
    if roundPoint m (R i ω) (W a (pullCount A a i ω)) = y then 1 else 0 with hY
  calc _ = ∑ i ∈ range t, if A i ω = a then Y i ω else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if A i ω = a then Y i ω else 0)]
        refine sum_congr rfl fun i _ ↦ ?_
        have hc : onlineCount (A i ω) (Fin.take i i.isLt.le (histPairs (history O A R t ω))) =
            pullCount A (A i ω) i ω := onlineCount_histPairs_history (O := O) (R := R) (A i ω) i ω
        have h1 : (roundHist m W (histPairs (history O A R t ω)) i).1 = A i ω := rfl
        have h2 : (roundHist m W (histPairs (history O A R t ω)) i).2 =
            roundPoint m (R i ω) (W (A i ω) (onlineCount (A i ω)
              (Fin.take i i.isLt.le (histPairs (history O A R t ω))))) := rfl
        rw [h1, h2, hc]
        by_cases h : A i ω = a
        · simp [hY, h]
        · simp [h]
    _ = ∑ j, LMLExplore.armObs A Y a t ω j := (LMLExplore.sum_armObs Y a t ω).symm
    _ = _ := by
        refine sum_congr rfl fun j _ ↦ ?_
        have hne := (LMLExplore.stepsUntil_lt_of_lt_pullCount j.isLt).ne_top
        have hp : pullCount A a (stepsUntil A a (j + 1) ω).toNat ω = j := by
          rw [pullCount_stepsUntil (Nat.succ_ne_zero _) (exists_pullCount_eq hne)]
          rfl
        simp only [LMLExplore.armObs_def, hY, hp]

/-- **The index along a run**: the index `U_k(t)` of the rounded learner is the index (eq:index) of
the `N_k(t)` observations of `k` rounded with `W k 0, W k 1, …`, and of the source values of `k`
rounded with `W' k 0, W' k 1, …`. -/
lemma gridIndex_history (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (s : Source α) (t : ℕ) (k : α) (ω : Ω) :
    gridIndex 𝓕 L M δ w t (s, histPairs (history O A R t ω)) k =
      lawIndex ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) (L k) (pullCount A k t ω)
        (empVec (fun y : unitGrid (M t) ↦ ∑ j : Fin (pullCount A k t ω),
          if roundPoint (M t) (LMLExplore.armObs A R k t ω j) (w.2 k j) = (y : ℝ) then 1 else 0)
          (pullCount A k t ω))
        (s.1 k) (empVec (fun y : unitGrid (M t) ↦ ∑ j ∈ range (s.1 k),
          if roundPoint (M t) (s.2 k j) (w.1 k j) = (y : ℝ) then 1 else 0) (s.1 k)) (δ t) := by
  have hc : onlineCount k (roundHist (M t) w.2 (histPairs (history O A R t ω))) =
      pullCount A k t ω := onlineCount_histPairs_history (O := O) (R := R) k t ω
  simp only [gridIndex, rateIndex, gridStat, lawStat, hc]
  congr 1
  refine congrArg (empVec · _) (funext fun y ↦ ?_)
  convert sum_ite_roundHist_history (O := O) (R := R) (M t) w.2 k t ω y

end Run

section Stack

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Measure ℝ} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- A value of law `P` rounded with an independent uniform variable of the seed has the law
`P ρ_m`. -/
lemma map_roundPoint_stack (m : ℕ) (k : α) (hX : ∀ j, Measurable (X j))
    (hlaw : ∀ j, μ.map (X j) = P) (j : ℕ) :
    ((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
      μ).map (fun p ↦ roundPoint m (X j p.2) (p.1 k j)) = roundLaw m P := by
  have hU : (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
      (volume : Measure I)).map (fun W ↦ ((W k j : I) : ℝ)) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
    have h : (fun W : α → ℕ → I ↦ ((W k j : I) : ℝ)) =
        ((↑) : I → ℝ) ∘ (fun u : ℕ → I ↦ u j) ∘ fun W ↦ W k := rfl
    rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval, unitInterval.measurePreserving_subtypeVal.map_eq]
  have hswap : (fun p : (α → ℕ → I) × Ω ↦ roundPoint m (X j p.2) (p.1 k j)) =
      (fun q : ℝ × ℝ ↦ roundPoint m q.1 q.2) ∘ Prod.swap ∘
        Prod.map (fun W : α → ℕ → I ↦ ((W k j : I) : ℝ)) (X j) := rfl
  have hUm : Measurable fun W : α → ℕ → I ↦ ((W k j : I) : ℝ) := by fun_prop
  rw [hswap, ← Measure.map_map (measurable_roundPoint m) (by fun_prop),
    ← Measure.map_map measurable_swap (hUm.prodMap (hX j)),
    ← Measure.map_prod_map _ _ hUm (hX j), hU, hlaw, Measure.prod_swap, roundLaw]

omit [IsProbabilityMeasure μ] in
/-- The rounded values of an independent sequence, with the independent uniform variables of the
seed, are independent. -/
lemma iIndepFun_roundPoint_stack (m : ℕ) (k : α) (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) :
    iIndepFun (fun (j : ℕ) (p : (α → ℕ → I) × Ω) ↦ roundPoint m (X j p.2) (p.1 k j))
      ((Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        μ) := by
  have hW : iIndepFun (fun (j : ℕ) (W : α → ℕ → I) ↦ W k j)
      (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) :=
    (iIndepFun_uncurry_infinitePi' (X := fun (_ : α) (_ : ℕ) (u : I) ↦ u)
      (fun _ _ ↦ (volume : Measure I)) fun _ _ ↦ measurable_id).precomp
        (g := fun j : ℕ ↦ (k, j)) fun _ _ h ↦ (Prod.mk.inj h).2
  exact (iIndepFun_prodMk_prod (fun j ↦ by fun_prop) hX hW hind).comp
    (fun _ q ↦ roundPoint m q.2 q.1) fun _ ↦
      measurable_roundPoint_comp m measurable_snd (measurable_subtypeVal.comp measurable_fst)

end Stack

end Incognita.P013
