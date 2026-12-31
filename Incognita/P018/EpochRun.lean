/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationLaw
public import Incognita.P018.ShortExplorations
import Incognita.P010.Decomposition
import Incognita.P010.StackModel
import Incognita.P016.StackChangeOfMeasure
import Incognita.P018.ModelContinuity
import Incognita.TransferBandits.AnytimePlanTestCommitMeasurable
import TauCeti.Analysis.SpecialFunctions.Log.ERealExp

/-! # P018, proof of `lem:epochs`, Steps 1 and 2: the regret of an epoch outside its exploration

An epoch of `Anytime Plan-Test-Commit` is an exploration, then one phase from the time of the test
to the end of the epoch: a commitment or UCB1 (the paper uses this without comment). A wrong
commitment has probability at most `e^{-L_u}` and costs at most `e^{L_u}`. UCB1 reads new elements
of the stacks, so its regret given the past is that of UCB1.

## Main statements

* `exists_epoch_end`, `exists_epochState`: the exploration, then one phase; the state of the run at
  the end of the exploration, as a function of the stacks.
* `lintegral_epochRegret_le`: the regret outside the exploration, for fixed source data. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (ucbArm ucbAlg)

open scoped ENNReal NNReal

namespace Incognita.P018

/-- The regret of a run is the sum of the gaps of the arms chosen. -/
lemma onlineRegret_stackHist {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ)
    (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) (n : ℕ) :
    onlineRegret ν (stackHist f X n) = ∑ i ∈ Finset.range n, gap ν (f i (stackHist f X i)) := by
  rw [onlineRegret_eq_sum_gap, ← Fin.sum_univ_eq_sum_range fun i ↦ gap ν (f i (stackHist f X i))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [P010.stackHist_apply_fst]

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  (e : Fin (Fintype.card α) ≃ α)

omit [Fintype α] [Nonempty α] [Fintype ι] in
/-- A gap is at most `1`. -/
lemma gap_target_le_one (θ : Θ) (k : α) : gap (M.target θ) k ≤ 1 := by
  simpa using gap_le_of_mem_Icc (a := k) (mean_mem_Icc (M.target_mem θ))

/-- **An epoch of a run**: its exploration ends before a round `N`; then the phase is the same until
the end of the epoch. It is UCB1 started without memory at `N`, or the commitment to the optimal arm
of a parameter, and then the evidence at the round `N` has passed the test. -/
lemma exists_epoch_end (s : Source ι) (hS : M.IsSlowSchedule S) (X : α → ℕ → ℝ) {u : ℕ}
    (hu : 1 ≤ u) : ∃ N ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u),
      (∀ n ∈ Set.Ico (S.epochEnd (u - 1)) N, ∃ g, M.aptPhase S s (M.aptHist S e s X n) =
        .explore g) ∧
      ∃ p, (∀ n ∈ Set.Ico N (S.epochEnd u), M.aptPhase S s (M.aptHist S e s X n) = p) ∧
        (p = .ucb N ∨ ∃ k, p = .commit k ∧ ∀ ϑ ∈ M.suboptimalAt k,
          (S.logEpoch u : EReal) ≤ M.totalEvidence (S.level (S.epochHorizon u))
            (M.sourceEvidence (S.level (S.epochHorizon u)) (S.maxPulls (S.epochHorizon u)) s) X
            (fun k ↦ min (onlineCount k (M.aptHist S e s X N)) (S.maxPulls (S.epochHorizon u)))
            ϑ) := by
  classical
  set H := M.aptHist S e s X with hH
  set a := S.epochEnd (u - 1)
  set m := S.maxPulls (S.epochHorizon u)
  have hmono (k : α) : Monotone fun n ↦ onlineCount k (H n) := onlineCount_stackHist_mono _ X k
  -- the first round that is not in the exploration
  have hex : ∃ n, a ≤ n ∧ ¬∃ g, M.aptPhase S s (H n) = .explore g := by
    obtain ⟨n, hn, h⟩ := exists_not_explore (M := M) e s X hS hu
    exact ⟨n, hn.1, h⟩
  have hNu : Nat.find hex < S.epochEnd u := by
    obtain ⟨n, hn, h⟩ := exists_not_explore (M := M) e s X hS hu
    exact (Nat.find_min' hex ⟨hn.1, h⟩).trans_lt hn.2
  obtain ⟨haN, hN⟩ := Nat.find_spec hex
  have hmin (n : ℕ) (hn : a ≤ n) (h : ¬∃ g, M.aptPhase S s (H n) = .explore g) :
      Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, h⟩
  set N := Nat.find hex
  have hN0 := initialPulls_le_of_not_explore (epochOf_eq ⟨haN, hNu⟩) hu hN
  -- the end of (E1), and the phase after it
  obtain ⟨τ₀, h5, h6, h7, h8⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X haN hN0
  have hform (n : ℕ) (hn : τ₀ ≤ n) (hnu : n < S.epochEnd u) : M.aptPhase S s (H n) =
      match M.runEstimate S e s X u with
      | none => .ucb τ₀
      | some θ' =>
        if ∃ k, onlineCount k (H n) < M.aptGoal S u θ' (M.runTarget S e s X u) k then
          .explore (M.aptGoal S u θ' (M.runTarget S e s X u))
        else if ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ')), (S.logEpoch u : EReal) ≤
            M.totalEvidence (S.level (S.epochHorizon u))
              (M.sourceEvidence (S.level (S.epochHorizon u)) m s) (observedStack (H n))
              (fun k ↦ min (countAt (H n) (goalTime (H n) τ₀
                (M.aptGoal S u θ' (M.runTarget S e s X u))) k) m) ϑ then
          .commit (bestArm (M.target θ'))
        else .ucb (goalTime (H n) τ₀ (M.aptGoal S u θ' (M.runTarget S e s X u))) := by
    have hn0 (k : α) : initialPulls (S.epochHorizon u) ≤ onlineCount k (H n) :=
      (h7 k).trans (hmono k hn)
    have hE {v : ℕ} (hv : v ∈ Set.Icc 1 u) : M.aptEstimate S s (H n) v = M.runEstimate S e s X v :=
      aptEstimate_eq_runEstimate e s X hS hv (h5.trans hn) hn0
    have htar : M.aptTarget S s.1 (M.aptEstimate S s (H n)) u = M.runTarget S e s X u := by
      funext k
      rw [runTarget_eq e s X hS]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hE (Finset.mem_Icc.1 hv)]
    have hτ : StructuredModel.estimateTime S (H n) u = τ₀ := h8 n hn
    unfold StructuredModel.aptPhase
    simp only [epochOf_eq ⟨h5.trans hn, hnu⟩, hE ⟨hu, le_rfl⟩, htar, hτ]
    rw [ite_eq_right (by omega), ite_eq_right (by push Not; exact hn0)]
    rfl
  refine ⟨N, ⟨haN, hNu⟩, fun n hn ↦ by_contra fun h ↦ (hmin n hn.1 h).not_gt hn.2, ?_⟩
  rcases hest : M.runEstimate S e s X u with _ | θ'
  · -- without an estimate, UCB1 is played from the end of (E1)
    simp only [hest] at hform
    have hτN : τ₀ = N := le_antisymm h6 (hmin τ₀ h5 fun ⟨g, hg⟩ ↦ by
      rw [hform τ₀ le_rfl (h6.trans_lt hNu)] at hg; cases hg)
    exact ⟨.ucb N, fun n hn ↦ (hform n (h6.trans hn.1) hn.2).trans (by rw [hτN]), .inl rfl⟩
  · simp only [hest] at hform
    set g := M.aptGoal S u θ' (M.runTarget S e s X u)
    have hgN (k : α) : g k ≤ onlineCount k (H N) := by
      by_contra! h
      exact hN ⟨g, (hform N h6 hNu).trans (ite_eq_left ⟨k, h⟩)⟩
    -- the goals are reached at `N`
    obtain ⟨τ₁, h9, h10, h11, h12⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X h6 hgN
    have hτN : τ₁ = N := by
      refine le_antisymm h10 (hmin τ₁ (h5.trans h9) fun ⟨g', hg'⟩ ↦ ?_)
      rw [hform τ₁ h9 (h10.trans_lt hNu), ite_eq_right (by push Not; exact h11)] at hg'
      split_ifs at hg'
    rw [hτN] at h12
    have htest (n : ℕ) (hn : N ≤ n) (ϑ : Θ) : M.totalEvidence (S.level (S.epochHorizon u))
          (M.sourceEvidence (S.level (S.epochHorizon u)) m s) (observedStack (H n))
          (fun k ↦ min (countAt (H n) (goalTime (H n) τ₀ g) k) m) ϑ =
        M.totalEvidence (S.level (S.epochHorizon u))
          (M.sourceEvidence (S.level (S.epochHorizon u)) m s) X
          (fun k ↦ min (onlineCount k (H N)) m) ϑ := by
      have h13 : goalTime (H n) τ₀ g = N := h12 n hn
      have hcount (k : α) : countAt (H n) N k = onlineCount k (H N) := countAt_stackHist _ X hn k
      simp only [h13, hcount]
      unfold StructuredModel.totalEvidence
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ laplaceEvidence_congr _ fun i hi ↦ ?_
      rw [hH, StructuredModel.aptHist, observedStack_stackHist]
      exact (hi.trans_le (min_le_left _ _)).trans_le (hmono k hn)
    have hafter (n : ℕ) (hn : n ∈ Set.Ico N (S.epochEnd u)) := (hform n (h6.trans hn.1) hn.2).trans
      (ite_eq_right (by push Not; exact fun k ↦ (hgN k).trans (hmono k hn.1)))
    by_cases ht : ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ')), (S.logEpoch u : EReal) ≤
        M.totalEvidence (S.level (S.epochHorizon u))
          (M.sourceEvidence (S.level (S.epochHorizon u)) m s) X
          (fun k ↦ min (onlineCount k (H N)) m) ϑ
    · exact ⟨_, fun n hn ↦ (hafter n hn).trans (ite_eq_left fun ϑ hϑ ↦
        (ht ϑ hϑ).trans_eq (htest n hn.1 ϑ).symm), .inr ⟨_, rfl, ht⟩⟩
    · refine ⟨.ucb N, fun n hn ↦ (hafter n hn).trans ((ite_eq_right fun h ↦ ht fun ϑ hϑ ↦
        (h ϑ hϑ).trans_eq (htest n hn.1 ϑ)).trans ?_), .inl rfl⟩
      exact congrArg _ (h12 n hn.1)

/-- The histories of a run are measurable in the source data and in the stacks. -/
lemma measurable_aptHist [MeasurableSingletonClass α] (n : ℕ) :
    Measurable fun x : Source ι × (α → ℕ → ℝ) ↦ M.aptHist S e x.1 x.2 n := by
  let f : (n : ℕ) → Source ι × Unit × (Fin n → α × ℝ) → α := fun n y ↦ M.aptArm S e y.1 y.2.2
  have h1 : ∀ n, Measurable (f n) := fun n ↦ by
    have h0 : Measurable fun y : Source ι × Unit × (Fin n → α × ℝ) ↦ (y.1, y.2.2) := by fun_prop
    have h := (M.measurable_aptArm S e n).comp h0
    exact h
  have h2 : Measurable fun x : Source ι × (α → ℕ → ℝ) ↦ (x.1, (), x.2) := by fun_prop
  have h3 := (P016.measurable_priorStackHist h1 n).comp h2
  exact h3

/-- The phases of a run are measurable in the source data and in the stacks. -/
lemma measurableSet_runPhase_eq [MeasurableSingletonClass α] (n : ℕ) (q : APTPhase α) :
    MeasurableSet {x : Source ι × (α → ℕ → ℝ) | M.aptPhase S x.1 (M.aptHist S e x.1 x.2 n) = q} :=
  (measurable_fst.prodMk (measurable_aptHist e n)) (M.measurableSet_aptPhase_eq S n q)

/-- **The state of a run at the end of the exploration of the epoch `u`**: the round, the counts and
the phase. It is a measurable function of the stacks with countably many values, and it reads only
the observations that it counts. -/
lemma exists_epochState [MeasurableSingletonClass α] (s : Source ι) (hS : M.IsSlowSchedule S)
    {u : ℕ} (hu : 1 ≤ u) :
    ∃ F : (α → ℕ → ℝ) → ℕ × (α → ℕ) × APTPhase α, (∀ t, MeasurableSet (F ⁻¹' {t})) ∧
      (∀ X X', (∀ a, ∀ l < (F X).2.1 a, X' a l = X a l) → F X' = F X) ∧
      ∀ X, (F X).1 ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u) ∧
        (∀ a, onlineCount a (M.aptHist S e s X (F X).1) = (F X).2.1 a) ∧
        (∀ n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u),
          (∃ g, M.aptPhase S s (M.aptHist S e s X n) = .explore g) ↔ n < (F X).1) ∧
        (∀ n ∈ Set.Ico (F X).1 (S.epochEnd u), M.aptPhase S s (M.aptHist S e s X n) = (F X).2.2) ∧
        ((F X).2.2 = .ucb (F X).1 ∨ ∃ k, (F X).2.2 = .commit k ∧ ∀ ϑ ∈ M.suboptimalAt k,
          (S.logEpoch u : EReal) ≤ M.totalEvidence (S.level (S.epochHorizon u))
            (M.sourceEvidence (S.level (S.epochHorizon u)) (S.maxPulls (S.epochHorizon u)) s) X
            (fun k ↦ min ((F X).2.1 k) (S.maxPulls (S.epochHorizon u))) ϑ) := by
  classical
  choose N hN hexp p hp hend using fun X ↦ exists_epoch_end (M := M) e s hS X hu
  have hpN (X : α → ℕ → ℝ) : M.aptPhase S s (M.aptHist S e s X (N X)) = p X :=
    hp X _ ⟨le_rfl, (hN X).2⟩
  have hiff (X : α → ℕ → ℝ) (n : ℕ) (hn : n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u)) :
      (∃ g, M.aptPhase S s (M.aptHist S e s X n) = .explore g) ↔ n < N X := by
    refine ⟨fun ⟨g, hg⟩ ↦ not_le.1 fun h ↦ ?_, fun h ↦ hexp X n ⟨hn.1, h⟩⟩
    rw [hp X n ⟨h, hn.2⟩] at hg
    rcases hend X with h1 | ⟨k, h1, -⟩ <;> rw [h1] at hg <;> cases hg
  let F : (α → ℕ → ℝ) → ℕ × (α → ℕ) × APTPhase α := fun X ↦
    (N X, fun a ↦ onlineCount a (M.aptHist S e s X (N X)), p X)
  -- the first round after the exploration is characterised by the phases until it
  have hchar (X : α → ℕ → ℝ) (n : ℕ) (hn : n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u))
      (h : ∀ m ∈ Set.Icc (S.epochEnd (u - 1)) n,
        (∃ g, M.aptPhase S s (M.aptHist S e s X m) = .explore g) ↔ m < n) : N X = n := by
    refine le_antisymm (not_lt.1 fun h' ↦ ?_) (not_lt.1 fun h' ↦ ?_)
    · exact lt_irrefl n ((h n ⟨hn.1, le_rfl⟩).1 ((hiff X n hn).2 h'))
    · exact lt_irrefl _ ((hiff X _ (hN X)).1 ((h _ ⟨(hN X).1, h'.le⟩).2 h'))
  refine ⟨F, fun ⟨n, c, q⟩ ↦ ?_, fun X X' h ↦ ?_, fun X ↦
    ⟨hN X, fun _ ↦ rfl, hiff X, hp X, hend X⟩⟩
  · by_cases hn : n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u)
    swap
    · rw [show F ⁻¹' {(n, c, q)} = ∅ from Set.eq_empty_of_forall_notMem fun X hX ↦ by
        obtain rfl : N X = n := congrArg Prod.fst (show F X = _ from hX)
        exact hn (hN X)]
      exact .empty
    have hset : F ⁻¹' {(n, c, q)} = {X | (∀ m ∈ Set.Icc (S.epochEnd (u - 1)) n,
          (∃ g, M.aptPhase S s (M.aptHist S e s X m) = .explore g) ↔ m < n) ∧
        (∀ a, onlineCount a (M.aptHist S e s X n) = c a) ∧
          M.aptPhase S s (M.aptHist S e s X n) = q} := by
      ext X
      simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.mk.injEq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨fun m hm ↦ hiff X m ⟨hm.1, hm.2.trans_lt hn.2⟩, fun _ ↦ rfl, hpN X⟩
      · rintro ⟨h1, h2, h3⟩
        obtain rfl := hchar X n hn h1
        exact ⟨rfl, funext h2, (hpN X).symm.trans h3⟩
    have hphase (m : ℕ) (q : APTPhase α) :
        MeasurableSet {X | M.aptPhase S s (M.aptHist S e s X m) = q} :=
      measurable_prodMk_left (measurableSet_runPhase_eq e m q)
    rw [hset]
    refine measurableSet_setOfPred.2 (.and (.forall fun m ↦ .forall fun _ ↦ .iff (.exists fun g ↦
      measurableSet_setOfPred.1 (hphase m _)) measurable_const) (.and (.forall fun a ↦ ?_)
        (measurableSet_setOfPred.1 (hphase n q))))
    have h := (measurable_aptHist (M := M) (S := S) e n).comp (measurable_prodMk_left (x := s))
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_onlineCount a).comp h)
      measurable_const)
  · have hh {m : ℕ} (hm : m ≤ N X) : M.aptHist S e s X' m = M.aptHist S e s X m :=
      stackHist_congr _ h hm
    have h1 : N X' = N X := hchar X' _ (hN X) fun m hm ↦ by
      rw [hh hm.2]
      exact hiff X m ⟨hm.1, hm.2.trans_lt (hN X).2⟩
    let G : (α → ℕ → ℝ) → ℕ → ℕ × (α → ℕ) × APTPhase α := fun X n ↦ (n,
      fun a ↦ onlineCount a (M.aptHist S e s X n), M.aptPhase S s (M.aptHist S e s X n))
    have hG (X : α → ℕ → ℝ) : F X = G X (N X) := by simp only [F, G, hpN]
    rw [hG, hG, h1]
    simp only [G, hh le_rfl]

/-- [INC-P018, proof of Lemma `lem:epochs`, Steps 1 and 2] Given the source data, **the regret of
the epoch `u` outside its exploration** has a mean of at most `B ℙ(UCB1 is played)`, for a bound `B`
of the regret of UCB1, plus the exponential of the evidence of the source data against `θ`, for the
wrong commitments. -/
lemma lintegral_epochRegret_le [DecidableEq α] [MeasurableSingletonClass α]
    (hS : M.IsSlowSchedule S) (s : Source ι) (θ : Θ) {u : ℕ} (hu : 1 ≤ u) {B : ℝ} (hB : 0 ≤ B)
    (hucb : ∀ n, 1 ≤ n → n ≤ S.epochEnd u → ∫ ω, regret (M.target θ) IT.action n ω
      ∂(trajMeasure (ucbAlg e) (Environment.bandit (M.target θ))) ≤ B) :
    ∫⁻ X, ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \ M.aptExploration S e s X u,
        ENNReal.ofReal (gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n)))
          ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) ≤
      ENNReal.ofReal B * (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
          {X | M.PlaysUCB S e s X u} +
        EReal.exp (M.sourceEvidence (S.level (S.epochHorizon u)) (S.maxPulls (S.epochHorizon u))
          s θ) := by
  obtain ⟨F, hFm, hcongr, hF⟩ := exists_epochState (M := M) e s hS hu
  set μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k with hμ
  set T := S.epochHorizon u with hT
  set J : (α → ℕ → ℝ) → ℝ≥0∞ := fun X ↦
    ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \ M.aptExploration S e s X u,
      ENNReal.ofReal (gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n))) with hJ
  have hm (V : Set (ℕ × (α → ℕ) × APTPhase α)) : MeasurableSet (F ⁻¹' V) := by
    rw [← Set.biUnion_of_singleton V, Set.preimage_iUnion₂]
    exact .biUnion V.to_countable fun s _ ↦ hFm s
  have hJ' (X : α → ℕ → ℝ) : J X = ∑ n ∈ Finset.Ico (F X).1 (S.epochEnd u),
      ENNReal.ofReal (gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n))) := by
    refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨h1, -, h2, -⟩ := hF X
    simp only [StructuredModel.aptExploration, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨not_lt.1 fun h ↦ h4 ⟨h3, (h2 n h3).2 h⟩, h3.2⟩
    · rintro ⟨h3, h4⟩
      exact ⟨⟨h1.1.trans h3, h4⟩, fun h ↦ ((h2 n h.1).1 h.2).not_ge h3⟩
  let Wu : Set (ℕ × (α → ℕ) × APTPhase α) := {t | t.2.2 = .ucb t.1}
  let Wc : Set (ℕ × (α → ℕ) × APTPhase α) := {t | ∃ k, 0 < gap (M.target θ) k ∧ t.2.2 = .commit k}
  rw [← lintegral_add_compl J (hm Wu)]
  refine add_le_add ?_ ?_
  · -- UCB1
    have hset : F ⁻¹' Wu = ⋃ t ∈ Wu, F ⁻¹' {t} := by
      rw [← Set.preimage_iUnion₂, Set.biUnion_of_singleton]
    have hdisj : Wu.PairwiseDisjoint fun t ↦ F ⁻¹' {t} := fun s _ s' _ hs ↦
      Set.disjoint_left.2 fun X h h' ↦ hs (h.symm.trans h')
    have hsub : F ⁻¹' Wu ⊆ {X | M.PlaysUCB S e s X u} := fun X hX ↦ by
      obtain ⟨h1, -, -, h2, -⟩ := hF X
      exact ⟨_, h1, _, (h2 _ ⟨le_rfl, h1.2⟩).trans hX⟩
    refine le_trans ?_ (mul_le_mul_right (measure_mono hsub) _)
    rw [hset, lintegral_biUnion Wu.to_countable (fun t _ ↦ hFm t) hdisj,
      measure_biUnion Wu.to_countable hdisj fun t _ ↦ hFm t, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ⟨⟨N, c, q⟩, ht⟩ ↦ ?_
    obtain rfl : q = .ucb N := ht
    let ψ : (α → ℕ → ℝ) → ℝ≥0∞ := fun Y ↦ ENNReal.ofReal (onlineRegret (M.target θ)
      (stackHist (fun n h ↦ ucbArm e n (pairsHist h)) Y (S.epochEnd u - N)))
    have hψ : Measurable ψ := ((measurable_onlineRegret _ _).comp (P010.measurable_stackHist
      (fun n ↦ (BatchedBandits.measurable_ucbArm e n).comp (measurable_pairsHist n))
        _)).ennreal_ofReal
    have hψB : ∫⁻ Y, ψ Y ∂μ ≤ ENNReal.ofReal B := by
      rw [lintegral_ucb_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases Nat.eq_zero_or_pos (S.epochEnd u - N) with h0 | h0
      · simpa [h0, regret_eq_sum_gap] using hB
      · exact hucb _ h0 (Nat.sub_le _ _)
    have hle : ∀ X ∈ F ⁻¹' {(N, c, APTPhase.ucb N)}, J X = ψ (fun a l ↦ X a (c a + l)) :=
        fun X hX ↦ by
      have hX' : F X = (N, c, APTPhase.ucb N) := hX
      obtain ⟨h1, h2, -, h3, -⟩ := hF X
      rw [hX'] at h1 h2 h3
      dsimp only at h1 h2 h3
      have hreg := onlineRegret_restart_ucb e (fun _ h ↦ M.aptArm S e s h) X (N := N)
        (R := S.epochEnd u - N) h2 (fun n hn hn' ↦ by
          have h4 := h3 n ⟨hn, by omega⟩
          change StructuredModel.aptPlay e (M.aptPhase S s (M.aptHist S e s X n)) _ = _
          rw [h4]
          rfl) (M.target θ)
      have hregN : onlineRegret (M.target θ) (stackHist (fun _ h ↦ M.aptArm S e s h) X N) =
          ∑ a, gap (M.target θ) a * c a := Finset.sum_congr rfl fun a _ ↦ by rw [← h2 a]; rfl
      rw [Nat.add_sub_cancel' h1.2.le, ← hregN, onlineRegret_stackHist, onlineRegret_stackHist,
        ← Finset.sum_range_add_sum_Ico _ h1.2.le, add_right_inj] at hreg
      rw [hJ', hX', ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ gap_nonneg]
      exact congrArg ENNReal.ofReal (hreg.trans (by congr!))
    rw [setLIntegral_congr_fun (hFm _) hle, setLIntegral_shift_eq (c := fun t ↦ t.2.1) hFm hcongr
      (N, c, APTPhase.ucb N) hψ, mul_comm]
    exact mul_le_mul_left hψB _
  · -- the commitments
    set γ := M.sourceEvidence (S.level T) (S.maxPulls T) s θ
    by_cases htop : EReal.exp γ = ∞
    · rw [htop]; exact le_top
    have hlap := setLIntegral_exp_laplaceEvidence_le (c := fun t ↦ t.2.1) (M.target_mem θ).2 hFm
      hcongr Wc (S.one_le_level T (S.start_le_epochHorizon u)) (S.maxPulls T)
    have hle : ∀ X ∈ (F ⁻¹' Wu)ᶜ, J X ≤ (F ⁻¹' Wc).indicator (fun X ↦ EReal.exp (∑ k,
        laplaceEvidence (S.level T) (min ((F X).2.1 k) (S.maxPulls T)) (fun i ↦ X k i)
          (M.target θ k)) * EReal.exp γ) X := fun X hX ↦ by
      obtain ⟨h1, -, -, h2, h3⟩ := hF X
      obtain ⟨k, hk, htest⟩ := h3.resolve_left hX
      have harm (n : ℕ) (hn : n ∈ Finset.Ico (F X).1 (S.epochEnd u)) :
          M.aptArm S e s (M.aptHist S e s X n) = k := by
        change StructuredModel.aptPlay e (M.aptPhase S s (M.aptHist S e s X n)) _ = _
        rw [h2 n (Finset.mem_Ico.1 hn), hk]
        rfl
      rw [hJ', Finset.sum_congr rfl fun n hn ↦ by rw [harm n hn], Finset.sum_const, Nat.card_Ico]
      rcases (gap_nonneg (ν := M.target θ) (a := k)).eq_or_lt with h0 | h0
      · simp [← h0]
      rw [Set.indicator_of_mem (show X ∈ F ⁻¹' Wc from ⟨k, h0, hk⟩), ← EReal.exp_add]
      refine le_trans ?_ (EReal.exp_monotone (htest θ h0))
      rw [EReal.exp_coe, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : ((S.epochEnd u - (F X).1 : ℕ) : ℝ) ≤ S.epochEnd u := by
        exact_mod_cast Nat.sub_le _ _
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (gap_target_le_one θ k)).trans
        (h5.trans (Nat.floor_le (Real.exp_pos _).le))
    calc _ ≤ ∫⁻ X, (F ⁻¹' Wc).indicator (fun X ↦ EReal.exp (∑ k,
          laplaceEvidence (S.level T) (min ((F X).2.1 k) (S.maxPulls T)) (fun i ↦ X k i)
            (M.target θ k)) * EReal.exp γ) X ∂μ :=
          (setLIntegral_mono' (hm Wu).compl hle).trans (setLIntegral_le_lintegral _ _)
      _ ≤ EReal.exp γ := by
          rw [lintegral_indicator (hm Wc), lintegral_mul_const' _ _ htop]
          exact mul_le_of_le_one_left' hlap

/-- UCB1 is played in the epoch `u` on a measurable event. -/
lemma measurableSet_playsUCB [MeasurableSingletonClass α] (u : ℕ) :
    MeasurableSet {x : Source ι × (α → ℕ → ℝ) | M.PlaysUCB S e x.1 x.2 u} := by
  refine measurableSet_setOfPred.2 (.exists fun n ↦ .and measurable_const (.exists fun τ ↦ ?_))
  exact measurableSet_setOfPred.1 (measurableSet_runPhase_eq e n _)

/-- The regret of the epoch `u` outside its exploration is measurable. -/
lemma measurable_epochRegret [MeasurableSingletonClass α] (θ : Θ) (u : ℕ) :
    Measurable fun x : Source ι × (α → ℕ → ℝ) ↦
      ∑ n ∈ Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u) \ M.aptExploration S e x.1 x.2 u,
        ENNReal.ofReal (gap (M.target θ) (M.aptArm S e x.1 (M.aptHist S e x.1 x.2 n))) := by
  classical
  simp only [StructuredModel.aptExploration, ← Finset.filter_not, Finset.sum_filter]
  refine Finset.measurable_fun_sum _ fun n _ ↦ Measurable.ite ?_ ?_ measurable_const
  · refine measurableSet_setOfPred.2 (.not (.exists fun g ↦ ?_))
    exact measurableSet_setOfPred.1 (measurableSet_runPhase_eq e n _)
  · have h1 : Measurable fun k ↦ ENNReal.ofReal (gap (M.target θ) k) := measurable_of_countable _
    have h2 := (M.measurable_aptArm S e n).comp (measurable_fst.prodMk
      (measurable_aptHist (M := M) (S := S) e n))
    have h3 := h1.comp h2
    exact h3

end Incognita.P018
