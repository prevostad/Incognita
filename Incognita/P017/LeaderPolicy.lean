/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DenseRefine
public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P001.StepCopy
public import Incognita.P017.LinearReward

/-! # A limit policy that follows the leader, with any number of arms

With `K ≥ 2` arms there is a limit policy under which, almost surely, at each time all the arms but
one have the same reward `m`, the last one has the reward `m + q` with `q ≥ 0`, and only this arm is
pulled, when `q > 0` (`exists_isLimitPolicy_leader_form`). It is the spider of the weights
`w = (1/K, …, 1/K)`. It is not in the paper: `Incognita.P017.OptSpider` uses it to build the
competitors of its proof of [INC-P017, Lemma `lem:optspider`].

As for two arms (`Incognita.P017.TwoArmLeader`), it is a limit of the discrete policies that pull,
on each cell of the grid `(j/N)_j`, an arm with the largest reward at the beginning of the cell
(`exists_argmax_discretePolicy`): under them, two arms are never above a third one by more than the
oscillation of the rewards on a time `1/N` (`min_le_add_of_step`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

/-- If only the largest value `z_k` moves, by at most `D`, then "no two values are above a third one
by more than `D`" is preserved. -/
lemma min_le_add_of_step {α : Type*} {z z' : α → ℝ} {k : α} {D : ℝ} (hk : ∀ l, z l ≤ z k)
    (hz : ∀ l ≠ k, z' l = z l) (hD : |z' k - z k| ≤ D)
    (h : ∀ i l, i ≠ l → ∀ l', min (z i) (z l) ≤ z l' + D) {i l : α} (hil : i ≠ l) (l' : α) :
    min (z' i) (z' l) ≤ z' l' + D := by
  wlog hl : l ≠ k generalizing i l
  · rw [min_comm]
    exact this hil.symm fun hi ↦ hil (hi.trans (not_not.1 hl).symm)
  refine (min_le_right _ _).trans ?_
  rw [hz l hl]
  rcases eq_or_ne l' k with rfl | hl'
  · linarith [hk l, (abs_le.1 hD).1]
  · rw [hz l' hl']
    simpa [min_eq_right (hk l)] using h k l hl.symm l'

/-- The discrete policy on the grid `(j/N)_j` that pulls, on each cell, an arm with the largest
reward at its beginning. If the arms `y_k` start at `0` and move by at most `D` on a time `1/N`, no
two rewards are above a third one by more than `D`; and if the arm `k` is behind another one during
`[a', b]`, its clock is constant on `[a, b]` when `a' + 1/N ≤ a`. -/
lemma exists_argmax_discretePolicy {α : Type*} [Fintype α] [Nonempty α] {N : ℕ}
    (hN : 0 < N) :
    ∃ π : DiscretePolicy α, ∀ (u : ℝ) (y : α → C(ℝ≥0, ℝ)),
      (∀ D : ℝ, 0 ≤ D → (∀ k, y k 0 = 0) →
        (∀ k, ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 → |(s : ℝ) - t| ≤ 1 / N → |y k s - y k t| ≤ D) →
        ∀ (s : I) (i l : α), i ≠ l → ∀ l',
          min ((π.run u y).1 s i) ((π.run u y).1 s l) ≤ (π.run u y).1 s l' + D) ∧
      ∀ (k k' : α) (a' a b : I), (a' : ℝ) + 1 / N ≤ a → a ≤ b →
        (∀ s ∈ Set.Icc a' b, (π.run u y).1 s k < (π.run u y).1 s k') →
        (π.run u y).2 a k = (π.run u y).2 b k := by
  classical
  have hev : Measurable fun z : ℝ × C(I, α → ℝ) ↦ z.2 1 :=
    (continuous_eval_const (1 : I)).measurable.comp measurable_snd
  let _ : MeasurableSpace α := ⊤
  have hsingle : Measurable fun k : α ↦ (Pi.single k 1 : α → ℝ) := measurable_from_top
  let π : DiscretePolicy α :=
    { grid := TimeGrid.uniform N hN
      rule := fun _ z ↦ Pi.single (argmax (z.2 1)) 1
      measurable_rule := fun _ ↦ hsingle.comp (measurable_argmax.comp hev)
      rule_mem := fun _ z ↦ LMLExplore.single_mem_simplex _ }
  have htime : ∀ j ≤ N, π.grid.time j = j / N := fun j hj ↦ by
    rw [time_eq π.grid hj]; rfl
  have hts : ∀ j < N, π.grid.time (j + 1) = π.grid.time j + 1 / N := fun j hj ↦ by
    rw [htime j hj.le, htime _ hj]; push_cast; ring
  refine ⟨π, fun u y ↦ ?_⟩
  -- the time `t_j` as an element of `[0, 1]`, and the proportions of the cell `j`
  have htj : ∀ j (hj : j < N), (π.grid.t ⟨j, Nat.lt_succ_of_lt hj⟩ : ℝ) = π.grid.time j :=
    fun j hj ↦ (time_eq π.grid hj.le).symm
  have hprops : ∀ j (hj : j < N), π.props u y j =
      Pi.single (argmax ((π.run u y).1 (π.grid.t ⟨j, Nat.lt_succ_of_lt hj⟩))) 1 := fun j hj ↦ by
    have hobs : π.obsFrom y (π.props u y) j 1 =
        (π.run u y).1 (π.grid.t ⟨j, Nat.lt_succ_of_lt hj⟩) := by
      rw [obsFrom_eq_stop π y (π.props u y) hj.le le_rfl]
      exact congrArg (fun s ↦ π.obsFrom y (π.props u y) N s) (min_eq_right unitInterval.le_one')
    rw [props_of_lt π u y hj, ← hobs]
  have hle : ∀ (x : α → ℝ) l, x l ≤ x (argmax x) := fun x l ↦
    isMaxOn_univ_iff.1 (isMaxOn_argmax x) l
  refine ⟨fun D hD hy0 hy ↦ ?_, fun k k' a' a b haa hab hlead ↦ ?_⟩
  · have hinv : ∀ j ≤ N, ∀ s : I, (s : ℝ) ≤ π.grid.time j → ∀ i l : α, i ≠ l → ∀ l',
        min ((π.run u y).1 s i) ((π.run u y).1 s l) ≤ (π.run u y).1 s l' + D := by
      intro j
      induction j with
      | zero =>
        intro _ s hs i l _ l'
        have h0 : s = 0 := Subtype.ext (le_antisymm (by
          rw [htime 0 (Nat.zero_le _)] at hs; simpa using hs) s.property.1)
        have h1 : (π.run u y).1 0 = 0 := by
          change π.obsFrom y (π.props u y) π.grid.m 0 = 0
          rw [obsFrom_zero]
          exact funext hy0
        simp [h0, h1, hD]
      | succ j ih =>
        intro hj s hs i l hil l'
        rcases le_or_gt (s : ℝ) (π.grid.time j) with h1 | h1
        · exact ih (Nat.le_of_succ_le hj) s h1 i l hil l'
        -- in the cell `j`, only the leader at `t_j` moves
        set t := π.grid.t ⟨j, Nat.lt_succ_of_lt hj⟩
        have ht : (t : ℝ) = π.grid.time j := htj j hj
        have hal : ∀ r : I, π.grid.time j ≤ r → (r : ℝ) ≤ π.grid.time (j + 1) → ∀ k,
            (π.run u y).2 r k = π.allocFrom (π.props u y) j (π.grid.time j) k +
              (r - π.grid.time j) * π.props u y j k := fun r h2 h3 k ↦
          congrFun (allocFrom_eq_of_mem_cell π (π.props u y) (n := π.grid.m) hj h2 h3) k
        have h2 : ∀ k, (π.run u y).2 s k = (π.run u y).2 t k +
            (s - π.grid.time j) * π.props u y j k := fun k ↦ by
          rw [hal s h1.le hs k, hal t ht.ge (ht.trans_le (hs.trans' h1.le)) k, ht, sub_self,
            zero_mul, add_zero]
        have hrun : ∀ (r : I) k, (π.run u y).1 r k = y k (Real.toNNReal ((π.run u y).2 r k)) :=
          fun _ _ ↦ rfl
        have hmem : ∀ (r : I) k, (π.run u y).2 r k ∈ Set.Icc (0 : ℝ) 1 := fun r k ↦
          mem_Icc_of_mem_allocations α (alloc_mem_allocations π u y) r k
        refine min_le_add_of_step (hle ((π.run u y).1 t)) (fun k hk ↦ ?_) ?_
          (ih (Nat.le_of_succ_le hj) t ht.le) hil l'
        · rw [hrun, hrun, h2, hprops j hj, Pi.single_eq_of_ne hk, mul_zero, add_zero]
        · rw [hrun, hrun]
          refine hy _ _ _ (Real.toNNReal_le_one.2 (hmem _ _).2)
            (Real.toNNReal_le_one.2 (hmem _ _).2) ?_
          rw [Real.coe_toNNReal _ (hmem _ _).1, Real.coe_toNNReal _ (hmem _ _).1, h2,
            hprops j hj, Pi.single_eq_same, mul_one, add_sub_cancel_left,
            abs_of_nonneg (sub_nonneg.2 h1.le)]
          linarith [hts j hj]
    refine fun s ↦ hinv N le_rfl s ?_
    rw [htime N le_rfl, div_self (by positivity)]
    exact s.property.2
  · change π.allocFrom (π.props u y) π.grid.m a k = π.allocFrom (π.props u y) π.grid.m b k
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.1 hj
    rcases lt_or_ge (b : ℝ) (π.grid.time j) with h1 | h1
    · rw [cellTime_of_le _ h1.le, cellTime_of_le _ ((Subtype.coe_le_coe.2 hab).trans h1.le)]
    rcases lt_or_ge (π.grid.time j) a' with h2 | h2
    · have h3 : π.grid.time (j + 1) ≤ a := by rw [hts j hj']; linarith
      rw [cellTime_of_ge _ h3, cellTime_of_ge _ (h3.trans (Subtype.coe_le_coe.2 hab))]
    -- the decision time `t_j` is in `[a', b]`: the arm `k` is behind, and is not pulled
    have hl := hlead (π.grid.t ⟨j, Nat.lt_succ_of_lt hj'⟩)
      ⟨Subtype.coe_le_coe.1 (h2.trans_eq (htj j hj').symm),
        Subtype.coe_le_coe.1 ((htj j hj').trans_le h1)⟩
    rw [hprops j hj', Pi.single_eq_of_ne, mul_zero, mul_zero]
    rintro rfl
    exact hl.not_ge (hle _ k')

/-- An open set that, for every `ω`, contains `F_n(ω)` for finitely many `n` only is null for every
limit law of `(F_n)_n`. -/
lemma measure_eq_zero_of_tendsto_map {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [HasOuterApproxClosed S] {F : ℕ → Ω → S} (hF : ∀ n, Measurable (F n))
    {Qs : ℕ → ProbabilityMeasure S} (hQs : ∀ n, (Qs n : Measure S) = P.map (F n))
    {Q : ProbabilityMeasure S} (hlim : Tendsto Qs atTop (𝓝 Q)) {O : Set S} (hO : IsOpen O)
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, F n ω ∉ O) : (Q : Measure S) O = 0 := by
  have h1 : Tendsto (fun n ↦ (Qs n : Measure S) O) atTop (𝓝 0) := by
    simp only [hQs, Measure.map_apply (hF _) hO.measurableSet]
    rw [← measure_empty (μ := P)]
    exact tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n ↦ hF n hO.measurableSet) (h.mono fun ω hω ↦ hω.mono fun n hn ↦ by simpa using hn)
  exact le_antisymm ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hO).trans_eq
    h1.liminf_eq) bot_le

/-- **A limit policy that follows the leader**, in terms of its paths: no two arms are above a third
one, and the clock of an arm is constant while it is behind another arm (at the times of a dense
sequence). -/
lemma exists_isLimitPolicy_argmax (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : Measure (Omega α), IsLimitPolicy α Q ∧
      ∀ᵐ p ∂Q, (∀ (s : I) (i l : α), i ≠ l → ∀ l', min (p.1 s i) (p.1 s l) ≤ p.1 s l') ∧
        ∀ (k k' : α) (i j l : ℕ),
          TopologicalSpace.denseSeq I i < TopologicalSpace.denseSeq I j →
          TopologicalSpace.denseSeq I j ≤ TopologicalSpace.denseSeq I l →
          (∀ s ∈ Set.Icc (TopologicalSpace.denseSeq I i) (TopologicalSpace.denseSeq I l),
            p.1 s k < p.1 s k') →
          p.2 (TopologicalSpace.denseSeq I j) k = p.2 (TopologicalSpace.denseSeq I l) k := by
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
  have := hM.isProbabilityMeasure
  choose π hπ using fun n : ℕ ↦ exists_argmax_discretePolicy (α := α) n.succ_pos
  have hrun : ∀ n, Measurable fun ω ↦ (π n).run (U ω) (Y ω) := fun n ↦
    (π n).measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)
  let Qs : ℕ → ProbabilityMeasure (Omega α) := fun n ↦
    ⟨(π n).law P U Y, by rw [DiscretePolicy.law]; infer_instance⟩
  obtain ⟨Q, hQ, φ, hφ, hlim⟩ :=
    (limitPolicies_convex_compact (α := α)).2.tendsto_subseq (x := Qs) fun n ↦
      discrete_isLimitPolicy P U Y hM (π n)
  have hnull : ∀ {O : Set (Omega α)}, IsOpen O →
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, (π n).run (U ω) (Y ω) ∉ O) → (Q : Measure (Omega α)) O = 0 :=
    fun hO h ↦ measure_eq_zero_of_tendsto_map (fun n ↦ hrun (φ n)) (fun n ↦ rfl) hlim hO
      (h.mono fun ω hω ↦ hφ.tendsto_atTop.eventually hω)
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, 1 / ((n.succ : ℕ) : ℝ) < δ := fun δ hδ ↦ by
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [Nat.cast_succ]
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hn₀
  refine ⟨Q, hQ, ?_⟩
  -- no two arms are above a third one, at a given time and for a given margin
  have h1 : ∀ (s : I) (ε : ℝ), 0 < ε → ∀ i l : α, i ≠ l → ∀ l', ∀ᵐ p ∂(Q : Measure (Omega α)),
      min (p.1 s i) (p.1 s l) ≤ p.1 s l' + ε := fun s ε hε i l hil l' ↦ by
    have hopen : IsOpen {p : Omega α | p.1 s l' + ε < min (p.1 s i) (p.1 s l)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 :=
      ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero
    refine (measure_eq_zero_iff_ae_notMem.1 (hnull hopen (h0.mono fun ω h0 ↦ ?_))).mono
      fun p hp ↦ not_lt.1 hp
    have huc : ∀ k, UniformContinuousOn (Y ω k) (Set.Icc 0 1) := fun k ↦
      isCompact_Icc.uniformContinuousOn_of_continuous (Y ω k).continuous.continuousOn
    choose δ hδ hδY using fun k ↦ Metric.uniformContinuousOn_iff_le.1 (huc k) ε hε
    filter_upwards [eventually_all.2 fun k ↦ hsmall (δ k) (hδ k)] with n hn
    exact not_lt.2 ((hπ n (U ω) (Y ω)).1 ε hε.le h0 (fun k s t hs ht hst ↦
      hδY k s ⟨bot_le, hs⟩ t ⟨bot_le, ht⟩ (hst.trans (hn k).le)) s i l hil l')
  -- the clock of an arm that is behind is constant, at given times
  have h2 : ∀ (k k' : α) (a' a b : I), a' < a → a ≤ b → ∀ᵐ p ∂(Q : Measure (Omega α)),
      (∀ s ∈ Set.Icc a' b, p.1 s k < p.1 s k') → p.2 a k = p.2 b k := fun k k' a' a b haa hab ↦ by
    have hopen : IsOpen {p : Omega α | (∀ s ∈ Set.Icc a' b, p.1 s k < p.1 s k') ∧
        p.2 a k ≠ p.2 b k} := by
      have hU : IsOpen {x : α → ℝ | x k < x k'} := isOpen_lt (by fun_prop) (by fun_prop)
      exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).preimage
        continuous_fst).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    refine (measure_eq_zero_iff_ae_notMem.1 (hnull hopen (ae_of_all _ fun ω ↦ ?_))).mono
      fun p hp hlead ↦ not_not.1 fun h ↦ hp ⟨hlead, h⟩
    filter_upwards [hsmall _ (sub_pos.2 (Subtype.coe_lt_coe.2 haa))] with n hn hω
    exact hω.2 ((hπ n (U ω) (Y ω)).2 k k' a' a b (by linarith) hab hω.1)
  have h1' : ∀ᵐ p ∂(Q : Measure (Omega α)), ∀ (n m : ℕ) (i l : α), i ≠ l → ∀ l',
      min (p.1 (TopologicalSpace.denseSeq I n) i) (p.1 (TopologicalSpace.denseSeq I n) l) ≤
        p.1 (TopologicalSpace.denseSeq I n) l' + 1 / ((m : ℝ) + 1) := by
    simp only [ae_all_iff]
    exact fun n m i l hil l' ↦ h1 _ _ (by positivity) i l hil l'
  have h2' : ∀ᵐ p ∂(Q : Measure (Omega α)), ∀ (k k' : α) (i j l : ℕ),
      TopologicalSpace.denseSeq I i < TopologicalSpace.denseSeq I j →
      TopologicalSpace.denseSeq I j ≤ TopologicalSpace.denseSeq I l →
      (∀ s ∈ Set.Icc (TopologicalSpace.denseSeq I i) (TopologicalSpace.denseSeq I l),
        p.1 s k < p.1 s k') →
      p.2 (TopologicalSpace.denseSeq I j) k = p.2 (TopologicalSpace.denseSeq I l) k := by
    simp only [ae_all_iff]
    exact fun k k' i j l hij hjl ↦ h2 k k' _ _ _ hij hjl
  filter_upwards [h1', h2'] with p hp hp2
  refine ⟨fun s i l hil l' ↦ ?_, hp2⟩
  have hcl : IsClosed {s : I | min (p.1 s i) (p.1 s l) ≤ p.1 s l'} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hcl.closure_subset_iff.2 ?_ (TopologicalSpace.denseRange_denseSeq I s)
  rintro _ ⟨n, rfl⟩
  change min (p.1 (TopologicalSpace.denseSeq I n) i) (p.1 (TopologicalSpace.denseSeq I n) l) ≤
    p.1 (TopologicalSpace.denseSeq I n) l'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hp n m i l hil l').trans (by gcongr)

/-- **The policy that follows the leader is on the legs of the weights `(1/K, …, 1/K)`**: almost
surely, at each time all the arms but one have the same reward `m` and the last one has the reward
`m + q ≥ m`, and while the clock of the arm `j` runs, the last arm is `j`, and `q > 0`. -/
lemma exists_isLimitPolicy_leader_form (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : Measure (Omega α), IsLimitPolicy α Q ∧
      ∀ᵐ p ∂Q, (∀ s, ∃ j, ∃ m q : ℝ, 0 ≤ q ∧ ∀ l, p.1 s l = m + if l = j then q else 0) ∧
        ∀ j, ∀ᵐ s ∂clockMeasure p.2 j,
          ∃ m q : ℝ, 0 < q ∧ ∀ l, p.1 s l = m + if l = j then q else 0 := by
  obtain ⟨Q, hQ, h⟩ := exists_isLimitPolicy_argmax α
  refine ⟨Q, hQ, ?_⟩
  have hlevel := ae_all_iff.2 fun j : α ↦ ae_all_iff.2 fun k : α ↦
    ae_clockMeasure_level_eq_zero hQ (Pi.single j 1 - Pi.single k 1) 0
  filter_upwards [h, hlevel, hQ.ae_mem] with p ⟨hmin, hclock⟩ hlevel hp
  -- the common value of the arms that are not the largest one
  have hform : ∀ s j, (∀ l, p.1 s l ≤ p.1 s j) → ∃ m, (∀ l ≠ j, p.1 s l = m) ∧ m ≤ p.1 s j :=
    fun s j hj ↦ by
      obtain ⟨i, hi⟩ := exists_ne j
      refine ⟨p.1 s i, fun l hl ↦ le_antisymm ?_ ?_, hj i⟩
      · simpa [min_eq_right (hj l)] using hmin s j l hl.symm i
      · simpa [min_eq_right (hj i)] using hmin s j i hi.symm l
  have hform' : ∀ s j m, (∀ l ≠ j, p.1 s l = m) →
      ∀ l, p.1 s l = m + if l = j then p.1 s j - m else 0 := fun s j m hm l ↦ by
    split_ifs with hl
    · rw [hl]; ring
    · rw [hm l hl, add_zero]
  refine ⟨fun s ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Finite.exists_max (p.1 s)
    obtain ⟨m, hm, hmj⟩ := hform s j hj
    exact ⟨j, m, _, sub_nonneg.2 hmj, hform' s j m hm⟩
  -- the clock of `j` does not run at the time `0`, nor when `j` is behind or tied
  set d := TopologicalSpace.denseSeq I
  have hd : Dense (Set.range d) := TopologicalSpace.denseRange_denseSeq I
  have hpt : ∀ a : I, ∀ᵐ s ∂clockMeasure p.2 j, s ≠ a := fun a ↦ by
    refine measure_eq_zero_iff_ae_notMem.1 (?_ : clockMeasure p.2 j {a} = 0)
    rw [← Set.Icc_self, clockMeasure_Icc (hp.2.1 j)]
    simp
  have hbehind : ∀ k, ∀ᵐ s ∂clockMeasure p.2 j, 0 < s → s < 1 → p.1 s k ≤ p.1 s j := fun k ↦ by
    have hnull : ∀ i m l : ℕ, ∀ᵐ s ∂clockMeasure p.2 j, d i < d m → d m ≤ d l →
        (∀ s ∈ Set.Icc (d i) (d l), p.1 s j < p.1 s k) → s ∉ Set.Ioc (d m) (d l) := fun i m l ↦ by
      by_cases hc : d i < d m ∧ d m ≤ d l ∧ ∀ s ∈ Set.Icc (d i) (d l), p.1 s j < p.1 s k
      · refine (measure_eq_zero_iff_ae_notMem.1 ?_).mono fun s hs _ _ _ ↦ hs
        rw [clockMeasure_Ioc (hp.2.1 j), hclock j k i m l hc.1 hc.2.1 hc.2.2]
        simp
      · exact ae_of_all _ fun s h1 h2 h3 ↦ (hc ⟨h1, h2, h3⟩).elim
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun m ↦ ae_all_iff.2 fun l ↦ hnull i m l]
      with s hs h0 h1
    by_contra! hlt
    have hO : {s : I | p.1 s j < p.1 s k} ∈ 𝓝 s :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlt
    obtain ⟨a, b, hab, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨1, h1⟩).1 hO
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hd.exists_between hab.1
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_between hm.1
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hd.exists_between hab.2
    exact hs i m l hi.2 (hm.2.trans hl.1).le
      (fun t ht ↦ hsub ⟨hi.1.trans_le ht.1, ht.2.trans_lt hl.2⟩) ⟨hm.2, hl.1.le⟩
  have htie : ∀ k ≠ j, ∀ᵐ s ∂clockMeasure p.2 j, 0 < s → p.1 s k ≠ p.1 s j := fun k hk ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hlevel j k j (by simp [hk.symm]))]
      with s hs h0 heq
    refine hs ⟨⟨h0, unitInterval.le_one'⟩, ?_⟩
    simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, heq, hp.1]
  filter_upwards [hpt 0, hpt 1, ae_all_iff.2 hbehind, ae_all_iff.2 fun k ↦ ae_all_iff.2 (htie k)]
    with s h0 h1 h2 h3
  have h0' : 0 < s := unitInterval.pos_iff_ne_zero.2 h0
  obtain ⟨m, hm, hmj⟩ := hform s j fun l ↦ h2 l h0' (unitInterval.lt_one_iff_ne_one.2 h1)
  obtain ⟨i, hi⟩ := exists_ne j
  exact ⟨m, _, sub_pos.2 (hmj.lt_of_ne (hm i hi ▸ h3 i hi h0')), hform' s j m hm⟩

end Incognita.P017
