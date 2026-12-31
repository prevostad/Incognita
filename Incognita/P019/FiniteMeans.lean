/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Lift
public import Incognita.ForLML.SequentialLearning.FiniteActions
public import Incognita.P001.ScreenRun
public import Incognita.P004.Counterexample
public import Incognita.P016.LearnerRate
public import Incognita.P019.BlockLeader
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.TruncatedMean

/-! # P019, `prop:free`: arms with finite means

A learner of `𝓜_0` whose expected numbers of pulls of the sub-optimal arms are at most
`w(t) log t`, for a given `w → ∞`, on the grids with bounded ratios, when the laws of the arms only
have finite means.

The learner explores with a target `v n = q(n)² log₂ n`, where `q → ∞` is a slow sequence with
`q² ≤ w / 4`. At the round `n` it pulls the arm with the smallest count if this count is smaller
than `v n`; otherwise it pulls the leader by votes of blocks (`exists_blockLeader`) computed at the
last end `s ≤ n`, with `q(s/2) log₂(s/2)` blocks of `q(s/2)` samples.

* The exploration costs at most `v T + 1` pulls of each arm before `T`, and at `s` every arm has at
  least `v (s/2)` samples, the number that the votes read (`le_pullCount_of_explore`).
* As `q → ∞`, the number of blocks is larger than any multiple of `log s`, hence of the logarithm of
  the next end, the ratios of the grid being bounded: the leader of the round `n` is a given
  sub-optimal arm with probability at most `K² (n + 1)⁻²`, and the sum of these bounds is finite.

The exploration depends on the counts only, so it needs no information on the grid. The paper's
learner uses thinned ends and medians of block means instead.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

section Counting

variable {α Ω : Type*} [DecidableEq α]

/-- **The exploration fills the counts** [INC-P019, proof of Proposition `prop:free`]. Suppose that
at every round `n` either the arm pulled has a count smaller than `v n`, or all the counts are at
least `v n`, with `v` non-decreasing. If the rounds `[S, T)` are more than `K v(T)`, then at `T`
every arm has at least `v S` pulls. -/
lemma le_pullCount_of_explore [Fintype α] {A : ℕ → Ω → α} {ω : Ω} {v : ℕ → ℕ} (hv : Monotone v)
    (h : ∀ n, pullCount A (A n ω) n ω < v n ∨ ∀ c, v n ≤ pullCount A c n ω) {S T : ℕ} (hST : S ≤ T)
    (hlen : Fintype.card α * v T < T - S) (c : α) : v S ≤ pullCount A c T ω := by
  by_contra! hc
  -- all the rounds of `[S, T)` explore, so no count grows beyond `v T`
  have hex (n : ℕ) (hSn : S ≤ n) (hnT : n < T) : pullCount A (A n ω) n ω < v T :=
    ((h n).resolve_right fun hall ↦ absurd (hall c) (not_le.2
      ((pullCount_mono c hnT.le ω).trans_lt (hc.trans_le (hv hSn))))).trans_le (hv hnT.le)
  have hgrow (b : α) : ∀ m, S ≤ m → m ≤ T →
      pullCount A b m ω ≤ max (pullCount A b S ω) (v T) := by
    intro m hSm
    induction m, hSm using Nat.le_induction with
    | base => exact fun _ ↦ le_max_left _ _
    | succ m hSm ih =>
      intro hmT
      rw [pullCount_add_one]
      split_ifs with hb
      · have := hex m hSm hmT
        rw [hb] at this
        exact (Nat.succ_le_of_lt this).trans (le_max_right _ _)
      · exact ih (by omega)
  have h1 : ∑ b, pullCount A b T ω ≤ ∑ b, (pullCount A b S ω + v T) :=
    sum_le_sum fun b _ ↦ (hgrow b T hST le_rfl).trans (max_le (by omega) (by omega))
  rw [sum_add_distrib, sum_pullCount, sum_pullCount, sum_const, card_univ, smul_eq_mul] at h1
  omega

end Counting

section Learner

variable {α : Type*} [Finite α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {K : ℕ}

omit [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- In the array model, the stacks observed in the rounds `< s` of the history are the stacks of the
model, as far as they have been read. -/
lemma histStack_history_eq {A : ℕ → ArrayModel.ProbSpace α ℝ → α}
    {Y : ℕ → ArrayModel.ProbSpace α ℝ → ℝ} {ω : ArrayModel.ProbSpace α ℝ}
    (hY : ∀ t, Y t ω = ω.2 (pullCount A (A t ω) t ω) (A t ω)) {s n : ℕ} (hsn : s ≤ n) {c : α}
    {i : ℕ} (hi : i < pullCount A c s ω) :
    histStack s (history (fun _ _ ↦ ()) A Y n ω) c i = ω.2 i c := by
  have key := P001.tableOf_run (fun c i ↦ ω.2 i c) (fun t ↦ A t ω) s c i
  rw [ite_eq_left (show i < pullCount (fun j (_ : Unit) ↦ A j ω) c s () from hi)] at key
  rw [← key]
  unfold histStack ScreenCore.tableOf
  -- the arms and the rewards of the history are those of the run
  have hact (r : ℕ) (hr : r < s) : (if hr : r < n then
      (history (fun _ _ ↦ ()) A Y n ω ⟨r, hr⟩).action else Classical.arbitrary α) = A r ω := by
    rw [dite_eq_left (hr.trans_le hsn)]
    rfl
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := mem_range.1 hr
  have hcount : pullCount (fun j (_ : Unit) ↦ if hj : j < n then
      (history (fun _ _ ↦ ()) A Y n ω ⟨j, hj⟩).action else Classical.arbitrary α) c r () =
      pullCount (fun j (_ : Unit) ↦ A j ω) c r () := by
    simp only [pullCount_eq_sum]
    exact sum_congr rfl fun j hj ↦ by rw [hact j ((mem_range.1 hj).trans hr')]
  have hrew : LMLExplore.Bandits.histReward (history (fun _ _ ↦ ()) A Y n ω) r =
      ω.2 (pullCount (fun j (_ : Unit) ↦ A j ω) (A r ω) r ()) (A r ω) := by
    rw [LMLExplore.Bandits.histReward_def, dite_eq_left (hr'.trans_le hsn)]
    exact hY r
  beta_reduce
  rw [hact r hr', hcount, hrew]

/-- **The learner** of [INC-P019, Proposition `prop:free`], for a target `v` of the exploration and
a rule `L s` that chooses an arm from the stacks observed at the end `s`. The learner is in `𝓜_0`.
In the array model, almost surely, at every round `n`, with `s` the last end `≤ n`: either the arm
pulled has a count smaller than `v n`, or all the counts are at least `v n` and the arm is `L s X`,
where `X` agrees with the stacks of the model on the samples received before `s`. -/
lemma exists_exploreLeader (e : Fin K ≃ α) (v : ℕ → ℕ) {L : ℕ → (α → ℕ → ℝ) → α}
    (hL : ∀ s, Measurable (L s)) :
    ∃ π : Grid K → Algorithm Unit α ℝ, InfoModel (0 : ℕ∞) π ∧
      ∀ (g : Grid K) (ν : Kernel α ℝ) [IsMarkovKernel ν], ∀ᵐ ω ∂ArrayModel.arrayMeasure ν, ∀ n,
        pullCount (ArrayModel.action (π g)) (ArrayModel.action (π g) n ω) n ω < v n ∨
        (∀ c, v n ≤ pullCount (ArrayModel.action (π g)) c n ω) ∧ ∃ X : α → ℕ → ℝ,
          ArrayModel.action (π g) n ω = L (g.t (g.batchOf n - 1)) X ∧
          ∀ c i, i < pullCount (ArrayModel.action (π g)) c (g.t (g.batchOf n - 1)) ω →
            X c i = ω.2 i c := by
  classical
  let next : ℕ → (n : ℕ) → Hist Unit α ℝ n → α := fun s n h ↦
    if ∃ c, pullCount' n h c < v n then firstArgmax e fun c ↦ -(pullCount' n h c : ℝ)
    else L s (histStack s h)
  have hnext (s n : ℕ) : Measurable (next s n) := by
    have hp (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ pullCount' n h c :=
      measurable_pullCount' n c
    refine Measurable.ite ?_ (measurable_firstArgmax e fun c ↦
      (measurable_from_nat.comp (hp c)).neg) ((hL s).comp (measurable_histStack s))
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun c ↦ measurableSet_lt (hp c) measurable_const
  let π : Grid K → Algorithm Unit α ℝ := fun g ↦ Algorithm.deterministic
    (fun n x ↦ next (g.t (g.batchOf n - 1)) n x.1) fun n ↦ (hnext _ n).comp measurable_fst
  have hpol (g : Grid K) (n : ℕ) (x : Hist Unit α ℝ n × Unit) :
      (π g).policy n x = Measure.dirac (next (g.t (g.batchOf n - 1)) n x.1) := by
    simp [π, Kernel.deterministic_apply]
  refine ⟨π, ⟨fun g n h h' ha hy ↦ ?_, fun g g' ℓ n hg hg' ht ↦ ?_⟩, fun g ν _ ↦ ?_⟩
  · rw [hpol, hpol]
    simp only [next, HY.pullCount'_congr ha, histStack_congr ha hy]
  · ext x : 1
    have hℓ : g.t ℓ = g'.t ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp
      · exact ht ℓ hpos (by simp)
    rw [hpol, hpol, hg, hg', Nat.add_sub_cancel, hℓ]
  · have hrun := (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit (π g)
      ν).action_ae_all_eq_deterministic
    filter_upwards [hrun] with ω hω n
    set A := ArrayModel.action (π g)
    set s := g.t (g.batchOf n - 1)
    set h := history (fun _ _ ↦ ()) A (ArrayModel.reward (π g)) n ω
    have hcount (c : α) : pullCount A c n ω = pullCount' n h c := pullCount_eq_pullCount'
    have hA : A n ω = next s n h := hω n
    by_cases hex : ∃ c, pullCount' n h c < v n
    · left
      obtain ⟨c, hc⟩ := hex
      have hA' : A n ω = firstArgmax e fun c ↦ -(pullCount' n h c : ℝ) := by
        rw [hA]
        exact ite_eq_left ⟨c, hc⟩
      have hmin := firstArgmax_spec e (fun c ↦ -(pullCount' n h c : ℝ)) c
      rw [← hA', neg_le_neg_iff, Nat.cast_le] at hmin
      rw [hcount]
      exact hmin.trans_lt hc
    · right
      refine ⟨fun c ↦ ?_, histStack s h, hA.trans (ite_eq_right hex), fun c i hi ↦ ?_⟩
      · rw [hcount]
        exact not_lt.1 fun hc ↦ hex ⟨c, hc⟩
      · exact histStack_history_eq (fun t ↦ congrFun (ArrayModel.reward_eq (π g) t) ω)
          (g.t_batchOf_sub_one_le n) hi

end Learner

section Numbers

/-- `⌊log₂ s⌋ ≤ 2 log s`. -/
private lemma natLog_two_le_two_mul_log (s : ℕ) : (Nat.log 2 s : ℝ) ≤ 2 * Real.log s := by
  have h1 := Real.natLog_le_logb s 2
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))] at h1
  have h2 := Real.log_two_gt_d9
  push_cast at h1
  nlinarith [(Nat.cast_nonneg (Nat.log 2 s) : (0 : ℝ) ≤ _)]

/-- The length of the rounds `[s/2, s)` is larger than `K q² log₂ s`, for `s` large, if
`q ≤ log₂ s`. -/
lemma eventually_mul_lt_sub_half (K : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ q : ℕ, q ≤ Nat.log 2 s →
    K * (q ^ 2 * Nat.log 2 s) < s - s / 2 := by
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 3)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.def (show (0 : ℝ) < 1 / (32 * (K + 1)) by positivity),
    eventually_ge_atTop 1] with s hs hs1 q hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hl0 : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl0 3),
    abs_of_nonneg hs0.le] at hs
  have hlg := natLog_two_le_two_mul_log s
  have h3 : ((K * (q ^ 2 * Nat.log 2 s) : ℕ) : ℝ) ≤ s / 4 := by
    have h4 : ((K * (q ^ 2 * Nat.log 2 s) : ℕ) : ℝ) ≤ K * (2 * Real.log s) ^ 3 := by
      push_cast
      have hq' : (q : ℝ) ≤ Nat.log 2 s := by exact_mod_cast hq
      rw [show (2 * Real.log s) ^ 3 = (2 * Real.log s) ^ 2 * (2 * Real.log s) by ring]
      gcongr
      exact hq'.trans hlg
    have h5 : (K + 1 : ℝ) * Real.log s ^ 3 ≤ s / 32 := by
      calc (K + 1 : ℝ) * Real.log s ^ 3 ≤ (K + 1) * (1 / (32 * (K + 1)) * s) := by gcongr
        _ = s / 32 := by field_simp
    have h6 : 0 ≤ Real.log s ^ 3 := pow_nonneg hl0 3
    calc ((K * (q ^ 2 * Nat.log 2 s) : ℕ) : ℝ) ≤ K * (2 * Real.log s) ^ 3 := h4
      _ ≤ 8 * ((K + 1 : ℝ) * Real.log s ^ 3) := by nlinarith
      _ ≤ s / 4 := by linarith
  have h7 : 4 * (K * (q ^ 2 * Nat.log 2 s)) ≤ s := by
    have : (4 : ℝ) * ((K * (q ^ 2 * Nat.log 2 s) : ℕ) : ℝ) ≤ s := by linarith
    exact_mod_cast this
  omega

/-- On a grid with ratios at most `x` from some rank on, a round `n` after the end `s = t_ℓ` and
before the next one satisfies `n + 1 ≤ 2 ^ (3 x log₂(s/2))`. -/
lemma add_one_le_two_pow {K : ℕ} (g : Grid K) {x ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hx : g.ratio (ℓ + 1) ≤ x) (hn : n < g.t (ℓ + 1)) (hs : 1 ≤ Nat.log 2 (g.t ℓ / 2)) :
    n + 1 ≤ 2 ^ (3 * x * Nat.log 2 (g.t ℓ / 2)) := by
  set s := g.t ℓ
  set k := Nat.log 2 (s / 2)
  have h1 : s ≤ 2 ^ (3 * k) := by
    have h2 : s / 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h3 : s < 2 ^ (k + 2) := by
      rw [pow_succ]
      omega
    exact h3.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hL := g.logEnd_pos hℓ
  have hs0 : (0 : ℝ) < s := by
    have := g.two_le_t hℓ
    exact_mod_cast (show 0 < s by omega)
  have ht0 : (0 : ℝ) < g.t (ℓ + 1) := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have h4 : Real.log (g.t (ℓ + 1)) ≤ x * Real.log s := by
    rw [g.ratio_of_two_le (by omega), Nat.add_sub_cancel, div_le_iff₀ hL] at hx
    exact hx
  have h5 : (g.t (ℓ + 1) : ℝ) ≤ (s : ℝ) ^ x := by
    rw [← Real.log_le_log_iff ht0 (pow_pos hs0 x), Real.log_pow]
    exact h4
  calc n + 1 ≤ g.t (ℓ + 1) := hn
    _ ≤ s ^ x := by exact_mod_cast h5
    _ ≤ (2 ^ (3 * k)) ^ x := Nat.pow_le_pow_left h1 x
    _ = 2 ^ (3 * x * k) := by rw [← pow_mul]; congr 1; ring

end Numbers

section Proof

/-- **The errors of the leader** [INC-P019, proof of Proposition `prop:free`]. On a grid with
bounded ratios, if the rule `L H M` chooses the arm `a` with probability at most `C 4⁻ᴹ` for `H`
large, and `q → ∞`, then the leader of the round `n`, computed at the last end `s ≤ n` with
`M = q(s/2) log₂(s/2)` blocks of `H = q(s/2)` samples, is `a` with probability at most
`C (n + 1)⁻²`, for `n` large. -/
lemma eventually_streamMeasure_leader_le {α : Type*} [MeasurableSpace α] {K : ℕ} (g : Grid K)
    (hg : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {ν : Kernel α ℝ}
    {L : ℕ → ℕ → (α → ℕ → ℝ) → α} {a : α} {C : ℝ≥0∞}
    (hL : ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, streamMeasure ν {x | L H M (fun c i ↦ x i c) = a} ≤
      C * (4⁻¹ : ℝ≥0∞) ^ M) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) :
    ∀ᶠ n : ℕ in atTop, streamMeasure ν {x | L (q (g.t (g.batchOf n - 1) / 2))
      (q (g.t (g.batchOf n - 1) / 2) * Nat.log 2 (g.t (g.batchOf n - 1) / 2))
      (fun c i ↦ x i c) = a} ≤ C * ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ := by
  obtain ⟨X, hX⟩ := hg
  obtain ⟨x, hx⟩ := exists_nat_ge X
  -- the last end before the round `n` tends to infinity
  have hb : Tendsto (fun n ↦ g.batchOf n - 1) atTop atTop := tendsto_atTop.2 fun ℓ ↦ by
    filter_upwards [eventually_ge_atTop (g.t ℓ)] with n hn
    have := g.strictMono.lt_iff_lt.1 (hn.trans_lt (g.lt_t_batchOf n))
    omega
  have hs : Tendsto (fun n ↦ g.t (g.batchOf n - 1) / 2) atTop atTop :=
    (Nat.tendsto_div_const_atTop two_ne_zero).comp (g.strictMono.tendsto_atTop.comp hb)
  filter_upwards [(hq.comp hs).eventually hL, (hq.comp hs).eventually_ge_atTop (3 * x),
    hs.eventually_ge_atTop 2, hb.eventually_ge_atTop 1,
    hb.eventually ((tendsto_add_atTop_nat 1).eventually hX)] with n h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h1 h2
  refine (h1 _).trans (mul_le_mul_right ?_ C)
  set ℓ := g.batchOf n - 1
  set k := Nat.log 2 (g.t ℓ / 2)
  have hk : 1 ≤ k := Nat.log_pos (by norm_num) h3
  have hn : n < g.t (ℓ + 1) := by
    have := g.one_le_batchOf n
    rw [show ℓ + 1 = g.batchOf n by omega]
    exact g.lt_t_batchOf n
  have h6 : n + 1 ≤ 2 ^ (q (g.t ℓ / 2) * k) :=
    (add_one_le_two_pow g h4 (h5.trans hx) hn hk).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right k h2))
  have h7 : (n : ℝ) + 1 ≤ 2 ^ (q (g.t ℓ / 2) * k) := by exact_mod_cast h6
  have h8 : (4⁻¹ : ℝ≥0∞) ^ (q (g.t ℓ / 2) * k) =
      ENNReal.ofReal (((2 : ℝ) ^ (q (g.t ℓ / 2) * k)) ^ 2)⁻¹ := by
    have h9 : (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal 4⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [h9, ← ENNReal.ofReal_pow (by norm_num), pow_right_comm, ← inv_pow]
    norm_num
  rw [h8]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- [INC-P019, Proposition `prop:free`] Let `w : [1, ∞) → (0, ∞)` tend to infinity. There is a
learner in `𝓜_0` such that, for every grid with bounded ratios, every instance `ν` of probability
measures with finite means and every sub-optimal arm `a`, `E_ν[N_a(t)] ≤ w(t) log t` for every `t`
large enough. -/
theorem finite_means {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {w : ℝ → ℝ}
    (_hw : ∀ t, 1 ≤ t → 0 < w t) (hw' : Tendsto w atTop atTop) :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (0 : ℕ∞) π ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
          ν ∈ productClass (fun _ ↦ {P | IsProbabilityMeasure P ∧ Integrable id P}) →
            ∀ a : α, 0 < gap ν a →
              ∀ᶠ t : ℕ in atTop, ∫ ω, (pullCount IT.action a t ω : ℝ)
                ∂(trajMeasure (π g) (Environment.bandit ν)) ≤ w t * Real.log t := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hwn : Tendsto (fun n : ℕ ↦ w n) atTop atTop := hw'.comp tendsto_natCast_atTop_atTop
  -- the slow sequence, below `√(w / 4)` and `log₂`
  have hf : Tendsto (fun n : ℕ ↦ min (√(w n / 4)) (Nat.log 2 n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ √(w n / 4)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hwn.atTop_div_const (by norm_num))
    have h2 : Tendsto (fun n : ℕ ↦ (Nat.log 2 n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_natLog_two_atTop
    exact tendsto_atTop.2 fun b ↦ by
      filter_upwards [h1.eventually_ge_atTop b, h2.eventually_ge_atTop b] with n using le_min
  obtain ⟨q, hqm, hq, hqf⟩ := P016.exists_monotone_tendsto_eventually
    fun i ↦ hf.eventually_ge_atTop (i : ℝ)
  let v : ℕ → ℕ := fun n ↦ q n ^ 2 * Nat.log 2 n
  have hv : Monotone v := fun m n hmn ↦
    Nat.mul_le_mul (Nat.pow_le_pow_left (hqm hmn) 2) (Nat.log_mono_right hmn)
  obtain ⟨L, hLm, hLc, hLp⟩ := exists_blockLeader (α := α)
  let R : ℕ → (α → ℕ → ℝ) → α := fun s ↦ L (q (s / 2)) (q (s / 2) * Nat.log 2 (s / 2))
  obtain ⟨π, hπ, hrun⟩ := exists_exploreLeader (Fintype.equivFin α).symm v
    (L := R) fun s ↦ hLm _ _
  refine ⟨π, hπ, fun g hg ν _ hν a ha ↦ ?_⟩
  -- the errors of the leader have a finite sum
  let C : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞) ^ 2
  let u : ℕ → ℝ≥0∞ := fun n ↦ C * ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹
  have hu : ∑' n, u n ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ?_
    have hsum : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
      have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
      simpa using this
    exact hsum.tsum_ofReal_ne_top
  let B : ℕ → Set (ArrayModel.ProbSpace α ℝ) := fun n ↦
    {ω | R (g.t (g.batchOf n - 1)) (fun c i ↦ ω.2 i c) = a}
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    ((hLm _ _).comp (by fun_prop :
      Measurable fun ω : ArrayModel.ProbSpace α ℝ ↦ fun c i ↦ ω.2 i c)) (measurableSet_singleton a)
  have hPB : ∀ᶠ n in atTop, ArrayModel.arrayMeasure ν (B n) ≤ u n := by
    filter_upwards [eventually_streamMeasure_leader_le g hg (hLp ν (fun c ↦ (hν c).2) a ha) hq]
      with n hn
    refine le_trans (le_of_eq ?_) hn
    have hm : MeasurableSet {x : ℕ → α → ℝ |
        R (g.t (g.batchOf n - 1)) (fun c i ↦ x i c) = a} :=
      ((hLm _ _).comp (by fun_prop : Measurable fun (x : ℕ → α → ℝ) c i ↦ x i c))
        (measurableSet_singleton a)
    exact measurePreserving_snd.measure_preimage hm.nullMeasurableSet
  -- from some round on, the leader reads the stacks of the model
  have hs : Tendsto (fun n ↦ g.t (g.batchOf n - 1)) atTop atTop := tendsto_atTop.2 fun b ↦ by
    filter_upwards [eventually_ge_atTop (g.t b)] with n hn
    have h1 := g.strictMono.lt_iff_lt.1 (hn.trans_lt (g.lt_t_batchOf n))
    exact (g.le_t b).trans (g.strictMono.monotone (by omega))
  have hqlog : ∀ᶠ n in atTop, q n ≤ Nat.log 2 n := hqf.mono fun n hn ↦ by
    exact_mod_cast hn.trans (min_le_right _ _)
  have hfill := hs.eventually ((eventually_mul_lt_sub_half (Fintype.card α)).and hqlog)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hPB.and hfill)
  have herr : ∀ᵐ ω ∂ArrayModel.arrayMeasure ν, ∀ n, n₀ ≤ n → ∀ V, v n ≤ V →
      ArrayModel.action (π g) n ω = a → V < pullCount (ArrayModel.action (π g)) a n ω →
        ω ∈ B n := by
    filter_upwards [hrun g ν] with ω hω n hn V hV hA hN
    obtain ⟨-, hlen, hlog⟩ := hn₀ n hn
    rcases hω n with h1 | ⟨-, X, hX, hXω⟩
    · rw [hA] at h1
      omega
    · set s := g.t (g.batchOf n - 1)
      have hcount (c : α) : v (s / 2) ≤ pullCount (ArrayModel.action (π g)) c s ω :=
        le_pullCount_of_explore hv (fun m ↦ (hω m).imp_right And.left) (Nat.div_le_self s 2)
          (hlen (q s) hlog) c
      change R s (fun c i ↦ ω.2 i c) = a
      rw [← hA, hX]
      refine hLc _ _ _ _ fun c i hi ↦ (hXω c i (lt_of_lt_of_le ?_ (hcount c))).symm
      calc i < q (s / 2) * Nat.log 2 (s / 2) * q (s / 2) := hi
        _ = v (s / 2) := by simp only [v]; ring
  -- conclusion
  set D : ℝ := 1 + n₀ + (∑' n, u n).toReal
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hqf, hwn.eventually_ge_atTop (2 * D), hwn.eventually_ge_atTop 0,
    hlogT.eventually_ge_atTop 1] with T h1 h2 h3 h4
  rw [P004.integral_pullCount_eq_arrayMeasure]
  have hint := integral_pullCount_le_add_tsum (P := ArrayModel.arrayMeasure ν)
    (ArrayModel.measurable_action (π g)) (a := a) hBm hu (n₀ := n₀) (T := T) (V := v T)
    (fun n hn ↦ (hn₀ n hn).1)
    (herr.mono fun ω hω n hn hnT hA hN ↦ hω n hn (v T) (hv hnT.le) hA hN)
  have hq2 : (q T : ℝ) ^ 2 ≤ w T / 4 := by
    calc (q T : ℝ) ^ 2 ≤ √(w T / 4) ^ 2 := by
          gcongr
          exact h1.trans (min_le_left _ _)
      _ = w T / 4 := Real.sq_sqrt (by linarith)
  have hvT : (v T : ℝ) ≤ w T / 4 * (2 * Real.log T) := by
    simp only [v]
    push_cast
    gcongr
    exact natLog_two_le_two_mul_log T
  have hDw : D ≤ w T / 2 * Real.log T := by nlinarith
  calc ∫ ω, (pullCount (ArrayModel.action (π g)) a T ω : ℝ) ∂ArrayModel.arrayMeasure ν
    _ ≤ v T + D := by
      simp only [D]
      linarith
    _ ≤ w T * Real.log T := by linarith

end Proof

end Incognita.P019
