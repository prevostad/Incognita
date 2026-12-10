/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.BatchedBandits.HY.InfoModel
public import Incognita.BatchedBandits.Instances

/-! # P006, `prop:witnesses`(c)–(e): the example learners

Proofs of three frozen statements of [INC-P006, Proposition `prop:witnesses`], each with exactly
the type of `Incognita.Statements.P006.<name>`:

* (c) `witnesses_batched`: `RR` and `Const_c` are batched on every grid, `FL^g` is batched on `g`
  and does not ignore the rewards at the round `t 1`, `React` is batched on no grid;
* (d) `witnesses_infoModel`: `FL ∈ 𝓜_0`, `Const_c ∈ 𝓜_0`, `Par^{(k)} ∈ 𝓜_{k+1} \ 𝓜_k`;
* (e) `witnesses_consistency`: `Const_c` is consistent at the batch ends on `𝒫_c`, and neither
  `Const_c` nor `RR` is consistent at the batch ends on `𝒫`.

`FL^g` reads the history only through P000's pseudo-means `HY.pseudoMean 0 h (t ℓ)` frozen at the
end `t ℓ` of the previous batch (`HY.pseudoMean_congr`), and the grid only through `t 1` and
`t ℓ`. `RR` pulls `c_{j+1}` at every round `n ≡ j (mod K)`, so `N_{c_{j+1}}(t) ≥ ⌊t / K⌋` and
`E[N_c(t ℓ)] / t ℓ ≥ 1 / (2K)` for `t ℓ ≥ 2K`, on any instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped Topology

namespace Incognita.P006

open Incognita.BatchedBandits


/-! ### `RR` and `FL^g` are batched -/

section Batched

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Nonempty α]


omit [DecidableEq α] [MeasurableSingletonClass α] in
/-- `RR` ignores the rewards, hence is batched on every grid. -/
lemma isBatched_roundRobinAlg {K' : ℕ} (e : Fin (Fintype.card α) ≃ α) (g : Grid K') :
    IsBatched (roundRobinAlg e) g :=
  isBatched_of_forall_seesRewardsUpTo_zero
    (fun n _ _ _ _ ↦ by rw [roundRobinAlg_policy, roundRobinAlg_policy]) g

/-- `FL^g` is batched on `g`: during batch `ℓ + 1` it reads the rewards of the rounds `< t ℓ`
only. -/
lemma isBatched_frozenLeaderAlg {K' : ℕ} (e : Fin (Fintype.card α) ≃ α) (g : Grid K') :
    IsBatched (frozenLeaderAlg e g) g := by
  intro n h h' ha hy
  rw [frozenLeaderAlg_policy, frozenLeaderAlg_policy]
  congr 1
  unfold frozenLeaderArm
  split_ifs
  · rfl
  · congr 1
    funext c
    exact HY.pseudoMean_congr ha hy le_rfl 0 c

/-- `FL^g` does not ignore the rewards at the round `t 1` (the paper's round `t_1 + 1`): after
`t 1` pulls of `c_2` with reward `1` it pulls `c_2`, after `t 1` pulls of `c_2` with reward `0` it
pulls `c_1` (the first maximiser of the zero means). -/
lemma not_seesRewardsUpTo_zero_frozenLeaderAlg (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α)) :
    ¬ SeesRewardsUpTo (frozenLeaderAlg e g) (g.t 1) 0 := by
  intro hs
  set c₁ := e ⟨0, by omega⟩
  set c₂ := e ⟨1, by omega⟩
  have hc : c₁ ≠ c₂ := fun h ↦ by simpa using e.injective h
  have hb : g.batchOf (g.t 1) - 1 = 1 := by
    have : g.batchOf (g.t 1) = 1 + 1 :=
      g.batchOf_eq_iff.mpr ⟨le_rfl, g.strictMono (Nat.lt_succ_self 1)⟩
    omega
  have ht1 : 0 < g.t 1 := by have := g.two_le_t_one; omega
  -- the frozen means after `t 1` pulls of `c₂` with reward `y`
  have hmean : ∀ (y : ℝ) (c : α),
      HY.pseudoMean 0 (fun _ : Fin (g.t 1) ↦ ((), c₂, y)) (g.t 1) c = if c = c₂ then y else 0 := by
    intro y c
    simp only [HY.pseudoMean, HY.ind, HY.count, Fin.is_lt, true_and, Round.action_mk,
      Round.feedback_mk, add_zero]
    by_cases hc₂ : c₂ = c
    · subst hc₂
      simp only [↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, smul_eq_mul, mul_one]
      field_simp
    · simp [hc₂, Ne.symm hc₂]
  have h1 : frozenLeaderArm e g (g.t 1) (fun _ ↦ ((), c₂, 1)) = c₂ := by
    simp only [frozenLeaderArm, lt_irrefl, ↓reduceIte, hb]
    exact firstArgmax_eq_of_lt e fun b hb' ↦ by simp [hmean, hb']
  have h0 : frozenLeaderArm e g (g.t 1) (fun _ ↦ ((), c₂, 0)) = c₁ := by
    simp only [frozenLeaderArm, lt_irrefl, ↓reduceIte, hb]
    refine (firstArgmax_eq_iff e _ _).mpr ⟨fun j ↦ by simp [hmean], fun j hj ↦ ?_⟩
    simp only [c₁, Equiv.symm_apply_apply] at hj
    exact absurd hj (Fin.not_lt_zero j)
  have := hs (fun _ ↦ ((), c₂, 1)) (fun _ ↦ ((), c₂, 0)) (fun _ ↦ rfl)
    (fun i hi ↦ absurd hi (Nat.not_lt_zero _))
  rw [frozenLeaderAlg_policy, frozenLeaderAlg_policy, h1, h0] at this
  exact hc (dirac_eq_dirac_iff.mp this).symm

end Batched

/-- [INC-P006, Proposition `prop:witnesses`(c)] `RR` and `Const_c` are batched on every grid;
`FL^g` is batched on `g` and does not ignore the rewards at the round `t 1`; `React(c_1, c_2)` is
batched on no grid. -/
theorem witnesses_batched {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.roundRobinAlg e) g) ∧
      (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        Incognita.BatchedBandits.IsBatched
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c) :
            Learning.Algorithm Unit α ℝ) g) ∧
      (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Incognita.BatchedBandits.IsBatched (Incognita.BatchedBandits.frozenLeaderAlg e g) g ∧
          ¬ Incognita.BatchedBandits.SeesRewardsUpTo
            (Incognita.BatchedBandits.frozenLeaderAlg e g) (g.t 1) 0) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ¬ Incognita.BatchedBandits.IsBatched
          (Incognita.BatchedBandits.reactAlg (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
            (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩)) g :=
  ⟨isBatched_roundRobinAlg e, fun c g ↦ isBatched_const _ g,
    fun g ↦ ⟨isBatched_frozenLeaderAlg e g, not_seesRewardsUpTo_zero_frozenLeaderAlg hK e g⟩,
    not_isBatched_reactAlg fun h ↦ by simpa using e.injective h⟩

/-! ### `FL ∈ 𝓜_0` -/

section InfoModel

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Nonempty α]


/-- `FL = (FL^g)_g ∈ 𝓜_0`: during batch `ℓ + 1`, `FL^g` depends on the grid only through `t 1`
and `t ℓ` when `ℓ ≥ 1`, and not at all when `ℓ = 0`. -/
lemma infoModel_frozenLeaderAlg (e : Fin (Fintype.card α) ≃ α) :
    InfoModel (0 : ℕ∞) (fun g : Grid (Fintype.card α) ↦ frozenLeaderAlg e g) := by
  refine ⟨fun g ↦ isBatched_frozenLeaderAlg e g, ?_⟩
  intro g g' ℓ n hg hg' ht
  ext x : 1
  simp only [frozenLeaderAlg_policy]
  congr 1
  unfold frozenLeaderArm
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h1 := (g.batchOf_eq_iff.mp hg).2
    have h2 := (g'.batchOf_eq_iff.mp hg').2
    rw [zero_add] at h1 h2
    simp [h1, h2]
  · have hℓ' : ((ℓ : ℕ) : ℕ∞) ≤ ℓ + (0 : ℕ∞) := by simp
    rw [ht 1 le_rfl (by simpa using (show (1 : ℕ∞) ≤ ℓ by exact_mod_cast hℓ)), hg, hg',
      Nat.add_sub_cancel, ht ℓ hℓ hℓ']

end InfoModel

/-- [INC-P006, Proposition `prop:witnesses`(d)] `FL ∈ 𝓜_0`; `(Const_c)_g ∈ 𝓜_0`;
`Par^{(k)} ∈ 𝓜_{k+1}` and `Par^{(k)} ∉ 𝓜_k`. -/
theorem witnesses_infoModel {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    Incognita.BatchedBandits.InfoModel 0
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.frozenLeaderAlg e g) ∧
      (∀ c : α, Incognita.BatchedBandits.InfoModel 0
        (fun _ : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c) :
            Learning.Algorithm Unit α ℝ))) ∧
      ∀ k : ℕ,
        Incognita.BatchedBandits.InfoModel ((k + 1 : ℕ) : ℕ∞)
            (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
              (Incognita.BatchedBandits.parityAlg k
                (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
                (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g : Learning.Algorithm Unit α ℝ)) ∧
          ¬ Incognita.BatchedBandits.InfoModel (k : ℕ∞)
            (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
              (Incognita.BatchedBandits.parityAlg k
                (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
                (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g :
                Learning.Algorithm Unit α ℝ)) :=
  ⟨infoModel_frozenLeaderAlg e, fun c ↦ infoModel_const _ 0,
    fun k ↦ ⟨infoModel_parityAlg k _ _,
      not_infoModel_parityAlg k fun h ↦ by simpa using e.injective h⟩⟩

/-! ### Consistency at the batch ends -/

section Consistency

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Nonempty α]


omit [DecidableEq α] [Nonempty α] in
/-- With at least two arms, every arm `c` is suboptimal in some instance of `𝒫`: the Bernoulli
instance with mean `0` at `c` and `1 / 2` elsewhere. -/
lemma exists_mem_unitBandits_gap_pos (hK : 2 ≤ Fintype.card α) (c : α) :
    ∃ ν ∈ unitBandits α, 0 < gap ν c := by
  classical
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
  let p : α → unitInterval := fun a ↦ if a = c then 0 else ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨LMLExplore.Bandits.bernoulliBandit p,
    bernoulliBandit_mem_unitBandits_of_lt_one p fun a ↦ ?_, ?_⟩
  · simp only [p]
    split_ifs <;> norm_num
  · have h1 : (1 / 2 : ℝ) ≤ ⨆ a, (LMLExplore.Bandits.bernoulliBandit p a)[id] := by
      refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove b)
      simp [p, hb]
    rw [gap, LMLExplore.Bandits.integral_id_bernoulliBandit, show (p c : ℝ) = 0 by simp [p],
      sub_zero]
    exact lt_of_lt_of_le (by norm_num) h1

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Along a run of `RR`, the arm `c_{j+1}` is pulled at least `⌊t / K⌋` times in the rounds
`< t`: once in every block of `K` rounds. -/
lemma div_card_le_pullCount_of_roundRobin (e : Fin (Fintype.card α) ≃ α)
    {ω : ℕ → Round Unit α ℝ} (hω : ∀ n, IT.action n ω = roundRobinArm e n)
    (j : Fin (Fintype.card α)) (t : ℕ) :
    t / Fintype.card α ≤ pullCount IT.action (e j) t ω := by
  have hq : ∀ q, q ≤ pullCount IT.action (e j) (q * Fintype.card α) ω := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hround : IT.action (q * Fintype.card α + j) ω = e j := by
        rw [hω, roundRobinArm]
        congr
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have h1 := pullCount_mono (A := IT.action) (e j)
        (show q * Fintype.card α ≤ q * Fintype.card α + j by omega) ω
      have h2 : pullCount IT.action (e j) (q * Fintype.card α + j + 1) ω =
          pullCount IT.action (e j) (q * Fintype.card α + j) ω + 1 := by
        simp [pullCount_add_one, hround]
      have h3 := pullCount_mono (A := IT.action) (e j)
        (show q * Fintype.card α + j + 1 ≤ (q + 1) * Fintype.card α by
          rw [Nat.succ_mul]; have := j.isLt; omega) ω
      omega
  exact (hq (t / Fintype.card α)).trans
    (pullCount_mono (A := IT.action) _ (Nat.div_mul_le_self t _) ω)

/-- Under `RR`, on any instance, `E[N_{c_{j+1}}(t)] ≥ ⌊t / K⌋`. -/
lemma integral_pullCount_roundRobinAlg_ge (e : Fin (Fintype.card α) ≃ α) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (j : Fin (Fintype.card α)) (t : ℕ) :
    ((t / Fintype.card α : ℕ) : ℝ) ≤ ∫ ω, (pullCount IT.action (e j) t ω : ℝ)
      ∂(trajMeasure (roundRobinAlg e) (Environment.bandit ν)) := by
  have hae : ∀ᵐ ω ∂(trajMeasure (roundRobinAlg e) (Environment.bandit ν)),
      ∀ n, IT.action n ω = roundRobinArm e n :=
    (IT.isAlgEnvSeq_trajMeasure (roundRobinAlg e)
      (Environment.bandit ν)).action_ae_all_eq_deterministic
  calc ((t / Fintype.card α : ℕ) : ℝ)
      = ∫ _, ((t / Fintype.card α : ℕ) : ℝ)
          ∂(trajMeasure (roundRobinAlg e) (Environment.bandit ν)) := by simp
    _ ≤ _ := by
      refine integral_mono_ae (integrable_const _)
        (integrable_pullCount (fun n ↦ IT.measurable_action n) _ t) ?_
      filter_upwards [hae] with ω hω
      exact_mod_cast div_card_le_pullCount_of_roundRobin e hω j t

/-- `RR` is not consistent at the batch ends of any grid on `𝒫`: on an instance where `c_1` is
suboptimal, `E[N_{c_1}(t ℓ)] / t ℓ ≥ 1 / (2K)` as soon as `t ℓ ≥ 2K`. -/
lemma not_isConsistentAtBatchEnds_roundRobinAlg (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α)) :
    ¬ IsConsistentAtBatchEnds (roundRobinAlg e) g (unitBandits α) := by
  intro h
  have hKpos : 0 < Fintype.card α := by omega
  obtain ⟨ν, hν, hgap⟩ := exists_mem_unitBandits_gap_pos hK (e ⟨0, hKpos⟩)
  have := isMarkovKernel_of_mem_unitBandits hν
  have hlim := h ν hν _ hgap 1 one_pos
  have hN := integral_pullCount_roundRobinAlg_ge e ν ⟨0, hKpos⟩
  have hge : ∀ᶠ ℓ in atTop, (1 / (2 * Fintype.card α) : ℝ) ≤
      (∫ ω, (pullCount IT.action (e ⟨0, hKpos⟩) (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (roundRobinAlg e) (Environment.bandit ν))) / (g.t ℓ : ℝ) ^ (1 : ℝ) := by
    filter_upwards [g.strictMono.tendsto_atTop.eventually_ge_atTop (2 * Fintype.card α)]
      with ℓ hℓ
    rw [Real.rpow_one]
    have htpos : (0 : ℝ) < g.t ℓ := by exact_mod_cast (show 0 < g.t ℓ by omega)
    rw [le_div_iff₀ htpos]
    refine le_trans ?_ (hN _)
    have hdiv : g.t ℓ ≤ g.t ℓ / Fintype.card α * (2 * Fintype.card α) := by
      have h1 := Nat.div_add_mod (g.t ℓ) (Fintype.card α)
      have h2 := Nat.mod_lt (g.t ℓ) hKpos
      have h3 : g.t ℓ / Fintype.card α * (2 * Fintype.card α) =
          2 * (Fintype.card α * (g.t ℓ / Fintype.card α)) := by ring
      omega
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    exact_mod_cast hdiv
  have h0 := ge_of_tendsto hlim hge
  have : (0 : ℝ) < 1 / (2 * Fintype.card α) := by positivity
  linarith

end Consistency

/-- [INC-P006, Proposition `prop:witnesses`(e)] `Const_c` is consistent at the batch ends of every
grid on `𝒫_c`; on every grid, neither `Const_c` nor `RR` is consistent at the batch ends on
`𝒫`. -/
theorem witnesses_consistency {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c)) g
          {ν | ν ∈ Incognita.BatchedBandits.unitBandits α ∧ Bandits.gap ν c = 0}) ∧
      (∀ (c : α) (g : Incognita.BatchedBandits.Grid (Fintype.card α)),
        ¬ Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c)) g
          (Incognita.BatchedBandits.unitBandits α)) ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ¬ Incognita.BatchedBandits.IsConsistentAtBatchEnds
          (Incognita.BatchedBandits.roundRobinAlg e) g
          (Incognita.BatchedBandits.unitBandits α) := by
  refine ⟨fun c g ↦ (isConsistentAtBatchEnds_const c g).mono fun ν hν ↦ hν.2, fun c g ↦ ?_,
    not_isConsistentAtBatchEnds_roundRobinAlg hK e⟩
  obtain ⟨ν, hν, hgap⟩ := exists_mem_unitBandits_gap_pos hK c
  have := isMarkovKernel_of_mem_unitBandits hν
  exact not_isConsistentAtBatchEnds_const hν hgap g

end Incognita.P006
