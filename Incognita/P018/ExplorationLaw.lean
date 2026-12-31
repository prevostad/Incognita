/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationEnd
public import Incognita.TransferBandits.PlanTestCommitMeasurable
import Incognita.P001.CoreLaw
import Incognita.P001.LocalGaussianTendsto
import Incognita.P010.StackModel
import Incognita.P018.LaplaceExp
import Incognita.TransferBandits.Wald

/-! # P018: the law of the exploration of `Plan-Test-Commit`, for fixed prior data

Steps 2 and 3 of the proof of [INC-P018, lem:risk], given the prior data: the prior evidence is a
fixed function `γ`, and the stacks of the arms are random.

## Main statements

* `setLIntegral_exp_laplaceEvidence_le`, `setLIntegral_shift_eq`: the evidence, and the part of the
  stacks not read, at the last state `F` of an exploration, for any learner.
* `exists_lastState`: the last state of the exploration, as a measurable function of the stacks.
* `mul_measure_wrong_commitment_le`: a wrong commitment has probability at most `e^{γ(θ)} / T`.
* `lintegral_ucb_eq`: the regret of UCB1 in the stack model is that of LML's trajectories.
* `setLIntegral_fallback_le`: the regret on the event that the learner plays UCB1. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (ucbArm ucbAlg)

open scoped ENNReal NNReal

namespace Incognita.P018

/-- The regret is a measurable function of the history. -/
@[fun_prop]
lemma measurable_onlineRegret {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Kernel α ℝ) (T : ℕ) :
    Measurable (onlineRegret ν : (Fin T → α × ℝ) → ℝ) :=
  Finset.measurable_fun_sum _ fun k _ ↦
    (measurable_from_nat.comp (measurable_onlineCount k)).const_mul _

/-- In the stack model, the mean regret of UCB1 is that of LML's trajectories: the case of UCB1 in
`Incognita.P001.regret_eq_lintegral_stack`. -/
lemma lintegral_ucb_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : Fin (Fintype.card α) ≃ α) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (onlineRegret ν (stackHist (fun n h ↦ ucbArm e n (pairsHist h)) X n))
        ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) =
      ENNReal.ofReal (∫ ω, regret ν IT.action n ω
        ∂(trajMeasure (ucbAlg e) (Environment.bandit ν))) := by
  have hf : ∀ n, Measurable fun h : Fin n → α × ℝ ↦ ucbArm e n (pairsHist h) := fun n ↦
    (BatchedBandits.measurable_ucbArm e n).comp (measurable_pairsHist n)
  refine Eq.trans ?_ (P001.regret_eq_lintegral_stack (X := id) measurable_id Measure.map_id n hf
    (v := fun X s ↦ ucbArm e s (pairsHist (stackHist (fun n h ↦ ucbArm e n (pairsHist h)) X s)))
      fun _ _ ↦ rfl).2.symm
  exact lintegral_congr fun X ↦ by simp only [onlineRegret, onlineCount_stackHist_eq_pullCount]

section Stopped

variable {α σ : Type*} [Fintype α] [MeasurableSpace α] [Countable σ] {ν : Kernel α ℝ}
  [IsMarkovKernel ν] {F : (α → ℕ → ℝ) → σ} {c : σ → α → ℕ}

/-- [INC-P018, Lemma `lem:laplace`(b)] **The evidence against the true laws at a stopping time**, on
an event that depends on the last state only. -/
lemma setLIntegral_exp_laplaceEvidence_le (hν : ∀ k, ∀ᵐ x ∂(ν k), x ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ s, MeasurableSet (F ⁻¹' {s}))
    (hcongr : ∀ X X', (∀ a, ∀ l < c (F X) a, X' a l = X a l) → F X' = F X) (W : Set σ) {h : ℕ}
    (hh : 1 ≤ h) (m : ℕ) :
    ∫⁻ X in F ⁻¹' W, EReal.exp (∑ k, laplaceEvidence h (min (c (F X) k) m) (fun i ↦ X k i) (ν k))
      ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) ≤ 1 := by
  classical
  set μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k with hμ
  have hm : ∀ V : Set σ, MeasurableSet (F ⁻¹' V) := fun V ↦ by
    rw [← Set.biUnion_of_singleton V, Set.preimage_iUnion₂]
    exact .biUnion V.to_countable fun s _ ↦ hF s
  have hcoord : ∀ k i, MeasurePreserving (fun X : α → ℕ → ℝ ↦ X k i) μ (ν k) :=
    fun k i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν k) i).comp
      (measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) k)
  refine laplace_exp (μ := μ) hh (P := fun k ↦ ν k) (fun k ↦ ⟨inferInstance, hν k⟩)
    (ζ := fun k i X ↦ X k i) (fun k i ↦ by fun_prop) (fun k i ↦ (hcoord k i).hasLaw)
    (ϖ := fun _ ↦ ()) measurable_const (iIndepFun_stacks ν)
    (indepFun_const_left _ _) (τ := fun X ↦ c (F X)) (fun n ↦ ?_) _
  -- the event `E ∩ {τ = n}` reads the first `n` observations
  let ex : Unit × ((k : α) → Fin (n k) → ℝ) → α → ℕ → ℝ := fun y k i ↦
    if h : i < n k then y.2 k ⟨i, h⟩ else 0
  have hex : Measurable ex := .of_eval fun k ↦ .of_eval fun i ↦ by
    by_cases h : i < n k
    · simp only [ex, h, dite_true]; fun_prop
    · simp only [ex, h, dite_false]; fun_prop
  refine ⟨ex ⁻¹' (F ⁻¹' {s | s ∈ W ∧ c s = n}), hex (hm _), ?_⟩
  ext X
  have hagree : ∀ k, ∀ l < n k, ex ((), fun k (i : Fin (n k)) ↦ X k i) k l = X k l :=
    fun k l hl ↦ by simp [ex, hl]
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [← hcongr _ X fun k l hl ↦ (hagree k l (by rwa [h2] at hl)).symm] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [hcongr X _ fun k l hl ↦ hagree k l (by rwa [h2] at hl)]
    exact ⟨h1, h2⟩

omit [Fintype α] [Countable σ] in
/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] **The part of the stacks not read at a stopping
time** is independent of the last state, and has the law of the stacks. -/
lemma setLIntegral_shift_eq [Finite α] (hF : ∀ s, MeasurableSet (F ⁻¹' {s}))
    (hcongr : ∀ X X', (∀ a, ∀ l < c (F X) a, X' a l = X a l) → F X' = F X) (s : σ)
    {ψ : (α → ℕ → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ X in F ⁻¹' {s}, ψ (fun a l ↦ X a (c s a + l))
        ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) =
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) (F ⁻¹' {s}) *
        ∫⁻ Y, ψ Y ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) := by
  set μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k with hμ
  let shift : (α → ℕ → ℝ) → α → ℕ → ℝ := fun X a l ↦ X a (c s a + l)
  have hshift : Measurable shift := by fun_prop
  have hsplice : MeasurePreserving _ (μ.prod μ) μ :=
    P001.measurePreserving_splice_stack ν (c s)
  change ∫⁻ X in F ⁻¹' {s}, (ψ ∘ shift) X ∂μ = _
  rw [← hsplice.setLIntegral_comp_preimage (hF s) (hψ.comp hshift)]
  have hpre : (fun (q : (α → ℕ → ℝ) × (α → ℕ → ℝ)) k i ↦
      if i < c s k then q.1 k i else q.2 k (i - c s k)) ⁻¹' (F ⁻¹' {s}) =
        (F ⁻¹' {s}) ×ˢ Set.univ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true]
    constructor <;> intro h <;> refine (hcongr _ _ fun a l hl ↦ ?_).trans h <;>
      rw [h] at hl <;> simp [hl]
  have hsh : ∀ q : (α → ℕ → ℝ) × (α → ℕ → ℝ), shift (fun k i ↦
      if i < c s k then q.1 k i else q.2 k (i - c s k)) = q.2 := fun q ↦ by
    funext a l
    simp [shift]
  simp only [Function.comp_apply, hsh]
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    ← lintegral_map hψ measurable_snd, Measure.map_snd_prod, lintegral_smul_measure,
    Measure.restrict_apply_univ, smul_eq_mul]

end Stopped

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α)
  {S : Schedule α} (g : ℝ) {T : ℕ} (γ : Θ → EReal)

/-- **The last state of the exploration**, for a fixed prior evidence: it is a measurable function
of the stacks, and it reads only the observations that it counts. -/
lemma exists_lastState (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T) :
    ∃ F : (α → ℕ → ℝ) → PTCState α, Measurable F ∧
      (∀ X, (F X).phase ≠ .explore ∧ ∃ i, M.ptcState e S g T γ X i = F X ∧
        ∀ j < i, (M.ptcState e S g T γ X j).phase = .explore) ∧
      (∀ X i, (M.ptcState e S g T γ X i).phase ≠ .explore → M.ptcState e S g T γ X i = F X) ∧
      ∀ X X', (∀ a, ∀ l < (F X).counts a, X' a l = X a l) → F X' = F X := by
  choose N hN hN' using fun X ↦ exists_ptcState_end (M := M) e g γ X hκ hT
  have hF : ∀ X i, (M.ptcState e S g T γ X i).phase ≠ .explore →
      M.ptcState e S g T γ X i = M.ptcState e S g T γ X (N X) := fun X i hi ↦
    (ptcState_eq_of_end e S g T γ X (hN X)
      (not_lt.1 fun h ↦ hi (hN' X i h))).trans rfl
  refine ⟨fun X ↦ M.ptcState e S g T γ X (N X), measurable_to_countable' fun s ↦ ?_,
    fun X ↦ ⟨hN X, N X, rfl, hN' X⟩, hF, fun X X' h ↦ ?_⟩
  · have hset : (fun X ↦ M.ptcState e S g T γ X (N X)) ⁻¹' {s} =
        ⋃ i, (fun X ↦ M.ptcState e S g T γ X i) ⁻¹' {t | t = s ∧ t.phase ≠ .explore} := by
      ext X
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨N X, h, hN X⟩, fun ⟨i, h, h'⟩ ↦ (hF X i h').symm.trans h⟩
    rw [hset]
    exact .iUnion fun i ↦ M.measurable_ptcState e S g T (γ := fun _ : α → ℕ → ℝ ↦ γ)
      (X := fun X ↦ X) (fun ϑ ↦ measurable_const) (fun k i ↦ by fun_prop)
      (.inr ⟨fun _ ↦ 0, fun _ ↦ γ, measurable_const, fun _ ↦ rfl⟩) i .of_discrete
  · have h1 : M.ptcState e S g T γ X' (N X) = M.ptcState e S g T γ X (N X) :=
      ptcState_congr e S g T γ h fun j hj a ↦ ptcState_counts_mono (M := M) e g γ X hT a hj.le
    exact (hF X' (N X) (by rw [h1]; exact hN X)).symm.trans h1

/-- [INC-P018, proof of Lemma `lem:risk`, Step 2] Given the prior data, **a wrong commitment** has
probability at most `e^{γ(θ)} / T`. -/
lemma mul_measure_wrong_commitment_le (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T) (θ : Θ)
    (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) :
    (T : ℝ≥0∞) * (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
      {X | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T γ X k} ≤ EReal.exp (γ θ) := by
  classical
  obtain ⟨F, hFm, hF, hFeq, hFcongr⟩ := exists_lastState (M := M) e g γ hκ hT
  set μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k with hμ
  have hT3 : 3 ≤ T := S.three_le_start.trans hT
  let W : Set (PTCState α) := {s | ∃ k, 0 < gap (M.target θ) k ∧ s.phase = .commit k}
  set E : Set (α → ℕ → ℝ) := F ⁻¹' W with hE
  have hEm : MeasurableSet E := hFm .of_discrete
  have hsub : {X | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T γ X k} ⊆ E := by
    rintro X ⟨k, hk, i, hi⟩
    exact ⟨k, hk, by rw [← hFeq X i (by rw [hi]; exact fun h ↦ by cases h), hi]⟩
  by_cases htop : EReal.exp (γ θ) = ∞
  · rw [htop]; exact le_top
  -- the evidence against `θ` passes the test
  have hpt : ∀ X ∈ E, (T : ℝ≥0∞) ≤ EReal.exp (∑ k, laplaceEvidence (S.level T)
      (min ((F X).counts k) (S.maxPulls T)) (fun i ↦ X k i) (M.target θ k)) *
        EReal.exp (γ θ) := by
    rintro X ⟨k, hk, hc⟩
    obtain ⟨-, i, hi, hlt⟩ := hF X
    have hle := (ptcState_bounds (M := M) e g γ X hT i).1
    rw [hi] at hle
    simp only [fun k ↦ min_eq_left (hle k)]
    -- the state before the commitment
    rcases i with _ | i
    · rw [ptcState_zero] at hi
      rw [← hi] at hc
      cases hc
    have hexp := hlt i i.lt_succ_self
    rw [ptcState_succ] at hi
    have htest := le_totalEvidence_of_commit e S g T γ X hexp (by rw [hi]; exact hc)
    rw [hi] at htest
    have h1 := htest θ ⟨hk, hgθ k hk⟩
    rw [StructuredModel.totalEvidence] at h1
    have h2 := EReal.exp_monotone h1
    rwa [EReal.exp_add, EReal.exp_coe, Real.exp_log (by positivity), ENNReal.ofReal_natCast] at h2
  have hlap : ∫⁻ X in E, EReal.exp (∑ k, laplaceEvidence (S.level T)
      (min ((F X).counts k) (S.maxPulls T)) (fun i ↦ X k i) (M.target θ k)) ∂μ ≤ 1 :=
    setLIntegral_exp_laplaceEvidence_le (c := PTCState.counts) (M.target_mem θ).2
      (fun s ↦ hFm .of_discrete) hFcongr W (S.one_le_level T (by exact_mod_cast hT)) _
  calc (T : ℝ≥0∞) * μ {X | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T γ X k}
      ≤ T * μ E := by gcongr
    _ = ∫⁻ _ in E, T ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ X in E, EReal.exp (∑ k, laplaceEvidence (S.level T)
          (min ((F X).counts k) (S.maxPulls T)) (fun i ↦ X k i) (M.target θ k)) *
            EReal.exp (γ θ) ∂μ := setLIntegral_mono' hEm hpt
    _ = _ := lintegral_mul_const' _ _ htop
    _ ≤ EReal.exp (γ θ) := mul_le_of_le_one_left' hlap

/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] Given the prior data, **the regret on the event
that the learner plays UCB1**: UCB1 reads the part of the stacks that the exploration has not read,
which is independent of it. -/
lemma setLIntegral_fallback_le [DecidableEq α] [MeasurableSingletonClass α]
    (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T) (θ : Θ) {B : ℝ} (hB : 0 ≤ B)
    (hucb : ∀ n, 1 ≤ n → n ≤ T → ∫ ω, regret (M.target θ) IT.action n ω
      ∂(trajMeasure (ucbAlg e) (Environment.bandit (M.target θ))) ≤ B) :
    ∫⁻ X in {X | M.PTCFallsBack e S g T γ X},
        ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T γ X))
          ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k) ≤
      ENNReal.ofReal (Fintype.card α * S.maxPulls T + B) *
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
          {X | M.PTCFallsBack e S g T γ X} := by
  obtain ⟨F, hFm, hF, hFeq, hFcongr⟩ := exists_lastState (M := M) e g γ hκ hT
  set μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k with hμ
  set A : ℝ := Fintype.card α * S.maxPulls T with hA
  have hA0 : 0 ≤ A := by positivity
  -- the event is a countable union, over the last states
  let W : Set (PTCState α) := {s | s.phase = .fallback}
  have hset : {X | M.PTCFallsBack e S g T γ X} = ⋃ s ∈ W, F ⁻¹' {s} := by
    ext X
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      exists_eq_right', Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      change (F X).phase = _
      rw [← hFeq X i (by rw [hi]; exact fun h ↦ by cases h), hi]
    · intro h
      obtain ⟨-, i, hi, -⟩ := hF X
      exact ⟨i, by rw [hi]; exact h⟩
  have hmeas : ∀ s ∈ W, MeasurableSet (F ⁻¹' {s}) := fun s _ ↦ hFm .of_discrete
  have hdisj : W.PairwiseDisjoint fun s ↦ F ⁻¹' {s} := fun s _ s' _ hs ↦
    Set.disjoint_left.2 fun X h h' ↦ hs (h.symm.trans h')
  rw [hset, lintegral_biUnion W.to_countable hmeas hdisj,
    measure_biUnion W.to_countable hdisj hmeas, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ⟨s, hs⟩ ↦ ?_
  set n : ℕ := T - ∑ a, s.counts a with hn
  let ψ : (α → ℕ → ℝ) → ℝ≥0∞ := fun Y ↦ ENNReal.ofReal
    (onlineRegret (M.target θ) (stackHist (fun n h ↦ ucbArm e n (pairsHist h)) Y n))
  have hψ : Measurable ψ := ((measurable_onlineRegret _ _).comp (P010.measurable_stackHist (fun n ↦
    (BatchedBandits.measurable_ucbArm e n).comp (measurable_pairsHist n)) n)).ennreal_ofReal
  have hψB : ∫⁻ Y, ψ Y ∂μ ≤ ENNReal.ofReal B := by
    rw [lintegral_ucb_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simpa [h0, regret_eq_sum_gap] using hB
    · exact hucb n h0 (Nat.sub_le _ _)
  let shift : (α → ℕ → ℝ) → α → ℕ → ℝ := fun X a l ↦ X a (s.counts a + l)
  -- the regret, in the last state `s`
  have hle : ∀ X ∈ F ⁻¹' {s},
      ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T γ X)) ≤
        ENNReal.ofReal A + ψ (shift X) := fun X hX ↦ by
    obtain ⟨-, i, hi, hlt⟩ := hF X
    have hXs : F X = s := hX
    have hreg := onlineRegret_ptcHist_fallback e g γ X hT hlt (by rw [hi, hXs]; exact hs) θ
    have hsum := (sum_counts_le (M := M) e g γ X hT i).1
    rw [hi, hXs] at hreg hsum
    have hcost : ∑ a, gap (M.target θ) a * s.counts a ≤ A := by
      refine le_trans (Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_left (Nat.cast_nonneg _) ?_)
        (by rw [hA]; exact_mod_cast hsum)
      simpa using gap_le_of_mem_Icc (a := a) (mean_mem_Icc (M.target_mem θ))
    rw [hreg, ENNReal.ofReal_add (Finset.sum_nonneg fun a _ ↦ mul_nonneg gap_nonneg
      (Nat.cast_nonneg _)) (onlineRegret_nonneg _ _)]
    refine add_le_add (ENNReal.ofReal_le_ofReal hcost) (le_of_eq ?_)
    simp only [ψ, shift]
    congr!
  -- the unread part of the stacks is independent of the last state
  have hind : ∫⁻ X in F ⁻¹' {s}, ψ (shift X) ∂μ = μ (F ⁻¹' {s}) * ∫⁻ Y, ψ Y ∂μ :=
    setLIntegral_shift_eq (c := PTCState.counts) (fun s ↦ hFm .of_discrete) hFcongr s hψ
  calc _ ≤ ∫⁻ X in F ⁻¹' {s}, (ENNReal.ofReal A + ψ (shift X)) ∂μ :=
        setLIntegral_mono' (hmeas s hs) hle
    _ = ENNReal.ofReal A * μ (F ⁻¹' {s}) + μ (F ⁻¹' {s}) * ∫⁻ Y, ψ Y ∂μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, hind]
    _ ≤ ENNReal.ofReal A * μ (F ⁻¹' {s}) + μ (F ⁻¹' {s}) * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (A + B) * μ (F ⁻¹' {s}) := by
        rw [ENNReal.ofReal_add hA0 hB, add_mul, mul_comm (μ _)]

end Incognita.P018
