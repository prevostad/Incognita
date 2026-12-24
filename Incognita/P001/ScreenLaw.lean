/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.CoreLaw
public import Incognita.P001.ScreenRun

/-! # P001, `thm:u-upper`, Step 1: the regret of Screen-Core, given the table of Stage 1

* `exists_screenCore_arms`: the arms of Screen-Core on a reward table, jointly measurable in the
  randomization and the table, and its regret read on independent stacks.
* `expectedRegret_eq_lintegral`: the regret of Screen-Core is the mean, over the reward table `x` of
  Stage 1, of the cost of Stage 1, of the loss `T' (μ⋆ - max_S μ)` due to the eliminated arms, and
  of the regret at horizon `T'` of the discretization `π_{T'}[μ̂_ref, σ̄]` on the virtual instance
  `ν̃(x)` [INC-P001, proof of `thm:u-upper`, Step 1].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

/-- **Causality**: the arm of the round `t` reads only the arms and the rewards of the rounds
`< t`. -/
lemma nextArm_congr (σbar σp δ A : ℝ) (T : ℕ) (u : ℝ) (g : ℕ → ℝ) {t : ℕ} {p p' : ℕ → α}
    {r r' : ℕ → ℝ} (hp : ∀ s < t, p s = p' s) (hr : ∀ s < t, r s = r' s) :
    nextArm e σbar σp δ A π T u g t p r = nextArm e σbar σp δ A π T u g t p' r' := by
  have htab : tableOf t p r = tableOf t p' r' := by
    funext k i
    refine sum_congr rfl fun s hs ↦ ?_
    have hs' := mem_range.1 hs
    have hc : pullCount (fun j (_ : Unit) ↦ p j) k s () =
        pullCount (fun j (_ : Unit) ↦ p' j) k s () :=
      congrArg card (filter_congr fun j hj ↦ by simp only [hp j ((mem_range.1 hj).trans hs')])
    rw [hc, hp s hs', hr s hs']
  unfold nextArm
  rw [htab]
  split_ifs with h0 h1
  iterate 2 rfl
  unfold stageTwoArm
  congr 1
  exact coreArm_congr e π _ _ _ u fun s hs ↦ funext fun k ↦ by rw [hr _ (by omega)]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The arm of the round `t`, for fixed arms of the previous rounds, is jointly measurable in the
randomization and the rewards. -/
lemma measurable_nextArm_comp {Z : Type*} [MeasurableSpace Z] (σbar σp δ A : ℝ) (T t : ℕ)
    (p : ℕ → α) {u : Z → ℝ} {g r : Z → ℕ → ℝ} (hu : Measurable u) (hg : Measurable g)
    (hr : Measurable r) :
    Measurable fun z ↦ nextArm e σbar σp δ A π T (u z) (g z) t p (r z) := by
  unfold nextArm
  set N := ⌊δ * T / Fintype.card α⌋₊
  by_cases h0 : N = 0
  · simp only [h0, ite_true]
    exact measurable_const
  simp only [h0, ite_false]
  have hX := (measurable_tableOf t p).comp hr
  set X : Z → α → ℕ → ℝ := fun z ↦ tableOf t p (r z)
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_cycleStart σp A N N).comp hX)) ((measurable_stageOneArm e σp A N t).comp hX) ?_
  refine BatchedBandits.HY.measurable_comp_arm
    (F := fun l z ↦ virtualArm e σp A N (X z)
      (coreArm e π (T - l) (meanHat N (X z) (refArm e σp A N (X z))) σbar (u z)
        (fun s k ↦ r z (l + s) + √(garble σbar N (X z) (virtualArm e σp A N (X z) k)) * g z s)
        (t - l))) (fun l ↦ ?_) ((measurable_cycleStart σp A N N).comp hX)
  have hm : Measurable fun z ↦ meanHat N (X z) (refArm e σp A N (X z)) :=
    BatchedBandits.HY.measurable_comp_arm (F := fun k z ↦ meanHat N (X z) k)
      (fun k ↦ (measurable_meanHat N k).comp hX) ((measurable_refArm e σp A N).comp hX)
  have hy : Measurable fun z ↦ fun s k ↦
      r z (l + s) + √(garble σbar N (X z) (virtualArm e σp A N (X z) k)) * g z s :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun k ↦
      ((measurable_pi_apply (l + s)).comp hr).add
        ((BatchedBandits.HY.measurable_comp_arm (F := fun j z ↦ garble σbar N (X z) j)
          (fun j ↦ (measurable_garble σbar N j).comp hX)
          ((measurable_virtualArm e σp A N k).comp hX)).sqrt.mul ((measurable_pi_apply s).comp hg))
  exact BatchedBandits.HY.measurable_comp_arm (F := fun k z ↦ virtualArm e σp A N (X z) k)
    (fun k ↦ (measurable_virtualArm e σp A N k).comp hX)
    ((measurable_coreArmOf e π (T - l) (t - l)).comp
      (measurable_coreProps_comp e π (T - l) σbar hm hu hy π.grid.m))

/-- The arms of Screen-Core on a reward table are jointly measurable in the randomization and the
table: the arms before `t` take finitely many values. -/
lemma measurable_screenCore_arms {σbar σp δ A : ℝ} {T : ℕ}
    {V : ℝ × (ℕ → ℝ) → (α → ℕ → ℝ) → ℕ → α}
    (hV : ∀ z x t, V z x t = nextArm e σbar σp δ A π T z.1 z.2 t (V z x)
      fun s ↦ x (V z x s) (pullCount (fun j (_ : Unit) ↦ V z x j) (V z x s) s ())) (t : ℕ) :
    Measurable fun q : (ℝ × (ℕ → ℝ)) × (α → ℕ → ℝ) ↦ V q.1 q.2 t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    let G : (Fin t → α) → (ℝ × (ℕ → ℝ)) × (α → ℕ → ℝ) → α := fun w q ↦
      nextArm e σbar σp δ A π T q.1.1 q.1.2 t (extendArms e t w) fun s ↦ q.2 (extendArms e t w s)
        (pullCount (fun j (_ : Unit) ↦ extendArms e t w j) (extendArms e t w s) s ())
    have h1 : ∀ q : (ℝ × (ℕ → ℝ)) × (α → ℕ → ℝ), V q.1 q.2 t = G (fun i ↦ V q.1 q.2 i) q := by
      intro q
      have h2 : ∀ s < t, V q.1 q.2 s = extendArms e t (fun i ↦ V q.1 q.2 i) s := fun s hs ↦ by
        simp only [extendArms, hs, dite_true]
      have h3 : ∀ s < t, ∀ k, pullCount (fun j (_ : Unit) ↦ V q.1 q.2 j) k s () =
          pullCount (fun j (_ : Unit) ↦ extendArms e t (fun i ↦ V q.1 q.2 i) j) k s () :=
        fun s hs k ↦ congrArg card (filter_congr fun j hj ↦ by
          change V q.1 q.2 j = k ↔ _
          rw [h2 j ((mem_range.1 hj).trans hs)])
      rw [hV]
      exact nextArm_congr e π σbar σp δ A T _ _ h2 fun s hs ↦ by rw [h3 s hs, ← h2 s hs]
    simp only [h1]
    exact BatchedBandits.HY.measurable_comp_arm (F := G)
      (fun w ↦ measurable_nextArm_comp e π σbar σp δ A T t (extendArms e t w)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) (by fun_prop))
      (measurable_pi_iff.2 fun i : Fin t ↦ ih i i.isLt)

/-- **The arms of Screen-Core on a reward table.** `V z x t` is the arm of the round `t`, for the
randomization `z` and the table `x`; it is jointly measurable, and the regret of the learner
`algorithm … z` is the mean of its loss on independent stacks. -/
lemma exists_screenCore_arms (σbar σp δ A : ℝ) (T : ℕ) :
    ∃ V : ℝ × (ℕ → ℝ) → (α → ℕ → ℝ) → ℕ → α,
      (∀ t, Measurable fun q : (ℝ × (ℕ → ℝ)) × (α → ℕ → ℝ) ↦ V q.1 q.2 t) ∧
      (∀ z x t, V z x t = nextArm e σbar σp δ A π T z.1 z.2 t (V z x)
        fun s ↦ x (V z x s) (pullCount (fun j (_ : Unit) ↦ V z x j) (V z x s) s ())) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (z : ℝ × (ℕ → ℝ)),
        ENNReal.ofReal (∫ ω, Bandits.regret ν IT.action T ω
          ∂(trajMeasure (algorithm e σbar σp δ A π T z) (Environment.bandit ν))) =
        ∫⁻ x, ENNReal.ofReal
          (∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ V z x j) k T ())
          ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) := by
  set f : ℝ × (ℕ → ℝ) → (n : ℕ) → (Fin n → α × ℝ) → α := fun z n h ↦
    nextArm e σbar σp δ A π T z.1 z.2 n (extendArms e n fun i ↦ (h i).1)
      (fun s ↦ if hs : s < n then (h ⟨s, hs⟩).2 else 0) with hf
  have hV : ∀ z x t, f z t (stackHist (f z) x t) = nextArm e σbar σp δ A π T z.1 z.2 t
      (fun s ↦ f z s (stackHist (f z) x s)) fun s ↦ x (f z s (stackHist (f z) x s))
        (pullCount (fun j (_ : Unit) ↦ f z j (stackHist (f z) x j)) (f z s (stackHist (f z) x s))
          s ()) := fun z x t ↦ by
    conv_lhs => rw [hf]
    refine nextArm_congr e π σbar σp δ A T _ _ (fun s hs ↦ ?_) fun s hs ↦ ?_
    all_goals
      simp only [extendArms, hs, dite_true]
      rw [stackHist_apply]
  have hfm : ∀ z n, Measurable (f z n) := fun z n ↦
    BatchedBandits.HY.measurable_comp_arm (G := fun (h : Fin n → α × ℝ) i ↦ (h i).1)
      (F := fun (w : Fin n → α) (h : Fin n → α × ℝ) ↦
        nextArm e σbar σp δ A π T z.1 z.2 n (extendArms e n w)
          (fun s ↦ if hs : s < n then (h ⟨s, hs⟩).2 else 0)) (fun w ↦
      measurable_nextArm_comp e π σbar σp δ A T n _ measurable_const measurable_const
        (measurable_pi_iff.2 fun s ↦ by split_ifs <;> fun_prop)) (by fun_prop)
  refine ⟨fun z x t ↦ f z t (stackHist (f z) x t), measurable_screenCore_arms e π hV, hV,
    fun ν _ z ↦ ?_⟩
  have h2 := (regret_eq_lintegral_stack (X := id) measurable_id Measure.map_id T (hfm z)
    (ν := ν) (v := fun x s ↦ f z s (stackHist (f z) x s)) fun _ _ ↦ rfl).2
  have h3 : algorithm e σbar σp δ A π T z =
      Algorithm.deterministic (fun r p ↦ f z r (histPairs p.1))
        fun r ↦ (hfm z r).comp ((measurable_histPairs r).comp measurable_fst) := by
    have hr : ∀ (r : ℕ) (h : Hist Unit α ℝ r), LMLExplore.Bandits.histReward h =
        fun s ↦ if hs : s < r then (h ⟨s, hs⟩).feedback else 0 := fun r h ↦
      funext fun s ↦ LMLExplore.Bandits.histReward_def h s
    simp only [hf, algorithm, hr]
    rfl
  rw [h3, h2]

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma sum_mul_pullCount (g : α → ℝ) (v : ℕ → α) (n : ℕ) :
    ∑ k, g k * pullCount (fun j (_ : Unit) ↦ v j) k n () = ∑ s ∈ range n, g (v s) := by
  rw [← sum_pullCount_mul (A := fun j (_ : Unit) ↦ v j) () g n]
  exact sum_congr rfl fun k _ ↦ mul_comm _ _

omit [MeasurableSingletonClass α] in
/-- **The loss on a spliced table**: the first `N` entries of each row are those of `x₁`, the next
ones those of `x₂`. The loss of Screen-Core is the cost of Stage 1 on `x₁`, the loss due to the
eliminated arms, and the loss of the core, which reads `x₂`. -/
lemma screenCore_loss_splice {σbar σp δ A : ℝ} (hσp : 0 ≤ σp) {T N : ℕ}
    (hN : N = ⌊δ * T / Fintype.card α⌋₊) (hN0 : N ≠ 0) {ν ν' : Kernel α ℝ} {x₁ x₂ y : α → ℕ → ℝ}
    (hy : y = fun k i ↦ if i < N then x₁ k i else x₂ k (i - N))
    (hL : cycleStart σp A N x₁ N ≤ T)
    (hmean : ∀ k, (ν' k)[id] = (ν (virtualArm e σp A N x₁ k))[id]) {u : ℝ} {g : ℕ → ℝ} {V : ℕ → α}
    (hV : ∀ t, V t = nextArm e σbar σp δ A π T u g t V
      fun s ↦ y (V s) (pullCount (fun j (_ : Unit) ↦ V j) (V s) s ())) :
    ∃ W : ℕ → α,
      ENNReal.ofReal (∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ V j) k T ()) =
        ENNReal.ofReal (∑ k, Bandits.gap ν k * pulls σp A N x₁ k +
          ((T - cycleStart σp A N x₁ N : ℕ) : ℝ) *
            ((⨆ i, (ν i)[id]) - ⨆ i, (ν (virtualArm e σp A N x₁ i))[id])) +
          ENNReal.ofReal (∑ n ∈ range (T - cycleStart σp A N x₁ N), Bandits.gap ν' (W n)) ∧
      ∀ n, W n = coreArm e π (T - cycleStart σp A N x₁ N) (meanHat N x₁ (refArm e σp A N x₁)) σbar u
        (fun i k ↦ x₂ (virtualArm e σp A N x₁ (W i)) (pullCount (fun j (_ : Unit) ↦
          virtualArm e σp A N x₁ (W j)) (virtualArm e σp A N x₁ (W i)) i ()) +
            √(garble σbar N x₁ (virtualArm e σp A N x₁ k)) * g i) n := by
  have hc : ∀ i < N, ∀ k ∈ active σp A N x₁ i, y k i = x₁ k i := fun i hi k _ ↦ by
    simp [hy, hi]
  have hy2 : ∀ k i, y k (N + i) = x₂ k i := fun k i ↦ by simp [hy]
  obtain ⟨h1, W, h2, h3⟩ := screenCore_run e π hσp hN hN0 hV
  rw [cycleStart_congr hc (Nat.le_succ N)] at h1 h2 h3
  rw [refArm_congr e hc, meanHat_congr hc (refArm_spec e hσp A N x₁).1] at h3
  simp only [virtualArm_congr e hc, garble_congr σbar hc (virtualArm_mem e hσp A N x₁ _),
    pulls_congr hc, hy2] at h1 h2 h3
  refine ⟨W, ?_, fun n ↦ congrFun h3 n⟩
  set c := virtualArm e σp A N x₁
  set L := cycleStart σp A N x₁ N
  have hgap : ∀ k, Bandits.gap ν (c k) = ((⨆ i, (ν i)[id]) - ⨆ i, (ν (c i))[id]) +
      Bandits.gap ν' k := fun k ↦ by
    simp only [Bandits.gap, hmean]
    ring
  have hsup : (⨆ i, (ν (c i))[id]) ≤ ⨆ i, (ν i)[id] :=
    ciSup_le fun i ↦ le_ciSup (f := fun i ↦ (ν i)[id]) (Set.finite_range _).bddAbove (c i)
  rw [← ENNReal.ofReal_add (add_nonneg (sum_nonneg fun k _ ↦ mul_nonneg
    Bandits.gap_nonneg (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.2 hsup))) (sum_nonneg fun n _ ↦ Bandits.gap_nonneg)]
  congr 1
  have hT : T = L + (T - L) := (Nat.add_sub_cancel' hL).symm
  conv_lhs => rw [hT]
  simp only [pullCount_add, h1, Nat.cast_add, mul_add, sum_add_distrib]
  rw [sum_mul_pullCount (Bandits.gap ν) (fun j ↦ V (L + j)) (T - L)]
  simp only [h2, hgap, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Tonelli's theorem for a function of the randomization `(u, g)` and of a table spliced from two
independent tables. -/
private lemma lintegral_splice {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {S : Measure X} [IsProbabilityMeasure S] {γ : Measure G} [IsProbabilityMeasure γ]
    {I₀ : Measure ℝ} [IsProbabilityMeasure I₀] {spl : X × X → X}
    (hspl : MeasurePreserving spl (S.prod S) S) {F : ℝ × G → X → ℝ≥0∞}
    (hF : Measurable fun q : (ℝ × G) × X ↦ F q.1 q.2) :
    ∫⁻ z, ∫⁻ x, F z x ∂S ∂(I₀.prod γ) =
      ∫⁻ x₁, ∫⁻ u, ∫⁻ s, F (u, s.2) (spl (x₁, s.1)) ∂(S.prod γ) ∂I₀ ∂S := by
  have hG : Measurable fun q : ((ℝ × G) × X) × X ↦ F q.1.1 (spl (q.1.2, q.2)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (hspl.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  calc _ = ∫⁻ z, ∫⁻ x₁, ∫⁻ x₂, F z (spl (x₁, x₂)) ∂S ∂S ∂(I₀.prod γ) := by
        refine lintegral_congr fun z ↦ ?_
        have hz : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
        rw [← hspl.lintegral_comp hz]
        exact lintegral_prod _ (hz.comp hspl.measurable).aemeasurable
    _ = ∫⁻ x₁, ∫⁻ z, ∫⁻ x₂, F z (spl (x₁, x₂)) ∂S ∂(I₀.prod γ) ∂S :=
        lintegral_lintegral_swap (Measurable.lintegral_prod_right' hG).aemeasurable
    _ = _ := by
        refine lintegral_congr fun x₁ ↦ ?_
        have hGx : Measurable fun q : (ℝ × G) × X ↦ F q.1 (spl (x₁, q.2)) :=
          hG.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        rw [lintegral_prod _ (Measurable.lintegral_prod_right' hGx).aemeasurable]
        refine lintegral_congr fun u ↦ ?_
        have hu : Measurable fun q : X × G ↦ F (u, q.2) (spl (x₁, q.1)) :=
          hGx.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
        rw [lintegral_lintegral_swap (f := fun g x₂ ↦ F (u, g) (spl (x₁, x₂)))
          (hu.comp measurable_swap).aemeasurable]
        exact (lintegral_prod _ hu.aemeasurable).symm

/-- **The regret of Screen-Core given the table of Stage 1** [INC-P001, proof of `thm:u-upper`,
Step 1]. Let `N = ⌊δT/K⌋ ≥ 1`, and let Stage 1 last at most `T` rounds. The regret is the mean, over
independent stacks `x`, of the cost `∑_k Δ_k n_k` of Stage 1, plus `T' (μ⋆ - max_{k ∈ S} μ_k)`, plus
the regret at the horizon `T' = T - ∑_k n_k` of the discretization `π_{T'}[μ̂_ref, σ̄]` on the
virtual instance `ν̃(x)`: the virtual arm `k` has the law of `X + √w G`, `X ∼ ν_{c k}`,
`w = w_{c k}`, `G ∼ 𝒩(0, 1)`. -/
lemma expectedRegret_eq_lintegral {σbar σp δ A : ℝ} (hσp : 0 ≤ σp) {T N : ℕ}
    (hN : N = ⌊δ * T / Fintype.card α⌋₊) (hN0 : N ≠ 0)
    (hL : ∀ x : α → ℕ → ℝ, cycleStart σp A N x N ≤ T) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {ν' : (α → ℕ → ℝ) → Kernel α ℝ} [∀ x, IsMarkovKernel (ν' x)]
    (hν' : ∀ x k, ν' x k = ((ν (virtualArm e σp A N x k)).prod (gaussianReal 0 1)).map
      fun y ↦ y.1 + √(garble σbar N x (virtualArm e σp A N x k)) * y.2)
    (hmean : ∀ x k, (ν' x k)[id] = (ν (virtualArm e σp A N x k))[id]) :
    expectedRegret e σbar σp δ A π ν T =
      ∫⁻ x, (ENNReal.ofReal (∑ k, Bandits.gap ν k * pulls σp A N x k +
          ((T - cycleStart σp A N x N : ℕ) : ℝ) *
            ((⨆ i, (ν i)[id]) - ⨆ i, (ν (virtualArm e σp A N x i))[id])) +
        randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
          (fun r p ↦ coreArm e π (T - cycleStart σp A N x N)
            (meanHat N x (refArm e σp A N x)) σbar u
              (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
          (measurable_coreArm_histReward_left e π (T - cycleStart σp A N x N)
            (meanHat N x (refArm e σp A N x)) σbar u)) (ν' x) (T - cycleStart σp A N x N))
        ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) := by
  obtain ⟨V, hVm, hV, hreg⟩ := exists_screenCore_arms e π σbar σp δ A T
  set S := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k
  set γ := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 with hγ
  set I₀ := volume.restrict (Set.Icc (0 : ℝ) 1) with hI₀
  have hI : IsProbabilityMeasure I₀ := ⟨by simp [hI₀]⟩
  set F : ℝ × (ℕ → ℝ) → (α → ℕ → ℝ) → ℝ≥0∞ := fun z x ↦ ENNReal.ofReal
    (∑ k, Bandits.gap ν k * pullCount (fun j (_ : Unit) ↦ V z x j) k T ()) with hF
  have hFm : Measurable fun q : (ℝ × (ℕ → ℝ)) × (α → ℕ → ℝ) ↦ F q.1 q.2 := by
    simp only [hF, sum_mul_pullCount]
    exact ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun s _ ↦
      (measurable_of_finite (Bandits.gap ν)).comp (hVm s))
  set spl : (α → ℕ → ℝ) × (α → ℕ → ℝ) → α → ℕ → ℝ := fun q k i ↦
    if i < N then q.1 k i else q.2 k (i - N) with hspl
  have hsplm : MeasurePreserving spl (S.prod S) S := measurePreserving_splice_stack ν fun _ ↦ N
  choose W hW1 hW2 using fun (x₁ : α → ℕ → ℝ) (u : ℝ) (s : (α → ℕ → ℝ) × (ℕ → ℝ)) ↦
    screenCore_loss_splice e π hσp hN hN0 (x₁ := x₁) (x₂ := s.1) (y := spl (x₁, s.1)) rfl (hL x₁)
      (hmean x₁) (hV (u, s.2) (spl (x₁, s.1)))
  refine (lintegral_congr fun z ↦ hreg ν z).trans ((lintegral_splice hsplm hFm).trans
    (lintegral_congr fun x₁ ↦ ?_))
  rw [← lintegral_core_eq_randomizedRegret e π ν (c := virtualArm e σp A N x₁)
    (w := fun k ↦ garble σbar N x₁ (virtualArm e σp A N x₁ k)) (hν' x₁)
    (T - cycleStart σp A N x₁ N) (meanHat N x₁ (refArm e σp A N x₁)) σbar (W := W x₁) (hW2 x₁)]
  simp only [hF, hW1]
  refine (lintegral_congr fun u ↦ lintegral_add_left measurable_const _).trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  exact (lintegral_add_left measurable_const _).trans
    (by rw [lintegral_const, measure_univ, mul_one])

end Incognita.P001
