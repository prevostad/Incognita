/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Kernel.Pi
public import Incognita.P000.ChangeOfMeasure
public import Incognita.P001.TransferDiscretization

/-! # P001, `thm:u-upper`, Step 1: the law of the core of Screen-Core

In Stage 2 of Screen-Core the virtual arm `k` is a pull of the real arm `c k`, whose reward is
returned with an independent Gaussian noise of variance `w_k`. Several virtual arms may share the
stack of one real arm. The core faces nevertheless the instance `ν̃`, where `ν̃_k` is the law of
`X + √w_k G`, `X ∼ ν_{c k}` and `G ∼ 𝒩(0, 1)` independent [INC-P001, proof of `thm:u-upper`,
Step 1, "the frozen core"].

* `measurePreserving_splice_stack`: independent stacks cut at fixed indices `n k` and continued by
  other independent stacks of the same laws have the same law.
* `lintegral_hist_shared`: given the history of the first `n` rounds, the unread parts of the stacks
  and of the noises are independent of it and have the initial law; so one round appends to the
  history an arm and a reward of law `ν̃`.
* `lintegral_shared_eq`: a deterministic learner that reads the shared noisy stacks has the same
  histories as one that reads its own stacks of `ν̃`.
* `lintegral_core_eq_randomizedRegret`: the mean loss of the core is the regret of the
  discretization `π_{T}[m₀, σ]` on `ν̃`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

section Splice

variable {α : Type*} [Finite α] [MeasurableSpace α]

/-- Independent stacks `q₁`, cut at the index `n k` of the row `k` and continued by independent
stacks `q₂` of the same laws, have the same law. -/
lemma measurePreserving_splice_stack (ν : Kernel α ℝ) [IsMarkovKernel ν] (n : α → ℕ) :
    MeasurePreserving (fun (q : (α → ℕ → ℝ) × (α → ℕ → ℝ)) k i ↦
        if i < n k then q.1 k i else q.2 k (i - n k))
      ((Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) := by
  have := Fintype.ofFinite α
  rw [Measure.infinitePi_eq_pi]
  set μ : α → Measure (ℕ → ℝ) := fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k
  have hrow : ∀ k, MeasurePreserving (fun (q : (ℕ → ℝ) × (ℕ → ℝ)) i ↦
      if i < n k then q.1 i else q.2 (i - n k)) ((μ k).prod (μ k)) (μ k) := fun k ↦ by
    refine ⟨measurable_pi_iff.2 fun i ↦ ?_, ?_⟩
    · by_cases hi : i < n k
      · simp only [hi, ite_true]; fun_prop
      · simp only [hi, ite_false]; fun_prop
    · rw [P000.map_splice_infinitePi]
      simp [μ]
  exact (measurePreserving_pi (fun k ↦ (μ k).prod (μ k)) μ hrow).comp
    (measurePreserving_arrowProdEquivProdArrow (ℕ → ℝ) (ℕ → ℝ) α μ μ).symm

/-- One value of the stack of `j` and one noise are read; the unread parts of the stacks and of the
noises are independent of them, with the initial law. -/
lemma lintegral_pop [DecidableEq α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (j : α)
    {Φ : (ℝ × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ ((s.1 j 0, s.2 0),
        (fun k i ↦ s.1 k ((if j = k then 1 else 0) + i), fun i ↦ s.2 (1 + i)))
      ∂((Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)) =
    ∫⁻ y, ∫⁻ s, Φ (y, s) ∂((Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)) ∂((ν j).prod (gaussianReal 0 1)) := by
  set S := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k
  set γ := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  have hS := measurePreserving_splice_stack ν (fun k ↦ if j = k then 1 else 0)
  have hγ : MeasurePreserving (fun (q : (ℕ → ℝ) × (ℕ → ℝ)) i ↦
      if i < 1 then q.1 i else q.2 (i - 1)) (γ.prod γ) γ := by
    refine ⟨measurable_pi_iff.2 fun i ↦ ?_, ?_⟩
    · by_cases hi : i < 1
      · simp only [hi, ite_true]; fun_prop
      · simp only [hi, ite_false]; fun_prop
    · rw [P000.map_splice_infinitePi]
      simp [γ]
  have hcut : Measurable fun s : (α → ℕ → ℝ) × (ℕ → ℝ) ↦ ((s.1 j 0, s.2 0),
      ((fun k i ↦ s.1 k ((if j = k then 1 else 0) + i), fun i ↦ s.2 (1 + i)) :
        (α → ℕ → ℝ) × (ℕ → ℝ))) := by fun_prop
  -- the value read has law `ν_j ⊗ 𝒩(0, 1)`
  have hj : MeasurePreserving (fun x : α → ℕ → ℝ ↦ x j 0) S (ν j) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν j) 0).comp
      (measurePreserving_eval_infinitePi (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) j)
  have hval := hj.prod (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) 0)
  have hΨ : Measurable fun y : ℝ × ℝ ↦ ∫⁻ s, Φ (y, s) ∂(S.prod γ) :=
    Measurable.lintegral_prod_right' hΦ
  rw [← hval.lintegral_comp hΨ]
  refine ((hS.prod hγ).lintegral_comp (hΦ.comp hcut)).symm.trans ?_
  have hF : Measurable fun q : ((α → ℕ → ℝ) × (α → ℕ → ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦
      Φ ((q.1.1 j 0, q.2.1 0), (q.1.2, q.2.2)) := hΦ.comp (by fun_prop)
  calc _ = ∫⁻ q, Φ ((q.1.1 j 0, q.2.1 0), (q.1.2, q.2.2)) ∂((S.prod S).prod (γ.prod γ)) := by
        refine lintegral_congr fun q ↦ ?_
        simp [Prod.map]
    _ = ∫⁻ x₁, ∫⁻ x₂, ∫⁻ g₁, ∫⁻ g₂, Φ ((x₁ j 0, g₁ 0), (x₂, g₂)) ∂γ ∂γ ∂S ∂S := by
        rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right'
          hF).aemeasurable]
        refine lintegral_congr fun x₁ ↦ lintegral_congr fun x₂ ↦ lintegral_prod _ ?_
        exact (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ x₁, ∫⁻ g₁, ∫⁻ x₂, ∫⁻ g₂, Φ ((x₁ j 0, g₁ 0), (x₂, g₂)) ∂γ ∂S ∂γ ∂S := by
        refine lintegral_congr fun x₁ ↦ lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact Measurable.lintegral_prod_right' (f := fun z : ((α → ℕ → ℝ) × (ℕ → ℝ)) × (ℕ → ℝ) ↦
          Φ ((x₁ j 0, z.1.2 0), (z.1.1, z.2))) (hΦ.comp (by fun_prop))
    _ = _ := by
        refine Eq.trans ?_ (lintegral_prod _ (hΨ.comp hval.measurable).aemeasurable).symm
        refine lintegral_congr fun x₁ ↦ lintegral_congr fun g₁ ↦ ?_
        exact (lintegral_prod _ (hΦ.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

end Splice

section Shared

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The history of a learner that reads shared noisy stacks is measurable in the stacks and the
noises. -/
lemma measurable_hist_shared {c : α → α} {w : α → ℝ} {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) {V : (α → ℕ → ℝ) × (ℕ → ℝ) → ℕ → α}
    (hV : ∀ s n, V s n = f n fun i : Fin n ↦ (V s i, s.1 (c (V s i))
      (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c (V s i)) i ()) + √(w (V s i)) * s.2 i)) (n : ℕ) :
    Measurable fun (s : (α → ℕ → ℝ) × (ℕ → ℝ)) (i : Fin n) ↦ (V s i, s.1 (c (V s i))
      (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c (V s i)) i ()) + √(w (V s i)) * s.2 i) := by
  have key : ∀ n, (∀ i < n, Measurable fun s ↦ V s i) →
      Measurable fun (s : (α → ℕ → ℝ) × (ℕ → ℝ)) (i : Fin n) ↦ (V s i, s.1 (c (V s i))
        (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c (V s i)) i ()) + √(w (V s i)) * s.2 i) := by
    intro n hn
    refine measurable_pi_iff.2 fun i ↦ (hn i i.isLt).prodMk ?_
    refine BatchedBandits.HY.measurable_comp_arm (F := fun a s ↦ s.1 (c a)
      (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c a) i ()) + √(w a) * s.2 i) (fun a ↦ ?_)
      (hn i i.isLt)
    have hc : Measurable fun s ↦ pullCount (fun j (_ : Unit) ↦ c (V s j)) (c a) i () := by
      simp only [pullCount_eq_sum]
      exact Finset.measurable_sum _ fun j hj ↦ (Measurable.of_discrete
        (f := fun b : α ↦ if c b = c a then 1 else 0)).comp (hn j ((mem_range.1 hj).trans i.isLt))
    refine Measurable.add ?_ (by fun_prop)
    exact BatchedBandits.HY.measurable_comp_arm (F := fun m s ↦ s.1 (c a) m)
      (fun m ↦ by fun_prop) hc
  refine key n fun i _ ↦ ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    simp only [hV _ i]
    exact (hf i).comp (key i fun j hj ↦ ih j hj (hj.trans ‹_›))

variable (ν : Kernel α ℝ) [IsMarkovKernel ν]

/-- **Freshness** [INC-P001, proof of `thm:u-upper`, Step 1, "the frozen core"]. A deterministic
learner with choices `f` pulls the virtual arms `V`; the virtual arm `k` returns the next value of
the stack of `c k` plus `√w_k` times the noise of the round. Given the history of the first `n`
rounds, the unread values of the stacks and the noises of the next rounds have their initial law;
so the round `n` appends the arm chosen by `f` and a reward `X + √w_k G`. -/
lemma lintegral_hist_shared {c : α → α} {w : α → ℝ} {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) {V : (α → ℕ → ℝ) × (ℕ → ℝ) → ℕ → α}
    {H : (α → ℕ → ℝ) × (ℕ → ℝ) → (n : ℕ) → Fin n → α × ℝ}
    (hH : ∀ s n, H s n = fun i : Fin n ↦ (V s i, s.1 (c (V s i))
      (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c (V s i)) i ()) + √(w (V s i)) * s.2 i))
    (hV : ∀ s n, V s n = f n (H s n)) {Λ : Measure ((α → ℕ → ℝ) × (ℕ → ℝ))}
    (hΛ : Λ = (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)) (n : ℕ)
    {Φ : (Fin (n + 1) → α × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ (H s (n + 1)) ∂Λ = ∫⁻ s, ∫⁻ y, Φ (Fin.snoc (α := fun _ ↦ α × ℝ) (H s n)
      (f n (H s n), y)) ∂(((ν (c (f n (H s n)))).prod (gaussianReal 0 1)).map
        fun y ↦ y.1 + √(w (f n (H s n))) * y.2) ∂Λ := by
  have hprob : IsProbabilityMeasure Λ := hΛ ▸ inferInstance
  have hHsucc : ∀ s n, H s (n + 1) = Fin.snoc (α := fun _ ↦ α × ℝ) (H s n)
      (f n (H s n), s.1 (c (f n (H s n))) (pullCount (fun j (_ : Unit) ↦ c (V s j))
        (c (f n (H s n))) n ()) + √(w (f n (H s n))) * s.2 n) := fun s n ↦ by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, ← hV, hH]; rfl
    · rw [Fin.snoc_castSucc, hH, hH]; rfl
  have hHm : ∀ n, Measurable fun s ↦ H s n := fun n ↦ by
    simp only [hH]
    exact measurable_hist_shared hf (fun s n ↦ by rw [hV, hH]) n
  -- one round, for a function of the history and of the unread parts
  have step : ∀ n, (∀ Ψ : (Fin n → α × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ s, Ψ (H s n, (fun k i ↦ s.1 k (pullCount (fun j (_ : Unit) ↦ c (V s j)) k n () + i),
        fun i ↦ s.2 (n + i))) ∂Λ = ∫⁻ s, ∫⁻ s', Ψ (H s n, s') ∂Λ ∂Λ) →
      ∀ Ψ : (Fin (n + 1) → α × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞, Measurable Ψ →
        ∫⁻ s, Ψ (H s (n + 1), (fun k i ↦ s.1 k (pullCount (fun j (_ : Unit) ↦ c (V s j)) k
          (n + 1) () + i), fun i ↦ s.2 (n + 1 + i))) ∂Λ =
        ∫⁻ s, ∫⁻ y, ∫⁻ s', Ψ (Fin.snoc (α := fun _ ↦ α × ℝ) (H s n) (f n (H s n),
          y.1 + √(w (f n (H s n))) * y.2), s') ∂Λ
            ∂((ν (c (f n (H s n)))).prod (gaussianReal 0 1)) ∂Λ := by
    intro n hn Ψ hΨ
    have h1 := hn (fun z : (Fin n → α × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ)) ↦
      Ψ (Fin.snoc (α := fun _ ↦ α × ℝ) z.1 (f n z.1,
      z.2.1 (c (f n z.1)) 0 + √(w (f n z.1)) * z.2.2 0),
        (fun k i ↦ z.2.1 k ((if c (f n z.1) = k then 1 else 0) + i), fun i ↦ z.2.2 (1 + i)))) (by
      refine BatchedBandits.HY.measurable_comp_arm (F := fun a
        (z : (Fin n → α × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ))) ↦
          Ψ (Fin.snoc (α := fun _ ↦ α × ℝ) z.1 (a, z.2.1 (c a) 0 + √(w a) * z.2.2 0),
          (fun k i ↦ z.2.1 k ((if c a = k then 1 else 0) + i), fun i ↦ z.2.2 (1 + i))))
        (fun a ↦ ?_) ((hf n).comp measurable_fst)
      exact hΨ.comp ((measurable_snoc.comp (measurable_fst.prodMk (by fun_prop))).prodMk
        (by fun_prop)))
    refine Eq.trans (lintegral_congr fun s ↦ ?_) (h1.trans (lintegral_congr fun s ↦ ?_))
    · simp only [hHsucc s n, pullCount_add_one, hV s n, add_zero, add_assoc]
    · rw [hΛ]
      exact lintegral_pop ν (c (f n (H s n))) (Φ := fun z ↦ Ψ (Fin.snoc (α := fun _ ↦ α × ℝ)
        (H s n) (f n (H s n), z.1.1 + √(w (f n (H s n))) * z.1.2), z.2))
        (hΨ.comp ((measurable_snoc.comp (measurable_const.prodMk (by fun_prop))).prodMk
          measurable_snd))
  have fresh : ∀ n, ∀ Ψ : (Fin n → α × ℝ) × ((α → ℕ → ℝ) × (ℕ → ℝ)) → ℝ≥0∞, Measurable Ψ →
      ∫⁻ s, Ψ (H s n, (fun k i ↦ s.1 k (pullCount (fun j (_ : Unit) ↦ c (V s j)) k n () + i),
        fun i ↦ s.2 (n + i))) ∂Λ = ∫⁻ s, ∫⁻ s', Ψ (H s n, s') ∂Λ ∂Λ := by
    intro n
    induction n with
    | zero =>
      intro Ψ _
      have h0 : ∀ s, H s 0 = Fin.elim0 := fun s ↦ funext fun i ↦ i.elim0
      simp [h0]
    | succ n ih =>
      intro Ψ hΨ
      have h2 := step n ih (fun z ↦ ∫⁻ s', Ψ (z.1, s') ∂Λ)
        ((Measurable.lintegral_prod_right' hΨ).comp measurable_fst)
      simp only [lintegral_const, measure_univ, mul_one] at h2
      rw [step n ih Ψ hΨ, h2]
  have h3 := step n (fresh n) (fun z ↦ Φ z.1) (hΦ.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one] at h3
  rw [h3]
  refine lintegral_congr fun s ↦ ?_
  exact (lintegral_map (f := fun y ↦ Φ (Fin.snoc (α := fun _ ↦ α × ℝ) (H s n) (f n (H s n), y)))
    (hΦ.comp (measurable_snoc.comp (measurable_const.prodMk (by fun_prop)))) (by fun_prop)).symm

/-- **The histories of the core** [INC-P001, proof of `thm:u-upper`, Step 1]: a deterministic
learner that reads shared noisy stacks has the histories of the same learner on its own stacks of
law `ν'_k`, the law of `X + √w_k G`, `X ∼ ν_{c k}`, `G ∼ 𝒩(0, 1)`. -/
lemma lintegral_shared_eq {c : α → α} {w : α → ℝ} {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hf : ∀ n, Measurable (f n)) {V : (α → ℕ → ℝ) × (ℕ → ℝ) → ℕ → α}
    {H : (α → ℕ → ℝ) × (ℕ → ℝ) → (n : ℕ) → Fin n → α × ℝ}
    (hH : ∀ s n, H s n = fun i : Fin n ↦ (V s i, s.1 (c (V s i))
      (pullCount (fun j (_ : Unit) ↦ c (V s j)) (c (V s i)) i ()) + √(w (V s i)) * s.2 i))
    (hV : ∀ s n, V s n = f n (H s n)) {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    (hν' : ∀ k, ν' k = ((ν (c k)).prod (gaussianReal 0 1)).map fun y ↦ y.1 + √(w k) * y.2) (n : ℕ)
    {Φ : (Fin n → α × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, Φ (H s n) ∂((Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)) =
    ∫⁻ x, Φ (stackHist f x n)
      ∂(Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k) := by
  refine Eq.trans ?_ ((measurePreserving_fst
    (μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k)
    (ν := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)).lintegral_comp
      (hΦ.comp (P010.measurable_stackHist hf n)))
  induction n with
  | zero =>
    have h0 : ∀ s, H s 0 = Fin.elim0 := fun s ↦ funext fun i ↦ i.elim0
    simp [h0, stackHist]
  | succ n ih =>
    have h1 := lintegral_hist_shared ν hf hH hV rfl n hΦ
    have h2 := lintegral_hist_shared ν' (c := id) (w := fun _ ↦ 0) hf
      (V := fun s n ↦ f n (stackHist f s.1 n)) (H := fun s n ↦ stackHist f s.1 n)
      (fun s n ↦ funext fun i ↦ by rw [stackHist_apply]; simp) (fun _ _ ↦ rfl) rfl n hΦ
    have hfst : ∀ k, ((ν' k).prod (gaussianReal 0 1)).map (fun y ↦ y.1 + √0 * y.2) = ν' k := by
      intro k
      simp only [Real.sqrt_zero, zero_mul, add_zero]
      exact measurePreserving_fst.map_eq
    simp only [← hν'] at h1
    simp only [id, hfst] at h2
    rw [h1]
    refine Eq.trans (ih (Φ := fun h ↦ ∫⁻ y, Φ (Fin.snoc (α := fun _ ↦ α × ℝ) h (f n h, y))
      ∂ν' (f n h)) ?_) h2.symm
    exact BatchedBandits.HY.measurable_comp_arm (F := fun a h ↦ ∫⁻ y, Φ (Fin.snoc
      (α := fun _ ↦ α × ℝ) h (a, y)) ∂ν' a) (fun a ↦ Measurable.lintegral_prod_right'
        (f := fun z : (Fin n → α × ℝ) × ℝ ↦ Φ (Fin.snoc (α := fun _ ↦ α × ℝ) z.1 (a, z.2)))
          (hΦ.comp (measurable_snoc.comp (measurable_fst.prodMk (by fun_prop))))) (hf n)

end Shared

section Core

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))
  (π : DiscretePolicy α)

/-- The proportions of the batches `≤ n` depend only on the rewards received in the batches `< n`,
those of the arms that were pulled (`coreProps_congr` asks for the rewards of every arm). -/
lemma coreProps_congr_of_pulled (T : ℕ) (m₀ sc u : ℝ) {y y' : ℕ → α → ℝ} {n : ℕ} (hn : n ≤ π.grid.m)
    (h : ∀ s < batchStart π T n, y s (coreArm e π T m₀ sc u y s) =
      y' s (coreArm e π T m₀ sc u y s)) :
    coreProps e π T m₀ sc u y (n + 1) = coreProps e π T m₀ sc u y' (n + 1) := by
  have hprev : coreProps e π T m₀ sc u y n = coreProps e π T m₀ sc u y' n := by
    cases n with
    | zero => rfl
    | succ n =>
      exact coreProps_congr_of_pulled T m₀ sc u (Nat.le_of_succ_le hn) fun s hs ↦
        h s (hs.trans_le (batchStart_mono π T (Nat.le_succ n)))
  have hobs : obsPathOf π T m₀ sc y (coreArmOf e π T (coreProps e π T m₀ sc u y n)) n =
      obsPathOf π T m₀ sc y' (coreArmOf e π T (coreProps e π T m₀ sc u y n)) n := by
    ext t k
    refine congrArg _ (sum_congr rfl fun s hs ↦ ?_)
    obtain ⟨hs1, rfl⟩ := mem_filter.1 hs
    have h1 := h s (mem_range.1 hs1)
    simp only [coreArm, coreArmOf,
      coreProps_of_lt e π T m₀ sc u y (batchIndex_lt π (mem_range.1 hs1)) hn] at h1 ⊢
    rw [h1]
  funext j
  simp only [coreProps, ← hprev, hobs]

/-- **Causality**: the arm of the round `s` depends only on the rewards received before `s`, those
of the arms that were pulled. -/
lemma coreArm_congr_of_pulled (T : ℕ) (m₀ sc u : ℝ) {y y' : ℕ → α → ℝ} {s : ℕ}
    (h : ∀ s' < s, y s' (coreArm e π T m₀ sc u y s') = y' s' (coreArm e π T m₀ sc u y s')) :
    coreArm e π T m₀ sc u y s = coreArm e π T m₀ sc u y' s := by
  have hi := (batchIndex_spec π T s).1
  simp only [coreArm, coreArmOf]
  rw [coreProps_of_lt e π T m₀ sc u y (Nat.lt_succ_self _) hi,
    coreProps_of_lt e π T m₀ sc u y' (Nat.lt_succ_self _) hi,
    coreProps_congr_of_pulled e π T m₀ sc u hi.le fun s' hs' ↦
      h s' (hs'.trans_le (batchIndex_spec π T s).2)]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **The regret of the core** [INC-P001, proof of `thm:u-upper`, Step 1]. Let the discretization
`π_T[m₀, σ]` pull the virtual arms `W`, where the virtual arm `k` returns the next value of the
stack of `c k` plus `√w_k` times the noise of the round. For the gaps of the instance `ν'` of the
laws of `X + √w_k G`, its mean loss is its regret on `ν'`. -/
lemma lintegral_core_eq_randomizedRegret (ν : Kernel α ℝ) [IsMarkovKernel ν] {c : α → α}
    {w : α → ℝ} {ν' : Kernel α ℝ} [IsMarkovKernel ν']
    (hν' : ∀ k, ν' k = ((ν (c k)).prod (gaussianReal 0 1)).map fun y ↦ y.1 + √(w k) * y.2)
    (T : ℕ) (m₀ sc : ℝ) {W : ℝ → (α → ℕ → ℝ) × (ℕ → ℝ) → ℕ → α}
    (hW : ∀ u s n, W u s n = coreArm e π T m₀ sc u (fun i k ↦ s.1 (c (W u s i))
      (pullCount (fun j (_ : Unit) ↦ c (W u s j)) (c (W u s i)) i ()) + √(w k) * s.2 i) n) :
    ∫⁻ u in Set.Icc (0 : ℝ) 1, ∫⁻ s, ENNReal.ofReal (∑ n ∈ range T, Bandits.gap ν' (W u s n))
      ∂((Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).prod
        (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)) =
    randomizedRegret (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun u ↦ Algorithm.deterministic
      (fun r p ↦ coreArm e π T m₀ sc u (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
      (measurable_coreArm_histReward_left e π T m₀ sc u)) ν' T := by
  refine lintegral_congr fun u ↦ ?_
  obtain ⟨f, hf⟩ : ∃ f : (r : ℕ) → (Fin r → α × ℝ) → α, ∀ r x, f r x =
      coreArm e π T m₀ sc u (fun s _ ↦ if hs : s < r then (x ⟨s, hs⟩).2 else 0) r :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hfm : ∀ r, Measurable (f r) := fun r ↦ by
    simp only [funext (hf r)]
    exact (measurable_coreArmOf e π T r).comp (measurable_coreProps_comp e π T sc
      measurable_const measurable_const (Measurable.of_eval fun s ↦ Measurable.of_eval fun _ ↦ by
        split_ifs <;> fun_prop) π.grid.m)
  have hG : Measurable fun h : Fin T → α × ℝ ↦
      ENNReal.ofReal (∑ i, Bandits.gap ν' (h i).1) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦
      (measurable_of_finite (Bandits.gap ν')).comp (measurable_fst.comp (measurable_pi_apply i)))
  have h1 := lintegral_shared_eq ν hfm (V := W u) (fun _ _ ↦ rfl) (fun s n ↦ by
    have hWs : W u s = coreArm e π T m₀ sc u fun i k ↦ s.1 (c (W u s i))
      (pullCount (fun j (_ : Unit) ↦ c (W u s j)) (c (W u s i)) i ()) + √(w k) * s.2 i :=
        funext (hW u s)
    rw [hf, hW]
    refine coreArm_congr_of_pulled e π T m₀ sc u fun i hi ↦ ?_
    rw [← hWs]
    simp [hi]) hν' T hG
  have h2 := (regret_eq_lintegral_stack (X := id) measurable_id Measure.map_id T hfm
    (ν := ν') (v := fun x s ↦ f s (stackHist f x s)) fun _ _ ↦ rfl).2
  have h3 : Algorithm.deterministic (fun r p ↦ coreArm e π T m₀ sc u
      (fun s _ ↦ LMLExplore.Bandits.histReward p.1 s) r)
      (measurable_coreArm_histReward_left e π T m₀ sc u) =
      Algorithm.deterministic (fun r p ↦ f r (histPairs p.1))
        fun r ↦ (hfm r).comp ((measurable_histPairs r).comp measurable_fst) := by
    simp only [hf, LMLExplore.Bandits.histReward_def]
    rfl
  beta_reduce
  rw [h3, h2]
  refine Eq.trans (lintegral_congr fun s ↦ ?_) (h1.trans (lintegral_congr fun x ↦ ?_))
  · rw [← Fin.sum_univ_eq_sum_range (fun n ↦ Bandits.gap ν' (W u s n))]
  · congr 1
    have h4 := sum_pullCount_mul (A := fun j (_ : Unit) ↦ f j (stackHist f x j)) ()
      (Bandits.gap ν') T
    rw [sum_congr rfl fun k _ ↦ mul_comm (Bandits.gap ν' k) _, h4,
      ← Fin.sum_univ_eq_sum_range (fun s ↦ Bandits.gap ν' (f s (stackHist f x s)))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [stackHist_apply]

end Core

end Incognita.P001
