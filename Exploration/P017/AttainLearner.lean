/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.AttainBlocks
public import Incognita.StochasticBandits.FollowTheGame

/-! # P017, `thm:attain`: runs with tests, as one learner

The learner of the proof of [INC-P017, Theorem `thm:attain`]. A run is a sequence of blocks: the arm
of the next block is drawn from a kernel `π n`, given the arms and the virtual rewards of the `n`
past blocks. After the block `n`, every arm is pulled `D n` times (the test samples), and the run is
continued if its blocks and these samples pass the test `G n`; otherwise **the same run starts
again** from scratch.

This is a variant of [INC-P017, Definition `def:blockpolicy`]: the test samples follow the blocks
instead of a schedule in rounds, each test uses fresh samples, and all the runs have the same first
size. The theorem only asks for some policy.

* `lintegral_infinitePi_update`: a coordinate of a product law can be drawn again.
* `exists_algorithm_tested`: the learner, with the dynamic programming inequality of its blocks.

Draft (not reviewed, namespace `Incognita.Exploration.P017`), without `sorry`: a part of the proof
of [INC-P017, Theorem `thm:attain`]. It waits for the proof pull requests of `attain_upper`, which
move it to `Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning

open scoped ENNReal

namespace Incognita.Exploration.P017

open Incognita.StochasticBandits.LimitGame

/-- A coordinate of a product law can be drawn again. -/
lemma lintegral_infinitePi_update {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) {f : (ι → X) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, ∫⁻ x, f (Function.update x i₀ y) ∂Measure.infinitePi μ ∂μ i₀ =
      ∫⁻ x, f x ∂Measure.infinitePi μ := by
  have hu : Measurable fun q : X × (ι → X) ↦ Function.update q.2 i₀ q.1 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using measurable_fst
    · simp only [Function.update_of_ne hi]
      fun_prop
  have h : ((μ i₀).prod (Measure.infinitePi μ)).map (fun q ↦ Function.update q.2 i₀ q.1) =
      Measure.infinitePi μ := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply hu (.pi s.countable_toSet fun i _ ↦ ht i)]
    by_cases hi : i₀ ∈ s
    · have : (fun q : X × (ι → X) ↦ Function.update q.2 i₀ q.1) ⁻¹' (Set.pi s t) =
          t i₀ ×ˢ Set.pi (s.erase i₀ : Finset ι) t := by
        ext q
        simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, mem_erase]
        refine ⟨fun h ↦ ⟨by simpa using h i₀ hi, fun i hi' ↦ by simpa [hi'.1] using h i hi'.2⟩,
          fun h i his ↦ ?_⟩
        rcases eq_or_ne i i₀ with rfl | hne
        · simpa using h.1
        · simpa [hne] using h.2 i ⟨hne, his⟩
      rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ ht i,
        mul_prod_erase s (fun i ↦ μ i (t i)) hi]
    · have : (fun q : X × (ι → X) ↦ Function.update q.2 i₀ q.1) ⁻¹' (Set.pi s t) =
          Set.univ ×ˢ Set.pi s t := by
        ext q
        simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_prod, Set.mem_univ, true_and]
        refine forall₂_congr fun i his ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem his hi)]
      rw [this, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ fun i _ ↦ ht i]
  calc _ = ∫⁻ q, f (Function.update q.2 i₀ q.1) ∂(μ i₀).prod (Measure.infinitePi μ) :=
        (lintegral_prod _ (hf.comp hu).aemeasurable).symm
    _ = _ := by rw [← lintegral_map hf hu, h]

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

open scoped Classical in
/-- **Runs with tests, as one learner** [INC-P017, proof of Theorem `thm:attain`]. The block of rank
`i` of an arm has `Λ i` rounds, and its virtual reward is `Z i (x, g)`, for its rewards `x` and an
independent Gaussian noise `g`. The cost `V t n h a` of the next `t` rounds, at the beginning of the
block `n` of a run, with the arm `a`, after the arms and the virtual rewards `h`, is at most the
cost of this block and of its test samples, and the cost of the rounds after them: the run goes on
if the test `G n` is passed, and starts again otherwise. -/
lemma exists_algorithm_tested [DecidableEq α] (π : ∀ n, Kernel (Fin n → α × ℝ) α)
    [∀ n, IsMarkovKernel (π n)]
    {Λ D : ℕ → ℕ} (hΛ : ∀ i, 1 ≤ Λ i) {Z : ℕ → (ℕ → ℝ) × ℝ → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hZΛ : ∀ i x x' g, (∀ j < Λ i, x j = x' j) → Z i (x, g) = Z i (x', g))
    {G : ∀ n, Set ((Fin (n + 1) → α × ℝ) × (α × ℕ → ℝ))} (hG : ∀ n, MeasurableSet (G n))
    (hGD : ∀ n h z z', (∀ k, ∀ i < D n, z (k, i) = z' (k, i)) → ((h, z) ∈ G n ↔ (h, z') ∈ G n)) :
    ∃ alg : Algorithm Unit α ℝ, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (c : α → ℝ≥0∞) (C : ℝ≥0∞),
      (∀ a, c a ≤ C) → ∃ V : ℕ → ∀ n, (Fin n → α × ℝ) → α → ℝ≥0∞,
        (∀ t n, Measurable fun q : (Fin n → α × ℝ) × α ↦ V t n q.1 q.2) ∧ Monotone V ∧
        (∀ n h a, V 0 n h a = 0) ∧ (∀ t n h a, V t n h a ≤ t * C) ∧
        (∀ t n h a, V (t + 1) n h a ≤
          ((min (t + 1) (Λ (pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a)) : ℕ) : ℝ≥0∞) * c a +
            Fintype.card α * D n * C +
          ∫⁻ x, ∫⁻ z, (if (Fin.snoc h (a, Z (pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a) x), z)
              ∈ G n then
            ∫⁻ a', V (t + 1 - Λ (pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a)) (n + 1)
              (Fin.snoc h (a, Z (pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a) x)) a' ∂π (n + 1)
                (Fin.snoc h (a, Z (pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a) x))
            else ∫⁻ a', V (t + 1) 0 default a' ∂π 0 default)
            ∂(Measure.infinitePi fun p : α × ℕ ↦ ν p.1) ∂blockLaw (ν a)) ∧
        ∀ T, ∫⁻ ω, ∑ t ∈ range T, c (IT.action t ω) ∂(trajMeasure alg (Environment.bandit ν)) ≤
          ∫⁻ a, V T 0 default a ∂π 0 default := by
  set K := Fintype.card α
  have hK : 0 < K := Fintype.card_pos
  let v₀ : ℕ → α × ℝ := fun _ ↦ (Classical.arbitrary α, 0)
  let e : Fin K ≃ α := (Fintype.equivFin α).symm
  let e' : ℕ → α := fun i ↦ e ⟨i % K, Nat.mod_lt _ hK⟩
  -- the rank of the block, and its rounds
  let rk : (ℕ × (ℕ → α × ℝ) × α) → ℕ := fun m ↦
    pullCount' (𝓞 := Unit) m.1 (fun j ↦ ((), m.2.1 j)) m.2.2
  have hrk : Measurable rk := by
    refine measurable_from_prod_countable_right fun n ↦ ?_
    exact (measurable_uncurry_pullCount' (𝓞 := Unit) (R := ℝ) n).comp
      (f := fun q : (ℕ → α × ℝ) × α ↦ ((fun j ↦ ((), q.1 j) : Hist Unit α ℝ n), q.2)) (by fun_prop)
  let ℓ : (ℕ × (ℕ → α × ℝ) × α) → ℕ := fun m ↦ Λ (rk m)
  have hℓ : Measurable ℓ := (measurable_of_countable Λ).comp hrk
  let L : (ℕ × (ℕ → α × ℝ) × α) → ℕ := fun m ↦ ℓ m + K * D m.1
  have hL : Measurable L := hℓ.add ((measurable_of_countable fun n ↦ K * D n).comp measurable_fst)
  let arm : (ℕ × (ℕ → α × ℝ) × α) × ℕ → α := fun p ↦
    if p.2 < ℓ p.1 then p.1.2.2 else e' (p.2 - ℓ p.1)
  have hlt : MeasurableSet {p : (ℕ × (ℕ → α × ℝ) × α) × ℕ | p.2 < ℓ p.1} :=
    measurableSet_lt measurable_snd (hℓ.comp measurable_fst)
  have harm : Measurable arm := Measurable.ite hlt (by fun_prop)
    ((measurable_of_countable e').comp (measurable_snd.sub (hℓ.comp measurable_fst)))
  -- the buffer
  have hup : Measurable fun q : (ℕ × ℝ) × (ℕ → ℝ) ↦ Function.update q.2 q.1.1 q.1.2 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const (by fun_prop)) (by fun_prop)
      (by fun_prop)
  have hup' : Measurable fun q : ((α × ℕ) × ℝ) × (α × ℕ → ℝ) ↦
      Function.update q.2 q.1.1 q.1.2 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const (by fun_prop)) (by fun_prop)
      (by fun_prop)
  let w : ((ℕ × (ℕ → α × ℝ) × α) × ℕ) × ((ℕ → ℝ) × (α × ℕ → ℝ)) × ℝ →
      ((ℕ → ℝ) × (α × ℕ → ℝ)) := fun p ↦ if p.1.2 < ℓ p.1.1 then
    (Function.update p.2.1.1 p.1.2 p.2.2, p.2.1.2) else
      (p.2.1.1, Function.update p.2.1.2 (e' (p.1.2 - ℓ p.1.1), (p.1.2 - ℓ p.1.1) / K) p.2.2)
  have hw : Measurable w := by
    have h1 : Measurable fun p : ((ℕ × (ℕ → α × ℝ) × α) × ℕ) × ((ℕ → ℝ) × (α × ℕ → ℝ)) × ℝ ↦
        p.1.2 - ℓ p.1.1 := measurable_fst.snd.sub (hℓ.comp measurable_fst.fst)
    exact Measurable.ite (measurable_fst hlt)
      (Measurable.prodMk (hup.comp (by fun_prop : Measurable fun p : ((ℕ × (ℕ → α × ℝ) × α) × ℕ) ×
        ((ℕ → ℝ) × (α × ℕ → ℝ)) × ℝ ↦ ((p.1.2, p.2.2), p.2.1.1))) (by fun_prop))
      (Measurable.prodMk (by fun_prop) (hup'.comp (((measurable_of_countable
        fun q ↦ (e' q, q / K)).comp h1 |>.prodMk (by fun_prop)).prodMk (by fun_prop))))
  -- the memory after the block
  let v' : (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) → ℕ → α × ℝ := fun q ↦
    Function.update q.1.1.2.1 q.1.1.1 (q.1.1.2.2, Z (rk q.1.1) (q.1.2.1, q.2))
  have hv' : Measurable v' := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    simp only [v', Function.update_apply]
    have h1 : Measurable fun p : ℕ × ((ℕ → ℝ) × ℝ) ↦ Z p.1 p.2 :=
      measurable_from_prod_countable_right hZ
    exact Measurable.ite (measurableSet_eq_fun measurable_const (by fun_prop))
      (Measurable.prodMk (by fun_prop) (h1.comp (Measurable.prodMk (hrk.comp (by fun_prop))
        (by fun_prop)))) (by fun_prop)
  have hr : Measurable fun q : (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) ↦
      q.1.1.1 := by fun_prop
  have hP : MeasurableSet {q : (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) |
      ((fun i ↦ v' q i : Fin (q.1.1.1 + 1) → α × ℝ), q.1.2.2) ∈ G q.1.1.1} := by
    have h : MeasurableSet {p : ℕ × (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) |
        ((fun i ↦ v' p.2 i : Fin (p.1 + 1) → α × ℝ), p.2.1.2.2) ∈ G p.1} := by
      refine measurableSet_setOfPred.2 (measurable_from_prod_countable_right fun n ↦ ?_)
      exact measurableSet_setOfPred.1 ((hG n).preimage
        (f := fun q : (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) ↦
          ((fun i ↦ v' q i : Fin (n + 1) → α × ℝ), q.1.2.2)) (by fun_prop))
    exact h.preimage (hr.prodMk measurable_id)
  let κ : ℕ → Kernel (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ)
      (ℕ × (ℕ → α × ℝ) × α) := fun n ↦ ((Kernel.deterministic v' hv') ×ₖ
    ((π (n + 1)).comap (fun q i ↦ v' q i) (by fun_prop))).map fun p ↦ (n + 1, p.1, p.2)
  let κ' : Kernel (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ)
      (ℕ × (ℕ → α × ℝ) × α) := ⟨fun q ↦ κ q.1.1.1 q,
    (measurable_from_prod_countable_right
      (f := fun p : ℕ × (((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ) ↦ κ p.1 p.2)
      fun n ↦ (κ n).measurable).comp (hr.prodMk measurable_id)⟩
  have hκ : ∀ n, IsMarkovKernel (κ n) := fun n ↦ Kernel.IsMarkovKernel.map _ (by fun_prop)
  have hκ' : IsMarkovKernel κ' := ⟨fun q ↦ inferInstanceAs (IsProbabilityMeasure (κ _ q))⟩
  let μ₀ : Measure (ℕ × (ℕ → α × ℝ) × α) := (π 0 default).map fun a ↦ (0, v₀, a)
  have hst : Measurable fun a : α ↦ ((0, v₀, a) : (ℕ × (ℕ → α × ℝ) × α)) := by fun_prop
  let N : Kernel ((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) (ℕ × (ℕ → α × ℝ) × α) :=
    (Kernel.const _ (gaussianReal 0 1) ⊗ₖ Kernel.piecewise hP κ' (Kernel.const _ μ₀)).snd
  let ψ : ((ℕ × (ℕ → α × ℝ) × α) → ℝ≥0∞) →
      ((ℕ × (ℕ → α × ℝ) × α) × ((ℕ → ℝ) × (α × ℕ → ℝ))) × ℝ → ℝ≥0∞ := fun f q ↦
    ∫⁻ m', f m' ∂(Kernel.piecewise hP κ' (Kernel.const _ μ₀)) q
  have hψ : ∀ f, Measurable f → Measurable (ψ f) := fun f hf ↦ hf.lintegral_kernel
  have hN : ∀ m x (f : (ℕ × (ℕ → α × ℝ) × α) → ℝ≥0∞), Measurable f →
      ∫⁻ m', f m' ∂N (m, x) = ∫⁻ g, ψ f ((m, x), g) ∂gaussianReal 0 1 := fun m x f hf ↦ by
    rw [Kernel.lintegral_snd _ _ hf]
    exact Kernel.lintegral_compProd _ _ _ (f := fun p ↦ f p.2) (hf.comp measurable_snd)
  have hψ' : ∀ q (f : (ℕ × (ℕ → α × ℝ) × α) → ℝ≥0∞), Measurable f → ψ f q =
      if ((fun i ↦ v' q i : Fin (q.1.1.1 + 1) → α × ℝ), q.1.2.2) ∈ G q.1.1.1 then
        ∫⁻ a', f (q.1.1.1 + 1, v' q, a') ∂π (q.1.1.1 + 1) (fun i ↦ v' q i)
        else ∫⁻ a', f (0, v₀, a') ∂π 0 default := fun q f hf ↦ by
    simp only [ψ]
    rw [Kernel.piecewise_apply]
    split_ifs with h1 h2 h2
    · change ∫⁻ m', f m' ∂κ q.1.1.1 q = _
      rw [Kernel.map_apply _ (by fun_prop), lintegral_map hf (by fun_prop), Kernel.prod_apply,
        Kernel.deterministic_apply, Kernel.comap_apply,
        lintegral_prod (fun p ↦ f (q.1.1.1 + 1, p.1, p.2)) (hf.comp (by fun_prop)).aemeasurable]
      exact lintegral_dirac' _ (Measurable.lintegral_prod_right'
        (f := fun p : (ℕ → α × ℝ) × α ↦ f (q.1.1.1 + 1, p.1, p.2)) (hf.comp (by fun_prop)))
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [Kernel.const_apply, lintegral_map hf hst]
  -- what is read at the end of a block
  let R : (ℕ × (ℕ → α × ℝ) × α) → ℕ → ((ℕ → ℝ) × (α × ℕ → ℝ)) → ((ℕ → ℝ) × (α × ℕ → ℝ)) →
      Prop := fun m j x x' ↦ (∀ i < j, i < ℓ m → x.1 i = x'.1 i) ∧
    ∀ k i, (e.symm k : ℕ) + K * i + ℓ m < j → x.2 (k, i) = x'.2 (k, i)
  have hRs : ∀ m j x x' y, j < L m → R m j x x' →
      R m (j + 1) (w ((m, j), x, y)) (w ((m, j), x', y)) := fun m j x x' y _ hR ↦ by
    by_cases hj : j < ℓ m
    · refine ⟨fun i hi hi' ↦ ?_, fun k i hi ↦ by omega⟩
      simp only [w, hj, ite_true, Function.update_apply]
      split_ifs with h
      · rfl
      · exact hR.1 i (by omega) hi'
    · refine ⟨fun i hi hi' ↦ ?_, fun k i hi ↦ ?_⟩
      · simp only [w, hj, ite_false]
        exact hR.1 i (by omega) hi'
      · simp only [w, hj, ite_false, Function.update_apply]
        split_ifs with h
        · rfl
        · refine hR.2 k i (lt_of_le_of_ne (by omega) fun h' ↦ h ?_)
          have h1 : j - ℓ m = (e.symm k : ℕ) + K * i := by omega
          have h2 : (e.symm k : ℕ) < K := (e.symm k).isLt
          have h3 : e' (j - ℓ m) = k := by
            simp only [e', h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, Fin.eta,
              Equiv.apply_symm_apply]
          rw [h3, h1, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt h2, zero_add]
  have hRL : ∀ m x x', R m (L m) x x' → N (m, x) = N (m, x') := fun m x x' hR ↦ by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [hN _ _ _ hf, hN _ _ _ hf]
    refine lintegral_congr fun g ↦ ?_
    have h1 : v' ((m, x), g) = v' ((m, x'), g) := by
      simp only [v', hZΛ (rk m) x.1 x'.1 g fun j hj ↦ hR.1 j (Nat.lt_add_right _ hj) hj]
    have h2 : ((fun i ↦ v' ((m, x'), g) i : Fin (m.1 + 1) → α × ℝ), x.2) ∈ G m.1 ↔
        ((fun i ↦ v' ((m, x'), g) i : Fin (m.1 + 1) → α × ℝ), x'.2) ∈ G m.1 := by
      refine hGD _ _ _ _ fun k i hi ↦ hR.2 k i ?_
      have h3 : (e.symm k : ℕ) < K := (e.symm k).isLt
      have h4 : K * (i + 1) ≤ K * D m.1 := Nat.mul_le_mul_left K hi
      simp only [L]
      rw [Nat.mul_succ] at h4
      omega
    rw [hψ' _ _ hf, hψ' _ _ hf]
    simp only [h1, h2]
  obtain ⟨alg, halg⟩ := exists_algorithm_blocks μ₀ harm hL (fun m ↦ Nat.le_add_right_of_le (hΛ _))
    hw (fun _ ↦ 0, fun _ ↦ 0) N R (fun m x x' ↦ ⟨fun i hi ↦ by omega, fun k i hi ↦ by omega⟩) hRs
    hRL
  refine ⟨alg, fun ν _ c C hc ↦ ?_⟩
  obtain ⟨V, hVm, hVmono, hV0, hVC, hV, hVT⟩ := halg ν c
  let pad : ∀ n, (Fin n → α × ℝ) → ℕ → α × ℝ := fun n h i ↦
    if hi : i < n then h ⟨i, hi⟩ else v₀ i
  have hpad : ∀ n, Measurable (pad n) := fun n ↦ by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i < n
    · simpa only [pad, hi, dite_true] using measurable_pi_apply _
    · simpa only [pad, hi, dite_false] using measurable_const
  have hpad' : ∀ n h (i : Fin n), pad n h i = h i := fun n h i ↦ by simp [pad]
  have hpad0 : pad 0 default = v₀ := by funext i; simp [pad]
  refine ⟨fun t n h a ↦ V t (n, pad n h, a), fun t n ↦ (hVm t).comp (by fun_prop),
    fun _ _ h n x a ↦ hVmono h _, fun n h a ↦ hV0 _, fun t n h a ↦ hVC C hc t _,
    fun t n h a ↦ ?_, fun T ↦ ?_⟩
  · set r := pullCount' (𝓞 := Unit) n (fun j ↦ ((), h j)) a
    set m : ℕ × (ℕ → α × ℝ) × α := (n, pad n h, a)
    have hrm : rk m = r := by simp only [rk, m, hpad', r]
    have hℓm : ℓ m = Λ r := by simp only [ℓ, hrm]
    have hLm : L m = Λ r + K * D n := by simp only [L, hℓm, m]
    have hf := hVm (t + 1 - L m)
    change V (t + 1) m ≤ _
    rw [hV m ((Measure.infinitePi fun _ : ℕ ↦ ν a).prod (Measure.infinitePi fun p : α × ℕ ↦ ν p.1))
      ?_ (t + 1)]
    · refine add_le_add ?_ ?_
      · -- the cost of the block
        have h1 : min (t + 1) (L m) ≤ min (t + 1) (Λ r) + K * D n := by omega
        refine (sum_le_sum_of_subset (range_mono h1)).trans ?_
        rw [sum_range_add]
        refine add_le_add (le_of_eq ?_) ((sum_le_sum fun j _ ↦ hc _).trans_eq ?_)
        · rw [sum_congr rfl fun j hj ↦ congrArg c (show arm (m, j) = a from ite_eq_left (by
            have := mem_range.1 hj
            change j < ℓ m
            omega)), sum_const, card_range, nsmul_eq_mul]
        · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      · -- the rounds after the block
        have h1 : Measurable fun x ↦ ∫⁻ m', V (t + 1 - L m) m' ∂N (m, x) :=
          hf.lintegral_kernel.comp measurable_prodMk_left
        rw [lintegral_prod _ h1.aemeasurable, blockLaw]
        have h2 : ∀ x : ℕ → ℝ, ∫⁻ z, ∫⁻ m', V (t + 1 - L m) m' ∂N (m, (x, z))
              ∂(Measure.infinitePi fun p : α × ℕ ↦ ν p.1) =
            ∫⁻ g, ∫⁻ z, ψ (V (t + 1 - L m)) ((m, (x, z)), g)
              ∂(Measure.infinitePi fun p : α × ℕ ↦ ν p.1) ∂gaussianReal 0 1 := fun x ↦ by
          simp only [hN _ _ _ hf]
          exact lintegral_lintegral_swap ((hψ _ hf).comp (by fun_prop :
            Measurable fun p : (α × ℕ → ℝ) × ℝ ↦ ((m, (x, p.1)), p.2))).aemeasurable
        simp only [h2]
        have h3 : Measurable fun p : (ℕ → ℝ) × ℝ ↦ ∫⁻ z, ψ (V (t + 1 - L m)) ((m, (p.1, z)), p.2)
            ∂(Measure.infinitePi fun p : α × ℕ ↦ ν p.1) :=
          Measurable.lintegral_prod_right' ((hψ _ hf).comp (by fun_prop :
            Measurable fun q : ((ℕ → ℝ) × ℝ) × (α × ℕ → ℝ) ↦ ((m, (q.1.1, q.2)), q.1.2)))
        rw [← lintegral_prod _ h3.aemeasurable]
        refine lintegral_mono fun x ↦ lintegral_mono fun z ↦ ?_
        have h4 : v' ((m, (x.1, z)), x.2) = pad (n + 1) (Fin.snoc h (a, Z r x)) := by
          funext i
          simp only [v', hrm, m, pad, Function.update_apply, Fin.snoc]
          rcases lt_trichotomy i n with hi | rfl | hi
          · simp [hi, hi.ne, Nat.lt_succ_of_lt hi]
          · simp
          · simp [hi.ne', hi.not_gt, Nat.not_lt.2 (Nat.succ_le_of_lt hi)]
        rw [hψ' _ _ hf]
        simp only [h4, hpad']
        change (if (Fin.snoc h (a, Z r x), z) ∈ G n then _ else _) ≤ _
        split_ifs
        · exact lintegral_mono fun a' ↦ hVmono (by omega) _
        · rw [hpad0]
          exact lintegral_mono fun a' ↦ hVmono (Nat.sub_le _ _) _
    · -- an entry of the buffer can be drawn again
      intro j hj f hf
      by_cases hj' : j < ℓ m
      · have h1 : arm (m, j) = a := ite_eq_left hj'
        have h2 : Measurable fun q : (ℝ × (α × ℕ → ℝ)) × (ℕ → ℝ) ↦
            f (Function.update q.2 j q.1.1, q.1.2) := hf.comp (Measurable.prodMk
          (hup.comp (by fun_prop : Measurable fun q : (ℝ × (α × ℕ → ℝ)) × (ℕ → ℝ) ↦
            ((j, q.1.1), q.2))) (by fun_prop))
        simp only [w, hj', ite_true, h1]
        rw [lintegral_prod_symm' _ hf]
        refine (lintegral_congr fun y ↦ lintegral_prod_symm' _ (h2.comp (by fun_prop :
          Measurable fun q : (ℕ → ℝ) × (α × ℕ → ℝ) ↦ ((y, q.2), q.1)))).trans ?_
        refine (lintegral_lintegral_swap (f := fun y z ↦ ∫⁻ x, f (Function.update x j y, z)
          ∂Measure.infinitePi fun _ ↦ ν a) h2.lintegral_prod_right'.aemeasurable).trans ?_
        exact lintegral_congr fun z ↦ lintegral_infinitePi_update (fun _ ↦ ν a) j
          (f := fun x ↦ f (x, z)) (hf.comp (by fun_prop))
      · obtain ⟨i, hi⟩ : ∃ i, i = (e' (j - ℓ m), (j - ℓ m) / K) := ⟨_, rfl⟩
        have h1 : arm (m, j) = i.1 := (ite_eq_right hj').trans (by rw [hi])
        have h2 : Measurable fun q : (ℝ × (ℕ → ℝ)) × (α × ℕ → ℝ) ↦
            f (q.1.2, Function.update q.2 i q.1.1) := hf.comp (Measurable.prodMk (by fun_prop)
          (hup'.comp (by fun_prop : Measurable fun q : (ℝ × (ℕ → ℝ)) × (α × ℕ → ℝ) ↦
            ((i, q.1.1), q.2))))
        simp only [w, hj', ite_false, h1, ← hi]
        rw [lintegral_prod _ hf.aemeasurable]
        refine (lintegral_congr fun y ↦ lintegral_prod _ (h2.comp (by fun_prop :
          Measurable fun q : (ℕ → ℝ) × (α × ℕ → ℝ) ↦ ((y, q.1), q.2))).aemeasurable).trans ?_
        refine (lintegral_lintegral_swap (f := fun y x ↦ ∫⁻ z, f (x, Function.update z i y)
          ∂Measure.infinitePi fun p : α × ℕ ↦ ν p.1) h2.lintegral_prod_right'.aemeasurable).trans ?_
        exact lintegral_congr fun x ↦ lintegral_infinitePi_update (fun p : α × ℕ ↦ ν p.1) i
          (f := fun z ↦ f (x, z)) (hf.comp (by fun_prop))
  · refine (hVT T).trans_eq ?_
    rw [lintegral_map (hVm T) hst]
    simp only [hpad0]

end Incognita.Exploration.P017
