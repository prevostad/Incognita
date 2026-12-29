/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average

/-! # The Markov–Kakutani fixed point theorem

A commuting family of continuous affine maps of a nonempty compact convex set of a Hausdorff
topological vector space to itself has a common fixed point. The maps are defined on the whole
space, and are assumed continuous and affine on the convex set only.

The proof is the classical one: the images of the compact set by the averages
`(1/n) ∑_{k < n} f_i^k` (Mathlib's `birkhoffAverage`) have the finite intersection property, because
the averages commute, and a point `x` of all these images satisfies `f_i x - x ∈ (1/n) (K - K)` for
every `n`.

## Main statements

* `Convex.birkhoffAverage_mem`, `Convex.map_birkhoffAverage`: averages along the orbit of a map of
  a convex set to itself, and their images by a map that is affine on the convex set.
* `IsCompact.exists_forall_eq_of_commute`: the Markov–Kakutani theorem.
-/

@[expose] public section

open Filter Set Topology Pointwise

section Average

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E} {f g : E → E}

/-- The average of the first `n + 1` points of an orbit in a convex set is in this set. -/
lemma Convex.birkhoffAverage_mem (hK : Convex ℝ K) (hf : MapsTo f K K) (n : ℕ) {x : E}
    (hx : x ∈ K) : birkhoffAverage ℝ f id (n + 1) x ∈ K := by
  rw [birkhoffAverage, birkhoffSum, Finset.smul_sum]
  refine hK.sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦ hf.iterate k hx
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

/-- The average of the first `n + 2` points of an orbit is a convex combination of the average of
the first `n + 1` points and of the last point. -/
lemma birkhoffAverage_id_add_two (f : E → E) (n : ℕ) (x : E) :
    birkhoffAverage ℝ f id (n + 2) x = ((n + 1 : ℝ) / (n + 2)) • birkhoffAverage ℝ f id (n + 1) x +
      (1 / (n + 2 : ℝ)) • f^[n + 1] x := by
  have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [birkhoffAverage, birkhoffSum_succ, birkhoffAverage, Pi.add_apply, smul_add, smul_smul]
  push_cast
  congr 2
  · field_simp
  · rw [one_div]

/-- A map `g` that is affine on a convex set `K` and commutes with `f : K → K` on `K` commutes with
the averages of `f` along its orbits in `K`. -/
lemma Convex.map_birkhoffAverage (hK : Convex ℝ K) (hf : MapsTo f K K)
    (hg : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • x + b • y) = a • g x + b • g y)
    (hfg : ∀ x ∈ K, g (f x) = f (g x)) (n : ℕ) {x : E} (hx : x ∈ K) :
    g (birkhoffAverage ℝ f id (n + 1) x) = birkhoffAverage ℝ f id (n + 1) (g x) := by
  have hiter : ∀ k, g (f^[k] x) = f^[k] (g x) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfg _ (hf.iterate k hx), ih]
  induction n with
  | zero => simp [birkhoffAverage]
  | succ n ih =>
    rw [birkhoffAverage_id_add_two, birkhoffAverage_id_add_two, ← ih, ← hiter]
    refine hg _ (hK.birkhoffAverage_mem hf n hx) _ (hf.iterate _ hx) _ _ (by positivity)
      (by positivity) ?_
    field_simp
    ring

end Average

/-- The **Markov–Kakutani fixed point theorem**: maps `A i` that send a nonempty compact convex set
`K` to itself, are continuous and affine on `K`, and commute on `K`, have a common fixed point
in `K`. -/
theorem IsCompact.exists_forall_eq_of_commute {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) {ι : Type*} {A : ι → E → E}
    (hmaps : ∀ i, MapsTo (A i) K K) (hcont : ∀ i, ContinuousOn (A i) K)
    (haff : ∀ i, ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      A i (a • x + b • y) = a • A i x + b • A i y)
    (hcomm : ∀ i j, ∀ x ∈ K, A i (A j x) = A j (A i x)) :
    ∃ x ∈ K, ∀ i, A i x = x := by
  -- the averages, their continuity on `K` and their commutation
  let P : ι × ℕ → E → E := fun p ↦ birkhoffAverage ℝ (A p.1) id (p.2 + 1)
  have hPm : ∀ p, MapsTo (P p) K K := fun p _ hx ↦ hKc.birkhoffAverage_mem (hmaps p.1) p.2 hx
  have hPc : ∀ p, ContinuousOn (P p) K := fun p ↦ by
    have hit : ∀ k, ContinuousOn (A p.1)^[k] K := fun k ↦ (hcont p.1).iterate (hmaps p.1) k
    exact (continuousOn_finsetSum _ fun k _ ↦ hit k).const_smul _
  have hPA : ∀ p j, ∀ x ∈ K, P p (A j x) = A j (P p x) := fun p j x hx ↦
    (hKc.map_birkhoffAverage (hmaps p.1) (haff j) (hcomm j p.1) p.2 hx).symm
  have hPP : ∀ p q, ∀ x ∈ K, P p (P q x) = P q (P p x) := fun p q x hx ↦ by
    refine hKc.map_birkhoffAverage (g := P p) (hmaps q.1) (fun y hy z hz a b ha hb hab ↦ ?_)
      (fun y hy ↦ hPA p q.1 y hy) q.2 hx
    have hit : ∀ k, (A p.1)^[k] (a • y + b • z) = a • (A p.1)^[k] y + b • (A p.1)^[k] z := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, haff p.1 _ ((hmaps p.1).iterate k hy) _
            ((hmaps p.1).iterate k hz) a b ha hb hab]
    simp only [P, birkhoffAverage, birkhoffSum, id, hit, Finset.sum_add_distrib, smul_add,
      ← Finset.smul_sum]
    rw [smul_comm a, smul_comm b]
  -- the images of `K` by the averages have a common point
  obtain ⟨x, hxK, hx⟩ : (K ∩ ⋂ p, P p '' K).Nonempty := by
    refine hK.inter_iInter_nonempty _ (fun p ↦ (hK.image_of_continuousOn (hPc p)).isClosed)
      fun u ↦ ?_
    classical
    induction u using Finset.induction_on with
    | empty => simpa using hne
    | insert p u _ ih =>
      obtain ⟨x, hxK, hx⟩ := ih
      refine ⟨P p x, hPm p hxK, mem_iInter₂.2 fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact ⟨x, hxK, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_iInter₂.1 hx q hq
        exact ⟨P p y, hPm p hy, (hPP p q y hy).symm⟩
  refine ⟨x, hxK, fun i ↦ sub_eq_zero.1 ?_⟩
  -- `A i x - x` is in `(1 / (n + 1)) (K - K)` for every `n`
  choose y hyK hy using fun n : ℕ ↦ mem_iInter.1 hx (i, n)
  have hsub : ∀ n : ℕ, A i x - x = ((n : ℝ) + 1)⁻¹ • ((A i)^[n + 1] (y n) - y n) := fun n ↦ by
    have h := birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ) (A i) id (n + 1) (y n)
    have h' := hPA (i, n) i (y n) (hyK n)
    rw [← hy n, ← h']
    simpa using h
  have hbdd : Bornology.IsVonNBounded ℝ (K - K) := by
    rw [sub_eq_add_neg]
    exact (hK.add hK.neg).isVonNBounded ℝ
  have hlim : Tendsto (fun _ : ℕ ↦ A i x - x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (hbdd.smul_tendsto_zero (Eventually.of_forall fun n ↦
      sub_mem_sub ((hmaps i).iterate (n + 1) (hyK n)) (hyK n)) h0).congr fun n ↦ ?_
    exact (hsub n).symm
  exact tendsto_nhds_unique tendsto_const_nhds hlim
