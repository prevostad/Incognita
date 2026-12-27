/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Noise

/-! # P015: the counts of a batch are decided at its start

Two facts on the runs of NAP for the proof of [INC-P015, Lemma `lem:noise`(iv)].

* `exists_replay`, `exists_batchCount_eq`: the actions and the counts of a batch are functions of
  the history at any round of the batch.
* `sum_noise_le_sum_rounds`: a linear form of the noises of the batches is a sum over the rounds,
  with a parameter that depends on the counts of the batch only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P015

/-! ### The counts of a batch are decided at its start -/

section Replay

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- From the history at a round `n ≥ t_{j-1}`, the rule of NAP gives the actions up to `t_j`: they
do not depend on the rewards of batch `j`, which are replaced by `0`. -/
lemma exists_replay (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) {j n : ℕ} (hj : 1 ≤ j)
    (hn : g.t (j - 1) ≤ n) {N : ℕ} (hN : n ≤ N) (hNj : N ≤ g.t j) :
    ∃ G : Hist Unit α ℝ n → Hist Unit α ℝ N, Measurable G ∧ ∀ ω' : ℕ → Round Unit α ℝ,
      (∀ m, IT.action m ω' = NAP.next e g β ω m (IT.hist m ω')) →
      (∀ i, (G (IT.hist n ω') i).action = IT.action i ω') ∧
        ∀ i : Fin N, (i : ℕ) < n → (G (IT.hist n ω') i).feedback = IT.feedback i ω' := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨id, measurable_id, fun ω' _ ↦ ⟨fun i ↦ rfl, fun i _ ↦ rfl⟩⟩
  | succ N hN ih =>
    obtain ⟨G, hG, hGr⟩ := ih (by omega)
    let x : Hist Unit α ℝ n → Round Unit α ℝ := fun h ↦ ((), NAP.next e g β ω N (G h), 0)
    have hx : Measurable x := measurable_const.prodMk
      (((NAP.measurable_next g e β ω N).comp hG).prodMk measurable_const)
    refine ⟨fun h ↦ (MeasurableEquiv.finSuccProd (Round Unit α ℝ) N).symm (G h, x h),
      (MeasurableEquiv.measurable _).comp (hG.prodMk hx), fun ω' hrun ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hGr ω' hrun
    have hb : g.batchOf N = (j - 1) + 1 :=
      g.batchOf_eq_iff.2 ⟨hn.trans hN, by rw [Nat.sub_add_cancel hj]; omega⟩
    have hnext : NAP.next e g β ω N (G (IT.hist n ω')) = IT.action N ω' := by
      rw [hrun N]
      exact NAP.next_congr e β ω hb hb (fun _ _ ↦ rfl) h1 fun i hi ↦ h2 i (hi.trans_le hn)
    simp only [MeasurableEquiv.finSuccProd_symm_apply]
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa [x, Round.action] using hnext
      | cast i => simpa using h1 i
    · induction i using Fin.lastCases with
      | last => simp at hi; omega
      | cast i => simpa using h2 i (by simpa using hi)

omit [Fintype α] [Nonempty α] in
lemma measurable_batchCount (g : Grid K) (j : ℕ) (c : α) {n : ℕ} :
    Measurable fun h : Hist Unit α ℝ n ↦ NAP.batchCount g h j c := by
  simp only [NAP.batchCount_eq_sub]
  exact (NAP.measurable_realCount g j c).sub (NAP.measurable_realCount g (j - 1) c)

/-- The counts of the batch of a round `n < t_ℓ` are a function of the history at `n`. -/
lemma exists_batchCount_eq (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) (n : ℕ) :
    ∃ M : Hist Unit α ℝ n → α → ℝ, (∀ c, Measurable fun h ↦ M h c) ∧
      ∀ ω' : ℕ → Round Unit α ℝ, (∀ m, IT.action m ω' = NAP.next e g β ω m (IT.hist m ω')) →
      ∀ ℓ, n < g.t ℓ → ∀ c, M (IT.hist n ω') c =
        NAP.batchCount g (IT.hist (g.t ℓ) ω') (g.batchOf n) c := by
  obtain ⟨G, hG, hGr⟩ := exists_replay e g β ω (g.one_le_batchOf n) (g.t_batchOf_sub_one_le n)
    (g.lt_t_batchOf n).le le_rfl
  refine ⟨fun h ↦ NAP.batchCount g (G h) (g.batchOf n),
    fun c ↦ (measurable_batchCount g _ c).comp hG, fun ω' hrun ℓ hℓ c ↦ ?_⟩
  have h1 : g.t (g.batchOf n) ≤ g.t ℓ := g.strictMono.monotone (Nat.find_min' (g.exists_lt_t n)
    ⟨Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0, g.t_zero] at hℓ, hℓ⟩)
  have h2 : g.t (g.batchOf n - 1) ≤ g.t (g.batchOf n) :=
    g.strictMono.monotone (Nat.sub_le _ 1)
  have h3 : NAP.batchCount g (G (IT.hist n ω')) (g.batchOf n) c =
      NAP.batchCount g (IT.hist (g.t (g.batchOf n)) ω') (g.batchOf n) c := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [NAP.batchInd, (hGr ω' hrun).1 i]
    rfl
  refine h3.trans ?_
  rw [NAP.batchCount_eq_sub, NAP.batchCount_eq_sub]
  have hc : ∀ {r m : ℕ}, r ≤ m → HY.count (IT.hist m ω') r c = pullCount IT.action c r ω' :=
    fun h ↦ HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) h c
  rw [hc le_rfl, hc h2, hc h1, hc (h2.trans h1)]

end Replay

/-! ### The sum over the rounds -/

section Rounds

variable {K : ℕ} {α : Type*} [DecidableEq α] [Fintype α] {n : ℕ}

/-- A round before `t_ℓ` belongs to one batch and to one arm. -/
lemma sum_batchInd_mul (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} {i : Fin n}
    (hi : (i : ℕ) < g.t ℓ) (φ : α → ℕ → ℝ) :
    ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, NAP.batchInd g h j c i * φ c j =
      φ (h i).action (g.batchOf i) := by
  have hind : ∀ c, ∀ j ∈ Finset.Icc 1 ℓ, NAP.batchInd g h j c i =
      if j = g.batchOf i ∧ (h i).action = c then 1 else 0 := fun c j hj ↦ by
    have hj1 := (Finset.mem_Icc.1 hj).1
    have h1 : (g.t (j - 1) ≤ i ∧ (i : ℕ) < g.t j) ↔ j = g.batchOf i := by
      rw [eq_comm, ← Nat.sub_add_cancel hj1, Nat.add_sub_cancel, g.batchOf_eq_iff]
    simp only [NAP.batchInd, ← h1, and_assoc]
  have hmem : g.batchOf i ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.2 ⟨g.one_le_batchOf i,
    Nat.find_min' (g.exists_lt_t i)
      ⟨Nat.one_le_iff_ne_zero.2 fun h0 ↦ by simp [h0, g.t_zero] at hi, hi⟩⟩
  rw [Finset.sum_eq_single (h i).action, Finset.sum_eq_single (g.batchOf i)]
  · rw [hind _ _ hmem]; simp
  · exact fun j hj hne ↦ by rw [hind _ j hj]; simp [hne]
  · exact fun h0 ↦ absurd hmem h0
  · exact fun c _ hne ↦ Finset.sum_eq_zero fun j hj ↦ by rw [hind _ j hj]; simp [hne.symm]
  · simp

/-- The sum over the batches of `s √m (X̄ - μ)` as a sum over the rounds with the parameter
`s / √m`. The variance of the second sum is at most `∑ s²`. -/
lemma sum_noise_le_sum_rounds (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ (g.t ℓ)) (μ : α → ℝ)
    (s : α → ℕ → ℝ) {l : Fin (g.t ℓ) → ℝ}
    (hl : ∀ i, l i = s (h i).action (g.batchOf i) /
      √(NAP.batchCount g h (g.batchOf i) (h i).action)) :
    ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, s c j * (√(NAP.batchCount g h j c) * (NAP.batchMean g h j c - μ c)) ≤
      ∑ i, (l i * ((h i).feedback - μ (h i).action) - l i ^ 2 / 2) +
        ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, s c j ^ 2 / 2 := by
  have h1 : ∀ i, l i * ((h i).feedback - μ (h i).action) - l i ^ 2 / 2 =
      ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, NAP.batchInd g h j c i *
        (s c j / √(NAP.batchCount g h j c) * ((h i).feedback - μ c) -
          (s c j / √(NAP.batchCount g h j c)) ^ 2 / 2) := fun i ↦ by
    rw [sum_batchInd_mul g h i.isLt fun c j ↦ s c j / √(NAP.batchCount g h j c) *
      ((h i).feedback - μ c) - (s c j / √(NAP.batchCount g h j c)) ^ 2 / 2, hl]
  simp only [h1]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (g.t ℓ)))), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (g.t ℓ)))), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h2 : ∀ k : ℝ, ∑ i, NAP.batchInd g h j c i * (k * ((h i).feedback - μ c) - k ^ 2 / 2) =
      k * (NAP.batchCount g h j c * (NAP.batchMean g h j c - μ c)) -
        k ^ 2 / 2 * NAP.batchCount g h j c := fun k ↦ by
    rw [mul_sub (NAP.batchCount g h j c), batchCount_mul_batchMean, NAP.batchCount, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]
  rcases (NAP.batchCount_nonneg g h j c).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [Real.sqrt_zero, div_zero, zero_mul, mul_zero, sub_zero, zero_add]
    positivity
  · have hq := Real.sq_sqrt h0.le
    have hq0 := Real.sqrt_pos.2 h0
    set q := √(NAP.batchCount g h j c)
    rw [← hq]
    refine le_of_eq ?_
    field_simp
    ring

end Rounds

end Incognita.P015
