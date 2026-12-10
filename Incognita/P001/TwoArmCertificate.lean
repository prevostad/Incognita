/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmSemiconcave

/-! # P001, `lem:K2-step`(b) and `prop:K2-Lexact`: certificates of the minorant scheme

The proofs of the frozen statements `Incognita.Statements.P001.twoArm_certificate` and
`Incognita.Statements.P001.twoArm_minorant_exact`, as in the paper.

* Step 2 (nodal minorants, `nodeMin_le_revealRec`): the Gaussian expectation is monotone and
  `E[χ_j(u_i + sZ)] = Γ_s(u_i - u_j)`.
* Step 3 (from the nodes to the line, `sum_hat_le_revealRec`): on a cell `[u_j, u_{j+1}]` the
  piecewise linear function is the chord of its two nodal values (`sum_hat_eq_of_mem_cell`), and
  `Ψ_{ab}` is above its chord minus `e_C` by Lemmas `lem:K2-upper` and `lem:K2-semi`
  (`chord_sub_nodeError_le`); outside `[u_0, u_N]` only one hat function is nonzero and its
  coefficient is `≤ 0` (`sum_hat_eq_of_le_node_zero`, `sum_hat_eq_of_node_last_le`).
* Step 4: `Γ` is even (`hatKernel_neg`).

## Main statements

* `Incognita.P001.twoArm_certificate` [INC-P001, Lemma `lem:K2-step`(b)].
* `Incognita.P001.twoArm_minorant_exact` [INC-P001, Proposition `prop:K2-Lexact`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

/-! ### Hat functions on the grid -/

lemma node_sub_node (umax h : ℝ) (i j : ℕ) : node umax h i - node umax h j = ((i : ℝ) - j) * h := by
  unfold node; ring

lemma hat_eq_zero {h : ℝ} (hh : 0 < h) {z : ℝ} (hz : h ≤ |z|) : hat h z = 0 :=
  max_eq_left (by rw [sub_nonpos, le_div_iff₀ hh]; linarith)

/-- On the cell `[u_j, u_{j+1}]`, the piecewise linear function with nodal values `c` is the chord
of `c_j` and `c_{j+1}`. -/
lemma sum_hat_eq_of_mem_cell {h : ℝ} (hh : 0 < h) (umax : ℝ) {N j : ℕ} (hj : j < N)
    (c : Fin (N + 1) → ℝ) {x : ℝ} (hx₀ : node umax h j ≤ x) (hx₁ : x ≤ node umax h (j + 1)) :
    ∑ i, c i * hat h (x - node umax h i) =
      c ⟨j, by omega⟩ * (1 - (x - node umax h j) / h) +
        c ⟨j + 1, by omega⟩ * ((x - node umax h j) / h) := by
  have hn1 : node umax h (j + 1) = node umax h j + h := by unfold node; push_cast; ring
  set s := x - node umax h j with hs
  have hs0 : 0 ≤ s := by linarith
  have hsh : s ≤ h := by linarith
  rw [Finset.sum_eq_add (⟨j, by omega⟩ : Fin (N + 1)) ⟨j + 1, by omega⟩
    (by simp [Fin.ext_iff]) ?_ (by simp) (by simp)]
  · congr 1
    · congr 1
      rw [hat, ← hs, abs_of_nonneg hs0, max_eq_right]
      rw [sub_nonneg, div_le_one hh]; exact hsh
    · congr 1
      have : x - node umax h ((⟨j + 1, by omega⟩ : Fin (N + 1)) : ℕ) = s - h := by
        simp only; rw [hn1]; ring
      rw [hat, this, abs_of_nonpos (by linarith), max_eq_right (by
        rw [sub_nonneg, div_le_one hh]; linarith)]
      field_simp; ring
  · intro i _ hi
    rw [hat_eq_zero hh, mul_zero]
    have hij : (i : ℕ) ≠ j := fun e ↦ hi.1 (Fin.ext e)
    have hij' : (i : ℕ) ≠ j + 1 := fun e ↦ hi.2 (Fin.ext e)
    have e : x - node umax h i = s + ((j : ℝ) - i) * h := by
      rw [hs, ← node_sub_node]; ring
    rw [e]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have : (1 : ℝ) ≤ (j : ℝ) - i := by
        have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have : (j : ℝ) - i ≤ -2 := by
        have : (j : ℝ) + 2 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ (i : ℕ))
        linarith
      rw [abs_of_nonpos (by nlinarith)]; nlinarith

/-- Left of the first node only the first hat function is nonzero. -/
lemma sum_hat_eq_of_le_node_zero {h : ℝ} (hh : 0 < h) (umax : ℝ) {N : ℕ}
    (c : Fin (N + 1) → ℝ) {x : ℝ} (hx : x ≤ node umax h 0) :
    ∑ i, c i * hat h (x - node umax h i) = c 0 * hat h (x - node umax h 0) := by
  rw [Finset.sum_eq_single (0 : Fin (N + 1)) _ (by simp)]
  · simp
  intro i _ hi
  have hi1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun e ↦ hi (Fin.ext e)
  have e : x - node umax h i = (x - node umax h 0) - ((i : ℕ) : ℝ) * h := by
    rw [show x - node umax h i = x - node umax h 0 - (node umax h i - node umax h 0) by ring,
      node_sub_node]; simp
  rw [hat_eq_zero hh, mul_zero]
  rw [e, abs_of_nonpos (by nlinarith)]; nlinarith

/-- Right of the last node only the last hat function is nonzero. -/
lemma sum_hat_eq_of_node_last_le {h : ℝ} (hh : 0 < h) (umax : ℝ) {N : ℕ}
    (c : Fin (N + 1) → ℝ) {x : ℝ} (hx : node umax h N ≤ x) :
    ∑ i, c i * hat h (x - node umax h i) = c (Fin.last N) * hat h (x - node umax h N) := by
  rw [Finset.sum_eq_single (Fin.last N) _ (by simp)]
  · simp
  intro i _ hi
  have hi1 : ((i : ℕ) : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun e ↦ hi (Fin.ext e)
  have e : x - node umax h i = (x - node umax h N) + ((N : ℝ) - (i : ℕ)) * h := by
    rw [show x - node umax h i = x - node umax h N + (node umax h N - node umax h i) by ring,
      node_sub_node]
  rw [hat_eq_zero hh, mul_zero]
  rw [e, abs_of_nonneg (by nlinarith)]; nlinarith

/-- Every point is left of the first node, right of the last one, or in a cell. -/
lemma exists_cell {h : ℝ} (hh : 0 < h) (umax : ℝ) (N : ℕ) (x : ℝ) :
    x ≤ node umax h 0 ∨ node umax h N ≤ x ∨
      ∃ j < N, node umax h j ≤ x ∧ x ≤ node umax h (j + 1) := by
  by_cases h0 : x ≤ node umax h 0
  · exact Or.inl h0
  by_cases hN : node umax h N ≤ x
  · exact Or.inr (Or.inl hN)
  push Not at h0 hN
  refine Or.inr (Or.inr ⟨⌊(x - node umax h 0) / h⌋₊, ?_, ?_, ?_⟩)
  · have : (x - node umax h 0) / h < N := by
      rw [div_lt_iff₀ hh]
      have := node_sub_node umax h N 0; simp at this; linarith
    exact_mod_cast (Nat.floor_lt (div_nonneg (by linarith) hh.le)).mpr this
  · have hf := Nat.floor_le (div_nonneg (by linarith : 0 ≤ x - node umax h 0) hh.le)
    have := node_sub_node umax h ⌊(x - node umax h 0) / h⌋₊ 0
    rw [le_div_iff₀ hh] at hf
    simp at this; linarith
  · have hf := Nat.lt_floor_add_one ((x - node umax h 0) / h)
    have := node_sub_node umax h (⌊(x - node umax h 0) / h⌋₊ + 1) 0
    rw [div_lt_iff₀ hh] at hf
    push_cast at this hf ⊢; simp at this; linarith

/-! ### Step 2: nodal minorants -/

/-- The integrability of the hat functions against a Gaussian law. -/
lemma integrable_hat_sub {h : ℝ} (hh : 0 < h) (u : ℝ) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun y ↦ hat h (y - u)) (gaussianReal μ v) :=
  Integrable.of_bound ((continuous_hat h).comp (continuous_sub_right _)).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hat_nonneg _ _)]
      exact max_le zero_le_one (by
        have : 0 ≤ |y - u| / h := div_nonneg (abs_nonneg _) hh.le
        linarith))

/-- `∑_j c_j Γ_s(x - u_j) ≤ E[f(x + sZ)]` if `∑_j c_j χ_j ≤ f`, `f` bounded continuous. -/
lemma sum_hatKernel_le_integral {h : ℝ} (hh : 0 < h) (umax : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ)
    {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hcf : ∀ x, ∑ j, c j * hat h (x - node umax h j) ≤ f x) (v : ℝ≥0) (x : ℝ) :
    ∑ j, c j * hatKernel h v (x - node umax h j) ≤ ∫ y, f y ∂gaussianReal x v := by
  simp_rw [hatKernel_sub, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ ↦ (integrable_hat_sub hh _ x v).const_mul _]
  exact integral_mono (integrable_finsetSum _ fun j _ ↦ (integrable_hat_sub hh _ x v).const_mul _)
    (Integrable.of_bound hfc.aestronglyMeasurable C (ae_of_all _ fun y ↦ hC y)) hcf

/-- [INC-P001, proof of Lemma `lem:K2-step`(b), Step 2] If the piecewise linear functions of
`c'` and `c''` are below the next functions `Ψ_{a+1,b}` and `Ψ_{a,b+1}`, then
`y_i(c', c'') ≤ Ψ_{ab}(u_i)`. -/
lemma nodeMin_le_revealRec {d : ℝ} (hd : 0 ≤ d) {lam : ℝ} (hlam : 0 < lam) {n a b : ℕ}
    (hab : a + b ≤ n) {umax h : ℝ} (hh : 0 < h) {N : ℕ} {c' c'' : Fin (N + 1) → ℝ}
    (h' : ∀ x, ∑ j, c' j * hat h (x - node umax h j) ≤ revealRec d lam n (a + 1) b x)
    (h'' : ∀ x, ∑ j, c'' j * hat h (x - node umax h j) ≤ revealRec d lam n a (b + 1) x)
    (i : Fin (N + 1)) :
    nodeMin d lam n umax h N a b c' c'' i ≤ revealRec d lam n a b (node umax h i) := by
  have h1 : n + 1 - (a + b) = n + 1 - (a + 1 + b) + 1 := by omega
  have h2 : n + 1 - (a + (b + 1)) = n + 1 - (a + 1 + b) := by omega
  have e : revealRec d lam n a b (node umax h i) = revealAux d lam n
      (n + 1 - (a + 1 + b) + 1) a b (node umax h i) := by rw [revealRec, h1]
  rw [e, revealAux, nodeMin]
  have hr' : revealRec d lam n (a + 1) b = revealAux d lam n (n + 1 - (a + 1 + b)) (a + 1) b := rfl
  have hr'' : revealRec d lam n a (b + 1) = revealAux d lam n (n + 1 - (a + 1 + b)) a (b + 1) := by
    rw [revealRec, h2]
  rw [hr'] at h'
  rw [hr''] at h''
  gcongr
  · exact sum_hatKernel_le_integral hh umax c' (continuous_revealAux hd hlam n _ _ _)
      (abs_revealAux_le hd hlam n _ _ _) h' _ _
  · exact sum_hatKernel_le_integral hh umax c'' (continuous_revealAux hd hlam n _ _ _)
      (abs_revealAux_le hd hlam n _ _ _) h'' _ _

/-! ### Step 3: from the nodes to the line -/

/-- [INC-P001, proof of Lemma `lem:K2-step`(b), Step 3] On the cell `[u_j, u_{j+1}]`, `Ψ_{ab}`
is above the chord of its nodal values minus the error `e^{ab}_i` of either end `i ∈ {j, j+1}`
(Lemmas `lem:K2-upper` and `lem:K2-semi`). -/
lemma chord_sub_nodeError_le {d : ℝ} (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 2 ≤ n) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n + 1) {umax h : ℝ}
    (hh : 0 < h) {N j : ℕ} (hj : j < N) {x : ℝ} (hx₀ : node umax h j ≤ x)
    (hx₁ : x ≤ node umax h (j + 1)) (i : Fin (N + 1)) (hi : (i : ℕ) = j ∨ (i : ℕ) = j + 1) :
    revealRec d lam n a b (node umax h j) * (1 - (x - node umax h j) / h) +
        revealRec d lam n a b (node umax h (j + 1)) * ((x - node umax h j) / h) -
        nodeError d lam n umax h N a b i ≤ revealRec d lam n a b x := by
  have hn1 : node umax h (j + 1) - node umax h j = h := by
    rw [node_sub_node]; push_cast; ring
  have hlt : node umax h j < node umax h (j + 1) := by linarith
  have hsc := (twoArm_semiconcave d lam hd hlam n hn a b ha hb hab).2.2 _ _ hlt x ⟨hx₀, hx₁⟩
  rw [hn1] at hsc
  set C := Set.Icc (node umax h j) (node umax h (j + 1))
  set T := timeLeft n a b
  set I := latticeClock lam n a b
  have hT : 0 ≤ T := by
    have : 0 ≤ ((n + 1 - (a + b) : ℕ) : ℝ) / n := by positivity
    rwa [Nat.cast_sub hab, show ((n + 1 : ℕ) : ℝ) - ((a + b : ℕ) : ℝ) = (n : ℝ) + 1 - a - b by
      push_cast; ring, ← timeLeft] at this
  -- the supremum on the cell, by the majorant
  have hsup : sSup (revealRec d lam n a b '' C) ≤
      T * d * exp (-2 * d ^ 2 * I) * exp (-2 * d * Metric.infDist 0 C) := by
    refine csSup_le (Set.Nonempty.image _ ⟨x, hx₀, hx₁⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hm := twoArm_majorant d lam hd hlam n hn a b ha hb hab z
    refine (hm.1.trans hm.2.le).trans ?_
    rw [show -2 * d * |z| - 2 * d ^ 2 * latticeClock lam n a b =
      -2 * d ^ 2 * I + -2 * d * |z| by ring, exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg hT hd.le) (exp_pos _).le)
    have := Metric.infDist_le_dist_of_mem (x := (0 : ℝ)) hz
    rw [Real.dist_eq, zero_sub, abs_neg] at this
    nlinarith
  -- the error of the cell is at most the error of each of its ends
  have herr : d ^ 2 * h ^ 2 / 2 * (T * d * exp (-2 * d ^ 2 * I) *
      exp (-2 * d * Metric.infDist 0 C)) ≤ nodeError d lam n umax h N a b i := by
    rw [nodeError]
    have hmem : node umax h i ∈ Set.Icc (node umax h ((⟨j, hj⟩ : Fin N) : ℕ))
        (node umax h (((⟨j, hj⟩ : Fin N) : ℕ) + 1)) := by
      rcases hi with e | e <;> rw [e] <;> constructor <;> linarith
    have hle := le_ciSup (Set.finite_range fun k : {k : Fin N // node umax h i ∈
        Set.Icc (node umax h k) (node umax h ((k : ℕ) + 1))} ↦
      exp (-2 * d *
        Metric.infDist 0 (Set.Icc (node umax h k) (node umax h ((k : ℕ) + 1))))).bddAbove
      ⟨⟨j, hj⟩, hmem⟩
    calc d ^ 2 * h ^ 2 / 2 * (T * d * exp (-2 * d ^ 2 * I) * exp (-2 * d * Metric.infDist 0 C))
        = d ^ 3 * h ^ 2 / 2 * T * exp (-2 * d ^ 2 * I) * exp (-2 * d * Metric.infDist 0 C) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have := mul_le_mul_of_nonneg_left hsup (by positivity : (0 : ℝ) ≤ d ^ 2 * h ^ 2 / 2)
  nlinarith

/-- [INC-P001, proof of Lemma `lem:K2-step`(b), Steps 2 and 3, by backward induction] The
piecewise linear functions of a certificate are below the recursion, at `r` diagonals from the
last one. -/
lemma sum_hat_le_revealRec_aux
    {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) {n : ℕ} (hn : 2 ≤ n)
    {umax h : ℝ} (hh : 0 < h) {N : ℕ}
    {c : ℕ → ℕ → Fin (N + 1) → ℝ}
    (hlast : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n + 1 → c a b = 0)
    (hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n →
      c a b ≤ stepMap d lam n umax h N a b (c (a + 1) b) (c a (b + 1))) :
    ∀ r a b : ℕ, 1 ≤ a → 1 ≤ b → a + b + r = n + 1 → ∀ x : ℝ,
      ∑ j, c a b j * hat h (x - node umax h j) ≤ revealRec d lam n a b x := by
  intro r
  induction r with
  | zero =>
    intro a b ha hb hab x
    rw [hlast a b ha hb (by omega), revealRec_of_add_eq d lam (by omega : a + b = n + 1)]
    simp
  | succ r ih =>
    intro a b ha hb hr x
    have hab : a + b ≤ n := by omega
    have h' := ih (a + 1) b (by omega) hb (by omega)
    have h'' := ih a (b + 1) ha (by omega) (by omega)
    have hst := hstep a b ha hb hab
    have hnode : ∀ i, c a b i ≤
        revealRec d lam n a b (node umax h i) - nodeError d lam n umax h N a b i := by
      intro i
      refine (hst i).trans ?_
      have hy := nodeMin_le_revealRec hd.le hlam hab hh h' h'' i
      simp only [stepMap]
      split_ifs
      · exact (min_le_right _ _).trans (by linarith)
      · linarith
    have hbd : ∀ i : Fin (N + 1), ((i : ℕ) = 0 ∨ (i : ℕ) = N) → c a b i ≤ 0 := by
      intro i hi
      refine (hst i).trans ?_
      simp only [stepMap]
      split_ifs
      exact min_le_left _ _
    have hΨ : 0 ≤ revealRec d lam n a b x := revealAux_nonneg hd.le lam n (n + 1 - (a + b)) a b x
    rcases exists_cell hh umax N x with hx | hx | ⟨j, hj, hx₀, hx₁⟩
    · rw [sum_hat_eq_of_le_node_zero hh umax _ hx]
      have := hbd 0 (Or.inl rfl)
      nlinarith [hat_nonneg h (x - node umax h 0)]
    · rw [sum_hat_eq_of_node_last_le hh umax _ hx]
      have := hbd (Fin.last N) (Or.inr rfl)
      nlinarith [hat_nonneg h (x - node umax h N)]
    · rw [sum_hat_eq_of_mem_cell hh umax hj _ hx₀ hx₁]
      set t := (x - node umax h j) / h
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hh.le
      have ht1 : t ≤ 1 := by
        rw [div_le_one hh]
        have := node_sub_node umax h (j + 1) j
        push_cast at this; linarith
      have e₁ : c a b ⟨j, by omega⟩ ≤ revealRec d lam n a b (node umax h j) -
          nodeError d lam n umax h N a b ⟨j, by omega⟩ := hnode _
      have e₂ : c a b ⟨j + 1, by omega⟩ ≤ revealRec d lam n a b (node umax h (j + 1)) -
          nodeError d lam n umax h N a b ⟨j + 1, by omega⟩ := hnode _
      have ch₁ := chord_sub_nodeError_le hd hlam hn ha hb (by omega) hh hj hx₀ hx₁
        ⟨j, by omega⟩ (Or.inl rfl)
      have ch₂ := chord_sub_nodeError_le hd hlam hn ha hb (by omega) hh hj hx₀ hx₁
        ⟨j + 1, by omega⟩ (Or.inr rfl)
      have p₁ := mul_le_mul_of_nonneg_right e₁ (by linarith : (0 : ℝ) ≤ 1 - t)
      have p₂ := mul_le_mul_of_nonneg_right e₂ ht0
      have q₁ := mul_le_mul_of_nonneg_left ch₁ (by linarith : (0 : ℝ) ≤ 1 - t)
      have q₂ := mul_le_mul_of_nonneg_left ch₂ ht0
      nlinarith

/-- `Γ_s` is even. -/
lemma hatKernel_neg (h : ℝ) (v : ℝ≥0) (u : ℝ) : hatKernel h v (-u) = hatKernel h v u := by
  rw [hatKernel, hatKernel, ← gaussianReal_map_neg,
    integral_map measurable_neg.aemeasurable (continuous_hat h).aestronglyMeasurable]
  simp [hat, abs_neg]

/-- [INC-P001, Lemma `lem:K2-step`(b)] A certificate: if each vector `ĉ^{(ab)}` is at most the
image by the step map of the next ones (and `0` on the last diagonal), then the piecewise linear
functions `∑_j ĉ^{(ab)}_j χ_j` are below `Ψ_{ab}`, and `∑_j ĉ^{(11)}_j Γ_{√I_{11}}(u_j)` is at most
`L_ε(d, λ)`. As in the paper; the hypotheses `u_max > 0` and `N = 2u_max/h` are not used. -/
theorem twoArm_certificate
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (_humax : 0 < umax) (N : ℕ) (_hN : (N : ℝ) = 2 * umax / h)
    (c : ℕ → ℕ → Fin (N + 1) → ℝ)
    (hlast : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = n + 1 → c a b = 0)
    (hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n →
      c a b ≤ Incognita.StochasticBandits.TwoArm.stepMap d lam n umax h N a b
        (c (a + 1) b) (c a (b + 1))) :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n + 1 → ∀ x : ℝ,
      ∑ j, c a b j * Incognita.StochasticBandits.TwoArm.hat h
          (x - Incognita.StochasticBandits.TwoArm.node umax h j) ≤
        Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x) ∧
    ∑ j, c 1 1 j * Incognita.StochasticBandits.TwoArm.hatKernel h
        (Incognita.StochasticBandits.TwoArm.latticeClock lam n 1 1).toNNReal
        (Incognita.StochasticBandits.TwoArm.node umax h j) ≤
      Incognita.StochasticBandits.TwoArm.revealValue d lam n := by
  have key := sum_hat_le_revealRec_aux hd hlam hn hh hlast hstep
  have hall : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n + 1 → ∀ x : ℝ,
      ∑ j, c a b j * hat h (x - node umax h j) ≤ revealRec d lam n a b x :=
    fun a b ha hb hab ↦ key (n + 1 - (a + b)) a b ha hb (by omega)
  refine ⟨hall, ?_⟩
  have := sum_hatKernel_le_integral hh umax (c 1 1)
    (continuous_revealAux hd.le hlam n (n + 1 - (1 + 1)) 1 1)
    (abs_revealAux_le hd.le hlam n (n + 1 - (1 + 1)) 1 1) (hall 1 1 le_rfl le_rfl (by omega))
    (latticeClock lam n 1 1).toNNReal 0
  simp only [zero_sub, hatKernel_neg] at this
  exact this

/-- [INC-P001, Proposition `prop:K2-Lexact`] The output of the minorant scheme in exact
arithmetic, with any margin `δ ≥ 0`, is at most `L_ε(d, λ)`: as in the paper, its vectors form a
certificate (`twoArm_certificate`), since the margin only lowers them. -/
theorem twoArm_minorant_exact
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (hn : 2 ≤ n)
    (umax h : ℝ) (hh : 0 < h) (humax : 0 < umax) (N : ℕ) (hN : (N : ℝ) = 2 * umax / h)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    Incognita.StochasticBandits.TwoArm.minorantOutput d lam n umax h N δ ≤
      Incognita.StochasticBandits.TwoArm.revealValue d lam n := by
  have hstep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ n →
      minorantVec d lam n umax h N δ a b ≤ stepMap d lam n umax h N a b
        (minorantVec d lam n umax h N δ (a + 1) b) (minorantVec d lam n umax h N δ a (b + 1)) := by
    intro a b _ _ hab i
    have h1 : n + 1 - (a + b) = n + 1 - (a + 1 + b) + 1 := by omega
    have h2 : n + 1 - (a + (b + 1)) = n + 1 - (a + 1 + b) := by omega
    simp only [minorantVec, h1, h2, minorantAux, stepMap]
    split_ifs
    · exact min_le_min_left _ (by linarith)
    · linarith
  have := (twoArm_certificate d lam hd hlam n hn umax h hh humax N hN
    (minorantVec d lam n umax h N δ)
    (fun a b _ _ hab ↦ minorantVec_of_add_eq d lam umax h δ hab) hstep).2
  rw [minorantOutput]
  linarith

end Incognita.P001
