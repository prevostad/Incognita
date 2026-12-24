/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.BatchedBandits.TwoAheadLearners
public import Incognita.P006.Grid
public import Incognita.StochasticBandits.IMED
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P014: checks of the definitions

Witnesses for the conditions on the inputs of `TwoAhead` [INC-P014, Definition `def:algo`]: the
levels and the nets of the four learners of Definitions `def:informed` and `def:thinned` satisfy
them (`isInput_levelThree`, `isInput_levelTwo`, `isInput_factorLevel`).

Relations of the statistics of `TwoAhead` with the notions of other papers: `leader_eq_bestSampled`
(the leader of BSP, [INC-P012, Definition `def:bsp`]) and `empKinf_eq_imedKinf` (the divergence of
IMED, [INC-P004, Definition `def:imed`]).
-/

@[expose] public section

open Filter Learning Incognita.BatchedBandits

namespace Incognita.P014

variable {K : ℕ}

/-- "The levels are at least `1` since `t_2 ≥ 3`" [INC-P014, after Definition `def:informed`]. -/
lemma one_le_log_t (g : Grid K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 1 ≤ Real.log (g.t ℓ) := by
  have h1 : g.t 1 < g.t ℓ := g.strictMono (by omega)
  have h2 : (3 : ℝ) ≤ g.t ℓ := by
    have := g.two_le_t_one
    exact_mod_cast (show 3 ≤ g.t ℓ by omega)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- The informed nets satisfy the conditions of [INC-P014, Definition `def:algo`] when the level is
at least `1` at the ends. -/
lemma informedNet_spec (g : Grid K) {lev : ℕ → ℝ} (h1 : ∀ t, g.t 1 ≤ t → 1 ≤ lev t) :
    g.informedNet lev 1 = 1 ∧ (∀ ℓ, 1 ≤ ℓ → 1 ≤ g.informedNet lev ℓ) ∧
      ∀ ℓ, 1 ≤ ℓ → g.informedNet lev (ℓ + 1) ≤ ⌈lev (g.t ℓ) ^ 2⌉₊ := by
  refine ⟨by simp [Grid.informedNet], fun ℓ _ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
  · unfold Grid.informedNet
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  · have h2 := h1 _ (g.strictMono.monotone hℓ)
    have h3 : 0 < ⌈lev (g.t ℓ) ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [Grid.informedNet, ite_eq_right (by omega), Nat.add_sub_cancel]
    exact max_le h3 (min_le_left _ _)

/-- **Witness**: the levels and the nets of `TA₃` satisfy the conditions of [INC-P014, Definition
`def:algo`]. -/
lemma isInput_levelThree (g : Grid K) :
    TwoAhead.IsInput g g.levelThree (g.informedNet g.levelThree) := by
  have h1 (t : ℕ) (_ : g.t 1 ≤ t) : 1 ≤ g.levelThree t := one_le_log_t g (by omega)
  obtain ⟨h2, h3, h4⟩ := informedNet_spec g h1
  exact ⟨h1, fun s t _ hst ↦ g.logEnd_monotone (Nat.add_le_add_right
    ((Incognita.P006.grid_batchOf g).2.2.2.1 (Nat.sub_le_sub_right hst 1)) 2), h2, h3, h4⟩

/-- **Witness**: the levels and the nets of `TA₂^X`, `X ≥ 1`, satisfy the conditions of [INC-P014,
Definition `def:algo`]. -/
lemma isInput_levelTwo (g : Grid K) {X : ℝ} (hX : 1 ≤ X) :
    TwoAhead.IsInput g (g.levelTwo X) (g.informedNet (g.levelTwo X)) := by
  have h1 (t : ℕ) (_ : g.t 1 ≤ t) : 1 ≤ g.levelTwo X t :=
    one_le_mul_of_one_le_of_one_le hX
      (one_le_log_t g (by have := g.one_le_batchOf (t - 1); omega))
  obtain ⟨h2, h3, h4⟩ := informedNet_spec g h1
  exact ⟨h1, fun s t _ hst ↦ mul_le_mul_of_nonneg_left (g.logEnd_monotone (Nat.add_le_add_right
    ((Incognita.P006.grid_batchOf g).2.2.2.1 (Nat.sub_le_sub_right hst 1)) 1)) (by linarith),
    h2, h3, h4⟩

/-- **Witness**: for all factors, the levels and the nets of the uninformed learners satisfy the
conditions of [INC-P014, Definition `def:algo`] on the thinned grid. -/
lemma isInput_factorLevel (g : Grid K) (y : (k : ℕ) → (Fin k → ℕ) → ℝ) (hK : 0 < K) :
    TwoAhead.IsInput (g.factorThin y hK) (g.factorLevel y hK) (g.factorNet y hK) := by
  have h1 (t : ℕ) : 1 ≤ g.factorLevel y hK t := one_le_levelOn _ _ _ _
  refine ⟨fun t _ ↦ h1 t, fun s t hs hst ↦ ?_, by simp [Grid.factorNet], fun ℓ _ ↦ ?_,
    fun ℓ hℓ ↦ ?_⟩
  · -- in batch 1 the level is that of `s_1`; later the maximum gains terms and each term grows
    set s' := g.factorSeq y with hs'
    have hs1 : s' 1 ≤ s := hs
    have h2 : 2 ≤ s' 1 := g.two_le_t_one
    set i := (g.factorThin y hK).batchOf (s - 1) - 1 with hi
    set j := (g.factorThin y hK).batchOf (t - 1) - 1 with hj
    have hij : i ≤ j := Nat.sub_le_sub_right
      ((Incognita.P006.grid_batchOf (g.factorThin y hK)).2.2.2.1 (Nat.sub_le_sub_right hst 1)) 1
    have hlog {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (c : ℝ) :
        c ^ 2 * Real.log a ≤ c ^ 2 * Real.log b := by
      gcongr
    change levelOn y s' i s ≤ levelOn y s' j t
    have hpos (m : ℕ) : 1 ≤ s' (m + 1) :=
      (by omega : 1 ≤ s' 1).trans ((g.factorSeq_strictMono y hK).monotone (by omega))
    unfold levelOn
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · rw [ite_eq_left hi0, ite_eq_left hj0]
      · rw [ite_eq_left hi0, ite_eq_right hj0]
        refine max_le ((Finset.le_fold_max _).mpr (Or.inl le_rfl))
          ((Finset.le_fold_max _).mpr (Or.inr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩))
        exact hlog (by omega) (le_min (hs1.trans hst)
          ((g.factorSeq_strictMono y hK).monotone (by omega))) _
    · rw [ite_eq_right hi0, ite_eq_right (by omega)]
      refine Finset.fold_max_le _ |>.mpr ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun m hm ↦ ?_⟩
      have hm' := Finset.mem_Icc.mp hm
      exact (Finset.le_fold_max _).mpr (Or.inr ⟨m, Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩,
        hlog (le_min (by omega) (hpos m)) (min_le_min_right _ hst) _⟩)
  · unfold Grid.factorNet
    split_ifs
    · exact le_rfl
    · have := h1 (g.factorSeq y (ℓ - 1))
      exact Nat.ceil_pos.mpr (by positivity)
  · rw [Grid.factorNet, ite_eq_right (by omega), Nat.add_sub_cancel]
    rfl

/-! ### Relations with existing notions -/

section Relations

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- **Relation to an existing notion**: the leader `ĉ_ℓ` of BSP [INC-P012, Definition `def:bsp`] is
the best sampled arm at the cutoff `t_ℓ` for the threshold `⌈U_ℓ / 2⌉`, `U_ℓ = g.netSize 2 ℓ`. -/
lemma leader_eq_bestSampled [Fintype α] [Nonempty α] (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) :
    BSP.leader e g ℓ h = bestSampled e h (g.t ℓ) ((g.netSize 2 ℓ + 1) / 2) := by
  have key (c : α) : HY.IsWellSampled h (g.t ℓ) (g.netSize 2 ℓ) c ↔
      (g.netSize 2 ℓ + 1) / 2 ≤ HY.count h (g.t ℓ) c := by
    unfold HY.IsWellSampled
    omega
  simp only [BSP.leader, bestSampled, key]
  congr!

/-- **Relation to an existing notion**: if the rewards of the arm `c` are at most `1`, the
divergence `empKinf` at the cutoff `n` (the whole history) is the divergence `imedKinf` of IMED
[INC-P004, Definition `def:imed`], for every level `μ`. -/
lemma empKinf_eq_imedKinf (h : Hist Unit α ℝ n) (c : α) (μ : ℝ)
    (hx : ∀ s, (h s).action = c → (h s).feedback ≤ 1) :
    empKinf h n c μ = StochasticBandits.imedKinf n h c μ := by
  by_cases hμ : μ < 1
  · rw [StochasticBandits.imedKinf_eq_pseudoKinf hμ hx, empKinf, ite_eq_left hμ]
  · rw [empKinf_of_one_le h n c (not_lt.mp hμ),
      StochasticBandits.imedKinf_of_one_le (not_lt.mp hμ)]

end Relations

end Incognita.P014
