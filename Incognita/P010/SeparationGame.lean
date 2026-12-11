/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PriorGame

/-! # P010, proof of `thm:main`(c): the prior game that defeats `BC-UCB`

The prior bandit game of [INC-P010, proof of Theorem `thm:main`(c), "The game"]: with a block
length `b`, at the round `r` (0-based) the game pulls the arm `a₂` if, for some `m ≤ r` multiple of
`b` with `m ≥ b`, the rounds `m - b, …, m - 1` all pulled `a₁` and returned `0`, and the arm `a₁`
otherwise. Before it switches the game pulls only `a₁`, so it reads the stack of `a₁` in order; it
switches after the first block of zeros of that stack.

## Main statements

* `exists_switchGame`: the game is a prior strategy (its choices are measurable).
* `state_switchGame`: before the first block of zeros, at `τ`, the game has pulled `a₁` at every
  round, reading the values `X'_{a₁,0}, X'_{a₁,1}, …`; it never pulls `a₁` after `τ`.
* `counts_switchGame`: if the stack of `a₁` has a block of zeros ending at `m ≤ T'`, then after
  `T'` rounds the count `n` of `a₁` is at least `b` and the last `b` values read from the stack of
  `a₁`, `X'_{a₁,j}` for `n - b ≤ j < n`, are zeros.
-/

@[expose] public section

open MeasureTheory Incognita.TransferBandits

namespace Incognita.P010

variable {α : Type*} [MeasurableSpace α] [DecidableEq α]

open Classical in
/-- [INC-P010, proof of Theorem `thm:main`(c), "The game"] The game that pulls `a₂` once the
history contains a block of `b` rounds that pulled `a₁` and returned `0`, the block ending at a
multiple `m ≥ b` of `b`, and `a₁` otherwise, is a prior strategy. -/
lemma exists_switchGame [MeasurableSingletonClass α] (a₁ a₂ : α) (b : ℕ) :
    ∃ g : PriorStrategy α, ∀ r p, g.act r p =
      if ∃ m ≤ r, b ∣ m ∧ b ≤ m ∧
          ∀ i : Fin r, m - b ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ))
      then a₂ else a₁ := by
  refine ⟨⟨fun r p ↦ if ∃ m ≤ r, b ∣ m ∧ b ≤ m ∧
      ∀ i : Fin r, m - b ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ)) then a₂ else a₁,
    fun r ↦ ?_⟩, fun _ _ ↦ rfl⟩
  refine Measurable.ite ?_ measurable_const measurable_const
  have hi : ∀ i : Fin r, MeasurableSet
      {p : (ℕ → unitInterval) × (Fin r → α × ℝ) | p.2 i = (a₁, (0 : ℝ))} := fun i ↦
    ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton _)
  have : {p : (ℕ → unitInterval) × (Fin r → α × ℝ) | ∃ m ≤ r, b ∣ m ∧ b ≤ m ∧
      ∀ i : Fin r, m - b ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ))} =
      ⋃ m ∈ {m : ℕ | m ≤ r ∧ b ∣ m ∧ b ≤ m}, ⋂ i ∈ {i : Fin r | m - b ≤ (i : ℕ) ∧ (i : ℕ) < m},
        {p | p.2 i = (a₁, (0 : ℝ))} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop, and_imp,
      and_assoc]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ hi i

open Classical in
/-- [INC-P010, proof of Theorem `thm:main`(c), "The game"] Let `τ` be the end of the first block
of zeros of the stack of `a₁` (the least `m ≥ b`, multiple of `b`, with `X'_{a₁,j} = 0` for
`m - b ≤ j < m`). After `r` rounds the game has pulled `a₁` exactly `min r τ` times, and its round
`i < τ` pulled `a₁` and returned `X'_{a₁,i}`. -/
lemma state_switchGame {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {b : ℕ} {g : PriorStrategy α}
    (hg : ∀ r p, g.act r p =
      if ∃ m ≤ r, b ∣ m ∧ b ≤ m ∧
          ∀ i : Fin r, m - b ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ))
      then a₂ else a₁)
    (ω : TransferBandits.SourceSpace α)
    (hτ : ∃ m, b ∣ m ∧ b ≤ m ∧ ∀ j, m - b ≤ j → j < m → ω.2 a₁ j = 0) (r : ℕ) :
    (g.state ω r).1 a₁ = min r (Nat.find hτ) ∧
      ∀ i : Fin r, (i : ℕ) < Nat.find hτ → (g.state ω r).2 i = (a₁, ω.2 a₁ i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    -- the choice at the round `r`: `a₂` if and only if `τ ≤ r`
    have hact : g.act r (ω.1, (g.state ω r).2) = if Nat.find hτ ≤ r then a₂ else a₁ := by
      rw [hg]
      congr 1
      apply propext
      constructor
      · rintro ⟨m, hmr, hbm, hbm', hz⟩
        by_contra hlt
        push Not at hlt
        refine Nat.find_min hτ (hmr.trans_lt hlt) ⟨hbm, hbm', fun j hj1 hj2 ↦ ?_⟩
        have hjr : j < r := hj2.trans_le hmr
        have := hz ⟨j, hjr⟩ hj1 hj2
        rw [ih2 ⟨j, hjr⟩ (hjr.trans hlt)] at this
        exact (Prod.mk.inj this).2
      · intro hτr
        obtain ⟨hb1, hb2, hb3⟩ := Nat.find_spec hτ
        refine ⟨Nat.find hτ, hτr, hb1, hb2, fun i hi1 hi2 ↦ ?_⟩
        rw [ih2 i hi2, hb3 i hi1 hi2]
    have hst : g.state ω (r + 1) = (Function.update (g.state ω r).1
        (g.act r (ω.1, (g.state ω r).2)) ((g.state ω r).1 (g.act r (ω.1, (g.state ω r).2)) + 1),
        Fin.snoc (α := fun _ ↦ α × ℝ) (g.state ω r).2 (g.act r (ω.1, (g.state ω r).2),
          ω.2 (g.act r (ω.1, (g.state ω r).2))
            ((g.state ω r).1 (g.act r (ω.1, (g.state ω r).2))))) := by
      simp only [PriorStrategy.state, MeasurableEquiv.finSuccProd_symm_apply]
    rw [hst, hact]
    by_cases hτr : Nat.find hτ ≤ r
    · simp only [hτr, ↓reduceIte, Function.update_of_ne h₁₂, ih1]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      have hir : (i : ℕ) < r := hi.trans_le hτr
      have : i = Fin.castSucc ⟨i, hir⟩ := rfl
      rw [this, Fin.snoc_castSucc]
      exact ih2 ⟨i, hir⟩ hi
    · simp only [hτr, ↓reduceIte, Function.update_self, ih1]
      refine ⟨by omega, fun i hi ↦ ?_⟩
      rcases (Nat.lt_succ_iff_lt_or_eq.mp i.isLt) with hir | hir
      · have : i = Fin.castSucc ⟨i, hir⟩ := rfl
        rw [this, Fin.snoc_castSucc]
        exact ih2 ⟨i, hir⟩ (hir.trans (not_le.mp hτr))
      · have : i = Fin.last r := Fin.ext hir
        rw [this, Fin.snoc_last, Fin.val_last, min_eq_left (not_le.mp hτr).le]

open Classical in
/-- [INC-P010, proof of Theorem `thm:main`(c), "The game", last sentence] If the stack of `a₁` has
a block of `b` zeros ending at a multiple `m ≥ b` of `b`, with `m ≤ T'`, then after `T'` rounds
the count `n` of `a₁` is at least `b`, and the last `b` values that the game read from the stack
of `a₁` are zeros: `X'_{a₁,j} = 0` for `n - b ≤ j < n`. -/
lemma counts_switchGame {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) {b : ℕ} {g : PriorStrategy α}
    (hg : ∀ r p, g.act r p =
      if ∃ m ≤ r, b ∣ m ∧ b ≤ m ∧
          ∀ i : Fin r, m - b ≤ (i : ℕ) → (i : ℕ) < m → p.2 i = (a₁, (0 : ℝ))
      then a₂ else a₁)
    (ω : TransferBandits.SourceSpace α) {m T' : ℕ}
    (hm : b ∣ m ∧ b ≤ m ∧ ∀ j, m - b ≤ j → j < m → ω.2 a₁ j = 0) (hmT : m ≤ T') :
    b ≤ g.counts T' ω a₁ ∧
      ∀ j, g.counts T' ω a₁ - b ≤ j → j < g.counts T' ω a₁ → ω.2 a₁ j = 0 := by
  have hτ : ∃ m, b ∣ m ∧ b ≤ m ∧ ∀ j, m - b ≤ j → j < m → ω.2 a₁ j = 0 := ⟨m, hm⟩
  have hc : g.counts T' ω a₁ = Nat.find hτ := by
    rw [PriorStrategy.counts, (state_switchGame h₁₂ hg ω hτ T').1]
    exact min_eq_right ((Nat.find_min' hτ hm).trans hmT)
  rw [hc]
  exact ⟨(Nat.find_spec hτ).2.1, (Nat.find_spec hτ).2.2⟩

/-! ### No block of zeros is unlikely -/

omit [DecidableEq α] in
/-- [INC-P010, proof of Theorem `thm:main`(c), display of "The game"] Under `P'_{ν'}`, the
probability that none of the first `J` blocks `(X'_{a,jb}, …, X'_{a,jb+b-1})`, `j < J`, of the stack
of `a` is all zero is `(1 - q^b)^J`, where `q = ν'_a({0})`: the blocks are disjoint, hence
independent. -/
lemma sourceMeasure_noZeroBlock (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (a : α) (b J : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hνq : ν a {0} = ENNReal.ofReal q) :
    sourceMeasure ν {ω | ∀ j < J, ∃ i : Fin b, ω.2 a (j * b + i) ≠ 0} =
      ENNReal.ofReal ((1 - q ^ b) ^ J) := by
  set f : ℕ × Fin b → ℕ := fun p ↦ p.1 * b + p.2 with hf
  have hfi : Function.Injective f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only [hf] at h
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ i).elim0
    have h1 := congrArg (· / b) h
    have h2 := congrArg (· % b) h
    simp only [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt i.isLt,
      Nat.div_eq_of_lt i'.isLt, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt i'.isLt, add_zero] at h1 h2
    exact Prod.ext h1 (Fin.ext h2)
  have hlaw : (sourceMeasure ν).map (fun ω : SourceSpace α ↦ ω.2 a) =
      Measure.infinitePi fun _ : ℕ ↦ ν a := by
    have h : (fun ω : SourceSpace α ↦ ω.2 a) = (fun z : α → ℕ → ℝ ↦ z a) ∘ Prod.snd := rfl
    rw [h, ← Measure.map_map (by fun_prop) measurable_snd, sourceMeasure, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hF : (fun ω : SourceSpace α ↦ fun (j : ℕ) (i : Fin b) ↦ ω.2 a (j * b + i)) =
      (MeasurableEquiv.curry ℕ (Fin b) ℝ) ∘ (fun (w : ℕ → ℝ) (p : ℕ × Fin b) ↦ w (f p)) ∘
        (fun ω : SourceSpace α ↦ ω.2 a) := rfl
  have hmap : (sourceMeasure ν).map
      (fun ω : SourceSpace α ↦ fun (j : ℕ) (i : Fin b) ↦ ω.2 a (j * b + i)) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin b ↦ ν a := by
    rw [hF, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hlaw,
      Measure.map_infinitePi_infinitePi_of_inj hfi]
    exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin b) ↦ ν a)
  set E : Set (ℕ → Fin b → ℝ) := Set.pi (Finset.range J : Set ℕ)
    fun _ ↦ (Set.pi ((Finset.univ : Finset (Fin b)) : Set (Fin b)) fun _ ↦ ({0} : Set ℝ))ᶜ with hE
  have hEm : MeasurableSet E :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦
      (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_singleton 0).compl
  have hset : {ω : SourceSpace α | ∀ j < J, ∃ i : Fin b, ω.2 a (j * b + i) ≠ 0} =
      (fun ω : SourceSpace α ↦ fun (j : ℕ) (i : Fin b) ↦ ω.2 a (j * b + i)) ⁻¹' E := by
    ext ω
    simp [hE]
  rw [hset, ← Measure.map_apply (by fun_prop) hEm, hmap, hE, Measure.infinitePi_pi]
  swap
  · exact fun _ _ ↦
      (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_singleton 0).compl
  simp only [Finset.prod_const, Finset.card_range]
  rw [prob_compl_eq_one_sub (MeasurableSet.pi (Set.to_countable _) fun _ _ ↦
      measurableSet_singleton 0), Measure.infinitePi_pi]
  swap
  · exact fun _ _ ↦ measurableSet_singleton 0
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hνq]
  have hqb : q ^ b ≤ 1 := pow_le_one₀ hq0 hq1
  rw [← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_pow (by linarith)]

/-- [INC-P010, proof of Theorem `thm:main`(c), display of "The game"] With `J ≥ T q^{-b}` blocks,
`(1 - q^b)^J ≤ e^{-J q^b} ≤ e^{-T}`. -/
lemma one_sub_pow_pow_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {b J : ℕ} {T : ℝ}
    (hJ : T ≤ J * q ^ b) : (1 - q ^ b) ^ J ≤ Real.exp (-T) := by
  have hqb : q ^ b ≤ 1 := pow_le_one₀ hq0 hq1
  calc (1 - q ^ b) ^ J ≤ Real.exp (-q ^ b) ^ J :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) J
    _ = Real.exp (-(J * q ^ b)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)

end Incognita.P010
