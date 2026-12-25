/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014: the level assumption holds on the doubly exponential grid

`exists_levelFits_doublyExp`: a witness for `TwoAhead.LevelFits` [INC-P014, Assumption `ass:level`],
with the level of the learner `TA₃`. -/

@[expose] public section

open Filter Incognita.BatchedBandits

namespace Incognita.P014

/-- **Witness** for [INC-P014, Assumption `ass:level`]: on the doubly exponential grid with two
arms, the level of `TA₃`, `h_ℓ = log t_{ℓ+2}`, with the nets `U_{ℓ+1} = ⌈h_ℓ²⌉`, fits the grid with
`X = 2` from some rank, for every `Δ > 0`. -/
lemma exists_levelFits_doublyExp {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ i₀, 1 ≤ i₀ ∧ TwoAhead.LevelFits (Grid.doublyExp (K := 2) 2 le_rfl)
      (Grid.doublyExp (K := 2) 2 le_rfl).levelThree
      (fun ℓ ↦ if ℓ ≤ 1 then 1 else
        ⌈(Grid.doublyExp (K := 2) 2 le_rfl).levelThree
          ((Grid.doublyExp (K := 2) 2 le_rfl).t (ℓ - 1)) ^ 2⌉₊) Δ 2 i₀ := by
  set g := Grid.doublyExp (K := 2) 2 le_rfl with hg
  have hsq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : g.t (ℓ + 1) = g.t ℓ ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    simp only [hg, Grid.doublyExp_t (show 1 ≤ m + 1 + 1 by omega),
      Grid.doublyExp_t (show 1 ≤ m + 1 by omega), Nat.add_sub_cancel, pow_succ, pow_mul]
  have hlog (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Real.log (g.t (ℓ + 1)) = 2 * Real.log (g.t ℓ) := by
    rw [hsq ℓ hℓ]; push_cast; rw [Real.log_pow]; norm_num
  have hlev (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : g.levelThree (g.t ℓ) = 4 * Real.log (g.t ℓ) := by
    rw [g.levelThree_t hℓ, hlog _ (by omega), hlog _ hℓ]; ring
  have ht : Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  -- the two parts of (C3) hold for large `ℓ`
  have h1 : ∀ᶠ ℓ in atTop, 56 / Δ ^ 2 ≤ 16 * Real.log (g.t ℓ) :=
    ((Real.tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num : (0 : ℝ) < 16)
      ).eventually_ge_atTop _
  have h2 : ∀ᶠ ℓ in atTop, Real.log (g.t ℓ) ^ 2 ≤ 1 / 128 * (g.t ℓ : ℝ) :=
    ht.eventually (((Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 128)).mono
      fun x hx ↦ (le_abs_self _).trans hx) |>.mono fun ℓ hℓ ↦ by
        simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (g.t ℓ))] using hℓ
  obtain ⟨i₀, hi⟩ := eventually_atTop.mp
    (h1.and (h2.and ((eventually_ge_atTop 1).and (ht.eventually_ge_atTop 16))))
  refine ⟨i₀, (hi i₀ le_rfl).2.2.1, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_,
    fun ℓ hℓ v hv1 hv2 _ ↦ ?_⟩ <;> obtain ⟨a1, a2, a3, a4⟩ := hi ℓ hℓ
  · rw [hlev _ (by omega), hlev _ a3, hlog _ a3]; linarith
  · have := g.logEnd_nonneg (ℓ + 2)
    rw [g.levelThree_t a3]
    unfold Grid.logEnd at this
    nlinarith
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel, hlev _ (by omega), hlog _ a3]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hlev _ a3]
    have h3 : 0 ≤ Real.log (g.t ℓ) := g.logEnd_nonneg ℓ
    calc 7 * (4 * (2 * Real.log (g.t ℓ))) / Δ ^ 2 = 56 / Δ ^ 2 * Real.log (g.t ℓ) := by ring
      _ ≤ 16 * Real.log (g.t ℓ) * Real.log (g.t ℓ) := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel, hsq _ a3]
    have h3 := (Nat.ceil_lt_add_one (sq_nonneg (g.levelThree (g.t ℓ)))).le
    rw [hlev _ a3] at h3 ⊢
    refine Nat.le_sub_of_add_le ?_
    have h4 : (2 * 2 * (⌈(4 * Real.log (g.t ℓ)) ^ 2⌉₊ : ℝ) + g.t ℓ) ≤ (g.t ℓ : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast h4
  · -- the level is constant on a batch
    have h3 : g.levelThree v = g.levelThree (g.t (ℓ + 1)) := by
      rw [Grid.levelThree, Grid.levelThree, g.batchOf_t_sub_one (by omega),
        g.batchOf_eq_iff.mpr (⟨by omega, by omega⟩ : g.t ℓ ≤ v - 1 ∧ v - 1 < g.t (ℓ + 1))]
    rw [h3]
    have h4 : 0 ≤ g.levelThree (g.t (ℓ + 1)) := by
      rw [g.levelThree_t (by omega)]; exact g.logEnd_nonneg _
    refine le_mul_of_one_le_left h4 (le_add_of_nonneg_right (by positivity))

end Incognita.P014
