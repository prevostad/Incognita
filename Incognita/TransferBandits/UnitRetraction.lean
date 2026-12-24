/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitStacks

/-! # Truncating the stacks to `[0,1]`

The map `ρ` that truncates every value of the stacks to `[0,1]` is a retraction of the source space
`SourceSpace α` (real stacks) onto the paper's source space `unitSourceSpace α`. It reads the box of
`n` on the box of `n`, so it transports the notions defined on `unitSourceSpace α` to the real
stacks.

## Main statements

* `exists_unitRetraction`: the truncation `ρ` exists, is measurable, is the identity on
  `unitSourceSpace α`, and is measurable from `𝒢_n` to the trace of `𝒢_n` for every `n`.
* `IsUnitSizeRule.comp_retraction`: if `N` is a size rule on the stacks with values in `[0,1]`, then
  `N ∘ ρ` is a size rule on the real stacks.
* `PriorStrategy.exists_isStoppingTime_of_unit`: a prior game stopped at a stopping time defined on
  the stacks with values in `[0,1]` has there the counts of a prior game stopped at a stopping time
  defined on the real stacks. The new strategy truncates the values of its history.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.TransferBandits

variable {α : Type*}

/-- **Truncation of the stacks**: there is a measurable retraction `ρ` of the source space onto the
points whose stacks have values in `[0,1]`, which keeps the randomisation, truncates each value, and
is measurable from `𝒢_n` to the trace of `𝒢_n` for every `n`. -/
lemma exists_unitRetraction (α : Type*) :
    ∃ ρ : SourceSpace α → unitSourceSpace α,
      (∀ ω, (ρ ω : SourceSpace α) =
        (ω.1, fun a j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ω.2 a j) : ℝ))) ∧
      (∀ ω : unitSourceSpace α, ρ ω = ω) ∧ Measurable ρ ∧
      ∀ n : α → ℕ, Measurable[boxSigma n, (boxSigma n).comap Subtype.val] ρ := by
  have hp : Measurable fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
    (continuous_subtypeVal.comp continuous_projIcc).measurable
  refine ⟨fun ω ↦ ⟨(ω.1, fun a j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ω.2 a j) : ℝ)),
    fun a j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ω.2 a j)).property⟩, fun _ ↦ rfl, fun ω ↦ ?_, ?_,
    fun n ↦ ?_⟩
  · refine Subtype.ext (Prod.ext rfl (funext fun a ↦ funext fun j ↦ ?_))
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (ω.property a j))
  · refine Measurable.subtype_mk (measurable_fst.prodMk (measurable_pi_iff.mpr fun a ↦
      measurable_pi_iff.mpr fun j ↦ hp.comp (by fun_prop)))
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hq : Measurable fun y : (ℕ → unitInterval) × ((a : α) → Fin (n a) → ℝ) ↦
        ((y.1, fun a j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (y.2 a j) : ℝ)) :
          (ℕ → unitInterval) × ((a : α) → Fin (n a) → ℝ)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun a ↦
        measurable_pi_iff.mpr fun j ↦ hp.comp (by fun_prop))
    exact ⟨_, hq ht, rfl⟩

/-- If `N` is a size rule on the stacks with values in `[0,1]`, then `N ∘ ρ` is a size rule on the
real stacks, for `ρ` measurable from `𝒢_n` to the trace of `𝒢_n` for every `n` (the truncation of
`exists_unitRetraction`). -/
lemma IsUnitSizeRule.comp_retraction {N : unitSourceSpace α → α → ℕ} (hN : IsUnitSizeRule N)
    {ρ : SourceSpace α → unitSourceSpace α} (hρ : Measurable ρ)
    (hρn : ∀ n : α → ℕ, Measurable[boxSigma n, (boxSigma n).comap Subtype.val] ρ) :
    IsSizeRule (N ∘ ρ) where
  measurable := hN.measurable.comp hρ
  measurableSet_eq n := hρn n (hN.measurableSet_eq n)

namespace PriorStrategy

variable [MeasurableSpace α] [DecidableEq α]

/-- The strategy that truncates to `[0,1]` the values of its history and then plays `g`: on the real
stacks, it has the counts of `g` on the truncated stacks, and the history of `g` there is its own
history, truncated. -/
lemma exists_state_truncated (g : PriorStrategy α) :
    ∃ g' : PriorStrategy α, ∀ (ω ω' : SourceSpace α),
      ω' = (ω.1, fun a j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ω.2 a j) : ℝ)) → ∀ r,
        g.state ω' r = ((g'.state ω r).1, fun i ↦ (((g'.state ω r).2 i).1,
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((g'.state ω r).2 i).2 : ℝ))) := by
  have hp : Measurable fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
    (continuous_subtypeVal.comp continuous_projIcc).measurable
  refine ⟨⟨fun r x ↦ g.act r (x.1, fun i ↦ ((x.2 i).1,
    (Set.projIcc (0 : ℝ) 1 zero_le_one (x.2 i).2 : ℝ))), fun r ↦ (g.measurable_act r).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        Measurable.prodMk (by fun_prop) (hp.comp (by fun_prop))))⟩, ?_⟩
  rintro ω _ rfl r
  induction r with
  | zero => exact Prod.ext rfl (funext fun i ↦ i.elim0)
  | succ r ih =>
    simp only [state_succ, ih, MeasurableEquiv.finSuccProd_symm_apply]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

/-- **Stopping times on the stacks with values in `[0,1]` extend to the real stacks**: the stopped
counts of a prior game at a stopping time `τ` defined on `unitSourceSpace α` are the restriction of
the stopped counts of a prior game (another strategy) at a stopping time defined on the real
stacks. -/
lemma exists_isStoppingTime_of_unit (g : PriorStrategy α) {T' : ℕ} {τ : unitSourceSpace α → ℕ}
    (hτ : g.IsUnitStoppingTime T' τ) :
    ∃ (g' : PriorStrategy α) (τ' : SourceSpace α → ℕ), g'.IsStoppingTime T' τ' ∧
      ∀ ω : unitSourceSpace α, g'.stoppedCounts τ' ω = g.unitStoppedCounts τ ω := by
  have hp : Measurable fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
    (continuous_subtypeVal.comp continuous_projIcc).measurable
  obtain ⟨ρ, hρ, hρid, -, -⟩ := exists_unitRetraction α
  obtain ⟨g', hg'⟩ := g.exists_state_truncated
  have hst := fun ω ↦ hg' ω (ρ ω) (hρ ω)
  refine ⟨g', τ ∘ ρ, ⟨fun ω ↦ hτ.le (ρ ω), fun r ↦ ?_⟩, fun ω ↦ ?_⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, htτ⟩ := hτ.measurableSet_eq r
    have hq : Measurable fun x : (ℕ → unitInterval) × (Fin r → α × ℝ) ↦
        ((x.1, fun i ↦ ((x.2 i).1, (Set.projIcc (0 : ℝ) 1 zero_le_one (x.2 i).2 : ℝ))) :
          (ℕ → unitInterval) × (Fin r → α × ℝ)) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        Measurable.prodMk (by fun_prop) (hp.comp (by fun_prop)))
    refine ⟨_, hq ht, ?_⟩
    ext ω
    have h := Set.ext_iff.mp htτ (ρ ω)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hst] at h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, ← h, hρ]
  · have h := congrArg Prod.fst (hst ω (τ ω))
    rw [hρid] at h
    -- both sides are the counts of a state, by definition
    change (g'.state ω (τ (ρ ω))).1 = (g.state ω (τ ω)).1
    rw [hρid]
    exact h.symm

end PriorStrategy

end Incognita.TransferBandits
