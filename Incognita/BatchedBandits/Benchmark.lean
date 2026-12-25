/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid
public import Incognita.BatchedBandits.KInf

/-! # The benchmark of the regret for any batch lengths

On a grid with short batches, a learner may postpone some pulls to the short batches, which the arms
have to share. The value of the best sharing is a linear program [INC-P014, Definition `def:bench`].

## Main definitions

* `sharingSet S lo m D`, `sharingValue S w lo m D`: the vectors `κ ≥ lo` with
  `∑_{a ∈ S} max(m_i(a) - κ_a, 0) ≤ D_i` for every `i`, and the infimum of `∑_{a ∈ S} w_a κ_a` over
  them.
* `Grid.IsWindow g θ`: `θ` is a window `ϑ`, a non-decreasing sequence of positive numbers with
  `ϑ_ℓ = O(log t_ℓ)`.
* `Grid.windowLevel g θ ℓ`: the logarithm `β_ℓ(ϑ)` of the end that follows the last end of the
  window.
* `benchmark g ν θ ℓ`: the benchmark `Γ_ℓ(ϑ)` of the instance `ν`.

## Main statements

* `sharingValue_singleton`: the value for one arm.
* `Grid.exists_windowLevel_eq`, `Grid.log_le_windowLevel`: the maximum `β_ℓ(ϑ)` is attained, and it
  is at least every `log t_{q+1}` of its definition; `Grid.log_t_add_two_le_windowLevel`,
  `Grid.windowLevel_eq_log_t_add_two`: it is at least `log t_{ℓ+2}`, with equality when the window
  contains no other end than `t_{ℓ+1}`.
* `benchmark_of_forall_eq`: the value of `Γ_ℓ(ϑ)` when only one arm is sub-optimal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics

namespace Incognita.BatchedBandits

/-! ### Sharing rounds between arms -/

section Sharing

variable {α ι : Type*}

/-- The counts `κ` that satisfy the constraints of the linear programs of [INC-P014, Definition
`def:bench`, Corollary `cor:logbatch` and Lemma `lem:sharing`]: `κ_a ≥ lo_a` for the arms `a` of
`S`, and, for every `i`, `D_i` rounds are enough to bring all the arms of `S` from `κ` to the counts
`m_i`. The values of `κ` outside `S` are free. -/
def sharingSet (S : Finset α) (lo : α → ℝ) (m : ι → α → ℝ) (D : ι → ℝ) : Set (α → ℝ) :=
  {κ | (∀ a ∈ S, lo a ≤ κ a) ∧ ∀ i, ∑ a ∈ S, max (m i a - κ a) 0 ≤ D i}

/-- The **value of the best sharing**: the infimum of `∑_{a ∈ S} w_a κ_a` over `sharingSet S lo m D`
(`0` if this set is empty). The minima `Γ_ℓ(ϑ)`, `v(ν)` and `F(n, m)` of [INC-P014, Definition
`def:bench`, Corollary `cor:logbatch` and Lemma `lem:sharing`] are values of this form, for `S` the
set of the sub-optimal arms and `w` the gaps. -/
noncomputable def sharingValue (S : Finset α) (w lo : α → ℝ) (m : ι → α → ℝ) (D : ι → ℝ) : ℝ :=
  sInf ((fun κ ↦ ∑ a ∈ S, w a * κ a) '' sharingSet S lo m D)

/-- For one arm, the constraints are `κ_a ≥ lo_a` and `κ_a ≥ m_i(a) - D_i`. -/
lemma mem_sharingSet_singleton {a : α} {lo : α → ℝ} {m : ι → α → ℝ} {D : ι → ℝ}
    (hD : ∀ i, 0 ≤ D i) {κ : α → ℝ} :
    κ ∈ sharingSet {a} lo m D ↔ lo a ≤ κ a ∧ ∀ i, m i a - D i ≤ κ a := by
  simp only [sharingSet, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
    Finset.sum_singleton, max_le_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ by linarith [h.1], fun h ↦ ?_⟩
  exact ⟨by linarith, hD i⟩

/-- **Known case**: for one arm, the value is `w_a M`, where `M` is the largest of `lo_a` and of the
numbers `m_i(a) - D_i`. The remark after [INC-P014, Corollary `cor:logbatch`],
`v(ν) = Δ_a max(x / 𝒦_a, x² / 𝒦_a - c)`, is the case of one constraint. -/
lemma sharingValue_singleton {a : α} {w lo : α → ℝ} {m : ι → α → ℝ} {D : ι → ℝ}
    (hw : 0 ≤ w a) (hD : ∀ i, 0 ≤ D i) {M : ℝ}
    (hM : IsGreatest (insert (lo a) (Set.range fun i ↦ m i a - D i)) M) :
    sharingValue {a} w lo m D = w a * M := by
  have hle : lo a ≤ M ∧ ∀ i, m i a - D i ≤ M :=
    ⟨hM.2 (Set.mem_insert _ _), fun i ↦ hM.2 (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  refine IsLeast.csInf_eq ⟨⟨fun _ ↦ M, (mem_sharingSet_singleton hD).mpr hle, by simp⟩, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  obtain ⟨h1, h2⟩ := (mem_sharingSet_singleton hD).mp hκ
  simp only [Finset.sum_singleton]
  refine mul_le_mul_of_nonneg_left ?_ hw
  rcases hM.1 with h | ⟨i, h⟩
  · exact h ▸ h1
  · exact h ▸ h2 i

end Sharing

/-! ### Windows -/

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- A **window** `ϑ = (ϑ_ℓ)_{ℓ ≥ 1}` on a grid [INC-P014, Definition `def:bench`]: a non-decreasing
sequence of positive numbers with `ϑ_ℓ = O(log t_ℓ)`. -/
structure IsWindow (θ : ℕ → ℝ) : Prop where
  /-- The sequence is non-decreasing on the ranks `ℓ ≥ 1`. -/
  monotoneOn : MonotoneOn θ (Set.Ici 1)
  /-- Its terms are positive. -/
  pos : ∀ ℓ, 1 ≤ ℓ → 0 < θ ℓ
  /-- `ϑ_ℓ = O(log t_ℓ)`. -/
  isBigO : θ =O[atTop] fun ℓ ↦ Real.log (g.t ℓ)

/-- **Witness**: the constant windows of [INC-P014, Theorem `thm:allgrids`(i)]. -/
lemma isWindow_const {c : ℝ} (hc : 0 < c) : g.IsWindow fun _ ↦ c :=
  ⟨monotoneOn_const, fun _ _ ↦ hc, (isLittleO_const_left.mpr
    (Or.inr (tendsto_norm_atTop_atTop.comp g.tendsto_logEnd_atTop))).isBigO⟩

/-- **Witness**: `ϑ_ℓ = log t_ℓ` is a window that tends to infinity, as in [INC-P014, Theorem
`thm:allgrids`(ii)]. -/
lemma isWindow_logEnd : g.IsWindow g.logEnd :=
  ⟨g.logEnd_monotone.monotoneOn _, fun _ hℓ ↦ g.logEnd_pos hℓ, isBigO_refl _ _⟩

/-- The ranks `q ≥ ℓ + 1` of the ends of the window that follows `t_{ℓ+1}`:
`t_q ≤ t_{ℓ+1} + ϑ_{ℓ+1} log t_{ℓ+1}` [INC-P014, Definition `def:bench`]. -/
def windowRanks (θ : ℕ → ℝ) (ℓ : ℕ) : Set ℕ :=
  {q | ℓ + 1 ≤ q ∧ (g.t q : ℝ) ≤ g.t (ℓ + 1) + θ (ℓ + 1) * Real.log (g.t (ℓ + 1))}

/-- The number `β_ℓ(ϑ) = max {log t_{q+1} : q ≥ ℓ + 1, t_q ≤ t_{ℓ+1} + ϑ_{ℓ+1} log t_{ℓ+1}}`
[INC-P014, Definition `def:bench`]. The maximum is attained when `ϑ_{ℓ+1} ≥ 0`
(`exists_windowLevel_eq`). -/
noncomputable def windowLevel (θ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  sSup ((fun q ↦ Real.log (g.t (q + 1))) '' g.windowRanks θ ℓ)

lemma finite_windowRanks (θ : ℕ → ℝ) (ℓ : ℕ) : (g.windowRanks θ ℓ).Finite := by
  refine (Set.finite_Iic ⌊(g.t (ℓ + 1) : ℝ) + θ (ℓ + 1) * Real.log (g.t (ℓ + 1))⌋₊).subset ?_
  exact fun q hq ↦ (g.le_t q).trans (Nat.le_floor hq.2)

lemma succ_mem_windowRanks {θ : ℕ → ℝ} {ℓ : ℕ} (hθ : 0 ≤ θ (ℓ + 1)) :
    ℓ + 1 ∈ g.windowRanks θ ℓ :=
  ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg hθ (g.logEnd_nonneg (ℓ + 1)))⟩

/-- The maximum in the definition of `β_ℓ(ϑ)` is attained. -/
lemma exists_windowLevel_eq {θ : ℕ → ℝ} {ℓ : ℕ} (hθ : 0 ≤ θ (ℓ + 1)) :
    ∃ q ∈ g.windowRanks θ ℓ, g.windowLevel θ ℓ = Real.log (g.t (q + 1)) := by
  obtain ⟨q, hq, h⟩ := (Set.Nonempty.image (fun q ↦ Real.log (g.t (q + 1)))
    ⟨_, g.succ_mem_windowRanks hθ⟩).csSup_mem ((g.finite_windowRanks θ ℓ).image _)
  exact ⟨q, hq, h.symm⟩

/-- `β_ℓ(ϑ)` is at least every number of the set in its definition. -/
lemma log_le_windowLevel {θ : ℕ → ℝ} {ℓ q : ℕ} (hq : q ∈ g.windowRanks θ ℓ) :
    Real.log (g.t (q + 1)) ≤ g.windowLevel θ ℓ :=
  le_csSup ((g.finite_windowRanks θ ℓ).image _).bddAbove ⟨q, hq, rfl⟩

/-- "It is at least `log t_{ℓ+2}`" [INC-P014, after Definition `def:bench`]. -/
lemma log_t_add_two_le_windowLevel {θ : ℕ → ℝ} {ℓ : ℕ} (hθ : 0 ≤ θ (ℓ + 1)) :
    Real.log (g.t (ℓ + 2)) ≤ g.windowLevel θ ℓ :=
  g.log_le_windowLevel (g.succ_mem_windowRanks hθ)

/-- **Known case**: when the batch `ℓ + 2` is longer than the window, `β_ℓ(ϑ) = log t_{ℓ+2}`, the
benchmark of the grids with long batches [INC-P014, Theorem `thm:main`]. -/
lemma windowLevel_eq_log_t_add_two {θ : ℕ → ℝ} {ℓ : ℕ} (hθ : 0 ≤ θ (ℓ + 1))
    (h : (g.t (ℓ + 1) : ℝ) + θ (ℓ + 1) * Real.log (g.t (ℓ + 1)) < g.t (ℓ + 2)) :
    g.windowLevel θ ℓ = Real.log (g.t (ℓ + 2)) := by
  obtain ⟨q, hq, hq'⟩ := g.exists_windowLevel_eq hθ
  have h1 : g.t q < g.t (ℓ + 2) := by exact_mod_cast hq.2.trans_lt h
  have h2 := g.strictMono.lt_iff_lt.mp h1
  rw [hq', show q = ℓ + 1 by have := hq.1; omega]

end Grid

/-! ### The benchmark -/

section Benchmark

variable {α : Type*} [Fintype α] [MeasurableSpace α] {K : ℕ}

/-- The **benchmark for any batch lengths** `Γ_ℓ(ϑ)` [INC-P014, Definition `def:bench`]: the minimum
of `∑_{a : Δ_a > 0} Δ_a κ_a` over the `κ ≥ 0` with
`∑_{a : Δ_a > 0} max(β_j(ϑ) / 𝒦_a - κ_a, 0) ≤ t_j - t_ℓ` for every `j ≥ ℓ`, where
`𝒦_a = 𝒦_inf(ν_a, m⋆)`. It is written as an infimum. The paper takes `ν ∈ 𝒫` with a sub-optimal
arm, bounded ratios, a window `ϑ` and `ℓ ≥ 1`. -/
noncomputable def benchmark (g : Grid K) (ν : Kernel α ℝ) (θ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  sharingValue (Finset.univ.filter fun a ↦ 0 < Bandits.gap ν a) (Bandits.gap ν) 0
    (fun (j : Set.Ici ℓ) a ↦ g.windowLevel θ j /
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, (ν b)[id])).toReal)
    fun j ↦ (g.t j : ℝ) - g.t ℓ

/-- **Known case** [INC-P014, after Definition `def:bench`]: if `a` is the only sub-optimal arm,
`Γ_ℓ(ϑ) = Δ_a max_{j ≥ ℓ} (β_j(ϑ) / 𝒦_a - (t_j - t_ℓ))`. -/
lemma benchmark_of_forall_eq (g : Grid K) {ν : Kernel α ℝ} {θ : ℕ → ℝ} {ℓ : ℕ} {a : α}
    (ha : ∀ c, 0 < Bandits.gap ν c ↔ c = a) (hθ : 0 ≤ θ (ℓ + 1)) {M : ℝ}
    (hM : IsGreatest ((fun j ↦ g.windowLevel θ j /
      (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, (ν b)[id])).toReal -
        ((g.t j : ℝ) - g.t ℓ)) '' Set.Ici ℓ) M) :
    benchmark g ν θ ℓ = Bandits.gap ν a * M := by
  have hS : (Finset.univ.filter fun c ↦ 0 < Bandits.gap ν c) = {a} := by ext c; simp [ha c]
  rw [benchmark, hS]
  refine sharingValue_singleton ((ha a).mpr rfl).le
    (fun j ↦ sub_nonneg.mpr (g.t_le_t j.property)) ⟨Set.mem_insert_of_mem _ ?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := hM.1
    exact ⟨⟨j, hj⟩, h⟩
  · rintro _ (rfl | ⟨j, rfl⟩)
    · -- the constraint `j = ℓ` gives `M ≥ β_ℓ / 𝒦_a ≥ 0`
      refine le_trans ?_ (hM.2 ⟨ℓ, Set.self_mem_Ici, rfl⟩)
      simp only [Pi.zero_apply, sub_self, sub_zero]
      exact div_nonneg ((g.logEnd_nonneg (ℓ + 2)).trans (g.log_t_add_two_le_windowLevel hθ))
        ENNReal.toReal_nonneg
    · exact hM.2 ⟨j, j.property, rfl⟩

end Benchmark

end Incognita.BatchedBandits
