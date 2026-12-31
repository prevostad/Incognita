/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.KInf
public import Mathlib.Data.Nat.Nth

/-! # Classes of grids with bounded ratios and the price of information

The two classes of grids on which [INC-P014, Section "The price of not knowing the grid"] compares
the information models, and the worst-case factor of a learner for imposed grids over a class.

## Main definitions

* `gridClass K X`: the class `𝒢_X` of the grids with `limsup x_ℓ ≤ X` and `B_ℓ / log t_ℓ → ∞`
  [INC-P014, Definition `def:price`]; `Grid.HasLongBatches`: `B_ℓ ≥ (log t_ℓ)^{5/4}` for `ℓ` large
  [INC-P019, Definition `def:grid`].
* `Grid.IsLongEnd g ℓ`, `Grid.longRank g k`, `Grid.longEnd g k`, `Grid.groupIndex g ℓ`: the ends
  `r_k` followed by a batch longer than a logarithm, their ranks, and `k(ℓ)`
  [INC-P014, Definition `def:groups`].
* `groupedGridClass K X`: the class `𝒢°_X` of the grids with groups of short batches [INC-P014,
  Definition `def:groups`].
* `worstFactor 𝒢 u`: `sup_{g ∈ 𝒢} limsup_ℓ u g ℓ`, in `[0, ∞]`; `priceFactor π ν a X` is the factor
  `ϱ_{ν,a}(Π, X)` and `groupPriceFactor π ν a X` the factor `ϱ°_{ν,a}(Π, X)`.
* `longGridClass K X`, `classPriceFactor F π ν a X`: the same class with the condition
  `Grid.HasLongBatches`, and the factor for a class `F` of reward laws [INC-P019, Definition
  `def:price`].
* `SeesUpToPower Y π`: a learner for imposed grids that sees up to the power `Y` [INC-P014, Theorem
  `thm:horizon`].

## Main statements

* `gridClass_mono`, `groupedGridClass_mono`; `doublyExp_mem_gridClass` (witness) and
  `sequential_notMem_gridClass` (exclusion); `hasLongBatches_doublyExp` (witness) and
  `not_hasLongBatches_sequential` (exclusion).
* `longGridClass_subset_gridClass`, `classPriceFactor_unitLaws_le`: relations to [INC-P014];
  `doublyExp_mem_longGridClass` (witness), `sequential_notMem_longGridClass` (exclusion).
* `gridClass_subset_groupedGridClass`: "the class `𝒢°_X` contains `𝒢_X`".
* `eventually_longEnd_groupIndex_add_two`: "there `r_{k(ℓ)+2} = t_{ℓ+2}` for large `ℓ`".
* `InfoModel.seesUpToPower_one`: a learner of `𝓜_0` sees up to the power `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped ENNReal Topology

namespace Incognita.BatchedBandits

/-! ### Grids with long batches -/

/-- The class **`𝒢_X`** of grids [INC-P014, Definition `def:price`]: `limsup_ℓ x_ℓ ≤ X` and
`B_ℓ / log t_ℓ → ∞`, `B_ℓ = t_ℓ - t_{ℓ-1}` being the length of batch `ℓ`. The `limsup` is taken in
`EReal`, where it is `+∞` for unbounded ratios. The paper takes `X ≥ 1`. -/
def gridClass (K : ℕ) (X : ℝ) : Set (Grid K) :=
  {g | limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X ∧
    Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop}

/-- **Known case** ("clearly `𝒢_1 ⊂ 𝒢_X`"): the classes increase with `X`. -/
lemma gridClass_mono (K : ℕ) {X X' : ℝ} (h : X ≤ X') : gridClass K X ⊆ gridClass K X' :=
  fun _ hg ↦ ⟨hg.1.trans (EReal.coe_le_coe_iff.mpr h), hg.2⟩

namespace Grid

variable {K : ℕ} (g : Grid K)

/-- The grid has **long batches** [INC-P019, Definition `def:grid`]: `B_ℓ ≥ (log t_ℓ)^{5/4}` for
every `ℓ` large enough, `B_ℓ = t_ℓ - t_{ℓ-1}` being the length of batch `ℓ`. This is a little more
than the condition `B_ℓ / log t_ℓ → ∞` of `gridClass` (`HasLongBatches.tendsto_length_div_log`). -/
def HasLongBatches : Prop :=
  ∀ᶠ ℓ in atTop, Real.log (g.t ℓ) ^ (5 / 4 : ℝ) ≤ (g.t ℓ : ℝ) - g.t (ℓ - 1)

variable {g} in
/-- **Relation to an existing notion**: long batches satisfy the condition of [INC-P014, Definition
`def:price`], `B_ℓ / log t_ℓ → ∞`. -/
lemma HasLongBatches.tendsto_length_div_log (hg : g.HasLongBatches) :
    Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop := by
  have h1 : Tendsto (fun ℓ ↦ Real.log (g.t ℓ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp g.tendsto_logEnd_atTop
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [hg, eventually_ge_atTop 1] with ℓ hℓ hℓ1
  have h2 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ1
  rw [le_div_iff₀ h2]
  calc Real.log (g.t ℓ) ^ (1 / 4 : ℝ) * Real.log (g.t ℓ)
      = Real.log (g.t ℓ) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add_one h2.ne']
        norm_num
    _ ≤ _ := hℓ

/-! ### Groups of short batches -/

/-- The end `t_ℓ`, `ℓ ≥ 1`, is one of the ends `r_1 < r_2 < ⋯` of [INC-P014, Definition
`def:groups`]: the next batch is longer than a logarithm, `t_{ℓ+1} - t_ℓ > log t_ℓ`. -/
def IsLongEnd (ℓ : ℕ) : Prop := 1 ≤ ℓ ∧ Real.log (g.t ℓ) < (g.t (ℓ + 1) : ℝ) - g.t ℓ

/-- The rank in `g` of the end `r_k`, `k ≥ 1` [INC-P014, Definition `def:groups`]: the `k`-th `ℓ`
with `IsLongEnd g ℓ`. It is `0` if there are fewer than `k` such ends. -/
noncomputable def longRank (k : ℕ) : ℕ := Nat.nth g.IsLongEnd (k - 1)

/-- The end `r_k`, `k ≥ 1` [INC-P014, Definition `def:groups`]. It is `0` if there are fewer than
`k` such ends (the paper's `r_k = +∞` in Definition `def:horizonlearner`). The paper's `r_k⁺`, the
end of `g` that follows `r_k`, is `g.t (g.longRank k + 1)`. -/
noncomputable def longEnd (k : ℕ) : ℕ := g.t (g.longRank k)

/-- The index `k(ℓ)` [INC-P014, Definition `def:groups`]: the smallest `k ≥ 1` with `r_k ≥ t_ℓ`. -/
noncomputable def groupIndex (ℓ : ℕ) : ℕ := sInf {k | 1 ≤ k ∧ g.t ℓ ≤ g.longEnd k}

lemma isLongEnd_longRank (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) (k : ℕ) :
    g.IsLongEnd (g.longRank k) := Nat.nth_mem_of_infinite hg _

lemma tendsto_longRank (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) : Tendsto g.longRank atTop atTop :=
  (Nat.nth_strictMono hg).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)

/-- When there are infinitely many ends `r_k`, `k(ℓ)` is well defined: `k(ℓ) ≥ 1` and
`r_{k(ℓ)} ≥ t_ℓ`. -/
lemma groupIndex_spec (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) (ℓ : ℕ) :
    1 ≤ g.groupIndex ℓ ∧ g.t ℓ ≤ g.longEnd (g.groupIndex ℓ) := by
  refine Nat.sInf_mem (s := {k | 1 ≤ k ∧ g.t ℓ ≤ g.longEnd k}) ?_
  obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop 1).and
    ((g.tendsto_longRank hg).eventually_ge_atTop ℓ)).exists
  exact ⟨k, hk1, g.strictMono.monotone hk2⟩

/-- If `t_{r + 1}` is also followed by a long batch, `r` being the rank of `r_k`, then the rank of
`r_{k+1}` is `r + 1`. -/
lemma longRank_succ (hg : {ℓ | g.IsLongEnd ℓ}.Infinite) {k : ℕ} (hk : 1 ≤ k)
    (h : g.IsLongEnd (g.longRank k + 1)) : g.longRank (k + 1) = g.longRank k + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [longRank, Nat.add_sub_cancel] at h ⊢
  refine le_antisymm ((Nat.isLeast_nth_of_infinite hg (k + 1)).2 ⟨h, fun j hj ↦ ?_⟩)
    (Nat.nth_strictMono hg (Nat.lt_succ_self k))
  exact Nat.lt_succ_of_le ((Nat.nth_strictMono hg).monotone (Nat.le_of_lt_succ hj))

/-- If all the ends of rank at least `L` are followed by a long batch, `t_ℓ` is the end `r_{k(ℓ)}`
for `ℓ ≥ L`, and the following ends of the grid are the following `r_k`. -/
lemma longRank_groupIndex_add {L : ℕ} (hL : ∀ ℓ, L ≤ ℓ → g.IsLongEnd ℓ) {ℓ : ℕ} (hℓ : L ≤ ℓ)
    (i : ℕ) : g.longRank (g.groupIndex ℓ + i) = ℓ + i := by
  classical
  have hg : {ℓ | g.IsLongEnd ℓ}.Infinite :=
    Nat.frequently_atTop_iff_infinite.mp (eventually_atTop.mpr ⟨L, hL⟩).frequently
  obtain ⟨h1, h2⟩ := g.groupIndex_spec hg ℓ
  induction i with
  | zero =>
    refine le_antisymm ?_ (g.strictMono.le_iff_le.mp h2)
    have h3 : g.longRank (Nat.count g.IsLongEnd ℓ + 1) = ℓ := Nat.nth_count (hL ℓ hℓ)
    have h4 : g.groupIndex ℓ ≤ Nat.count g.IsLongEnd ℓ + 1 :=
      Nat.sInf_le ⟨by omega, by rw [longEnd, h3]⟩
    calc g.longRank (g.groupIndex ℓ + 0) ≤ g.longRank (Nat.count g.IsLongEnd ℓ + 1) :=
          (Nat.nth_strictMono hg).monotone (by omega)
      _ = ℓ := h3
  | succ i ih =>
    rw [← add_assoc, g.longRank_succ hg (by omega) (ih ▸ hL _ (by omega)), ih, add_assoc]

end Grid

/-- The class **`𝒢°_X`** of the grids with groups of short batches [INC-P014, Definition
`def:groups`]: `limsup_ℓ x_ℓ ≤ X` (in `EReal`), infinitely many ends `r_k`,
`(r_k⁺ - r_k) / log r_k → ∞` and `(r_{k+1} - r_k⁺) / log r_k⁺ → 0`. The paper takes `X ≥ 1`. -/
def groupedGridClass (K : ℕ) (X : ℝ) : Set (Grid K) :=
  {g | limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X ∧ {ℓ | g.IsLongEnd ℓ}.Infinite ∧
    Tendsto (fun k ↦ ((g.t (g.longRank k + 1) : ℝ) - g.longEnd k) / Real.log (g.longEnd k))
      atTop atTop ∧
    Tendsto (fun k ↦ ((g.longEnd (k + 1) : ℝ) - g.t (g.longRank k + 1)) /
      Real.log (g.t (g.longRank k + 1))) atTop (𝓝 0)}

/-- **Known case**: the classes `𝒢°_X` increase with `X`. -/
lemma groupedGridClass_mono (K : ℕ) {X X' : ℝ} (h : X ≤ X') :
    groupedGridClass K X ⊆ groupedGridClass K X' :=
  fun _ hg ↦ ⟨hg.1.trans (EReal.coe_le_coe_iff.mpr h), hg.2⟩

/-- On a grid with `B_ℓ / log t_ℓ → ∞`, `B_{ℓ+1} / log t_ℓ → ∞` too. -/
lemma Grid.tendsto_length_succ_div_log {K : ℕ} (g : Grid K)
    (hg : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t ℓ)) atTop atTop) :
    Tendsto (fun ℓ ↦ ((g.t (ℓ + 1) : ℝ) - g.t ℓ) / Real.log (g.t ℓ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (hg.comp (tendsto_add_atTop_nat 1))
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h1 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
  have h2 : Real.log (g.t ℓ) ≤ Real.log (g.t (ℓ + 1)) := g.logEnd_monotone (Nat.le_succ ℓ)
  have h3 := g.t_le_t (Nat.le_succ ℓ)
  exact div_le_div_of_nonneg_left (by simpa using h3) h1 h2

/-- On a grid of `𝒢_X`, every end of large rank is an `r_k`. -/
lemma eventually_isLongEnd_of_mem_gridClass {K : ℕ} {X : ℝ} {g : Grid K} (hg : g ∈ gridClass K X) :
    ∀ᶠ ℓ in atTop, g.IsLongEnd ℓ := by
  filter_upwards [(g.tendsto_length_succ_div_log hg.2).eventually_gt_atTop 1,
    eventually_ge_atTop 1] with ℓ hℓ hℓ1
  exact ⟨hℓ1, (one_lt_div (g.logEnd_pos hℓ1)).mp hℓ⟩

/-- **Known case** ("there `r_{k(ℓ)+2} = t_{ℓ+2}` for large `ℓ`", [INC-P014, after Definition
`def:groups`]): on the grids of `𝒢_X` the factors `ϱ` and `ϱ°` have the same benchmark. -/
lemma eventually_longEnd_groupIndex_add_two {K : ℕ} {X : ℝ} {g : Grid K} (hg : g ∈ gridClass K X) :
    ∀ᶠ ℓ in atTop, g.longEnd (g.groupIndex ℓ + 2) = g.t (ℓ + 2) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_isLongEnd_of_mem_gridClass hg)
  filter_upwards [eventually_ge_atTop L] with ℓ hℓ
  rw [Grid.longEnd, g.longRank_groupIndex_add hL hℓ]

/-- **Known case** ("the class `𝒢°_X` contains `𝒢_X`", [INC-P014, after Definition `def:groups`]):
when all the batches are longer than logarithmic, every end of large rank is an `r_k`, and
`r_{k+1} = r_k⁺` for `k` large. -/
lemma gridClass_subset_groupedGridClass (K : ℕ) (X : ℝ) :
    gridClass K X ⊆ groupedGridClass K X := by
  intro g hg
  have h1 := g.tendsto_length_succ_div_log hg.2
  have hlong := eventually_isLongEnd_of_mem_gridClass hg
  have hinf : {ℓ | g.IsLongEnd ℓ}.Infinite := Nat.frequently_atTop_iff_infinite.mp hlong.frequently
  have hr := g.tendsto_longRank hinf
  refine ⟨hg.1, hinf, h1.comp hr, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((tendsto_add_atTop_nat 1).comp hr).eventually hlong, eventually_ge_atTop 1]
    with k hk hk1
  rw [Grid.longEnd, g.longRank_succ hinf hk1 hk, sub_self, zero_div]

/-! ### Witness and exclusion -/

/-- **Witness**: the doubly exponential grid is in `𝒢_2`: its ratios are `2` and each end is the
square of the previous one. -/
lemma doublyExp_mem_gridClass {K s : ℕ} (hs : max 2 K ≤ s) :
    Grid.doublyExp s hs ∈ gridClass K 2 := by
  set g := Grid.doublyExp (K := K) s hs
  refine ⟨?_, ?_⟩
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    rw [Grid.ratio_doublyExp hℓ]
  · -- `t_ℓ - t_{ℓ-1} ≥ t_ℓ / 2`, and `x / log x → ∞`
    have hlim : Tendsto (fun x : ℝ ↦ x / 2 / Real.log x) atTop atTop := by
      have h := ((Real.tendsto_exp_div_pow_atTop 1).comp Real.tendsto_log_atTop).const_mul_atTop
        (show (0 : ℝ) < 1 / 2 by norm_num)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp_apply, Real.exp_log hx, pow_one]
      ring
    have ht : Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
    refine tendsto_atTop_mono' _ ?_ (hlim.comp ht)
    filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    have hsq : g.t (m + 2) = g.t (m + 1) ^ 2 := by
      simp only [g, Grid.doublyExp_t (show 1 ≤ m + 2 by omega),
        Grid.doublyExp_t (show 1 ≤ m + 1 by omega), show m + 2 - 1 = m + 1 by omega,
        show m + 1 - 1 = m by omega, pow_succ, pow_mul]
    have h2 : (2 : ℝ) ≤ g.t (m + 1) := by exact_mod_cast g.two_le_t (by omega)
    have hlog : 0 ≤ Real.log (g.t (m + 2)) := g.logEnd_nonneg _
    simp only [Function.comp_apply, show m + 2 - 1 = m + 1 by omega]
    refine div_le_div_of_nonneg_right ?_ hlog
    rw [hsq]
    push_cast
    nlinarith

/-- **Witness**: the doubly exponential grid has long batches. -/
lemma hasLongBatches_doublyExp {K s : ℕ} (hs : max 2 K ≤ s) :
    (Grid.doublyExp (K := K) s hs).HasLongBatches := by
  set g := Grid.doublyExp (K := K) s hs
  have ht : Tendsto (fun ℓ ↦ (g.t ℓ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  have h1 := ((isLittleO_log_rpow_rpow_atTop (5 / 4) one_pos).comp_tendsto ht).def
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 2] with ℓ h2 hℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hsq : g.t (m + 2) = g.t (m + 1) ^ 2 := by
    simp only [g, Grid.doublyExp_t (show 1 ≤ m + 2 by omega),
      Grid.doublyExp_t (show 1 ≤ m + 1 by omega), show m + 2 - 1 = m + 1 by omega,
      show m + 1 - 1 = m by omega, pow_succ, pow_mul]
  have h3 : (2 : ℝ) ≤ g.t (m + 1) := by exact_mod_cast g.two_le_t (by omega)
  have h4 : (g.t (m + 2) : ℝ) = (g.t (m + 1) : ℝ) ^ 2 := by exact_mod_cast hsq
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_natCast] at h2
  refine (le_abs_self _).trans (h2.trans ?_)
  rw [show m + 2 - 1 = m + 1 by omega, h4]
  nlinarith

/-- The batches of the sequential grid after the first have one round, so `B_ℓ / log t_ℓ` does not
tend to infinity. -/
lemma not_tendsto_length_div_log_sequential {K s : ℕ} (hs : max 2 K ≤ s) :
    ¬ Tendsto (fun ℓ ↦ (((Grid.sequential s hs).t ℓ : ℝ) - (Grid.sequential s hs).t (ℓ - 1)) /
      Real.log ((Grid.sequential s hs).t ℓ)) atTop atTop := by
  intro h
  obtain ⟨ℓ, h1, h2, h3⟩ := ((h.eventually_gt_atTop 1).and ((eventually_ge_atTop 2).and
    ((Grid.tendsto_logEnd_atTop (Grid.sequential s hs)).eventually_ge_atTop 1))).exists
  have h4 : (((Grid.sequential s hs).t ℓ : ℝ) - (Grid.sequential s hs).t (ℓ - 1)) = 1 := by
    rw [Grid.sequential_t (by omega), Grid.sequential_t (by omega),
      show s + ℓ - 1 = (s + (ℓ - 1) - 1) + 1 by omega]
    push_cast
    ring
  rw [h4] at h1
  have := div_le_one_of_le₀ h3 (by linarith : (0 : ℝ) ≤ _)
  exact absurd h1 (not_lt.mpr this)

/-- **Exclusion**: the sequential grid is in no class `𝒢_X`. -/
lemma sequential_notMem_gridClass {K s : ℕ} (hs : max 2 K ≤ s) (X : ℝ) :
    Grid.sequential s hs ∉ gridClass K X :=
  fun h ↦ not_tendsto_length_div_log_sequential hs h.2

/-- **Exclusion**: the sequential grid does not have long batches. -/
lemma not_hasLongBatches_sequential {K s : ℕ} (hs : max 2 K ≤ s) :
    ¬ (Grid.sequential s hs).HasLongBatches :=
  fun h ↦ not_tendsto_length_div_log_sequential hs h.tendsto_length_div_log

/-- The class **`𝒢_X`** of [INC-P019, Definition `def:price`]: the grids with long batches and
`limsup_ℓ x_ℓ ≤ X`, in `EReal` as for `gridClass`. The paper takes `X ≥ 1`. -/
def longGridClass (K : ℕ) (X : ℝ) : Set (Grid K) :=
  {g | g.HasLongBatches ∧ limsup (fun ℓ ↦ (g.ratio ℓ : EReal)) atTop ≤ X}

/-- **Relation to an existing notion**: this class is contained in the class `𝒢_X` of [INC-P014],
whose condition on the lengths is weaker. -/
lemma longGridClass_subset_gridClass (K : ℕ) (X : ℝ) : longGridClass K X ⊆ gridClass K X :=
  fun _ hg ↦ ⟨hg.2, hg.1.tendsto_length_div_log⟩

/-- **Witness**: the doubly exponential grid. -/
lemma doublyExp_mem_longGridClass {K s : ℕ} (hs : max 2 K ≤ s) :
    Grid.doublyExp s hs ∈ longGridClass K 2 :=
  ⟨hasLongBatches_doublyExp hs, (doublyExp_mem_gridClass hs).1⟩

/-- **Exclusion**: the sequential grid is in no class. -/
lemma sequential_notMem_longGridClass {K s : ℕ} (hs : max 2 K ≤ s) (X : ℝ) :
    Grid.sequential s hs ∉ longGridClass K X := fun h ↦ not_hasLongBatches_sequential hs h.1

/-! ### The worst-case factor -/

/-- The **worst case** over a class `𝒢` of grids of the upper limit of a sequence of nonnegative
real numbers: `sup_{g ∈ 𝒢} limsup_ℓ u g ℓ`, in `ℝ≥0∞`. -/
noncomputable def worstFactor {K : ℕ} (𝒢 : Set (Grid K)) (u : Grid K → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ g ∈ 𝒢, limsup (fun ℓ ↦ ENNReal.ofReal (u g ℓ)) atTop

lemma worstFactor_mono {K : ℕ} {𝒢 𝒢' : Set (Grid K)} (h : 𝒢 ⊆ 𝒢') (u : Grid K → ℕ → ℝ) :
    worstFactor 𝒢 u ≤ worstFactor 𝒢' u := biSup_mono h

/-- **Known case**: the worst case of a constant sequence over a class that is not empty. -/
lemma worstFactor_const {K : ℕ} {𝒢 : Set (Grid K)} (h : 𝒢.Nonempty) (c : ℝ) :
    worstFactor 𝒢 (fun _ _ ↦ c) = ENNReal.ofReal c := by
  simp only [worstFactor, limsup_const]
  exact biSup_const h

section Price

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]

/-- The **worst-case factor** `ϱ_{ν,a}(Π, X) = sup_{g ∈ 𝒢_X} limsup_ℓ 𝒦_a E[N_a(t_ℓ)] / log t_{ℓ+2}`
of a learner `Π = (π^g)_g` for imposed grids [INC-P014, Definition `def:price`], in `ℝ≥0∞`; the
expectation is under `π^g` run on `g`, and `𝒦_a = 𝒦_inf(ν_a, m⋆)`. The paper defines it when `π^g`
is consistent at the batch ends of every `g ∈ 𝒢_X`. -/
noncomputable def priceFactor (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (a : α) (X : ℝ) : ℝ≥0∞ :=
  worstFactor (gridClass (Fintype.card α) X) fun g ℓ ↦
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))) /
        Real.log (g.t (ℓ + 2))

/-- **Known case** ("the factor is non-decreasing in `X`", proof of [INC-P014, Corollary
`cor:three`]). -/
lemma priceFactor_mono (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (a : α) {X X' : ℝ} (h : X ≤ X') :
    priceFactor π ν a X ≤ priceFactor π ν a X' := worstFactor_mono (gridClass_mono _ h) _

/-- The **worst-case factor** `ϱ_{ν,a}(Π, X) = sup_{g ∈ 𝒢_X} limsup_ℓ 𝒦_a E[N_a(t_ℓ)] / log t_{ℓ+2}`
for a class `F` of reward laws [INC-P019, Definition `def:price`], in `ℝ≥0∞`: `𝒦_a = 𝒦_F(ν_a, m⋆)`
and `𝒢_X` is `longGridClass`. The paper defines it for `0 < 𝒦_a < ∞`, where `toReal` changes
nothing. -/
noncomputable def classPriceFactor (F : Set (Measure ℝ))
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α)
    (X : ℝ) : ℝ≥0∞ :=
  worstFactor (longGridClass (Fintype.card α) X) fun g ℓ ↦
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))) /
        Real.log (g.t (ℓ + 2))

/-- **Relation to an existing notion**: for the laws on `[0, 1]`, the factor is at most that of
[INC-P014], whose class of grids is larger. -/
lemma classPriceFactor_unitLaws_le (π : Grid (Fintype.card α) → Algorithm Unit α ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (X : ℝ) :
    classPriceFactor unitLaws π ν a X ≤ priceFactor π ν a X :=
  worstFactor_mono (longGridClass_subset_gridClass _ X) _

/-- The **worst-case factor with groups of short batches**
`ϱ°_{ν,a}(Π, X) = sup_{g ∈ 𝒢°_X} limsup_ℓ 𝒦_a E[N_a(t_ℓ)] / log r_{k(ℓ)+2}` [INC-P014, Definition
`def:groups`], in `ℝ≥0∞`. The paper defines it when `π^g` is consistent at the batch ends of every
`g ∈ 𝒢°_X`. -/
noncomputable def groupPriceFactor (π : Grid (Fintype.card α) → Algorithm Unit α ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (X : ℝ) : ℝ≥0∞ :=
  worstFactor (groupedGridClass (Fintype.card α) X) fun g ℓ ↦
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal *
      (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure (π g) (Environment.bandit ν))) /
        Real.log (g.longEnd (g.groupIndex ℓ + 2))

end Price

/-! ### Seeing up to a power -/

section Power

variable {𝓐 𝓨 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨] {K : ℕ}

/-- A learner `π = (π^g)_g` for imposed grids **sees up to the power `Y`** [INC-P014, Theorem
`thm:horizon`]: each `π^g` is batched on `g` (it is a learner for imposed grids), and for every
paper's round `t ≥ 1` and all grids `g, g'` with the same ends in `[1, t^Y]`, `π^g_t = π^{g'}_t`.
The round is `n = t - 1`. The paper takes `Y ≥ 1`. -/
structure SeesUpToPower (Y : ℝ) (π : Grid K → Algorithm Unit 𝓐 𝓨) : Prop where
  /-- Each learner of the family is batched on its grid. -/
  isBatched : ∀ g, IsBatched (π g) g
  /-- At the paper's round `t = n + 1` the policy depends on the ends in `[1, t^Y]` only. -/
  policy_eq : ∀ (g g' : Grid K) (n : ℕ),
    (∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ Y →
      (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) → (π g).policy n = (π g').policy n

/-- **Known case**: a family that sees up to the power `Y` sees up to every larger power. -/
lemma SeesUpToPower.mono {Y Y' : ℝ} (hY : Y ≤ Y') {π : Grid K → Algorithm Unit 𝓐 𝓨}
    (h : SeesUpToPower Y π) : SeesUpToPower Y' π :=
  ⟨h.isBatched, fun g g' n hu ↦ h.policy_eq g g' n fun u h1 h2 ↦ hu u h1 (h2.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 n) hY))⟩

/-- Two grids with the same ends in `[1, n]` have the same first ends, up to the batch of `n`. -/
lemma Grid.t_le_of_range_iff {g g' : Grid K} {n : ℕ}
    (h : ∀ u : ℕ, 1 ≤ u → u ≤ n → (u ∈ Set.range g.t ↔ u ∈ Set.range g'.t)) {j : ℕ}
    (hj : g.t j ≤ n) : g'.t j ≤ g.t j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : g.t j < g.t (j + 1) := g.strictMono (Nat.lt_succ_self j)
    obtain ⟨m, hm⟩ := (h _ (by omega) hj).mp ⟨j + 1, rfl⟩
    have hjm : j < m := g'.strictMono.lt_iff_lt.mp (by have := ih (by omega); omega)
    exact hm ▸ g'.strictMono.monotone hjm

/-- **Known case** (used in the proof of [INC-P014, Theorem `thm:horizon`(ii)] for `Y = 1`): a
learner of `𝓜_0` sees up to the power `1`, since at the paper's round `t` it uses only `t` and the
ends smaller than `t`. -/
lemma InfoModel.seesUpToPower_one {π : Grid K → Algorithm Unit 𝓐 𝓨} (hπ : InfoModel 0 π) :
    SeesUpToPower 1 π := by
  refine ⟨hπ.isBatched, fun g g' n hu ↦ ?_⟩
  have h (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ n) : u ∈ Set.range g.t ↔ u ∈ Set.range g'.t := by
    refine hu u h1 ?_
    rw [Real.rpow_one]
    exact_mod_cast h2.trans (Nat.le_succ n)
  have h' (u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ n) := (h u h1 h2).symm
  have heq (j : ℕ) (hj : g.t j ≤ n) : g.t j = g'.t j := by
    have h1 := Grid.t_le_of_range_iff h hj
    exact le_antisymm (Grid.t_le_of_range_iff h' (h1.trans hj)) h1
  obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_add_of_le' (g.one_le_batchOf n)
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.mp hℓ
  refine hπ.policy_eq g g' ℓ n hℓ (g'.batchOf_eq_iff.mpr ⟨heq ℓ h1 ▸ h1, ?_⟩) fun j _ hj ↦ ?_
  · by_contra hlt
    have := Grid.t_le_of_range_iff h' (not_lt.mp hlt)
    omega
  · have hj' : j ≤ ℓ := by simpa using hj
    exact heq j ((g.strictMono.monotone hj').trans h1)

end Power

end Incognita.BatchedBandits
