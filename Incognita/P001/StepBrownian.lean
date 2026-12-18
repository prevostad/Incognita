/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RestartFrozen
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.CondExp

/-! # P001, `lem:g-step`, Step 4: the restarted Brownian motions glue into one

In Step 4 of the proof of [INC-P001, Lemma `lem:g-step`], the process `B` is defined cell by
cell: on the cell `[t_j, t_{j+1}]`, `B(t) - B(t_j) = V_j(t - t_j)`, where `V_j` is a
`K`-dimensional standard Brownian motion independent of a σ-algebra `ℐ_j` (by Step 3 and
`lem:g-restart`(b)), the `ℐ_j` increase with `j`, and `B` on `[0, t_j]` is `ℐ_j`-measurable. The
paper then shows that `B` is a Brownian motion for the filtration
`𝒢̃_t = ℐ_j ∨ σ(B(r) - B(t_j) : t_j ≤ r ≤ t)` (cutting an increment at the grid points between its
ends, and conditioning from the last piece to the first). This file proves it, in the form of the
hypotheses of `Incognita.Statements.P001.realize_discrete` (`lem:g-real`): the increment
`B(t) - B(s)` is independent of `𝒢̃_s` with law `𝒩(0, (t - s) I_K)`.

The filtration is `𝒢̃_s = (⋁_{t_j ≤ s} ℐ_j) ∨ σ(B(r) : r ≤ s)`. The proof shows, for
`A ∈ 𝒢̃_s`, that the law of `B(t) - B(s)` restricted to `A` is `P(A) 𝒩(0, (t - s) I_K)`: inside
one cell by `lem:g-restart`(a) at the constant level `s - t_j` (`restart_level`), and across a
grid point `t_j` by a convolution, since `B(t) - B(t_j)` is independent of `ℐ_j`, which contains
`A` and `B(t_j) - B(s)` (`map_restrict_add_eq_conv`, `pi_gaussianReal_conv_pi_gaussianReal`).

## Main statements

* `Incognita.P001.exists_filtration_brownian_of_cells`: the filtration `𝒢̃` and the three
  properties of `B` that `realize_discrete` reads (adapted, independent increments, Gaussian
  increments).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section General

variable {Ω E : Type*}

/-- The law of `D` restricted to an event `A` of a σ-algebra `𝓜` independent of `D` is
`P(A)` times the law of `D`. -/
lemma map_restrict_eq_smul_map_of_indep [MeasurableSpace E] {𝓜 : MeasurableSpace Ω}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {D : Ω → E} (hD : Measurable D)
    (hind : Indep (MeasurableSpace.comap D inferInstance) 𝓜 P) {A : Set Ω}
    (hA : MeasurableSet[𝓜] A) :
    (P.restrict A).map D = P A • P.map D := by
  ext S hS
  rw [Measure.map_apply hD hS, Measure.restrict_apply (hD hS), smul_apply,
    Measure.map_apply hD hS, smul_eq_mul, (Indep_iff _ _ _).1 hind _ _ ⟨S, hS, rfl⟩ hA,
    mul_comm]

/-- **Adding an independent variable convolves the laws**: if `X` and the event `A` belong to a
σ-algebra `𝓜` and `D` is independent of `𝓜`, the law of `X + D` restricted to `A` is the law of
`X` restricted to `A` convolved with the law of `D`. -/
lemma map_restrict_add_eq_conv [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {𝓜 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (h𝓜 : 𝓜 ≤ mΩ) {X D : Ω → E} (hX : Measurable[𝓜] X) (hD : Measurable D)
    (hind : Indep (MeasurableSpace.comap D inferInstance) 𝓜 P) {A : Set Ω}
    (hA : MeasurableSet[𝓜] A) :
    (P.restrict A).map (fun ω ↦ X ω + D ω) = (P.restrict A).map X ∗ P.map D := by
  have hXm : Measurable X := hX.mono h𝓜 le_rfl
  have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep h𝓜 hX hD hind hA
  rw [Measure.conv, ← hprod, Measure.map_map measurable_add (hXm.prodMk hD)]
  rfl

/-- The product of centred Gaussian laws of variance `v`, convolved with that of variance `w`, is
the product of centred Gaussian laws of variance `v + w`. -/
lemma pi_gaussianReal_conv_pi_gaussianReal {α : Type*} [Fintype α] (v w : ℝ≥0) :
    (Measure.pi fun _ : α ↦ gaussianReal 0 v) ∗ (Measure.pi fun _ : α ↦ gaussianReal 0 w) =
      Measure.pi fun _ : α ↦ gaussianReal 0 (v + w) := by
  rw [Measure.conv, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ α
      (fun _ ↦ gaussianReal 0 v) (fun _ ↦ gaussianReal 0 w)).map_eq,
    Measure.map_map measurable_add (MeasurableEquiv.measurable _)]
  have h : ((fun x : (α → ℝ) × (α → ℝ) ↦ x.1 + x.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ α) =
        fun z k ↦ (fun p : ℝ × ℝ ↦ p.1 + p.2) (z k) := rfl
  rw [h, Measure.pi_map_pi fun _ ↦ measurable_add.aemeasurable]
  congr with k : 1
  rw [← Measure.conv, gaussianReal_conv_gaussianReal, add_zero]

/-- The value at time `b` of a `K`-dimensional standard Brownian motion (every arm
`IsPreBrownianReal`, the arm paths independent) has the law `𝒩(0, b I_K)`. -/
lemma hasLaw_eval_pi_gaussianReal {α : Type*} [Fintype α] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → α → ℝ} (hYm : ∀ t, Measurable (Y t))
    (hY : ∀ k, IsPreBrownianReal (fun t ω ↦ Y t ω k) P)
    (hYi : iIndepFun (fun k ω (t : ℝ≥0) ↦ Y t ω k) P) (b : ℝ≥0) :
    HasLaw (Y b) (Measure.pi fun _ : α ↦ gaussianReal 0 b) P := by
  have hi : iIndepFun (fun k ω ↦ Y b ω k) P :=
    hYi.comp (fun _ (x : ℝ≥0 → ℝ) ↦ x b) fun _ ↦ measurable_pi_apply b
  refine ⟨(hYm b).aemeasurable, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    fun k ↦ ((measurable_pi_apply k).comp (hYm b)).aemeasurable).1 hi
  refine h.trans ?_
  congr with k : 1
  exact ((hY k).hasLaw_eval b).map_eq

end General

section Glue

variable {α : Type*} [Fintype α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- [INC-P001, Lemma `lem:g-step`, Step 4] **The restarted Brownian motions glue into a Brownian
motion.** Let `g` be a grid `0 = t_0 < ⋯ < t_m = 1`, `ℐ_0 ≤ ⋯ ≤ ℐ_{m-1}` sub-σ-algebras, and
`B : [0, 1] → Ω → ℝ^α` with measurable values, `B` on `[0, t_j]` `ℐ_j`-measurable, and
`B(t) = B(t_j) + V_j(t - t_j)` on the cell `[t_j, t_{j+1}]`, where `V_j` is a `K`-dimensional
standard Brownian motion (measurable values, continuous paths, every arm `IsPreBrownianReal`, the
arm paths independent) independent of `ℐ_j`. Then `B` is adapted to a filtration `𝒢̃` (here
`𝒢̃_s = (⋁_{t_j ≤ s} ℐ_j) ∨ σ(B(r) : r ≤ s)`) for which, for `s ≤ t`, the increment
`B(t) - B(s)` is independent of `𝒢̃_s` with law `𝒩(0, (t - s) I_K)`: the hypotheses of
`realize_discrete` on `B` but `B(0) = 0` and the continuity.

As in the paper, the increment is cut at the grid points between `s` and `t`: inside a cell it
is an increment of `V_j` after the time `s - t_j`, independent of `ℐ_j ∨ σ(V_j(r ∧ (s - t_j)))`
(`restart_level` at a constant level), which contains `𝒢̃_s`; across the grid point `t_j`, the
law of `B(t_j) - B(s)` on an event of `𝒢̃_s` is convolved with that of `B(t) - B(t_j)`, which is
independent of `ℐ_j` (instead of the paper's tower property for the characteristic function). -/
theorem exists_filtration_brownian_of_cells [IsProbabilityMeasure P] (g : TimeGrid)
    (ℐ : Fin g.m → MeasurableSpace Ω) (hℐ : ∀ j, ℐ j ≤ mΩ) (hℐm : Monotone ℐ)
    (B : I → Ω → α → ℝ) (hBm : ∀ t, Measurable (B t))
    (hBpast : ∀ (j : Fin g.m) (t : I), t ≤ g.t j.castSucc → Measurable[ℐ j] (B t))
    (V : Fin g.m → ℝ≥0 → Ω → α → ℝ) (hVm : ∀ j r, Measurable (V j r))
    (hVc : ∀ j ω, Continuous fun r ↦ V j r ω)
    (hV : ∀ j k, IsPreBrownianReal (fun r ω ↦ V j r ω k) P)
    (hVi : ∀ j, iIndepFun (fun k ω (r : ℝ≥0) ↦ V j r ω k) P)
    (hVℐ : ∀ j, Indep (MeasurableSpace.comap (fun ω (r : ℝ≥0) (k : α) ↦ V j r ω k)
      inferInstance) (ℐ j) P)
    (hBV : ∀ (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ →
      B t = B (g.t j.castSucc) + V j (Real.toNNReal ((t : ℝ) - g.t j.castSucc))) :
    ∃ G : Filtration I mΩ, (∀ j, ℐ j ≤ G (g.t j.castSucc)) ∧ Adapted G B ∧
      (∀ s t : I, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (G s) P) ∧
      ∀ s t : I, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω)
        (Measure.pi fun _ : α ↦ gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P := by
  set G : I → MeasurableSpace Ω := fun s ↦
    (⨆ (j : Fin g.m) (_ : g.t j.castSucc ≤ s), ℐ j) ⊔
      ⨆ (r : I) (_ : r ≤ s), MeasurableSpace.comap (B r) inferInstance with hG
  have hGmono : Monotone G := fun s s' h ↦
    sup_le_sup (iSup₂_mono' fun j hj ↦ ⟨j, hj.trans h, le_rfl⟩)
      (iSup₂_mono' fun r hr ↦ ⟨r, hr.trans h, le_rfl⟩)
  have hGle : ∀ s, G s ≤ mΩ := fun s ↦
    sup_le (iSup₂_le fun j _ ↦ hℐ j) (iSup₂_le fun r _ ↦ (hBm r).comap_le)
  -- `𝒢̃_s ≤ ℐ_j` for `s ≤ t_j`
  have hGℐ : ∀ (j : Fin g.m) (s : I), s ≤ g.t j.castSucc → G s ≤ ℐ j := by
    intro j s hs
    refine sup_le (iSup₂_le fun i hi ↦ hℐm ?_) (iSup₂_le fun r hr ↦
      (hBpast j r (hr.trans hs)).comap_le)
    exact Fin.castSucc_le_castSucc_iff.1 (g.strictMono.le_iff_le.1 (hi.trans hs))
  -- the law of an increment on the events of `𝒢̃_s`
  set γ : ℝ≥0 → Measure (α → ℝ) := fun v ↦ Measure.pi fun _ : α ↦ gaussianReal 0 v with hγ
  have hγ0 : γ 0 = Measure.dirac 0 := by
    simp only [hγ, gaussianReal_zero_var]
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_dirac (0 : α → ℝ)
  have hdiag : ∀ (s : I) (A : Set Ω), (P.restrict A).map (fun ω ↦ B s ω - B s ω) =
      P A • γ (Real.toNNReal ((s : ℝ) - s)) := by
    intro s A
    simp only [sub_self, Real.toNNReal_zero, hγ0, Measure.map_const, Measure.restrict_apply_univ]
  -- inside one cell
  have hcell : ∀ (j : Fin g.m) (s t : I), g.t j.castSucc ≤ s → s ≤ t → t ≤ g.t j.succ →
      s < g.t j.succ → ∀ A, MeasurableSet[G s] A →
        (P.restrict A).map (fun ω ↦ B t ω - B s ω) =
          P A • γ (Real.toNNReal ((t : ℝ) - s)) := by
    intro j s t hjs hst htj hsj A hA
    set a := Real.toNNReal ((s : ℝ) - g.t j.castSucc) with ha
    set c := Real.toNNReal ((t : ℝ) - s) with hc
    obtain ⟨hW, hWi, -, hWind⟩ := restart_level P (ℐ j) (hℐ j) (V j) (hVm j) (hVc j) (hV j)
      (hVi j) (hVℐ j) (fun _ _ ↦ a) measurable_const
    have hWm : ∀ r, Measurable fun ω k ↦ V j (a + r) ω k - V j a ω k := fun r ↦
      (hVm j _).sub (hVm j _)
    have hlaw := hasLaw_eval_pi_gaussianReal hWm hW hWi c
    -- `𝒢̃_s ≤ ℐ_j ∨ σ(V_j(r ∧ a))`
    have hG𝓜 : G s ≤ ℐ j ⊔ MeasurableSpace.comap
        (fun ω (r : ℝ≥0) (k : α) ↦ V j (min r a) ω k) inferInstance := by
      refine sup_le (iSup₂_le fun i hi ↦ le_sup_of_le_left (hℐm ?_)) (iSup₂_le fun r hr ↦ ?_)
      · exact Fin.castSucc_lt_succ_iff.1 (g.strictMono.lt_iff_lt.1 (hi.trans_lt hsj))
      · refine Measurable.comap_le ?_
        by_cases hrj : r ≤ g.t j.castSucc
        · exact (hBpast j r hrj).mono le_sup_left le_rfl
        · push Not at hrj
          rw [hBV j r hrj.le ((hr.trans hst).trans htj)]
          refine ((hBpast j _ le_rfl).mono le_sup_left le_rfl).add ?_
          set ρ := Real.toNNReal ((r : ℝ) - g.t j.castSucc)
          have hρ : min ρ a = ρ := min_eq_left (Real.toNNReal_le_toNNReal (by
            have : (r : ℝ) ≤ s := hr
            linarith))
          have hm : Measurable[MeasurableSpace.comap
              (fun ω (r : ℝ≥0) (k : α) ↦ V j (min r a) ω k) inferInstance]
              (fun ω k ↦ V j (min ρ a) ω k) :=
            (measurable_pi_apply ρ).comp
              (comap_measurable (fun ω (r : ℝ≥0) (k : α) ↦ V j (min r a) ω k))
          rw [hρ] at hm
          exact hm.mono le_sup_right le_rfl
    -- the increment is the restarted process at time `c`
    have hD : (fun ω ↦ B t ω - B s ω) = fun ω k ↦ V j (a + c) ω k - V j a ω k := by
      have hac : a + c = Real.toNNReal ((t : ℝ) - g.t j.castSucc) := by
        have h1 : (0 : ℝ) ≤ (s : ℝ) - g.t j.castSucc := sub_nonneg.2 hjs
        have h2 : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 hst
        rw [ha, hc, ← Real.toNNReal_add h1 h2]
        congr 1
        ring
      funext ω k
      rw [hBV j t (hjs.trans hst) htj, hBV j s hjs (hst.trans htj), hac]
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    have hind : Indep (MeasurableSpace.comap (fun ω k ↦ V j (a + c) ω k - V j a ω k)
        inferInstance) (ℐ j ⊔ MeasurableSpace.comap
          (fun ω (r : ℝ≥0) (k : α) ↦ V j (min r a) ω k) inferInstance) P := by
      refine indep_of_indep_of_le_left hWind ?_
      exact ((measurable_pi_apply c).comp (comap_measurable
        (fun ω (r : ℝ≥0) (k : α) ↦ V j (a + r) ω k - V j a ω k))).comap_le
    rw [hD, map_restrict_eq_smul_map_of_indep (hWm c) hind (hG𝓜 _ hA), hlaw.map_eq]
  -- across the grid point `t_j`
  have hchain : ∀ (j : Fin g.m) (s t : I), s ≤ g.t j.castSucc → g.t j.castSucc ≤ t →
      t ≤ g.t j.succ → ∀ A, MeasurableSet[G s] A →
        (P.restrict A).map (fun ω ↦ B (g.t j.castSucc) ω - B s ω) =
          P A • γ (Real.toNNReal ((g.t j.castSucc : ℝ) - s)) →
        (P.restrict A).map (fun ω ↦ B t ω - B s ω) =
          P A • γ (Real.toNNReal ((t : ℝ) - s)) := by
    intro j s t hsj hjt htj A hA hprev
    set c := Real.toNNReal ((t : ℝ) - g.t j.castSucc) with hc
    have hX : Measurable[ℐ j] fun ω ↦ B (g.t j.castSucc) ω - B s ω :=
      (hBpast j _ le_rfl).sub (hBpast j s hsj)
    have hind : Indep (MeasurableSpace.comap (V j c) inferInstance) (ℐ j) P := by
      refine indep_of_indep_of_le_left (hVℐ j) ?_
      exact ((measurable_pi_apply c).comp (comap_measurable
        (fun ω (r : ℝ≥0) (k : α) ↦ V j r ω k))).comap_le
    have hsum : (fun ω ↦ B t ω - B s ω) =
        fun ω ↦ (B (g.t j.castSucc) ω - B s ω) + V j c ω := by
      funext ω
      rw [hBV j t hjt htj, Pi.add_apply]
      abel
    have h1 : (0 : ℝ) ≤ (g.t j.castSucc : ℝ) - s := sub_nonneg.2 hsj
    have h2 : (0 : ℝ) ≤ (t : ℝ) - g.t j.castSucc := sub_nonneg.2 hjt
    rw [hsum, map_restrict_add_eq_conv (hℐ j) hX (hVm j c) hind (hGℐ j s hsj _ hA), hprev,
      (hasLaw_eval_pi_gaussianReal (hVm j) (hV j) (hVi j) c).map_eq, Measure.conv_smul_left,
      hγ, pi_gaussianReal_conv_pi_gaussianReal, hc, ← Real.toNNReal_add h1 h2,
      sub_add_sub_cancel']
  -- by induction on the grid points
  have key : ∀ n : ℕ, ∀ hn : n ≤ g.m, ∀ s t : I, s ≤ t → t ≤ g.t ⟨n, by omega⟩ →
      ∀ A, MeasurableSet[G s] A →
        (P.restrict A).map (fun ω ↦ B t ω - B s ω) =
          P A • γ (Real.toNNReal ((t : ℝ) - s)) := by
    intro n
    induction n with
    | zero =>
      intro _ s t hst ht A _
      have h0 : g.t ⟨0, by omega⟩ = 0 := g.t_zero
      have ht0 : t = 0 := le_antisymm (ht.trans h0.le) unitInterval.nonneg'
      have hs0 : s = 0 := le_antisymm (hst.trans ht0.le) unitInterval.nonneg'
      rw [ht0, hs0]
      exact hdiag 0 A
    | succ n ih =>
      intro hn s t hst ht A hA
      set j : Fin g.m := ⟨n, by omega⟩
      have hjs : g.t j.succ = g.t ⟨n + 1, by omega⟩ := rfl
      rw [← hjs] at ht
      by_cases htj : t ≤ g.t j.castSucc
      · exact ih (by omega) s t hst htj A hA
      · push Not at htj
        by_cases hsj : g.t j.castSucc ≤ s
        · rcases eq_or_lt_of_le hst with rfl | hst'
          · exact hdiag s A
          · exact hcell j s t hsj hst ht (hst'.trans_le ht) A hA
        · push Not at hsj
          exact hchain j s t hsj.le htj.le ht A hA (ih (by omega) s _ hsj.le le_rfl A hA)
  have hkey : ∀ s t : I, s ≤ t → ∀ A, MeasurableSet[G s] A →
      (P.restrict A).map (fun ω ↦ B t ω - B s ω) =
        P A • γ (Real.toNNReal ((t : ℝ) - s)) := by
    intro s t hst A hA
    refine key g.m le_rfl s t hst ?_ A hA
    have h1 : g.t ⟨g.m, by omega⟩ = 1 := g.t_last
    rw [h1]
    exact unitInterval.le_one'
  have hlaw : ∀ s t : I, s ≤ t → P.map (fun ω ↦ B t ω - B s ω) =
      γ (Real.toNNReal ((t : ℝ) - s)) := by
    intro s t hst
    have h := hkey s t hst Set.univ MeasurableSet.univ
    rwa [Measure.restrict_univ, measure_univ, one_smul] at h
  refine ⟨⟨G, hGmono, hGle⟩, fun j ↦ ?_, fun t ↦ ?_, fun s t hst ↦ ?_, fun s t hst ↦
    ⟨((hBm t).sub (hBm s)).aemeasurable, hlaw s t hst⟩⟩
  · exact le_sup_of_le_left (le_iSup₂_of_le j le_rfl le_rfl)
  · refine Measurable.of_comap_le ?_
    exact le_sup_of_le_right (le_iSup₂_of_le t le_rfl le_rfl)
  · rw [Indep_iff]
    rintro _ A ⟨S, hS, rfl⟩ hA
    have hDm : Measurable fun ω ↦ B t ω - B s ω := (hBm t).sub (hBm s)
    have h := congrArg (fun μ : Measure (α → ℝ) ↦ μ S) (hkey s t hst A hA)
    simp only [Measure.map_apply hDm hS, Measure.restrict_apply (hDm hS), smul_apply,
      smul_eq_mul] at h
    rw [h, ← hlaw s t hst, Measure.map_apply hDm hS, mul_comm]

end Glue

end Incognita.P001
