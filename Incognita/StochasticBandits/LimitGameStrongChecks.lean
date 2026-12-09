/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameStrong

/-! # Checks of the strong model of the limit game

The checks of AGENTS.md §6.4 for the definitions of `Incognita.StochasticBandits.LimitGameStrong`
[INC-P001, Definition `def:g-pol`]:

* `DiscretePolicy.measurable_run`: the pair `(X, τ)` is a Borel function of `(u, y)`, so that
  `law` is the image of `P` by a measurable map (`law_apply`), not the junk value of
  `Measure.map`;
* `DiscretePolicy.constant`: the policy with one cell that splits the time equally between the
  arms, a batched policy with continuous rules (`isBatchedContinuous_constant`), and a known case:
  its allocation is `τ(t) = t (1/K, …, 1/K)` (`alloc_constant`);
* `isStrongModel_of_brownian`: a strong model exists on `ℝ × (α → Ω₁)` given one Brownian motion
  with continuous paths on some `(Ω₁, P₁)` (Mathlib does not construct one).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

namespace DiscretePolicy

variable (π : DiscretePolicy α)

lemma measurable_allocFrom_apply (n : ℕ) (s : ℝ) (k : α) :
    Measurable fun q : ℕ → α → ℝ ↦ π.allocFrom q n s k := by
  simp only [allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply j))

lemma measurable_obsFrom (n : ℕ) :
    Measurable fun z : (α → C(ℝ≥0, ℝ)) × (ℕ → α → ℝ) ↦ π.obsFrom z.1 z.2 n := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  refine Measurable.of_eval fun k ↦ ?_
  have hev : Measurable fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2 := continuous_eval.measurable
  have h2 : Measurable fun z : (α → C(ℝ≥0, ℝ)) × (ℕ → α → ℝ) ↦
      Real.toNNReal (π.allocFrom z.2 n s k) :=
    measurable_real_toNNReal.comp ((π.measurable_allocFrom_apply n s k).comp measurable_snd)
  exact hev.comp (((measurable_pi_apply k).comp measurable_fst).prodMk h2)

lemma measurable_propsUpTo (n : ℕ) :
    Measurable fun z : ℝ × (α → C(ℝ≥0, ℝ)) ↦ π.propsUpTo z.1 z.2 n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun j ↦ ?_
    simp only [propsUpTo]
    split_ifs with hj hn
    · exact (π.measurable_rule _).comp (measurable_fst.prodMk
        ((π.measurable_obsFrom n).comp (measurable_snd.prodMk ih)))
    · exact measurable_const
    · exact (measurable_pi_apply j).comp ih

/-- The pair `(X, τ)` produced by a discrete policy is a Borel function of the randomization `u`
and of the paths `y` of the arms. -/
lemma measurable_run : Measurable fun z : ℝ × (α → C(ℝ≥0, ℝ)) ↦ π.run z.1 z.2 := by
  have hp : Measurable fun z : ℝ × (α → C(ℝ≥0, ℝ)) ↦ π.props z.1 z.2 :=
    π.measurable_propsUpTo _
  refine Measurable.prodMk ?_ ?_
  · exact (π.measurable_obsFrom _).comp (measurable_snd.prodMk hp)
  · rw [ContinuousMap.measurable_iff_eval]
    intro s
    exact Measurable.of_eval fun k ↦ (π.measurable_allocFrom_apply _ _ k).comp hp

/-- On a strong model, `Q^π` is the image of `P` by `ω ↦ (X, τ)`: `Q^π(A) = P((X, τ) ∈ A)` for a
Borel `A`, not a junk value of `Measure.map`. -/
lemma law_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) {A : Set (Omega α)}
    (hA : MeasurableSet A) :
    π.law P U Y A = P ((fun ω ↦ π.run (U ω) (Y ω)) ⁻¹' A) :=
  Measure.map_apply (π.measurable_run.comp (hM.measurable_U.prodMk hM.measurable_Y)) hA

variable [Nonempty α]

/-- The **constant policy**: one cell `[0, 1]`, in which the time is split equally between the
arms. -/
noncomputable def constant : DiscretePolicy α where
  grid := TimeGrid.uniform 1 one_pos
  rule _ _ _ := (Fintype.card α : ℝ)⁻¹
  measurable_rule _ := measurable_const
  rule_mem _ _ := LMLExplore.uniform_mem_simplex α

/-- The constant policy is a batched policy with continuous rules. -/
lemma isBatchedContinuous_constant : (constant : DiscretePolicy α).IsBatchedContinuous :=
  fun _ ↦ ⟨fun _ _ ↦ (Fintype.card α : ℝ)⁻¹, continuous_const, fun _ _ ↦ rfl⟩

/-- **Known case**: the allocation of the constant policy is `τ(t) = t (1/K, …, 1/K)`. -/
lemma alloc_constant (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (t : I) (k : α) :
    (constant : DiscretePolicy α).alloc u y t k = t / Fintype.card α := by
  simp [alloc, allocFrom, props, propsUpTo, constant, TimeGrid.cellTime, TimeGrid.time,
    TimeGrid.uniform, t.property.1, t.property.2, div_eq_mul_inv]

end DiscretePolicy

section Model

variable {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
  (B : ℝ≥0 → Ω₁ → ℝ) (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)

/-- The probability `Leb|_{[0,1]} ⊗ P₁^{⊗α}` on `ℝ × (α → Ω₁)`. -/
noncomputable def productModelMeasure : Measure (ℝ × (α → Ω₁)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.pi fun _ : α ↦ P₁)

/-- The paths `Y_k = B(·)(ω_k)` of the product model, one independent copy of `B` per arm. -/
def productModelPaths (ω : ℝ × (α → Ω₁)) (k : α) : C(ℝ≥0, ℝ) := ⟨fun t ↦ B t (ω.2 k), hBc _⟩

/-- The uniform law `Leb|_{[0,1]}` is a probability. -/
lemma isProbabilityMeasure_volume_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

instance : IsProbabilityMeasure (productModelMeasure (α := α) P₁) := by
  have := isProbabilityMeasure_volume_Icc
  unfold productModelMeasure; infer_instance

include hBm in
lemma measurable_productModelPaths_apply :
    Measurable fun x : Ω₁ ↦ (⟨fun t ↦ B t x, hBc x⟩ : C(ℝ≥0, ℝ)) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact hBm

include hBm in
/-- **Witness** of `IsStrongModel`: given one Brownian motion `B` with continuous paths on some
`(Ω₁, P₁)`, the space `ℝ × (α → Ω₁)` with `Leb|_{[0,1]} ⊗ P₁^{⊗α}`, the uniform variable
`U = ω.1` and the independent copies `Y_k = B(·)(ω_k)` is a strong model. -/
theorem isStrongModel_of_brownian (hB : IsPreBrownianReal B P₁) :
    IsStrongModel α (productModelMeasure P₁) Prod.fst (productModelPaths B hBc) := by
  have hg := measurable_productModelPaths_apply B hBm hBc
  have hsnd : (productModelMeasure (α := α) P₁).map Prod.snd = Measure.pi fun _ : α ↦ P₁ := by
    simp [productModelMeasure, Measure.map_snd_prod]
  have hk : ∀ k : α, HasLaw (fun ω : ℝ × (α → Ω₁) ↦ ω.2 k) P₁ (productModelMeasure P₁) := by
    intro k
    refine ⟨(measurable_pi_apply k).comp measurable_snd |>.aemeasurable, ?_⟩
    have := Measure.map_map (μ := productModelMeasure (α := α) P₁) (measurable_pi_apply k)
      measurable_snd
    rw [Function.comp_def] at this
    rw [← this, hsnd, (measurePreserving_eval (fun _ : α ↦ P₁) k).map_eq]
  refine ⟨inferInstance, measurable_fst, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.of_eval fun k ↦ hg.comp ((measurable_pi_apply k).comp measurable_snd)
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    simp [productModelMeasure, Measure.map_fst_prod, ProbabilityTheory.cond]
  · intro k
    refine ⟨fun J ↦ ?_⟩
    exact (hB.hasLaw J).comp (hk k)
  · have hpi := iIndepFun_pi (μ := fun _ : α ↦ P₁)
      (X := fun _ x ↦ (⟨fun t ↦ B t x, hBc x⟩ : C(ℝ≥0, ℝ))) fun _ ↦ hg.aemeasurable
    have hm : ∀ k : α, Measurable fun ω : ℝ × (α → Ω₁) ↦ productModelPaths B hBc ω k :=
      fun k ↦ hg.comp ((measurable_pi_apply k).comp measurable_snd)
    rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hm k).aemeasurable]
    replace hpi := (iIndepFun_iff_map_fun_eq_pi_map
      (f := fun i (ω : α → Ω₁) ↦ (⟨fun t ↦ B t (ω i), hBc _⟩ : C(ℝ≥0, ℝ)))
      fun k ↦ (hg.comp (measurable_pi_apply k)).aemeasurable).1 hpi
    have h1 : (productModelMeasure (α := α) P₁).map
        (fun ω k ↦ productModelPaths B hBc ω k) =
        (Measure.pi fun _ : α ↦ P₁).map fun x k ↦ (⟨fun t ↦ B t (x k), hBc _⟩ : C(ℝ≥0, ℝ)) := by
      have hmeas : Measurable fun x : α → Ω₁ ↦
          fun k ↦ (⟨fun t ↦ B t (x k), hBc _⟩ : C(ℝ≥0, ℝ)) :=
        Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k)
      rw [← hsnd, Measure.map_map hmeas measurable_snd]
      rfl
    have h2 : ∀ k, (productModelMeasure (α := α) P₁).map (productModelPaths B hBc · k) =
        (Measure.pi fun _ : α ↦ P₁).map fun x ↦ (⟨fun t ↦ B t (x k), hBc _⟩ : C(ℝ≥0, ℝ)) := by
      intro k
      have hmeas : Measurable fun x : α → Ω₁ ↦ (⟨fun t ↦ B t (x k), hBc _⟩ : C(ℝ≥0, ℝ)) :=
        hg.comp (measurable_pi_apply k)
      rw [← hsnd, Measure.map_map hmeas measurable_snd]
      rfl
    rw [h1, hpi]
    simp_rw [h2]
  · have := isProbabilityMeasure_volume_Icc
    have := indepFun_prod (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (ν := Measure.pi fun _ : α ↦ P₁) (X := id)
      (Y := fun x k ↦ (⟨fun t ↦ B t (x k), hBc _⟩ : C(ℝ≥0, ℝ))) measurable_id
      (Measurable.of_eval fun k ↦ hg.comp (measurable_pi_apply k))
    exact this

end Model

section CellPaths

/-- **Known case**: restarting at `0` shifts the path to start at `0`. -/
lemma restartPath_zero (y : C(ℝ≥0, ℝ)) (s : ℝ≥0) :
    restartPath 0 y s = y s - y 0 := by
  simp [restartPath]

/-- **Known case**: the cell path starts at `0`. -/
lemma TimeGrid.cellPath_zero {β : Type*} (g : TimeGrid) (i : Fin g.m) (x : C(I, β → ℝ)) :
    g.cellPath i x 0 = 0 := by
  simp [TimeGrid.cellPath]

/-- **Known case**: at `s = 1`, the cell path gives the increment `x(t_{i+1}) - x(t_i)`. -/
lemma TimeGrid.cellPath_one {β : Type*} (g : TimeGrid) (i : Fin g.m) (x : C(I, β → ℝ)) :
    g.cellPath i x 1 = x (g.t i.succ) - x (g.t i.castSucc) := by
  simp [TimeGrid.cellPath]

/-- **Known case**: when `b = 0`, the scaled drift path is identically `0`. -/
lemma scaledDriftPath_zero {β : Type*} (h : β → ℝ) (y : β → C(ℝ≥0, ℝ)) :
    scaledDriftPath h 0 y = 0 := by
  ext s k
  simp [scaledDriftPath]

end CellPaths

end Incognita.StochasticBandits.LimitGame
