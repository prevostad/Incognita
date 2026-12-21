/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferStack
public import TauCeti.Probability.Kernel.Randomization

/-! # P001, `prop:lowtilt`, Step 1: an embedded stack of rewards drawn given their score

Step 1 of the proof of the frozen statement `Incognita.Statements.P001.transfer_perturbation`
[INC-P001, Proposition `prop:lowtilt`]: on a strong model `(P, U, Y)`, the standardized score
`ḡ(X)` is embedded in the Brownian path of each arm as in Step 1 of the proof of `thm:lowEF`
(`exists_embedded_stack`), and the reward itself is drawn from its conditional law given the
score, `Z_{j,k} = z(ḡ-increment, U'_{j,k})`, with auxiliary uniforms `U'_{j,k}` read from `U`.

## Main statements

* `exists_isStrongModel_split`: a Borel split of `U` into a new uniform `U₁` (a strong model
  again) and an independent variable of any law on a standard Borel space.
* `exists_embedded_stack_score`: the seeds and the first `T` rows of the reward array have the
  law `U^{⊗ℕ} ⊗ ⨂_k ν₀^{⊗T}`, and `ḡ(Z_{j,k})` is the `j`-th increment of the embedded score
  walk of arm `k`, almost surely; with the `L²` bounds of Steps 5 and 6 at the marks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

variable {α : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **A split of the uniform variable of a strong model.** For a probability `M` on a standard
Borel space, there are Borel maps `s₁`, `s₂` such that `(P, s₁(U), Y)` is again a strong model and
`s₂(U)` has the law `M` and is independent of `(s₁(U), Y)`. -/
lemma exists_isStrongModel_split (hM : IsStrongModel α P U Y) {β : Type*} [MeasurableSpace β]
    [StandardBorelSpace β] (M : Measure β) [IsProbabilityMeasure M] :
    ∃ (s₁ : ℝ → ℝ) (s₂ : ℝ → β), Measurable s₁ ∧ Measurable s₂ ∧
      IsStrongModel α P (fun ω ↦ s₁ (U ω)) Y ∧ P.map (fun ω ↦ s₂ (U ω)) = M ∧
      IndepFun (fun ω ↦ (s₁ (U ω), Y ω)) (fun ω ↦ s₂ (U ω)) P := by
  have := hM.isProbabilityMeasure
  have : Nonempty β := nonempty_of_isProbabilityMeasure M
  set M' : Measure (I × β) := (volume : Measure I).prod M with hM'
  obtain ⟨f, hf, hfM⟩ := M'.exists_measurable_map_eq
  set V : ℝ → I × β := fun u ↦ f (Set.projIcc 0 1 zero_le_one u) with hV
  have hVm : Measurable V := hf.comp continuous_projIcc.measurable
  have hpU : Measurable fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) :=
    continuous_projIcc.measurable.comp hM.measurable_U
  have hVU : P.map (fun ω ↦ V (U ω)) = M' := by
    rw [show (fun ω ↦ V (U ω)) = f ∘ fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) from rfl,
      ← Measure.map_map hf hpU, map_projIcc_U hM, hfM]
  have hVUm : Measurable fun ω ↦ V (U ω) := hVm.comp hM.measurable_U
  set Wl := P.map Y with hWl
  have hpair : P.map (fun ω ↦ (V (U ω), Y ω)) = M'.prod Wl := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVUm.aemeasurable
      hM.measurable_Y.aemeasurable).1 (hM.indep.comp hVm measurable_id), hVU]
  -- `((a, b), y) ↦ ((a, y), b)` is measure preserving
  have h1 := measurePreserving_prodAssoc (volume : Measure I) M Wl
  have h2 := (MeasurePreserving.id (volume : Measure I)).prod
    (Measure.measurePreserving_swap (μ := M) (ν := Wl))
  have h3 := (measurePreserving_prodAssoc (volume : Measure I) Wl M).symm
  have hR := h3.comp (h2.comp h1)
  have hpm : Measurable fun ω ↦ (V (U ω), Y ω) := hVUm.prodMk hM.measurable_Y
  have hjoint : P.map (fun ω ↦ (((V (U ω)).1, Y ω), (V (U ω)).2)) =
      ((volume : Measure I).prod Wl).prod M := by
    rw [← hR.map_eq, ← hpair, Measure.map_map hR.measurable hpm]
    rfl
  have hjm : Measurable fun ω ↦ (((V (U ω)).1, Y ω), (V (U ω)).2) :=
    ((measurable_fst.comp hVUm).prodMk hM.measurable_Y).prodMk (measurable_snd.comp hVUm)
  have hfst : P.map (fun ω ↦ ((V (U ω)).1, Y ω)) = (volume : Measure I).prod Wl := by
    rw [show (fun ω ↦ ((V (U ω)).1, Y ω)) =
        Prod.fst ∘ fun ω ↦ (((V (U ω)).1, Y ω), (V (U ω)).2) from rfl,
      ← Measure.map_map measurable_fst hjm, hjoint, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hsnd : P.map (fun ω ↦ (V (U ω)).2) = M := by
    rw [show (fun ω ↦ (V (U ω)).2) =
        Prod.snd ∘ fun ω ↦ (((V (U ω)).1, Y ω), (V (U ω)).2) from rfl,
      ← Measure.map_map measurable_snd hjm, hjoint, Measure.map_snd_prod, measure_univ,
      one_smul]
  have hfst1 : P.map (fun ω ↦ (V (U ω)).1) = (volume : Measure I) := by
    rw [show (fun ω ↦ (V (U ω)).1) = Prod.fst ∘ fun ω ↦ V (U ω) from rfl,
      ← Measure.map_map measurable_fst hVUm, hVU, hM', Measure.map_fst_prod, measure_univ,
      one_smul]
  -- the new strong model
  have hU₁m : Measurable fun ω ↦ ((V (U ω)).1 : ℝ) :=
    measurable_subtypeVal.comp (measurable_fst.comp hVUm)
  have hind : IndepFun (fun ω ↦ (((V (U ω)).1 : ℝ), Y ω)) (fun ω ↦ (V (U ω)).2) P := by
    have h : IndepFun (fun ω ↦ ((V (U ω)).1, Y ω)) (fun ω ↦ (V (U ω)).2) P :=
      (indepFun_iff_map_prod_eq_prod_map_map
        ((measurable_fst.comp hVUm).prodMk hM.measurable_Y).aemeasurable
        (measurable_snd.comp hVUm).aemeasurable).2 (by
          change P.map (fun ω ↦ (((V (U ω)).1, Y ω), (V (U ω)).2)) =
            (P.map fun ω ↦ ((V (U ω)).1, Y ω)).prod (P.map fun ω ↦ (V (U ω)).2)
          rw [hjoint, hfst, hsnd])
    exact h.comp (measurable_subtypeVal.prodMap measurable_id) measurable_id
  refine ⟨fun u ↦ ((V u).1 : ℝ), fun u ↦ (V u).2, measurable_subtypeVal.comp
    (measurable_fst.comp hVm), measurable_snd.comp hVm, ?_, hsnd, hind⟩
  refine ⟨hM.isProbabilityMeasure, hU₁m, hM.measurable_Y, ⟨hU₁m.aemeasurable, ?_⟩,
    hM.brownian, hM.iIndep, ?_⟩
  · have hlaw : P.map (fun ω ↦ ((V (U ω)).1 : ℝ)) = (volume : Measure I).map Subtype.val := by
      have hV1 : Measurable fun ω ↦ (V (U ω)).1 := measurable_fst.comp hVUm
      rw [← hfst1, Measure.map_map measurable_subtypeVal hV1]
      rfl
    rw [hlaw, unitInterval.measurePreserving_subtypeVal.map_eq, ProbabilityTheory.cond,
      Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  · exact hM.indep.comp (measurable_subtypeVal.comp (measurable_fst.comp hVm)) measurable_id

/-- The filtration of an arm for a Borel function `s(U)` of `U` is smaller than the one for `U`. -/
lemma armFiltration_comp_le (hU : Measurable U) (hY : Measurable Y) {s : ℝ → ℝ}
    (hs : Measurable s) (k : α) (t : ℝ≥0) :
    armFiltration (fun ω ↦ s (U ω)) Y (hs.comp hU) hY k t ≤ armFiltration U Y hU hY k t := by
  refine iSup₂_mono fun v _ ↦ ?_
  beta_reduce
  rw [show (fun ω ↦ (s (U ω), Y ω k v)) = Prod.map s id ∘ fun ω ↦ (U ω, Y ω k v) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (hs.prodMap measurable_id).comap_le

/-- The filtration of an arm is generated by `(U, Y)`. -/
lemma armFiltration_le_comap (hU : Measurable U) (hY : Measurable Y) (k : α) (t : ℝ≥0) :
    armFiltration U Y hU hY k t ≤
      MeasurableSpace.comap (fun ω ↦ (U ω, Y ω)) inferInstance := by
  refine iSup₂_le fun v _ ↦ ?_
  beta_reduce
  rw [show (fun ω ↦ (U ω, Y ω k v)) =
      (fun p : ℝ × (α → C(ℝ≥0, ℝ)) ↦ (p.1, p.2 k v)) ∘ fun ω ↦ (U ω, Y ω) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_fst.prodMk
    ((continuous_eval_const v).measurable.comp
      ((measurable_pi_apply k).comp measurable_snd))).comap_le

/-- A coding `(y, u) ↦ (y, f(y, u))` of the joint law of `(ḡ(X), X)`, `X ∼ ν₀`, from the law of
`ḡ(X)` and an independent uniform, read on a stack of pairs: if `y` has the law
`⨂_k ⨂_{j < T} ḡ_*ν₀` and `a` has the law `⨂_k ⨂_{j < T} Unif[0, 1]`, independent, then
`(y_{k,j}, f(y_{k,j}, a_{k,j}))_{k,j}` has the law `⨂_k ⨂_{j < T} (ḡ, id)_*ν₀`. -/
lemma measurePreserving_stack_code [Fintype α] (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀]
    {gb : ℝ → ℝ} {f : ℝ → I → ℝ} (hf : Measurable (Function.uncurry f))
    (hfmap : ((ν₀.map gb).prod (volume : Measure I)).map (fun p ↦ (p.1, f p.1 p.2)) =
      ν₀.map fun x ↦ (gb x, x)) (T : ℕ) {β : Type*} [MeasurableSpace β] (A : Measure β)
    [SigmaFinite A] :
    MeasurePreserving (fun x : (β × (α → Fin T → ℝ)) × (α → Fin T → I) ↦
        (x.1.1, fun k j ↦ (x.1.2 k j, f (x.1.2 k j) (x.2 k j))))
      ((A.prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀.map gb)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ (volume : Measure I)))
      (A.prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦
        ν₀.map fun x ↦ (gb x, x))) := by
  set N := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀.map gb
  set Mx := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ (volume : Measure I)
  have hcode : MeasurePreserving (fun p : ℝ × I ↦ (p.1, f p.1 p.2))
      ((ν₀.map gb).prod (volume : Measure I)) (ν₀.map fun x ↦ (gb x, x)) :=
    ⟨measurable_fst.prodMk hf, hfmap⟩
  have hrow : MeasurePreserving
      (fun q : (Fin T → ℝ) × (Fin T → I) ↦ fun j ↦ (q.1 j, f (q.1 j) (q.2 j)))
      ((Measure.pi fun _ : Fin T ↦ ν₀.map gb).prod
        (Measure.pi fun _ : Fin T ↦ (volume : Measure I)))
      (Measure.pi fun _ : Fin T ↦ ν₀.map fun x ↦ (gb x, x)) :=
    (measurePreserving_pi _ _ fun _ ↦ hcode).comp
      ((measurePreserving_arrowProdEquivProdArrow ℝ I (Fin T) (fun _ ↦ ν₀.map gb)
        (fun _ ↦ (volume : Measure I))).symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ I (Fin T)))
  have hpair : MeasurePreserving
      (fun q : (α → Fin T → ℝ) × (α → Fin T → I) ↦ fun k j ↦ (q.1 k j, f (q.1 k j) (q.2 k j)))
      (N.prod Mx) (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀.map fun x ↦ (gb x, x)) :=
    (measurePreserving_pi _ _ fun _ ↦ hrow).comp
      ((measurePreserving_arrowProdEquivProdArrow (Fin T → ℝ) (Fin T → I) α
        (fun _ ↦ Measure.pi fun _ : Fin T ↦ ν₀.map gb)
        (fun _ ↦ Measure.pi fun _ : Fin T ↦ (volume : Measure I))).symm
        (MeasurableEquiv.arrowProdEquivProdArrow (Fin T → ℝ) (Fin T → I) α))
  exact ((MeasurePreserving.id A).prod hpair).comp (measurePreserving_prodAssoc A N Mx)

/-- **Step 1 of the proof of [INC-P001, Proposition `prop:lowtilt`]: an embedded stack of rewards
drawn given their score.** On a strong model `(P, U, Y)` with `K = |α|` arms, let `ν₀` be a
probability and `ḡ` a Borel map such that `ḡ_*ν₀` has mean `0`, variance `1` and
`m₄ = ∫ y⁴ d(ḡ_*ν₀) < ∞`, `v̄ = (5/3 + 2√(2/3)) m₄`, and `T ≥ 1`. There are seeds `u₀(U)`, marks
`0 = ϱ^k_0 ≤ ϱ^k_1 ≤ ⋯` (stopping times of the filtrations `𝒢^k` of the arms, finite almost
surely), a Borel reward map `z` and auxiliary uniforms `U'_{k,j} = u'_{k,j}(U)` such that, for the
simulated reward array `Z` of Definition `def:lowsim` with the reward map `z`:

* the seeds and the first `T` rows of `Z` have the law `U^{⊗ℕ} ⊗ ⨂_k ν₀^{⊗T}` (`(eq:low-law)`
  with `ν₀` in place of `ν_{θ₀}`);
* almost surely, `ḡ(Z_{j,k}) = √T (Y_k(ϱ^k_{j+1}) - Y_k(ϱ^k_j))` for `j < T`: the score of each
  reward is the increment of the embedded walk;
* the `L²` bounds of Steps 5 and 6 at the marks, as in `exists_embedded_stack`.

The reward map is the paper's `z(y, u)`, a coding of the conditional law of `X` given `ḡ(X)` by a
uniform (Tau Ceti's `exists_measurable_map_map_prod_volume_eq_map_prodMk`); the uniforms `U'` and
the uniform `U₁` used by the embedding are a Borel split of `U` (`exists_isStrongModel_split`). -/
theorem exists_embedded_stack_score [Fintype α] (hM : IsStrongModel α P U Y)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] {gb : ℝ → ℝ} (hgb : Measurable gb)
    (h1 : ∫ y, y ∂(ν₀.map gb) = 0) (h2 : ∫ y, y ^ 2 ∂(ν₀.map gb) = 1)
    (h4 : Integrable (fun y ↦ y ^ 4) (ν₀.map gb)) (vbar : ℝ)
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * ∫ y, y ^ 4 ∂(ν₀.map gb))
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (u₀ : ℝ → ℕ → I) (ϱ : α → ℕ → Ω → WithTop ℝ≥0) (z : ℝ × ℝ → ℝ)
      (u' : α → ℕ → ℝ → ℝ), Measurable u₀ ∧ Measurable z ∧ (∀ k j, Measurable (u' k j)) ∧
      (∀ k ω, ϱ k 0 ω = 0) ∧ (∀ k j ω, ϱ k j ω ≤ ϱ k (j + 1) ω) ∧
      (∀ k j, IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j)) ∧
      (∀ k j, ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤) ∧
      P.map (fun ω ↦ (u₀ (U ω), fun k (j : Fin T) ↦ simReward T U Y ϱ z u' ω j k)) =
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
          (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀) ∧
      (∀ᵐ ω ∂P, ∀ k (j : Fin T), gb (simReward T U Y ϱ z u' ω j k) =
        Real.sqrt T * (Y ω k (WithTop.untopD 0 (ϱ k (j + 1) ω)) -
          Y ω k (WithTop.untopD 0 (ϱ k j ω)))) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal
          ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * vbar / T)) ∧
      ∀ k, ∫⁻ ω, ENNReal.ofReal ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P ≤
        ENNReal.ofReal (Real.sqrt (vbar / T)) := by
  have := hM.isProbabilityMeasure
  obtain ⟨f, hf, hfmap⟩ := TauCeti.Probability.exists_measurable_map_map_prod_volume_eq_map_prodMk
    (μ := ν₀) gb id hgb.aemeasurable aemeasurable_id
  set A : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume with hA
  set Mx := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ (volume : Measure I) with hMx
  obtain ⟨s₁, s₂, hs₁, hs₂, hM₁, hlaw₂, hind⟩ := exists_isStrongModel_split hM Mx
  obtain ⟨u₁, ϱ, hu₁, hϱ0, hmono, hst, hfin, hlaw, hb5, hb6⟩ :=
    exists_embedded_stack hM₁ (ν₀.map gb) h1 h2 h4 vbar hvbar T hT (z₀ := id) measurable_id
  rw [Measure.map_id] at hlaw
  set z : ℝ × ℝ → ℝ := fun p ↦ f p.1 (Set.projIcc 0 1 zero_le_one p.2) with hz
  have hzm : Measurable z := hf.comp (measurable_fst.prodMk
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
      measurable_snd))
  set u' : α → ℕ → ℝ → ℝ := fun k j x ↦ if h : j < T then ((s₂ x k ⟨j, h⟩ : I) : ℝ) else 0
    with hu'
  have hu'm : ∀ k j, Measurable (u' k j) := fun k j ↦ by
    simp only [hu']
    split_ifs
    · exact measurable_subtypeVal.comp ((measurable_pi_apply _).comp
        ((measurable_pi_apply k).comp hs₂))
    · exact measurable_const
  -- the stack of the embedding is a function of `(U₁, Y)`, independent of the uniforms `U'`
  set G : Ω → ℝ × (α → C(ℝ≥0, ℝ)) := fun ω ↦ (s₁ (U ω), Y ω) with hG
  have hU₁ : Measurable[MeasurableSpace.comap G inferInstance] fun ω ↦ s₁ (U ω) :=
    measurable_fst.comp (comap_measurable G)
  have hY₁ : Measurable[MeasurableSpace.comap G inferInstance] Y :=
    measurable_snd.comp (comap_measurable G)
  have hϱ₁ : ∀ k j, Measurable[MeasurableSpace.comap G inferInstance] (ϱ k j) := fun k j ↦
    (hst k j).measurable_iSup.mono (iSup_le fun t ↦
      armFiltration_le_comap hM₁.measurable_U hM.measurable_Y k t) le_rfl
  set F : Ω → (ℕ → I) × (α → Fin T → ℝ) := fun ω ↦ (u₁ (s₁ (U ω)), fun k (j : Fin T) ↦
    simReward T (fun ω ↦ s₁ (U ω)) Y ϱ (fun p ↦ id p.1) (fun _ _ _ ↦ 0) ω j k) with hF
  have hFm₁ : Measurable[MeasurableSpace.comap G inferInstance] F := by
    refine (hu₁.comp hU₁).prodMk ((@measurable_pi_iff Ω _ _ (MeasurableSpace.comap G inferInstance)
      _ _).2 fun k ↦ (@measurable_pi_iff Ω _ _ (MeasurableSpace.comap G inferInstance) _ _).2
        fun j ↦ ?_)
    have hYk : ∀ i, Measurable[MeasurableSpace.comap G inferInstance]
        fun ω ↦ Y ω k (WithTop.untopD 0 (ϱ k i ω)) := fun i ↦
      continuous_eval.measurable.comp
        (((measurable_pi_apply k).comp hY₁).prodMk ((hϱ₁ k i).untopD 0))
    unfold simReward
    simp only [id]
    exact Measurable.ite ((hϱ₁ k (j + 1)) (measurableSet_singleton ⊤).compl)
      (((hYk (j + 1)).sub (hYk j)).const_mul _) measurable_const
  obtain ⟨φ, hφ, hFφ⟩ := hFm₁.exists_eq_measurable_comp
  have hGm : Measurable G := (hs₁.comp hM.measurable_U).prodMk hM.measurable_Y
  have hFm : Measurable F := by rw [hFφ]; exact hφ.comp hGm
  have hindF : IndepFun F (fun ω ↦ s₂ (U ω)) P := by
    rw [hFφ]
    exact hind.comp hφ measurable_id
  have hauxm : Measurable fun ω ↦ s₂ (U ω) := hs₂.comp hM.measurable_U
  have hjoint : P.map (fun ω ↦ (F ω, s₂ (U ω))) =
      (A.prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ ν₀.map gb)).prod Mx := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hFm.aemeasurable hauxm.aemeasurable).1 hindF,
      hlaw₂]
    congr 1
  -- the pairs (score, reward)
  have hcode := measurePreserving_stack_code (α := α) ν₀ hf hfmap T A
  set Ψ : Ω → (ℕ → I) × (α → Fin T → ℝ × ℝ) := fun ω ↦ (u₁ (s₁ (U ω)), fun k (j : Fin T) ↦
    (Real.sqrt T * (Y ω k (WithTop.untopD 0 (ϱ k (j + 1) ω)) -
      Y ω k (WithTop.untopD 0 (ϱ k j ω))), simReward T U Y ϱ z u' ω j k)) with hΨ
  have hfin' : ∀ᵐ ω ∂P, ∀ k j, ϱ k j ω ≠ ⊤ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦ hfin k j
  have hΨeq : Ψ =ᵐ[P] (fun x : ((ℕ → I) × (α → Fin T → ℝ)) × (α → Fin T → I) ↦
      (x.1.1, fun k j ↦ (x.1.2 k j, f (x.1.2 k j) (x.2 k j)))) ∘
        fun ω ↦ (F ω, s₂ (U ω)) := by
    filter_upwards [hfin'] with ω hω
    refine Prod.ext rfl (funext fun k ↦ funext fun j ↦ ?_)
    have hne := hω k ((j : ℕ) + 1)
    simp only [hΨ, hF, Function.comp_apply, simReward, ne_eq, hne, not_false_eq_true, ite_true,
      id, hz, hu', j.isLt, dite_true, Set.projIcc_val]
  have hΨlaw : P.map Ψ = A.prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦
      ν₀.map fun x ↦ (gb x, x)) := by
    rw [Measure.map_congr hΨeq, ← Measure.map_map hcode.measurable (hFm.prodMk hauxm), hjoint,
      hcode.map_eq]
  have hΨm : AEMeasurable Ψ P := by
    refine AEMeasurable.congr ?_ hΨeq.symm
    exact hcode.measurable.comp_aemeasurable (hFm.prodMk hauxm).aemeasurable
  -- the reward marginal
  have hgm : Measurable fun x : ℝ ↦ (gb x, x) := hgb.prodMk measurable_id
  have hsnd : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (ν₀.map fun x ↦ (gb x, x)) ν₀ :=
    ⟨measurable_snd, by
      rw [Measure.map_map measurable_snd hgm]
      exact Measure.map_id⟩
  have hR := (MeasurePreserving.id A).prod (measurePreserving_pi _ _ fun _ : α ↦
    measurePreserving_pi _ _ fun _ : Fin T ↦ hsnd)
  refine ⟨fun x ↦ u₁ (s₁ x), ϱ, z, u', hu₁.comp hs₁, hzm, hu'm, hϱ0, hmono, fun k j ↦ ?_,
    hfin, ?_, ?_, hb5, hb6⟩
  · intro t
    exact armFiltration_comp_le hM.measurable_U hM.measurable_Y hs₁ k t _ (hst k j t)
  · rw [show (fun ω ↦ (u₁ (s₁ (U ω)), fun k (j : Fin T) ↦ simReward T U Y ϱ z u' ω j k)) =
        (Prod.map id fun y k j ↦ (y k j).2) ∘ Ψ from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hR.measurable.aemeasurable hΨm, hΨlaw, hR.map_eq]
  · have hpt : ∀ᵐ x ∂(A.prod (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦
        ν₀.map fun x ↦ (gb x, x))), ∀ k (j : Fin T), gb (x.2 k j).2 = (x.2 k j).1 := by
      have hp : ∀ᵐ p ∂(ν₀.map fun x ↦ (gb x, x)), gb p.2 = p.1 := by
        exact (ae_map_iff hgm.aemeasurable
          (measurableSet_eq_fun (hgb.comp measurable_snd) measurable_fst)).2
            (ae_of_all _ fun x ↦ rfl)
      rw [ae_all_iff]
      intro k
      rw [ae_all_iff]
      intro j
      have hmp := ((measurePreserving_eval (fun _ : Fin T ↦ ν₀.map fun x ↦ (gb x, x)) j).comp
        (measurePreserving_eval (fun _ : α ↦ Measure.pi fun _ : Fin T ↦
          ν₀.map fun x ↦ (gb x, x)) k)).comp
        (measurePreserving_snd (μ := A) (ν := Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦
          ν₀.map fun x ↦ (gb x, x)))
      exact hmp.quasiMeasurePreserving.ae hp
    rw [← hΨlaw] at hpt
    exact ae_of_ae_map hΨm hpt

end Incognita.P001
