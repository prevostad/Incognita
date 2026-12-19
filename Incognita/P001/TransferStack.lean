/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BridgeBatched
public import Incognita.P001.DiscreteLikelihood
public import Incognita.P001.SkorokhodIid
public import Incognita.P001.TimeChange
public import Incognita.P001.TransferRegret
public import Incognita.StochasticBandits.LimitGameSim
public import Mathlib.Probability.Independence.InfinitePi

/-! # P001, `thm:lowEF`, Step 1: an embedded stack of rewards

Step 1 of the proof of the frozen statement `Incognita.Statements.P001.transfer_expFamily`
[INC-P001, Theorem `thm:lowEF`]: on a strong model `(P, U, Y)` of the limit game, the rewards of
each arm are read off its own Brownian path by Skorokhod's embedding (`lem:skor`,
`Incognita.P001.skorokhod_embedding`), at marks `ϱ^k_j` that are stopping times of the arm
filtration `𝒢^k`, so that the seeds of the learner and the reward stack have the law
`(eq:low-law)` of the stack model of the instance `(ν̄', …, ν̄')`.

The embedding is done once, on the canonical space `C(ℝ≥0, ℝ) × (ℕ → ℝ)` with Wiener measure
times i.i.d. uniform variables (`exists_canonical_marks`), and then read on each arm through the
variable `e_k = (B_k, V^k)`, where `B_k(u) = √T Y_k(u/T)` is the rescaled path of arm `k` and
`V^k` are uniforms drawn from `U` (`exists_embedded_stack`). The arms then use independent
coordinates, so the stack law is a product. The marks are `ϱ^k_j = ρ_j(e_k)/T`.

## Main statements

* `exists_canonical_marks`: Skorokhod's embedding on the canonical space, the law of the
  increments, and the bounds of `lem:timechange` (`Incognita.P001.timechange_errors`).
* `exists_embedded_stack`: the marks on a strong model, with the law `(eq:low-law)` of the seeds
  and of the first `T` rows of the simulated reward array (`LimitGame.simReward`, with the reward
  map `z(y, u) = z₀(y)`), and the `L²` bounds of Steps 5 and 6 of the proof of `thm:lowEF` at the
  marks.
* `lintegral_stack_eq_arrayMeasure`: by this law, expectations of functions of the seeds and of
  the first `T` rows are those of LML's array model.
* `integral_regret_eq_sum_gap_mul_lintegral_stack`: the regret formula `(eq:low-regret)` (Step 3)
  read on the stack, `R_T(π, ν') = ∑_k Δ_k E_P[L N_k(T)]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Canonical

/-- The setting of `lem:skor` on the canonical space `C(ℝ≥0, ℝ) × (ℕ → ℝ)` with Wiener measure
times i.i.d. uniform variables: the coordinate path is a Brownian motion, the coordinates `V_j`
are i.i.d. uniform on `[0, 1]` and independent of the path. -/
lemma canonical_setting :
    IsPreBrownianReal (fun t (e : C(ℝ≥0, ℝ) × (ℕ → ℝ)) ↦ e.1 t)
      (TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ∧
    (∀ j, pdf.IsUniform (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.2 j) (Set.Icc 0 1)
      (TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1]))) ∧
    iIndepFun (fun j (e : C(ℝ≥0, ℝ) × (ℕ → ℝ)) ↦ e.2 j)
      (TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ∧
    IndepFun (fun (e : C(ℝ≥0, ℝ) × (ℕ → ℝ)) j ↦ e.2 j) (fun e t ↦ e.1 t)
      (TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) := by
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  set Uq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1]
  have hVm : ∀ j, Measurable fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.2 j :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hmap : (TauCeti.wienerMeasure.prod Uq).map Prod.snd = Uq := by simp
  have hVlaw : ∀ j, (TauCeti.wienerMeasure.prod Uq).map (fun e ↦ e.2 j) =
      volume[|Set.Icc (0 : ℝ) 1] := fun j ↦ by
    rw [show (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.2 j) = (fun f ↦ f j) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd, hmap,
      Measure.infinitePi_map_eval]
  refine ⟨⟨fun J ↦ (TauCeti.isPreBrownianReal_eval_wienerMeasure.hasLaw J).comp
    measurePreserving_fst.hasLaw⟩, fun j ↦ ⟨(hVm j).aemeasurable, hVlaw j⟩, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hVm]
    simp_rw [hVlaw]
    exact hmap
  · have hc : Measurable fun (y : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ y t :=
      measurable_pi_iff.2 fun t ↦ (continuous_eval_const t).measurable
    exact (indepFun_prod (μ := TauCeti.wienerMeasure) (ν := Uq)
      (X := fun (y : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ y t) (Y := id) hc measurable_id).symm

/-- **Skorokhod's embedding on the canonical space** (`lem:skor` and `lem:timechange` of
[INC-P001], on `C(ℝ≥0, ℝ) × (ℕ → ℝ)` with Wiener measure times i.i.d. uniform variables): for a
law `ν̄` with mean `0`, variance `1` and a finite fourth moment, there are marks
`0 = ρ_0 ≤ ρ_1 ≤ ⋯`, stopping times of the filtration of the uniforms and of the path, finite
almost surely, such that for every `T` the increments `B(ρ_{j+1}) - B(ρ_j)`, `j < T`, are i.i.d.
of law `ν̄`, and, for `T ≥ 1`, `E[max_{n ≤ T} (ρ_n - n)²] ≤ 4 T v̄` and
`E[(B(ρ_T) - B(T))²] ≤ √(T v̄)`. -/
lemma exists_canonical_marks (nubar : Measure ℝ) [IsProbabilityMeasure nubar]
    (h1 : ∫ y, y ∂nubar = 0) (h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (h4 : Integrable (fun y ↦ y ^ 4) nubar) (vbar : ℝ)
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * ∫ y, y ^ 4 ∂nubar) :
    ∃ ρ : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → WithTop ℝ≥0,
      (∀ e, ρ 0 e = 0) ∧ (∀ j e, ρ j e ≤ ρ (j + 1) e) ∧
      (∀ j (u : ℝ≥0), MeasurableSet[(⨆ i, MeasurableSpace.comap
          (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.2 i) inferInstance) ⊔
          ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap
            (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.1 v) inferInstance] {e | ρ j e ≤ u}) ∧
      (∀ j, Measurable (ρ j)) ∧
      (∀ j, ∀ᵐ e ∂(TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])), ρ j e ≠ ⊤) ∧
      (∀ T : ℕ, (TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).map
          (fun e (j : Fin T) ↦ e.1 (ρ (j + 1) e).untopA - e.1 (ρ j e).untopA) =
        Measure.pi fun _ ↦ nubar) ∧
      ∀ T : ℕ, 1 ≤ T →
        ∫⁻ e, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n e).untopA : ℝ) - n) ^ 2)
          ∂(TauCeti.wienerMeasure.prod
            (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ≤
          ENNReal.ofReal (4 * T * vbar) ∧
        ∫⁻ e, ENNReal.ofReal ((e.1 (ρ T e).untopA - e.1 T) ^ 2)
          ∂(TauCeti.wienerMeasure.prod
            (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ≤
          ENNReal.ofReal (Real.sqrt (T * vbar)) := by
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  set μ := TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])
    with hμ
  obtain ⟨hB, hV, hVi, hVB⟩ := canonical_setting
  set B : ℝ≥0 → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ := fun t e ↦ e.1 t with hBdef
  set V : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ := fun j e ↦ e.2 j with hVdef
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (continuous_eval_const t).measurable.comp
    measurable_fst
  have hBc : ∀ e, Continuous fun t ↦ B t e := fun e ↦ e.1.continuous
  have hVm : ∀ j, Measurable (V j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  let 𝔅 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (C(ℝ≥0, ℝ) × (ℕ → ℝ))) :=
    { seq := fun u ↦ (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance
      mono' := fun u w huw ↦ sup_le_sup_left
        (iSup₂_le fun v hv ↦ le_iSup₂_of_le (f := fun v (_ : v ≤ w) ↦
          MeasurableSpace.comap (B v) inferInstance) v (hv.trans huw) le_rfl) _
      le' := fun u ↦ sup_le (iSup_le fun j ↦ (hVm j).comap_le)
        (iSup₂_le fun v _ ↦ (hBm v).comap_le) }
  have hvbar0 : 0 ≤ vbar := by
    rw [hvbar]
    refine mul_nonneg (by positivity) (integral_nonneg fun y ↦ ?_)
    positivity
  obtain ⟨ρ, hρ0, hmono, hst, hfin, hiid, hid, hlaw, hE1, hE2⟩ :=
    skorokhod_embedding μ nubar h1 h2 h4 _ vbar rfl hvbar B hB hBm hBc V hVm hV hVi hVB 𝔅
      fun u ↦ rfl
  have hρm : ∀ j, Measurable (ρ j) := fun j ↦ (hst j).measurable'
  refine ⟨ρ, hρ0, hmono, fun j u ↦ hst j u, hρm, hfin, fun T ↦ ?_, fun T hT ↦ ?_⟩
  · -- the increments
    set D : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ := fun j e ↦
      stoppedValue B (ρ (j + 1)) e - stoppedValue B (ρ j) e with hD
    have hsv : ∀ j, Measurable (stoppedValue B (ρ j)) := fun j ↦
      continuous_eval.measurable.comp (measurable_fst.prodMk
        (WithTop.measurable_untopA.comp (hρm j)))
    have hDm : ∀ j, Measurable (D j) := fun j ↦ (hsv (j + 1)).sub (hsv j)
    have hDi : iIndepFun D μ := hiid.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
    have hDi' : iIndepFun (fun j : Fin T ↦ D j) μ := hDi.precomp Fin.val_injective
    have hD0 : μ.map (D 0) = nubar := by
      rw [← hlaw.map_eq]
      refine Measure.map_congr ?_
      filter_upwards [hB.eval_zero_ae_eq_zero] with e he
      change B (ρ (0 + 1) e).untopA e - B (ρ 0 e).untopA e = B (ρ 1 e).untopA e
      have h0 : (0 : WithTop ℝ≥0).untopA = 0 := WithTop.untopD_coe _ _
      rw [hρ0, h0, zero_add]
      rw [show B 0 e = 0 from he, sub_zero]
    have hDj : ∀ j, μ.map (D j) = nubar := fun j ↦ by
      rw [← hD0]
      exact ((hid j).comp measurable_snd).map_eq
    change μ.map (fun e (j : Fin T) ↦ D j e) = _
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j : Fin T ↦ (hDm j).aemeasurable).1 hDi']
    simp_rw [hDj]
  · -- the bounds of `lem:timechange`
    obtain ⟨hT1, hT2, hT3⟩ := timechange_errors μ nubar h1 h2 h4 _ vbar rfl hvbar B hB hBm hBc V
      hVm hV hVi hVB 𝔅 (fun u ↦ rfl) ρ hρ0 hmono hst hfin hiid hid hlaw hE1 hE2 _ rfl T hT
    set X : C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ := fun e ↦ ((ρ 1 e).untopA : ℝ) with hX
    have hXm : Measurable X := (WithTop.measurable_untopA.comp (hρm 1)).coe_nnreal_real
    have hv : variance X μ ≤ vbar := by
      refine (variance_le_expectation_sq hXm.aestronglyMeasurable).trans ?_
      rw [integral_eq_lintegral_of_nonneg_ae (f := X ^ 2)
        (.of_forall fun e ↦ sq_nonneg (X e)) (hXm.pow_const 2).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal hvbar0 (le_of_eq_of_le ?_ hE2)
      refine lintegral_congr fun e ↦ ?_
      simp only [hX, Pi.pow_apply]
      rw [ENNReal.ofReal_pow NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
    refine ⟨hT1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · gcongr
    · rw [show (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
          ENNReal.ofReal ((e.1 (ρ T e).untopA - e.1 T) ^ 2)) =
          fun e ↦ ENNReal.ofReal ((stoppedValue B (ρ T) e - B T e) ^ 2) from rfl, hT2]
      refine hT3.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr

end Canonical

section Model

variable {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- The rescaled path `t ↦ (√c)⁻¹ y(c t)` (Brownian scaling, `B_k(u) = √T Y_k(u/T)` for
`c = 1/T`) is a measurable function of the path. -/
lemma measurable_scalePath (c : ℝ≥0) :
    Measurable fun y : C(ℝ≥0, ℝ) ↦
      (⟨fun t ↦ (√(c : ℝ))⁻¹ * y (c * t), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦
    ((continuous_eval_const (c * t)).measurable).const_mul _

/-- **The arm variables of the embedding** on a strong model: a Borel map `φ` splits `U` into
seeds `W_0 ∈ [0, 1]^ℕ` and uniforms `V^k ∈ ℝ^ℕ`, `k ∈ α`, such that the seeds and the variables
`e_k = (B_k, V^k)`, with `B_k(t) = (√c)⁻¹ Y_k(c t)` the rescaled path of arm `k` (`c > 0`), have
the law `U^{⊗ℕ} ⊗ ⨂_k (𝕎 ⊗ U^{⊗ℕ})`: the arms use independent coordinates (`(eq:low-law)`). -/
lemma exists_split_law (hM : IsStrongModel α P U Y) {c : ℝ≥0} (hc : c ≠ 0) :
    ∃ φ : ℝ → (ℕ → I) × (α → ℕ → ℝ), Measurable φ ∧
      P.map (fun ω ↦ ((φ (U ω)).1, fun k ↦
        ((⟨fun t ↦ (√(c : ℝ))⁻¹ * Y ω k (c * t), by fun_prop⟩ : C(ℝ≥0, ℝ)),
          (φ (U ω)).2 k))) =
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
          (Measure.pi fun _ : α ↦ TauCeti.wienerMeasure.prod
            (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) := by
  have := hM.isProbabilityMeasure
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  set A : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume with hA
  set Uq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1] with hUq
  set W := TauCeti.wienerMeasure with hW
  set M : Measure ((ℕ → I) × (α → ℕ → ℝ)) := A.prod (Measure.pi fun _ : α ↦ Uq) with hMdef
  obtain ⟨f, hf, hfM⟩ := M.exists_measurable_map_eq
  set φ : ℝ → (ℕ → I) × (α → ℕ → ℝ) := fun u ↦ f (Set.projIcc 0 1 zero_le_one u) with hφ
  have hφm : Measurable φ := hf.comp continuous_projIcc.measurable
  have hpU : Measurable fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) :=
    continuous_projIcc.measurable.comp hM.measurable_U
  have hφU : P.map (φ ∘ U) = M := by
    rw [show φ ∘ U = f ∘ fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) from rfl,
      ← Measure.map_map hf hpU, map_projIcc_U hM, hfM]
  have hpair : P.map (fun ω ↦ (φ (U ω), Y ω)) = M.prod (Measure.pi fun _ : α ↦ W) := by
    change P.map (fun ω ↦ ((φ ∘ U) ω, Y ω)) = _
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hφm.comp hM.measurable_U).aemeasurable
      hM.measurable_Y.aemeasurable).1 (hM.indep.comp hφm measurable_id), hφU,
      map_Y_eq_pi_wienerMeasure hM]
  set sc : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun y ↦
    ⟨fun t ↦ (√(c : ℝ))⁻¹ * y (c * t), by fun_prop⟩ with hsc
  have hscW : MeasurePreserving sc W W :=
    ⟨measurable_scalePath c, TauCeti.map_scale_wienerMeasure hc⟩
  -- the rearrangement `((w, v), y) ↦ (w, k ↦ (sc (y k), v k))` is measure preserving
  have h1 := measurePreserving_prodAssoc A (Measure.pi fun _ : α ↦ Uq) (Measure.pi fun _ : α ↦ W)
  have h2 := (MeasurePreserving.id A).prod
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : α ↦ Uq)
      (ν := Measure.pi fun _ : α ↦ W))
  have h3 := (MeasurePreserving.id A).prod
    ((measurePreserving_pi (fun _ : α ↦ W) (fun _ : α ↦ W) fun _ ↦ hscW).prod
      (MeasurePreserving.id (Measure.pi fun _ : α ↦ Uq)))
  have h4 := (MeasurePreserving.id A).prod
    ((measurePreserving_arrowProdEquivProdArrow C(ℝ≥0, ℝ) (ℕ → ℝ) α (fun _ ↦ W)
      (fun _ ↦ Uq)).symm (MeasurableEquiv.arrowProdEquivProdArrow C(ℝ≥0, ℝ) (ℕ → ℝ) α))
  have hR := h4.comp (h3.comp (h2.comp h1))
  refine ⟨φ, hφm, ?_⟩
  have hpm : Measurable fun ω ↦ (φ (U ω), Y ω) :=
    (hφm.comp hM.measurable_U).prodMk hM.measurable_Y
  rw [← hR.map_eq, ← hpair, Measure.map_map hR.measurable hpm]
  rfl

/-- A mark `ρ` of the canonical space, rescaled in time by `c > 0`: `ρ ↦ c ρ` on `[0, ∞]`. -/
lemma map_mul_le_coe_iff {c : ℝ≥0} (hc : c ≠ 0) (x : WithTop ℝ≥0) (u : ℝ≥0) :
    x.map (fun r ↦ c * r) ≤ (u : WithTop ℝ≥0) ↔ x ≤ ((c⁻¹ * u : ℝ≥0) : WithTop ℝ≥0) := by
  cases x with
  | top =>
    refine iff_of_false (fun h ↦ ?_) fun h ↦ ?_
    · exact WithTop.coe_ne_top (top_le_iff.1 (h : (⊤ : WithTop ℝ≥0) ≤ u))
    · exact WithTop.coe_ne_top (top_le_iff.1 h)
  | coe r =>
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    exact (le_inv_mul_iff₀ (pos_iff_ne_zero.2 hc)).symm

omit [Fintype α] in
/-- **The marks read on an arm are stopping times of its filtration**: if `ρ` is a stopping time
of the filtration of the uniforms and of the path on the canonical space, and the uniforms `V(U)`
are a Borel function of `U`, then `ω ↦ c ρ(B_k(ω), V(U ω))`, with `B_k(t) = (√c)⁻¹ Y_k(c t)`, is a
stopping time of `𝒢^k = σ(U) ∨ σ(Y_k(v) : v ≤ ·)` (`LimitGame.armFiltration`). -/
lemma isStoppingTime_armMark (hM : IsStrongModel α P U Y) {c : ℝ≥0} (hc : c ≠ 0)
    {V : ℝ → ℕ → ℝ} (hV : Measurable V) (k : α) {ρ : C(ℝ≥0, ℝ) × (ℕ → ℝ) → WithTop ℝ≥0}
    (hρ : ∀ u : ℝ≥0, MeasurableSet[(⨆ i, MeasurableSpace.comap
          (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.2 i) inferInstance) ⊔
          ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap
            (fun e : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ e.1 v) inferInstance] {e | ρ e ≤ u}) :
    IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k)
      fun ω ↦ (ρ ((⟨fun t ↦ (√(c : ℝ))⁻¹ * Y ω k (c * t), by fun_prop⟩ : C(ℝ≥0, ℝ)),
        V (U ω))).map fun r ↦ c * r := by
  intro u
  set e : Ω → C(ℝ≥0, ℝ) × (ℕ → ℝ) := fun ω ↦
    ((⟨fun t ↦ (√(c : ℝ))⁻¹ * Y ω k (c * t), by fun_prop⟩ : C(ℝ≥0, ℝ)), V (U ω)) with he
  have hset : {ω | (ρ (e ω)).map (fun r ↦ c * r) ≤ (u : WithTop ℝ≥0)} =
      e ⁻¹' {x | ρ x ≤ ((c⁻¹ * u : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    exact map_mul_le_coe_iff hc _ u
  change MeasurableSet[armFiltration U Y hM.measurable_U hM.measurable_Y k u]
    {ω | (ρ (e ω)).map (fun r ↦ c * r) ≤ (u : WithTop ℝ≥0)}
  rw [hset]
  refine (?_ : MeasurableSpace.comap e _ ≤ _) _ ⟨_, hρ (c⁻¹ * u), rfl⟩
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rw [armFiltration_eq]
  refine sup_le (iSup_le fun i ↦ le_sup_of_le_left ?_) (iSup₂_le fun v hv ↦ le_sup_of_le_right ?_)
  · exact Measurable.comap_le (((measurable_pi_apply i).comp hV).comp (comap_measurable U))
  · have hcv : c * v ≤ u := by
      rwa [← le_inv_mul_iff₀ (pos_iff_ne_zero.2 hc)]
    refine le_iSup₂_of_le (f := fun v (_ : v ≤ u) ↦
      MeasurableSpace.comap (fun ω ↦ Y ω k v) inferInstance) (c * v) hcv ?_
    exact Measurable.comap_le ((comap_measurable _).const_mul _)

/-- Rescaling the marks in time keeps their order. -/
lemma map_mul_le_map_mul (c : ℝ≥0) {x y : WithTop ℝ≥0} (h : x ≤ y) :
    x.map (fun r ↦ c * r) ≤ y.map fun r ↦ c * r := by
  cases y with
  | top => exact le_top
  | coe b =>
    cases x with
    | top => exact absurd (top_le_iff.1 h) WithTop.coe_ne_top
    | coe a => exact WithTop.coe_le_coe.2 (mul_le_mul_right (WithTop.coe_le_coe.1 h) c)

/-- **Step 1 of the proof of [INC-P001, Theorem `thm:lowEF`]: an embedded stack of rewards.** On
a strong model `(P, U, Y)` with `K = |α|` arms, for a law `ν̄` with mean `0`, variance `1` and
`m₄ = ∫ y⁴ dν̄ < ∞`, `v̄ = (5/3 + 2√(2/3)) m₄`, an integer `T ≥ 1` and a Borel map `z₀`, there are
seeds `u₀(U) ∈ [0, 1]^ℕ` and marks `0 = ϱ^k_0 ≤ ϱ^k_1 ≤ ⋯`, stopping times of the filtrations
`𝒢^k` of the arms, finite almost surely, such that:

* the seeds and the first `T` rows of the simulated reward array of Definition `def:lowsim`
  (`LimitGame.simReward`, with the reward map `z(y, u) = z₀(y)`) have the law
  `U^{⊗ℕ} ⊗ ⨂_k (z₀)_*ν̄^{⊗T}`: the law `(eq:low-law)` of the seeds and of the stack of the
  instance `((z₀)_*ν̄, …, (z₀)_*ν̄)` (with `z₀(y) = μ₀ + σ y`, `(z₀)_*ν̄ = ν_{θ₀}`);
* `E[(max_{n ≤ T} |ϱ^k_n - n/T|)²] ≤ 4 v̄ / T` (Step 5, from `lem:timechange`(i): the `L²` norm
  of each of the `K` terms of the paper's `D_T` is at most `2 √(v̄/T)`);
* `E[(Y_k(ϱ^k_T) - Y_k(1))²] ≤ √(v̄/T)` (Step 6, from `lem:timechange`(ii)).

In the paper's notation, `ρ^k_j = T ϱ^k_j` are the marks of Skorokhod's embedding for the Brownian
motion `B_k(u) = √T Y_k(u/T)`. -/
theorem exists_embedded_stack (hM : IsStrongModel α P U Y)
    (nubar : Measure ℝ) [IsProbabilityMeasure nubar]
    (h1 : ∫ y, y ∂nubar = 0) (h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (h4 : Integrable (fun y ↦ y ^ 4) nubar) (vbar : ℝ)
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * ∫ y, y ^ 4 ∂nubar)
    (T : ℕ) (hT : 1 ≤ T) {z₀ : ℝ → ℝ} (hz₀ : Measurable z₀) :
    ∃ (u₀ : ℝ → ℕ → I) (ϱ : α → ℕ → Ω → WithTop ℝ≥0), Measurable u₀ ∧
      (∀ k ω, ϱ k 0 ω = 0) ∧ (∀ k j ω, ϱ k j ω ≤ ϱ k (j + 1) ω) ∧
      (∀ k j, IsStoppingTime (armFiltration U Y hM.measurable_U hM.measurable_Y k) (ϱ k j)) ∧
      (∀ k j, ∀ᵐ ω ∂P, ϱ k j ω ≠ ⊤) ∧
      P.map (fun ω ↦ (u₀ (U ω), fun k (j : Fin T) ↦
          simReward T U Y ϱ (fun p ↦ z₀ p.1) (fun _ _ _ ↦ 0) ω j k)) =
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
          (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin T ↦ nubar.map z₀) ∧
      (∀ k, ∫⁻ ω, ENNReal.ofReal
          ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * vbar / T)) ∧
      ∀ k, ∫⁻ ω, ENNReal.ofReal ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P ≤
        ENNReal.ofReal (Real.sqrt (vbar / T)) := by
  have := hM.isProbabilityMeasure
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hT0 : (T : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  set c : ℝ≥0 := (T : ℝ≥0)⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero hT0
  have hsq : (√(c : ℝ))⁻¹ = √(T : ℝ) := by
    rw [hcdef, NNReal.coe_inv, NNReal.coe_natCast, Real.sqrt_inv, inv_inv]
  have hcT : c * T = 1 := inv_mul_cancel₀ hT0
  obtain ⟨ρ, hρ0, hmono, hst, hρm, hfin, hlaw, hbd⟩ :=
    exists_canonical_marks nubar h1 h2 h4 vbar hvbar
  obtain ⟨φ, hφ, hlawΦ⟩ := exists_split_law hM hc
  set μ := TauCeti.wienerMeasure.prod
    (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1]) with hμ
  set A : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume with hA
  set sc : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun y ↦
    ⟨fun t ↦ (√(c : ℝ))⁻¹ * y (c * t), by fun_prop⟩ with hsc
  set e : α → Ω → C(ℝ≥0, ℝ) × (ℕ → ℝ) := fun k ω ↦ (sc (Y ω k), (φ (U ω)).2 k) with he
  set ϱ : α → ℕ → Ω → WithTop ℝ≥0 := fun k j ω ↦ (ρ j (e k ω)).map fun r ↦ c * r with hϱ
  have hem : ∀ k, Measurable (e k) := fun k ↦
    ((measurable_scalePath c).comp ((measurable_pi_apply k).comp hM.measurable_Y)).prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp (hφ.comp hM.measurable_U)))
  have hΦm : Measurable fun ω ↦ ((φ (U ω)).1, fun k ↦ e k ω) :=
    (measurable_fst.comp (hφ.comp hM.measurable_U)).prodMk (measurable_pi_iff.2 hem)
  have hlawΦ' : P.map (fun ω ↦ ((φ (U ω)).1, fun k ↦ e k ω)) =
      A.prod (Measure.pi fun _ : α ↦ μ) := hlawΦ
  have hek : ∀ k, P.map (e k) = μ := fun k ↦ by
    have : e k = ((fun f : α → C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ f k) ∘ Prod.snd) ∘
        fun ω ↦ ((φ (U ω)).1, fun k ↦ e k ω) := rfl
    rw [this, ← Measure.map_map ((measurable_pi_apply k).comp measurable_snd) hΦm, hlawΦ',
      ← Measure.map_map (measurable_pi_apply k) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval _ k).map_eq
  have hfin' : ∀ᵐ ω ∂P, ∀ k j, ρ j (e k ω) ≠ ⊤ :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun j ↦
      ae_of_ae_map (hem k).aemeasurable (by rw [hek k]; exact hfin j)
  -- the value of a mark, on the event that it is finite
  have hϱv : ∀ k j ω, ρ j (e k ω) ≠ ⊤ →
      (((WithTop.untopD 0 (ϱ k j ω) : ℝ≥0)) : ℝ) = c * ((ρ j (e k ω)).untopA : ℝ) := by
    intro k j ω h
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    simp only [hϱ, ← hr, WithTop.map_coe, WithTop.untopD_coe, NNReal.coe_mul]
  have hsv : ∀ j, Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦ x.1 (ρ j x).untopA := fun j ↦
    continuous_eval.measurable.comp (measurable_fst.prodMk
      (WithTop.measurable_untopA.comp (hρm j)))
  refine ⟨fun u ↦ (φ u).1, ϱ, measurable_fst.comp hφ, fun k ω ↦ ?_, fun k j ω ↦ ?_, fun k j ↦ ?_,
    fun k j ↦ ?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp [hϱ, hρ0]
  · exact map_mul_le_map_mul c (hmono j _)
  · exact isStoppingTime_armMark hM hc ((measurable_pi_apply k).comp
      (measurable_snd.comp hφ)) k (hst j)
  · filter_upwards [hfin'] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hω k j)
    change (ρ j (e k ω)).map _ ≠ ⊤
    rw [← hr, WithTop.map_coe]
    exact WithTop.coe_ne_top
  · -- the law of the seeds and of the rows
    set S : C(ℝ≥0, ℝ) × (ℕ → ℝ) → Fin T → ℝ := fun x j ↦
      z₀ (x.1 (ρ (j + 1) x).untopA - x.1 (ρ j x).untopA) with hS
    have hstk : MeasurePreserving
        (fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (j : Fin T) ↦ x.1 (ρ (j + 1) x).untopA - x.1 (ρ j x).untopA)
        μ (Measure.pi fun _ ↦ nubar) :=
      ⟨measurable_pi_iff.2 fun j ↦ (hsv _).sub (hsv _), hlaw T⟩
    have hSm : MeasurePreserving S μ (Measure.pi fun _ : Fin T ↦ nubar.map z₀) :=
      (measurePreserving_pi (fun _ ↦ nubar) (fun _ ↦ nubar.map z₀)
        fun _ ↦ ⟨hz₀, rfl⟩).comp hstk
    have hG := (MeasurePreserving.id A).prod
      (measurePreserving_pi (fun _ : α ↦ μ) (fun _ ↦ Measure.pi fun _ : Fin T ↦ nubar.map z₀)
        fun _ ↦ hSm)
    have hrow : (fun ω ↦ ((φ (U ω)).1, fun k (j : Fin T) ↦
        simReward T U Y ϱ (fun p ↦ z₀ p.1) (fun _ _ _ ↦ 0) ω j k)) =ᵐ[P]
        (Prod.map id fun f k ↦ S (f k)) ∘ fun ω ↦ ((φ (U ω)).1, fun k ↦ e k ω) := by
      filter_upwards [hfin'] with ω hω
      refine Prod.ext rfl (funext fun k ↦ funext fun j ↦ ?_)
      obtain ⟨r1, hr1⟩ := WithTop.ne_top_iff_exists.1 (hω k (j + 1))
      obtain ⟨r0, hr0⟩ := WithTop.ne_top_iff_exists.1 (hω k j)
      have hϱ1 : ϱ k (j + 1) ω = ((c * r1 : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [hϱ, ← hr1, WithTop.map_coe]
      have hϱ0 : ϱ k j ω = ((c * r0 : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [hϱ, ← hr0, WithTop.map_coe]
      have hS1 : (e k ω).1 (ρ (j + 1) (e k ω)).untopA = (√(c : ℝ))⁻¹ * Y ω k (c * r1) := by
        rw [← hr1]
        rfl
      have hS0 : (e k ω).1 (ρ j (e k ω)).untopA = (√(c : ℝ))⁻¹ * Y ω k (c * r0) := by
        rw [← hr0]
        rfl
      change simReward T U Y ϱ (fun p ↦ z₀ p.1) (fun _ _ _ ↦ 0) ω (j : ℕ) k =
        z₀ ((e k ω).1 (ρ ((j : ℕ) + 1) (e k ω)).untopA - (e k ω).1 (ρ j (e k ω)).untopA)
      rw [hS1, hS0, hsq, ← mul_sub]
      simp only [simReward, hϱ1, hϱ0, ne_eq, WithTop.coe_ne_top, not_false_eq_true, ite_true,
        WithTop.untopD_coe]
    rw [Measure.map_congr hrow, ← Measure.map_map hG.measurable hΦm, hlawΦ', hG.map_eq]
  · -- Step 5: the marks against the round numbers
    have hTr : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hF : Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
        ⨆ n ≤ T, ENNReal.ofReal ((((ρ n x).untopA : ℝ) - n) ^ 2) :=
      Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp
        (((WithTop.measurable_untopA.comp (hρm n)).coe_nnreal_real.sub_const _).pow_const 2)
    have h5 : ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal
        ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2) ∂P ≤
        ENNReal.ofReal (4 * T * vbar) := by
      calc ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal
              ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2) ∂P
          = ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n (e k ω)).untopA : ℝ) - n) ^ 2) ∂P := by
            refine lintegral_congr_ae (hfin'.mono fun ω hω ↦ ?_)
            refine iSup_congr fun n ↦ iSup_congr fun _ ↦ ?_
            rw [hϱv k n ω (hω k n), hcdef, NNReal.coe_inv, NNReal.coe_natCast,
              mul_inv_cancel_left₀ hTr.ne']
        _ = ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n x).untopA : ℝ) - n) ^ 2) ∂μ := by
            rw [← hek k, lintegral_map hF (hem k)]
        _ ≤ _ := (hbd T hT).1
    -- the maximum over the rounds, divided by `T`
    have hpt : ∀ ω, ENNReal.ofReal
        ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ≤
        ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ⨆ n ≤ T, ENNReal.ofReal
          ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2) := by
      intro ω
      obtain ⟨n₀, hn₀⟩ := exists_eq_ciSup_of_finite
        (f := fun n : Fin (T + 1) ↦ |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|)
      rw [← hn₀, sq_abs]
      calc ENNReal.ofReal ((((WithTop.untopD 0 (ϱ k n₀ ω) : ℝ≥0) : ℝ) - (n₀ : ℕ) / T) ^ 2)
          = ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ENNReal.ofReal
            ((T * ((WithTop.untopD 0 (ϱ k n₀ ω) : ℝ≥0) : ℝ) - (n₀ : ℕ)) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1
            field_simp
        _ ≤ _ := by
            gcongr
            exact le_iSup₂_of_le (f := fun n (_ : n ≤ T) ↦ ENNReal.ofReal
              ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2)) (n₀ : ℕ)
              (Nat.lt_succ_iff.1 n₀.isLt) le_rfl
    calc ∫⁻ ω, ENNReal.ofReal
          ((⨆ n : Fin (T + 1), |((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n / T|) ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ⨆ n ≤ T, ENNReal.ofReal
          ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal
          ((T * ((WithTop.untopD 0 (ϱ k n ω) : ℝ≥0) : ℝ) - n) ^ 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ENNReal.ofReal (4 * T * vbar) := by gcongr
      _ = ENNReal.ofReal (4 * vbar / T) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  · -- Step 6: the paths at the last mark against their values at time `1`
    have hF : Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
        ENNReal.ofReal ((x.1 (ρ T x).untopA - x.1 T) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (((hsv T).sub ((continuous_eval_const _).measurable.comp measurable_fst)).pow_const 2)
    have h6 : ∫⁻ ω, ENNReal.ofReal (T * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P ≤
        ENNReal.ofReal (Real.sqrt (T * vbar)) := by
      calc ∫⁻ ω, ENNReal.ofReal (T * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P
          = ∫⁻ ω, ENNReal.ofReal (((e k ω).1 (ρ T (e k ω)).untopA - (e k ω).1 T) ^ 2) ∂P := by
            refine lintegral_congr_ae (hfin'.mono fun ω hω ↦ ?_)
            obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hω k T)
            have hϱT : ϱ k T ω = ((c * r : ℝ≥0) : WithTop ℝ≥0) := by
              simp only [hϱ, ← hr, WithTop.map_coe]
            have hST : (e k ω).1 (ρ T (e k ω)).untopA = (√(c : ℝ))⁻¹ * Y ω k (c * r) := by
              rw [← hr]
              rfl
            have hS1 : (e k ω).1 T = (√(c : ℝ))⁻¹ * Y ω k 1 := by
              rw [← hcT]
              rfl
            beta_reduce
            rw [hST, hS1, hϱT, WithTop.untopD_coe, hsq, ← mul_sub, mul_pow,
              Real.sq_sqrt (Nat.cast_nonneg T)]
        _ = ∫⁻ x, ENNReal.ofReal ((x.1 (ρ T x).untopA - x.1 T) ^ 2) ∂μ := by
            rw [← hek k, lintegral_map hF (hem k)]
        _ ≤ _ := (hbd T hT).2
    have hTr : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    calc ∫⁻ ω, ENNReal.ofReal ((Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P
        = ∫⁻ ω, ENNReal.ofReal (T : ℝ)⁻¹ *
          ENNReal.ofReal (T * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P := by
          refine lintegral_congr fun ω ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hTr.ne']
      _ = ENNReal.ofReal (T : ℝ)⁻¹ * ∫⁻ ω,
          ENNReal.ofReal (T * (Y ω k (WithTop.untopD 0 (ϱ k T ω)) - Y ω k 1) ^ 2) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (T : ℝ)⁻¹ * ENNReal.ofReal (Real.sqrt (T * vbar)) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (vbar / T)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show vbar / T = (T * vbar) / (T : ℝ) ^ 2 by field_simp,
          Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hTr.le, inv_mul_eq_div]

end Model

section Regret

variable {α : Type*} [MeasurableSpace α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Expectations on a reward stack are those of the array model** (`(eq:low-law)`): if, under
`P`, the seeds `u₀(U)` and the first `T` rows of a reward array `Z` have the law
`U^{⊗ℕ} ⊗ ⨂_k ν_k^{⊗T}` of the seeds and of the stack of `ν` (as for the embedded stack of
`exists_embedded_stack`), then every measurable function of the seeds and of the first `T` rows
has the same integral under `P` as under LML's array model of `ν`. -/
lemma lintegral_stack_eq_arrayMeasure [Fintype α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ)
    (U : Ω → ℝ) (u₀ : ℝ → ℕ → I) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun a ↦ Measure.pi fun _ : Fin T ↦ ν a))
    {G : (ℕ → I) × (α → Fin T → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P =
      ∫⁻ ω, G (ω.1, fun a (j : Fin T) ↦ ω.2 j a) ∂Bandits.ArrayModel.arrayMeasure ν := by
  have hR : Measurable (fun ω : Bandits.ArrayModel.ProbSpace α ℝ ↦
      (ω.1, fun a (j : Fin T) ↦ ω.2 j a)) := by fun_prop
  rw [← lintegral_map hG hm, hlaw, ← map_rows_arrayMeasure, lintegral_map hG hR]

/-- **The regret formula `(eq:low-regret)` read on a reward stack** (Step 3 of the proof of
[INC-P001, Theorem `thm:lowEF`], with `(eq:low-law)`): if, under `P`, the seeds `u₀(U)` and the
first `T` rows of a reward array `Z` have the law of the seeds and of the stack of a reference
instance `ν` (`U^{⊗ℕ} ⊗ ⨂_k ν_k^{⊗T}`, as for the embedded stack of `exists_embedded_stack`),
then the expected regret of a learner on an instance `ν'` with `ν'_k ≪ ν_k` is
`∑_k Δ_k E_P[L N_k(T)]`, with `L = ∏_k ∏_{j < T} (dν'_k/dν_k)(Z_{j,k})` and `N_k(T)` the pull
counts of the learner run on the seeds `u₀(U)` and the array `Z` (LML's array model). -/
lemma integral_regret_eq_sum_gap_mul_lintegral_stack [Fintype α] [DecidableEq α] [Nonempty α]
    [StandardBorelSpace α] [MeasurableSingletonClass α] (alg : Learning.Algorithm Unit α ℝ)
    (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν] (hac : ∀ a, ν' a ≪ ν a) (T : ℕ)
    (U : Ω → ℝ) (u₀ : ℝ → ℕ → I) (Z : Ω → ℕ → α → ℝ)
    (hm : Measurable fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a))
    (hlaw : P.map (fun ω ↦ (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun a ↦ Measure.pi fun _ : Fin T ↦ ν a)) :
    ∫ ω, Bandits.regret ν' Learning.IT.action T ω
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν')) =
      ∑ k, Bandits.gap ν' k * (∫⁻ ω, (∏ a, ∏ j : Fin T, (ν' a).rnDeriv (ν a) (Z ω j a)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T (u₀ (U ω), Z ω) : ℝ≥0∞)
          ∂P).toReal := by
  rw [integral_regret_eq_sum_gap_mul_lintegral alg ν' ν hac T]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  -- both sides integrate the same function of the seeds and of the first `T` rows
  set G : (ℕ → I) × (α → Fin T → ℝ) → ℝ≥0∞ := fun x ↦
    (∏ a, ∏ j : Fin T, (ν' a).rnDeriv (ν a) (x.2 a j)) *
      (Learning.pullCount (Bandits.ArrayModel.action alg) k T
        (x.1, fun j a ↦ if h : j < T then x.2 a ⟨j, h⟩ else 0) : ℝ≥0∞) with hG
  have hD : Measurable fun y : α → Fin T → ℝ ↦ ∏ a, ∏ j, (ν' a).rnDeriv (ν a) (y a j) :=
    Finset.measurable_prod _ fun a _ ↦ Finset.measurable_prod _ fun j _ ↦
      (Measure.measurable_rnDeriv _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply a))
  have hGm : Measurable G := (hD.comp measurable_snd).mul (measurable_from_top.comp
    ((Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action alg) k T).comp
      (measurable_extendRows T)))
  calc ∫⁻ ω, (∏ a, ∏ j : Fin T, (ν' a).rnDeriv (ν a) (ω.2 j a)) *
        (Learning.pullCount (Bandits.ArrayModel.action alg) k T ω : ℝ≥0∞)
          ∂Bandits.ArrayModel.arrayMeasure ν
      = ∫⁻ ω, G (ω.1, fun a (j : Fin T) ↦ ω.2 j a) ∂Bandits.ArrayModel.arrayMeasure ν := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [hG, dite_eq_ite]
        rw [← pullCount_eq_extendRows alg k T ω]
    _ = ∫⁻ ω, G (u₀ (U ω), fun a (j : Fin T) ↦ Z ω j a) ∂P :=
        (lintegral_stack_eq_arrayMeasure ν T U u₀ Z hm hlaw hGm).symm
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [hG, dite_eq_ite]
        rw [pullCount_eq_extendRows alg k T (u₀ (U ω), Z ω)]

end Regret

end Incognita.P001
