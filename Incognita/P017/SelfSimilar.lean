/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureFixedPoint
public import Incognita.P001.Actions
public import Incognita.P001.ActTranslate
public import Incognita.P017.ScalingExtend
public import Incognita.P017.ScalingTranslate
public import Incognita.P017.ValueAttained

/-! # P017, `prop:selfsimilar`: a self-similar optimal policy

The proofs of the frozen statements `Incognita.Statements.P017.selfsimilar_policy` and
`Incognita.Statements.P017.selfsimilar_value` [INC-P017, Proposition `prop:selfsimilar`].

As in the paper, the policy is a common fixed point of the changes of the unit of time, of the
translations and of the relabellings, given by the Markov–Kakutani theorem. The paper applies it to
the policies on `[0, ∞)`; here it is applied to the policies on `[0, 1]` with
`r_t(Q, h) ≤ W_K √t` for all `t ∈ (0, 1]` and `h`, on which the translations are already defined
[INC-P001, Lemma `lem:g-act`]. The changes of unit are then those of `t ∈ (0, 1]`. A fixed point `R`
is extended to `[0, ∞)` at the end (`exists_forall_rescaleHalfLine_eq`): the policies
`Q_n ∈ 𝒲_∞` with `Q_n^{[n]} = R` (`scaling_extend`) have `Q_n^{[t]} = R` for all `t ≤ n`, so a limit
point `Q` has `Q^{[t]} = R` for all `t > 0`. The relabellings do not commute with each other; the
paper averages over them at the end, and here the average comes first.

## Main statements

* `rescaleMap_rescaleMap`: the composition of two changes of unit, with its consequences for
  `rescaleHalfLine`, `rescaleUnit` and `selfScale`.
* `ext_of_rescaleHalfLine`: a law on `[0, ∞)` is determined by its restrictions to the `[0, n]`.
* `exists_relabel_invariant`, `exists_translate_invariant`, `exists_rescaleUnit_invariant`: the
  three steps of the fixed point.
* `Incognita.P017.selfsimilar_policy`, `Incognita.P017.selfsimilar_value` [INC-P017, Proposition
  `prop:selfsimilar`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval BoundedContinuousFunction

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-! ### Composition of the changes of unit -/

section Composition

variable {α : Type*}

/-- Two changes of the unit of time compose. -/
lemma rescaleMap_rescaleMap {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] (r : ℝ) {r' : ℝ} (hr' : 0 ≤ r') (f : C(S, T)) (g : C(T, U))
    (ω : C(U, α → ℝ) × C(U, α → ℝ)) :
    rescaleMap r f (rescaleMap r' g ω) = rescaleMap (r' * r) (g.comp f) ω := by
  refine Prod.ext ?_ ?_ <;> ext s k
  · simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, Real.sqrt_mul hr', mul_inv]
    ring
  · simp only [rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply, Pi.smul_apply,
      smul_eq_mul, mul_inv]
    ring

/-- `(Q^{[u]})^{[t]} = Q^{[ut]}` on `[0, 1]`. -/
lemma rescaleUnit_rescaleUnit (t u : I) (Q : Measure (Omega α)) :
    rescaleUnit α t (rescaleUnit α u Q) = rescaleUnit α (u * t) Q := by
  rw [rescaleUnit, rescaleUnit, rescaleUnit,
    Measure.map_map (measurable_rescaleMap _ _) (measurable_rescaleMap _ _)]
  congr 1
  funext ω
  rw [Function.comp_apply, rescaleMap_rescaleMap _ u.property.1]
  congr 1
  ext s
  simp [unitDilation, mul_assoc]

/-- `(Q^{[L]})^{[t]} = Q^{[Lt]}` for `Q` on `[0, ∞)` and `t ∈ [0, 1]`. -/
lemma rescaleUnit_rescaleHalfLine (t : I) (L : ℝ≥0) (Q : Measure (OmegaHalfLine α)) :
    rescaleUnit α t (rescaleHalfLine α L Q) =
      rescaleHalfLine α (L * ⟨t, t.property.1⟩) Q := by
  rw [rescaleUnit, rescaleHalfLine, rescaleHalfLine,
    Measure.map_map (measurable_rescaleMap _ _) (measurable_rescaleMap _ _)]
  congr 1
  funext ω
  rw [Function.comp_apply, rescaleMap_rescaleMap _ L.coe_nonneg]
  congr 1
  ext s
  exact (mul_assoc (L : ℝ) t s).symm

/-- `(𝖲_s Q)^{[t]} = Q^{[st]}`. -/
lemma rescaleHalfLine_selfScale (t s : ℝ≥0) (Q : Measure (OmegaHalfLine α)) :
    rescaleHalfLine α t (selfScale α s Q) = rescaleHalfLine α (s * t) Q := by
  rw [rescaleHalfLine, selfScale, rescaleHalfLine,
    Measure.map_map (measurable_rescaleMap _ _) (measurable_rescaleMap _ _)]
  congr 1
  funext ω
  rw [Function.comp_apply, rescaleMap_rescaleMap _ s.coe_nonneg]
  congr 1
  ext u
  exact (mul_assoc (s : ℝ) t u).symm

/-- The change of unit commutes with the relabellings of the arms. -/
lemma relabel_rescaleUnit [Finite α] (e : Equiv.Perm α) (t : I) (Q : Measure (Omega α)) :
    relabel α e (rescaleUnit α t Q) = rescaleUnit α t (relabel α e Q) := by
  rw [relabel, relabel, rescaleUnit, rescaleUnit,
    Measure.map_map (measurable_relabelMap α e) (measurable_rescaleMap _ _),
    Measure.map_map (measurable_rescaleMap _ _) (measurable_relabelMap α e)]
  rfl

end Composition

/-! ### The laws on the half-line -/

section HalfLine

variable {α : Type*} [Fintype α]

/-- The σ-algebra of the paths on `[0, ∞)` is generated by the events of the finite times. -/
lemma iSup_halfLineFiltration :
    ⨆ t, halfLineFiltration α t = (inferInstance : MeasurableSpace (OmegaHalfLine α)) := by
  refine le_antisymm (iSup_le (halfLineFiltration α).le) ?_
  have hc : ∀ t, Measurable[⨆ t, halfLineFiltration α t] fun ω : OmegaHalfLine α ↦
      (ω.1 t, ω.2 t) := fun t ↦
    ((Filtration.stronglyAdapted_natural
      (fun s ↦ (measurable_coord_halfLine α s).stronglyMeasurable) t).measurable).mono
      (le_iSup (halfLineFiltration α) t) le_rfl
  have h : Measurable[⨆ t, halfLineFiltration α t] (id : OmegaHalfLine α → OmegaHalfLine α) :=
    Measurable.prodMk
      ((@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
        (⨆ t, halfLineFiltration α t) _).2 fun t ↦ measurable_fst.comp (hc t))
      ((@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _
        (⨆ t, halfLineFiltration α t) _).2 fun t ↦ measurable_snd.comp (hc t))
  exact fun A hA ↦ h hA

omit [Fintype α] in
/-- A probability on the paths on `[0, ∞)` is determined by its restrictions to the `[0, t]`,
`t > 0`, brought to `[0, 1]`. -/
lemma ext_of_rescaleHalfLine [Finite α] {Q Q' : Measure (OmegaHalfLine α)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q']
    (h : ∀ t : ℝ≥0, 0 < t → rescaleHalfLine α t Q = rescaleHalfLine α t Q') : Q = Q' := by
  have := Fintype.ofFinite α
  refine ext_of_generate_finite (⋃ t, {A | MeasurableSet[halfLineFiltration α t] A})
    ((MeasurableSpace.generateFrom_iUnion_measurableSet (halfLineFiltration α)).trans
      iSup_halfLineFiltration).symm
    (isPiSystem_iUnion_of_monotone _
      (fun t ↦ @MeasurableSpace.isPiSystem_measurableSet _ (halfLineFiltration α t))
      fun s t hst A hA ↦ (halfLineFiltration α).mono hst A hA) (fun A hA ↦ ?_) (by simp)
  obtain ⟨t, hA⟩ := Set.mem_iUnion.1 hA
  have ht : 0 < t + 1 := by positivity
  obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq ht (le_add_of_nonneg_right zero_le_one)
  obtain ⟨B, hB, rfl⟩ := exists_preimage_rescaleMap ht hu hA
  have hm := measurable_rescaleMap (α := α) ((t + 1 : ℝ≥0) : ℝ) (unitToHalfLine (t + 1))
  have hB' := (filtration α).le u B hB
  rw [← Measure.map_apply hm hB', ← Measure.map_apply hm hB']
  exact congrArg (· B) (h (t + 1) ht)

/-- A policy `R` on `[0, 1]` that is invariant by the changes of unit is the restriction to every
`[0, t]`, brought to `[0, 1]`, of one policy on `[0, ∞)`. -/
lemma exists_forall_rescaleHalfLine_eq [Nontrivial α] [DecidableEq α] {R : Measure (Omega α)}
    (hR : IsLimitPolicy α R) (hinv : ∀ t : I, 0 < t → rescaleUnit α t R = R) :
    ∃ Q : Measure (OmegaHalfLine α), IsHalfLinePolicy α Q ∧
      ∀ t : ℝ≥0, 0 < t → rescaleHalfLine α t Q = R := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n ↦ by positivity
  choose Qs hQs hQsR using fun n : ℕ ↦ scaling_extend R hR (hpos n)
  let P : ℕ → ProbabilityMeasure (OmegaHalfLine α) := fun n ↦ ⟨Qs n, (hQs n).isProbabilityMeasure⟩
  have hPR : ∀ (n : ℕ) (t : ℝ≥0), 0 < t → t ≤ n + 1 → rescaleHalfLine α t (Qs n) = R := by
    intro n t ht htn
    obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq (hpos n) htn
    have hu0 : 0 < u := by
      refine bot_lt_iff_ne_bot.2 fun h ↦ ht.ne' ?_
      rw [← hu, h]
      exact unitToHalfLine_zero _
    have h := rescaleUnit_rescaleHalfLine u (n + 1 : ℝ≥0) (Qs n)
    rw [hQsR, hinv u hu0] at h
    rw [h, ← hu]
    rfl
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_halfLine P hQs
  refine ⟨Q, hQ, fun t ht ↦ ?_⟩
  have := hR.isProbabilityMeasure
  let R' : ProbabilityMeasure (Omega α) := ⟨R, this⟩
  have h1 : Tendsto (fun n ↦ ((P ∘ φ) n).map (rescaleMap (α := α) (t : ℝ) (unitToHalfLine t))) atTop
      (𝓝 R') := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with n hn
    refine ProbabilityMeasure.toMeasure_injective (hPR (φ n) t ht (hN.trans ?_)).symm
    exact (Nat.cast_le.2 hn).trans (le_add_of_nonneg_right zero_le_one)
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (tendsto_rescaleHalfLine hlim t) h1)

end HalfLine

/-! ### The risks -/

section Risks

variable {α : Type*} [Fintype α]

/-- A bound `r_u(Q, h) ≤ V √u` for all `u ∈ (0, 1]` and `h` is preserved by the changes of unit:
`r_u(Q^{[t]}, h) = t^{-1/2} r_{tu}(Q, t^{-1/2} h)`. -/
lemma riskAt_rescaleUnit_le {V : ℝ≥0∞} {Q : Measure (Omega α)}
    (hV : ∀ u : I, 0 < u → ∀ h, riskAt Q h u ≤ V * ENNReal.ofReal √(u : ℝ)) {t : I} (ht : 0 < t)
    {u : I} (hu : 0 < u) (h : α → ℝ) :
    riskAt (rescaleUnit α t Q) h u ≤ V * ENNReal.ofReal √(u : ℝ) := by
  have ht' : 0 < (t : ℝ) := unitInterval.coe_pos.2 ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht'
  rw [rescaleUnit, riskAt_map_rescaleMap ht']
  refine (mul_le_mul_right (hV (t * u) (mul_pos ht hu) _) _).trans_eq ?_
  rw [show ((t * u : I) : ℝ) = t * u from rfl, Real.sqrt_mul ht'.le,
    ENNReal.ofReal_mul hs.le,
    mul_left_comm, ← mul_assoc (ENNReal.ofReal (√(t : ℝ))⁻¹),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
    inv_mul_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

variable [DecidableEq α]

/-- `r_t(𝒯_c Q, h) = r_t(Q, h - c𝟙)` for `t ∈ (0, 1]`. -/
lemma riskAt_translate [Nontrivial α] {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (c : ℝ)
    (h : α → ℝ) {t : I} (ht : 0 < t) :
    riskAt (translate α c Q) h t = riskAt Q (h - fun _ ↦ c) t := by
  rw [riskAt_eq_mul_risk_rescaleUnit ht, riskAt_eq_mul_risk_rescaleUnit ht,
    ((scaling_translate ht).2 Q c hQ).1, risk_translate]
  congr 2
  funext k
  simp [mul_sub, mul_comm c]

omit [DecidableEq α] in
/-- `r_t(𝒫_e Q, h) = r_t(Q, h ∘ e⁻¹)` for `t ∈ (0, 1]`. -/
lemma riskAt_relabel (e : Equiv.Perm α) (Q : Measure (Omega α)) (h : α → ℝ) {t : I} (ht : 0 < t) :
    riskAt (relabel α e Q) h t = riskAt Q (h ∘ e.symm) t := by
  rw [riskAt_eq_mul_risk_rescaleUnit ht, riskAt_eq_mul_risk_rescaleUnit ht, ← relabel_rescaleUnit,
    risk_relabel]
  rfl

end Risks

/-! ### The fixed point -/

section FixedPoint

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **The relabellings.** If `Q ∈ 𝒲` satisfies `r_t(Q, h) ≤ V √t` for all `t ∈ (0, 1]` and `h`, then
so does the average of its images by the relabellings of the arms, which is invariant by them. -/
lemma exists_relabel_invariant {V : ℝ≥0∞} {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (hV : ∀ t : I, 0 < t → ∀ h, riskAt Q h t ≤ V * ENNReal.ofReal √(t : ℝ)) :
    ∃ Q' : Measure (Omega α), IsLimitPolicy α Q' ∧
      (∀ t : I, 0 < t → ∀ h, riskAt Q' h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e Q' = Q' := by
  let : MeasurableSpace (Equiv.Perm α) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
  let lam : Measure (Equiv.Perm α) := uniformOn Set.univ
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_uniformOn Set.finite_univ
    Set.univ_nonempty
  let f : Equiv.Perm α → Measure (Omega α) := fun ρ ↦ relabel α ρ Q
  have hfm : ∀ A : Set (Omega α), MeasurableSet A → Measurable fun ρ ↦ f ρ A :=
    fun _ _ ↦ measurable_from_top
  have hbm : Measurable f := Measure.measurable_of_measurable_coe _ hfm
  refine ⟨lam.bind f, (Incognita.P001.act_mixture f
    (fun ρ ↦ Incognita.P001.isLimitPolicy_relabel hQ ρ) hfm lam).1, fun t ht h ↦ ?_, fun e ↦ ?_⟩
  · rw [riskAt, Measure.lintegral_bind hbm.aemeasurable
      (measurable_likelihoodAt_mul_lossAt h t).aemeasurable]
    refine (lintegral_mono fun ρ ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    exact (riskAt_relabel ρ Q h ht).trans_le (hV t ht _)
  · have hinv : lam.map (· * e) = lam := by
      refine Measure.ext_of_singleton fun ρ ↦ ?_
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton ρ)]
      have : (· * e) ⁻¹' {ρ} = {ρ * e⁻¹} := by
        ext τ
        simp [eq_mul_inv_iff_mul_eq]
      rw [this]
      simp [lam, uniformOn_univ]
    ext A hA
    have hA' := measurable_relabelMap α e hA
    rw [relabel, Measure.map_apply (measurable_relabelMap α e) hA,
      Measure.bind_apply hA' hbm.aemeasurable, Measure.bind_apply hA hbm.aemeasurable]
    conv_rhs => rw [← hinv, lintegral_map (hfm A hA) measurable_from_top]
    refine lintegral_congr fun ρ ↦ ?_
    rw [← Measure.map_apply (measurable_relabelMap α e) hA]
    exact congrArg (· A) (Incognita.P001.act_relabel Q hQ ρ e).2.2.1

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- The relabelling of the paths is continuous. -/
lemma continuous_relabelMap (e : Equiv.Perm α) : Continuous (relabelMap α e) := by
  have h : Continuous (relabelPath α e) :=
    ContinuousMap.continuous_postcomp (⟨fun x k ↦ x (e k), by fun_prop⟩ : C(α → ℝ, α → ℝ))
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

/-- The set of the policies on `[0, 1]` that are invariant by the relabellings and satisfy
`r_t(Q, h) ≤ V √t` for all `t ∈ (0, 1]` and `h` is weakly compact. -/
lemma isCompact_setOf_riskAt_le (V : ℝ≥0∞) :
    IsCompact {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _) ∧
      (∀ t : I, 0 < t → ∀ h, riskAt (Q : Measure (Omega α)) h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e (Q : Measure _) = Q} := by
  refine (Incognita.P001.limitPolicies_convex_compact (α := α)).2.of_isClosed_subset
    (IsSeqClosed.isClosed fun Qs Q hQs hlim ↦ ?_) fun Q hQ ↦ hQ.1
  have hQ : IsLimitPolicy α (Q : Measure _) :=
    Incognita.P001.isLimitPolicy_of_tendsto hlim fun n ↦ (hQs n).1
  refine ⟨hQ, fun t ht h ↦ le_of_tendsto' (tendsto_riskAt_unit (fun n ↦ (hQs n).1) hQ hlim ht h)
    fun n ↦ (hQs n).2.1 t ht h, fun e ↦ ?_⟩
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q hlim
    (continuous_relabelMap e)
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 (hlim.congr fun n ↦
    ProbabilityMeasure.toMeasure_injective ((hQs n).2.2 e).symm))

/-- The set of `isCompact_setOf_riskAt_le` is stable by mixtures. -/
lemma mixture_mem_setOf_riskAt_le {V : ℝ≥0∞} {Q Q' : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q ∧
      (∀ t : I, 0 < t → ∀ h, riskAt Q h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e Q = Q)
    (hQ' : IsLimitPolicy α Q' ∧
      (∀ t : I, 0 < t → ∀ h, riskAt Q' h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e Q' = Q') {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    IsLimitPolicy α (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') ∧
      (∀ t : I, 0 < t → ∀ h, riskAt (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') h t ≤
        V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e (ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q') =
        ENNReal.ofReal l • Q + ENNReal.ofReal (1 - l) • Q' := by
  refine ⟨Incognita.P001.isLimitPolicy_convexComb hQ.1 hQ'.1 hl, fun t ht h ↦ ?_, fun e ↦ ?_⟩
  · rw [riskAt, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
    calc ENNReal.ofReal l * riskAt Q h t + ENNReal.ofReal (1 - l) * riskAt Q' h t
        ≤ ENNReal.ofReal l * (V * ENNReal.ofReal √(t : ℝ)) +
          ENNReal.ofReal (1 - l) * (V * ENNReal.ofReal √(t : ℝ)) := by
          gcongr
          exacts [hQ.2.1 t ht h, hQ'.2.1 t ht h]
      _ = V * ENNReal.ofReal √(t : ℝ) := by
          rw [← add_mul, ← ENNReal.ofReal_add hl.1 (sub_nonneg.2 hl.2), add_sub_cancel,
            ENNReal.ofReal_one, one_mul]
  · have h1 := hQ.2.2 e
    have h2 := hQ'.2.2 e
    rw [relabel] at h1 h2 ⊢
    have hm := (measurable_relabelMap α e).aemeasurable (μ := Q)
    have hm' := (measurable_relabelMap α e).aemeasurable (μ := Q')
    rw [Measure.map_add _ _ (measurable_relabelMap α e), Measure.map_smul _ hm,
      Measure.map_smul _ hm', h1, h2]

/-- **The translations.** Under the hypotheses of `exists_relabel_invariant`, there is a policy with
the same bound that is invariant by the relabellings and by the translations: a common fixed point
of the translations, by the Markov–Kakutani theorem. -/
lemma exists_translate_invariant {V : ℝ≥0∞} {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (hV : ∀ t : I, 0 < t → ∀ h, riskAt Q h t ≤ V * ENNReal.ofReal √(t : ℝ)) :
    ∃ Q' : ProbabilityMeasure (Omega α), (IsLimitPolicy α (Q' : Measure _) ∧
      (∀ t : I, 0 < t → ∀ h, riskAt (Q' : Measure (Omega α)) h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e (Q' : Measure _) = Q') ∧
      ∀ c : ℝ, translate α c (Q' : Measure _) = Q' := by
  obtain ⟨Q₀, hQ₀, hQ₀V, hQ₀r⟩ := exists_relabel_invariant hQ hV
  refine ProbabilityMeasure.exists_forall_map_eq_of_commute (isCompact_setOf_riskAt_le V)
    ⟨⟨Q₀, hQ₀.isProbabilityMeasure⟩, hQ₀, hQ₀V, hQ₀r⟩ (fun P hP P' hP' l hl ↦ ?_)
    (fun c ↦ translate α c) (fun c P hP ↦ ?_) (fun c Ps hPs P hP hlim φ ↦
      Incognita.P001.tendsto_integral_translate c Ps P (fun n ↦ (hPs n).1) hlim φ)
    (fun c P hP P' hP' l hl ↦
      (Incognita.P001.act_translate.{_, 0} (α := α) c).2.2.1 _ _ hP.1 hP'.1 l hl) fun c c' P hP ↦ ?_
  · have h := mixture_mem_setOf_riskAt_le hP hP' hl
    exact ⟨⟨_, h.1.isProbabilityMeasure⟩, h, rfl⟩
  · have h := Incognita.P001.isLimitPolicy_translate hP.1 c
    refine ⟨⟨_, h.isProbabilityMeasure⟩, ⟨h, fun t ht g ↦ ?_, fun e ↦ ?_⟩, rfl⟩
    · exact (riskAt_translate hP.1 c g ht).trans_le (hP.2.1 t ht _)
    · exact (Incognita.P001.relabel_translate e c _).trans (congrArg _ (hP.2.2 e))
  · rw [Incognita.P001.translate_translate, Incognita.P001.translate_translate, add_comm]

/-- **The changes of unit.** Under the hypotheses of `exists_relabel_invariant`, there is a policy
with the same bound that is invariant by the relabellings, by the translations and by the changes of
unit `t ∈ (0, 1]`: these changes of unit commute and preserve the invariance by the translations, so
the Markov–Kakutani theorem applies again. -/
lemma exists_rescaleUnit_invariant {V : ℝ≥0∞} {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (hV : ∀ t : I, 0 < t → ∀ h, riskAt Q h t ≤ V * ENNReal.ofReal √(t : ℝ)) :
    ∃ R : Measure (Omega α), IsLimitPolicy α R ∧
      (∀ t : I, 0 < t → ∀ h, riskAt R h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      (∀ e : Equiv.Perm α, relabel α e R = R) ∧ (∀ c : ℝ, translate α c R = R) ∧
      ∀ t : I, 0 < t → rescaleUnit α t R = R := by
  have hclosed : IsClosed {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _) ∧
      ∀ c : ℝ, translate α c (Q : Measure _) = Q} := by
    refine IsSeqClosed.isClosed fun Qs Q hQs hlim ↦ ?_
    have hQ : IsLimitPolicy α (Q : Measure _) :=
      Incognita.P001.isLimitPolicy_of_tendsto hlim fun n ↦ (hQs n).1
    refine ⟨hQ, fun c ↦ ?_⟩
    have := (Incognita.P001.isLimitPolicy_translate hQ c).isProbabilityMeasure
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
    have h1 := Incognita.P001.tendsto_integral_translate c Qs Q (fun n ↦ (hQs n).1) hlim φ
    simp only [(hQs _).2 c] at h1
    exact tendsto_nhds_unique h1 (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim φ)
  obtain ⟨Q₀, hQ₀, hQ₀t⟩ := exists_translate_invariant hQ hV
  have hmap : ∀ (t : I) (μ ν : Measure (Omega α)) (a b : ℝ≥0∞), rescaleUnit α t (a • μ + b • ν) =
      a • rescaleUnit α t μ + b • rescaleUnit α t ν := fun t μ ν a b ↦ by
    rw [rescaleUnit, Measure.map_add _ _ (measurable_rescaleMap _ _),
      Measure.map_smul _ (measurable_rescaleMap _ _).aemeasurable,
      Measure.map_smul _ (measurable_rescaleMap _ _).aemeasurable]
    rfl
  suffices h : ∃ R ∈ {Q : ProbabilityMeasure (Omega α) | IsLimitPolicy α (Q : Measure _) ∧
      (∀ t : I, 0 < t → ∀ h, riskAt (Q : Measure (Omega α)) h t ≤ V * ENNReal.ofReal √(t : ℝ)) ∧
      ∀ e : Equiv.Perm α, relabel α e (Q : Measure _) = Q} ∩
        {Q | IsLimitPolicy α (Q : Measure _) ∧ ∀ c : ℝ, translate α c (Q : Measure _) = Q},
      ∀ t : {t : I // 0 < t}, rescaleUnit α (t : I) (R : Measure _) = R by
    obtain ⟨R, ⟨hR, -, hRt⟩, hfix⟩ := h
    exact ⟨R, hR.1, hR.2.1, hR.2.2, hRt, fun t ht ↦ hfix ⟨t, ht⟩⟩
  refine ProbabilityMeasure.exists_forall_map_eq_of_commute
    ((isCompact_setOf_riskAt_le V).inter_right hclosed) ⟨Q₀, hQ₀, hQ₀.1, hQ₀t⟩
    (fun P hP P' hP' l hl ↦ ?_) (fun t : {t : I // 0 < t} ↦ rescaleUnit α (t : I))
    (fun t P hP ↦ ?_) (fun t Ps hPs P hP hlim φ ↦ ?_) (fun t P hP P' hP' l hl ↦ hmap _ _ _ _ _)
    fun t u P hP ↦ ?_
  · have h := mixture_mem_setOf_riskAt_le hP.1 hP'.1 hl
    refine ⟨⟨_, h.1.isProbabilityMeasure⟩, ⟨h, h.1, fun c ↦ ?_⟩, rfl⟩
    refine ((Incognita.P001.act_translate.{_, 0} (α := α) c).2.2.1 _ _ hP.1.1 hP'.1.1 l hl).trans ?_
    rw [hP.2.2 c, hP'.2.2 c]
    rfl
  · have h := isLimitPolicy_rescaleUnit hP.1.1 t.property
    refine ⟨⟨_, h.isProbabilityMeasure⟩, ⟨⟨h, fun u hu g ↦
      riskAt_rescaleUnit_le hP.1.2.1 t.property hu g, fun e ↦ ?_⟩, h, fun c ↦ ?_⟩, rfl⟩
    · exact (relabel_rescaleUnit e _ _).trans (congrArg _ (hP.1.2.2 e))
    · have hs : √((t : I) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (unitInterval.coe_pos.2 t.property)).ne'
      have h1 := ((scaling_translate (α := α) t.property).2 P (c / √((t : I) : ℝ)) hP.1.1).1
      rw [div_mul_cancel₀ _ hs, hP.2.2] at h1
      exact h1.symm
  · exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ P hlim
        (continuous_rescaleMap (α := α) ((t : I) : ℝ) (unitDilation t))) φ
  · rw [rescaleUnit_rescaleUnit, rescaleUnit_rescaleUnit, mul_comm]

end FixedPoint

/-- [INC-P017, Proposition `prop:selfsimilar`, (i), (ii) and (iii)] The minimum that defines `W_K`
is attained by a policy of `𝒲_∞` that is self-similar, invariant by the translations and invariant
by the relabellings of the arms. -/
theorem selfsimilar_policy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α ∧
      (∀ t : NNReal, 0 < t → Incognita.StochasticBandits.LimitGame.selfScale α t Q = Q) ∧
      (∀ t : NNReal, 0 < t → ∀ c : ℝ,
        Incognita.StochasticBandits.LimitGame.translate α c
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) =
          Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) ∧
      ∀ t : NNReal, 0 < t → ∀ e : Equiv.Perm α,
        Incognita.StochasticBandits.LimitGame.relabel α e
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) =
          Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q := by
  have hdiv : ∀ {t : ℝ≥0}, 0 < t → ENNReal.ofReal √(t : ℝ) ≠ 0 := fun ht ↦
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 ht))).ne'
  -- the restriction to `[0, 1]` of a minimiser
  obtain ⟨Q₀, hQ₀, hQ₀V⟩ := (value_attained (α := α)).1
  have hbound : ∀ t : ℝ≥0, 0 < t → ∀ h, riskAt Q₀ h t ≤ anytimeValue α * ENNReal.ofReal √(t : ℝ) :=
    fun t ht h ↦ by
      rw [← ENNReal.div_le_iff (hdiv ht) ENNReal.ofReal_ne_top, ← hQ₀V]
      exact (le_iSup (fun h ↦ riskAt Q₀ h t / ENNReal.ofReal √(t : ℝ)) h).trans
        (le_iSup₂ (f := fun (t : ℝ≥0) (_ : 0 < t) ↦
          ⨆ h : α → ℝ, riskAt Q₀ h t / ENNReal.ofReal √(t : ℝ)) t ht)
  obtain ⟨R, hR, hRV, hRe, hRc, hRt⟩ := exists_rescaleUnit_invariant (V := anytimeValue α)
    (isLimitPolicy_rescaleHalfLine hQ₀ one_pos) fun t ht h ↦ by
      have h1 := hbound (1 * ⟨t, t.property.1⟩) (mul_pos one_pos (unitInterval.coe_pos.2 ht)) h
      rw [show ((1 * ⟨t, t.property.1⟩ : ℝ≥0) : ℝ) = t from one_mul _] at h1
      refine (riskAt_rescaleHalfLine one_pos Q₀ h t).trans_le ?_
      simpa using h1
  obtain ⟨Q, hQ, hQR⟩ := exists_forall_rescaleHalfLine_eq hR hRt
  have := hQ.isProbabilityMeasure
  refine ⟨Q, hQ, le_antisymm (iSup₂_le fun t ht ↦ iSup_le fun h ↦ ?_)
    (iInf₂_le (f := fun (Q : Measure (OmegaHalfLine α)) (_ : IsHalfLinePolicy α Q) ↦
      ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h : α → ℝ, riskAt Q h t / ENNReal.ofReal √(t : ℝ)) Q hQ),
    fun t ht ↦ ?_, fun t ht c ↦ by rw [hQR t ht, hRc c], fun t ht e ↦ by rw [hQR t ht, hRe e]⟩
  · rw [ENNReal.div_le_iff (hdiv ht) ENNReal.ofReal_ne_top, riskAt_eq_mul_risk_rescaleHalfLine ht,
      hQR t ht, mul_comm]
    gcongr
    simpa [riskAt_one] using hRV 1 one_pos (√(t : ℝ) • h)
  · have : IsProbabilityMeasure (selfScale α t Q) := by
      unfold selfScale
      infer_instance
    refine ext_of_rescaleHalfLine fun s hs ↦ ?_
    rw [rescaleHalfLine_selfScale, hQR _ (mul_pos ht hs), hQR s hs]

/-- [INC-P017, Proposition `prop:selfsimilar`, "Moreover"] `W_K` is the minimum of `sup_h r_1(Q, h)`
over the self-similar policies `Q ∈ 𝒲_∞`: for such a policy, `r_t(Q, h) = √t r_1(Q, √t h)`. -/
theorem selfsimilar_value
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    IsLeast
      ((fun Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α) ↦
          ⨆ h : α → ℝ, Incognita.StochasticBandits.LimitGame.riskAt Q h 1) ''
        {Q | Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
          ∀ t : NNReal, 0 < t → Incognita.StochasticBandits.LimitGame.selfScale α t Q = Q})
      (Incognita.StochasticBandits.LimitGame.anytimeValue α) := by
  -- the ratio `r_t(Q, h) / √t` of a self-similar policy is a risk at time `1`
  have hone : ∀ Q : Measure (OmegaHalfLine α), (∀ t : ℝ≥0, 0 < t → selfScale α t Q = Q) →
      ⨆ (t : ℝ≥0) (_ : 0 < t), ⨆ h : α → ℝ, riskAt Q h t / ENNReal.ofReal √(t : ℝ) =
        ⨆ h : α → ℝ, riskAt Q h 1 := fun Q hQ ↦ by
    refine le_antisymm (iSup₂_le fun t ht ↦ iSup_le fun h ↦ ?_) ?_
    · have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
      have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht'
      refine le_iSup_of_le (√(t : ℝ) • h) (le_of_eq ?_)
      conv_rhs => rw [← hQ t ht]
      rw [selfScale, riskAt_map_rescaleMap ht', smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        ENNReal.div_eq_inv_mul, ENNReal.ofReal_inv_of_pos hs]
      congr 2
      simp [halfLineDilation]
    · refine le_iSup₂_of_le (1 : ℝ≥0) one_pos (iSup_mono fun h ↦ ?_)
      simp
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ, hV, hs, -⟩ := selfsimilar_policy (α := α)
    exact ⟨Q, ⟨hQ, hs⟩, (hone Q hs).symm.trans hV⟩
  · rintro _ ⟨Q, ⟨hQ, hs⟩, rfl⟩
    exact (iInf₂_le Q hQ).trans_eq (hone Q hs)

end Incognita.P017
