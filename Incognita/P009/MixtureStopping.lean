/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Mills
public import Incognita.P009.RobbinsMixture
public import Incognita.P009.WindowMaximal
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # P009, `lem:mixture`: the likelihood ratio and Wald's identities at a stopping time

The setting of the mixture lemma [INC-P009, Lemma `lem:mixture`]: samples `X_1, X_2, …` i.i.d. of
law `P_t` and independent of a randomization `U`, and `𝓕_n = σ(U, X_1, …, X_n)`, written as the
σ-algebra induced by `(U, X_1, …, X_n)`. `wald_centred`: Wald's two identities for centred steps at
a bounded time; `lintegral_stopped_eq`: the change of measure (`eq:1a-lr`) at a stopping time;
`lintegral_stopped_cost_le`: the expected cost under one alternative, where
`δ |M_σ| ≤ (1 + δ² M_σ²) / 2` replaces the Cauchy–Schwarz inequality of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P009

variable {Ω 𝒰 : Type*} [mΩ : MeasurableSpace Ω]

/-- **Wald's identities for centred steps** (Steps 3 and 4 of the proof of [INC-P009, Lemma
`lem:mixture`(i)]): for square-integrable steps `ξ_i` with mean `0` and second moment `v`, `ξ_i`
measurable for `𝓖_{i + 1}` and independent of `𝓖_i`, and a bounded time `σ` with
`{n < σ} ∈ 𝓖_n`, the stopped sum `M_σ = ∑_{i < σ} ξ_i` is square integrable, `E[M_σ] = 0` and
`E[M_σ²] = v E[σ]`. By induction on `n` for `M_{σ ∧ n} = ∑_{i < n} 1{i < σ} ξ_i`. -/
lemma wald_centred {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : ℕ → MeasurableSpace Ω}
    (hmono : Monotone 𝓖) (hle : ∀ n, 𝓖 n ≤ mΩ) {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable[𝓖 (i + 1)] (ξ i))
    (hind : ∀ i, Indep (𝓖 i) (MeasurableSpace.comap (ξ i) inferInstance) P)
    (hξ2 : ∀ i, MemLp (ξ i) 2 P) (hξ0 : ∀ i, ∫ ω, ξ i ω ∂P = 0) {v : ℝ}
    (hξv : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = v) {σ : Ω → ℕ}
    (hσ : ∀ n : ℕ, MeasurableSet[𝓖 n] {ω | n < σ ω}) {N : ℕ} (hN : ∀ ω, σ ω ≤ N) :
    MemLp (fun ω ↦ ∑ i ∈ Finset.range (σ ω), ξ i ω) 2 P ∧
      ∫ ω, ∑ i ∈ Finset.range (σ ω), ξ i ω ∂P = 0 ∧
      ∫ ω, (∑ i ∈ Finset.range (σ ω), ξ i ω) ^ 2 ∂P = v * ∫ ω, (σ ω : ℝ) ∂P := by
  set A : ℕ → Set Ω := fun n ↦ {ω | n < σ ω} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ hle n _ (hσ n)
  set W : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, (A i).indicator (ξ i) ω with hW
  have hWm : ∀ n, Measurable[𝓖 n] (W n) := fun n ↦
    Finset.measurable_sum (m := 𝓖 n) _ fun i hi ↦
      ((hξm i).mono (hmono (Finset.mem_range.1 hi)) le_rfl).indicator
        (hmono (Finset.mem_range.1 hi).le _ (hσ i))
  have hW2 : ∀ n, MemLp (W n) 2 P := fun n ↦ memLp_finsetSum _ fun i _ ↦ (hξ2 i).indicator
    (hAm i).nullMeasurableSet
  -- a factor known at time `n` is independent of the step `n`
  have hmul : ∀ (n : ℕ) (f : Ω → ℝ) (g : ℝ → ℝ), Measurable[𝓖 n] f → Measurable g →
      ∫ ω, f ω * (A n).indicator (fun ω ↦ g (ξ n ω)) ω ∂P =
        (∫ ω in A n, f ω ∂P) * ∫ ω, g (ξ n ω) ∂P := by
    intro n f g hf hg
    have hi : IndepFun ((A n).indicator f) (fun ω ↦ g (ξ n ω)) P :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right (hind n)
        (hg.comp (comap_measurable (ξ n))).comap_le) (hf.indicator (hσ n)).comap_le
    rw [← integral_indicator (hAm n), ← hi.integral_fun_mul_eq_mul_integral
      ((hf.indicator (hσ n)).mono (hle n) le_rfl).aestronglyMeasurable
      (hg.comp ((hξm n).mono (hle _) le_rfl)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ A n <;> simp [hω])
  have hmain : ∀ n, ∫ ω, W n ω ∂P = 0 ∧
      ∫ ω, W n ω ^ 2 ∂P = v * ∑ i ∈ Finset.range n, P.real (A i) := by
    intro n
    induction n with
    | zero => simp [hW]
    | succ n ih =>
      have hI := (hξ2 n).indicator (hAm n).nullMeasurableSet
      have h1 := hmul n (fun _ ↦ 1) id measurable_const measurable_id
      have h2 := hmul n (fun ω ↦ 2 * W n ω) id ((hWm n).const_mul 2) measurable_id
      have h3 := hmul n (fun _ ↦ 1) (· ^ 2) measurable_const (by fun_prop)
      simp only [id, hξ0, hξv, mul_zero, one_mul, setIntegral_const, smul_eq_mul, mul_one]
        at h1 h2 h3
      have i1 : Integrable (fun ω ↦ W n ω ^ 2) P := (hW2 n).integrable_sq
      have i2 : Integrable (fun ω ↦ 2 * W n ω * (A n).indicator (ξ n) ω) P :=
        ((hW2 n).const_mul 2).integrable_mul hI
      have i3 : Integrable ((A n).indicator fun ω ↦ ξ n ω ^ 2) P :=
        (hξ2 n).integrable_sq.indicator (hAm n)
      have hexp : ∀ ω, W (n + 1) ω ^ 2 = W n ω ^ 2 + 2 * W n ω * (A n).indicator (ξ n) ω +
          (A n).indicator (fun ω ↦ ξ n ω ^ 2) ω := fun ω ↦ by
        simp only [hW, Finset.sum_range_succ]
        by_cases hω : ω ∈ A n <;> simp only [hω, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true] <;> ring
      constructor
      · simp only [hW, Finset.sum_range_succ]
        rw [integral_add ((hW2 n).integrable one_le_two) (hI.integrable one_le_two), ih.1, h1,
          add_zero]
      · simp_rw [hexp]
        rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2, h2, h3, ih.2,
          Finset.sum_range_succ]
        ring
  -- the stopped sum is `W N`
  have hsum : ∀ (a : ℕ → ℝ) (ω : Ω), ∑ i ∈ Finset.range (σ ω), a i =
      ∑ i ∈ Finset.range N, if i < σ ω then a i else 0 := fun a ω ↦ by
    rw [← Finset.sum_filter]
    congr 1; ext i
    simpa using fun h ↦ h.trans_le (hN ω)
  have hWN : (fun ω ↦ ∑ i ∈ Finset.range (σ ω), ξ i ω) = W N := funext fun ω ↦ by
    simp only [hsum, hW, hA, Set.indicator_apply, Set.mem_ofPred_eq]
  have hEσ : ∫ ω, (σ ω : ℝ) ∂P = ∑ i ∈ Finset.range N, P.real (A i) := by
    have hσN : ∀ ω, (σ ω : ℝ) = ∑ i ∈ Finset.range N, (A i).indicator (fun _ ↦ (1 : ℝ)) ω :=
      fun ω ↦ by simpa [Set.indicator_apply, hA] using hsum (fun _ ↦ 1) ω
    simp_rw [hσN]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hAm i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hAm i)
  refine ⟨hWN ▸ hW2 N, by rw [hWN]; exact (hmain N).1, ?_⟩
  rw [hEσ, ← (hmain N).2, ← hWN]

variable [MeasurableSpace 𝒰] {X : ℕ → Ω → ℝ} {U : Ω → 𝒰}

omit mΩ in
/-- The σ-algebras `𝓕_n = σ(U, X_1, …, X_n)` increase with `n`. -/
lemma comap_past_mono (X : ℕ → Ω → ℝ) (U : Ω → 𝒰) :
    Monotone fun n : ℕ ↦ MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance := by
  intro n m hnm
  exact ((show Measurable fun p : 𝒰 × (Fin m → ℝ) ↦
    (p.1, fun i : Fin n ↦ p.2 (Fin.castLE hnm i)) by fun_prop).comp
      (comap_measurable fun ω ↦ (U ω, fun i : Fin m ↦ X i ω))).comap_le

omit mΩ in
/-- `X_{i + 1}` is measurable for `𝓕_n`, `i < n`. -/
lemma measurable_past {n i : ℕ} (hi : i < n) :
    Measurable[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance]
      (X i) :=
  (show Measurable fun p : 𝒰 × (Fin n → ℝ) ↦ p.2 ⟨i, hi⟩ by fun_prop).comp
    (comap_measurable fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))

/-- The next sample `X_{n + 1}` is independent of `𝓕_n = σ(U, X_1, …, X_n)`, when `U` is
independent of the i.i.d. samples. -/
lemma indep_comap_past {P : Measure Ω} [IsProbabilityMeasure P] (hXm : ∀ i, Measurable (X i))
    (hUm : Measurable U) (hXind : iIndepFun X P) (hU : IndepFun U (fun ω i ↦ X i ω) P) (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance)
      (MeasurableSpace.comap (X n) inferInstance) P := by
  set Y : Ω → Fin n → ℝ := fun ω i ↦ X i ω with hY
  have hYm : Measurable Y := by fun_prop
  -- the past samples are independent of `X n`
  have hYX : IndepFun Y (X n) P := by
    have h := hXind.indepFun_finset (Finset.range n) {n} (by simp) hXm
    exact h.comp (φ := fun y : Finset.range n → ℝ ↦ fun i : Fin n ↦ y ⟨i, by simp⟩)
      (ψ := fun y : ({n} : Finset ℕ) → ℝ ↦ y ⟨n, by simp⟩) (by fun_prop) (by fun_prop)
  have hUYX : IndepFun U (fun ω ↦ (Y ω, X n ω)) P :=
    hU.comp (φ := id) (ψ := fun x : ℕ → ℝ ↦ ((fun i : Fin n ↦ x i), x n)) measurable_id
      (by fun_prop)
  have hUY : IndepFun U Y P := hUYX.comp measurable_id measurable_fst
  change IndepFun (fun ω ↦ (U ω, Y ω)) (X n) P
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hUY]
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hUYX
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hYX] at h1
  have h2 := (measurePreserving_prodAssoc (P.map U) (P.map Y) (P.map (X n))).symm.map_eq
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **The change of measure at a stopping time** (`eq:1a-com` in [INC-P009, Lemma `lem:mixture`]):
for a time `σ` with `{n < σ} ∈ 𝓕_n = σ(U, X_1, …, X_n)` and `Φ_n ≥ 0` measurable for `𝓕_n`,
`E_t[Φ_σ] = E_ϑ[Φ_σ e^{σ ((t - ϑ) x̄_σ - ψ(t) + ψ(ϑ))}]`, when `U` has the same law under both
measures: the likelihood ratio of `(U, X_1, …, X_n)` on each event `{σ = n}`. -/
lemma lintegral_stopped_eq (𝔪 : Measure ℝ) [NeZero 𝔪] {t ϑ : ℝ} (ht : t ∈ integrableExpSet id 𝔪)
    (hϑ : ϑ ∈ integrableExpSet id 𝔪) {Pt P : Measure Ω} [IsProbabilityMeasure Pt]
    [IsProbabilityMeasure P] (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hXt : ∀ i, HasLaw (X i) (𝔪.expFamily id t) Pt) (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id ϑ) P)
    (hit : iIndepFun X Pt) (hi : iIndepFun X P) (hUt : IndepFun U (fun ω i ↦ X i ω) Pt)
    (hU : IndepFun U (fun ω i ↦ X i ω) P) (hUlaw : Pt.map U = P.map U) {σ : Ω → ℕ}
    (hσ : ∀ n : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance] {ω | n < σ ω}) {Φ : ℕ → Ω → ℝ≥0∞}
    (hΦ : ∀ n, Measurable[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance] (Φ n)) :
    ∫⁻ ω, Φ (σ ω) ω ∂Pt = ∫⁻ ω, Φ (σ ω) ω * ENNReal.ofReal (Real.exp (σ ω * ((t - ϑ) *
      ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) - cgf id 𝔪 t + cgf id 𝔪 ϑ))) ∂P := by
  have hle : ∀ n : ℕ, MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance ≤ mΩ := fun n ↦ Measurable.comap_le (by fun_prop)
  have hσeq : ∀ n : ℕ, MeasurableSet[MeasurableSpace.comap
      (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance] {ω | σ ω = n} := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · convert (hσ 0).compl using 1; ext ω; simp
    · convert ((comap_past_mono X U (Nat.sub_le n 1)) _ (hσ (n - 1))).diff (hσ n) using 1
      ext ω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
  -- the change of measure on `𝓕_n`
  have hpast : ∀ (n : ℕ) (Φ : Ω → ℝ≥0∞), Measurable[MeasurableSpace.comap
      (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) inferInstance] Φ →
      ∫⁻ ω, Φ ω ∂Pt = ∫⁻ ω, Φ ω * ENNReal.ofReal (Real.exp (n * ((t - ϑ) *
        ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t + cgf id 𝔪 ϑ))) ∂P := by
    intro n Φ hΦ
    obtain ⟨φ, hφ, rfl⟩ := hΦ.exists_eq_measurable_comp
    have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) ht
    have := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) hϑ
    set f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp ((t - ϑ) * id x + cgf id 𝔪 ϑ -
      cgf id 𝔪 t)) with hf
    have hfm : Measurable f := by fun_prop
    have hdens : (𝔪.expFamily id ϑ).withDensity f = 𝔪.expFamily id t :=
      Measure.withDensity_expFamily ht hϑ
    have hsf : ∀ _ : Fin n, SigmaFinite ((𝔪.expFamily id ϑ).withDensity f) := fun _ ↦ by
      rw [hdens]; infer_instance
    -- the law of `(U, X_1, …, X_n)` under a measure of the model
    have hlaw : ∀ (s : ℝ) (Q : Measure Ω) [IsProbabilityMeasure Q],
        (∀ i, HasLaw (X i) (𝔪.expFamily id s) Q) → iIndepFun X Q →
        IndepFun U (fun ω i ↦ X i ω) Q → Q.map (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω)) =
          (Q.map U).prod (Measure.pi fun _ : Fin n ↦ 𝔪.expFamily id s) := by
      intro s Q _ hXQ hiQ hUQ
      have h1 : IndepFun U (fun ω (i : Fin n) ↦ X i ω) Q :=
        hUQ.comp (φ := id) (ψ := fun x : ℕ → ℝ ↦ fun i : Fin n ↦ x i) measurable_id (by fun_prop)
      rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 h1,
        ((hiQ.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hXQ i).map_eq]
    have hZm : Measurable fun ω ↦ (U ω, fun i : Fin n ↦ X i ω) := by fun_prop
    have hprod : ∀ ω, ∏ i : Fin n, f (X i ω) = ENNReal.ofReal (Real.exp (n * ((t - ϑ) *
        ((∑ i ∈ Finset.range n, X i ω) / n) - cgf id 𝔪 t + cgf id 𝔪 ϑ))) := by
      intro ω
      rw [hf, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
      congr 2
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (t - ϑ) * id (X i ω) + cgf id 𝔪 ϑ - cgf id 𝔪 t) n]
      simp only [id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · field_simp; ring
    calc ∫⁻ ω, φ (U ω, fun i : Fin n ↦ X i ω) ∂Pt
        = ∫⁻ z, φ z ∂(P.map U).prod (Measure.pi fun _ : Fin n ↦ 𝔪.expFamily id t) := by
          rw [← hUlaw, ← hlaw t Pt hXt hit hUt, lintegral_map hφ hZm]
      _ = ∫⁻ z, φ z * ∏ i, f (z.2 i) ∂(P.map U).prod
            (Measure.pi fun _ : Fin n ↦ 𝔪.expFamily id ϑ) := by
          rw [← hdens, TauCeti.pi_withDensity _ fun _ ↦ hfm,
            prod_withDensity_right (by fun_prop),
            lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ]
          exact lintegral_congr fun z ↦ mul_comm _ _
      _ = _ := by
          rw [← hlaw ϑ P hX hi hU, lintegral_map (by fun_prop) hZm]
          exact lintegral_congr fun ω ↦ by rw [hprod]; rfl
  -- the sum over the values of `σ`
  have hsum : ∀ (Q : Measure Ω) (F : Ω → ℝ≥0∞),
      ∫⁻ ω, F ω ∂Q = ∑' n, ∫⁻ ω in {ω | σ ω = n}, F ω ∂Q := by
    intro Q F
    rw [← lintegral_iUnion (fun n ↦ hle n _ (hσeq n)) fun i j hij ↦ Set.disjoint_left.2
      fun ω hi hj ↦ hij (hi.symm.trans hj), Set.iUnion_eq_univ_iff.2 fun ω ↦ ⟨σ ω, rfl⟩,
      Measure.restrict_univ]
  rw [hsum Pt, hsum P]
  refine tsum_congr fun n ↦ ?_
  have hn := hle n _ (hσeq n)
  rw [setLIntegral_congr_fun hn fun ω (hω : σ ω = n) ↦ by rw [hω], ← lintegral_indicator hn,
    hpast n _ ((hΦ n).indicator (hσeq n)), ← lintegral_indicator hn]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : σ ω = n <;> simp [hω]

open Real Set

/-- The likelihood ratios `n ((t - l) x - ψ(t) + ψ(l))`, `t ∈ [w₋, w₊]`, are at most their supremum,
and it is attained. -/
lemma glrWindow_attained {ψ : ℝ → ℝ} {wm wp : ℝ} (hw : wm ≤ wp) (hψ : ContinuousOn ψ (Icc wm wp))
    (n x l : ℝ) :
    (∀ t ∈ Icc wm wp, n * ((t - l) * x - ψ t + ψ l) ≤
      ⨆ t : Icc wm wp, n * ((t - l) * x - ψ t + ψ l)) ∧
    ∃ t ∈ Icc wm wp, n * ((t - l) * x - ψ t + ψ l) =
      ⨆ t : Icc wm wp, n * ((t - l) * x - ψ t + ψ l) := by
  have := (nonempty_Icc.2 hw).to_subtype
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hw)
    (f := fun t ↦ n * ((t - l) * x - ψ t + ψ l)) (by fun_prop)
  have hle := fun s hs ↦ le_ciSup (f := fun t : Icc wm wp ↦ n * ((t - l) * x - ψ t + ψ l))
    ⟨_, by rintro _ ⟨s, rfl⟩; exact hmax s.property⟩ ⟨s, hs⟩
  exact ⟨hle, t, ht, le_antisymm (hle t ht) (ciSup_le fun s ↦ hmax s.property)⟩

/-- **Wald's identities for the cost** (Steps 3 and 4 of the proof of [INC-P009, Lemma
`lem:mixture`(i)]): under `P_{ϑ - u}`, for a bounded time `σ ≤ n̄` with `{n < σ} ∈ 𝓕_n` and
`I(ϑ - u, ϑ) E[σ] ≤ L`, the sum of `δ |S_σ - σ ψ'(ϑ)|`, `0 ≤ δ ≤ u / L`, and of the log-likelihood
ratio `-u S_σ + σ (ψ(ϑ) - ψ(ϑ - u))` of `P_{ϑ - u}` against `P_ϑ` is at most an integrable variable
of expectation at most `L + 2 r + 1`, when `L ≥ 4 r`. -/
lemma exists_stopped_cost_bound (𝔪 : Measure ℝ) {ϑ u ub δ vm vp L : ℝ} (hu : 0 < u)
    (huub : u ≤ ub) (hW : Icc (ϑ - ub) ϑ ⊆ interior (integrableExpSet id 𝔪)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - ub) ϑ, vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - ub) ϑ, iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hL : 4 * (vp / vm) ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ ≤ u / L)
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id (ϑ - u)) P) (hXind : iIndepFun X P)
    (hU : IndepFun U (fun ω i ↦ X i ω) P) {σ : Ω → ℕ} (hσm : Measurable σ)
    (hσ : ∀ n : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance] {ω | n < σ ω}) {nbar : ℝ} (hσn : ∀ ω, (σ ω : ℝ) ≤ nbar)
    (hcost : (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
      ∫ ω, (σ ω : ℝ) ∂P ≤ L) :
    ∃ H : Ω → ℝ, Integrable H P ∧ ∫ ω, H ω ∂P ≤ L + 2 * (vp / vm) + 1 ∧
      ∀ ω, δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv (cgf id 𝔪) ϑ| +
        (-u * ∑ i ∈ Finset.range (σ ω), X i ω + σ ω * (cgf id 𝔪 ϑ - cgf id 𝔪 (ϑ - u))) ≤ H ω := by
  set ψ := cgf id 𝔪 with hψdef
  set s := ϑ - u with hs
  have hsW : s ∈ Icc (ϑ - ub) ϑ := ⟨by linarith, by linarith⟩
  have hϑW : ϑ ∈ Icc (ϑ - ub) ϑ := ⟨by linarith, le_rfl⟩
  have hvmp : vm ≤ vp := (hvmW ϑ hϑW).trans (hvpW ϑ hϑW)
  have hvp : 0 < vp := hvm.trans_le hvmp
  have hr1 : 1 ≤ vp / vm := (one_le_div hvm).2 hvmp
  have hL0 : 0 < L := by linarith
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - ub) ϑ) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  -- the divergence and the drift
  rw [Measure.toReal_klDiv_expFamily (hW hsW) (interior_subset (hW hϑW)), ← hψdef,
    show ϑ - s = u by rw [hs]; ring] at hcost
  set I := ψ ϑ - ψ s - deriv ψ s * u with hI
  have hT1 := sub_sub_deriv_mul_le hψa hvmW hvpW hsW hϑW
  have hT2 := sub_sub_deriv_mul_le hψa hvmW hvpW hϑW hsW
  rw [show ϑ - s = u by rw [hs]; ring] at hT1
  rw [show s - ϑ = -u by rw [hs]; ring] at hT2
  have hd0 : 0 ≤ deriv ψ ϑ - deriv ψ s := le_of_mul_le_mul_right
    (by nlinarith [hT1.1, hT2.1, mul_nonneg hvm.le (sq_nonneg u)]) hu
  have hd1 : deriv ψ ϑ - deriv ψ s ≤ vp * u :=
    le_of_mul_le_mul_right (by nlinarith [hT1.2, hT2.2]) hu
  -- Wald's identities for the centred steps
  set ξ : ℕ → Ω → ℝ := fun i ω ↦ X i ω - deriv ψ s with hξ
  have hX2 : ∀ i, MemLp (X i) 2 P := fun i ↦
    ((hX i).map_eq ▸ Measure.memLp_expFamily (hW hsW) 2 : MemLp id 2 (P.map (X i))).comp_of_map
      (hXm i).aemeasurable
  have hmean : ∀ i, ∫ ω, X i ω ∂P = deriv ψ s := fun i ↦ by
    rw [(hX i).integral_eq]; exact Measure.integral_expFamily (hW hsW)
  have hvar : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = iteratedDeriv 2 ψ s := fun i ↦ by
    rw [← Measure.variance_expFamily (hW hsW), ← (hX i).variance_eq,
      ProbabilityTheory.variance_eq_integral (hXm i).aemeasurable, hmean i]
  obtain ⟨hM2, hM0, hMsq⟩ := wald_centred (P := P) (ξ := ξ) (σ := σ) (N := ⌊nbar⌋₊)
    (comap_past_mono X U) (fun n ↦ Measurable.comap_le (by fun_prop))
    (fun i ↦ (measurable_past (Nat.lt_succ_self i)).sub_const _)
    (fun i ↦ ProbabilityTheory.indep_of_indep_of_le_right (indep_comap_past hXm hUm hXind hU i)
      ((comap_measurable (X i)).sub_const _).comap_le)
    (fun i ↦ (hX2 i).sub (memLp_const _))
    (fun i ↦ by
      rw [integral_sub ((hX2 i).integrable one_le_two) (integrable_const _), hmean i]; simp)
    hvar hσ (fun ω ↦ Nat.le_floor (hσn ω))
  set M : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range (σ ω), ξ i ω with hM
  have hMS : ∀ ω, ∑ i ∈ Finset.range (σ ω), X i ω = M ω + σ ω * deriv ψ s := fun ω ↦ by
    simp only [hM, hξ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  set Es := ∫ ω, (σ ω : ℝ) ∂P with hEs
  have hEs0 : 0 ≤ Es := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hσint : Integrable (fun ω ↦ (σ ω : ℝ)) P :=
    .of_bound (by fun_prop) nbar (ae_of_all _ fun ω ↦ by simpa using hσn ω)
  have hEsL : Es ≤ 2 * L / (vm * u ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hT1.1 hEs0]
  -- the pointwise bound
  set H : Ω → ℝ := fun ω ↦ 1 / 2 + δ ^ 2 / 2 * M ω ^ 2 + (-u * M ω) + (δ * (vp * u) + I) * σ ω
    with hH
  -- the expectation of the bound
  have hMsqi : Integrable (fun ω ↦ M ω ^ 2) P := hM2.integrable_sq
  have hMi : Integrable M P := hM2.integrable one_le_two
  have i1 : Integrable (fun ω ↦ 1 / 2 + δ ^ 2 / 2 * M ω ^ 2) P :=
    (integrable_const _).add (hMsqi.const_mul _)
  have i2 : Integrable (fun ω ↦ 1 / 2 + δ ^ 2 / 2 * M ω ^ 2 + (-u * M ω)) P :=
    i1.add (hMi.const_mul _)
  have hHi : Integrable H P := i2.add (hσint.const_mul _)
  have hHE : ∫ ω, H ω ∂P ≤ L + 2 * (vp / vm) + 1 := by
    have e : ∫ ω, H ω ∂P = 1 / 2 + δ ^ 2 / 2 * (iteratedDeriv 2 ψ s * Es) +
        (δ * (vp * u) + I) * Es := by
      simp only [hH]
      rw [integral_add i2 (hσint.const_mul _), integral_add i1 (hMi.const_mul _),
        integral_add (integrable_const _) (hMsqi.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, hM0, hMsq, ← hEs]
      simp
    rw [e]
    have b1 : δ ^ 2 / 2 * (iteratedDeriv 2 ψ s * Es) ≤ 1 / 4 := by
      have hv := hvpW s hsW
      have hv0 := hvm.le.trans (hvmW s hsW)
      calc _ ≤ (u / L) ^ 2 / 2 * (vp * (2 * L / (vm * u ^ 2))) := by gcongr
        _ = vp / vm / L := by field_simp
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have b2 : δ * (vp * u) * Es ≤ 2 * (vp / vm) := by
      calc δ * (vp * u) * Es ≤ u / L * (vp * u) * (2 * L / (vm * u ^ 2)) := by gcongr
        _ = 2 * (vp / vm) := by field_simp
    linarith
  refine ⟨H, hHi, hHE, fun ω ↦ ?_⟩
  set n := (σ ω : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set S := ∑ i ∈ Finset.range (σ ω), X i ω with hS
  have hSM : S = M ω + n * deriv ψ s := hMS ω
  have h2 : |S - n * deriv ψ ϑ| ≤ |M ω| + vp * u * n := by
    rw [show S - n * deriv ψ ϑ = M ω - n * (deriv ψ ϑ - deriv ψ s) by rw [hSM]; ring]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (mul_nonneg hn0 hd0), mul_comm]
    gcongr
  have h3 : δ * |M ω| ≤ 1 / 2 + δ ^ 2 / 2 * M ω ^ 2 := by
    nlinarith [sq_nonneg (δ * |M ω| - 1), sq_abs (M ω)]
  have h4 := mul_le_mul_of_nonneg_left h2 hδ0
  have h5 : -u * S + n * (ψ ϑ - ψ s) = -u * M ω + I * n := by rw [hSM, hI]; ring
  simp only [hH]
  linarith

/-- **The expected cost under an alternative** (Steps 3 and 4 of the proof of [INC-P009, Lemma
`lem:mixture`(i)]): under `P_{ϑ - u}`, for a bounded time `σ ≤ n̄` with `{n < σ} ∈ 𝓕_n` and
`I(ϑ - u, ϑ) E[σ] ≤ L`, `E[δ |S_σ - σ ψ'(ϑ)| + 𝒢_σ(ϑ)] ≤ L + 2 log (2 J(n̄)) + 2 + 2 r + 1` when
`0 ≤ δ ≤ u / L` and `L ≥ 4 r`; `𝒢` is the likelihood ratio on the window `[ϑ - ū, ϑ]`, `u ≤ ū`. -/
lemma lintegral_stopped_cost_le (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {ϑ u ub δ vm vp L : ℝ} (hu : 0 < u) (huub : u ≤ ub)
    (hW : Icc (ϑ - ub) ϑ ⊆ interior (integrableExpSet id 𝔪)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - ub) ϑ, vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - ub) ϑ, iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hL : 4 * (vp / vm) ≤ L) (hδ0 : 0 ≤ δ) (hδ : δ ≤ u / L)
    {Ω 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {U : Ω → 𝒰} (hXm : ∀ i, Measurable (X i)) (hUm : Measurable U)
    (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id (ϑ - u)) P) (hXind : iIndepFun X P)
    (hU : IndepFun U (fun ω i ↦ X i ω) P) {σ : Ω → ℕ} (hσm : Measurable σ)
    (hσ : ∀ n : ℕ, MeasurableSet[MeasurableSpace.comap (fun ω ↦ (U ω, fun i : Fin n ↦ X i ω))
      inferInstance] {ω | n < σ ω}) {nbar : ℝ} (hnbar : 1 ≤ nbar) (hσn : ∀ ω, (σ ω : ℝ) ≤ nbar)
    (hcost : (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
      ∫ ω, (σ ω : ℝ) ∂P ≤ L) :
    ∫⁻ ω, ENNReal.ofReal (δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv (cgf id 𝔪) ϑ| +
        ⨆ t : Icc (ϑ - ub) ϑ, (σ ω : ℝ) * ((t - ϑ) * ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) -
          cgf id 𝔪 t + cgf id 𝔪 ϑ)) ∂P ≤
      ENNReal.ofReal (L + (2 * log (2 * (⌊logb 2 nbar⌋₊ + 1)) + 2) + 2 * (vp / vm) + 1) := by
  obtain ⟨H, hHi, hHE, hHpt⟩ := exists_stopped_cost_bound 𝔪 hu huub hW hvm hvmW hvpW hL hδ0 hδ hXm
    hUm hX hXind hU hσm hσ hσn hcost
  set ψ := cgf id 𝔪 with hψdef
  set s := ϑ - u with hs
  have hsW : s ∈ Icc (ϑ - ub) ϑ := ⟨by linarith, by linarith⟩
  have hϑW : ϑ ∈ Icc (ϑ - ub) ϑ := ⟨by linarith, le_rfl⟩
  have hψa : AnalyticOnNhd ℝ ψ (Icc (ϑ - ub) ϑ) := fun t ht ↦
    ProbabilityTheory.analyticOnNhd_cgf t (hW ht)
  -- the expected maximum
  set g : Ω → ℝ≥0∞ := fun ω ↦ ⨆ (n : ℕ) (_ : (n : ℝ) ≤ nbar), ENNReal.ofReal
    (⨆ t : Icc (ϑ - ub) ϑ, n * ((t - s) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ s))
    with hg
  set k := 2 * log (2 * (⌊logb 2 nbar⌋₊ + 1)) + 2 with hk
  have hgk : ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal k :=
    (glr_window_expected_max 𝔪 h𝔪 (hW ⟨le_rfl, by linarith⟩) (hW hϑW) hsW.1 hsW.2 hX hXind
      hnbar).1
  have hk0 : 0 ≤ k := by
    have := log_nonneg (show 1 ≤ 2 * ((⌊logb 2 nbar⌋₊ : ℝ) + 1) by
      linarith [(Nat.cast_nonneg ⌊logb 2 nbar⌋₊ : (0 : ℝ) ≤ _)])
    linarith
  have hgm : Measurable g := by
    refine .iSup fun n ↦ .iSup fun _ ↦ ENNReal.measurable_ofReal.comp ?_
    exact (measurable_iSup_glrWindow hψa.continuousOn n s).comp (by fun_prop)
  have hgtop : ∫⁻ ω, g ω ∂P ≠ ∞ := (hgk.trans_lt ENNReal.ofReal_lt_top).ne
  have hgint : Integrable (fun ω ↦ (g ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hgtop
  have hgE : ∫ ω, (g ω).toReal ∂P ≤ k := by
    rw [integral_toReal hgm.aemeasurable (ae_lt_top hgm hgtop)]
    exact ENNReal.toReal_le_of_le_ofReal hk0 hgk
  -- the pointwise bound
  have hne : Nonempty (Icc (ϑ - ub) ϑ) := ⟨⟨ϑ, hϑW⟩⟩
  have hG0 : ∀ ω, 0 ≤ ⨆ t : Icc (ϑ - ub) ϑ, (σ ω : ℝ) *
      ((t - ϑ) * ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) - ψ t + ψ ϑ) := fun ω ↦ by
    simpa using (glrWindow_attained hϑW.1 hψa.continuousOn (σ ω : ℝ)
      ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) ϑ).1 ϑ hϑW
  have hpt : ∀ᵐ ω ∂P, δ * |∑ i ∈ Finset.range (σ ω), X i ω - σ ω * deriv ψ ϑ| +
      (⨆ t : Icc (ϑ - ub) ϑ, (σ ω : ℝ) * ((t - ϑ) *
        ((∑ i ∈ Finset.range (σ ω), X i ω) / σ ω) - ψ t + ψ ϑ)) ≤ H ω + (g ω).toReal := by
    filter_upwards [ae_lt_top hgm hgtop] with ω hω
    set n := (σ ω : ℝ) with hn
    set S := ∑ i ∈ Finset.range (σ ω), X i ω with hS
    have hnS : n * (S / n) = S :=
      mul_div_cancel_of_imp' fun h ↦ by simp [hS, Nat.cast_eq_zero.1 (hn ▸ h)]
    have h5 : (⨆ t : Icc (ϑ - ub) ϑ, n * ((t - ϑ) * (S / n) - ψ t + ψ ϑ)) ≤
        (-u * S + n * (ψ ϑ - ψ s)) + (g ω).toReal := by
      refine ciSup_le fun t ↦ ?_
      have h6 : n * ((t - s) * (S / n) - ψ t + ψ s) ≤ (g ω).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ((ENNReal.ofReal_le_ofReal
          ((glrWindow_attained hϑW.1 hψa.continuousOn n (S / n) s).1 t t.property)).trans
            (le_iSup₂_of_le (σ ω) (hσn ω) le_rfl))
      have h8 : n * ((t - ϑ) * (S / n) - ψ t + ψ ϑ) = -u * (n * (S / n)) +
          n * (ψ ϑ - ψ s) + n * ((t - s) * (S / n) - ψ t + ψ s) := by rw [hs]; ring
      rw [h8, hnS]
      linarith
    linarith [hHpt ω]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (H ω + (g ω).toReal) ∂P :=
        lintegral_mono_ae (hpt.mono fun ω h ↦ ENNReal.ofReal_le_ofReal h)
    _ = ENNReal.ofReal (∫ ω, (H ω + (g ω).toReal) ∂P) := by
        refine (ofReal_integral_eq_lintegral_ofReal (hHi.add hgint) (hpt.mono fun ω h ↦ ?_)).symm
        exact (add_nonneg (mul_nonneg hδ0 (abs_nonneg _)) (hG0 ω)).trans h
    _ ≤ ENNReal.ofReal (L + k + 2 * (vp / vm) + 1) := by
        rw [integral_add hHi hgint]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Incognita.P009
