/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ConditionalExpectation
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Martingale
public import TauCeti.Probability.Martingale.ContinuousStopping
public import TauCeti.Probability.Martingale.MaximalInequality.L2
public import TauCeti.Probability.Independence.Sup

/-! # P001, `lem:timechange`: time-change errors

The proof of the frozen statement `Incognita.Statements.P001.timechange_errors`, following the
paper. In the setting of Lemma `lem:skor` (a Brownian motion `B`, the filtration
`𝔅_u = σ(V_j) ∨ σ(B(v) : v ≤ u)`, stopping times `0 = ρ_0 ≤ ρ_1 ≤ ⋯` with i.i.d. increments,
`E ρ_1 = 1`, `v = Var ρ_1`):

* (i) `ρ_n - n = ∑_{j < n} (D_j - 1)`, `D_j = ρ_{j+1} - ρ_j`, is a martingale for its natural
  filtration (`martingale_sum_sub_one`), with `E[(ρ_T - T)²] = T v` (`integral_sq_sum_sub`), and
  Tau Ceti's Doob `L²` inequality bounds its running maximum (`lintegral_iSup_sq_le`);
* (ii) `B` is a Brownian motion relative to `𝔅` (`isFilteredPreBrownianReal_skorokhod`). Wald's
  identity `E[(B_τ - B_σ)²] = E[τ] - E[σ]` holds for stopping times `σ ≤ τ ≤ T`
  (`integral_sq_stoppedValue_sub`, from Tau Ceti's bounded optional sampling of `B` and `B² - t`),
  and for `σ` bounded and `τ` integrable and almost surely finite
  (`integral_sq_stoppedValue_sub_of_integrable`: by Fatou's lemma along `τ ∧ n`, instead of the
  paper's `L²`-bounded stopped martingale). With `σ = ρ_T ∧ T` and `τ = ρ_T ∨ T` it gives the
  equality of (ii); the bound is Cauchy–Schwarz, `(E|ρ_T - T|)² ≤ E[(ρ_T - T)²] = T v`.

## Main statements

* `Incognita.P001.timechange_errors` [INC-P001, Lemma `lem:timechange`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability

open scoped NNReal ENNReal Topology

namespace Incognita.P001

section Filtration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- In the setting of [INC-P001, Lemma `lem:skor`], `B` is a Brownian motion relative to the
filtration `𝔅_u = σ(V_j : j ≥ 1) ∨ σ(B(v) : v ≤ u)`: the variables `V_j`, independent of `B`, do not
spoil the independence of the increments from the past. -/
lemma isFilteredPreBrownianReal_skorokhod (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (V : ℕ → Ω → ℝ) (hVm : ∀ j, Measurable (V j))
    (hVB : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P) (𝔅 : Filtration ℝ≥0 mΩ)
    (h𝔅 : ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance) :
    IsFilteredPreBrownianReal 𝔅 B P := by
  have hmeas : ∀ t, StronglyMeasurable (B t) := fun t ↦ (hBm t).stronglyMeasurable
  have hnat := hB.isFilteredPreBrownianReal_natural hmeas
  have hnat_eq : ∀ u, Filtration.natural B hmeas u =
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance := fun _ ↦ rfl
  have hVle : (⨆ j, MeasurableSpace.comap (V j) inferInstance) ≤ mΩ :=
    iSup_le fun j ↦ (hVm j).comap_le
  have hBle : MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.2 hBm).comap_le
  have hVB' : Indep (⨆ j, MeasurableSpace.comap (V j) inferInstance)
      (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) P := by
    rw [← MeasurableSpace.comap_process_pi]
    exact (IndepFun_iff_Indep _ _ _).1 hVB
  refine ⟨hB, fun u ↦ ?_, fun s t hst ↦ ?_⟩
  · rw [h𝔅 u]
    exact Measurable.of_comap_le ((le_iSup₂ (f := fun v (_ : v ≤ u) ↦
      MeasurableSpace.comap (B v) inferInstance) u le_rfl).trans le_sup_right)
  · rw [h𝔅 s, sup_comm, ← hnat_eq]
    have h₁ : Indep (Filtration.natural B hmeas s)
        (MeasurableSpace.comap (B t - B s) inferInstance) P := (hnat.indep_sub hst).symm
    have hsub : Filtration.natural B hmeas s ⊔ MeasurableSpace.comap (B t - B s) inferInstance ≤
        MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
      rw [MeasurableSpace.comap_process_pi]
      refine sup_le (iSup₂_le fun v _ ↦ le_iSup (fun t ↦ MeasurableSpace.comap (B t) _) v) ?_
      refine Measurable.comap_le ?_
      exact (Measurable.of_comap_le (le_iSup (fun t ↦ MeasurableSpace.comap (B t) _) t)).sub
        (Measurable.of_comap_le (le_iSup (fun t ↦ MeasurableSpace.comap (B t) _) s))
    have h₂ := indep_of_indep_of_le_right hVB' hsub
    exact (h₁.sup_left h₂ ((Filtration.natural B hmeas).le s) hVle
      ((hBm t).sub (hBm s)).comap_le).symm

end Filtration

section Wald

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- The real value `(τ ω).untopA` of a stopping time is measurable. -/
lemma measurable_untopA_real {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω ↦ ((τ ω).untopA : ℝ) :=
  (WithTop.measurable_untopA.comp hτ.measurable').coe_nnreal_real

/-- Optional sampling of a continuous martingale at a bounded stopping time (Tau Ceti's bounded
optional sampling on a raw filtration): `M_τ` is integrable with the mean of `M_T`. -/
lemma integral_stoppedValue_eq {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    Integrable (stoppedValue M τ) P ∧ ∫ ω, stoppedValue M τ ω ∂P = ∫ ω, M T ω ∂P := by
  have h := hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc)
    (ae_of_all _ fun ω ↦ (hMc ω).isRightContinuous) hτ hb
  exact ⟨integrable_condExp.congr h.symm,
    by rw [integral_congr_ae h, integral_condExp hτ.measurableSpace_le]⟩

/-- **Wald's second identity at a bounded stopping time**: `E[W_τ²] = E[τ]`, from optional sampling
of the martingale `W_t² - t`. -/
lemma integral_stoppedValue_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    Integrable (fun ω ↦ stoppedValue W τ ω ^ 2) P ∧
      ∫ ω, stoppedValue W τ ω ^ 2 ∂P = ∫ ω, ((τ ω).untopA : ℝ) ∂P := by
  have hNc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω ^ 2 - (t : ℝ) := fun ω ↦ by
    have := hWc ω
    fun_prop
  obtain ⟨hi, he⟩ := integral_stoppedValue_eq hW.martingale_sq_sub hNc hτ hb
  have hτb : ∀ ω, ((τ ω).untopA : ℝ) ≤ T := fun ω ↦ NNReal.coe_le_coe.2 (WithTop.untopA_le (hb ω))
  have hτi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
    Integrable.of_bound (measurable_untopA_real hτ).aestronglyMeasurable T
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
        exact hτb ω)
  have hsv : stoppedValue (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) τ =
      fun ω ↦ stoppedValue W τ ω ^ 2 - ((τ ω).untopA : ℝ) := rfl
  rw [hsv] at hi he
  have hsq : Integrable (fun ω ↦ stoppedValue W τ ω ^ 2) P :=
    (hi.add hτi).congr (ae_of_all _ fun ω ↦ by simp)
  refine ⟨hsq, ?_⟩
  have h0 : ∫ ω, (W T ω ^ 2 - (T : ℝ)) ∂P = 0 := by
    rw [integral_sub (hW.memLp_eval T (p := 2) (by simp)).integrable_sq (integrable_const _),
      hW.toIsPreBrownianReal.integral_sq_eval T, integral_const]
    simp
  rw [integral_sub hsq hτi, h0] at he
  linarith

/-- The value of a continuous filtered Brownian motion at a bounded stopping time is square
integrable. -/
lemma memLp_stoppedValue (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) : MemLp (stoppedValue W τ) 2 P := by
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  refine (memLp_two_iff_integrable_sq ?_).2 (integral_stoppedValue_sq hW hWc hτ hb).1
  exact ((measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable

/-- `E[W_σ W_τ] = E[W_σ²]` for stopping times `σ ≤ τ ≤ T`: by optional sampling,
`W_σ = E[W_τ | ℱ_σ]`. -/
lemma integral_stoppedValue_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hle : σ ≤ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, stoppedValue W σ ω * stoppedValue W τ ω ∂P = ∫ ω, stoppedValue W σ ω ^ 2 ∂P := by
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have h := hW.martingale.stoppedValue_ae_eq_condExp_of_le_of_ae_isRightContinuous hprog
    (ae_of_all _ fun ω ↦ (hWc ω).isRightContinuous) hτ hσ hle hb
  have hσb : ∀ ω, σ ω ≤ T := fun ω ↦ (hle ω).trans (hb ω)
  have hLσ := memLp_stoppedValue hW hWc hσ hσb
  have hLτ := memLp_stoppedValue hW hWc hτ hb
  have hm : StronglyMeasurable[hσ.measurableSpace] (stoppedValue W σ) :=
    (measurable_stoppedValue hprog hσ).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hm (hLσ.integrable_mul hLτ)
    (hLτ.integrable one_le_two)
  calc ∫ ω, stoppedValue W σ ω * stoppedValue W τ ω ∂P
      = ∫ ω, (P[stoppedValue W σ * stoppedValue W τ | hσ.measurableSpace]) ω ∂P :=
        (integral_condExp hσ.measurableSpace_le).symm
    _ = ∫ ω, stoppedValue W σ ω * stoppedValue W σ ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, h] with ω h1 h2
        rw [h1, Pi.mul_apply, ← h2]
    _ = ∫ ω, stoppedValue W σ ω ^ 2 ∂P := by simp_rw [sq]

/-- **Wald's identity for an increment between bounded stopping times**: for stopping times
`σ ≤ τ ≤ T`, `E[(W_τ - W_σ)²] = E[τ] - E[σ]`. -/
lemma integral_sq_stoppedValue_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hle : σ ≤ τ) {T : ℝ≥0} (hb : ∀ ω, τ ω ≤ T) :
    ∫ ω, (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2 ∂P =
      ∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((σ ω).untopA : ℝ) ∂P := by
  have hσb : ∀ ω, σ ω ≤ T := fun ω ↦ (hle ω).trans (hb ω)
  obtain ⟨hτi, hτe⟩ := integral_stoppedValue_sq hW hWc hτ hb
  obtain ⟨hσi, hσe⟩ := integral_stoppedValue_sq hW hWc hσ hσb
  have hmul := integral_stoppedValue_mul hW hWc hσ hτ hle hb
  have hpi : Integrable (fun ω ↦ stoppedValue W σ ω * stoppedValue W τ ω) P :=
    (memLp_stoppedValue hW hWc hσ hσb).integrable_mul (memLp_stoppedValue hW hWc hτ hb)
  have hexp : ∀ ω, (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2 =
      stoppedValue W τ ω ^ 2 - 2 * (stoppedValue W σ ω * stoppedValue W τ ω) +
        stoppedValue W σ ω ^ 2 := fun ω ↦ by ring
  simp_rw [hexp]
  rw [integral_add _ hσi, integral_sub hτi (hpi.const_mul 2), integral_const_mul, hmul, hτe, hσe]
  · ring
  · exact hτi.sub (hpi.const_mul 2)

omit [IsProbabilityMeasure P] in
/-- Fatou's lemma for squares of variables that are eventually equal to their limit: if
`E[f_n²] = a_n → l`, then `g²` is integrable and `E[g²] ≤ l`. -/
lemma integrable_sq_of_eventually_eq {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {a : ℕ → ℝ} {l : ℝ}
    (hg : AEStronglyMeasurable g P) (hf : ∀ n, AEMeasurable (f n) P)
    (hfg : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω = g ω)
    (hfi : ∀ᶠ n in atTop, Integrable (fun ω ↦ f n ω ^ 2) P)
    (ha : ∀ᶠ n in atTop, ∫ ω, f n ω ^ 2 ∂P = a n) (hal : Tendsto a atTop (𝓝 l)) :
    Integrable (fun ω ↦ g ω ^ 2) P ∧ ∫ ω, g ω ^ 2 ∂P ≤ l := by
  have hlin : ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P ≤ ENNReal.ofReal l := by
    calc ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (f n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae (hfg.mono fun ω h ↦ ?_)
          refine (Tendsto.liminf_eq ?_).symm
          exact tendsto_const_nhds.congr' (h.mono fun n hn ↦ by simp only [hn])
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (f n ω ^ 2) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦ ((hf n).pow_const 2).ennreal_ofReal
      _ = ENNReal.ofReal l := by
          refine Tendsto.liminf_eq ?_
          refine (ENNReal.tendsto_ofReal hal).congr' ?_
          filter_upwards [hfi, ha] with n hi hn
          rw [← hn, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ sq_nonneg _)]
  have hgi : Integrable (fun ω ↦ g ω ^ 2) P :=
    ⟨hg.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hl : 0 ≤ l := ge_of_tendsto hal (by
    filter_upwards [ha] with n hn
    rw [← hn]
    exact integral_nonneg fun ω ↦ sq_nonneg _)
  refine ⟨hgi, (ENNReal.ofReal_le_ofReal_iff hl).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun ω ↦ sq_nonneg _)]
  exact hlin

/-- `(x - d)² ≤ (1 + 1/k) x² + (1 + k) d²` for `k > 0`. -/
lemma sq_sub_le_add (x d : ℝ) {k : ℝ} (hk : 0 < k) :
    (x - d) ^ 2 ≤ (1 + 1 / k) * x ^ 2 + (1 + k) * d ^ 2 := by
  have h := div_nonneg (sq_nonneg (x + k * d)) hk.le
  have e : (1 + 1 / k) * x ^ 2 + (1 + k) * d ^ 2 - (x - d) ^ 2 = (x + k * d) ^ 2 / k := by
    field_simp
    ring
  linarith

/-- **Wald's identity for an increment, unbounded**: for stopping times `σ ≤ τ`, `σ` bounded and
`τ` almost surely finite with `E[τ] < ∞`, `E[(W_τ - W_σ)²] = E[τ] - E[σ]`. The stopped values
`W_{τ ∧ n}` are eventually `W_τ`; Fatou's lemma bounds `E[(W_τ - W_σ)²]` and
`E[(W_τ - W_{τ ∧ n})²] ≤ E[τ] - E[τ ∧ n] → 0` by the bounded identity, and the second bound gives
the reverse inequality. -/
lemma integral_sq_stoppedValue_sub_of_integrable (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hle : σ ≤ τ) {T₀ : ℕ} (hσb : ∀ ω, σ ω ≤ ((T₀ : ℝ≥0) : WithTop ℝ≥0))
    (hτfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hτi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P) :
    Integrable (fun ω ↦ (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2) P ∧
      ∫ ω, (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2 ∂P =
        ∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((σ ω).untopA : ℝ) ∂P := by
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hsvm : ∀ {ρ : Ω → WithTop ℝ≥0}, IsStoppingTime ℱ ρ → Measurable (stoppedValue W ρ) :=
    fun hρ ↦ (measurable_stoppedValue hprog hρ).mono hρ.measurableSpace_le le_rfl
  set τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) with hτn_def
  have hτn : ∀ n, IsStoppingTime ℱ (τn n) := fun n ↦ hτ.min_const (n : ℝ≥0)
  have hτnb : ∀ n ω, τn n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := fun n ω ↦ min_le_right _ _
  have hτmono : ∀ {m n : ℕ}, m ≤ n → τn m ≤ τn n := fun hmn ω ↦
    min_le_min_left _ (WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn))
  have hστn : ∀ n, T₀ ≤ n → σ ≤ τn n := fun n hn ω ↦
    le_min (hle ω) ((hσb ω).trans (by exact_mod_cast hn))
  have hev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, τn n ω = τ ω := by
    filter_upwards [hτfin] with ω hω
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hω
    obtain ⟨N, hN⟩ := exists_nat_ge a
    filter_upwards [eventually_ge_atTop N] with n hn
    refine min_eq_left ?_
    rw [← ha]
    exact WithTop.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
  have hsv : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, stoppedValue W (τn n) ω = stoppedValue W τ ω :=
    hev.mono fun ω h ↦ h.mono fun n hn ↦ by simp only [stoppedValue, hn]
  have hTint : Tendsto (fun n ↦ ∫ ω, ((τn n ω).untopA : ℝ) ∂P) atTop
      (𝓝 (∫ ω, ((τ ω).untopA : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ((τ ω).untopA : ℝ))
      (fun n ↦ (measurable_untopA_real (hτn n)).aestronglyMeasurable) hτi (fun n ↦ ?_) ?_
    · filter_upwards [hτfin] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hω
      simp only [hτn_def, ← ha, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
      exact_mod_cast min_le_left _ _
    · filter_upwards [hev] with ω h
      exact tendsto_const_nhds.congr' (h.mono fun n hn ↦ by simp only [hn])
  -- the upper bound, by Fatou
  obtain ⟨hXi, hXle⟩ := integrable_sq_of_eventually_eq
    (f := fun n ω ↦ stoppedValue W (τn n) ω - stoppedValue W σ ω)
    (g := fun ω ↦ stoppedValue W τ ω - stoppedValue W σ ω)
    (a := fun n ↦ ∫ ω, ((τn n ω).untopA : ℝ) ∂P - ∫ ω, ((σ ω).untopA : ℝ) ∂P)
    ((hsvm hτ).sub (hsvm hσ)).aestronglyMeasurable
    (fun n ↦ ((hsvm (hτn n)).sub (hsvm hσ)).aemeasurable)
    (hsv.mono fun ω h ↦ h.mono fun n hn ↦ by simp only [hn])
    (by
      filter_upwards [eventually_ge_atTop T₀] with n hn
      exact ((memLp_stoppedValue hW hWc (hτn n) (hτnb n)).sub
        (memLp_stoppedValue hW hWc hσ fun ω ↦ (hστn n hn ω).trans (hτnb n ω))).integrable_sq)
    (by
      filter_upwards [eventually_ge_atTop T₀] with n hn
      exact integral_sq_stoppedValue_sub hW hWc hσ (hτn n) (hστn n hn) (hτnb n))
    (hTint.sub_const _)
  refine ⟨hXi, le_antisymm hXle ?_⟩
  -- the remainders `E[(W_τ - W_{τ ∧ n})²] ≤ E[τ] - E[τ ∧ n]`
  have hrem : ∀ n, Integrable (fun ω ↦ (stoppedValue W τ ω - stoppedValue W (τn n) ω) ^ 2) P ∧
      ∫ ω, (stoppedValue W τ ω - stoppedValue W (τn n) ω) ^ 2 ∂P ≤
        ∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((τn n ω).untopA : ℝ) ∂P := fun n ↦
    integrable_sq_of_eventually_eq
      (f := fun m ω ↦ stoppedValue W (τn m) ω - stoppedValue W (τn n) ω)
      (g := fun ω ↦ stoppedValue W τ ω - stoppedValue W (τn n) ω)
      (a := fun m ↦ ∫ ω, ((τn m ω).untopA : ℝ) ∂P - ∫ ω, ((τn n ω).untopA : ℝ) ∂P)
      ((hsvm hτ).sub (hsvm (hτn n))).aestronglyMeasurable
      (fun m ↦ ((hsvm (hτn m)).sub (hsvm (hτn n))).aemeasurable)
      (hsv.mono fun ω h ↦ h.mono fun m hm ↦ by simp only [hm])
      (by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact ((memLp_stoppedValue hW hWc (hτn m) (hτnb m)).sub
          (memLp_stoppedValue hW hWc (hτn n) fun ω ↦
            (hτmono hm ω).trans (hτnb m ω))).integrable_sq)
      (by
        filter_upwards [eventually_ge_atTop n] with m hm
        exact integral_sq_stoppedValue_sub hW hWc (hτn n) (hτn m) (hτmono hm) (hτnb m))
      (hTint.sub_const _)
  -- the lower bound
  set c := ∫ ω, (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2 ∂P
  have hk : ∀ k : ℕ, ∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((σ ω).untopA : ℝ) ∂P ≤
      (1 + 1 / ((k : ℝ) + 1)) * c := by
    intro k
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlim : Tendsto (fun n ↦ (1 + 1 / ((k : ℝ) + 1)) * c + (1 + ((k : ℝ) + 1)) *
        (∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((τn n ω).untopA : ℝ) ∂P)) atTop
        (𝓝 ((1 + 1 / ((k : ℝ) + 1)) * c + (1 + ((k : ℝ) + 1)) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      simpa using (tendsto_const_nhds (x := ∫ ω, ((τ ω).untopA : ℝ) ∂P)).sub hTint
    rw [mul_zero, add_zero] at hlim
    refine le_of_tendsto_of_tendsto (hTint.sub_const _) hlim ?_
    filter_upwards [eventually_ge_atTop T₀] with n hn
    obtain ⟨hdi, hdle⟩ := hrem n
    have hYi := ((memLp_stoppedValue hW hWc (hτn n) (hτnb n)).sub
      (memLp_stoppedValue hW hWc hσ fun ω ↦ (hστn n hn ω).trans (hτnb n ω))).integrable_sq
    rw [← integral_sq_stoppedValue_sub hW hWc hσ (hτn n) (hστn n hn) (hτnb n)]
    calc ∫ ω, (stoppedValue W (τn n) ω - stoppedValue W σ ω) ^ 2 ∂P
        ≤ ∫ ω, ((1 + 1 / ((k : ℝ) + 1)) *
            (stoppedValue W τ ω - stoppedValue W σ ω) ^ 2 + (1 + ((k : ℝ) + 1)) *
            (stoppedValue W τ ω - stoppedValue W (τn n) ω) ^ 2) ∂P := by
          refine integral_mono hYi ((hXi.const_mul _).add (hdi.const_mul _)) fun ω ↦ ?_
          have := sq_sub_le_add (stoppedValue W τ ω - stoppedValue W σ ω)
            (stoppedValue W τ ω - stoppedValue W (τn n) ω) hk0
          simp only at this ⊢
          convert this using 2
          ring
      _ = (1 + 1 / ((k : ℝ) + 1)) * c + (1 + ((k : ℝ) + 1)) *
            ∫ ω, (stoppedValue W τ ω - stoppedValue W (τn n) ω) ^ 2 ∂P := by
          rw [integral_add (hXi.const_mul _) (hdi.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by gcongr
  have hlim : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) * c) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const c
  exact ge_of_tendsto' hlim hk

end Wald

section RandomWalk

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {D : ℕ → Ω → ℝ}

/-- The partial sums `S_n = ∑_{j < n} (D_j - 1)` of i.i.d. variables of mean `1` form a martingale
for their natural filtration. -/
lemma martingale_sum_sub_one (hDm : ∀ j, Measurable (D j)) (hDi : iIndepFun D P)
    (hDd : ∀ j, IdentDistrib (D j) (D 0) P P) (hD1 : Integrable (D 0) P)
    (hDmean : ∫ ω, D 0 ω ∂P = 1) :
    Martingale (fun n ω ↦ ∑ j ∈ Finset.range n, (D j ω - 1))
      (Filtration.natural (fun n ω ↦ ∑ j ∈ Finset.range n, (D j ω - 1))
        fun _ ↦ (Finset.measurable_sum _ fun j _ ↦ (hDm j).sub_const 1).stronglyMeasurable) P := by
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, (D j ω - 1)
  have hSm : ∀ n, StronglyMeasurable (S n) :=
    fun n ↦ (Finset.measurable_sum _ fun j _ ↦ (hDm j).sub_const 1).stronglyMeasurable
  have hint : ∀ j, Integrable (D j) P := fun j ↦ (hDd j).integrable_iff.2 hD1
  have hmean : ∀ j, ∫ ω, (D j ω - 1) ∂P = 0 := fun j ↦ by
    rw [integral_sub (hint j) (integrable_const _), (hDd j).integral_eq, hDmean]
    simp
  refine martingale_of_condExp_sub_eq_zero_nat (Filtration.stronglyAdapted_natural hSm)
    (fun n ↦ integrable_finsetSum _ fun j _ ↦ (hint j).sub (integrable_const _)) fun i ↦ ?_
  have hdiff : S (i + 1) - S i = fun ω ↦ D i ω - 1 := by
    funext ω
    simp only [S, Pi.sub_apply, Finset.sum_range_succ]
    ring
  rw [hdiff]
  -- the past `σ(S_0, …, S_i)` is generated by `D_0, …, D_{i-1}`
  set Tup : Ω → (Finset.range i → ℝ) := fun ω k ↦ D k ω
  have hpast : Filtration.natural S hSm i ≤ MeasurableSpace.comap Tup inferInstance := by
    refine iSup₂_le fun _ hn ↦ Measurable.comap_le ?_
    refine Finset.measurable_sum _ fun j hj ↦ Measurable.sub_const ?_ 1
    have hji : j ∈ Finset.range i := Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hn)
    exact (measurable_pi_apply (⟨j, hji⟩ : Finset.range i)).comp (comap_measurable Tup)
  have hind := hDi.indepFun_finset {i} (Finset.range i) (by simp) hDm
  have hind' : Indep (MeasurableSpace.comap (fun ω ↦ D i ω - 1) inferInstance)
      (Filtration.natural S hSm i) P := by
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left
      ((IndepFun_iff_Indep _ _ _).1 hind) ?_) hpast
    refine Measurable.comap_le (Measurable.sub_const ?_ 1)
    exact (measurable_pi_apply (X := fun _ : ({i} : Finset ℕ) ↦ ℝ)
      ⟨i, Finset.mem_singleton_self i⟩).comp (comap_measurable _)
  have h := condExp_indep_eq ((hDm i).sub_const 1).comap_le ((Filtration.natural S hSm).le i)
    (comap_measurable fun ω ↦ D i ω - 1).stronglyMeasurable hind'
  refine h.trans (ae_of_all _ fun ω ↦ ?_)
  simp [hmean i]

/-- The second moment of the centred walk: `E[(∑_{j < T} D_j - T)²] = T Var(D_0)`. -/
lemma integral_sq_sum_sub (hDm : ∀ j, Measurable (D j)) (hDi : iIndepFun D P)
    (hDd : ∀ j, IdentDistrib (D j) (D 0) P P) (hD2 : MemLp (D 0) 2 P)
    (hDmean : ∫ ω, D 0 ω ∂P = 1) (T : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range T, (D j ω - 1)) ^ 2 ∂P = T * variance (D 0) P := by
  have hL : ∀ j, MemLp (fun ω ↦ D j ω - 1) 2 P := fun j ↦
    ((hDd j).memLp_iff.2 hD2).sub (memLp_const 1)
  have hint : ∀ j, Integrable (D j) P := fun j ↦
    (hDd j).integrable_iff.2 (hD2.integrable one_le_two)
  have hmean : ∀ j, ∫ ω, (D j ω - 1) ∂P = 0 := fun j ↦ by
    rw [integral_sub (hint j) (integrable_const _), (hDd j).integral_eq, hDmean]
    simp
  have hvar := IndepFun.variance_sum (μ := P) (X := fun j ω ↦ D j ω - 1)
    (s := Finset.range T) (fun j _ ↦ hL j) fun j _ k _ hjk ↦
      (hDi.indepFun hjk).comp (measurable_id.sub_const 1) (measurable_id.sub_const 1)
  have hsum : (∑ j ∈ Finset.range T, fun ω ↦ D j ω - 1) =
      fun ω ↦ ∑ j ∈ Finset.range T, (D j ω - 1) := by
    funext ω
    simp
  rw [hsum] at hvar
  have hmean0 : ∫ ω, ∑ j ∈ Finset.range T, (D j ω - 1) ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ hL j |>.integrable one_le_two]
    simp [hmean]
  rw [variance_eq_integral (Finset.measurable_sum _ fun j _ ↦
    (hDm j).sub_const 1).aemeasurable, hmean0] at hvar
  simp only [sub_zero] at hvar
  rw [hvar]
  simp only [variance_sub_const (hDm _).aestronglyMeasurable, (hDd _).variance_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Doob's `L²` inequality for the centred walk** [INC-P001, Lemma `lem:timechange`(i)]:
`E[max_{n ≤ T} (∑_{j < n} D_j - n)²] ≤ 4 T Var(D_0)` for i.i.d. square integrable `D_j` of mean `1`
(the walk `ρ_n - n` of the lemma). -/
lemma lintegral_iSup_sq_le (hDm : ∀ j, Measurable (D j)) (hDi : iIndepFun D P)
    (hDd : ∀ j, IdentDistrib (D j) (D 0) P P) (hD2 : MemLp (D 0) 2 P)
    (hDmean : ∫ ω, D 0 ω ∂P = 1) (T : ℕ) :
    ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal ((∑ j ∈ Finset.range n, (D j ω - 1)) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * T * variance (D 0) P) := by
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, (D j ω - 1)
  have hS := martingale_sum_sub_one hDm hDi hDd (hD2.integrable one_le_two) hDmean
  have hL : ∀ n, MemLp (S n) 2 P := fun n ↦ memLp_finsetSum _ fun j _ ↦
    ((hDd j).memLp_iff.2 hD2).sub (memLp_const 1)
  have hdoob := hS.integral_sq_partialSups_norm_le T (hL T)
  set M : Ω → ℝ := partialSups (fun k ω ↦ ‖S k ω‖) T
  have hMi : Integrable (fun ω ↦ M ω ^ 2) P :=
    (MemLp.partialSups (f := fun k ω ↦ ‖S k ω‖) fun j _ ↦ (hL j).norm).integrable_sq
  have hle : ∀ ω, ⨆ n ≤ T, ENNReal.ofReal (S n ω ^ 2) ≤ ENNReal.ofReal (M ω ^ 2) := fun ω ↦
    iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (by
      rw [← sq_abs (S n ω)]
      have h1 : |S n ω| ≤ M ω := by
        have := le_partialSups_of_le (fun k ↦ ‖S k ω‖) hn
        simpa [M, Pi.partialSups_apply, Real.norm_eq_abs] using this
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
  calc ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal (S n ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (M ω ^ 2) ∂P := lintegral_mono hle
    _ = ENNReal.ofReal (∫ ω, M ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hMi (ae_of_all _ fun ω ↦ sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (4 * T * variance (D 0) P) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := integral_sq_sum_sub hDm hDi hDd hD2 hDmean T
        calc ∫ ω, M ω ^ 2 ∂P ≤ 4 * ∫ ω, ‖S T ω‖ ^ 2 ∂P := hdoob
          _ = 4 * ∫ ω, (∑ j ∈ Finset.range T, (D j ω - 1)) ^ 2 ∂P := by
              simp only [Real.norm_eq_abs, sq_abs, S]
          _ = 4 * T * variance (D 0) P := by rw [h2]; ring

end RandomWalk

section Main

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The telescoping identity `∑_{j < n} ((ρ_{j+1} - ρ_j) - 1) = ρ_n - n` for `ρ_0 = 0`. -/
lemma sum_range_untopA_sub (ρ : ℕ → Ω → WithTop ℝ≥0) (hρ0 : ∀ ω, ρ 0 ω = 0) (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.range n, ((((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ)) - 1) =
      ((ρ n ω).untopA : ℝ) - n := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ ((ρ j ω).untopA : ℝ)), hρ0 ω]
  simp

/-- `|x - T|` is the length of `[min(x, T), max(x, T)]`, and the increment of a path over that
interval is `±(y(x) - y(T))`: the reduction of [INC-P001, Lemma `lem:timechange`(ii)] to the
stopping times `ρ_T ∧ T ≤ ρ_T ∨ T`. -/
lemma minmax_untopA (B : ℝ≥0 → Ω → ℝ) {x : WithTop ℝ≥0} (hx : x ≠ ⊤) (T : ℝ≥0) (ω : Ω) :
    (B (max x T).untopA ω - B (min x T).untopA ω) ^ 2 = (B x.untopA ω - B T ω) ^ 2 ∧
      ((max x T).untopA : ℝ) - ((min x T).untopA : ℝ) = |(x.untopA : ℝ) - T| := by
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 hx
  simp only [← WithTop.coe_max, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  rcases le_total a T with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by simpa using h)]
    exact ⟨by ring, by ring⟩
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by simpa using h)]
    exact ⟨rfl, rfl⟩

end Main

/-- [INC-P001, Lemma `lem:timechange`] In the setting of Lemma `lem:skor` (a law `ν̄`, `m₄`, `v̄`,
a standard Brownian motion `B`, i.i.d. uniform variables `(V_j)` independent of `B`, the
filtration `𝔅`, and the stopping times `0 = ρ_0 ≤ ρ_1 ≤ ⋯` of that lemma), let `v := Var ρ_1`.
Then for every integer `T ≥ 1`: (i) `E[max_{n ≤ T} (ρ_n - n)²] ≤ 4 T v`;
(ii) `E[(B(ρ_T) - B(T))²] = E|ρ_T - T| ≤ √(T v)`.

The proof follows the paper. (i): `ρ_n - n` is the walk of the i.i.d. increments
`ρ_{j+1} - ρ_j` of mean `E ρ_1 = 1` and variance `v`, a martingale (`martingale_sum_sub_one`), and
Tau Ceti's Doob `L²` inequality applies (`lintegral_iSup_sq_le`). (ii): `B` is a Brownian motion
for `𝔅` (`isFilteredPreBrownianReal_skorokhod`), and Wald's identity for the increment between
the stopping times `ρ_T ∧ T ≤ ρ_T ∨ T` (`integral_sq_stoppedValue_sub_of_integrable`) gives the
equality; Cauchy–Schwarz gives the bound. The hypotheses on `ν̄`, on `B(ρ_1)`, on the law of the
`V_j` and their independence, and `ρ_j ≤ ρ_{j+1}` are not used; `nolint unusedArguments`: the
signature is the frozen one, whose instance `IsProbabilityMeasure ν̄` the proof does not use. -/
@[nolint unusedArguments]
theorem timechange_errors
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (nubar : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure nubar]
    (_h1 : ∫ y, y ∂nubar = 0) (_h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (_h4 : MeasureTheory.Integrable (fun y ↦ y ^ 4) nubar)
    (m₄ vbar : ℝ) (_hm₄ : m₄ = ∫ y, y ^ 4 ∂nubar)
    (_hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (V : ℕ → Ω → ℝ) (hVm : ∀ j, Measurable (V j))
    (_hV : ∀ j, MeasureTheory.pdf.IsUniform (V j) (Set.Icc 0 1) P)
    (_hVi : ProbabilityTheory.iIndepFun V P)
    (hVB : ProbabilityTheory.IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (𝔅 : MeasureTheory.Filtration NNReal mΩ)
    (h𝔅 : ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance)
    (ρ : ℕ → Ω → WithTop NNReal)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (_hρmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω)
    (hρst : ∀ j, MeasureTheory.IsStoppingTime 𝔅 (ρ j)) (hρfin : ∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤)
    (hρi : ProbabilityTheory.iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω)) P)
    (hρd : ∀ j, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ 1) ω - MeasureTheory.stoppedValue B (ρ 0) ω)) P P)
    (_hρlaw : ProbabilityTheory.HasLaw (MeasureTheory.stoppedValue B (ρ 1)) nubar P)
    (hρ1 : ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ∂P = 1)
    (hρ2 : ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ^ 2 ∂P ≤ ENNReal.ofReal vbar)
    (v : ℝ) (hv : v = ProbabilityTheory.variance (fun ω ↦ ((ρ 1 ω).untopA : ℝ)) P) :
    ∀ T : ℕ, 1 ≤ T →
      ∫⁻ ω, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n ω).untopA : ℝ) - n) ^ 2) ∂P ≤
          ENNReal.ofReal (4 * T * v) ∧
      ∫⁻ ω, ENNReal.ofReal ((MeasureTheory.stoppedValue B (ρ T) ω - B T ω) ^ 2) ∂P =
          ∫⁻ ω, ENNReal.ofReal |((ρ T ω).untopA : ℝ) - T| ∂P ∧
      ∫⁻ ω, ENNReal.ofReal |((ρ T ω).untopA : ℝ) - T| ∂P ≤
          ENNReal.ofReal (Real.sqrt (T * v)) := by
  intro T _
  -- the increments `D_j = ρ_{j+1} - ρ_j`
  set D : ℕ → Ω → ℝ := fun j ω ↦ ((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ) with hD
  have hDm : ∀ j, Measurable (D j) := fun j ↦
    (measurable_untopA_real (hρst (j + 1))).sub (measurable_untopA_real (hρst j))
  have hDi : iIndepFun D P := hρi.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hDd : ∀ j, IdentDistrib (D j) (D 0) P P := fun j ↦ (hρd j).comp measurable_fst
  have hD0 : D 0 = fun ω ↦ ((ρ 1 ω).untopA : ℝ) := by
    funext ω
    simp [hD, hρ0 ω]
  have hρ1m : Measurable fun ω ↦ ((ρ 1 ω).untopA : ℝ) := measurable_untopA_real (hρst 1)
  have hofReal : ∀ ω, ENNReal.ofReal (((ρ 1 ω).untopA : ℝ)) = ((ρ 1 ω).untopA : ℝ≥0∞) :=
    fun ω ↦ ENNReal.ofReal_coe_nnreal
  have hD2 : MemLp (D 0) 2 P := by
    rw [hD0, memLp_two_iff_integrable_sq hρ1m.aestronglyMeasurable]
    refine ⟨(hρ1m.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)).2 ?_⟩
    have : ∀ ω, ENNReal.ofReal (((ρ 1 ω).untopA : ℝ) ^ 2) = ((ρ 1 ω).untopA : ℝ≥0∞) ^ 2 :=
      fun ω ↦ by rw [ENNReal.ofReal_pow NNReal.zero_le_coe, hofReal]
    simp_rw [this]
    exact hρ2.trans_lt ENNReal.ofReal_lt_top
  have hDmean : ∫ ω, D 0 ω ∂P = 1 := by
    rw [hD0, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ NNReal.zero_le_coe)
      hρ1m.aestronglyMeasurable]
    simp_rw [hofReal, hρ1, ENNReal.toReal_one]
  have hvD : v = variance (D 0) P := by rw [hv, hD0]
  have hwalk : ∀ n ω, ∑ j ∈ Finset.range n, (D j ω - 1) = ((ρ n ω).untopA : ℝ) - n :=
    fun n ω ↦ sum_range_untopA_sub ρ hρ0 n ω
  -- (i)
  have hi := lintegral_iSup_sq_le hDm hDi hDd hD2 hDmean T
  simp_rw [hwalk, ← hvD] at hi
  refine ⟨hi, ?_⟩
  -- (ii)
  have hW := isFilteredPreBrownianReal_skorokhod hB hBm V hVm hVB 𝔅 h𝔅
  have hint : ∀ j, Integrable (D j) P := fun j ↦
    (hDd j).integrable_iff.2 (hD2.integrable one_le_two)
  have hρTi : Integrable (fun ω ↦ ((ρ T ω).untopA : ℝ)) P := by
    have h := (integrable_finsetSum (Finset.range T) fun j _ ↦ (hint j).sub
      (integrable_const (1 : ℝ))).add (integrable_const (T : ℝ))
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hwalk T ω]
    ring
  set σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ T ω) ((T : ℝ≥0) : WithTop ℝ≥0)
  set τ : Ω → WithTop ℝ≥0 := fun ω ↦ max (ρ T ω) ((T : ℝ≥0) : WithTop ℝ≥0)
  have hσ : IsStoppingTime 𝔅 σ := (hρst T).min_const (T : ℝ≥0)
  have hτ : IsStoppingTime 𝔅 τ := (hρst T).max_const (T : ℝ≥0)
  have hτfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := (hρfin T).mono fun ω h ↦ by
    simp only [τ, ne_eq, max_eq_top, not_or]
    exact ⟨h, WithTop.coe_ne_top⟩
  have hab : ∀ᵐ ω ∂P, ((τ ω).untopA : ℝ) = ((σ ω).untopA : ℝ) + |((ρ T ω).untopA : ℝ) - T| :=
    (hρfin T).mono fun ω h ↦ by
      have := (minmax_untopA B h (T : ℝ≥0) ω).2
      simp only [NNReal.coe_natCast] at this
      linarith
  have hσi : Integrable (fun ω ↦ ((σ ω).untopA : ℝ)) P :=
    Integrable.of_bound (measurable_untopA_real hσ).aestronglyMeasurable T
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg NNReal.zero_le_coe]
        have h := NNReal.coe_le_coe.2 (WithTop.untopA_le
          (show σ ω ≤ ((T : ℝ≥0) : WithTop ℝ≥0) from min_le_right _ _))
        simpa using h)
  have habsi : Integrable (fun ω ↦ |((ρ T ω).untopA : ℝ) - T|) P :=
    (hρTi.sub (integrable_const _)).abs
  have hτi : Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P :=
    (hσi.add habsi).congr (hab.mono fun ω h ↦ h.symm)
  obtain ⟨hXi, hXe⟩ := integral_sq_stoppedValue_sub_of_integrable hW hBc hσ hτ
    (fun ω ↦ min_le_max) (T₀ := T) (fun ω ↦ min_le_right _ _) hτfin hτi
  have hdiff : ∫ ω, ((τ ω).untopA : ℝ) ∂P - ∫ ω, ((σ ω).untopA : ℝ) ∂P =
      ∫ ω, |((ρ T ω).untopA : ℝ) - T| ∂P := by
    rw [integral_congr_ae hab, integral_add hσi habsi]
    ring
  have hsq : ∀ᵐ ω ∂P, (stoppedValue B (ρ T) ω - B T ω) ^ 2 =
      (stoppedValue B τ ω - stoppedValue B σ ω) ^ 2 :=
    (hρfin T).mono fun ω h ↦ by
      have := (minmax_untopA B h (T : ℝ≥0) ω).1
      simp only [stoppedValue]
      exact this.symm
  have heq : ∫⁻ ω, ENNReal.ofReal ((stoppedValue B (ρ T) ω - B T ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal |((ρ T ω).untopA : ℝ) - T| ∂P := by
    rw [lintegral_congr_ae (hsq.mono fun ω h ↦ by rw [h]),
      ← ofReal_integral_eq_lintegral_ofReal hXi (ae_of_all _ fun ω ↦ sq_nonneg _), hXe, hdiff,
      ofReal_integral_eq_lintegral_ofReal habsi (ae_of_all _ fun ω ↦ abs_nonneg _)]
  refine ⟨heq, ?_⟩
  -- the bound, by Cauchy–Schwarz: `(E|ρ_T - T|)² ≤ E[(ρ_T - T)²] = T v`
  have hS2 : ∫ ω, (((ρ T ω).untopA : ℝ) - T) ^ 2 ∂P = T * v := by
    rw [hvD, ← integral_sq_sum_sub hDm hDi hDd hD2 hDmean T]
    simp_rw [hwalk]
  have hL : MemLp (fun ω ↦ |((ρ T ω).untopA : ℝ) - T|) 2 P := by
    have h : MemLp (fun ω ↦ ∑ j ∈ Finset.range T, (D j ω - 1)) 2 P :=
      memLp_finsetSum _ fun j _ ↦ ((hDd j).memLp_iff.2 hD2).sub (memLp_const 1)
    simp_rw [hwalk] at h
    exact h.abs
  have hvar := variance_nonneg (fun ω ↦ |((ρ T ω).untopA : ℝ) - T|) P
  rw [variance_eq_sub hL] at hvar
  have hsq' : P[(fun ω ↦ |((ρ T ω).untopA : ℝ) - T|) ^ 2] = T * v := by
    rw [← hS2]
    simp [Pi.pow_apply, sq_abs]
  rw [hsq'] at hvar
  rw [← ofReal_integral_eq_lintegral_ofReal habsi (ae_of_all _ fun ω ↦ abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  linarith

end Incognita.P001
