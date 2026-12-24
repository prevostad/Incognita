/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.TvDual

/-! # P013: attainment in the dual for total variation, and Theorem `thm:tv-dual`(b)

[INC-P013, proof of Theorem `thm:tv-dual`, Steps 3 to 5]. The multipliers of
`exists_tvDual_multipliers` bound the programme by the Lagrangian of every pair of densities bounded
above and below. At the densities of the problem perturbed by `ζ > 0`, this gives
`J_a(x, c) ≤ ∫ Φ_{x,c}(p, p'; A + ζ, v + ζ, η) dσ + 2 ζ σ(ℝ)`
(`le_eintegral_of_forall_le_lagrangian`). Then `ζ ↓ 0` by Fatou's lemma, because the clipped formula
for `Φ_{x,c}` is continuous in `ζ` (`exists_unitProgramme_le_tvDualObjective`).

With weak duality (`tvDualObjective_le_unitProgramme`), this is Theorem `thm:tv-dual`(b): `tv_dual`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

section Attainment

variable {l μ x c : ℝ} {P P' : ProbabilityMeasure ℝ} {z : ℝ × ℝ × ℝ}

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 4] A real `J` that satisfies the bound of
`exists_tvDual_multipliers` at a point of the polytope is at most the integral of `Φ_{x,c}` at the
perturbed parameters `(A + ζ, v + ζ, η)`, up to `2 ζ σ(ℝ)`. -/
lemma le_eintegral_of_forall_le_lagrangian {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1) (hPσ : (P : Measure ℝ) ≤ σ)
    (hP'σ : (P' : Measure ℝ) ≤ σ) (hl : 0 ≤ l) (hμ1 : μ ≤ 1) (hx : 0 < x) (hc : 0 < c)
    (hz : z ∈ tvDualPolytope l μ x c) {J : ℝ}
    (hJ : ∀ (q q' : ℝ → ℝ) (ε B : ℝ), Measurable q → Measurable q' →
      0 < ε → (∀ y, q y ∈ Set.Icc ε B) → (∀ y, q' y ∈ Set.Icc ε B) →
      J + (x + c) ≤ ∫ y, (x * (((P : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y))) +
          c * (((P' : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log (q' y))) +
          (((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) * q y + z.2.2 * q' y +
            z.2.1 * max (q y - q' y) 0)) ∂σ) {ζ : ℝ} (hζ : 0 < ζ) :
    ((J - 2 * ζ * σ.real Set.univ : ℝ) : EReal) ≤
      ∫ᵉ y, tvDualIntegrand x c ((P : Measure ℝ).rnDeriv σ y).toReal
        ((P' : Measure ℝ).rnDeriv σ y).toReal
        ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ) + ζ) (z.2.2 + ζ) z.2.1 ∂σ := by
  set p : ℝ → ℝ := fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal with hp
  set p' : ℝ → ℝ := fun y ↦ ((P' : Measure ℝ).rnDeriv σ y).toReal with hp'
  set A : ℝ → ℝ := fun y ↦ (x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ) with hA
  obtain ⟨hz1, hz2, hz3, -, -⟩ := id hz
  have hpm : Measurable p := by fun_prop
  have hpm' : Measurable p' := by fun_prop
  have hAm : Measurable A := by fun_prop
  have hp0 : ∀ y, 0 ≤ p y := fun y ↦ ENNReal.toReal_nonneg
  have hp0' : ∀ y, 0 ≤ p' y := fun y ↦ ENNReal.toReal_nonneg
  -- the densities of the perturbed problem
  set r : ℝ → ℝ := fun y ↦ max (max (A y + ζ) 0) (min (min (A y + ζ + z.2.1)
    (A y + ζ + (z.2.2 + ζ))) ((x * p y + ζ) * (A y + ζ + (z.2.2 + ζ)) /
      (x * p y + ζ + (c * p' y + ζ)))) with hr
  have hrm : Measurable r := by fun_prop
  set q₀ : ℝ → ℝ := fun y ↦ (x * p y + ζ) / r y with hq₀
  set q₀' : ℝ → ℝ := fun y ↦ (c * p' y + ζ) / (A y + ζ + (z.2.2 + ζ) - r y) with hq₀'
  set M := x + c + z.1 + 2 * ζ with hM
  set κ := ζ / (x + c + 2 * ζ) with hκ
  have hM0 : 0 < M := by positivity
  have hκ0 : 0 < κ := by positivity
  set ε := ζ / M with hε
  set B := max ε ((x + c + ζ) / (κ * ζ)) with hB
  have hε0 : 0 < ε := by positivity
  have hpt : ∀ᵐ y ∂σ, q₀ y ∈ Set.Icc ε B ∧ q₀' y ∈ Set.Icc ε B ∧
      ((x * (p y * (Real.log (p y) - Real.log (q₀ y))) +
          c * (p' y * (Real.log (p' y) - Real.log (q₀' y))) +
          (A y * q₀ y + z.2.2 * q₀' y + z.2.1 * max (q₀ y - q₀' y) 0) -
          (x * p y + c * p' y) - 2 * ζ : ℝ) : EReal) ≤
        tvDualIntegrand x c (p y) (p' y) (A y + ζ) (z.2.2 + ζ) z.2.1 := by
    filter_upwards [hσ, ae_rnDeriv_mem_Icc hPσ, ae_rnDeriv_mem_Icc hP'σ] with y hy h1 h2
    obtain ⟨h3, h4, h5⟩ := tvDualPolytope_bounds hl hμ1 hz hy
    change 0 ≤ A y + z.2.1 at h3
    change 0 ≤ A y + z.2.2 at h4
    change A y + z.2.2 ≤ x + c + z.1 at h5
    have h6 : x * p y ≤ x := mul_le_of_le_one_right hx.le h1.2
    have h7 : c * p' y ≤ c := mul_le_of_le_one_right hc.le h2.2
    have h6' : 0 ≤ x * p y := mul_nonneg hx.le (hp0 y)
    have h7' : 0 ≤ c * p' y := mul_nonneg hc.le (hp0' y)
    have h8 : κ * (x * p y + ζ + (c * p' y + ζ)) ≤ ζ := by
      calc κ * (x * p y + ζ + (c * p' y + ζ)) ≤ κ * (x + c + 2 * ζ) :=
            mul_le_mul_of_nonneg_left (by linarith) hκ0.le
        _ = ζ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨h9, h10, h11⟩ := clip_first_order (A := A y + ζ) (v := z.2.2 + ζ) (η := z.2.1)
      (a := x * p y + ζ) (b := c * p' y + ζ) (r := r y) (ζ := ζ) (κ := κ) (by linarith)
      (by linarith) hz2 hζ (by linarith) (by linarith) (by linarith) hκ0 (by linarith)
      (by linarith) rfl
    have hκζ : 0 < κ * ζ := mul_pos hκ0 hζ
    have hr0 : 0 < r y := hκζ.trans_le h9
    have hs0 : 0 < A y + ζ + (z.2.2 + ζ) - r y := hκζ.trans_le h10
    have hbd : ∀ {a t : ℝ}, ζ ≤ a → a ≤ x + c + ζ → κ * ζ ≤ t → t ≤ M → a / t ∈ Set.Icc ε B :=
      fun {a t} ha ha' ht ht' ↦ by
        have ht0 : 0 < t := hκζ.trans_le ht
        exact ⟨div_le_div₀ (hζ.le.trans ha) ha ht0 ht',
          (div_le_div₀ (by positivity) ha' hκζ ht).trans (le_max_right _ _)⟩
    refine ⟨hbd (by linarith) (by linarith) h9 (by linarith),
      hbd (by linarith) (by linarith) h10 (by linarith), ?_⟩
    refine lagrangian_le_tvDualIntegrand hx hc (hp0 y) (hp0' y) hζ hr0 hs0
      ((le_max_left _ _).trans (le_max_left _ _)) ?_ (by ring) h11
    exact max_le (max_le (by linarith) (by linarith)) ((min_le_left _ _).trans (min_le_left _ _))
  -- the same densities, clipped to `[ε, B]` everywhere
  have hεB : ε ≤ B := le_max_left _ _
  set q : ℝ → ℝ := fun y ↦ max ε (min B (q₀ y)) with hq
  set q' : ℝ → ℝ := fun y ↦ max ε (min B (q₀' y)) with hq'
  have hqm : Measurable q := by fun_prop
  have hqm' : Measurable q' := by fun_prop
  have hqb : ∀ y, q y ∈ Set.Icc ε B := fun y ↦ ⟨le_max_left _ _, max_le hεB (min_le_left _ _)⟩
  have hqb' : ∀ y, q' y ∈ Set.Icc ε B := fun y ↦ ⟨le_max_left _ _, max_le hεB (min_le_left _ _)⟩
  have hcl : ∀ {t : ℝ}, t ∈ Set.Icc ε B → max ε (min B t) = t := fun ht ↦ by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hJ' := hJ q q' ε B hqm hqm' hε0 hqb hqb'
  -- integrability
  have hidσ : Integrable (fun y : ℝ ↦ y - μ) σ :=
    (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hσ).sub (integrable_const μ)
  have hAi : Integrable A σ := (integrable_const _).sub (hidσ.const_mul z.1)
  have hqi : Integrable q σ := .of_mem_Icc ε B hqm.aemeasurable (.of_forall hqb)
  have hqi' : Integrable q' σ := .of_mem_Icc ε B hqm'.aemeasurable (.of_forall hqb')
  have hLi := (((integrable_mul_log_sub_log hPσ hqm hε0 hqb).const_mul x).add
    ((integrable_mul_log_sub_log hP'σ hqm' hε0 hqb').const_mul c)).add
    (((integrable_mul_of_mem_Icc hAi hqm hqb).add (hqi'.const_mul z.2.2)).add
      ((hqi.sub hqi').pos_part.const_mul z.2.1))
  have hpi : Integrable p σ := Measure.integrable_toReal_rnDeriv
  have hpi' : Integrable p' σ := Measure.integrable_toReal_rnDeriv
  have hpp := (hpi.const_mul x).add (hpi'.const_mul c)
  have hone : ∫ y, p y ∂σ = 1 := by
    rw [hp, Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hPσ),
      probReal_univ]
  have hone' : ∫ y, p' y ∂σ = 1 := by
    rw [hp', Measure.integral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hP'σ),
      probReal_univ]
  have hHe := integral_sub (hLi.sub hpp) (integrable_const (2 * ζ))
  rw [integral_sub' hLi hpp, integral_add' (hpi.const_mul x) (hpi'.const_mul c),
    integral_const_mul, integral_const_mul, hone, hone', integral_const, smul_eq_mul] at hHe
  refine le_trans (EReal.coe_le_coe_iff.2 ?_)
    ((eintegral_eq_integral ((hLi.sub hpp).sub (integrable_const (2 * ζ)))).symm.trans_le
      (eintegral_mono_ae (hpt.mono fun y hy ↦ ?_)))
  · refine le_trans ?_ hHe.ge
    refine le_trans ?_ (sub_le_sub_right (sub_le_sub_right hJ' _) _)
    linarith
  · refine le_trans (le_of_eq ?_) hy.2.2
    simp only [Pi.add_apply, Pi.sub_apply, hq, hq', hcl hy.1, hcl hy.2.1]
    rfl

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Steps 3 to 5] **Attainment**: at some point of the
polytope, `G` is at least the programme. -/
lemma exists_unitProgramme_le_tvDualObjective (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) (hμ1 : μ < 1) (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hc : 0 < c) : ∃ z ∈ tvDualPolytope l μ x c,
      ((unitProgramme unitTvClass l P P' μ x c : ℝ≥0∞) : EReal) ≤
        tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z := by
  set σ : Measure ℝ := (P : Measure ℝ) + (P' : Measure ℝ) + Measure.dirac 1 with hσdef
  have hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1 :=
    ae_add_measure_iff.2 ⟨ae_add_measure_iff.2 ⟨mem_unitIntervalLaws_iff.1 hP,
      mem_unitIntervalLaws_iff.1 hP'⟩, (ae_dirac_iff measurableSet_Icc).2 ⟨zero_le_one, le_rfl⟩⟩
  have hPσ : (P : Measure ℝ) ≤ σ := Measure.le_add_right (Measure.le_add_right le_rfl)
  have hP'σ : (P' : Measure ℝ) ≤ σ := Measure.le_add_right (Measure.le_add_left le_rfl)
  have hσ1 : 0 < σ.real {1} := by
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one ?_)) (measure_ne_top _ _)
    rw [hσdef]
    exact (by simp : (1 : ℝ≥0∞) ≤ Measure.dirac (1 : ℝ) {1}).trans
      (Measure.le_add_left le_rfl _)
  obtain ⟨hfin, z, hz, hL⟩ :=
    exists_tvDual_multipliers (P := P) (P' := P') hσ hPσ hP'σ hσ1 hl hμ1 hx.le hc.le
  refine ⟨z, hz, ?_⟩
  rw [← tvDualObjective_eq_of_ac hx hc hl.1.le hμ1.le hz (Measure.absolutelyContinuous_of_le hPσ)
    (Measure.absolutelyContinuous_of_le hP'σ), tvDualObjective,
    Measure.restrict_eq_self_of_ae_mem hσ, ← EReal.coe_ennreal_toReal hfin]
  set J := (unitProgramme unitTvClass l P P' μ x c).toReal
  set p : ℝ → ℝ := fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal with hp
  set p' : ℝ → ℝ := fun y ↦ ((P' : Measure ℝ).rnDeriv σ y).toReal with hp'
  set A : ℝ → ℝ := fun y ↦ (x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ) with hA
  have hp0 : ∀ y, 0 ≤ p y := fun y ↦ ENNReal.toReal_nonneg
  have hp0' : ∀ y, 0 ≤ p' y := fun y ↦ ENNReal.toReal_nonneg
  -- the clipped formula at the perturbed parameters
  set F : ℝ → ℝ → EReal := fun ζ y ↦
    ((x * p y : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
        (max (max (A y + ζ) 0) (min (min (A y + ζ + z.2.1) (A y + ζ + (z.2.2 + ζ)))
          (x * p y * (A y + ζ + (z.2.2 + ζ)) / (x * p y + c * p' y))) / x)) +
      ((c * p' y : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
        ((A y + ζ + (z.2.2 + ζ) - max (max (A y + ζ) 0) (min (min (A y + ζ + z.2.1)
          (A y + ζ + (z.2.2 + ζ))) (x * p y * (A y + ζ + (z.2.2 + ζ)) /
            (x * p y + c * p' y)))) / c)) with hF
  have hFm : ∀ ζ, Measurable (F ζ) := fun ζ ↦ measurable_clip (by fun_prop) (by fun_prop)
    (A := fun y ↦ A y + ζ) (by fun_prop) x c (z.2.2 + ζ) z.2.1
  have hFe : ∀ ζ, 0 ≤ ζ → ∀ᵐ y ∂σ,
      tvDualIntegrand x c (p y) (p' y) (A y + ζ) (z.2.2 + ζ) z.2.1 = F ζ y := fun ζ hζ ↦
    hσ.mono fun y hy ↦ by
      obtain ⟨h1, h2, -⟩ := tvDualPolytope_bounds hl.1.le hμ1.le hz hy
      change 0 ≤ A y + z.2.1 at h1
      change 0 ≤ A y + z.2.2 at h2
      exact (tvDualIntegrand_eq_clip hx hc (hp0 y) (hp0' y) hz.2.1 (by linarith [hz.2.2.1])
        (by linarith) (by linarith) rfl).2
  set ζ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hζ
  have hζ0 : ∀ n, 0 < ζ n := fun n ↦ by positivity
  have hζ1 : ∀ n, ζ n ≤ 1 := fun n ↦ by
    simp only [hζ]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hζt : Tendsto ζ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : ∀ n, ((J - 2 * ζ n * σ.real Set.univ : ℝ) : EReal) ≤ ∫ᵉ y, F (ζ n) y ∂σ := fun n ↦
    (le_eintegral_of_forall_le_lagrangian hσ hPσ hP'σ hl.1.le hμ1.le hx hc hz hL (hζ0 n)).trans_eq
      (eintegral_congr_ae (hFe _ (hζ0 n).le))
  have h2 : Tendsto (fun n ↦ ((J - 2 * ζ n * σ.real Set.univ : ℝ) : EReal)) atTop
      (𝓝 (J : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto J).comp ?_
    simpa using ((hζt.const_mul 2).mul_const (σ.real Set.univ)).const_sub J
  -- a common bound for the positive parts
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * (x + c + z.1 + 2)) with hC
  have hbd : ∀ n, EReal.toENNReal ∘ F (ζ n) ≤ᵐ[σ] fun _ ↦ C := fun n ↦ by
    filter_upwards [hFe _ (hζ0 n).le, hσ, ae_rnDeriv_mem_Icc hPσ, ae_rnDeriv_mem_Icc hP'σ]
      with y h3 hy h4 h5
    obtain ⟨-, h6, h7⟩ := tvDualPolytope_bounds hl.1.le hμ1.le hz hy
    change 0 ≤ A y + z.2.2 at h6
    change A y + z.2.2 ≤ x + c + z.1 at h7
    rw [Function.comp_apply, ← h3, hC, ← EReal.real_coe_toENNReal]
    refine EReal.toENNReal_le_toENNReal ((tvDualIntegrand_le hx hc (hp0 y) (hp0' y)).trans
      (EReal.coe_le_coe_iff.2 (mul_le_mul ?_ ?_ ?_ zero_le_two)))
    · have h8 : p y ≤ 1 := h4.2
      have h9 : p' y ≤ 1 := h5.2
      linarith
    · linarith [hζ1 n]
    · linarith [hζ0 n]
  have hCfin : ∫⁻ _, C ∂σ ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h3 := limsup_eintegral_le (fun n ↦ hFm (ζ n)) hbd hCfin (.inl (ne_top_of_le_ne_top
    (EReal.coe_ennreal_eq_top_iff.not.2 hCfin) (limsup_le_of_le (by isBoundedDefault)
      (.of_forall fun n ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (hbd n))))))
  refine (h2.limsup_eq.symm.trans_le (limsup_le_limsup (.of_forall h1))).trans (h3.trans_eq
    (eintegral_congr_ae ((hFe 0 le_rfl).mono fun y hy ↦ ?_)))
  have h4 := (((continuous_clip hx hc (hp0 y) (hp0' y) (A y) z.2.2 z.2.1).tendsto 0).comp
    hζt).limsup_eq
  refine Eq.trans h4 ?_
  simpa only [hF, add_zero] using hy.symm

/-- [INC-P013, Theorem `thm:tv-dual`(b)] The programme for total variation is the maximum of a
concave function of three real variables over a compact polytope. -/
theorem tv_dual {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) {μ : ℝ} (hμ : μ ∈ Set.Ico (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    {G : ℝ × ℝ × ℝ → EReal}
    (hG : G = tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ))) :
    IsCompact (tvDualPolytope l μ x c) ∧
    (∀ z ∈ tvDualPolytope l μ x c, ∀ z' ∈ tvDualPolytope l μ x c, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → (a : EReal) * G z + (b : EReal) * G z' ≤ G (a • z + b • z')) ∧
    (∀ σ : Measure ℝ, SigmaFinite σ → (P : Measure ℝ) ≪ σ → (P' : Measure ℝ) ≪ σ →
      ∀ z ∈ tvDualPolytope l μ x c, tvDualObjective l μ x c P P' σ z = G z) ∧
    IsGreatest (G '' tvDualPolytope l μ x c)
      ((unitProgramme unitTvClass l P P' μ x c : ℝ≥0∞) : EReal) := by
  subst hG
  refine ⟨isCompact_tvDualPolytope hl hμ.2, fun z hz z' hz' a b ha hb hab ↦
    add_tvDualObjective_le hx hc hl.1.le hμ.2.le hz hz' ha hb hab, fun σ _ hPσ hP'σ z hz ↦
    tvDualObjective_eq_of_ac hx hc hl.1.le hμ.2.le hz hPσ hP'σ, ?_, ?_⟩
  · obtain ⟨z, hz, h⟩ := exists_unitProgramme_le_tvDualObjective hP hP' hμ.2 hl hx hc
    exact ⟨z, hz, le_antisymm (tvDualObjective_le_unitProgramme hP hP' hμ.2.le hl.1.le hx hc hz) h⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact tvDualObjective_le_unitProgramme hP hP' hμ.2.le hl.1.le hx hc hz

end Attainment

end Incognita.P013
