/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Approach
public import Incognita.P015.PathCost

/-! # P015, `thm:lower`(ii) and (iii): the constant of uniform learners is above `x² / kl`

Proofs of the frozen statements `Incognita.Statements.P015.lower_limsup` and
`Incognita.Statements.P015.lower_sup_gaussian` [INC-P015, Theorem `thm:lower`(ii) and (iii)].

* `frequently_lt_of_recursion`: the inequality of `path_cost_lower`, divided by `log t_ℓ`, is a
  linear recursion on `y_ℓ = E[N_a(t_ℓ)] / log t_ℓ`; its fixed point bounds the upper limit of `y`
  from below (Step 2 of the paper's proof).
* `exists_tiltCost_add_lt`: a small perturbation of the path `r = ξ = μ_a` costs less than
  `x kl(μ_a, μ⋆)`, which gives the strict inequality (Step 3).
* `le_tiltCost_add_gaussianReal`: the minimum of the cost in the Gaussian case, as a sum of squares
  [INC-P015, Lemma `lem:gaussmin`, for `n' = 1` and `n = x`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-! ### The recursion -/

/-- **The fixed point of the recursion** [INC-P015, proof of Theorem `thm:lower`, Step 2]. If
`liminf ((A - B) y_ℓ + B R_ℓ y_{ℓ+1}) / S_ℓ ≥ 1` with `R_ℓ → x > 1` and `S_ℓ → X`, for a nonnegative
sequence `y`, then `limsup y ≥ X / (A + (x - 1) B)`. -/
lemma frequently_lt_of_recursion {y R S : ℕ → ℝ} {A B x X c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 1 < x) (hy : ∀ ℓ, 0 ≤ y ℓ) (hR : Tendsto R atTop (𝓝 x)) (hS : Tendsto S atTop (𝓝 X))
    (h : ∀ d < (1 : ℝ), ∀ᶠ ℓ in atTop, d * S ℓ < (A - B) * y ℓ + B * (R ℓ * y (ℓ + 1)))
    (hc : c < X / (A + (x - 1) * B)) : ∃ᶠ ℓ in atTop, c < y ℓ := by
  by_contra hcon
  have hle : ∀ᶠ ℓ in atTop, y ℓ ≤ c := (not_frequently.1 hcon).mono fun _ ↦ not_lt.1
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have hD : 0 < A + (x - 1) * B := by positivity
  rw [lt_div_iff₀ hD] at hc
  refine hc.not_ge ?_
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hR0 : ∀ᶠ ℓ in atTop, 0 < R ℓ := hR.eventually_const_lt (by linarith)
  rcases le_or_gt B A with hBA | hAB
  · -- the coefficient of `y_ℓ` is nonnegative: bound both terms by `c`
    have key : ∀ d < (1 : ℝ), d * X ≤ (A - B) * c + B * (x * c) := fun d hd ↦ by
      refine le_of_tendsto_of_tendsto (hS.const_mul d)
        (((hR.mul_const c).const_mul B).const_add ((A - B) * c)) ?_
      filter_upwards [h d hd, hle, (tendsto_add_atTop_nat 1).eventually hle, hR0]
        with ℓ h1 h2 h3 h4
      refine h1.le.trans ?_
      have := sub_nonneg.2 hBA
      gcongr
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * X) atTop (𝓝 X) := by
      simpa using (h0.const_sub 1).mul_const X
    linarith [le_of_tendsto' hlim fun n ↦ key _ (by linarith [hpos n])]
  · -- otherwise, use the lower limit of `y`
    have hbdd : IsBoundedUnder (· ≥ ·) atTop y := isBoundedUnder_of ⟨0, hy⟩
    have hcob : IsCoboundedUnder (· ≥ ·) atTop y :=
      IsBoundedUnder.isCoboundedUnder_ge ⟨c, by simpa using hle⟩
    set m := liminf y atTop with hm
    have hmc : m ≤ c := liminf_le_of_frequently_le hle.frequently hbdd
    have key : ∀ d < (1 : ℝ), ∀ m' < m, (d * X + (B - A) * m') / (B * x) ≤ m := by
      intro d hd m' hm'
      refine le_of_forall_lt fun e he ↦ ?_
      obtain ⟨e', hee', he'⟩ := exists_between he
      have hlim : Tendsto (fun ℓ ↦ (d * S ℓ + (B - A) * m') / (B * R ℓ)) atTop
          (𝓝 ((d * X + (B - A) * m') / (B * x))) :=
        ((hS.const_mul d).add_const _).div (hR.const_mul B) (by positivity)
      refine hee'.trans_le ?_
      rw [hm, ← liminf_nat_add y 1]
      refine le_liminf_of_le ?_ ?_
      · exact IsBoundedUnder.isCoboundedUnder_ge
          ⟨c, by simpa using (tendsto_add_atTop_nat 1).eventually hle⟩
      filter_upwards [hlim.eventually_const_lt he', h d hd, eventually_lt_of_lt_liminf hm' hbdd,
        hR0] with ℓ h1 h2 h3 h4
      refine h1.le.trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left h3 (sub_pos.2 hAB)]
    have hlim : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 1)) * X +
        (B - A) * (m - 1 / ((n : ℝ) + 1))) / (B * x)) atTop (𝓝 ((X + (B - A) * m) / (B * x))) := by
      simpa using (((h0.const_sub 1).mul_const X).add
        ((h0.const_sub m).const_mul (B - A))).div_const (B * x)
    have h1 := le_of_tendsto' hlim fun n ↦
      key _ (by linarith [hpos n]) _ (by linarith [hpos n])
    rw [div_le_iff₀ (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_right hmc hD.le]

/-! ### A path that costs less than `x kl(μ_a, μ⋆)` -/

/-- **The perturbation of the constant path** [INC-P015, proof of Theorem `thm:lower`, Step 3]: for
two means `m < M` of the family, some `ξ ∈ (m, M)` has
`kl(m, M) + β kl(m, ξ) + (x - 1) kl(ξ, M) < x kl(m, M)`. -/
lemma exists_tiltCost_add_lt {ρ : Measure ℝ} {j₀ j₁ : ℝ} (hj : j₀ < j₁)
    (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) {x β : ℝ} (hx : 1 < x) (hβ : 0 < β) {m M : ℝ}
    (hm : m ∈ Set.Icc j₀ j₁) (hM : M ∈ Set.Icc j₀ j₁) (hmM : m < M) :
    ∃ ξ ∈ Set.Ioo m M, tiltCost ρ β M m ξ + (x - 1) * tiltCost ρ β M ξ ξ <
      x * ρ.expFamilyDiv id m M := by
  have hT := not_ae_eq_const_of_Icc_subset hj hJ
  set θ := ρ.natParam id with hθ
  have hθM : θ m < θ M := Measure.strictMonoOn_natParam hT (hJ hm) (hJ hM) hmM
  have hsub : Set.Ioo m M ⊆ ρ.expFamilyMeans id := fun ξ hξ ↦
    hJ ⟨hm.1.trans hξ.1.le, hξ.2.le.trans hM.2⟩
  -- the natural parameter is continuous at `m`
  have hcont : Tendsto θ (𝓝[Set.Ioo m M] m) (𝓝 (θ m)) :=
    ((Measure.continuousOn_natParam hT) m (hJ hm)).mono hsub
  have hlim : Tendsto (fun ξ ↦ β * (θ ξ - θ m) - (x - 1) * (θ M - θ ξ)) (𝓝[Set.Ioo m M] m)
      (𝓝 (β * (θ m - θ m) - (x - 1) * (θ M - θ m))) :=
    ((hcont.sub_const _).const_mul β).sub ((hcont.const_sub _).const_mul (x - 1))
  have hneg : β * (θ m - θ m) - (x - 1) * (θ M - θ m) < 0 := by
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hθM)]
  have : (𝓝[Set.Ioo m M] m).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hmM]
    infer_instance
  obtain ⟨ξ, hξ1, hξ⟩ := ((hlim.eventually_lt_const hneg).and self_mem_nhdsWithin).exists
  refine ⟨ξ, hξ, ?_⟩
  have h1 := expFamilyDiv_sub_le (r := m) (hsub hξ) (hJ hm)
  have h2 := Measure.expFamilyDiv_nonneg (hJ hm) (hsub hξ)
  rw [Measure.expFamilyDiv_self, sub_zero] at h1
  -- the three-point identity
  have h3 : ρ.expFamilyDiv id ξ M = ρ.expFamilyDiv id m M - ρ.expFamilyDiv id m ξ -
      (ξ - m) * (θ M - θ ξ) := by
    simp only [Measure.expFamilyDiv_def, hθ]
    ring
  rw [tiltCost, tiltCost, Measure.expFamilyDiv_self, h3]
  have h4 := mul_neg_of_pos_of_neg (sub_pos.2 hξ.1) hξ1
  have h5 := mul_le_mul_of_nonneg_left h1 hβ.le
  have h6 := mul_nonneg (sub_pos.2 hx).le h2
  linarith

/-! ### Theorem `thm:lower`(ii) -/

/-- On a grid with `x_ℓ → x`, `log t_{ℓ+3} / log t_ℓ → x³`. -/
lemma tendsto_log_t_add_three_div_log_t {K : ℕ} {g : Grid K} {x : ℝ}
    (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun ℓ ↦ Real.log (g.t (ℓ + 3)) / Real.log (g.t ℓ)) atTop (𝓝 (x ^ 3)) := by
  have h := (g.tendsto_log_t_add_two_div_log_t hg).mul
    ((Incognita.P011.tendsto_log_t_succ_div g hg).comp (tendsto_add_atTop_nat 2))
  rw [show x ^ 3 = x ^ 2 * x by ring]
  refine h.congr fun ℓ ↦ ?_
  have h2 : Real.log (g.t (ℓ + 2)) ≠ 0 := (g.logEnd_pos (by omega)).ne'
  simp only [Function.comp_apply]
  rw [mul_comm, div_mul_div_cancel₀ h2]

section PathCost

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ}
  (P : Measure (ℕ → Round Unit α ℝ)) [IsFiniteMeasure P] (ρ : Measure ℝ) (β : ℝ) (g : Grid K)
  (μ : α → ℝ) (a : α) (r ξ : ℝ) (ℓ : ℕ)

lemma integrable_pathCost : Integrable (pathCost ρ β g μ IT.action a r ξ ℓ) P :=
  ((integrable_pullCount IT.measurable_action a _).const_mul _).add
    (((integrable_pullCount IT.measurable_action a _).sub
      (integrable_pullCount IT.measurable_action a _)).const_mul _)

/-- The expected cost of a path, from the expected counts at `t_ℓ` and `t_{ℓ+1}`. -/
lemma integral_pathCost : ∫ ω, pathCost ρ β g μ IT.action a r ξ ℓ ω ∂P =
    tiltCost ρ β (⨆ c, μ c) (μ a) ξ * ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂P +
      tiltCost ρ β (⨆ c, μ c) r ξ * (∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) ∂P -
        ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂P) := by
  have hint := fun t ↦ integrable_pullCount (P := P) IT.measurable_action a t
  have h3 : Integrable (fun ω ↦ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
      pullCount IT.action a (g.t ℓ) ω) P := (hint _).sub (hint _)
  simp only [pathCost]
  rw [integral_add ((hint _).const_mul _) (h3.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub (hint _) (hint _)]

end PathCost

/-- [INC-P015, Theorem `thm:lower`(ii)] For a `β`-uniform batched learner on a grid with
`x_ℓ → x > 1`, the upper limit of `E_μ[N_a(t_ℓ)] / log t_ℓ` is at least the supremum of
`x³ / (Φ₁(ξ) + (x - 1) Φ₂(r, ξ))`, which is larger than `x² / kl(μ_a, μ⋆)`. -/
theorem lower_limsup {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass ρ (Set.Icc j₀ j₁)) β)
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) :
    (∀ c < (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost ρ β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost ρ β (⨆ c, μ c) p.1 p.2)),
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit ρ μ)))) / Real.log (g.t ℓ)) ∧
    x ^ 2 / ρ.expFamilyDiv id (μ a) (⨆ c, μ c) <
      (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost ρ β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost ρ β (⨆ c, μ c) p.1 p.2)) := by
  set M := ⨆ c, μ c with hMdef
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have hMJ : M ∈ Set.Icc j₀ j₁ := ⟨(hμ a).1.trans ha.le, hM.le⟩
  have hmem : ∀ r ∈ Set.Icc (μ a) M, r ∈ Set.Icc j₀ j₁ := fun r hr ↦
    ⟨(hμ a).1.trans hr.1, hr.2.trans hM.le⟩
  have hcost : ∀ r ∈ Set.Icc (μ a) M, ∀ ξ ∈ Set.Ico (μ a) M, 0 < tiltCost ρ β M r ξ :=
    fun r hr ξ hξ ↦ tiltCost_pos hβ (hJ hMJ) (hJ (hmem r hr))
      (hJ (hmem ξ (Set.Ico_subset_Icc_self hξ))) hξ.2.ne
  have hma : μ a ∈ Set.Icc (μ a) M := Set.left_mem_Icc.2 ha.le
  have hkl : 0 < ρ.expFamilyDiv id (μ a) M := Measure.expFamilyDiv_pos (hJ (hμ a)) (hJ hMJ) ha.ne
  constructor
  · intro c hc
    have : Nonempty (Set.Icc (μ a) M × Set.Ico (μ a) M) :=
      ⟨⟨⟨_, hma⟩, ⟨_, Set.left_mem_Ico.2 ha⟩⟩⟩
    obtain ⟨⟨⟨r, hr⟩, ⟨ξ, hξ⟩⟩, hc⟩ := exists_lt_of_lt_ciSup hc
    set P := trajMeasure alg (Environment.bandit (meanBandit ρ μ)) with hP
    set A := tiltCost ρ β M (μ a) ξ with hA
    set B := tiltCost ρ β M r ξ with hB
    set N : ℕ → ℝ := fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂P with hN
    have hR := Incognita.P011.tendsto_log_t_succ_div g hg
    have hS := tendsto_log_t_add_three_div_log_t hg
    refine frequently_lt_of_recursion (y := fun ℓ ↦ N ℓ / Real.log (g.t ℓ))
      (hcost _ hma ξ hξ) (hcost r hr ξ hξ) hx (fun ℓ ↦ div_nonneg
        (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (g.logEnd_nonneg ℓ)) hR hS (fun d hd ↦ ?_) hc
    filter_upwards [path_cost_lower hK ρ hj hJ hx g hg hβ alg hb hu hμ hM ha hr hξ d hd,
      eventually_ge_atTop 1] with ℓ h1 hℓ
    have hL0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
    have hL1 : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (by omega)
    have hL3 : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
    have h2 : ∫ ω, pathCost ρ β g μ IT.action a r ξ ℓ ω ∂P = A * N ℓ + B * (N (ℓ + 1) - N ℓ) :=
      integral_pathCost P ρ β g μ a r ξ ℓ
    rw [h2, lt_div_iff₀ hL3] at h1
    rw [← mul_div_assoc, div_lt_iff₀ hL0]
    refine h1.trans_eq ?_
    field_simp
    ring
  · obtain ⟨ξ, hξ, hlt⟩ := exists_tiltCost_add_lt hj hJ hx hβ (hμ a) hMJ ha
    have hξ' : ξ ∈ Set.Ico (μ a) M := ⟨hξ.1.le, hξ.2⟩
    have hbdd : BddAbove (Set.range fun p : Set.Icc (μ a) M × Set.Ico (μ a) M ↦
        x ^ 3 / (tiltCost ρ β M (μ a) p.2 + (x - 1) * tiltCost ρ β M p.1 p.2)) := by
      refine ⟨x ^ 3 / ρ.expFamilyDiv id (μ a) M, ?_⟩
      rintro _ ⟨⟨⟨r, hr⟩, ⟨ξ, hξ⟩⟩, rfl⟩
      have h1 := hcost r hr ξ hξ
      have h2 := Measure.expFamilyDiv_nonneg (hJ (hμ a))
        (hJ (hmem ξ (Set.Ico_subset_Icc_self hξ)))
      have h3 : ρ.expFamilyDiv id (μ a) M ≤ tiltCost ρ β M (μ a) ξ :=
        le_add_of_nonneg_right (by positivity)
      have h4 : 0 ≤ (x - 1) * tiltCost ρ β M r ξ := by positivity
      simp only
      gcongr
      linarith
    refine lt_of_lt_of_le ?_ (le_ciSup hbdd (⟨ξ, hξ.1.le, hξ.2.le⟩, ⟨ξ, hξ'⟩))
    have h1 := hcost _ hma ξ hξ'
    have h2 := hcost ξ ⟨hξ.1.le, hξ.2.le⟩ ξ hξ'
    rw [div_lt_div_iff₀ hkl (by positivity)]
    calc _ < x ^ 2 * (x * ρ.expFamilyDiv id (μ a) M) := by gcongr
      _ = x ^ 3 * ρ.expFamilyDiv id (μ a) M := by ring

/-! ### Theorem `thm:lower`(iii) -/

/-- **The Gaussian minimum** [INC-P015, Lemma `lem:gaussmin`, for `n' = 1` and `n = x`]: the cost is
at least `(M - m)² (1 + β) x / (2 (x + β))`. -/
lemma le_tiltCost_add_gaussianReal {x β : ℝ} (hx : 1 < x) (hβ : 0 < β) (m M r ξ : ℝ) :
    (M - m) ^ 2 * ((1 + β) * x) / (2 * (x + β)) ≤
      tiltCost (gaussianReal 0 1) β M m ξ + (x - 1) * tiltCost (gaussianReal 0 1) β M r ξ := by
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  rw [tiltCost_gaussianReal, tiltCost_gaussianReal, div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ β * ((ξ - m) - (x - 1) * (r - ξ)) ^ 2 := by positivity
  have h2 : 0 ≤ (β * (ξ - m) - (x - 1) * (M - r)) ^ 2 := by positivity
  have h3 : 0 ≤ (x - 1) * (β * (r - ξ) - (M - r)) ^ 2 := by positivity
  linarith

/-- [INC-P015, Theorem `thm:lower`(iii)] In the Gaussian case the supremum of `lower_limsup` is
`(2 / Δ_a²) x² (x + β) / (1 + β)`. It is attained at `ξ = μ_a + Δ_a (x - 1) / (x + β)` and
`r = μ_a + Δ_a x / (x + β)`. The hypotheses on `K` and on the interval `[0, 1]` are not used (frozen
type). -/
@[nolint unusedArguments]
theorem lower_sup_gaussian {α : Type*} [Fintype α]
    (_hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x) {β : ℝ} (hβ : 0 < β)
    {μ : α → ℝ} (_hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (_hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c) :
    (⨆ p : Set.Icc (μ a) (⨆ c, μ c) × Set.Ico (μ a) (⨆ c, μ c),
      x ^ 3 / (tiltCost (gaussianReal 0 1) β (⨆ c, μ c) (μ a) p.2 +
        (x - 1) * tiltCost (gaussianReal 0 1) β (⨆ c, μ c) p.1 p.2)) =
      2 / ((⨆ c, μ c) - μ a) ^ 2 * x ^ 2 * ((x + β) / (1 + β)) := by
  set M := ⨆ c, μ c
  set m := μ a
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have hd : 0 < M - m := sub_pos.2 ha
  have hval : 2 / (M - m) ^ 2 * x ^ 2 * ((x + β) / (1 + β)) =
      x ^ 3 / ((M - m) ^ 2 * ((1 + β) * x) / (2 * (x + β))) := by
    field_simp
  have hle : ∀ p : Set.Icc m M × Set.Ico m M, x ^ 3 / (tiltCost (gaussianReal 0 1) β M m p.2 +
      (x - 1) * tiltCost (gaussianReal 0 1) β M p.1 p.2) ≤
        2 / (M - m) ^ 2 * x ^ 2 * ((x + β) / (1 + β)) := fun p ↦ by
    rw [hval]
    have := le_tiltCost_add_gaussianReal hx hβ m M p.1 p.2
    gcongr
  -- the minimiser
  have hξ : m + (M - m) * ((x - 1) / (x + β)) ∈ Set.Ico m M := by
    have h1 : (x - 1) / (x + β) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h2 : 0 < (x - 1) / (x + β) := by positivity
    constructor <;> nlinarith
  have hr : m + (M - m) * (x / (x + β)) ∈ Set.Icc m M := by
    have h1 : x / (x + β) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have h2 : 0 < x / (x + β) := by positivity
    constructor <;> nlinarith
  have : Nonempty (Set.Icc m M × Set.Ico m M) := ⟨⟨_, hr⟩, ⟨_, hξ⟩⟩
  refine le_antisymm (ciSup_le hle)
    (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hle⟩ (⟨_, hr⟩, ⟨_, hξ⟩) (le_of_eq ?_))
  rw [hval]
  congr 1
  simp only [tiltCost_gaussianReal]
  field_simp
  ring

end Incognita.P015
