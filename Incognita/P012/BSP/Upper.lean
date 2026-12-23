/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.Consistent
public import Incognita.P012.BSP.Good
public import Incognita.P012.BSP.InfoModel
public import Incognita.P012.BoundaryRegret
public import Incognita.P012.Checks

/-! # P012, `thm:struct-upper`(ii): the regret of `BSP(ε)` at a regular instance

* `bsp_limsup_regret`: `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` under `BSP(ε)` at a regular
  instance [INC-P012, Theorem `thm:struct-upper`(ii)];
* `batchEndConstant_eq_of_regular`: `κ(θ) = x² C(θ)` when moreover `C_∂(θ) = C(θ)`
  [INC-P012, Theorem `thm:struct-upper`, last claim].

`BSP.exists_margin` and `exists_ratio_bound` are the choices of `δ_1` and `X` (Step 3 of the paper's
proof), `BSP.exists_integral_pullCount_le` the expectation of the decomposition (Step 4). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

/-- [INC-P012, proof of Theorem `thm:struct-upper`, Step 3] For `ε ∈ (0, 1)` and `x > 0` there is
`X > x` with `(1 + 3ε/4) (1 + ε/8) X² ≤ (1 + ε) x²`. -/
private lemma exists_ratio_bound {ε x : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    ∃ X, x < X ∧ (1 + 3 * ε / 4) * (1 + ε / 8) * X ^ 2 ≤ (1 + ε) * x ^ 2 := by
  obtain ⟨hε0, hε1⟩ := hε
  have hlt : (1 + 3 * ε / 4) * (1 + ε / 8) * x ^ 2 < (1 + ε) * x ^ 2 :=
    mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have hcont : Tendsto (fun X : ℝ ↦ (1 + 3 * ε / 4) * (1 + ε / 8) * X ^ 2) (𝓝[>] x)
      (𝓝 ((1 + 3 * ε / 4) * (1 + ε / 8) * x ^ 2)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) x) nhdsWithin_le_nhds
  obtain ⟨X, hX, hX'⟩ := ((hcont.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
  exact ⟨X, hX', hX.le⟩

namespace BSP

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} {ε : ℝ}

/-- [INC-P012, proof of Theorem `thm:struct-upper`, Step 3] The choice of `δ_1`: it satisfies the
conditions of Lemma `lem:bsp-good`, and `∑_{b ≠ a} (η⋆_b + δ_1) Δ_b ≤ (1 + ε/8) C(θ)`. -/
lemma exists_margin (hΘ : Θ ⊆ bernoulliClass α) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {θ : Kernel α ℝ}
    (hθ : θ ∈ Θ) {η : α → ℝ}
    (hη : η = BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0) :
    ∃ δ₁ : ℝ, 0 ≤ δ₁ ∧
      ((confusing Θ θ).Nonempty →
        0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b) ∧
      (confusing Θ θ = ∅ → δ₁ = 0) ∧
      ∑ b ∈ univ.erase (bestArm θ), (η b + δ₁) * gap θ b ≤
        (1 + ε / 8) * (structuredConstant Θ θ).toReal := by
  have hε0 := hε.1
  obtain ⟨hfin, hpos, hcost, hcost'⟩ := bsp_allocation_cost hΘ hε rfl hθ hη
  rcases (confusing Θ θ).eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, fun h' ↦ absurd h h'.ne_empty, fun _ ↦ rfl, ?_⟩
    have hC := structuredConstant_eq_zero_of_confusing_eq_empty h
    rw [hC, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hcost
    simpa [hC] using hcost
  · set C := (structuredConstant Θ θ).toReal with hC
    have hC0 : 0 < C := ENNReal.toReal_pos (hpos h).ne' hfin.ne
    have hS : ∑ b ∈ univ.erase (bestArm θ), (η b + 0) * gap θ b < (1 + ε / 8) * C := by
      have h1 := hcost' h
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
      simp only [add_zero]
      refine h1.trans ?_
      rw [← hC]
      gcongr
      norm_num
    have hcont : Tendsto (fun δ : ℝ ↦ ∑ b ∈ univ.erase (bestArm θ), (η b + δ) * gap θ b) (𝓝[>] 0)
        (𝓝 (∑ b ∈ univ.erase (bestArm θ), (η b + 0) * gap θ b)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b, 0 < η b → δ ≤ ε / 20 * η b := by
      refine eventually_all.2 fun b ↦ ?_
      by_cases hb : 0 < η b
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < ε / 20 * η b by positivity)] with δ hδ _
        exact hδ.2.le
      · exact Eventually.of_forall fun _ h ↦ absurd h hb
    obtain ⟨δ, ⟨h1, h2⟩, h3⟩ :=
      (((hcont.eventually_lt_const hS).and hsmall).and self_mem_nhdsWithin).exists
    have h3 : 0 < δ := h3
    exact ⟨δ, h3.le, fun _ ↦ ⟨h3, fun b _ hb ↦ h2 b hb⟩, fun h' ↦ absurd h' h.ne_empty, h1.le⟩

/-- [INC-P012, proof of Theorem `thm:struct-upper`, Step 4] The expectation of Lemma
`lem:bsp-decomp`: if `x_j ≤ X` for every large `j`, there is a constant `c` such that, for every
large `L` and every `b ≠ a`,
`E_θ[N_b(t_L)] ≤ (1 + 3ε/4) X² (η⋆_b + δ_1) log t_L + (log t_L)^{3/4} + c`. -/
lemma exists_integral_pullCount_le (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0)
    {δ₁ : ℝ} (hδ0 : 0 ≤ δ₁)
    (hδ : (confusing Θ θ).Nonempty → 0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : confusing Θ θ = ∅ → δ₁ = 0) {X : ℝ} (hX : x < X) :
    ∃ c : ℝ, ∀ᶠ L in atTop, ∀ b, b ≠ bestArm θ →
      ∫ ω, (pullCount IT.action b (g.t L) ω : ℝ)
          ∂(trajMeasure (bsp Θ e ε g) (Environment.bandit θ)) ≤
        (1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L) +
          Real.log (g.t L) ^ (3 / 4 : ℝ) + c := by
  have hε0 := hε.1
  set μ := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  set F : ℕ → Set (ℕ → Round Unit α ℝ) := fun j ↦
    {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) = bestArm θ ∧
      ¬ BSP.IsGood Θ e ε g θ δ₁ j (history IT.obs IT.action IT.feedback (g.t j) τ)}
  set W : ℕ → Set (ℕ → Round Unit α ℝ) := fun j ↦
    {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) ≠ bestArm θ}
  have hB (j : ℕ) : 0 ≤ (g.t (j + 1) : ℝ) - g.t j := sub_nonneg.2 (g.t_le_t j.le_succ)
  have hV (j : ℕ) : (0 : ℝ) ≤ Fintype.card α + g.netSize 2 (j + 1) := by positivity
  -- the two error series
  have hsW : Summable fun j ↦ ((g.t (j + 1) : ℝ) - g.t j) * μ.real (W j) :=
    BSP.summable_wrong_leader hΘ e hε g hx hg θ hθ
  have hsF : Summable fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ) * μ.real (F j) := by
    obtain ⟨ℓ₂, -, h⟩ := bsp_good_batches hΘ e hε g hx hg θ hθ hr hη hδ hδ'
    refine (summable_nat_add_iff ℓ₂).1 (h.congr fun j ↦ ?_)
    rw [add_comm j ℓ₂]
  obtain ⟨ℓ₃, hℓ₃⟩ := eventually_atTop.1
    ((g.eventually_ratio_le hg hX).and (eventually_ge_atTop 3))
  refine ⟨g.t ℓ₃ + (Fintype.card α + 2) +
    ∑' j, (Fintype.card α + g.netSize 2 (j + 1) : ℝ) * μ.real (F j) +
    ∑' j, ((g.t (j + 1) : ℝ) - g.t j) * μ.real (W j), ?_⟩
  filter_upwards [eventually_ge_atTop ℓ₃] with L hL b hb
  refine (integral_le_of_ae_le_sum_indicator (F := F) (W := W) (s := Ico ℓ₃ L)
    (integrable_pullCount (fun n ↦ IT.measurable_action n) b _) hV hB
    ((BSP.ae_run Θ e ε g θ).mono fun τ hrun ↦ bsp_count_decomposition hΘ e hε g hx hg hθ hr hη hδ
      hδ' IT.obs IT.action IT.feedback τ hrun (hℓ₃ ℓ₃ le_rfl).2 (hx.le.trans hX.le)
      (fun j hj ↦ (hℓ₃ j hj).1) hL hb)).trans ?_
  have h1 := hsW.sum_le_tsum (Ico ℓ₃ L) fun j _ ↦ mul_nonneg (hB j) measureReal_nonneg
  have h2 := hsF.sum_le_tsum (Ico ℓ₃ L) fun j _ ↦ mul_nonneg (hV j) measureReal_nonneg
  -- the main term
  have hη0 : 0 ≤ η b := hη ▸ BSP.allocation_nonneg _ _ _ _ _ b
  have hlog : 0 ≤ Real.log (g.t L) := Real.log_natCast_nonneg _
  have hm1 : 0 ≤ Real.log (g.t L) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hlog _
  have hm2 : 0 ≤ (1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L) := by positivity
  have h3 : ((Fintype.card α + max ⌈Real.log (g.t L) ^ (3 / 4 : ℝ)⌉₊
      ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L)⌉₊ : ℕ) : ℝ) ≤
      Fintype.card α + 2 + (1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L) +
        Real.log (g.t L) ^ (3 / 4 : ℝ) := by
    have h4 := (Nat.ceil_lt_add_one hm1).le
    have h5 := (Nat.ceil_lt_add_one hm2).le
    push_cast
    have := max_le (h4.trans (by linarith : _ ≤ 2 +
      (1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L) +
        Real.log (g.t L) ^ (3 / 4 : ℝ))) (h5.trans (by linarith))
    linarith
  linarith

end BSP

/-- [INC-P012, Theorem `thm:struct-upper`(ii)] For `Θ ⊆ Θ_B`, `ε ∈ (0, 1)`, every grid with ratio
limit `x ∈ (1, ∞)` and every regular instance `θ ∈ Θ`, `BSP(ε)` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)`. -/
theorem bsp_limsup_regret {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
        ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
            (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop ≤
      ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  have hε0 := hε.1
  obtain ⟨X, hX, hXε⟩ := exists_ratio_bound hε (by linarith : 0 < x)
  obtain ⟨δ₁, hδ0, hδ, hδ', hcost⟩ := BSP.exists_margin hΘ hε hθ rfl
  set η := BSP.allocation Θ (BSP.exponent (Fintype.card α) ε) (meanVec θ) (bestArm θ) 0
  obtain ⟨c, hc⟩ := BSP.exists_integral_pullCount_le hΘ e hε g hx hg θ hθ hr rfl hδ0 hδ hδ' hX
  have hfin := (bsp_allocation_cost hΘ hε rfl hθ rfl).1
  set C := (structuredConstant Θ θ).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  set S := ∑ b ∈ univ.erase (bestArm θ), (η b + δ₁) * gap θ b
  set D := ∑ b ∈ univ.erase (bestArm θ), gap θ b
  set A := (1 + 3 * ε / 4) * X ^ 2
  have hlim : Tendsto (fun ℓ ↦ A * S + D * (g.logEnd ℓ ^ (-(1 / 4 : ℝ)) + c / g.logEnd ℓ)) atTop
      (𝓝 (A * S)) := by
    have h := (((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      g.tendsto_logEnd_atTop).add
        (tendsto_const_nhds (x := c).div_atTop g.tendsto_logEnd_atTop)).const_mul D
    simpa using h.const_add (A * S)
  calc _ ≤ limsup (fun ℓ ↦ ENNReal.ofReal
        (A * S + D * (g.logEnd ℓ ^ (-(1 / 4 : ℝ)) + c / g.logEnd ℓ))) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [hc, eventually_ge_atTop 1] with ℓ hℓ hℓ1
        have hL : 0 < g.logEnd ℓ := g.logEnd_pos hℓ1
        refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL).2 ?_)
        have hpow : g.logEnd ℓ ^ (-(1 / 4 : ℝ)) * g.logEnd ℓ = g.logEnd ℓ ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add_one hL.ne']
          norm_num
        have h1 : (A * S + D * (g.logEnd ℓ ^ (-(1 / 4 : ℝ)) + c / g.logEnd ℓ)) * g.logEnd ℓ =
            A * S * g.logEnd ℓ + D * (g.logEnd ℓ ^ (3 / 4 : ℝ) + c) := by
          rw [← hpow]
          field_simp
        rw [h1, ← add_sum_erase _ _ (mem_univ (bestArm θ)), gap_bestArm, zero_mul, zero_add]
        calc _ ≤ ∑ b ∈ univ.erase (bestArm θ), gap θ b *
              (A * (η b + δ₁) * g.logEnd ℓ + g.logEnd ℓ ^ (3 / 4 : ℝ) + c) :=
              sum_le_sum fun b hb ↦
                mul_le_mul_of_nonneg_left (hℓ b (ne_of_mem_erase hb)) gap_nonneg
          _ = _ := by
              simp only [S, D, mul_sum, sum_mul, ← sum_add_distrib]
              exact sum_congr rfl fun b _ ↦ by ring
    _ = ENNReal.ofReal (A * S) := ((ENNReal.continuous_ofReal.tendsto _).comp hlim).limsup_eq
    _ ≤ ENNReal.ofReal ((1 + ε) * x ^ 2 * C) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc A * S ≤ A * ((1 + ε / 8) * C) := by gcongr
          _ = (1 + 3 * ε / 4) * (1 + ε / 8) * X ^ 2 * C := by ring
          _ ≤ _ := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin.ne]

/-- [INC-P012, Theorem `thm:struct-upper`, last claim] For `Θ ⊆ Θ_B` and a grid with ratio limit
`x ∈ (1, ∞)`, every regular instance `θ ∈ Θ` with `C_∂(θ) = C(θ)` has `κ(θ) = x² C(θ)`: the lower
bound is `regret_limsup_boundary`, the upper bound `BSP(ε)` with `ε → 0`. -/
theorem batchEndConstant_eq_of_regular {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ)
    (hC : Incognita.BatchedBandits.boundaryConstant Θ θ =
      Incognita.BatchedBandits.structuredConstant Θ θ) :
    Incognita.BatchedBandits.batchEndConstant Θ g θ =
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  have hS : IsStructuredClass Θ :=
    ⟨hΘ.trans isStructuredClass_bernoulliClass.1,
      fun θ h ↦ isStructuredClass_bernoulliClass.2 θ (hΘ h)⟩
  refine le_antisymm ?_ (le_iInf₂ fun alg halg ↦
    hC ▸ regret_limsup_boundary hS g hx hg alg halg.1 halg.2 θ hθ)
  have e := (Fintype.equivFin α).symm
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * x ^ 2) * structuredConstant Θ θ)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 + 0) * x ^ 2) * structuredConstant Θ θ)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds))
      (Or.inr (bsp_allocation_cost hΘ (ε := 1 / 2) (by norm_num) rfl hθ rfl).1.ne)
  rw [add_zero, one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  exact (batchEndConstant_le _ ((bsp_infoModel_zero hΘ e hε).2.isBatched g)
    (bsp_isConsistent hΘ e hε g hx hg)).trans (bsp_limsup_regret hΘ e hε g hx hg θ hθ hr)

end Incognita.P012
