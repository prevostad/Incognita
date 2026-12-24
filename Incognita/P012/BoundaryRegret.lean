/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LowerBound
public import Incognita.P011.Approach
public import Incognita.P012.TwoAhead
public import Incognita.P012.TwoLevel

/-! # P012, Theorems `thm:boundary` and `thm:twolevel`: the lower bounds of the regret

Proofs of the frozen statements of [INC-P012, Theorems `thm:boundary` and `thm:twolevel`], each with
exactly the type of `Incognita.Statements.P012.<name>`:

* `regret_liminf_twoLevel` (`thm:twolevel`(i)): `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C_x(θ)` when the
  counts are logarithmic;
* `regret_limsup_twoLevel` (`thm:twolevel`(ii)): `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C_x(θ)`;
* `regret_liminf_boundary`, `regret_limsup_boundary` (`thm:boundary`(i), second claim, and (ii)):
  the same with `x² C_∂(θ)`, which is at most `C_x(θ)` (`mul_boundaryConstant_le_twoLevelConstant`).

The proof of `thm:twolevel` is the paper's: a limit of the normalised counts
`E_θ[N_b(t_ℓ)] / log t_ℓ` satisfies the constraints of `C_x(θ)`, by `one_batch_ahead` for the
confusing instances and `two_batches_ahead` for the alternatives at the boundary. The limit is taken
along an ultrafilter instead of a subsequence. Since `two_batches_ahead` does not need `x > 1`, the
case `x = 1` is not apart, and `thm:boundary` is deduced from `thm:twolevel`. When the counts are
not logarithmic, `frequently_lt_regret_div_log_t_of_not_isBigO` gives an infinite `limsup`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

section Limit

variable {K : ℕ} (g : Grid K) {α : Type*} [Fintype α]

/-- **The constraints of the limit** [INC-P012, proof of Theorem `thm:twolevel`, Steps 1 and 2].
Let `log t_(ℓ+j) / log t_ℓ → y` and `liminf_ℓ (∑_b n_b(ℓ) d_b) / log t_(ℓ+j) ≥ 1` with finite
`d_b ≥ 0`, `d_a = 0`. If `n_b(ℓ) / log t_ℓ → η_b` along a filter `u ≤ atTop` for every `b ≠ a`, then
`∑_b η_b d_b ≥ y`. -/
lemma le_sum_mul_of_tendsto {n : α → ℕ → ℝ} {d : α → ℝ≥0∞} (hd : ∀ b, d b ≠ ∞) {a : α}
    (hda : d a = 0) {j : ℕ} {y : ℝ}
    (hy : Tendsto (fun ℓ ↦ Real.log (g.t (ℓ + j)) / Real.log (g.t ℓ)) atTop (𝓝 y))
    (h : 1 ≤ liminf (fun ℓ ↦ (∑ b, ENNReal.ofReal (n b ℓ) * d b) /
      ENNReal.ofReal (Real.log (g.t (ℓ + j)))) atTop)
    {u : Filter ℕ} [u.NeBot] (hu : u ≤ atTop) {η : α → ℝ≥0}
    (hη : ∀ b ≠ a, Tendsto (fun ℓ ↦ n b ℓ / Real.log (g.t ℓ)) u (𝓝 (η b))) :
    ENNReal.ofReal y ≤ ∑ b, (η b : ℝ≥0∞) * d b := by
  have hlim : Tendsto (fun ℓ ↦ ∑ b, ENNReal.ofReal (n b ℓ / Real.log (g.t ℓ)) * d b) u
      (𝓝 (∑ b, (η b : ℝ≥0∞) * d b)) := by
    refine tendsto_finsetSum _ fun b _ ↦ ?_
    rcases eq_or_ne b a with rfl | hb
    · simp [hda]
    · have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hη b hb)) (Or.inr (hd b))
      rwa [ENNReal.ofReal_coe_nnreal] at this
  have hprod : (fun ℓ ↦ ENNReal.ofReal (Real.log (g.t (ℓ + j)) / Real.log (g.t ℓ))) *
      (fun ℓ ↦ (∑ b, ENNReal.ofReal (n b ℓ) * d b) / ENNReal.ofReal (Real.log (g.t (ℓ + j))))
        =ᶠ[atTop] fun ℓ ↦ ∑ b, ENNReal.ofReal (n b ℓ / Real.log (g.t ℓ)) * d b := by
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have h0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ
    have h1 : 0 < Real.log (g.t (ℓ + j)) := g.logEnd_pos (ℓ := ℓ + j) (by omega)
    have hcancel := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofReal_ne_top
    simp only [Pi.mul_apply, ENNReal.ofReal_div_of_pos h0]
    simp only [div_eq_mul_inv]
    calc _ = ENNReal.ofReal (Real.log (g.t (ℓ + j))) * (ENNReal.ofReal (Real.log (g.t (ℓ + j))))⁻¹ *
          ((∑ b, ENNReal.ofReal (n b ℓ) * d b) * (ENNReal.ofReal (Real.log (g.t ℓ)))⁻¹) := by ring
      _ = _ := by
          rw [hcancel, one_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
  calc ENNReal.ofReal y = ENNReal.ofReal y * 1 := (mul_one _).symm
    _ ≤ liminf (fun ℓ ↦ ENNReal.ofReal (Real.log (g.t (ℓ + j)) / Real.log (g.t ℓ))) atTop *
        liminf (fun ℓ ↦ (∑ b, ENNReal.ofReal (n b ℓ) * d b) /
          ENNReal.ofReal (Real.log (g.t (ℓ + j)))) atTop := by
        rw [(ENNReal.tendsto_ofReal hy).liminf_eq]
        gcongr
    _ ≤ _ := ENNReal.le_liminf_mul
    _ = liminf (fun ℓ ↦ ∑ b, ENNReal.ofReal (n b ℓ / Real.log (g.t ℓ)) * d b) atTop :=
        liminf_congr hprod
    _ ≤ liminf (fun ℓ ↦ ∑ b, ENNReal.ofReal (n b ℓ / Real.log (g.t ℓ)) * d b) u :=
        liminf_le_liminf_of_le hu
    _ = _ := hlim.liminf_eq

end Limit

/-- [INC-P012, Theorem `thm:twolevel`(i)] Let `Θ` satisfy Assumption `ass:class`. On a grid with
ratio limit `x ≥ 1`, a learner batched on it and consistent at its batch ends on `Θ`, whose counts
are logarithmic at `θ ∈ Θ`, satisfies `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C_x(θ)`. The hypothesis
`1 ≤ x` is not used; it is named `_hx`. -/
theorem regret_liminf_twoLevel {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (_hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) :
    Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
      Filter.liminf (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  set a := bestArm θ with ha_def
  set n : α → ℕ → ℝ := fun b ℓ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit θ)) with hn_def
  have hn0 : ∀ b ℓ, 0 ≤ n b ℓ := fun b ℓ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  by_contra! hlt
  obtain ⟨r, hr, hrC⟩ := exists_between hlt
  refine absurd hrC (not_lt.2 ?_)
  -- an ultrafilter `u ≤ atTop` along which the normalised regret is below `r`
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hr
  have hne := frequently_iff_neBot.1 hfreq
  obtain ⟨u, hle⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 {ℓ | ENNReal.ofReal ((∑ b, gap θ b * n b ℓ) /
    Real.log (g.t ℓ)) < r})
  have hu : (u : Filter ℕ) ≤ atTop := hle.trans inf_le_left
  have hur : ∀ᶠ ℓ in (u : Filter ℕ), ENNReal.ofReal ((∑ b, gap θ b * n b ℓ) /
      Real.log (g.t ℓ)) < r := hle.trans inf_le_right (mem_principal_self _)
  -- a limit `η` of the normalised counts of the sub-optimal arms along `u`
  obtain ⟨C, hC0, hC⟩ := exists_integral_pullCount_le_mul_log g alg θ hlog
  have hex : ∃ η : α → ℝ≥0, ∀ b ≠ a,
      Tendsto (fun ℓ ↦ n b ℓ / Real.log (g.t ℓ)) u (𝓝 (η b)) := by
    have hb' : ∀ b, ∃ e : ℝ≥0, b ≠ a → Tendsto (fun ℓ ↦ n b ℓ / Real.log (g.t ℓ)) u (𝓝 e) := by
      intro b
      by_cases hba : b = a
      · exact ⟨0, fun h ↦ absurd hba h⟩
      have hmem : ∀ᶠ ℓ in (u : Filter ℕ), n b ℓ / Real.log (g.t ℓ) ∈ Set.Icc 0 C := by
        filter_upwards [hu hC, hu (eventually_ge_atTop 1)] with ℓ hℓ hℓ1
        have h0 : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ1
        exact ⟨div_nonneg (hn0 b ℓ) h0.le, (div_le_iff₀ h0).2 (hℓ b hba)⟩
      obtain ⟨e, he, hle⟩ := isCompact_Icc.ultrafilter_le_nhds
        (u.map fun ℓ ↦ n b ℓ / Real.log (g.t ℓ)) (le_principal_iff.2 hmem)
      exact ⟨⟨e, he.1⟩, fun _ ↦ hle⟩
    exact ⟨fun b ↦ (hb' b).choose, fun b ↦ (hb' b).choose_spec⟩
  obtain ⟨η, hη⟩ := hex
  -- the cost of `η` is at most `r`
  have hcost : ∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) ≤ r := by
    have hlim : Tendsto (fun ℓ ↦ ∑ b, ENNReal.ofReal (n b ℓ / Real.log (g.t ℓ)) *
        ENNReal.ofReal (gap θ b)) u (𝓝 (∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b))) := by
      refine tendsto_finsetSum _ fun b _ ↦ ?_
      rcases eq_or_ne b a with rfl | hba
      · simp [ha_def, gap_bestArm]
      · have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hη b hba))
          (Or.inr (ENNReal.ofReal_ne_top (r := gap θ b)))
        rwa [ENNReal.ofReal_coe_nnreal] at this
    refine le_of_tendsto hlim ?_
    filter_upwards [hur] with ℓ hℓ
    refine le_of_eq_of_le ?_ hℓ.le
    have hl0 : 0 ≤ Real.log (g.t ℓ) := Real.log_natCast_nonneg _
    rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun b _ ↦
      div_nonneg (mul_nonneg gap_nonneg (hn0 b ℓ)) hl0]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hn0 b ℓ) hl0)]
    congr 1
    ring
  -- the weights `η + δ` satisfy the constraints, for every `δ > 0`
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set S : ℝ≥0 := ∑ b, (gap θ b).toNNReal with hS
  set δ : ℝ≥0 := ε / (S + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  have hmono : ∀ d : α → ℝ≥0∞, ∑ b, (η b : ℝ≥0∞) * d b ≤ ∑ b, ((η b + δ : ℝ≥0) : ℝ≥0∞) * d b :=
    fun d ↦ Finset.sum_le_sum fun b _ ↦ by
      gcongr
      exact le_self_add
  calc twoLevelConstant Θ x θ
      ≤ ∑ b, ((η b + δ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (gap θ b) := by
        refine iInf₂_le (fun b ↦ η b + δ) ⟨fun l hl ↦ ?_, fun l0 hl0 ↦ ?_⟩
        · by_cases hfin : ∀ b, klDiv (θ b) (l b) ≠ ∞
          · exact (le_sum_mul_of_tendsto g hfin (by rw [hl.1.2, klDiv_self])
              (Incognita.P011.tendsto_log_t_succ_div g hg)
              (one_batch_ahead hΘ g alg hb hc θ hθ hl.1.1 (bestArm_ne_of_mem_confusing hl)) hu
              hη).trans (hmono _)
          · obtain ⟨b, hb⟩ := not_forall_not.1 hfin
            refine le_top.trans_eq (ENNReal.sum_eq_top.2 ⟨b, Finset.mem_univ b, ?_⟩).symm
            rw [hb, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (by positivity))]
        · exact (le_sum_mul_of_tendsto g hl0.2.2.1 (by rw [hl0.2.1, klDiv_self])
            (g.tendsto_log_t_add_two_div_log_t hg)
            (two_batches_ahead hΘ g alg hb hc θ hθ hlog hl0) hu hη).trans (hmono _)
    _ = ∑ b, (η b : ℝ≥0∞) * ENNReal.ofReal (gap θ b) + (δ * S : ℝ≥0) := by
        simp_rw [ENNReal.coe_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [ENNReal.coe_mul, hS, ENNReal.ofNNReal_finsetSum]
        rfl
    _ ≤ r + ε := by
        refine add_le_add hcost (ENNReal.coe_le_coe.2 ?_)
        rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        gcongr
        exact le_self_add

/-- [INC-P012, Theorem `thm:twolevel`(ii)] In the setting of `regret_liminf_twoLevel`, without the
hypothesis on the counts, `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C_x(θ)`. -/
theorem regret_limsup_twoLevel {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Incognita.BatchedBandits.twoLevelConstant Θ x θ ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  by_cases hlog : ∀ b, b ≠ bestArm θ → (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ))) =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ)
  · exact (regret_liminf_twoLevel hΘ g hx hg alg hb hc θ hθ hlog).trans liminf_le_limsup
  · push Not at hlog
    obtain ⟨b, hba, hlog⟩ := hlog
    obtain ⟨a, ha⟩ := hΘ.2 θ hθ
    rw [bestArm_eq_of_forall_gap_pos ha] at hba
    -- counts that are not logarithmic: the `limsup` is infinite
    refine le_top.trans_eq (ENNReal.eq_top_of_forall_nnreal_le fun r ↦
      le_limsup_of_frequently_le ?_ (by isBoundedDefault)).symm
    refine (frequently_lt_regret_div_log_t_of_not_isBigO g (ha b hba) hlog r).mono fun ℓ hℓ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hℓ.le

/-- [INC-P012, Theorem `thm:boundary`(i), second claim] Let `Θ` satisfy Assumption `ass:class`. On a
grid with ratio limit `x > 1`, a learner batched on it and consistent at its batch ends on `Θ`,
whose counts are logarithmic at `θ ∈ Θ`, satisfies `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C_∂(θ)`: by
`regret_liminf_twoLevel`, as `x² C_∂(θ) ≤ C_x(θ)`. -/
theorem regret_liminf_boundary {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ ≤
      Filter.liminf (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop :=
  (mul_boundaryConstant_le_twoLevelConstant (by linarith)).trans
    (regret_liminf_twoLevel hΘ g hx.le hg alg hb hc θ hθ hlog)

/-- [INC-P012, Theorem `thm:boundary`(ii)] In the setting of `regret_liminf_boundary`, without the
hypothesis on the counts, `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C_∂(θ)`. -/
theorem regret_limsup_boundary {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.boundaryConstant Θ θ ≤
      Filter.limsup (fun ℓ : ℕ ↦
        ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop :=
  (mul_boundaryConstant_le_twoLevelConstant (by linarith)).trans
    (regret_limsup_twoLevel hΘ g hx.le hg alg hb hc θ hθ)

end Incognita.P012
