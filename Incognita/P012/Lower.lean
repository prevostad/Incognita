/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import Incognita.BatchedBandits.TwoBatchesAhead

/-! # P012, Proposition `prop:lower` and Theorem `thm:main`(i): one batch ahead

Proofs of the frozen statements of [INC-P012, Proposition `prop:lower` and Theorem `thm:main`(i)],
each with exactly the type of `Incognita.Statements.P012.<name>`:

* `one_batch_ahead` (`prop:lower`(i)): the information gathered by `t_ℓ` against an instance `λ ∈ Θ`
  with another optimal arm is at least `(1 - o(1)) log t_(ℓ+1)`;
* `regret_one_batch_ahead`, `regret_lower_of_finite_confusing` (`prop:lower`(ii)): if `Λ(θ)` is
  finite, `liminf_ℓ R_θ(t_ℓ) / log t_(ℓ+1) ≥ C(θ)` and `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x C(θ)`;
* `regret_lower_finite` (`thm:main`(i)): the same bound `x C(θ)` for a finite class.

The change of measure is `exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo`, the version for two
arbitrary bandits of `Incognita.BatchedBandits.exp_neg_le_of_seesRewardsUpTo` (two bandits that
differ at one arm). As there, the Bretagnolle–Huber inequality on the event `{2 N_a(M) ≥ M}`
replaces the paper's data processing for the binary relative entropy; the arm is `a = a⋆(λ)`,
sub-optimal under `θ`, where the paper follows `a⋆(θ)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

section OneBatch

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Finite-horizon inequality one batch ahead, for two arbitrary bandits** [INC-P012,
Lemma `lem:censored` and proof of Proposition `prop:lower`, Step 2]. Let the policies of `alg` at
the rounds `n < M` see the rewards of the rounds `< r` only, `r ≤ M`, `0 < M`. If the divergence `D`
between the laws of the first `r` rounds under `ν` and `ν'` is finite, then for every arm `a`,
`exp (-D) / 2 ≤ 2 E_ν[N_a(M)] / M + 2 (M - E_ν'[N_a(M)]) / M`. -/
lemma exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo {alg : Algorithm Unit α ℝ} {r M : ℕ}
    (hrM : r ≤ M) (hM : 0 < M) (halg : ∀ n < M, SeesRewardsUpTo alg n r) (ν ν' : Kernel α ℝ)
    [IsMarkovKernel ν] [IsMarkovKernel ν'] (a : α)
    (hD : klDiv ((trajMeasure alg (Environment.bandit ν)).map (IT.hist r))
      ((trajMeasure alg (Environment.bandit ν')).map (IT.hist r)) ≠ ∞) :
    Real.exp (-(klDiv ((trajMeasure alg (Environment.bandit ν)).map (IT.hist r))
      ((trajMeasure alg (Environment.bandit ν')).map (IT.hist r))).toReal) / 2 ≤
      2 * (∫ ω, (pullCount IT.action a M ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) / M +
        2 * (M - ∫ ω, (pullCount IT.action a M ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν'))) / M := by
  -- the switched environment: `ν'` before `r`, `ν` afterwards
  let e : Environment Unit α ℝ :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r then ν'.prodMkLeft _ else ν.prodMkLeft _
      isMarkovKernel_feedback := fun n ↦ by
        by_cases hn : n < r
        · simp only [hn, ↓reduceIte]
          infer_instance
        · simp only [hn, ↓reduceIte]
          infer_instance }
  set G' : Set (Hist Unit α ℝ M) := {h | (M : ℝ) ≤ 2 * (pullCount' M h a : ℝ)} with hG'
  have hG'm : MeasurableSet G' := measurableSet_le measurable_const
    ((Measurable.of_discrete.comp (measurable_pullCount' M a)).const_mul 2)
  set G := {ω : ℕ → Round Unit α ℝ | (M : ℝ) ≤ 2 * (pullCount IT.action a M ω : ℝ)} with hG
  have hGG' : IT.hist M ⁻¹' G' = G := by
    ext ω
    simp only [Set.mem_preimage, hG', hG, Set.mem_ofPred_eq]
    rw [← IT.history_obs_action_feedback,
      ← pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)]
  -- under `ν'` and under `e`, `Gᶜ` has the same probability (masked histories at `r`)
  have hlawG : (trajMeasure alg e).real Gᶜ =
      (trajMeasure alg (Environment.bandit ν')).real Gᶜ := by
    set Ym : ℕ → (ℕ → Round Unit α ℝ) → ℝ := fun n ↦ if n < r then IT.feedback n else fun _ ↦ 0
      with hYm
    have hYmm : ∀ n, Measurable (Ym n) := fun n ↦ by
      by_cases hn : n < r
      · simp only [hYm, hn, ↓reduceIte]
        exact IT.measurable_feedback n
      · simp only [hYm, hn, ↓reduceIte]
        exact measurable_const
    have hmeas : Measurable (history IT.obs IT.action Ym M) :=
      measurable_history IT.measurable_obs IT.measurable_action hYmm M
    have hpre : history IT.obs IT.action Ym M ⁻¹' G'ᶜ = Gᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, hG', hG, Set.mem_ofPred_eq]
      rw [← pullCount_eq_pullCount' (O := IT.obs) (R' := Ym)]
    have hlaw := map_history_ite_lt_eq (M := M) alg (env := e)
      (env' := Environment.bandit ν') (fun n hn ↦ by simp [e, hn]) halg 0
    rw [← hpre, ← map_measureReal_apply hmeas hG'm.compl, hlaw,
      map_measureReal_apply hmeas hG'm.compl]
  -- Bretagnolle–Huber between `ν` and `e` on the first `M` rounds
  have hKL := klDiv_map_hist_switch alg ν ν' (env := e) hrM (fun n hn ↦ by simp [e, hn])
    (fun n hn ↦ by simp [e, not_lt.mpr hn])
  have hBH := LMLExplore.exp_neg_klDiv_div_two_le hG'm (hKL.trans_ne hD)
  rw [hKL, map_measureReal_apply (IT.measurable_hist M) hG'm,
    map_measureReal_apply (IT.measurable_hist M) hG'm.compl, Set.preimage_compl, hGG',
    hlawG] at hBH
  exact hBH.trans (add_le_add (measureReal_le_two_mul_integral_pullCount_div alg _ a hM)
    (measureReal_compl_le_two_mul_sub_integral_pullCount_div alg _ a hM))

variable [Fintype α]

/-- [INC-P012, Lemma `lem:censored`] The divergence between the laws of the first `r` rounds under
two bandits is `∑_b E_ν[N_b(r)] KL(ν_b, ν'_b)`, with the expectations as real integrals. The
actions of the next batch, which the paper's observations `O_ℓ` contain, are not part of this
history: `exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo` accounts for them. -/
lemma klDiv_map_hist_eq_sum (alg : Algorithm Unit α ℝ) (ν ν' : Kernel α ℝ) [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (r : ℕ) :
    klDiv ((trajMeasure alg (Environment.bandit ν)).map (IT.hist r))
        ((trajMeasure alg (Environment.bandit ν')).map (IT.hist r)) =
      ∑ b, ENNReal.ofReal (∫ ω, (pullCount IT.action b r ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) * klDiv (ν b) (ν' b) := by
  rw [← IT.history_obs_action_feedback, (IT.isAlgEnvSeq_trajMeasure alg
    (Environment.bandit ν)).klDiv_map_history_eq_sum_pullCount
    (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν')) r]
  simp_rw [LMLExplore.lintegral_pullCount_eq_ofReal_integral IT.measurable_action]

end OneBatch

section Constant

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] {Θ : Set (Kernel α ℝ)}
  {θ : Kernel α ℝ}

/-- A confusing instance of `θ` has another optimal arm than `θ` [INC-P012, Definition
`def:gl`]. -/
lemma bestArm_ne_of_mem_confusing {l : Kernel α ℝ} (hl : l ∈ confusing Θ θ) :
    bestArm l ≠ bestArm θ := fun h ↦
  (hl.2 (bestArm θ) gap_bestArm).ne' (h ▸ gap_bestArm)

/-- **Scaling in `C(θ)`** [INC-P012, Definition `def:gl`]: if the weight `N` satisfies the
constraints of `C(θ)` with the level `c` in place of `1`, then `c C(θ) ≤ ∑_b N_b Δ_b(θ)`, by the
weight `N / c`. -/
lemma mul_structuredConstant_le_sum {N : α → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h : ∀ l ∈ confusing Θ θ, c ≤ ∑ b, N b * klDiv (θ b) (l b)) :
    c * structuredConstant Θ θ ≤ ∑ b, N b * ENNReal.ofReal (gap θ b) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hle : structuredConstant Θ θ ≤ ∑ b, c⁻¹ * N b * ENNReal.ofReal (gap θ b) := by
    refine iInf₂_le (fun b ↦ c⁻¹ * N b) fun l hl ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← ENNReal.inv_mul_cancel hc0 hc]
    gcongr
    exact h l hl
  simp only [mul_assoc, ← Finset.mul_sum] at hle
  calc c * structuredConstant Θ θ ≤ _ := mul_le_mul_right hle c
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- **Counts that satisfy the constraints up to a factor bound `C(θ)`** [INC-P012, proof of
Proposition `prop:lower`, Step 3]: if `n ≥ 0`, `L > 0` and `c L ≤ ∑_b n_b KL(θ_b, λ_b)` for every
confusing instance `λ`, then `c C(θ) ≤ (∑_b Δ_b n_b) / L`. -/
lemma mul_structuredConstant_le {n : α → ℝ} (hn : ∀ b, 0 ≤ n b) {L : ℝ} (hL : 0 < L) {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ∀ l ∈ confusing Θ θ,
      c ≤ (∑ b, ENNReal.ofReal (n b) * klDiv (θ b) (l b)) / ENNReal.ofReal L) :
    c * structuredConstant Θ θ ≤ ENNReal.ofReal ((∑ b, gap θ b * n b) / L) := by
  -- dividing the weights by `L`
  have hscale : ∀ f : α → ℝ≥0∞, (∑ b, ENNReal.ofReal (n b) * f b) / ENNReal.ofReal L =
      ∑ b, ENNReal.ofReal (n b) / ENNReal.ofReal L * f b := fun f ↦ by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, mul_right_comm]
  refine (mul_structuredConstant_le_sum hc fun l hl ↦ (h l hl).trans_eq (hscale _)).trans_eq ?_
  rw [← hscale, ENNReal.ofReal_div_of_pos hL,
    ENNReal.ofReal_sum_of_nonneg fun b _ ↦ mul_nonneg gap_nonneg (hn b)]
  simp_rw [mul_comm (gap θ _), ENNReal.ofReal_mul (hn _)]

end Constant

/-- [INC-P012, Proposition `prop:lower`(i)] Let `Θ` satisfy Assumption `ass:class`, and let a
learner be batched on a grid and consistent at its batch ends on `Θ`. For `θ, λ ∈ Θ` with
`a⋆(λ) ≠ a⋆(θ)`, `liminf_ℓ (1 / log t_(ℓ+1)) ∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ_b) ≥ 1`. -/
theorem one_batch_ahead {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Θ) (hla : Bandits.bestArm l ≠ Bandits.bestArm θ) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
      (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l b)) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  have : IsMarkovKernel l := ⟨fun b ↦ ((hΘ.1 hl).1 b).1⟩
  obtain ⟨aθ, haθ⟩ := hΘ.2 θ hθ
  obtain ⟨a, ha⟩ := hΘ.2 l hl
  rw [bestArm_eq_of_forall_gap_pos haθ, bestArm_eq_of_forall_gap_pos ha] at hla
  refine le_of_forall_lt fun c hc1 ↦ ?_
  obtain ⟨c', hcc', hc'1⟩ := exists_between hc1
  refine hcc'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  have hc'top : c' ≠ ∞ := (hc'1.trans ENNReal.one_lt_top).ne
  -- the exponent `p = 1 - c'` and the accuracy `δ` of consistency
  have hp : 0 < 1 - c'.toReal := by
    have := (ENNReal.toReal_lt_toReal hc'top ENNReal.one_ne_top).2 hc'1
    rw [ENNReal.toReal_one] at this
    linarith
  set p := 1 - c'.toReal
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set δ := 1 / (8 * (Fintype.card α : ℝ)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hδK : (Fintype.card α : ℝ) * δ ≤ 1 / 8 := by
    rw [hδ_def]
    field_simp
    rfl
  have hA := (tendsto_order.1 ((hc θ hθ a (haθ a hla) p hp).comp (tendsto_add_atTop_nat 1))).2 δ hδ
  have hB : ∀ᶠ ℓ in atTop, ∀ b, b ≠ a →
      (∫ ω, (pullCount IT.action b (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit l))) / (g.t (ℓ + 1) : ℝ) ^ p < δ := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = a
    · exact Eventually.of_forall fun _ h ↦ absurd hba h
    · exact ((tendsto_order.1 ((hc l hl b (ha b hba) p hp).comp
        (tendsto_add_atTop_nat 1))).2 δ hδ).mono fun _ h _ ↦ h
  filter_upwards [hA, hB] with ℓ hAℓ hBℓ
  have hMpos : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
  have hM : 0 < g.t (ℓ + 1) := by exact_mod_cast hMpos
  have hlogM : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  have hMp : 0 < (g.t (ℓ + 1) : ℝ) ^ p := Real.rpow_pos_of_pos hMpos p
  rw [← klDiv_map_hist_eq_sum alg θ l (g.t ℓ),
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlogM)) (Or.inl ENNReal.ofReal_ne_top)]
  by_cases hD : klDiv ((trajMeasure alg (Environment.bandit θ)).map (IT.hist (g.t ℓ)))
      ((trajMeasure alg (Environment.bandit l)).map (IT.hist (g.t ℓ))) = ∞
  · rw [hD]
    exact le_top
  have key := (exp_neg_klDiv_map_hist_le_of_seesRewardsUpTo (g.strictMono.monotone (Nat.le_succ ℓ))
    hM (fun n hn ↦ hb.seesRewardsUpTo_of_lt (j := ℓ) hn) θ l a hD).trans
    (two_mul_integral_pullCount_div_add_le_rpow_div alg θ l a hM hδ.le hδK
      ((div_lt_iff₀ hMp).1 hAℓ).le fun b hba ↦ ((div_lt_iff₀ hMp).1 (hBℓ b hba)).le)
  -- taking logarithms
  have hlog := Real.log_le_log (Real.exp_pos _) ((div_le_div_iff_of_pos_right two_pos).1 key)
  rw [Real.log_exp, Real.log_div hMp.ne' hMpos.ne', Real.log_rpow hMpos] at hlog
  rw [← ENNReal.ofReal_toReal hc'top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal hD]
  refine ENNReal.ofReal_le_ofReal ?_
  have : p * Real.log (g.t (ℓ + 1)) =
      Real.log (g.t (ℓ + 1)) - c'.toReal * Real.log (g.t (ℓ + 1)) := by ring
  linarith

/-- [INC-P012, Proposition `prop:lower`(ii), first claim] In the setting of `one_batch_ahead`, if
`Λ(θ)` is finite, then `liminf_ℓ R_θ(t_ℓ) / log t_(ℓ+1) ≥ C(θ)`: for `c < 1` and `ℓ` large, the
weights `E_θ[N_b(t_ℓ)] / (c log t_(ℓ+1))` satisfy the finitely many constraints of `C(θ)`. -/
theorem regret_one_batch_ahead {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc1 ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have hev : ∀ᶠ ℓ in atTop, ∀ l ∈ confusing Θ θ,
      c < (∑ b, ENNReal.ofReal (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit θ))) * klDiv (θ b) (l b)) /
          ENNReal.ofReal (Real.log (g.t (ℓ + 1))) :=
    hfin.eventually_all.2 fun l hl ↦ eventually_lt_of_lt_liminf (hc1.trans_le
      (one_batch_ahead hΘ g alg hb hc θ hθ hl.1.1 (bestArm_ne_of_mem_confusing hl)))
  filter_upwards [hev] with ℓ hℓ
  exact mul_structuredConstant_le (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (g.logEnd_pos (ℓ := ℓ + 1) (by omega)) (hc1.trans ENNReal.one_lt_top).ne
    fun l hl ↦ (hℓ l hl).le

/-- [INC-P012, Proposition `prop:lower`(ii), second claim] In the setting of `one_batch_ahead`, on a
grid with ratio limit `x`, if `Λ(θ)` is finite, then `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x C(θ)`:
`log t_(ℓ+1) = x_(ℓ+1) log t_ℓ`. The hypothesis `1 ≤ x` is not used; it is named `_hx`. -/
theorem regret_lower_of_finite_confusing {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (_hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hfin : (Incognita.BatchedBandits.confusing Θ θ).Finite) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop := by
  have hratio : liminf (fun ℓ ↦ ENNReal.ofReal (g.ratio (ℓ + 1))) atTop = ENNReal.ofReal x :=
    (ENNReal.tendsto_ofReal (hg.comp (tendsto_add_atTop_nat 1))).liminf_eq
  rw [← hratio]
  refine (mul_le_mul_right (regret_one_batch_ahead hΘ g alg hb hc θ hθ hfin) _).trans
    (ENNReal.le_liminf_mul.trans_eq (liminf_congr ?_))
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have h0 : Real.log (g.t ℓ) ≠ 0 := (g.logEnd_pos hℓ).ne'
  have h1 : Real.log (g.t (ℓ + 1)) ≠ 0 := (g.logEnd_pos (ℓ := ℓ + 1) (by omega)).ne'
  have h2 : Real.log (g.t (ℓ + 1)) = g.ratio (ℓ + 1) * Real.log (g.t ℓ) := g.logEnd_succ_eq hℓ
  have hr : g.ratio (ℓ + 1) ≠ 0 := fun h ↦ h1 (by rw [h2, h, zero_mul])
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (zero_le_one.trans (g.one_le_ratio _)), h2]
  congr 1
  field_simp

/-- [INC-P012, Theorem `thm:main`(i)] Let `Θ` be finite and satisfy Assumption `ass:class`. On every
grid with ratio limit `x ≥ 1`, every learner batched on it and consistent at its batch ends on `Θ`
satisfies `liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x C(θ)` for every `θ ∈ Θ`. The covering allocation `w` and
the margin `ε` of the theorem's preamble are not used; they are named `_hw` and `_hε`. -/
theorem regret_lower_finite {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (hfin : Θ.Finite) {w : α → NNReal} (_hw : Incognita.BatchedBandits.IsCovering Θ w)
    {ε : ℝ} (_hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ ≤ Filter.liminf (fun ℓ : ℕ ↦
      ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
        Real.log (g.t ℓ))) Filter.atTop :=
  regret_lower_of_finite_confusing hΘ g hx hg alg hb hc θ hθ (hfin.subset fun _ hl ↦ hl.1.1)

end Incognita.P012
