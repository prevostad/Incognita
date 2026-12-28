/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.ExactAsymptotics
public import Incognita.P016.SourceBudget
public import Incognita.TransferBandits.RelationsP013

/-! # Relations between P016 and P013

The statements of [INC-P016] (`papers/P016-value-of-source-data`) against those of [INC-P013]. The
implying results are hypotheses, in the form of their frozen statements.

## Main statements

* `Relations.lower_bound_of_sample_path_lower_bound`: [INC-P016, Theorem `thm:main`(iii)], for
  random source sizes, implies the lower bound of [INC-P013, Proposition `prop:lower`], for
  deterministic sizes, with the same constant `D_a(c̄_a)`.
* `Relations.rounded_pulls_of_sample_path_lower_bound_of_refined_upper_bound`: for every source
  strategy, if the arm is not critical or its ratios are tight, the lower bound of [INC-P016,
  Theorem `thm:main`(iii)] and the upper bound of [INC-P013, Theorem `thm:refined`(ii)] meet on the
  rounded learners: `E[N_a(T)] / log T` and `E[D_a(N'_a(T) / log T)]` differ by `o(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal Topology

namespace Incognita.TransferBandits.Relations

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- **Implication** [INC-P016, `thm:main`(iii) ⇒ INC-P013, `prop:lower`]: the lower bound for random
sizes, taken as a hypothesis in the form of its frozen statement at the learner and at the
deterministic sizes at hand, gives `liminf_T E[N_a(T)] / log T ≥ D_a(c̄_a)` with
`c̄_a = limsup_T N'_a(T) / log T < ∞`. The ratios are bounded, hence tight, and `D_a` is continuous
and nonincreasing. Same class of learners and same constant. -/
lemma lower_bound_of_sample_path_lower_bound {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (N' : ℕ → α → ℕ)
    {π : TransferAlgorithm α} (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hpath : IsSourceStrategy (fun T ↦ constSize (N' T)) →
      IsConsistentUnder (unitDriftClass 𝓕 L) (fun T ↦ constSize (N' T)) (fun _ ↦ π.toPriorData) →
      ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' (fun T ↦ constSize (N' T)) a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
            ∂(sourceGame ν' (fun T ↦ constSize (N' T)) ν (fun _ ↦ π.toPriorData) T) ≤
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
            ∂(sourceGame ν' (fun T ↦ constSize (N' T)) ν (fun _ ↦ π.toPriorData) T)) /
            ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε)
    (hcbar : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞) :
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)) atTop := by
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (limsup (fun T : ℕ ↦
    (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ ENNReal.toReal_nonneg
  -- the ratios are eventually at most `c + δ`
  have hev : ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℕ in atTop, (N' T a : ℝ) ≤ (c + δ) * Real.log T := by
    intro δ hδ
    have hlt : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop <
        ENNReal.ofReal (c + δ) := by
      rw [← ENNReal.ofReal_toReal hcbar.ne, ← hc]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 2] with T hT hT2
    have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hl] at hT
    exact ((div_lt_iff₀ hl).1 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hT)).le
  -- hence bounded for `T ≥ 2`, and tight
  have htight : HasTightRatio ν' (fun T ↦ constSize (N' T)) a := by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hev 1 one_pos)
    obtain ⟨B, hB⟩ := ((Finset.range T₀).image fun T ↦ (N' T a : ℝ) / Real.log T).bddAbove
    refine P016.hasTightRatio_constSize (B := max B (c + 1)) ν' fun T hT2 ↦ ?_
    have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
    rcases lt_or_ge T T₀ with hT | hT
    · exact (div_le_iff₀ hl).1 ((hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_range.2 hT)))).trans (le_max_left _ _))
    · exact (hT₀ T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le)
  have h := hpath (fun T ↦ isSizeRule_constSize (N' T))
    ((isConsistentUnder_constSize_iff _ N' π).2 hπ) (.inr htight)
  have hint : ∀ T : ℕ,
      ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
        ∂(sourceGame ν' (fun T ↦ constSize (N' T)) ν (fun _ ↦ π.toPriorData) T) =
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (N' T a / Real.log T)) := fun T ↦
    P016.lintegral_comp_sourceCount_constSize ν ν' N' (fun _ ↦ π.toPriorData) T a
      (fun k ↦ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (k / Real.log T)))
  simp only [hint] at h
  simp only [sourceGame_toPriorData] at h
  obtain ⟨hcont, hanti⟩ :=
    P016.continuousOn_antitoneOn_unitArmConstant h𝓕 (hL a) hνν'.1 hνν'.2.1 ha
  -- the bound at `c + δ`, then `δ → 0`
  have hδ : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c + δ)) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν π T)) / ENNReal.ofReal (Real.log T)) atTop := by
    refine fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [← tsub_le_iff_right]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h ε (NNReal.coe_pos.2 hε), hev δ hδ, eventually_ge_atTop 2] with T h1 h2 hT2
    have hl : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
    rw [tsub_le_iff_right, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal (hanti (Set.mem_Ici.2 (by positivity))
      (Set.mem_Ici.2 (by positivity)) ((div_le_iff₀ hl).2 h2))).trans h1
  rw [← hc]
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (c + δ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a c))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp
      ((hcont c (Set.mem_Ici.2 hc0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact ((continuous_const_add c).tendsto' 0 c (add_zero c)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Set.mem_Ici.2 (add_nonneg hc0 (Set.mem_Ioi.1 hδ).le)
  exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with δ h using hδ δ h)

omit [MeasurableSingletonClass α] in
/-- **Lower against upper bound** [INC-P016, `thm:main`(iii) and INC-P013, `thm:refined`(ii)]: for a
source strategy, the rounded learners of [INC-P013] are consistent, so if the arm is not critical or
its ratios are tight, the lower bound applies to them and meets their upper bound:
`E[N_a(T)] / log T = E[D_a(N'_a(T) / log T)] + o(1)`. No contradiction; the rounded learners are,
like Capped-Transfer [INC-P016, `cor:exact`], first-order optimal in expectation for random sizes.
-/
lemma rounded_pulls_of_sample_path_lower_bound_of_refined_upper_bound {𝓕 : Set (ℝ → ℝ)}
    {L : α → ℝ} {π : TransferAlgorithm α} (hcons : IsConsistentOn (unitDriftClass 𝓕 L) π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {ρ : ℕ → SourceSpace α → α → ℕ}
    (hρ : IsSourceStrategy ρ) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcrit : ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a)
    (hpath : SourceAssumption (unitDriftClass 𝓕 L) ν' ρ (fun _ ↦ π.toPriorData) →
      (ν a)[id] < bestMean ν → ¬ IsCriticalArm 𝓕 L ν ν' a ∨ HasTightRatio ν' ρ a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
            ∂(sourceGame ν' ρ ν (fun _ ↦ π.toPriorData) T) ≤
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(sourceGame ν' ρ ν (fun _ ↦ π.toPriorData) T)) /
            ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop,
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T) ≤
        ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((ρ T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν') + ENNReal.ofReal ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((ρ T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν') ≤
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T) + ENNReal.ofReal ε ∧
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
          ENNReal.ofReal (Real.log T) ≤
        ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((ρ T ω a : ℝ) / Real.log T))
          ∂(sourceMeasure ν') + ENNReal.ofReal ε := by
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  have hunder : IsConsistentUnder (unitDriftClass 𝓕 L) ρ (fun _ ↦ π.toPriorData) := by
    intro ν₁ ν₁' h₁ k hk c hc
    have : Nonempty α := ⟨k⟩
    simpa only [sourceGame_toPriorData] using
      hcons ν₁ ν₁' h₁ ρ hρ k (exists_lt_of_lt_ciSup hk) c hc
  have hint : ∀ T : ℕ,
      ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
        ∂(sourceGame ν' ρ ν (fun _ ↦ π.toPriorData) T) =
      ∫⁻ ω, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a ((ρ T ω a : ℝ) / Real.log T))
        ∂(sourceMeasure ν') := fun T ↦
    P016.lintegral_comp_sourceCount ν ν' (fun T ↦ (hρ T).measurable) (fun _ ↦ π.toPriorData) T a
      (fun k ↦ ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (k / Real.log T)))
  have hlow := hpath (.inl ⟨hρ, hunder⟩) ha hcrit ε hε
  simp only [hint] at hlow
  simp only [sourceGame_toPriorData] at hlow
  exact hlow.and (hup ε hε)

end Incognita.TransferBandits.Relations
