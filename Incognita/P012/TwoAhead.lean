/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.CommonMinorant
public import Incognita.P012.Boundary
public import Incognita.P012.Lower

/-! # P012, Lemma `lem:twoahead`: two batches ahead, for a structured class

The information gathered by `t_ℓ` against an alternative at the boundary `λ⁰ ∈ ∂Λ(θ)` covers the
horizon `t_(ℓ+2)` [INC-P012, Lemma `lem:twoahead`, at the index `ℓ + 1`], when the counts of the
sub-optimal arms are logarithmic:
`liminf_ℓ (∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ⁰_b)) / log t_(ℓ+2) ≥ 1` (`two_batches_ahead`).

The route differs from the paper's (tilted measure `λ⁰` in batch `ℓ + 1`, typical values of the
log-likelihood ratios by the law of large numbers). It is that of
`Incognita.BatchedBandits.pow_mul_exp_neg_le_integral_pullCount_div_add`, for whole instances:

* the two instances `λ⁻, λ⁺ ∈ Θ` of Definition `def:boundary`(b) have a common minorant: an
  instance `κ` with `λ^±_b ≥ (1 - η) κ_b`, `κ_a = θ_a` at `a = a⋆(θ)`, and
  `KL(θ_b, κ_b) ≤ KL(θ_b, λ⁰_b) + η` (`exists_minorant_of_mem_boundaryAlternatives`, from
  `Incognita.exists_smul_le_and_klDiv_le_add`);
* a run against `θ` before `t_ℓ` and `κ` afterwards costs the divergence of the first `t_ℓ` rounds
  only (data processing), and passing from `κ` to `λ^±` costs a factor `1 - η` per pull of a
  sub-optimal arm before `t_(ℓ+1)` (`pow_mul_exp_neg_le_of_common_minorant`).

The ratio limit of the grid does not enter, so the paper's hypothesis `x > 1` is not needed. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

section FiniteHorizon

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Finite α] [DecidableEq α] [MeasurableSingletonClass α] in
/-- **Events on the actions, under two environments that agree before `r`.** If the policies at the
rounds `n < M` see the rewards of the rounds `< r` only, an event `G` on the actions of the first
`M` rounds (its membership does not depend on the rewards `Y` of the history) has the same
probability under two environments with the same feedback at the rounds `< r`. -/
lemma trajMeasure_eq_of_feedback_eq {alg : Algorithm Unit α ℝ} {env env' : Environment Unit α ℝ}
    {r M : ℕ} (henv : ∀ n < r, env.feedback n = env'.feedback n)
    (halg : ∀ n < M, SeesRewardsUpTo alg n r) {G : Set (ℕ → Round Unit α ℝ)}
    {G' : Set (Hist Unit α ℝ M)} (hG' : MeasurableSet G')
    (hG : ∀ Y : ℕ → (ℕ → Round Unit α ℝ) → ℝ, history IT.obs IT.action Y M ⁻¹' G' = G) :
    trajMeasure alg env G = trajMeasure alg env' G := by
  have hmeas : Measurable (history IT.obs IT.action
      (fun n ↦ if n < r then IT.feedback (𝓐 := α) (𝓨 := ℝ) (𝓞 := Unit) n else fun _ ↦ 0) M) :=
    measurable_history IT.measurable_obs IT.measurable_action (fun n ↦ by
      split_ifs
      exacts [IT.measurable_feedback n, measurable_const]) M
  rw [← hG, ← Measure.map_apply hmeas hG', map_history_ite_lt_eq alg henv halg 0,
    Measure.map_apply hmeas hG']

/-- **Change of measure to a dominating bandit.** Let the policies of `alg` at the rounds `n < M`
see the rewards of the rounds `< r` only, `r ≤ M`, and let `ρ_a ≥ κ_a` and `ρ_b ≥ c κ_b` for
`b ≠ a`. Then `E_κ[c ^ (r - N_a(r)) 1_G] ≤ P_ρ(G)` for every event `G` on the actions of the first
`M` rounds: only the pulls of the arms `b ≠ a` before `r` cost a factor `c`. -/
lemma setLIntegral_pow_le_of_smul_le {alg : Algorithm Unit α ℝ} {r M : ℕ} (hrM : r ≤ M)
    (halg : ∀ n < M, SeesRewardsUpTo alg n r) {κ ρ : Kernel α ℝ} [IsMarkovKernel κ]
    [IsMarkovKernel ρ] {a : α} {c : ℝ≥0∞} (ha : κ a ≤ ρ a) (hdom : ∀ b ≠ a, c • κ b ≤ ρ b)
    {G : Set (ℕ → Round Unit α ℝ)} {G' : Set (Hist Unit α ℝ M)} (hG' : MeasurableSet G')
    (hG : ∀ Y : ℕ → (ℕ → Round Unit α ℝ) → ℝ, history IT.obs IT.action Y M ⁻¹' G' = G) :
    ∫⁻ ω in G, c ^ (r - pullCount IT.action a r ω) ∂(trajMeasure alg (Environment.bandit κ)) ≤
      trajMeasure alg (Environment.bandit ρ) G := by
  -- the switched environment: `ρ` before `r`, `κ` afterwards
  let e : Environment Unit α ℝ :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r then ρ.prodMkLeft _ else κ.prodMkLeft _
      isMarkovKernel_feedback := fun n ↦ by split_ifs <;> infer_instance }
  have hhist : IT.hist M ⁻¹' G' = G := by rw [← IT.history_obs_action_feedback, hG]
  have hGm : MeasurableSet G := hhist ▸ IT.measurable_hist M hG'
  -- under `ρ` and under `e`, `G` has the same probability (masked histories at `r`)
  have hlaw : trajMeasure alg (Environment.bandit ρ) G = trajMeasure alg e G :=
    trajMeasure_eq_of_feedback_eq (fun n hn ↦ by simp [e, hn]) halg hG' hG
  -- the weights of the change of measure
  set w : ℕ → α → ℝ≥0∞ := fun n b ↦ if n < r ∧ b ≠ a then c else 1 with hw_def
  have hw : ∀ n, Measurable (w n) := fun n ↦ Measurable.of_discrete
  have hfb : ∀ n z, w n z.2 • (Environment.bandit κ).feedback n z ≤ e.feedback n z := by
    intro n z
    rw [feedback_bandit, Kernel.prodMkLeft_apply]
    by_cases hn : n < r
    · simp only [e, hn, ↓reduceIte, Kernel.prodMkLeft_apply]
      by_cases hb : z.2 = a
      · simpa [hw_def, hb] using ha
      · simpa [hw_def, hn, hb] using hdom _ hb
    · simp [e, hw_def, hn]
  have hDm : Measurable fun h : Hist Unit α ℝ M ↦ ∏ i : Fin M, w i (h i).action :=
    Finset.measurable_prod _ fun i _ ↦
      (hw i).comp (Round.measurable_action.comp (measurable_pi_apply i))
  -- the density is `c` to the number of pulls of the arms `b ≠ a` before `r`
  have hdens : ∀ ω : ℕ → Round Unit α ℝ, ∏ i : Fin M, w i (IT.hist M ω i).action =
      c ^ (r - pullCount IT.action a r ω) := fun ω ↦ by
    change ∏ i : Fin M, (if (i : ℕ) < r ∧ IT.action i ω ≠ a then c else 1) = _
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ if i < r ∧ IT.action i ω ≠ a then c else 1) M,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have h1 : (Finset.range M).filter (fun i ↦ i < r ∧ IT.action i ω ≠ a) =
        (Finset.range r).filter (fun i ↦ ¬ IT.action i ω = a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.trans_le hrM, h⟩⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range r)
      (fun i ↦ IT.action i ω = a)
    rw [Finset.card_range] at h2
    rw [h1, pullCount]
    omega
  calc ∫⁻ ω in G, c ^ (r - pullCount IT.action a r ω) ∂(trajMeasure alg (Environment.bandit κ))
      = ∫⁻ h in G', ∏ i : Fin M, w i (h i).action
          ∂((trajMeasure alg (Environment.bandit κ)).map (IT.hist M)) := by
        rw [setLIntegral_map hG' hDm (IT.measurable_hist M), hhist]
        exact setLIntegral_congr_fun hGm fun ω _ ↦ (hdens ω).symm
    _ = ((trajMeasure alg (Environment.bandit κ)).map (IT.hist M)).withDensity
          (fun h ↦ ∏ i : Fin M, w i (h i).action) G' := (withDensity_apply _ hG').symm
    _ ≤ (trajMeasure alg e).map (IT.hist M) G' :=
        Measure.le_iff'.mp (withDensity_map_hist_le alg hw hfb M) G'
    _ = trajMeasure alg (Environment.bandit ρ) G := by
        rw [Measure.map_apply (IT.measurable_hist M) hG', hhist, hlaw]

/-- **Finite-horizon inequality two batches ahead, for whole instances** [INC-P012,
Lemma `lem:twoahead`, Steps 2 to 4]. Let `r₀ ≤ r ≤ M`, `0 < M`, and let the learner see the rewards
before `r₀` at the rounds `< r` and the rewards before `r` at the rounds `< M`. Let the bandits
`κ⁺`, `κ⁻` dominate `κ` at the arm `a` and `c κ` at the other arms, `c ∈ [0, 1]`, let the divergence
between `ν` and `κ` on the first `r₀` rounds be at most `D`, and let
`q = P_ν(r - N_a(r) ≤ L) > 0`. Then
`c ^ L exp (-(D + log 2) / q) ≤ 2 E_{κ⁺}[N_a(M)] / M + 2 (M - E_{κ⁻}[N_a(M)]) / M`. -/
lemma pow_mul_exp_neg_le_of_common_minorant {alg : Algorithm Unit α ℝ} {r₀ r M L : ℕ}
    (hr₀r : r₀ ≤ r) (hrM : r ≤ M) (hM : 0 < M) (halg₀ : ∀ n < r, SeesRewardsUpTo alg n r₀)
    (halg : ∀ n < M, SeesRewardsUpTo alg n r) {ν κ κp κm : Kernel α ℝ} [IsMarkovKernel ν]
    [IsMarkovKernel κ] [IsMarkovKernel κp] [IsMarkovKernel κm] {a : α} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hpa : κ a ≤ κp a) (hma : κ a ≤ κm a)
    (hp : ∀ b ≠ a, ENNReal.ofReal c • κ b ≤ κp b) (hm : ∀ b ≠ a, ENNReal.ofReal c • κ b ≤ κm b)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : klDiv ((trajMeasure alg (Environment.bandit ν)).map (IT.hist r₀))
      ((trajMeasure alg (Environment.bandit κ)).map (IT.hist r₀)) ≤ ENNReal.ofReal D)
    (hq : 0 < (trajMeasure alg (Environment.bandit ν)).real
      {ω | r - pullCount IT.action a r ω ≤ L}) :
    c ^ L * Real.exp (-(D + Real.log 2) / (trajMeasure alg (Environment.bandit ν)).real
        {ω | r - pullCount IT.action a r ω ≤ L}) ≤
      2 * (∫ ω, (pullCount IT.action a M ω : ℝ) ∂(trajMeasure alg (Environment.bandit κp))) / M +
        2 * (M - ∫ ω, (pullCount IT.action a M ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit κm))) / M := by
  set Pκ := trajMeasure alg (Environment.bandit κ)
  set SL := {ω : ℕ → Round Unit α ℝ | r - pullCount IT.action a r ω ≤ L} with hSL
  set q := (trajMeasure alg (Environment.bandit ν)).real SL
  -- Step 1. The switched environment `eQ`: `ν` before `r₀`, `κ` afterwards.
  let eQ : Environment Unit α ℝ :=
    { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
      feedback := fun n ↦ if n < r₀ then ν.prodMkLeft _ else κ.prodMkLeft _
      isMarkovKernel_feedback := fun n ↦ by split_ifs <;> infer_instance }
  set F : Set (Hist Unit α ℝ r) := {h | r - pullCount' r h a ≤ L} with hF
  have hFm : MeasurableSet F := measurableSet_le
    (Measurable.of_discrete.comp (measurable_pullCount' r a)) measurable_const
  have hFpre : ∀ Y : ℕ → (ℕ → Round Unit α ℝ) → ℝ, history IT.obs IT.action Y r ⁻¹' F = SL :=
    fun Y ↦ by
      ext ω
      simp only [Set.mem_preimage, hF, hSL, Set.mem_ofPred_eq]
      rw [← pullCount_eq_pullCount' (O := IT.obs) (R' := Y)]
  have hFhist : IT.hist r ⁻¹' F = SL := by rw [← IT.history_obs_action_feedback, hFpre]
  have hSLm : MeasurableSet SL := hFhist ▸ IT.measurable_hist r hFm
  -- Under `eQ` and under `ν`, `SL` has the same probability (masked histories at `r₀`).
  have hqQ : (trajMeasure alg eQ).real SL = q := congrArg ENNReal.toReal
    (trajMeasure_eq_of_feedback_eq (fun n hn ↦ by simp [eQ, hn]) halg₀ hFm hFpre)
  -- Data processing between `eQ` and `κ` on the histories of the first `r` rounds.
  have hKL : klDiv ((trajMeasure alg eQ).map (IT.hist r)) (Pκ.map (IT.hist r)) ≤
      ENNReal.ofReal D := by
    rw [klDiv_map_hist_switch_left alg ν κ hr₀r (fun n hn ↦ by simp [eQ, hn])
      (fun n hn ↦ by simp [eQ, not_lt.mpr hn])]
    exact hD
  have hkl := (LMLExplore.klBer_measureReal_le_klDiv hFm).trans hKL
  rw [map_measureReal_apply (IT.measurable_hist r) hFm,
    map_measureReal_apply (IT.measurable_hist r) hFm, hFhist, hqQ] at hkl
  have hpp : Real.exp (-(D + Real.log 2) / q) ≤ Pκ.real SL :=
    exp_neg_div_le_of_klBer_le hq measureReal_le_one ⟨measureReal_nonneg, measureReal_le_one⟩
      hD0 hkl
  -- Step 2. The event `G = {M ≤ 2 N_a(M)}` and the changes of measure to `κ⁺` and `κ⁻`.
  set G' : Set (Hist Unit α ℝ M) := {h | (M : ℝ) ≤ 2 * (pullCount' M h a : ℝ)} with hG'
  have hG'm : MeasurableSet G' := measurableSet_le measurable_const
    ((Measurable.of_discrete.comp (measurable_pullCount' M a)).const_mul 2)
  set G := {ω : ℕ → Round Unit α ℝ | (M : ℝ) ≤ 2 * (pullCount IT.action a M ω : ℝ)} with hG
  have hGpre : ∀ Y : ℕ → (ℕ → Round Unit α ℝ) → ℝ, history IT.obs IT.action Y M ⁻¹' G' = G :=
    fun Y ↦ by
      ext ω
      simp only [Set.mem_preimage, hG', hG, Set.mem_ofPred_eq]
      rw [← pullCount_eq_pullCount' (O := IT.obs) (R' := Y)]
  have hGm : MeasurableSet G := by
    rw [← hGpre IT.feedback, IT.history_obs_action_feedback]
    exact IT.measurable_hist M hG'm
  have hG1 := setLIntegral_pow_le_of_smul_le hrM halg hpa hp hG'm hGpre
  have hG2 := setLIntegral_pow_le_of_smul_le hrM halg hma hm hG'm.compl
    (G := Gᶜ) fun Y ↦ by rw [Set.preimage_compl, hGpre]
  -- Step 3. The two changes of measure together, on `SL`.
  have hc1' : ENNReal.ofReal c ≤ 1 := ENNReal.ofReal_le_one.mpr hc1
  have hZm : Measurable fun ω : ℕ → Round Unit α ℝ ↦
      ENNReal.ofReal c ^ (r - pullCount IT.action a r ω) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ ENNReal.ofReal c ^ (r - n))).comp
      (measurable_pullCount IT.measurable_action a r)
  have htot : ENNReal.ofReal (c ^ L) * Pκ SL ≤ trajMeasure alg (Environment.bandit κp) G +
      trajMeasure alg (Environment.bandit κm) Gᶜ :=
    calc ENNReal.ofReal (c ^ L) * Pκ SL = ∫⁻ _ in SL, ENNReal.ofReal (c ^ L) ∂Pκ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in SL, ENNReal.ofReal c ^ (r - pullCount IT.action a r ω) ∂Pκ := by
          refine setLIntegral_mono hZm fun ω hω ↦ ?_
          rw [ENNReal.ofReal_pow hc0]
          exact pow_le_pow_of_le_one zero_le hc1' hω
      _ ≤ ∫⁻ ω, ENNReal.ofReal c ^ (r - pullCount IT.action a r ω) ∂Pκ :=
          setLIntegral_le_lintegral _ _
      _ = _ := (lintegral_add_compl _ hGm).symm
      _ ≤ _ := add_le_add hG1 hG2
  have htotR : c ^ L * Pκ.real SL ≤ (trajMeasure alg (Environment.bandit κp)).real G +
      (trajMeasure alg (Environment.bandit κm)).real Gᶜ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      htot
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc0 L),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  exact (mul_le_mul_of_nonneg_left hpp (pow_nonneg hc0 L)).trans (htotR.trans (add_le_add
    (measureReal_le_two_mul_integral_pullCount_div alg _ a hM)
    (measureReal_compl_le_two_mul_sub_integral_pullCount_div alg _ a hM)))

omit [MeasurableSingletonClass α] in
/-- Logarithmic counts of the arms `b ≠ a` have a common constant: `E_θ[N_b(t_ℓ)] ≤ C log t_ℓ` for
every `b ≠ a` and `ℓ` large. -/
lemma exists_integral_pullCount_le_mul_log {K : ℕ} (g : Grid K) (alg : Algorithm Unit α ℝ)
    (θ : Kernel α ℝ) [IsMarkovKernel θ] {a : α}
    (hlog : ∀ b, b ≠ a → (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ))) =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ℓ in atTop, ∀ b ≠ a, ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ)) ≤ C * Real.log (g.t ℓ) := by
  have := Fintype.ofFinite α
  choose! C hC using fun b hb ↦ (hlog b hb).bound
  refine ⟨∑ b, |C b|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, eventually_all.2 fun b ↦ ?_⟩
  by_cases hba : b = a
  · exact Eventually.of_forall fun _ h ↦ absurd hba h
  filter_upwards [hC b hba] with ℓ hℓ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.log_natCast_nonneg _)] at hℓ
  exact hℓ.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun b ↦ |C b|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)))
    (Real.log_natCast_nonneg _))

end FiniteHorizon

section Asymptotic

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **A common minorant of the two instances of Definition `def:boundary`(b).** For an alternative
at the boundary `λ⁰` of `θ` and `η > 0`, some instances `λ⁻, λ⁺ ∈ Θ`, with `a⋆(λ⁻) = a⋆(θ)` and
`a⋆(λ⁺) ≠ a⋆(θ)`, and some bandit `κ` satisfy `κ_a = λ^±_a = θ_a` at `a = a⋆(θ)`,
`(1 - η) κ_b ≤ λ^±_b` and `KL(θ_b, κ_b) ≤ KL(θ_b, λ⁰_b) + η` for every arm `b`. -/
lemma exists_minorant_of_mem_boundaryAlternatives [Nonempty α] {Θ : Set (Kernel α ℝ)}
    (hΘ : IsStructuredClass Θ) {θ : Kernel α ℝ} (hθ : θ ∈ Θ) {l0 : Kernel α ℝ}
    (hl0 : l0 ∈ boundaryAlternatives Θ θ) {η : ℝ} (hη : 0 < η) :
    ∃ lm ∈ Θ, ∃ lp ∈ Θ, bestArm lm = bestArm θ ∧ bestArm lp ≠ bestArm θ ∧
      ∃ κ : Kernel α ℝ, IsMarkovKernel κ ∧ κ (bestArm θ) = θ (bestArm θ) ∧
        lm (bestArm θ) = θ (bestArm θ) ∧ lp (bestArm θ) = θ (bestArm θ) ∧
        (∀ b ≠ bestArm θ, ENNReal.ofReal (1 - η) • κ b ≤ lm b) ∧
        (∀ b ≠ bestArm θ, ENNReal.ofReal (1 - η) • κ b ≤ lp b) ∧
        ∀ b, klDiv (θ b) (κ b) ≤ klDiv (θ b) (l0 b) + ENNReal.ofReal η := by
  classical
  obtain ⟨hl0u, -, hfin, hδ⟩ := hl0
  have hθp : ∀ b, IsProbabilityMeasure (θ b) := fun b ↦ ((hΘ.1 hθ).1 b).1
  have hl0p : ∀ b, IsProbabilityMeasure (l0 b) := fun b ↦ (hl0u b).1
  choose δ hδpos hδκ using fun b ↦ exists_smul_le_and_klDiv_le_add (hfin b) hη
  obtain ⟨b₀, hb₀⟩ := Finite.exists_min δ
  obtain ⟨lm, hlm, lp, hlp, hlma, hlpa, hlmb, hlpb, hρ⟩ := hδ (δ b₀) (hδpos b₀)
  have hm := hρ lm (by simp)
  have hp := hρ lp (by simp)
  have hle : ∀ b, ENNReal.ofReal (δ b₀) ≤ ENNReal.ofReal (δ b) := fun b ↦
    ENNReal.ofReal_le_ofReal (hb₀ b)
  choose κ hκp hκm hκp' hκKL using fun b ↦ hδκ b (lm b) (lp b) ((hΘ.1 hlm).1 b).1
    ((hΘ.1 hlp).1 b).1 ((hm b).1.trans (hle b)) ((hp b).1.trans (hle b))
    ((hm b).2.trans (add_le_add le_rfl (hle b))) ((hp b).2.trans (add_le_add le_rfl (hle b)))
  refine ⟨lm, hlm, lp, hlp, hlmb, hlpb,
    Kernel.ofFunOfCountable (Function.update κ (bestArm θ) (θ (bestArm θ))), ⟨fun b ↦ ?_⟩, by simp,
    hlma, hlpa, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b ↦ ?_⟩
  · rcases eq_or_ne b (bestArm θ) with rfl | hb
    · simpa using hθp _
    · simpa [Function.update_of_ne hb] using hκp b
  · simpa [Function.update_of_ne hb] using hκm b
  · simpa [Function.update_of_ne hb] using hκp' b
  · rcases eq_or_ne b (bestArm θ) with rfl | hb
    · simp
    · simpa [Function.update_of_ne hb] using hκKL b

variable [DecidableEq α]

/-- **One index two batches ahead** [INC-P012, Lemma `lem:twoahead`]. Let `κ` be a common minorant
of `κ⁺` and `κ⁻` up to the factor `e^{-lam}` off the arm `a`, with `lam = γ² / (16 C)`. If the arms
`b ≠ a` have at most `C log t_(ℓ+2)` expected pulls by `t_(ℓ+1)` under `ν`, and `κ⁺`, `κ⁻` satisfy
the consistency bounds at `t_(ℓ+2)`, then every bound `D` of the divergence between `ν` and `κ` on
the first `t_ℓ` rounds is larger than `(1 - γ) log t_(ℓ+2)`. -/
lemma mul_log_t_add_two_lt_of_common_minorant {K : ℕ} (g : Grid K) {alg : Algorithm Unit α ℝ}
    (hb : IsBatched alg g) {ν κ κp κm : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel κ]
    [IsMarkovKernel κp] [IsMarkovKernel κm] {a : α} {γ C lam : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hC1 : 1 ≤ C) (hlam_def : lam = γ * (γ / 4) / (4 * C)) (hpa : κ a ≤ κp a) (hma : κ a ≤ κm a)
    (hp : ∀ b ≠ a, ENNReal.ofReal (Real.exp (-lam)) • κ b ≤ κp b)
    (hm : ∀ b ≠ a, ENNReal.ofReal (Real.exp (-lam)) • κ b ≤ κm b) {δc : ℝ} (hδc : 0 ≤ δc)
    (hδcK : (Fintype.card α : ℝ) * δc ≤ 1 / 8) (ℓ : ℕ)
    (hA : ∫ ω, (pullCount IT.action a (g.t (ℓ + 2)) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit κp)) ≤ δc * (g.t (ℓ + 2) : ℝ) ^ (γ / 4))
    (hB : ∀ b, b ≠ a → ∫ ω, (pullCount IT.action b (g.t (ℓ + 2)) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit κm)) ≤ δc * (g.t (ℓ + 2) : ℝ) ^ (γ / 4))
    (hC : ∫ ω, ((g.t (ℓ + 1) - pullCount IT.action a (g.t (ℓ + 1)) ω : ℕ) : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t (ℓ + 2)))
    (hlarge : lam + Real.log 2 + 1 < γ / 4 * Real.log (g.t (ℓ + 2))) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : klDiv ((trajMeasure alg (Environment.bandit ν)).map (IT.hist (g.t ℓ)))
      ((trajMeasure alg (Environment.bandit κ)).map (IT.hist (g.t ℓ))) ≤ ENNReal.ofReal D) :
    (1 - γ) * Real.log (g.t (ℓ + 2)) < D := by
  have hr₀r : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
  have hrM : g.t (ℓ + 1) ≤ g.t (ℓ + 2) := g.strictMono.monotone (Nat.le_succ (ℓ + 1))
  have hM : 0 < g.t (ℓ + 2) := lt_of_lt_of_le two_pos (g.two_le_t (by omega))
  have hMpos : (0 : ℝ) < g.t (ℓ + 2) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  have hη0 : 0 < γ / 4 := by positivity
  have hC0 : 0 < C := by linarith
  have hlam : 0 < lam := by rw [hlam_def]; positivity
  set Pν := trajMeasure alg (Environment.bandit ν)
  -- the event `S_L`: at most `L = ⌈T / (γ/4)⌉` pulls of the arms `b ≠ a` by `t_(ℓ+1)`, where `T` is
  -- their expected number; `P_ν(S_L) ≥ 1 - γ/4` (Markov's inequality)
  set X : (ℕ → Round Unit α ℝ) → ℕ := fun ω ↦ g.t (ℓ + 1) - pullCount IT.action a (g.t (ℓ + 1)) ω
    with hX
  have hXm : Measurable X := (Measurable.of_discrete (f := fun n : ℕ ↦ g.t (ℓ + 1) - n)).comp
    (measurable_pullCount IT.measurable_action a _)
  have hXi : Integrable (fun ω ↦ (X ω : ℝ)) Pν := by
    refine Integrable.of_bound (C := g.t (ℓ + 1))
      (Measurable.of_discrete.comp hXm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_natCast]
    exact_mod_cast Nat.sub_le _ _
  set T := ∫ ω, (X ω : ℝ) ∂Pν with hT_def
  have hT0 : 0 ≤ T := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  set L := ⌈T / (γ / 4)⌉₊ with hL_def
  have hTL : T ≤ γ / 4 * L := by
    have := Nat.le_ceil (T / (γ / 4))
    rw [← hL_def, div_le_iff₀ hη0] at this
    linarith
  have hL1 : (L : ℝ) ≤ T / (γ / 4) + 1 := (Nat.ceil_lt_add_one (div_nonneg hT0 hη0.le)).le
  set SL := {ω : ℕ → Round Unit α ℝ | g.t (ℓ + 1) - pullCount IT.action a (g.t (ℓ + 1)) ω ≤ L}
    with hSL
  have hSLm : MeasurableSet SL := measurableSet_le hXm measurable_const
  have hcompl : SLᶜ = {ω | ((L : ℝ) + 1) ≤ (X ω : ℝ)} := by
    ext ω
    simp only [hSL, hX, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hq : 1 - γ / 4 ≤ Pν.real SL := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Pν) (f := fun ω ↦ (X ω : ℝ))
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hXi ((L : ℝ) + 1)
    rw [← hcompl, probReal_compl_eq_one_sub hSLm] at hmk
    have hL0 : (0 : ℝ) < L + 1 := by positivity
    have : ((L : ℝ) + 1) * (1 - Pν.real SL) ≤ ((L : ℝ) + 1) * (γ / 4) := by
      have e : ((L : ℝ) + 1) * (γ / 4) = γ / 4 * L + γ / 4 := by ring
      rw [e]
      linarith
    linarith [le_of_mul_le_mul_left this hL0]
  have hqpos : 0 < Pν.real SL := by linarith
  -- the change of measure on `S_L`, and the consistency bounds at `t_(ℓ+2)` for its right side
  have hfin := (pow_mul_exp_neg_le_of_common_minorant (L := L) hr₀r hrM hM
    (fun n hn ↦ hb.seesRewardsUpTo_of_lt (j := ℓ) hn)
    (fun n hn ↦ hb.seesRewardsUpTo_of_lt (j := ℓ + 1) hn) (Real.exp_pos (-lam)).le
    (Real.exp_le_one_iff.2 (by linarith)) hpa hma hp hm hD0 hD hqpos).trans
    (two_mul_integral_pullCount_div_add_le_rpow_div alg κp κm a hM hδc hδcK hA hB)
  have hMp : 0 < (g.t (ℓ + 2) : ℝ) ^ (γ / 4) := Real.rpow_pos_of_pos hMpos _
  have hhalf : (g.t (ℓ + 2) : ℝ) ^ (γ / 4) / (g.t (ℓ + 2)) / 2 ≤
      (g.t (ℓ + 2) : ℝ) ^ (γ / 4) / (g.t (ℓ + 2)) := half_le_self (by positivity)
  -- take logarithms, then bound `L lam` by `T ≤ C log t_(ℓ+2)`
  have hlog := Real.log_le_log (by positivity) (hfin.trans hhalf)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp,
    Real.log_div hMp.ne' hMpos.ne', Real.log_rpow hMpos] at hlog
  have hLlam : (L : ℝ) * lam ≤ γ / 4 * Real.log (g.t (ℓ + 2)) + lam := by
    have h1 : (L : ℝ) ≤ C * Real.log (g.t (ℓ + 2)) / (γ / 4) + 1 := hL1.trans (by gcongr)
    calc (L : ℝ) * lam ≤ (C * Real.log (g.t (ℓ + 2)) / (γ / 4) + 1) * lam := by gcongr
      _ = γ / 4 * Real.log (g.t (ℓ + 2)) + lam := by
          rw [hlam_def]
          field_simp
  exact mul_lt_of_mul_neg_add_neg_div_le (T₀ := D) (D := 1) (q := Pν.real SL) (L := L) hγ hγ1
    zero_le_one hlogM hlam (by rw [mul_one]; exact hlog) hLlam hq (mul_one _).le hlarge

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The number of pulls of the arms `b ≠ a` before `r` is `r - N_a(r)`. -/
lemma cast_sub_pullCount_eq_sum (a : α) (r : ℕ) (ω : ℕ → Round Unit α ℝ) :
    ((r - pullCount IT.action a r ω : ℕ) : ℝ) =
      ∑ b ∈ Finset.univ.erase a, (pullCount IT.action b r ω : ℝ) := by
  have h := sum_pullCount (A := (IT.action : ℕ → (ℕ → Round Unit α ℝ) → α)) (t := r) (ω := ω)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [← Nat.cast_sum]
  congr 1
  omega

/-- **Two batches ahead, for a structured class** [INC-P012, Lemma `lem:twoahead`, at the index
`ℓ + 1`]. Let `Θ` satisfy Assumption `ass:class`, and let a learner be batched on a grid and
consistent at its batch ends on `Θ`. If the counts of `θ ∈ Θ` are logarithmic, then for every
alternative at the boundary `λ⁰ ∈ ∂Λ(θ)`,
`liminf_ℓ (∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ⁰_b)) / log t_(ℓ+2) ≥ 1`. The paper assumes that the grid has
a ratio limit `x > 1`; the proof does not use it. -/
lemma two_batches_ahead [Nontrivial α] {Θ : Set (Kernel α ℝ)} (hΘ : IsStructuredClass Θ) {K : ℕ}
    (g : Grid K) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g Θ) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ)
    (hlog : ∀ b, b ≠ bestArm θ → (fun ℓ : ℕ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ))) =O[atTop] fun ℓ : ℕ ↦ Real.log (g.t ℓ))
    {l0 : Kernel α ℝ} (hl0 : l0 ∈ boundaryAlternatives Θ θ) :
    1 ≤ liminf (fun ℓ : ℕ ↦ (∑ b, ENNReal.ofReal (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ))) * klDiv (θ b) (l0 b)) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 2)))) atTop := by
  set a := bestArm θ with ha_def
  set n : α → ℕ → ℝ := fun b ℓ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit θ)) with hn_def
  have hn0 : ∀ b ℓ, 0 ≤ n b ℓ := fun b ℓ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  refine le_of_forall_lt fun c hc1 ↦ ?_
  obtain ⟨c', hcc', hc'1⟩ := exists_between hc1
  refine hcc'.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  have hc'top : c' ≠ ∞ := (hc'1.trans ENNReal.one_lt_top).ne
  have hc'r : c'.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hc'top ENNReal.one_ne_top).2 hc'1
  -- the margin `γ = (1 - c') / 2`
  set γ := (1 - c'.toReal) / 2 with hγ_def
  have hγ : 0 < γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := c')]
  -- the constant of the logarithmic counts
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC₀, hC₀n⟩ := exists_integral_pullCount_le_mul_log g alg θ hlog
  set C := max (Fintype.card α * C₀) 1 with hC_def
  have hC1 : 1 ≤ C := le_max_right _ _
  set lam := γ * (γ / 4) / (4 * C) with hlam_def
  have hlam : 0 < lam := by positivity
  set η := 1 - Real.exp (-lam) with hη_def
  have hη : 0 < η := by
    rw [hη_def]
    linarith [Real.exp_lt_one_iff.2 (show -lam < 0 by linarith)]
  have h1η : 1 - η = Real.exp (-lam) := by rw [hη_def]; ring
  have hηC : η * C ≤ γ := by
    have h1 : η ≤ lam := by rw [hη_def]; linarith [Real.add_one_le_exp (-lam)]
    have h2 : lam * C = γ * (γ / 4) / 4 := by
      rw [hlam_def]
      field_simp
    have h3 : η * C ≤ lam * C := by gcongr
    nlinarith
  -- the instances
  obtain ⟨lm, hlm, lp, hlp, hlmb, hlpb, κ, hκM, hκa, hlma, hlpa, hκm, hκp, hκKL⟩ :=
    exists_minorant_of_mem_boundaryAlternatives hΘ hθ hl0 hη
  rw [h1η] at hκm hκp
  have : IsMarkovKernel lm := ⟨fun b ↦ ((hΘ.1 hlm).1 b).1⟩
  have : IsMarkovKernel lp := ⟨fun b ↦ ((hΘ.1 hlp).1 b).1⟩
  obtain ⟨am, ham⟩ := hΘ.2 lm hlm
  obtain ⟨ap, hap⟩ := hΘ.2 lp hlp
  rw [bestArm_eq_of_forall_gap_pos ham] at hlmb
  rw [bestArm_eq_of_forall_gap_pos hap] at hlpb
  subst hlmb
  -- consistency under `λ⁺` (for `a`) and `λ⁻` (for the other arms), at the index `ℓ + 2`
  set δc := 1 / (8 * (Fintype.card α : ℝ)) with hδc_def
  have hδc : 0 < δc := by positivity
  have hδcK : (Fintype.card α : ℝ) * δc ≤ 1 / 8 := by
    rw [hδc_def]
    exact le_of_eq (by field_simp)
  have hp0 : 0 < γ / 4 := by positivity
  have hA := (tendsto_order.1 ((hc lp hlp _ (hap _ hlpb.symm) (γ / 4) hp0).comp
    (tendsto_add_atTop_nat 2))).2 δc hδc
  have hB : ∀ᶠ ℓ in atTop, ∀ b, b ≠ bestArm θ →
      (∫ ω, (pullCount IT.action b (g.t (ℓ + 2)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit lm))) / (g.t (ℓ + 2) : ℝ) ^ (γ / 4) < δc := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = bestArm θ
    · exact Eventually.of_forall fun _ h ↦ absurd hba h
    · exact ((tendsto_order.1 ((hc lm hlm b (ham b hba) (γ / 4) hp0).comp
        (tendsto_add_atTop_nat 2))).2 δc hδc).mono fun _ h _ ↦ h
  have hlarge : ∀ᶠ ℓ in atTop, lam + Real.log 2 + 1 < γ / 4 * Real.log (g.t (ℓ + 2)) := by
    have ht : Tendsto (fun ℓ ↦ Real.log (g.t (ℓ + 2))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
        (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 2)))
    exact (ht.const_mul_atTop hp0).eventually_gt_atTop _
  filter_upwards [hA, hB, hlarge, hC₀n, (tendsto_add_atTop_nat 1).eventually hC₀n]
    with ℓ hAℓ hBℓ hLℓ hn1 hn2
  have hMp : 0 < (g.t (ℓ + 2) : ℝ) ^ (γ / 4) := Real.rpow_pos_of_pos (g.t_pos (by omega)) _
  have hlogM : 0 < Real.log (g.t (ℓ + 2)) := g.logEnd_pos (ℓ := ℓ + 2) (by omega)
  -- the pulls of the sub-optimal arms by `t_ℓ` and by `t_(ℓ+1)`
  have hsum : ∀ j ≤ ℓ + 2, (∀ b ≠ a, n b j ≤ C₀ * Real.log (g.t j)) →
      ∑ b ∈ Finset.univ.erase a, n b j ≤ C * Real.log (g.t (ℓ + 2)) := fun j hj hnj ↦
    calc ∑ b ∈ Finset.univ.erase a, n b j
        ≤ ∑ b ∈ Finset.univ.erase a, C₀ * Real.log (g.t (ℓ + 2)) :=
          Finset.sum_le_sum fun b hb ↦ (hnj b (Finset.ne_of_mem_erase hb)).trans
            (mul_le_mul_of_nonneg_left (g.logEnd_monotone hj) hC₀)
      _ ≤ ∑ _b : α, C₀ * Real.log (g.t (ℓ + 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ = Fintype.card α * C₀ * Real.log (g.t (ℓ + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ C * Real.log (g.t (ℓ + 2)) := by gcongr; exact le_max_left _ _
  have hCℓ : ∫ ω, ((g.t (ℓ + 1) - pullCount IT.action a (g.t (ℓ + 1)) ω : ℕ) : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ)) ≤ C * Real.log (g.t (ℓ + 2)) := by
    simp_rw [cast_sub_pullCount_eq_sum]
    rw [integral_finsetSum _ fun b _ ↦ integrable_pullCount IT.measurable_action b _]
    exact hsum (ℓ + 1) (by omega) hn2
  -- the divergence between `θ` and `κ` on the first `t_ℓ` rounds
  set J := ∑ b, ENNReal.ofReal (n b ℓ) * klDiv (θ b) (l0 b) with hJ_def
  have hJ : J ≠ ∞ := ENNReal.sum_ne_top.2 fun b _ ↦
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hl0.2.2.1 b)
  have hD : klDiv ((trajMeasure alg (Environment.bandit θ)).map (IT.hist (g.t ℓ)))
      ((trajMeasure alg (Environment.bandit κ)).map (IT.hist (g.t ℓ))) ≤
        ENNReal.ofReal (J.toReal + γ * Real.log (g.t (ℓ + 2))) := by
    rw [klDiv_map_hist_eq_sum, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hJ]
    calc ∑ b, ENNReal.ofReal (n b ℓ) * klDiv (θ b) (κ b)
        = ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (n b ℓ) * klDiv (θ b) (κ b) := by
          rw [Finset.sum_erase]
          rw [hκa, klDiv_self, mul_zero]
      _ ≤ ∑ b ∈ Finset.univ.erase a, (ENNReal.ofReal (n b ℓ) * klDiv (θ b) (l0 b) +
            ENNReal.ofReal (n b ℓ) * ENNReal.ofReal η) := Finset.sum_le_sum fun b _ ↦ by
          rw [← mul_add]
          gcongr
          exact hκKL b
      _ = ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (n b ℓ) * klDiv (θ b) (l0 b) +
            ENNReal.ofReal ((∑ b ∈ Finset.univ.erase a, n b ℓ) * η) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            ← ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hn0 b ℓ,
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun b _ ↦ hn0 b ℓ)]
      _ ≤ J + ENNReal.ofReal (γ * Real.log (g.t (ℓ + 2))) := by
          refine add_le_add (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
            (ENNReal.ofReal_le_ofReal ?_)
          calc (∑ b ∈ Finset.univ.erase a, n b ℓ) * η ≤ C * Real.log (g.t (ℓ + 2)) * η := by
                gcongr
                exact hsum ℓ (by omega) hn1
            _ = η * C * Real.log (g.t (ℓ + 2)) := by ring
            _ ≤ _ := by gcongr
  have hstep := mul_log_t_add_two_lt_of_common_minorant g hb hγ hγ1 hC1 hlam_def
    (hκa.trans hlpa.symm).le (hκa.trans hlma.symm).le hκp hκm hδc.le hδcK ℓ
    ((div_lt_iff₀ hMp).1 hAℓ).le (fun b hb ↦ ((div_lt_iff₀ hMp).1 (hBℓ b hb)).le) hCℓ hLℓ
    (by positivity) hD
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hlogM)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_toReal hc'top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_toReal hJ]
  refine ENNReal.ofReal_le_ofReal ?_
  have : c'.toReal = 1 - 2 * γ := by rw [hγ_def]; ring
  rw [this]
  linarith

end Asymptotic

end Incognita.P012
