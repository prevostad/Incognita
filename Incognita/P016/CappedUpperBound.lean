/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.UCB
public import Incognita.P016.CappedDecomposition
public import Incognita.P016.SuboptimalMean
public import Incognita.TransferBandits.SourceStrategy

/-! # P016, thm:tight: one learner for all instances and any rate

Proof of `Incognita.Statements.P016.capped_upper_bound` [INC-P016, Theorem `thm:tight`], following
the paper.

* `exists_setLIntegral_onlineCount_le` (eq:decomp): on every event of the source data, the expected
  number of pulls of a suboptimal arm is at most a constant plus the expectation of `Σ_T`.
* `eventually_setLIntegral_onlineCount_div_le`: with `high_index_count_mean`, the upper bound (i)
  on every event of the source data, uniformly in the source strategy.
* `exists_setLIntegral_onlineCount_large_le`: the first claim of (ii). When a suboptimal arm with a
  ceiling at most `μ⋆` and a large source is pulled at a late round `t`, some round `u` with
  `u ≤ t ≤ 2 K u` has atypical samples or a low optimal index.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Filter Bandits.ArrayModel
open Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P016

/-- If every round `t ≥ t₀` at which `a` is pulled is in one of two sets of rounds, then `N_a(T)` is
at most `t₀` plus the numbers of the rounds of these sets, the second one being intersected with the
rounds at which `a` is pulled. -/
lemma pullCount_le_of_forall {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α} {a : α} {ω : Ω}
    {T t₀ : ℕ} {Q H : ℕ → Prop} [DecidablePred Q] [DecidablePred H]
    (h : ∀ t, t₀ ≤ t → t < T → A t ω = a → Q t ∨ H t) :
    pullCount A a T ω ≤ t₀ + #{t ∈ range T | Q t} + #{t ∈ range T | A t ω = a ∧ H t} := by
  have hsub : {t ∈ range T | A t ω = a} ⊆
      range t₀ ∪ {t ∈ range T | Q t} ∪ {t ∈ range T | A t ω = a ∧ H t} := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    simp only [mem_union, mem_filter, h1, h2, true_and, or_assoc]
    rcases lt_or_ge t t₀ with h3 | h3
    exacts [.inl (mem_range.2 h3), .inr (h t h3 (mem_range.1 h1) h2)]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  exact (card_union_le _ _).trans_eq (by rw [card_range])

section Bounds

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [Nonempty α] [MeasurableSingletonClass α] in
/-- Under the law of the game, the integral of a function of the source data on an event of the
source data is an integral over the source. -/
lemma setLIntegral_fst_gameMeasure {ν ν' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel ν']
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (π : TransferAlgorithm α) (T : ℕ)
    {E : Set (Source α)} (hE : MeasurableSet E) {f : Source α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x | x.1 ∈ E}, f x.1 ∂(gameMeasure ν' N ν π T) =
      ∫⁻ ω' in sourceData N ⁻¹' E, f (sourceData N ω') ∂(sourceMeasure ν') := by
  change ∫⁻ x in Prod.fst ⁻¹' E, f x.1 ∂(gameMeasure ν' N ν π T) = _
  rw [← setLIntegral_map hE hf measurable_fst, ← Measure.fst, fst_gameMeasure, sourceLaw,
    setLIntegral_map hE hf (measurable_sourceData hN)]

/-- [INC-P016, proof of Theorem `thm:tight`, (eq:decomp)] On every event of the source data, the
expected number of pulls of a suboptimal arm is at most a constant, which does not depend on the
horizon, the source sizes nor the event, plus the expectation of `Σ_T`. -/
lemma exists_setLIntegral_onlineCount_le (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
      ∀ E : Set (Source α), MeasurableSet E →
        ∫⁻ x in {x | x.1 ∈ E}, (onlineCount a x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤
          ENNReal.ofReal C + ∫⁻ w, ∫⁻ ω' in sourceData N ⁻¹' E, ∫⁻ X,
            (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ X j a) (N ω' a) (w.1 a)
              (ω'.2 a) : ℝ≥0∞)
          ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν') ∂(seedMeasure α) := by
  classical
  obtain ⟨C, hC, t₂, -, -, hmain⟩ := exists_forall_lintegral_onlineCount_le S hK
  obtain ⟨t₀, ht₀, hpull⟩ := pull_consequences hK h𝓕 hL S hνν' ha
  obtain ⟨t₃, h03, h23⟩ : ∃ t₃, t₀ ≤ t₃ ∧ t₂ ≤ t₃ := ⟨max t₀ t₂, le_max_left _ _, le_max_right _ _⟩
  refine ⟨t₃ + C, by positivity, fun T N hN E hE ↦ (hmain rfl h𝓕 L hνν' t₃ h23 T N hN a E hE t₃ 1
    le_rfl (fun w ω' X ↦ (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ X j a)
      (N ω' a) (w.1 a) (ω'.2 a) : ℝ≥0∞)) ?_).trans_eq ?_⟩
  · intro w ω' hω' _ alg halg
    filter_upwards [hpull N hN ω' hω' w alg halg,
      high_index_count hK h𝓕 hL S hνν' ha T hN hω' w halg] with ω h1 h2
    have h := pullCount_le_of_forall (A := action alg) (a := a) (ω := ω) (T := T) (t₀ := t₃)
      (Q := fun t ↦ ∃ u, t₃ ≤ u ∧ u ≤ t ∧ t ≤ 1 * u ∧
        (¬ TypicalSamples S.rate ν ν' u ω.2 ω'.2 ∨
          HasLowOptimalIndex 𝓕 L S ν w u (sourceData N ω', histPairs (hist alg ω u))))
      (H := fun t ↦ Fintype.card α ≤ t ∧ ((bestMean ν - S.width t : ℝ) : EReal) ≤
        cappedIndex 𝓕 L S w t (sourceData N ω', histPairs (hist alg ω t)) a) fun t ht htT hA ↦ by
      by_cases hbad : ¬ TypicalSamples S.rate ν ν' t ω.2 ω'.2 ∨
          HasLowOptimalIndex 𝓕 L S ν w t (sourceData N ω', histPairs (hist alg ω t))
      · exact .inl ⟨t, ht, le_rfl, (one_mul t).ge, hbad⟩
      · obtain ⟨htyp, hlow⟩ := not_or.1 hbad
        exact .inr ⟨((le_max_left _ _).trans ht₀).trans (h03.trans ht),
          ((h1 t (h03.trans ht) (not_not.1 htyp)).2.1 hlow a hA ha).1⟩
    refine (Nat.cast_le (α := ℝ≥0∞)).2 (h.trans (Nat.add_le_add_left (le_trans ?_ h2) _))
      |>.trans_eq (by push_cast; rfl)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun t ht ↦ ?_)
      ((Set.finite_lt_nat T).subset fun t ht ↦ ht.2.1)
    obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 (mem_coe.1 ht)
    exact ⟨h5, mem_range.1 h3, h4, h6⟩
  · rw [Nat.cast_one, one_mul, ENNReal.ofReal_add (Nat.cast_nonneg _) hC, ENNReal.ofReal_natCast]

/-- [INC-P016, proof of Theorem `thm:tight`, Step 3] The upper bound (i) on every event of the
source data, uniformly in the source sizes and in the event. -/
lemma eventually_setLIntegral_onlineCount_div_le (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∀ E : Set (Source α), MeasurableSet E →
        (∫⁻ x in {x | x.1 ∈ E}, (onlineCount a x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T)) / ENNReal.ofReal (Real.log T) ≤
          ∫⁻ x in {x | x.1 ∈ E},
              ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
            ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) + ENNReal.ofReal ε := by
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨C, hC, hdec⟩ := exists_setLIntegral_onlineCount_le hK h𝓕 hL S hνν' ha
  obtain ⟨θ, hθ, hmean⟩ := high_index_count_mean hK h𝓕 hL S hνν' ha (γ := ε / 8) (by positivity)
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hθ.eventually_le_const (show 0 < ε / 4 by positivity),
    hlog.eventually_ge_atTop (2 * C / ε), hlog.eventually_gt_atTop 0] with T hT h1 h2 h3 N hN E hE
  have hD : Measurable fun s : Source α ↦
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a s / Real.log T)) :=
    (measurable_from_top (f := fun n : ℕ ↦
      ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (n / Real.log T)))).comp
        ((measurable_pi_apply a).comp measurable_fst)
  rw [setLIntegral_fst_gameMeasure hN _ T hE hD]
  refine ENNReal.div_le_of_le_mul ((hdec T N hN E hE).trans ?_)
  rw [add_mul, ← ENNReal.ofReal_mul hε.le, add_comm]
  refine (add_le_add_left (hmean T hT N hN _ (measurable_sourceData hN hE)) _).trans ?_
  rw [add_assoc]
  gcongr ?_ + ?_
  · rfl
  · rw [div_le_iff₀ hε] at h2
    refine (add_le_add_left (ENNReal.ofReal_le_ofReal (q := ε / 2 * Real.log T)
      (by gcongr; linarith)) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hC]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The late rounds of the proof of `exists_setLIntegral_onlineCount_large_le`: with `U = ⌊t/K⌋`,
`t ≤ 2 K (U - 1)`, and `U - 1` is larger than a given round and than the bounds (b) and (c) of
`pull_consequences` on the numbers of pulls. -/
lemma exists_forall_late (S : CappedSchedule) {K : ℕ} (hK : 0 < K) (t₀ : ℕ) (G : ℝ) :
    ∃ t₁ : ℕ, t₀ ≤ t₁ ∧ ∀ t, t₁ ≤ t → t ≤ 2 * K * (t / K - 1) ∧ t₀ ≤ t / K - 1 ∧
      32 * Real.log t / S.margin t ^ 2 < (t / K : ℕ) ∧ G * Real.log t < (t / K - 1 : ℕ) := by
  have hM : (0 : ℝ) < 32 + |G| := by positivity
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ho := ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := 1 / (4 * K * (32 + |G|))) (by positivity)
  have hdiv : Tendsto (fun t : ℕ ↦ t / K) atTop atTop := Nat.tendsto_div_const_atTop hK.ne'
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (ho.and ((hdiv.eventually_ge_atTop (t₀ + 3)).and
    ((S.tendsto_sqrt_rate_mul_margin.eventually_ge_atTop 1).and (eventually_ge_atTop (max t₀ 3)))))
  refine ⟨max t₀ t₁, le_max_left _ _, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht₁ t ((le_max_right _ _).trans ht)
  have ht3 : 3 ≤ t := (le_max_right _ _).trans h4
  have ht3' : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hlt : t < K * (t / K + 1) := Nat.lt_mul_div_succ t hK
  have hle : t ≤ 2 * K * (t / K - 1) := by
    obtain ⟨q, hq⟩ : ∃ q, t / K = q + 3 := ⟨t / K - 3, by omega⟩
    rw [hq] at hlt ⊢
    refine hlt.le.trans ?_
    rw [show q + 3 - 1 = q + 2 by omega, mul_comm 2 K, mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  have hle' : (t : ℝ) ≤ 2 * K * (t / K - 1 : ℕ) := by exact_mod_cast hle
  -- `(32 + |G|) log² t < U - 1`
  have hlog1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog2 : (32 + |G|) * Real.log t ^ 2 < (t / K - 1 : ℕ) := by
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_pow, sq_abs, Nat.abs_cast] at h1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
    have : (2 * K) * ((32 + |G|) * Real.log t ^ 2) < (2 * K) * ((t / K - 1 : ℕ) : ℝ) := by
      nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  refine ⟨hle, by omega, ?_, ?_⟩
  · have hτ := S.margin_pos t (by omega)
    have hg := S.one_le_rate t
    have hglog : S.rate t ≤ Real.log t := by simpa [max_eq_left ht3'] using S.rate_le t
    have h5 : 1 ≤ S.rate t * S.margin t ^ 2 := by
      have := one_le_pow₀ h3 (n := 2)
      rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
    have h6 : 32 * Real.log t / S.margin t ^ 2 ≤ 32 * Real.log t ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h7 : 1 ≤ Real.log t * S.margin t ^ 2 := h5.trans (by gcongr)
      nlinarith
    have h8 : ((t / K - 1 : ℕ) : ℝ) ≤ (t / K : ℕ) := by exact_mod_cast Nat.sub_le _ _
    nlinarith [abs_nonneg G, sq_nonneg (Real.log t)]
  · refine lt_of_le_of_lt ?_ hlog2
    calc G * Real.log t ≤ |G| * Real.log t := by gcongr; exact le_abs_self G
      _ ≤ (32 + |G|) * Real.log t ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg G) (mul_nonneg (zero_le_one.trans hlog1)
          (sub_nonneg.2 hlog1)), sq_nonneg (Real.log t)]

/-- [INC-P016, Theorem `thm:tight`(ii), first claim; Step 4 of the proof] If the ceiling of a
suboptimal arm is at most `μ⋆`, the arm is pulled a bounded number of times, on average, on the runs
with `N'_a ≥ g(T) log T`. The bound does not depend on the horizon nor on the source sizes. -/
lemma exists_setLIntegral_onlineCount_large_le (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) (hb : unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
      ∫⁻ x in {x | S.rate T * Real.log T ≤ sourceCount a x.1}, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤ ENNReal.ofReal C := by
  classical
  obtain ⟨C, hC, t₂, -, -, hmain⟩ := exists_forall_lintegral_onlineCount_le S hK
  obtain ⟨t₀, ht₀, hpull⟩ := pull_consequences hK h𝓕 hL S hνν' ha
  obtain ⟨t₃, h03, h23⟩ : ∃ t₃, t₀ ≤ t₃ ∧ t₂ ≤ t₃ := ⟨max t₀ t₂, le_max_left _ _, le_max_right _ _⟩
  have h33 : 3 ≤ t₃ := ((le_max_right _ _).trans ht₀).trans h03
  obtain ⟨t₁, h31, hlate⟩ := exists_forall_late S (Fintype.card_pos (α := α)) t₃
    (∑ k, 8 / (bestMean ν - (ν k)[id]) ^ 2)
  refine ⟨t₁ + (2 * Fintype.card α : ℕ) * C, by positivity, fun T N hN ↦ ?_⟩
  have hE : MeasurableSet {s : Source α | S.rate T * Real.log T ≤ sourceCount a s} :=
    measurableSet_le measurable_const
      (measurable_from_top.comp ((measurable_pi_apply a).comp measurable_fst))
  refine (hmain rfl h𝓕 L hνν' t₃ h23 T N hN a _ hE t₁ (2 * Fintype.card α) (by omega)
    (fun _ _ _ ↦ 0) ?_).trans_eq ?_
  swap
  · rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast]
    simp
  intro w ω' hω' hω'E alg halg
  filter_upwards [hpull N hN ω' hω' w alg halg] with ω hω
  have h := pullCount_le_of_forall (A := action alg) (a := a) (ω := ω) (T := T) (t₀ := t₁)
    (Q := fun t ↦ ∃ u, t₃ ≤ u ∧ u ≤ t ∧ t ≤ 2 * Fintype.card α * u ∧
      (¬ TypicalSamples S.rate ν ν' u ω.2 ω'.2 ∨
        HasLowOptimalIndex 𝓕 L S ν w u (sourceData N ω', histPairs (hist alg ω u))))
    (H := fun _ ↦ False) fun t ht htT hA ↦ .inl ?_
  · refine ((Nat.cast_le (α := ℝ≥0∞)).2 h).trans_eq ?_
    simp
  by_contra hgood
  have hgood' : ∀ u, t₃ ≤ u → u ≤ t → t ≤ 2 * Fintype.card α * u →
      TypicalSamples S.rate ν ν' u ω.2 ω'.2 ∧
        ¬ HasLowOptimalIndex 𝓕 L S ν w u (sourceData N ω', histPairs (hist alg ω u)) :=
    fun u h1 h2 h3 ↦ by
      by_contra hu
      exact hgood ⟨u, h1, h2, h3, by tauto⟩
  obtain ⟨h1, h2, h3, h4⟩ := hlate t ht
  have ht3 : t₃ ≤ t := h31.trans ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  -- (c): the optimal arms have few pulls
  have hopt := (hω t (h03.trans ht3) (hgood' t ht3 le_rfl (by nlinarith)).1).2.2 hA hb (by
    refine le_trans ?_ (show S.rate T * Real.log T ≤ N ω' a from hω'E)
    have := S.one_le_rate t
    have := Real.log_natCast_nonneg t
    gcongr
    · linarith [S.one_le_rate T]
    · exact S.monotone_rate htT.le)
  -- a suboptimal arm `k` with at least `t / K` pulls, and its round `u` with `t / K - 1` pulls
  obtain ⟨k, hk⟩ := BatchedBandits.exists_le_pullCount_of_card_mul_le (A := action alg) (ω := ω)
    (Nat.mul_div_le t (Fintype.card α))
  simp only [hist_eq_history, onlineCount_histPairs_history] at hopt
  have hksub : (ν k)[id] < bestMean ν := by
    refine lt_of_le_of_ne (P008.integral_id_le_bestMean ν k) fun hkopt ↦ ?_
    have h5 : ((t / Fintype.card α : ℕ) : ℝ) ≤ pullCount (action alg) k t ω := by exact_mod_cast hk
    linarith [hopt k hkopt]
  obtain ⟨u, hut, hAu, hNu⟩ := P007.exists_action_eq_and_pullCount_eq (A := action alg) (ω := ω)
    (a := k) (s := t / Fintype.card α - 1) (T := t) (by omega)
  have hUu : t / Fintype.card α - 1 ≤ u := hNu.symm.le.trans (pullCount_le _ _ _)
  obtain ⟨htyp, hlow⟩ := hgood' u (h2.trans hUu) hut.le (h1.trans (Nat.mul_le_mul_left _ hUu))
  have hfew := ((hω u (h03.trans (h2.trans hUu)) htyp).2.1 hlow k hAu hksub).2
  simp only [hist_eq_history, onlineCount_histPairs_history, hNu] at hfew
  refine (hfew.trans_lt' (h4.trans_le' ?_)).false
  have hlogu : Real.log u ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast hut.le)
  calc 8 * Real.log u / (bestMean ν - (ν k)[id]) ^ 2
      = 8 / (bestMean ν - (ν k)[id]) ^ 2 * Real.log u := by ring
    _ ≤ (∑ k, 8 / (bestMean ν - (ν k)[id]) ^ 2) * Real.log t := by
        refine mul_le_mul ?_ hlogu (Real.log_natCast_nonneg u) (by positivity)
        exact single_le_sum (f := fun k ↦ 8 / (bestMean ν - (ν k)[id]) ^ 2)
          (fun _ _ ↦ by positivity) (mem_univ k)

end Bounds

/-- [INC-P016, Theorem `thm:tight`(i); Theorem `thm:tight`(ii)] On the closed class `Θ` and for
every source strategy, Capped-Transfer pulls a suboptimal arm at most `E[D_a(N'_a(T)/log T)] log T`
times to first order; if the ceiling of the arm is at most `μ⋆`, it pulls it a bounded number of
times on the runs with `N'_a(T) ≥ g(T) log T`, and only the other runs count to first order. -/
theorem capped_upper_bound {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) :
    let P : (ℕ → SourceSpace α → α → ℕ) → (T : ℕ) → Measure (Source α × (Fin T → α × ℝ)) :=
      fun ρ T ↦ sourceGame ν' ρ ν (fun _ ↦ (cappedTransfer h𝓕 L S).toPriorData) T
    let E : (ℕ → SourceSpace α → α → ℕ) → ℕ → ℝ≥0∞ := fun ρ T ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(P ρ T)) / ENNReal.ofReal (Real.log T)
    (∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, E ρ T ≤
        ∫⁻ x, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
          ∂(P ρ T) + ENNReal.ofReal ε) ∧
    (unitCeiling 𝓕 (L a) (ν' a) ≤ bestMean ν →
      (∃ C : ℝ, ∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) → ∀ T : ℕ, 3 ≤ T →
        ∫⁻ x in {x | S.rate T * Real.log T ≤ sourceCount a x.1}, (onlineCount a x.2 : ℝ≥0∞)
          ∂(P ρ T) ≤ ENNReal.ofReal C) ∧
      ∀ ρ : ℕ → SourceSpace α → α → ℕ, (∀ T, Measurable (ρ T)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, E ρ T ≤
          ∫⁻ x in {x | (sourceCount a x.1 : ℝ) < S.rate T * Real.log T},
            ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (sourceCount a x.1 / Real.log T))
              ∂(P ρ T) + ENNReal.ofReal ε) := by
  simp only [sourceGame_toPriorData]
  refine ⟨fun ρ hρ ε hε ↦ ?_, fun hb ↦ ?_⟩
  · filter_upwards [eventually_setLIntegral_onlineCount_div_le hK h𝓕 hL S hνν' ha hε] with T hT
    simpa using hT (ρ T) (hρ T) Set.univ .univ
  obtain ⟨C, hC, hlarge⟩ := exists_setLIntegral_onlineCount_large_le hK h𝓕 hL S hνν' ha hb
  refine ⟨⟨C, fun ρ hρ T _ ↦ hlarge T (ρ T) (hρ T)⟩, fun ρ hρ ε hε ↦ ?_⟩
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_setLIntegral_onlineCount_div_le hK h𝓕 hL S hνν' ha (half_pos hε),
    hlog.eventually_ge_atTop (2 * C / ε), hlog.eventually_gt_atTop 0] with T hT h2 h3
  have hE : MeasurableSet {s : Source α | (sourceCount a s : ℝ) < S.rate T * Real.log T} :=
    measurableSet_lt
      (measurable_from_top.comp ((measurable_pi_apply a).comp measurable_fst)) measurable_const
  rw [← lintegral_add_compl _ (measurable_fst hE), ENNReal.add_div]
  refine (add_le_add (hT (ρ T) (hρ T) _ hE) (d := ENNReal.ofReal (ε / 2)) ?_).trans_eq ?_
  · refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hset : (Prod.fst ⁻¹' {s : Source α | (sourceCount a s : ℝ) < S.rate T * Real.log T})ᶜ =
        {x : Source α × (Fin T → α × ℝ) | S.rate T * Real.log T ≤ sourceCount a x.1} := by
      ext x
      simp
    rw [hset]
    refine (hlarge T (ρ T) (hρ T)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hε] at h2
    linarith
  · rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rfl

end Incognita.P016
