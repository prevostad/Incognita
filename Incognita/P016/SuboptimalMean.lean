/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.ConstantMargin
public import Incognita.P013.RefinedUpperBound
public import Incognita.P013.SuboptimalArmConstant
public import Incognita.P016.InnerAlternative
public import Incognita.P016.PullConsequences

/-! # P016: the expected number of rounds where the index of the suboptimal arm is high

`high_index_count_mean` [INC-P016, Lemma `lem:sub`(b)]: on every event of the source,
`E[Σ_T] ≤ E[D_a(N'_a(T)/log T)] log T + (2γ + θ_T) log T`, with `θ_T → 0` uniformly in the source
sizes and in the event.

The steps are those of the paper.
* `unitProgramme_le_enlarged` (Step 4): the enlarged drift bound `l + b` is brought back to `l` by a
  mixture, which costs at most `c b / l`.
* `exists_enlarged_margin` (Steps 1 and 2): the programme with the enlarged bound, at the weights
  `(D_a(c) + 2γ, c)`, is more than some `ℓ > 1`, uniformly in `c ≥ 0`. The partition of the values
  of `c` is that of `Incognita.P013.exists_uniform_margin`; as the cost of the mixture grows with
  `c`, the source weight is first cut at a level `C` beyond which `D_a` is almost constant.
* `enlargedSubCount_le_add` (Step 5): the count is at most the threshold plus the number of atypical
  target samples.
* Step 6: the expected number of atypical target samples is bounded
  (`Incognita.P013.lintegral_le_add_deviation`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal unitInterval Topology

namespace Incognita.P016

/-- [INC-P016, proof of Lemma `lem:sub`(b), Step 4] Back to the drift bound `l`: the source law `q'`
of a pair within `l + b` is replaced by the mixture `(1 - h) q' + h q`, `h = b / (l + b)`. -/
lemma unitProgramme_le_enlarged {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l b : ℝ}
    (hl : 0 < l) (hb : 0 < b) (P : Measure ℝ) (P' : ProbabilityMeasure ℝ) (μ x : ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    unitProgramme 𝓕 l P P' μ x c ≤
      unitProgramme 𝓕 (l + b) P P' μ x c + ENNReal.ofReal (c * (b / l)) := by
  refine tsub_le_iff_right.1 (le_iInf₂ fun p hp ↦ tsub_le_iff_right.2 ?_)
  have hlb : 0 < l + b := by linarith
  have hh : b / (l + b) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hlb).2 (by linarith)⟩
  have h1h : 1 - b / (l + b) = l / (l + b) := by field_simp; ring
  obtain ⟨S, hS, hint, hkl⟩ := exists_mix_laws hp.2.1 hp.1 hh
  have hcomm (Q R : Measure ℝ) : unitIpm 𝓕 Q R = unitIpm 𝓕 R Q :=
    iSup_congr fun _ ↦ abs_sub_comm _ _
  have hd : unitIpm 𝓕 p.1 S ≤ l := by
    have h1 := unitIpm_mix_le h𝓕 hp.2.1 hp.1 hp.1 hh hint
    rw [unitIpm_self, mul_zero, add_zero, h1h, hcomm p.2] at h1
    rw [hcomm]
    refine h1.trans ((mul_le_mul_of_nonneg_left hp.2.2.2 (by positivity)).trans_eq ?_)
    field_simp
  have hlog : -Real.log (1 - b / (l + b)) ≤ b / l := by
    rw [h1h, ← Real.log_inv, inv_div]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  refine (iInf₂_le (p.1, S) ⟨hp.1, hS, hp.2.2.1, hd⟩).trans ?_
  rw [add_assoc, ENNReal.ofReal_mul hc, ← mul_add]
  gcongr
  exact (hkl P').trans (by gcongr)

/-- [INC-P016, proof of Lemma `lem:sub`(b), Steps 1, 2 and 4] For `μ_a < μ⋆ ≤ 1`, the programme with
the drift bound `l + b` and the level `μ⋆ - b`, at the weights `(D_a(c) + 2γ, c)`, is more than some
`ℓ > 1`, uniformly in `c ≥ 0`, in `0 < b ≤ ϱ` and in the laws within `ϱ` of `(ν_a, ν'_a)` in `W₁`.
For `c < c₁` the source law is arbitrary. -/
lemma exists_enlarged_margin {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ ℓ : ℝ, 1 < ℓ ∧ ∃ ϱ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r P ≤ ϱ → ∀ r' ∈ unitIntervalLaws,
        ∀ c : ℝ, 0 ≤ c → (c < c₁ ∨ unitIpm unitW1Class r' P' ≤ ϱ) → ∀ b : ℝ, 0 < b → b ≤ ϱ →
        ENNReal.ofReal ℓ <
          unitProgramme 𝓕 (l + b) r r' (μ - b) (unitDriftConstant 𝓕 l P P' μ c + 2 * γ) c := by
  set D : ℝ → ℝ := unitDriftConstant 𝓕 l P P' μ with hD
  have hD0 (c : ℝ) : 0 ≤ D c := Real.sInf_nonneg fun y hy ↦ hy.1.le
  rcases hμ1.lt_or_eq with hμ1 | rfl
  swap
  · -- for `μ⋆ = 1`, the target term is enough
    obtain ⟨ϱ, hϱ, H⟩ := (P013.programme_lsc h𝓕 hl zero_le_one rfl).2.2.2.2 P hP 1
      (ENNReal.ofReal (1 / γ)) (by
        rw [P013.kInfUpper_one_eq_top hμ]; exact ENNReal.ofReal_lt_top)
    refine ⟨1, one_pos, 2, one_lt_two, min ϱ 1, ⟨lt_min hϱ one_pos, min_le_right _ _⟩,
      fun r hr hrP r' hr' c hc _ b hb hbϱ ↦ ?_⟩
    have h1 := H r hr (1 - b) (hrP.trans (min_le_left _ _)) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hb]; exact hbϱ.trans (min_le_left _ _))
    have h2 := P013.unitProgramme_add_le 𝓕 (l + b) r r' (1 - b) c (hD0 c)
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * γ))
    rw [add_sub_cancel_left] at h2
    refine lt_of_lt_of_le ?_ (le_add_self.trans h2)
    calc ENNReal.ofReal 2 = ENNReal.ofReal (2 * γ) * ENNReal.ofReal (1 / γ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
          ENNReal.ofReal_ne_top h1
  obtain ⟨c₁, hc₁, ℓ, hℓ, ϱ, hϱ, H⟩ := P013.exists_uniform_margin h𝓕 hl hP hP' hμ hμ1 (half_pos hγ)
  have hanti := (P013.constant_continuous h𝓕 hl hP hP' hμ hμ1).2
  -- beyond `C`, the constant is almost at its infimum
  have hbdd : BddBelow (D '' Set.Ici 0) := ⟨0, by rintro _ ⟨c, -, rfl⟩; exact hD0 c⟩
  obtain ⟨_, ⟨C, hC, rfl⟩, hCγ⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ici.image D)
    (lt_add_of_pos_right (sInf (D '' Set.Ici 0)) hγ)
  have hC0 : 0 ≤ C := hC
  have hℓ0 : 0 < (ℓ - 1) / 2 := by linarith
  refine ⟨c₁, hc₁, (ℓ + 1) / 2, by linarith, min ϱ (l * ((ℓ - 1) / 2) / (C + 1)),
    ⟨lt_min hϱ.1 (by positivity), (min_le_left _ _).trans hϱ.2⟩,
    fun r hr hrP r' hr' c hc hsrc b hb hbϱ ↦ ?_⟩
  have hDc : D (min c C) ≤ D c + γ := by
    rcases le_total c C with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      linarith [csInf_le hbdd ⟨c, hc, rfl⟩]
  have h1 := H r hr (hrP.trans (min_le_left _ _)) r' (min c C) (le_min hc hC0)
    (hsrc.imp (min_le_left _ _).trans_lt fun h ↦ ⟨r', hr', rfl, h.trans (min_le_left _ _)⟩) (μ - b)
    (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hb]; exact hbϱ.trans (min_le_left _ _))
  have hcost : min c C * (b / l) ≤ (ℓ - 1) / 2 := by
    have h2 := (le_div_iff₀ (by linarith)).1 (hbϱ.trans (min_le_right _ _))
    rw [← mul_div_assoc, div_le_iff₀ hl]
    nlinarith [min_le_right c C]
  refine lt_of_add_lt_add_right (a := ENNReal.ofReal ((ℓ - 1) / 2)) ?_
  rw [← ENNReal.ofReal_add (by linarith) hℓ0.le, show (ℓ + 1) / 2 + (ℓ - 1) / 2 = ℓ by ring]
  refine h1.trans_le ((unitProgramme_le_enlarged h𝓕 hl hb r r' (μ - b) _ (le_min hc hC0)).trans ?_)
  exact add_le_add (P013.unitProgramme_mono 𝓕 _ _ _ _ (by linarith) (min_le_left _ _))
    (ENNReal.ofReal_le_ofReal hcost)

/-- The cost `Φ^M_s` on the grid is at least the programme over the laws on `[0, 1]`, between the
rounded empirical laws. Without source values, the source law `R'` plays no role. -/
lemma exists_unitProgramme_le_enlargedPairCost (𝓕 : Set (ℝ → ℝ)) (l μ : ℝ) (b : ℕ → ℝ)
    (W W' : ℕ → I) (X X' : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) (n' M : ℕ) :
    ∃ R' ∈ unitIntervalLaws, (1 ≤ n' → (R' : Measure ℝ) =
        (n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n', Measure.dirac (roundPoint M (X' j) (W' j))) ∧
      unitProgramme 𝓕 (l + b s)
          ((s : ℝ≥0∞)⁻¹ • ∑ j ∈ range s, Measure.dirac (roundPoint M (X j) (W j))) R' (μ - b s)
            s n' ≤
        enlargedPairCost 𝓕 l μ b W X n' W' X' s M := by
  have hgrid (y : ℝ) (hy : y ∈ unitGrid M) := mem_Icc_of_mem_unitGrid M hy
  obtain ⟨hP, hPS⟩ := P013.empirical_compl_unitGrid hs (x := fun j ↦ roundPoint M (X j) (W j))
    fun j ↦ roundPoint_mem_unitGrid M _ _
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · obtain ⟨h1, h2⟩ := P013.empirical_compl_unitGrid le_rfl
      (x := fun j ↦ roundPoint M (X' j) (W' j)) fun j ↦ roundPoint_mem_unitGrid M _ _
    refine ⟨⟨_, h1⟩, mem_unitIntervalLaws_of_compl_eq_zero hgrid h2, by omega, ?_⟩
    refine (unitProgramme_le_programme hgrid hPS h2 𝓕 _ _ _ _).trans_eq ?_
    simp [enlargedPairCost, programme]
  · obtain ⟨h1, h2⟩ := P013.empirical_compl_unitGrid hn'
      (x := fun j ↦ roundPoint M (X' j) (W' j)) fun j ↦ roundPoint_mem_unitGrid M _ _
    exact ⟨⟨_, h1⟩, mem_unitIntervalLaws_of_compl_eq_zero hgrid h2, fun _ ↦ rfl,
      unitProgramme_le_programme hgrid hPS h2 𝓕 _ _ _ _⟩

open Classical in
/-- [INC-P016, proof of Lemma `lem:sub`(b), Step 5], pathwise. Suppose that the programme of
`exists_enlarged_margin` at the weights `(x, c)` is more than `ℓ`, that `δ⁺_T ≤ ℓ Λ` and that
`c Λ ≤ n'`. Then `Σ_T` is at most `x Λ` plus the number of `s ∈ [1, T]` for which the empirical law
of the first `s` target values is at distance at least `ϱ/2` of `P`. -/
lemma enlargedSubCount_le_add {𝓕 : Set (ℝ → ℝ)} {l : ℝ} {P P' : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws) {μ ϱ x c c₁ ℓ Λ x₀ : ℝ}
    (hϱ : 0 < ϱ) (hΛ : 0 < Λ) (hx₀ : x₀ ≤ x) (hx : 0 ≤ x)
    (hJ : ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r P ≤ ϱ → ∀ r' ∈ unitIntervalLaws,
      (c < c₁ ∨ unitIpm unitW1Class r' P' ≤ ϱ) → ∀ b : ℝ, 0 < b → b ≤ ϱ →
        ENNReal.ofReal ℓ < unitProgramme 𝓕 (l + b) r r' (μ - b) x c)
    (S : CappedSchedule) (T : ℕ) (hδ : cappedRate S.bonus S.grid T ≤ ℓ * Λ)
    (hS : ∀ s : ℕ, x₀ * Λ < s → 2 / ϱ ≤ S.grid s ∧ S.width s ≤ ϱ)
    (W W' : ℕ → I) {X X' : ℕ → ℝ} (hX : ∀ j, X j ∈ Set.Icc (0 : ℝ) 1)
    (hX' : ∀ j, X' j ∈ Set.Icc (0 : ℝ) 1) {n' : ℕ} (hcn : c * Λ ≤ n')
    (hsrc : c < c₁ ∨ 1 ≤ n' ∧
      unitIpm unitW1Class ((n' : ℝ≥0∞)⁻¹ • ∑ j ∈ range n', Measure.dirac (X' j)) P' < ϱ / 2) :
    (enlargedSubCount 𝓕 l μ S T W X n' W' X' : ℝ≥0∞) ≤
      ENNReal.ofReal (x * Λ) + ∑ n ∈ Icc 1 T,
        if ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P
          then 1 else 0 := by
  set E : ℕ → Prop := fun n ↦
    ϱ / 2 ≤ unitIpm unitW1Class ((n : ℝ≥0∞)⁻¹ • ∑ j ∈ range n, Measure.dirac (X j)) P with hE
  refine le_trans (Nat.cast_le.2 (card_le_card (t := Icc 1 ⌊x * Λ⌋₊ ∪ (Icc 1 T).filter E) ?_)) ?_
  · intro s hs
    obtain ⟨hsT, M, hM, hle⟩ := mem_filter.1 hs
    have hs1 := (mem_Icc.1 hsT).1
    rcases le_or_gt (s : ℝ) (x * Λ) with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨hs1, Nat.le_floor h⟩)
    refine mem_union_right _ (mem_filter.2 ⟨hsT, ?_⟩)
    by_contra hEs
    obtain ⟨hgrid, hwidth⟩ := hS s ((mul_le_mul_of_nonneg_right hx₀ hΛ.le).trans_lt h)
    have hMϱ : 2 / ϱ ≤ M := hgrid.trans (Nat.cast_le.2 hM)
    obtain ⟨r, hr, hreq, hrP⟩ :=
      P013.exists_rounded_empirical_near hP hϱ hMϱ hs1 hX W (not_le.1 hEs)
    obtain ⟨R', hR', hR'eq, hcost⟩ :=
      exists_unitProgramme_le_enlargedPairCost 𝓕 l μ S.width W W' X X' hs1 n' M
    have hlt := hJ r hr hrP R' hR' (hsrc.imp_right fun ⟨h1, h2⟩ ↦ by
      obtain ⟨r', -, hr'eq, hr'P⟩ := P013.exists_rounded_empirical_near hP' hϱ hMϱ h1 hX' W' h2
      rwa [hR'eq h1, ← hr'eq]) (S.width s) (S.width_pos s hs1) hwidth
    refine (hcost.trans hle).not_gt ?_
    rw [← hreq]
    calc ENNReal.ofReal (cappedRate S.bonus S.grid T) ≤ ENNReal.ofReal Λ * ENNReal.ofReal ℓ := by
          rw [← ENNReal.ofReal_mul hΛ.le, mul_comm]
          exact ENNReal.ofReal_le_ofReal hδ
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top hlt
      _ ≤ _ := P013.ofReal_mul_unitProgramme_le 𝓕 _ r _ _ x c hΛ.le
      _ ≤ _ := P013.unitProgramme_mono 𝓕 _ r _ _ (by rw [mul_comm]; exact h.le)
          (by rw [mul_comm]; exact hcn)
  · refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_add, card_filter, Nat.cast_sum]
    refine add_le_add ?_ (sum_le_sum fun n _ ↦ by split_ifs <;> simp)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

/-- [INC-P016, Lemma `lem:sub`(b)] On every event of the source, the expectation of `Σ_T` is at most
that of `D_a(N'_a(T)/log T) log T`, up to `(2γ + θ_T) log T` with `θ_T → 0` uniformly in the source
sizes and in the event. `K ≥ 2` and the measurability of the event are not used (`nolint
unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem high_index_count_mean {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν) {γ : ℝ} (hγ : 0 < γ) :
    ∃ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 0) ∧
      ∀ T : ℕ, 3 ≤ T → ∀ N : SourceSpace α → α → ℕ, Measurable N →
      ∀ E : Set (SourceSpace α), MeasurableSet E →
        ∫⁻ w, ∫⁻ ω' in E, ∫⁻ X, (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a)
            (fun j ↦ X j a) (N ω' a) (w.1 a) (ω'.2 a) : ℝ≥0∞)
          ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν') ∂(seedMeasure α) ≤
        (∫⁻ ω' in E, ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a (N ω' a / Real.log T))
          ∂(sourceMeasure ν')) * ENNReal.ofReal (Real.log T) +
        ENNReal.ofReal ((2 * γ + θ T) * Real.log T) := by
  classical
  obtain ⟨hν, hν', -⟩ := hνν'
  have := hν.1
  have := hν'.1
  set P : ProbabilityMeasure ℝ := ⟨ν a, inferInstance⟩ with hPdef
  set P' : ProbabilityMeasure ℝ := ⟨ν' a, inferInstance⟩ with hP'def
  have hP : P ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hν.2 a)
  have hP' : P' ∈ unitIntervalLaws := mem_unitIntervalLaws_iff.2 (hν'.2 a)
  set D : ℝ → ℝ := unitArmConstant 𝓕 L ν ν' a with hDdef
  have hD0 (c : ℝ) : 0 ≤ D c := Real.sInf_nonneg fun y hy ↦ hy.1.le
  obtain ⟨c₁, hc₁, ℓ, hℓ, ϱ, hϱ, hJ⟩ :=
    exists_enlarged_margin h𝓕 (hL a) hP hP' ha (P008.bestMean_le_one hν) hγ
  obtain ⟨B, hBm, hBlim, hBdev⟩ := P013.exists_source_deviation_sets (ν' := ν') hP' rfl
    (ϱ := ϱ / 2) ⟨half_pos hϱ.1, by linarith [hϱ.1, hϱ.2]⟩
  -- the conditions on the horizon
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hMtop := (P013.isRoundedSchedule_properties
    (.inr ⟨S.bonus, S.isBonus, S.isFastGridSchedule, rfl⟩)).2.2.1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hMtop |>.eventually_ge_atTop (2 / ϱ)).and
      (S.tendsto_width.eventually_le_const hϱ.1))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (((tendsto_cappedRate_div_log S).eventually_lt_const hℓ).and
      (hlog.eventually_ge_atTop (n₀ / (2 * γ))))
  set β : ℕ → ℝ := fun T ↦ (sourceMeasure ν' (B ⌊c₁ * Real.log T / 2⌋₊)).toReal * D 0 +
    128 / ϱ ^ 3 / Real.log T with hβ
  refine ⟨fun T ↦ if T < T₀ then T else β T, ?_, fun T hT N hN E _ ↦ ?_⟩
  · have h1 : Tendsto (fun T : ℕ ↦ (sourceMeasure ν' (B ⌊c₁ * Real.log T / 2⌋₊)).toReal * D 0)
        atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hBlim.comp
        (tendsto_nat_floor_atTop.comp
          ((hlog.const_mul_atTop hc₁).atTop_div_const two_pos)))).mul_const (D 0)
    have h2 := h1.add (hlog.const_div_atTop (128 / ϱ ^ 3))
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    rw [ite_eq_right (not_lt.2 hT)]
  have hlog1 : 1 < Real.log T := (Real.lt_log_iff_exp_lt (by positivity)).2
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hT))
  set Λ := Real.log T with hΛdef
  have hΛ : 0 < Λ := by linarith
  set μE := (sourceMeasure ν').restrict E with hμE
  have hμE1 : μE Set.univ ≤ 1 := prob_le_one.trans' (Measure.restrict_apply_univ E).le
  beta_reduce
  split_ifs with hTT
  · -- small horizons: `Σ_T ≤ T`
    calc _ ≤ ∫⁻ _, ∫⁻ _, ∫⁻ _, (T : ℝ≥0∞) ∂(Bandits.streamMeasure ν) ∂μE ∂(seedMeasure α) :=
          lintegral_mono fun w ↦ lintegral_mono fun ω' ↦ lintegral_mono fun X ↦
            Nat.cast_le.2 (enlargedSubCount_le _ _ _ _ _ _ _ _ _ _)
      _ ≤ (T : ℝ≥0∞) := by
          simp only [lintegral_const, measure_univ, mul_one]
          exact mul_le_of_le_one_right' hμE1
      _ ≤ ENNReal.ofReal ((2 * γ + T) * Λ) := by
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
          nlinarith [mul_pos hγ hΛ, mul_nonneg hT0 (sub_nonneg.2 hlog1.le)]
      _ ≤ _ := le_add_self
  obtain ⟨hδT, hn₀T⟩ := hT₀ T (not_lt.1 hTT)
  set b := ⌊c₁ * Λ / 2⌋₊ with hb
  have hδΛ : cappedRate S.bonus S.grid T ≤ ℓ * Λ := ((div_lt_iff₀ hΛ).1 hδT).le
  have hSn (n : ℕ) (hn : 2 * γ * Λ < n) : 2 / ϱ ≤ S.grid n ∧ S.width n ≤ ϱ := by
    refine hn₀ n (Nat.cast_le (α := ℝ).1 (le_trans ?_ hn.le))
    rwa [div_le_iff₀' (by positivity)] at hn₀T
  have hDm : Measurable fun ω ↦ ENNReal.ofReal (D ((N ω a : ℝ) / Λ)) :=
    (measurable_from_top (f := fun n : ℕ ↦ ENNReal.ofReal (D ((n : ℝ) / Λ)))).comp
      ((measurable_pi_apply a).comp hN)
  have hXlaw (j : ℕ) : (Bandits.streamMeasure ν).map (fun X ↦ X j a) = P :=
    (Bandits.hasLaw_eval_eval_streamMeasure ν j a).map_eq
  have hXIcc : ∀ᵐ X ∂(Bandits.streamMeasure ν), ∀ j, X j a ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j ↦ ae_of_ae_map (f := fun X : ℕ → α → ℝ ↦ X j a)
      (by fun_prop : Measurable _).aemeasurable (by rw [hXlaw j]; exact hν.2 a)
  -- the expectation, for a fixed seed
  have hinner (w : RoundingSeed α) :
      ∫⁻ ω', ∫⁻ X, (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ X j a) (N ω' a)
        (w.1 a) (ω'.2 a) : ℝ≥0∞) ∂(Bandits.streamMeasure ν) ∂μE ≤
      (∫⁻ ω, ENNReal.ofReal (D ((N ω a : ℝ) / Λ)) ∂μE) * ENNReal.ofReal Λ +
        ENNReal.ofReal ((2 * γ + β T) * Λ) := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (D ((N ω a : ℝ) / Λ)) * ENNReal.ofReal Λ +
          ((B b).indicator (fun _ ↦ ENNReal.ofReal (D 0) * ENNReal.ofReal Λ) ω +
            (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3)))) ∂μE := by
          refine lintegral_mono_ae ((ae_restrict_of_ae (ae_mem_unitSourceSpace hν'.2)).mono
            fun ω hω ↦ ?_)
          -- the bound with the ratio `c`
          have key (c : ℝ) (hc : 0 ≤ c) (hcn : c * Λ ≤ N ω a)
              (hsrc : c < c₁ ∨ 1 ≤ N ω a ∧ unitIpm unitW1Class ((N ω a : ℝ≥0∞)⁻¹ •
                ∑ j ∈ range (N ω a), Measure.dirac (ω.2 a j)) P' < ϱ / 2) :
              ∫⁻ X, (enlargedSubCount 𝓕 (L a) (bestMean ν) S T (w.2 a) (fun j ↦ X j a) (N ω a)
                (w.1 a) (ω.2 a) : ℝ≥0∞) ∂(Bandits.streamMeasure ν) ≤
              ENNReal.ofReal (D c) * ENNReal.ofReal Λ +
                (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3)) := by
            refine (P013.lintegral_le_add_deviation hP (X := fun j X ↦ X j a) (fun j ↦ by fun_prop)
              hXlaw (Bandits.iIndepFun_eval_streamMeasure'' ν a) hϱ T (hXIcc.mono fun X hX ↦
                enlargedSubCount_le_add hP hP' (x := D c + 2 * γ) (x₀ := 2 * γ) hϱ.1 hΛ
                  (by linarith [hD0 c]) (by linarith [hD0 c]) (fun r hr hrP r' hr' ↦
                    hJ r hr hrP r' hr' c hc) S T hδΛ hSn (w.2 a) (w.1 a) hX (hω a) hcn
                      hsrc)).trans_eq ?_
            rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hD0 c) hΛ.le) (by positivity),
              ENNReal.ofReal_mul (hD0 c), add_assoc]
          by_cases hωB : ω ∈ B b
          · -- on the bad event, forget the source
            rw [Set.indicator_of_mem hωB]
            exact (key 0 le_rfl (by simp) (.inl hc₁)).trans le_add_self
          · rw [Set.indicator_of_notMem hωB, zero_add]
            refine key _ (by positivity) (div_mul_cancel₀ _ hΛ.ne').le ?_
            refine (lt_or_ge _ _).imp_right fun hcc ↦ ?_
            have hbn : b < N ω a := by
              refine Nat.cast_lt (α := ℝ).1 ((Nat.floor_le (by positivity)).trans_lt ?_)
              linarith [(le_div_iff₀ hΛ).1 hcc, mul_pos hc₁ hΛ]
            exact ⟨by omega, hBdev b ω hωB _ hbn⟩
      _ = (∫⁻ ω, ENNReal.ofReal (D ((N ω a : ℝ) / Λ)) ∂μE) * ENNReal.ofReal Λ +
            (ENNReal.ofReal (D 0) * ENNReal.ofReal Λ * μE (B b) +
              (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3)) * μE Set.univ) := by
          rw [lintegral_add_left (hDm.mul_const _), lintegral_mul_const _ hDm,
            lintegral_add_left (measurable_const.indicator (hBm b)),
            lintegral_indicator_const (hBm b), lintegral_const]
      _ ≤ (∫⁻ ω, ENNReal.ofReal (D ((N ω a : ℝ) / Λ)) ∂μE) * ENNReal.ofReal Λ +
            (ENNReal.ofReal (D 0) * ENNReal.ofReal Λ * sourceMeasure ν' (B b) +
              (ENNReal.ofReal (2 * γ * Λ) + ENNReal.ofReal (128 / ϱ ^ 3))) := by
          gcongr
          · exact Measure.restrict_le_self
          · exact mul_le_of_le_one_right' hμE1
      _ = _ := by
          have hϱ0 := hϱ.1
          have hD00 := hD0 0
          rw [← ENNReal.ofReal_toReal (measure_ne_top (sourceMeasure ν') (B b)),
            ← ENNReal.ofReal_mul hD00, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          simp only [hβ, ← hΛdef, ← hb]
          field_simp
          ring
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end Incognita.P016
