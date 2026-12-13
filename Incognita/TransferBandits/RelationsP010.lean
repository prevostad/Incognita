/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.FixedSizes
public import Incognita.P010.StackModel
public import Incognita.P010.Separation
public import Incognita.P010.SubpolynomialSizes
public import Incognita.P002.LowerBound
public import Incognita.TransferBandits.Relations

/-! # Relations involving P010 (and P002, P003, P006)

Implications, consistency checks and cross-paper relations involving
[INC-P010] (`papers/P010-deterministic-vs-adaptive-sources`), [INC-P002], [INC-P003] and
[INC-P006]. Placed in a separate module so `Incognita.TransferBandits.Relations` stays below the
file-length limit and free of import cycles with `Incognita.P010.*`.

## Main statements

* `Relations.prob_underestimate_log_le_of_prob_underestimate_le_cube`: [INC-P010]'s
  `prob_underestimate_le_cube` (`t^{-3}`) implies [INC-P006]'s `prob_underestimate_log_le`
  (`t^{-2}`), same hypotheses.
* `Relations.bcucb_fixed_sizes_of_lemmas`: [INC-P010, `lem:stack`, `lem:decomposition`,
  `lem:termA`, `lem:termB`, `lem:termC`] and [INC-P003, `lem:mixture`], taken as hypotheses in the
  form of their frozen statements, give [INC-P010, `thm:main` (b)] (`bcucb_fixed_sizes`), following
  the paper's stack-model proof.
* `Relations.not_subpolynomial_of_separation`: combining [INC-P010, `thm:main` (b), `thm:main` (c),
  `prop:subpoly`] and [INC-P003, `lem:prior-game` (b)] shows that any separating prior game cannot
  have subpolynomial round counts `log (T'(T) + 1) / log T → 0` (no contradiction).
* `Relations.followSource_not_isConsistentAgainst_det_of_exclusion`: the second conjunct of
  [INC-P003, `prop:exclusion`] puts `π^tr` outside `𝒞^det_L` for every `L > 0` (and, with
  [INC-P010, `thm:main` (a)], outside `𝒞^game_L` and `𝒞_L`).
* `Relations.isLawConsistent_of_isConsistentAgainst_det`: on a finite support `S ⊆ [0, 1]` and any
  test class `𝓕` with the mean property `(M)`, every learner of `𝒞^det_L` belongs to P002's
  `Cons(N')` for every deterministic sequence `N'`.
* `Relations.armConstant_le_eight_div_gap_sq_of_p002_p010`: combining [INC-P002, `prop:lower`]
  (lower bound over `Cons(N')`) with [INC-P010, `thm:main` (b)] (upper bound for `BC-UCB ∈ 𝒞^det_L`)
  gives `D_a(c̄_a) ≤ 8 / Δ_a²` (no contradiction).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.TransferBandits

open scoped Topology ENNReal

namespace Incognita.TransferBandits.Relations

variable {α : Type*} [MeasurableSpace α] [DecidableEq α]

omit [MeasurableSpace α] [DecidableEq α] in
/-- **Implication** (`Incognita.P010.prob_underestimate_le_cube` ⇒
`Incognita.P006.prob_underestimate_log_le`): the `t^{-3}` bound of P010 (`lem:termA`) implies the
`t^{-2}` bound of P006 (`cor:ucb`) for the exact same event and hypotheses, since `t^{-3} ≤ t^{-2}`
for every `t : ℕ`. -/
lemma prob_underestimate_log_le_of_prob_underestimate_le_cube [DecidableEq α]
    [MeasurableSpace α] {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {b : α} {t : ℕ}
    (hcube : trajMeasure alg (Environment.bandit ν) {ω | pullCount IT.action b t ω ≠ 0 ∧
        empMean IT.action IT.feedback b t ω +
          √(2 * Real.log t / pullCount IT.action b t ω) ≤ (ν b)[id]} ≤
      ENNReal.ofReal (1 / (t : ℝ) ^ 3)) :
    trajMeasure alg (Environment.bandit ν) {ω | pullCount IT.action b t ω ≠ 0 ∧
        empMean IT.action IT.feedback b t ω +
          √(2 * Real.log t / pullCount IT.action b t ω) ≤ (ν b)[id]} ≤
      ENNReal.ofReal (1 / (t : ℝ) ^ 2) := by
  refine hcube.trans (ENNReal.ofReal_le_ofReal ?_)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ ht1 (by norm_num : 2 ≤ 3))

/-- **Implication** [INC-P010, `lem:stack`, `lem:decomposition`, `lem:termA`, `lem:termB`,
`lem:termC` and INC-P003, `lem:mixture` ⇒ INC-P010, `thm:main`(b)]: taking the six frozen
statements as hypotheses gives `Incognita.Statements.P010.bcucb_fixed_sizes` (`E[N_a(T)] ≤
8 log T / Δ_a² + 2` for every fixed size and `BC-UCB ∈ 𝒞^det_L`), following the paper's proof
through the stack model (the frozen proof `Incognita.P010.bcucb_fixed_sizes` bypasses
`lem:stack`). Same hypotheses and constants. -/
lemma bcucb_fixed_sizes_of_lemmas [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ}
    (hstack : ∀ (s : Source α) (ν : Kernel α ℝ), ν ∈ unitBandits α →
      ∀ (P : Measure (α × ℕ → ℝ)) [IsProbabilityMeasure P] (X : α → ℕ → (α × ℕ → ℝ) → ℝ),
        (∀ k u, Measurable (X k u)) →
        iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P →
        (∀ k u, HasLaw (X k u) (ν k) P) → ∀ T : ℕ,
          P.map (fun ω ↦ stackHist (fun n h ↦ bcucbArm e L n (s, h)) (fun k u ↦ X k u ω) T) =
            onlineKernel (TransferAlgorithm.bcucb e L) ν T s)
    (hdecomp : ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ meanBand L → ∀ {a k₀ : α},
      (∃ b, (ν a)[id] < (ν b)[id]) → (ν k₀)[id] = bestMean ν → ∀ {T : ℕ}, 3 ≤ T →
      ∀ (s : Source α) (X : α → ℕ → ℝ),
        onlineCount a (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) ≤
          ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ +
            onlineTerm k₀ (bestMean ν) (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T) +
            capTerm L s k₀ (bestMean ν) T +
            subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊
              (stackHist (fun n h ↦ bcucbArm e L n (s, h)) X T))
    (htermA : ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ meanBand L → ∀ {a k₀ : α},
      (∃ b, (ν a)[id] < (ν b)[id]) → (ν k₀)[id] = bestMean ν → ∀ {T : ℕ}, 3 ≤ T →
      ∀ s : Source α,
        ∫ h, (onlineTerm k₀ (bestMean ν) h : ℝ)
            ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤ 1 / 4)
    (htermB : ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ meanBand L → ∀ {a k₀ : α},
      (∃ b, (ν a)[id] < (ν b)[id]) → (ν k₀)[id] = bestMean ν → ∀ {T : ℕ}, 3 ≤ T →
      ∀ n : α → ℕ,
        ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ)
            ∂(sourceMeasure ν') ≤ 0.65)
    (htermC : ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ meanBand L → ∀ {a k₀ : α},
      (∃ b, (ν a)[id] < (ν b)[id]) → (ν k₀)[id] = bestMean ν → ∀ {T : ℕ}, 3 ≤ T →
      ∀ s : Source α,
        ∫ h, (subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ h : ℝ)
            ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤ 1 / (T : ℝ) ^ 3)
    (hmix : ∀ {ν ν' : Kernel α ℝ}, ν ∈ unitBandits α → ν' ∈ unitBandits α →
      ∀ (n : α → ℕ) (T : ℕ) (f : Source α × (Fin T → α × ℝ) → ℝ≥0∞), Measurable f →
        ∫⁻ p, f p ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) =
          ∫⁻ ω, (∫⁻ h, f (sourceData (constSize n) ω, h)
              ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T (sourceData (constSize n) ω)))
            ∂(sourceMeasure ν')) :
    (∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2) ∧
      IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L) := by
  have hbound : ∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2 := by
    intro ν ν' hνν' n a ha T hT
    have : IsMarkovKernel ν := hνν'.1.1
    have : IsMarkovKernel ν' := hνν'.2.1.1
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    have hk₀' : (ν k₀)[id] = bestMean ν := hk₀
    have hΔ0 : 0 < bestMean ν - (ν a)[id] := by
      obtain ⟨b, hb⟩ := ha
      have := P008.integral_id_le_bestMean ν b
      linarith
    have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
    have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    set ℓ := ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ with hℓ
    set C : ℝ := ℓ + 1 / 4 + 1 / (T : ℝ) ^ 3 with hC
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    set P : Measure (α × ℕ → ℝ) := Measure.infinitePi fun p : α × ℕ ↦ ν p.1 with hP
    have hXm : ∀ k u, Measurable (fun ω : α × ℕ → ℝ ↦ ω (k, u)) := fun k u ↦ measurable_pi_apply _
    have hind : iIndepFun (fun p : α × ℕ ↦ fun ω : α × ℕ → ℝ ↦ ω p) P :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hlaw : ∀ k u, HasLaw (fun ω : α × ℕ → ℝ ↦ ω (k, u)) (ν k) P := fun k u ↦
      ⟨(measurable_pi_apply _).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun p : α × ℕ ↦ ν p.1) (k, u)⟩
    have hm_count : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount a h : ℝ) :=
      measurable_from_nat.comp (measurable_onlineCount a)
    have hs : ∀ s : Source α, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤
          ENNReal.ofReal (C + (capTerm L s k₀ (bestMean ν) T : ℝ)) := by
      intro s
      set Q := onlineKernel (TransferAlgorithm.bcucb e L) ν T s with hQ
      set Smap : (α × ℕ → ℝ) → Fin T → α × ℝ :=
        fun ω ↦ stackHist (fun n h ↦ bcucbArm e L n (s, h)) (fun k u ↦ ω (k, u)) T with hSmap
      have hSmap_m : Measurable Smap :=
        (P010.measurable_stackHist (fun n ↦ (measurable_bcucbArm e L n).comp
          (measurable_const.prodMk measurable_id)) T).comp
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun u ↦ hXm k u)
      have hmap : P.map Smap = Q := hstack s ν hνν'.1 P (fun k u ω ↦ ω (k, u)) hXm hind hlaw T
      have hcard : ∀ p : Fin T → Prop, ∀ [DecidablePred p], (Finset.univ.filter p).card ≤ T :=
        fun p _ ↦ (Finset.card_filter_le _ _).trans (Finset.card_fin T).le
      have hc_int : Integrable (fun h ↦ (onlineCount a h : ℝ)) Q :=
        P010.integrable_natCast_of_le hm_count (P002.onlineCount_le a)
      have hon_int : Integrable (fun h ↦ (onlineTerm k₀ (bestMean ν) h : ℝ)) Q :=
        P010.integrable_natCast_of_le (P010.measurable_onlineTerm k₀ _ T) fun h ↦ by
          unfold onlineTerm; exact hcard _
      have hsub_int : Integrable (fun h ↦ (subTerm a (bestMean ν) ℓ h : ℝ)) Q :=
        P010.integrable_natCast_of_le (P010.measurable_subTerm a _ ℓ T) fun h ↦ by
          unfold subTerm; exact hcard _
      have h1 := ofReal_integral_eq_lintegral_ofReal hc_int (.of_forall fun _ ↦ Nat.cast_nonneg _)
      simp only [ENNReal.ofReal_natCast] at h1
      rw [← h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA := htermA hνν' ha hk₀' hT s
      have hC' := htermC hνν' ha hk₀' hT s
      have hmap_int : ∀ {F : (Fin T → α × ℝ) → ℝ}, Measurable F →
          ∫ h, F h ∂Q = ∫ ω, F (Smap ω) ∂P := fun hFm ↦ by
        rw [← hmap, integral_map hSmap_m.aemeasurable hFm.aestronglyMeasurable]
      have hon_P : Integrable (fun ω ↦ (onlineTerm k₀ (bestMean ν) (Smap ω) : ℝ)) P := by
        rw [← hmap] at hon_int; exact hon_int.comp_measurable hSmap_m
      have hsub_P : Integrable (fun ω ↦ (subTerm a (bestMean ν) ℓ (Smap ω) : ℝ)) P := by
        rw [← hmap] at hsub_int; exact hsub_int.comp_measurable hSmap_m
      have hc_P : Integrable (fun ω ↦ (onlineCount a (Smap ω) : ℝ)) P := by
        rw [← hmap] at hc_int; exact hc_int.comp_measurable hSmap_m
      rw [hmap_int hm_count]
      rw [hmap_int (P010.measurable_onlineTerm k₀ _ T)] at hA
      rw [hmap_int (P010.measurable_subTerm a _ ℓ T)] at hC'
      have hpt : ∀ ω, (onlineCount a (Smap ω) : ℝ) ≤
          ((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
            ((onlineTerm k₀ (bestMean ν) (Smap ω) : ℝ) +
              (subTerm a (bestMean ν) ℓ (Smap ω) : ℝ)) := fun ω ↦ by
        have hd : ((onlineCount a (Smap ω) : ℕ) : ℝ) ≤
            ((ℓ + onlineTerm k₀ (bestMean ν) (Smap ω) + capTerm L s k₀ (bestMean ν) T +
              subTerm a (bestMean ν) ℓ (Smap ω) : ℕ) : ℝ) := by
          exact_mod_cast hdecomp hνν' ha hk₀' hT s (fun k u ↦ ω (k, u))
        push_cast at hd
        linarith
      calc ∫ ω, (onlineCount a (Smap ω) : ℝ) ∂P
          ≤ ∫ ω, (((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
              ((onlineTerm k₀ (bestMean ν) (Smap ω) : ℝ) +
                (subTerm a (bestMean ν) ℓ (Smap ω) : ℝ))) ∂P :=
            integral_mono hc_P ((integrable_const _).add (hon_P.add hsub_P)) hpt
        _ = ((ℓ : ℝ) + capTerm L s k₀ (bestMean ν) T) +
              (∫ ω, (onlineTerm k₀ (bestMean ν) (Smap ω) : ℝ) ∂P +
                ∫ ω, (subTerm a (bestMean ν) ℓ (Smap ω) : ℝ) ∂P) := by
            rw [integral_add (integrable_const _) ?_, integral_add hon_P hsub_P,
              integral_const, probReal_univ, one_smul]
            exact hon_P.add hsub_P
        _ ≤ C + capTerm L s k₀ (bestMean ν) T := by simp only [hC]; linarith
    set cap : SourceSpace α → ℝ := fun ω ↦
      (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ) with hcap
    have hcapi : Integrable cap (sourceMeasure ν') :=
      (integrable_const (T : ℝ)).mono'
        (P010.measurable_capTerm_constSize L n k₀ _ T).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [hcap, Real.norm_natCast]
          exact_mod_cast (Finset.card_filter_le _ _).trans
            ((Nat.card_Ico _ _).le.trans (Nat.sub_le _ _)))
    have hle : ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          ENNReal.ofReal (C + 0.65) := by
      rw [hmix hνν'.1 hνν'.2.1 n T (fun p ↦ (onlineCount a p.2 : ℝ≥0∞))
        ((measurable_from_top.comp (measurable_onlineCount a)).comp measurable_snd)]
      calc ∫⁻ ω, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
              ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T (sourceData (constSize n) ω))
            ∂(sourceMeasure ν')
          ≤ ∫⁻ ω, ENNReal.ofReal (C + cap ω) ∂(sourceMeasure ν') :=
            lintegral_mono fun ω ↦ hs (sourceData (constSize n) ω)
        _ = ENNReal.ofReal (∫ ω, (C + cap ω) ∂(sourceMeasure ν')) :=
            (ofReal_integral_eq_lintegral_ofReal ((integrable_const C).add hcapi)
              (.of_forall fun ω ↦ add_nonneg hC0 (Nat.cast_nonneg _))).symm
        _ ≤ ENNReal.ofReal (C + 0.65) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (integrable_const C) hcapi, integral_const, probReal_univ, one_smul]
            linarith [htermB hνν' ha hk₀' hT n]
    have hreal : ∫ p, (onlineCount a p.2 : ℝ)
        ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤ C + 0.65 := by
      rw [P008.lintegral_onlineCount_eq_ofReal] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have hℓ' : (ℓ : ℝ) < 8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hT3 : 1 / (T : ℝ) ^ 3 ≤ 1 / 27 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hT' 3]
    have h65 : (0.65 : ℝ) = 13 / 20 := by norm_num
    linarith
  refine ⟨hbound, ?_⟩
  rintro ν ν' hνν' ρ ⟨n, rfl⟩ a ha c hc
  have hΔ0 : 0 < bestMean ν - (ν a)[id] := by
    obtain ⟨b, hb⟩ := ha
    have := P008.integral_id_le_bestMean ν b
    linarith
  set M := 8 / (bestMean ν - (ν a)[id]) ^ 2 + 2 with hM
  have hlog : Tendsto (fun T : ℕ ↦ M * (Real.log T / (T : ℝ) ^ c)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have h1 := hbound ν ν' hνν' (n T) a ha T hT
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 = 8 / (bestMean ν - (ν a)[id]) ^ 2 *
      Real.log T := by ring
  rw [this] at h1
  simp only [hM]
  nlinarith

/-- **Consistency check** [INC-P010, `thm:main`(b)-(c), `prop:subpoly` and INC-P003,
`lem:prior-game`(b)]: combining `BC-UCB ∈ 𝒞^det_L` (`thm:main`(b)), the linear lower bound against
the prior game `(g T, T' T)` (`thm:main`(c)), the bound `(g T).counts (T' T) ≤ T' T`
(`lem:prior-game`(b)) and `prop:subpoly` shows that the round counts `T'(T)` of any separating prior
game cannot be subpolynomial (`log (T'(T) + 1) / log T ↛ 0`). No contradiction. -/
lemma not_subpolynomial_of_separation [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ}
    {a₂ : α} {ν : Kernel α ℝ} {g : ℕ → PriorStrategy α} {T' : ℕ → ℕ}
    (hbcucb : IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L))
    (hband : (ν, ν) ∈ meanBand L)
    (hbound : ∀ T : ℕ, 3 ≤ T →
      (1 - Real.exp (-(T : ℝ))) *
          ((T : ℝ) - 1 - ((Fintype.card α : ℝ) - 2) * (1 + 8 * Real.log T)) ≤
        ∫ p, (onlineCount a₂ p.2 : ℝ)
          ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T))
    (hprior : ∀ T, IsSizeRule ((g T).counts (T' T)) ∧ ∀ ω k, (g T).counts (T' T) ω k ≤ T' T)
    (hsubpoly : IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L) →
      (ν, ν) ∈ meanBand L → IsSourceStrategy (fun T ↦ (g T).counts (T' T)) →
      (∀ T ω k, (g T).counts (T' T) ω k ≤ T' T) →
      Tendsto (fun T : ℕ ↦ Real.log ((T' T : ℝ) + 1) / Real.log T) atTop (𝓝 0) →
      Tendsto (fun T : ℕ ↦
          (∫ p, (onlineCount a₂ p.2 : ℝ)
              ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T)) /
            (T : ℝ) ^ (1 : ℝ))
        atTop (𝓝 0)) :
    ¬ Tendsto (fun T : ℕ ↦ Real.log ((T' T : ℝ) + 1) / Real.log T) atTop (𝓝 0) := by
  intro hlim
  have ht := hsubpoly hbcucb hband (fun T ↦ (hprior T).1) (fun T ↦ (hprior T).2) hlim
  set C : ℝ := (Fintype.card α : ℝ) - 2 with hC
  have hC0 : 0 ≤ C := by rw [hC, sub_nonneg]; exact_mod_cast hK
  have hε : (0 : ℝ) < 1 / (128 * (C + 1)) := by positivity
  have hlog := tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.def hε)
  have hev : ∀ᶠ T : ℕ in atTop, (1 / 2 : ℝ) ≤
      (∫ p, (onlineCount a₂ p.2 : ℝ)
          ∂(gameMeasure ν ((g T).counts (T' T)) ν (TransferAlgorithm.bcucb e L) T)) /
        (T : ℝ) ^ (1 : ℝ) := by
    filter_upwards [hlog, eventually_ge_atTop (max 8 ⌈16 * C⌉₊)] with T hlogT hT
    have hT8 : (8 : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
    have hTC : 16 * C ≤ T := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hT)
    have hlog0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hlog0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at hlogT
    have h1 := hbound T (by exact_mod_cast (by linarith : (3 : ℝ) ≤ T))
    have hexp : Real.exp (-(T : ℝ)) ≤ 1 / 4 := by
      have := Real.add_one_le_exp (T : ℝ)
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hCl : C * (8 * Real.log T) ≤ T / 16 := by
      have : C * (8 * Real.log T) ≤ C * (8 * (1 / (128 * (C + 1)) * T)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
      refine this.trans ?_
      rw [show C * (8 * (1 / (128 * (C + 1)) * T)) = C / (C + 1) * (T / 16) by field_simp; ring]
      have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have hx : 3 * (T : ℝ) / 4 ≤ (T : ℝ) - 1 - C * (1 + 8 * Real.log T) := by nlinarith
    have h2 : 3 / 4 * (3 * (T : ℝ) / 4) ≤
        (1 - Real.exp (-(T : ℝ))) * ((T : ℝ) - 1 - C * (1 + 8 * Real.log T)) :=
      mul_le_mul (by linarith) hx (by positivity) (by linarith)
    rw [Real.rpow_one, le_div_iff₀ (by linarith)]
    linarith
  obtain ⟨T, h1, h2⟩ :=
    (hev.and (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  linarith

omit [DecidableEq α] in
/-- **Implication** [INC-P003, `prop:exclusion` (second conjunct) ⇒ `π^tr ∉ 𝒞^det_L`]: the witness
of failure of `followSource` on a pair `(ν, ν)` with deterministic source sizes puts `followSource`
outside `𝒞^det_L` for every `L > 0` (stronger than `∉ 𝒞_L`), and with [INC-P010, `thm:main`(a)]
outside `𝒞^game_L` and `𝒞_L` as well. -/
lemma followSource_not_isConsistentAgainst_det_of_exclusion [Fintype α] [LinearOrder α]
    [Nonempty α]
    (hfail : ∃ ν ∈ unitBandits α, ∃ n : α → ℕ, (∀ k, 1 ≤ n k) ∧ ∃ a, (∃ b, (ν a)[id] < (ν b)[id]) ∧
      ∃ c : ℝ, 0 < c ∧
      ¬ Tendsto (fun T : ℕ ↦ (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν (constSize n) ν
          (TransferAlgorithm.followSource (α := α)) T)) / (T : ℝ) ^ c) atTop (𝓝 0))
    {L : α → ℝ} (hL : ∀ a, 0 < L a) :
    ¬ IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.followSource (α := α)) := by
  obtain ⟨ν, hν, n, -, a, ha, c, hc, hnot⟩ := hfail
  intro hcons
  exact hnot (hcons ν ν (mem_meanBand_self (fun k ↦ (hL k).le) hν)
    (fun _ ↦ constSize n) (constSize_mem_deterministicStrategies n) a ha c hc)

omit [DecidableEq α] in
/-- **Relation between [INC-P010, `def:classes`] and [INC-P002, `def:class`]**: on a finite support
`S ⊆ [0, 1]` and any test class `𝓕` with the mean property `(M)` (`|m(q) - m(q')| ≤ d_𝓕(q, q')`,
including `meanClass`, `w1Class`, `ksClass`, `tvClass`), `Θ = lawDriftClass 𝓕 L ⊆ 𝒫_L`, so every
learner of `𝒞^det_L` belongs to P002's `Cons(N')` for every deterministic sequence `N'`. -/
lemma isLawConsistent_of_isConsistentAgainst_det [Finite α] {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)} (hM : HasMeanProperty 𝓕)
    {L : α → ℝ} (N' : ℕ → α → ℕ) {π : TransferAlgorithm α}
    (hπ : IsConsistentAgainst L deterministicStrategies π) :
    IsLawConsistent 𝓕 L N' π := by
  have := Fintype.ofFinite α
  intro ν ν' hνν' a ha c hc
  have hν_unit : ν ∈ unitBandits α := ⟨hνν'.1.1, fun k ↦ by
    rw [ae_iff]
    exact measure_mono_null (t := (↑S : Set ℝ)ᶜ)
      (fun x hx hmem ↦ hx (hS x hmem)) (hνν'.1.2 k)⟩
  have hν'_unit : ν' ∈ unitBandits α := ⟨hνν'.2.1.1, fun k ↦ by
    rw [ae_iff]
    exact measure_mono_null (t := (↑S : Set ℝ)ᶜ)
      (fun x hx hmem ↦ hx (hS x hmem)) (hνν'.2.1.2 k)⟩
  have hband : (ν, ν') ∈ meanBand L := by
    have := hνν'.1.1
    have := hνν'.2.1.1
    refine ⟨hν_unit, hν'_unit, fun k ↦ ?_⟩
    rw [integral_id_eq_vecMean (hνν'.1.2 k), integral_id_eq_vecMean (hνν'.2.1.2 k)]
    exact (hM _ (lawVec_mem_probVecs (hνν'.1.2 k)) _ (lawVec_mem_probVecs (hνν'.2.1.2 k))).trans
      (hνν'.2.2 k).le
  have hsub : ∃ b, (ν a)[id] < (ν b)[id] := by
    have : Nonempty α := ⟨a⟩
    obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    exact ⟨b, by rw [hb]; exact ha⟩
  exact hπ ν ν' hband (fun T ↦ constSize (N' T)) ⟨N', rfl⟩ a hsub c hc

/-- **Lower vs upper bound check** [INC-P002, `prop:lower` against INC-P010, `thm:main`(b)]:
`BC-UCB ∈ 𝒞^det_L` belongs to P002's `Cons(N')` on any support `S ⊆ [0, 1]` and test class `𝓕` with
the mean property `(M)` (`isLawConsistent_of_isConsistentAgainst_det`). Combining P002's asymptotic
lower bound `D_a(c̄_a) ≤ liminf E[N_a(T)] / log T` with P010's finite-time upper bound
`E[N_a(T)] ≤ 8 log T / Δ_a² + 2` on `BC-UCB` yields `D_a(c̄_a) ≤ 8 / Δ_a²` (consistent with
Pinsker's bound `D_a(c̄_a) ≤ 1 / K_0 ≤ 1 / (2 Δ_a²) < 8 / Δ_a²`; no contradiction). -/
lemma armConstant_le_eight_div_gap_sq_of_p002_p010 [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (e : Fin (Fintype.card α) ≃ α)
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)}
    (hM : HasMeanProperty 𝓕) {L : α → ℝ} (N' : ℕ → α → ℕ)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hupper : (∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2) ∧
      IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L))
    (hlower : IsLawConsistent 𝓕 L N' (TransferAlgorithm.bcucb e L) →
      ENNReal.ofReal (armConstant 𝓕 L ν ν' a
          (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
        liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν (TransferAlgorithm.bcucb e L) T)) /
          ENNReal.ofReal (Real.log T)) atTop) :
    armConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal ≤
      8 / (bestMean ν - (ν a)[id]) ^ 2 := by
  have := hνν'.1.1
  have := hνν'.2.1.1
  have hcons := isLawConsistent_of_isConsistentAgainst_det hS hM N' hupper.2
  have hlo := hlower hcons
  have hν_unit : ν ∈ unitBandits α := ⟨hνν'.1.1, fun k ↦ by
    rw [ae_iff]
    exact measure_mono_null (t := (↑S : Set ℝ)ᶜ)
      (fun x hx hm ↦ hx (hS x hm)) (hνν'.1.2 k)⟩
  have hν'_unit : ν' ∈ unitBandits α := ⟨hνν'.2.1.1, fun k ↦ by
    rw [ae_iff]
    exact measure_mono_null (t := (↑S : Set ℝ)ᶜ)
      (fun x hx hm ↦ hx (hS x hm)) (hνν'.2.1.2 k)⟩
  have hband : (ν, ν') ∈ meanBand L := ⟨hν_unit, hν'_unit, fun k ↦ by
    rw [integral_id_eq_vecMean (hνν'.1.2 k), integral_id_eq_vecMean (hνν'.2.1.2 k)]
    exact (hM _ (lawVec_mem_probVecs (hνν'.1.2 k)) _ (lawVec_mem_probVecs (hνν'.2.1.2 k))).trans
      (hνν'.2.2 k).le⟩
  have hsub : ∃ b, (ν a)[id] < (ν b)[id] := by
    obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
    exact ⟨b, by rw [hb]; exact ha⟩
  set u : ℕ → ℝ≥0∞ := fun T ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
      ∂(gameMeasure ν' (constSize (N' T)) ν (TransferAlgorithm.bcucb e L) T)) /
    ENNReal.ofReal (Real.log T) with hu
  set v : ℕ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal
      (8 / (bestMean ν - (ν a)[id]) ^ 2 + 2 / Real.log T) with hv
  have huv : ∀ᶠ T : ℕ in atTop, u T ≤ v T := by
    filter_upwards [eventually_ge_atTop 3] with T hT
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have h1 := hupper.1 ν ν' hband (N' T) a hsub T hT
    simp only [hu, hv]
    rw [P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hlog]
    have : (8 / (bestMean ν - (ν a)[id]) ^ 2 + 2 / Real.log T) * Real.log T =
        8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2 := by
      field_simp [hlog.ne']
    linarith
  have hv_lim : Tendsto v atTop (𝓝 (ENNReal.ofReal (8 / (bestMean ν - (ν a)[id]) ^ 2))) := by
    have h2 : Tendsto (fun T : ℕ ↦ (2 : ℝ) / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd : Tendsto (fun T : ℕ ↦ 8 / (bestMean ν - (ν a)[id]) ^ 2 + 2 / Real.log T)
        atTop (𝓝 (8 / (bestMean ν - (ν a)[id]) ^ 2)) := by
      simpa using tendsto_const_nhds.add h2
    exact (ENNReal.continuous_ofReal.tendsto _).comp hadd
  have hli : liminf u atTop ≤ ENNReal.ofReal (8 / (bestMean ν - (ν a)[id]) ^ 2) :=
    (liminf_le_liminf huv).trans_eq hv_lim.liminf_eq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlo.trans hli)

end Incognita.TransferBandits.Relations
