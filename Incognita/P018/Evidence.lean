/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.LaplaceExp
public import Incognita.P018.LaplaceLower
public import Incognita.P018.ModelContinuity
public import Incognita.TransferBandits.EvidenceSchedule
public import Incognita.TransferBandits.StructuredGame
import Incognita.TransferBandits.PlanTestCommitMeasurable
import LMLExplore.Data.EReal.BigOperators
import Mathlib.Probability.Independence.InfinitePi

/-! # P018, `lem:evid` and `lem:source`: the evidence on the good event, and that of the sources

## Main statements

* `evidence_ge`: [INC-P018, lem:evid].
* `source_prior_evidence`, `source_evidence_ge`: [INC-P018, lem:source]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open TauCeti.Probability (empiricalFiniteMeasure)

open scoped ENNReal Topology

namespace Incognita.P018

section Schedule

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α]
  {M : StructuredModel Θ α ι} {S : Schedule α}

lemma one_le_log_of_start_le (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) :
    1 ≤ Real.log T := by
  have hT1 : (16 : ℝ) ≤ T := le_trans (by exact_mod_cast hS.sixteen_le_start) hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- [INC-P018, proof of Lemma `lem:evid`] For a slow schedule, `η_T m_T ≤ 2 log T / w_T²`. -/
lemma inv_width_mul_maxPulls_le (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) :
    (S.width T ^ 3)⁻¹ * S.maxPulls T ≤ 2 * Real.log T / S.width T ^ 2 := by
  have hw : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT)
  calc (S.width T ^ 3)⁻¹ * S.maxPulls T ≤ (S.width T ^ 3)⁻¹ * (2 * S.width T * Real.log T) := by
        gcongr; exact hS.maxPulls_le T hT
    _ = 2 * Real.log T / S.width T ^ 2 := by field_simp

/-- [INC-P018, proof of Lemma `lem:source`, Step 2] For a slow schedule,
`n_0 ≤ 2 √(log T) ≤ 2 log T / w_T²`. -/
lemma initialPulls_le_div (hS : M.IsSlowSchedule S) {T : ℝ} (hT : S.start ≤ T) :
    (initialPulls T : ℝ) ≤ 2 * Real.log T / S.width T ^ 2 := by
  have hw : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT)
  have hL := one_le_log_of_start_le hS hT
  have h1 : S.width T ^ 2 ≤ √(Real.log T) := by
    calc S.width T ^ 2 ≤ (Real.log T ^ (1 / 8 : ℝ)) ^ 2 := by
          gcongr; exact hS.width_le_rpow T hT
      _ = Real.log T ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul_natCast (by linarith)]; norm_num
      _ ≤ √(Real.log T) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h2 : 1 ≤ √(Real.log T) := Real.one_le_sqrt.2 hL
  have h3 : (initialPulls T : ℝ) ≤ √(Real.log T) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h4 := Real.mul_self_sqrt (zero_le_one.trans hL)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Schedule

/-- [INC-P018, proof of Lemma `lem:evid`] The evidence of `n ≤ m` observations whose cells have
frequencies `p̂`, when `KL(p̂, P^{(h)}) ≥ κ - η`. -/
lemma sub_le_laplaceEvidence {h n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (y : ℕ → ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] {κ : ℝ≥0∞} {η : ℝ} (hη : 0 ≤ η)
    (hκ : κ ≤ klDiv (empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
      Measure (Fin (2 ^ h))) (cellLaw P h) + ENNReal.ofReal η) :
    ((n * κ : ℝ≥0∞) : EReal) - ((η * m + 2 ^ h * Real.log (m + 1) : ℝ) : EReal) ≤
      laplaceEvidence h n y P := by
  refine le_trans ?_ (le_laplaceEvidence hn y P)
  set K := klDiv (empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
    Measure (Fin (2 ^ h))) (cellLaw P h)
  have h1 : (n * κ : ℝ≥0∞) ≤ n * K + ENNReal.ofReal (η * m) := by
    calc (n * κ : ℝ≥0∞) ≤ n * (K + ENNReal.ofReal η) := by gcongr
      _ = n * K + ENNReal.ofReal (η * n) := by
        rw [mul_add, mul_comm η, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ n * K + ENNReal.ofReal (η * m) := by gcongr
  have h2 : ((n * κ : ℝ≥0∞) : EReal) ≤ ((n * K : ℝ≥0∞) : EReal) + ((η * m : ℝ) : EReal) := by
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 h1).trans_eq ?_
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  have h3 : (2 : ℝ) ^ h * Real.log (n + 1) ≤ 2 ^ h * Real.log (m + 1) := by gcongr
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine h2.trans ?_
  generalize ((n * K : ℝ≥0∞) : EReal) = a
  induction a with
  | bot => simp
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe]
  | coe a =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- [INC-P018, Lemma `lem:evid`] Let the schedule be slow, `θ ∈ Θ` and `T ≥ T_0`. On `Ω_T`, for
all `k ∈ [K]`, `ϑ ∈ Θ` and `n_0 ≤ n ≤ m_T`,
`ℓ_{k,n}(ϑ) ≥ n κ_k(θ, ϑ) - η_T m_T - M_T log (m_T + 1)`, and the sum of the last two terms is at
most `3 log T / w_T²`. The same holds for `ℓ'_{j,n}(ϑ)` and `κ'_j(θ, ϑ)`, `j ∈ 𝒥`. Of the slow
schedule, only `T_0 ≥ 16`, (S2), (S3) and (S5) are used. -/
@[nolint unusedArguments]
theorem evidence_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (_hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (θ : Θ) {T : ℝ} (hT : S.start ≤ T) :
    (S.width T ^ 3)⁻¹ * S.maxPulls T + 2 ^ S.level T * Real.log (S.maxPulls T + 1) ≤
        3 * Real.log T / S.width T ^ 2 ∧
      (∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ∀ (k : α) (ϑ : Θ), ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
          ((n * M.targetKL k θ ϑ : ℝ≥0∞) : EReal) - (((S.width T ^ 3)⁻¹ * S.maxPulls T +
              2 ^ S.level T * Real.log (S.maxPulls T + 1) : ℝ) : EReal) ≤
            laplaceEvidence (S.level T) n (X k) (M.target ϑ k)) ∧
      ∀ X' ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T),
        ∀ (j : ι) (ϑ : Θ), ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
          ((n * M.sourceKL j θ ϑ : ℝ≥0∞) : EReal) - (((S.width T ^ 3)⁻¹ * S.maxPulls T +
              2 ^ S.level T * Real.log (S.maxPulls T + 1) : ℝ) : EReal) ≤
            laplaceEvidence (S.level T) n (X' j) (M.source ϑ j) := by
  have hw : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT)
  have hn0 : 1 ≤ initialPulls T := Nat.one_le_ceil_iff.2
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_log_of_start_le hS hT)))
  have hq := hS.isCellPrecision T hT
  have hp : ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T), Nonempty (Fin n) := fun n hn ↦
    ⟨⟨0, hn0.trans hn.1⟩⟩
  refine ⟨?_, fun X hX k ϑ n hn ↦ ?_, fun X hX j ϑ n hn ↦ ?_⟩
  · refine (add_le_add (inv_width_mul_maxPulls_le hS hT) (hS.cells_mul_log_le T hT)).trans_eq ?_
    ring
  · have := hp n hn
    refine sub_le_laplaceEvidence (hn0.trans hn.1) hn.2 _ _ (by positivity)
      (hq.targetKL_le_klDiv k θ ϑ _ inferInstance ?_)
    simp_rw [measureReal_empiricalFiniteMeasure_dyadicCell]
    exact hX n hn k
  · have := hp n hn
    refine sub_le_laplaceEvidence (hn0.trans hn.1) hn.2 _ _ (by positivity)
      (hq.sourceKL_le_klDiv j θ ϑ _ inferInstance ?_)
    simp_rw [measureReal_empiricalFiniteMeasure_dyadicCell]
    exact hX n hn j

/-! ### The evidence of the source data -/

/-- The evidence of the source data is that of the source stacks at the sizes. -/
lemma sourceEvidence_sourceData {Θ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] (M : StructuredModel Θ α ι) (h m : ℕ) (N : SourceSpace ι → ι → ℕ)
    (ω : SourceSpace ι) (ϑ : Θ) : M.sourceEvidence h m (sourceData N ω) ϑ =
      ∑ j, laplaceEvidence h (min (N ω j) m) (ω.2 j) (M.source ϑ j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sourceCount_sourceData]
  refine laplaceEvidence_congr _ (fun i hi ↦ ?_)
  simp [sourceData, hi.trans_le (min_le_left _ _)]

/-- [INC-P018, proof of Lemma `lem:source`, Step 1] (G3): the evidence of the source data reads
them through a variable with finitely many values, the sizes `N'_j ∧ m` and the cells of the first
`m` samples of each source. -/
lemma exists_countable_sourceEvidence {Θ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] (M : StructuredModel Θ α ι) (h m : ℕ) :
    ∃ (f : Source ι → ℕ) (g : ℕ → Θ → EReal), Measurable f ∧
      ∀ s, M.sourceEvidence h m s = g (f s) := by
  classical
  let F : Source ι → (ι → Fin (m + 1)) × (ι → Fin m → Fin (2 ^ h)) := fun s ↦
    (fun j ↦ ⟨min (sourceCount j s) m, by omega⟩, fun j i ↦ dyadicCell h (s.2 j i))
  obtain ⟨e, he⟩ := exists_injective_nat ((ι → Fin (m + 1)) × (ι → Fin m → Fin (2 ^ h)))
  have hF : Measurable F := by
    refine .prodMk (.of_eval fun j ↦ ?_) (.of_eval fun j ↦ .of_eval fun i ↦
      (measurable_dyadicCell h).comp (by fun_prop))
    exact (measurable_from_nat (f := fun n ↦ (⟨min n m, by omega⟩ : Fin (m + 1)))).comp
      ((measurable_pi_apply j).comp measurable_fst)
  have hfac : Function.FactorsThrough (M.sourceEvidence h m) fun s ↦ e (F s) := fun s s' hs ↦ by
    have hs' := he hs
    funext ϑ
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : min (sourceCount j s) m = min (sourceCount j s') m :=
      congrArg Fin.val (congrFun (congrArg Prod.fst hs') j)
    rw [h1]
    exact laplaceEvidence_congr _ (fun i hi ↦ congrFun (congrFun (congrArg Prod.snd hs') j)
      ⟨i, hi.trans_le (min_le_right _ _)⟩)
  exact ⟨fun s ↦ e (F s), Function.extend (fun s ↦ e (F s)) (M.sourceEvidence h m) 0,
    (measurable_of_countable e).comp hF, fun s ↦ (hfac.extend_apply 0 s).symm⟩

/-- The evidence of the source data against a parameter is measurable. -/
@[fun_prop]
lemma measurable_sourceEvidence {Θ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] (M : StructuredModel Θ α ι) (h m : ℕ) (ϑ : Θ) :
    Measurable fun s ↦ M.sourceEvidence h m s ϑ := by
  obtain ⟨f, g, hf, hg⟩ := exists_countable_sourceEvidence M h m
  simp_rw [hg]
  exact (measurable_from_nat (f := fun n ↦ g n ϑ)).comp hf

/-- [INC-P018, proof of Lemma `lem:source`, Step 1] (G1): **the exponential of the evidence of the
source data** against the true parameter has a mean of at most `1`, for every level `h ≥ 1` of the
cells and every bound `m` of the numbers of samples. -/
lemma lintegral_exp_sourceEvidence_le {Θ α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] (M : StructuredModel Θ α ι)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) {h : ℕ} (hh : 1 ≤ h) (m T : ℕ)
    (ϑ : Θ) : ∫⁻ s, EReal.exp (M.sourceEvidence h m s ϑ) ∂(M.sourcePrior ρ T ϑ) ≤ 1 := by
  rw [StructuredModel.sourcePrior, sourceLaw,
    lintegral_map (measurable_sourceEvidence M h m ϑ).ereal_exp
      (measurable_sourceData (hρ T).measurable)]
  have hsnd : MeasurePreserving (Prod.snd : SourceSpace ι → ι → ℕ → ℝ)
      (sourceMeasure (M.source ϑ))
      (Measure.infinitePi fun j ↦ Measure.infinitePi fun _ : ℕ ↦ M.source ϑ j) :=
    measurePreserving_snd
  have hlaw : ∀ j i, HasLaw (fun ω : SourceSpace ι ↦ ω.2 j i) (M.source ϑ j)
      (sourceMeasure (M.source ϑ)) := fun j i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ M.source ϑ j) i).comp
      ((measurePreserving_eval_infinitePi (fun j ↦ Measure.infinitePi fun _ : ℕ ↦
        M.source ϑ j) j).comp hsnd)).hasLaw
  have hind : iIndepFun (fun (p : ι × ℕ) (ω : SourceSpace ι) ↦ ω.2 p.1 p.2)
      (sourceMeasure (M.source ϑ)) := by
    have h0 := iIndepFun_uncurry_infinitePi' (X := fun (_ : ι) (_ : ℕ) (x : ℝ) ↦ x)
      (fun j _ ↦ M.source ϑ j) fun _ _ ↦ measurable_id
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)] at h0 ⊢
    simp_rw [fun p : ι × ℕ ↦ (hlaw p.1 p.2).map_eq]
    rw [← hsnd.map_eq, Measure.map_map (by fun_prop) measurable_snd] at h0
    refine h0.trans (congrArg _ (funext fun p ↦ ?_))
    rw [Measure.map_map (by fun_prop) measurable_snd]
    exact (hlaw p.1 p.2).map_eq
  refine le_trans (le_of_eq ?_) (laplace_exp (μ := sourceMeasure (M.source ϑ))
    hh (P := fun j ↦ M.source ϑ j)
    (fun j ↦ ⟨inferInstance, (M.source_mem ϑ).2 j⟩) (ζ := fun j i ω ↦ ω.2 j i)
    (fun j i ↦ by fun_prop) hlaw (ϖ := Prod.fst) measurable_fst hind ?_ (E := Set.univ)
    (τ := ρ T) (fun n ↦ ?_) m)
  · rw [Measure.restrict_univ]
    exact lintegral_congr fun ω ↦ by rw [sourceEvidence_sourceData]
  · exact (indepFun_prod measurable_id measurable_id).comp measurable_id
      (ψ := fun (z : ι → ℕ → ℝ) (p : ι × ℕ) ↦ z p.1 p.2) (by fun_prop)
  · rw [Set.univ_inter]
    exact (hρ T).measurableSet_eq n

/-- [INC-P018, Lemma `lem:source`, first claim] Let the sizes be size rules and `T ≥ T_0`. For
every schedule, the evidence of the source data is a prior evidence. -/
@[nolint unusedArguments]
theorem source_prior_evidence {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (_hM : M.HasContinuousDivergences) {ρ : ℕ → SourceSpace ι → ι → ℕ}
    (hρ : IsSourceStrategy ρ) (S : Schedule α) {T : ℕ} (hT : S.start ≤ T) :
    IsPriorEvidence (M.sourcePrior ρ T) (M.sourceEvidence (S.level T) (S.maxPulls T)) := by
  obtain ⟨f, g, hf, hg⟩ := exists_countable_sourceEvidence M (S.level T) (S.maxPulls T)
  refine ⟨measurable_sourceEvidence M _ _, fun ϑ ↦ ?_, fun s ↦ ?_, .inr ⟨f, g, hf, hg⟩⟩
  · exact lintegral_exp_sourceEvidence_le M hρ (S.one_le_level T (by exact_mod_cast hT)) _ T ϑ
  · refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot
      (∑ _j : ι, -(2 ^ S.level T * Real.log (S.maxPulls T + 1)))) (le_iInf fun ϑ ↦ ?_)
    rw [EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ neg_le_laplaceEvidence (min_le_right _ _) _ _

/-- [INC-P018, proof of Lemma `lem:source`, Step 2] The bound for one source, at the size `N`. -/
lemma sub_le_laplaceEvidence_source {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (θ : Θ) {T : ℝ} (hT : S.start ≤ T) {X : ι → ℕ → ℝ}
    (hX : X ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T))
    (N : ℕ) (j : ι) (ϑ : Θ) :
    ((min (N / Real.log T) (S.width T) * (M.sourceKL j θ ϑ).toReal * Real.log T -
      (3 + 2 * M.divergenceBound.toReal) / S.width T ^ 2 * Real.log T : ℝ) : EReal) ≤
        laplaceEvidence (S.level T) (min N (S.maxPulls T)) (X j) (M.source ϑ j) := by
  have hw : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT)
  have hL : 0 < Real.log T := zero_lt_one.trans_le (one_le_log_of_start_le hS hT)
  obtain ⟨h3, -, hsrc⟩ := evidence_ge hK hM hS θ hT
  have hbound := (model_continuous hK hM).2.2.2.2.2.2
  set n := min N (S.maxPulls T) with hn
  set k := (M.sourceKL j θ ϑ).toReal with hk
  set B := M.divergenceBound.toReal with hB
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hkB : k ≤ B := ENNReal.toReal_mono hbound (le_add_left (le_sup_of_le_right
    (le_iSup_of_le j (le_iSup₂_of_le θ ϑ le_rfl))))
  -- `(c_j ∧ w) log T ≤ n`, because `m_T ≥ w log T`
  have hnle : min (N / Real.log T) (S.width T) * Real.log T ≤ n := by
    rw [min_mul_of_nonneg _ _ hL.le, div_mul_cancel₀ _ hL.ne', hn, Nat.cast_min, hS.maxPulls_eq hT]
    exact min_le_min_left _ (Nat.le_ceil _)
  have h1 : min (N / Real.log T) (S.width T) * k * Real.log T ≤ n * k := by
    rw [mul_right_comm]; gcongr
  have h2 : (3 + 2 * B) / S.width T ^ 2 * Real.log T =
      3 * Real.log T / S.width T ^ 2 + 2 * Real.log T / S.width T ^ 2 * B := by ring
  have h4 : 0 ≤ 2 * Real.log T / S.width T ^ 2 := by positivity
  rcases le_or_gt (initialPulls T) n with h0 | h0
  · refine le_trans ?_ (hsrc X hX j ϑ n ⟨h0, min_le_right _ _⟩)
    rw [← ENNReal.ofReal_toReal (hM.sourceKL_ne_top j θ ϑ), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), EReal.coe_ennreal_ofReal, ← hk,
      max_eq_left (by positivity), ← EReal.coe_sub, EReal.coe_le_coe_iff, h2]
    nlinarith [mul_nonneg h4 (hk0.trans hkB)]
  · refine le_trans ?_ (neg_le_laplaceEvidence (min_le_right N (S.maxPulls T)) _ _)
    rw [EReal.coe_le_coe_iff, h2]
    have h5 := hS.cells_mul_log_le T hT
    have h6 : (n : ℝ) * k ≤ 2 * Real.log T / S.width T ^ 2 * B := by
      have : (n : ℝ) ≤ initialPulls T := by exact_mod_cast h0.le
      exact mul_le_mul (this.trans (initialPulls_le_div hS hT)) hkB hk0 h4
    have h7 : Real.log T / S.width T ^ 2 ≤ 3 * Real.log T / S.width T ^ 2 := by
      gcongr; linarith
    linarith

/-- [INC-P018, Lemma `lem:source`, second claim] Let the schedule be slow and `θ ∈ Θ`. For
`T ≥ T_0`, on `Ω_T`, for every `ϑ ∈ Θ`, `𝔾_T(ϑ) ≥ (∑_j (c_{T,j} ∧ w_T) κ'_j(θ, ϑ) - s_T) log T`,
where `s_T = |𝒥| (3 + 2 κ̄) / w_T²` tends to `0`. This bound holds for arbitrary sizes. -/
theorem source_evidence_ge {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (θ : Θ) {s : ℕ → ℝ} (hs : ∀ T : ℕ, s T =
      Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) / S.width T ^ 2) :
    Tendsto s atTop (𝓝 0) ∧
      ∀ T : ℕ, S.start ≤ T → ∀ (N : SourceSpace ι → ι → ℕ) (ω : SourceSpace ι),
        ω.2 ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) →
        ∀ ϑ, (((∑ j, min (sizeRatio T (sourceData N ω) j) (ENNReal.ofReal (S.width T)) *
              M.sourceKL j θ ϑ) * ENNReal.ofReal (Real.log T) : ℝ≥0∞) : EReal) -
            ((s T * Real.log T : ℝ) : EReal) ≤
          M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData N ω) ϑ := by
  refine ⟨?_, fun T hT N ω hω ϑ ↦ ?_⟩
  · rw [funext hs]
    exact Tendsto.const_div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (hS.tendsto_width.comp tendsto_natCast_atTop_atTop)) _
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hw : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT')
  have hL : 0 < Real.log T := zero_lt_one.trans_le (one_le_log_of_start_le hS hT')
  have hsum : (∑ j, min (sizeRatio T (sourceData N ω) j) (ENNReal.ofReal (S.width T)) *
      M.sourceKL j θ ϑ) * ENNReal.ofReal (Real.log T) = ENNReal.ofReal
        (∑ j, min (N ω j / Real.log T) (S.width T) * (M.sourceKL j θ ϑ).toReal * Real.log T) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (hM.sourceKL_ne_top j θ ϑ), ENNReal.ofReal_min, sizeRatio,
      sourceCount_sourceData]
  rw [hsum, EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ ↦ by positivity),
    ← EReal.coe_sub, sourceEvidence_sourceData]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ ↦
    sub_le_laplaceEvidence_source hK hM hS θ hT' hω (N ω j) j ϑ)
  rw [← EReal.coe_finsetSum, Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  congr 2
  ring

end Incognita.P018
