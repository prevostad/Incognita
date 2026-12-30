/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.PerturbedArms
public import TauCeti.Probability.Process.Filtration.NullAugmentation
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # P017, `lem:fresh`: what has not been read of the arms is independent of the past

The proof of the frozen statement `Incognita.Statements.P017.fresh_arms` [INC-P017, Lemma
`lem:fresh`]. It uses another argument than the paper's exponential martingales with step functions
(for convenience: no stochastic integral is needed).

* The perturbed arms `Y^ε`, read at the clocks `τ_k(t) + ε t`, are independent Brownian motions
  restarted at every deterministic time (`exists_perturbed_arms`), and tend to the extended arms as
  `ε → 0` (`exists_tendsto_extendedArm`, with `ae_exists_eq_comp_clock`).
* A stopping time `θ` of the usual augmentation is approached from above by the times
  `θ_n = (⌊(n + 1) θ⌋ + 1) / (n + 1)`. On `{θ_n = s}` an event of `𝓕^Q_θ` is, up to a null set, an
  event of the raw `𝓕_s` (`exists_ae_eq_inter_lt`), so the perturbed arms restarted at `θ_n` have
  the law `Q(A) 𝕎^{⊗α}` on every `A ∈ 𝓕^Q_θ` (`map_restrict_grid_restart`).
* Then `n → ∞`, with `ε = 1 / (n + 1)` (`exists_restarted_extendedArm`).

## Main statements

* `Incognita.P017.fresh_arms` [INC-P017, Lemma `lem:fresh`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

open scoped ENNReal NNReal BoundedContinuousFunction

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- The paths restarted at the times `a_k` are a jointly continuous function of the times and the
paths (`Incognita.P001.measurable_restartPaths` is the measurability). -/
lemma continuous_restartPaths (α : Type*) :
    Continuous fun x : (α → ℝ≥0) × (α → C(ℝ≥0, ℝ)) ↦ fun k ↦ restartPath (x.1 k) (x.2 k) := by
  refine continuous_pi fun k ↦ ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun q : ((α → ℝ≥0) × (α → C(ℝ≥0, ℝ))) × ℝ≥0 ↦ q.1.2 k :=
    (continuous_apply k).comp continuous_fst.snd
  have h2 : Continuous fun q : ((α → ℝ≥0) × (α → C(ℝ≥0, ℝ))) × ℝ≥0 ↦ q.1.1 k :=
    (continuous_apply k).comp continuous_fst.fst
  exact (h1.eval (h2.add continuous_snd)).sub (h1.eval h2)

/-- **The events before a stopping time of the usual augmentation**: for a stopping time `θ` of the
usual augmentation of `𝓕`, an event `A` of its past and a time `s`, `A ∩ {θ < s}` is an event of the
raw σ-algebra `𝓕_s`, up to a null set. -/
lemma exists_ae_eq_inter_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {θ : Ω → WithTop ℝ≥0}
    (hθ : IsStoppingTime (ℱ.rightCont.nullAugment Q) θ) {A : Set Ω}
    (hA : MeasurableSet[hθ.measurableSpace] A) (s : ℝ≥0) :
    ∃ B, MeasurableSet[ℱ s] B ∧ (A ∩ {ω | θ ω < s} : Set Ω) =ᵐ[Q] B := by
  classical
  have h : ∀ n, ∃ B, MeasurableSet[ℱ s] B ∧
      ((if denseSeq ℝ≥0 n < s then A ∩ {ω | θ ω ≤ denseSeq ℝ≥0 n} else ∅ : Set Ω)) =ᵐ[Q] B := by
    intro n
    split_ifs with hn
    · obtain ⟨B, hB, hAB⟩ :=
        (Filtration.measurableSet_nullAugment_iff _ _ _ _).1 (hA.2 (denseSeq ℝ≥0 n))
      exact ⟨B, ℱ.rightCont_le_of_lt hn B hB, hAB⟩
    · exact ⟨∅, @MeasurableSet.empty _ (ℱ s), .rfl⟩
  choose B hB hAB using h
  refine ⟨⋃ n, B n, @MeasurableSet.iUnion _ _ (ℱ s) _ _ hB, ?_⟩
  have heq : A ∩ {ω | θ ω < s} =
      ⋃ n, (if denseSeq ℝ≥0 n < s then A ∩ {ω | θ ω ≤ denseSeq ℝ≥0 n} else ∅ : Set Ω) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hω, hlt⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← ht] at hlt
      obtain ⟨n, hn1, hn2⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.2 (WithTop.coe_lt_coe.1 hlt))
      refine ⟨n, ?_⟩
      rw [ite_eq_left hn2]
      exact ⟨hω, by rw [Set.mem_ofPred_eq, ← ht]; exact WithTop.coe_le_coe.2 hn1.le⟩
    · rintro ⟨n, hn⟩
      split_ifs at hn with h
      · exact ⟨hn.1, hn.2.trans_lt (WithTop.coe_lt_coe.2 h)⟩
      · exact absurd hn (Set.notMem_empty _)
  rw [heq]
  exact .countable_iUnion hAB

/-- The time `θ_n = (⌊(n + 1) t⌋ + 1) / (n + 1)` of the grid of mesh `1 / (n + 1)` after `t` is
`(j + 1) / (n + 1)` if `j / (n + 1) ≤ t < (j + 1) / (n + 1)`. -/
lemma grid_time_eq {n j : ℕ} {t : ℝ≥0} (h1 : (j : ℝ≥0) / (n + 1) ≤ t)
    (h2 : t < ((j + 1 : ℕ) : ℝ≥0) / (n + 1)) : ⌊t * (n + 1)⌋₊ = j := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  refine (Nat.floor_eq_iff zero_le).2 ⟨(div_le_iff₀ hn).1 h1, ?_⟩
  exact_mod_cast (lt_div_iff₀ hn).1 h2

/-- The times of the grid after `t` tend to `t`. -/
lemma tendsto_grid_time (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌊t * (n + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1)) atTop (𝓝 t) := by
  have hε : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun n ↦ ?_) fun n ↦ ?_
  · have hn : (0 : ℝ≥0) < n + 1 := by positivity
    rw [le_div_iff₀ hn]
    exact_mod_cast (Nat.lt_floor_add_one (t * ((n : ℝ≥0) + 1))).le
  · have hn : (0 : ℝ≥0) < n + 1 := by positivity
    rw [div_le_iff₀ hn, add_mul, one_div, inv_mul_cancel₀ hn.ne']
    push_cast
    exact add_le_add_left (Nat.floor_le zero_le) 1

section Restart

variable {α : Type*} [Fintype α]

/-- **The perturbed arms restarted at a time of a grid.** Let `W` be a random vector of paths that
is, on `{θ_n = s}`, a vector `W^s` whose law on every event `B ∈ 𝓕_s` is `Q(B) 𝕎`. Then its law on
every event `A` of the past of `θ` is `Q(A) 𝕎`. -/
lemma map_restrict_grid_restart {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Q : Measure (OmegaHalfLine α)} {θ : OmegaHalfLine α → WithTop ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q) θ)
    (hfin : ∀ᵐ ω ∂Q, θ ω ≠ ⊤) (n : ℕ)
    {W : ℝ≥0 → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → E}
    (hW : ∀ s B, MeasurableSet[halfLineFiltration α s] B →
      ((gameLaw Q).restrict (Prod.fst ⁻¹' B)).map (W s) = Q B • μ)
    (hWm : AEMeasurable (fun p ↦
      W (((⌊(θ p.1).untopD 0 * (n + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1)) p) (gameLaw Q))
    {A : Set (OmegaHalfLine α)} (hA : MeasurableSet[hθ.measurableSpace] A) :
    ((gameLaw Q).restrict (Prod.fst ⁻¹' A)).map
      (fun p ↦ W (((⌊(θ p.1).untopD 0 * (n + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1)) p) = Q A • μ := by
  have hfst : ∀ {s t : Set (OmegaHalfLine α)}, s =ᵐ[Q] t →
      (Prod.fst ⁻¹' s : Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) =ᵐ[gameLaw Q] Prod.fst ⁻¹' t :=
    fun h ↦ Measure.quasiMeasurePreserving_fst.preimage_ae_eq h
  -- the cells `{j / (n + 1) ≤ θ < (j + 1) / (n + 1)}`
  set E' : ℕ → Set (OmegaHalfLine α) := fun j ↦
    (A ∩ {ω | θ ω < (((j + 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0)}) \
      (Set.univ ∩ {ω | θ ω < ((j : ℝ≥0) / (n + 1) : ℝ≥0)}) with hE'
  have hcell : ∀ j, ∃ B, MeasurableSet[halfLineFiltration α (((j + 1 : ℕ) : ℝ≥0) / (n + 1))] B ∧
      E' j =ᵐ[Q] B := fun j ↦ by
    obtain ⟨B₁, hB₁, h₁⟩ := exists_ae_eq_inter_lt hθ hA (((j + 1 : ℕ) : ℝ≥0) / (n + 1))
    obtain ⟨B₂, hB₂, h₂⟩ := exists_ae_eq_inter_lt hθ (@MeasurableSet.univ _ hθ.measurableSpace)
      ((j : ℝ≥0) / (n + 1))
    refine ⟨B₁ \ B₂, hB₁.diff ((halfLineFiltration α).mono ?_ _ hB₂), h₁.diff h₂⟩
    gcongr
    exact j.le_succ
  choose B hB hEB using hcell
  have hBm : ∀ j, MeasurableSet (B j) := fun j ↦ (halfLineFiltration α).le _ _ (hB j)
  have hmem : ∀ j ω, ω ∈ E' j → ω ∈ A ∧ θ ω ≠ ⊤ ∧ ⌊(θ ω).untopD 0 * (n + 1)⌋₊ = j := by
    rintro j ω ⟨⟨hωA, h1⟩, h2⟩
    have hne : θ ω ≠ ⊤ := ne_top_of_lt h1
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    refine ⟨hωA, hne, ?_⟩
    simp only [Set.univ_inter, Set.mem_ofPred_eq, not_lt, ← ht] at h1 h2
    rw [← ht, WithTop.untopD_coe]
    exact grid_time_eq (WithTop.coe_le_coe.1 h2) (WithTop.coe_lt_coe.1 h1)
  have hdisj : Pairwise (Function.onFun Disjoint E') := fun i j hij ↦
    Set.disjoint_left.2 fun ω hi hj ↦ hij ((hmem i ω hi).2.2.symm.trans (hmem j ω hj).2.2)
  have hunion : A =ᵐ[Q] ⋃ j, E' j := by
    filter_upwards [hfin] with ω hω
    refine ⟨fun hωA ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
      have hn : (0 : ℝ≥0) < n + 1 := by positivity
      refine Set.mem_iUnion.2 ⟨⌊t * (n + 1)⌋₊, ⟨hωA, ?_⟩, ?_⟩
      · rw [Set.mem_ofPred_eq, ← ht, WithTop.coe_lt_coe, lt_div_iff₀ hn]
        exact_mod_cast Nat.lt_floor_add_one (t * ((n : ℝ≥0) + 1))
      · rw [Set.univ_inter, Set.mem_ofPred_eq, ← ht, WithTop.coe_lt_coe, not_lt, div_le_iff₀ hn]
        exact Nat.floor_le zero_le
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
      exact (hmem j ω hj).1
  have hE'm : ∀ j, NullMeasurableSet (E' j) Q := fun j ↦
    (hBm j).nullMeasurableSet.congr (hEB j).symm
  have hE'm' : ∀ j, NullMeasurableSet
      (Prod.fst ⁻¹' E' j : Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) (gameLaw Q) := fun j ↦
    (hE'm j).preimage Measure.quasiMeasurePreserving_fst
  -- the law on each cell
  have hlaw : ∀ j, ((gameLaw Q).restrict (Prod.fst ⁻¹' E' j)).map
      (fun p ↦ W (((⌊(θ p.1).untopD 0 * (n + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1)) p) =
        Q (E' j) • μ := fun j ↦ by
    rw [measure_congr (hEB j), ← hW _ _ (hB j), ← Measure.restrict_congr_set (hfst (hEB j))]
    refine Measure.map_congr ((ae_restrict_iff'₀ (hE'm' j)).2 (ae_of_all _ fun p hp ↦ ?_))
    beta_reduce
    rw [(hmem j p.1 hp).2.2]
  rw [Measure.restrict_congr_set (hfst hunion), Set.preimage_iUnion,
    Measure.restrict_iUnion_ae (fun i j hij ↦ ((hdisj hij).preimage _).aedisjoint) hE'm',
    Measure.map_sum]
  · simp_rw [hlaw]
    ext t ht
    rw [Measure.sum_apply _ ht]
    simp only [smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_mul_right, measure_congr hunion,
      measure_iUnion₀ (fun i j hij ↦ (hdisj hij).aedisjoint) hE'm]
  · rw [← Measure.restrict_iUnion_ae (fun i j hij ↦ ((hdisj hij).preimage _).aedisjoint) hE'm']
    exact hWm.restrict

/-- The independent Brownian motions of the extension of the probability space start at `0`. -/
lemma ae_snd_eval_zero (Q : Measure (OmegaHalfLine α)) :
    ∀ᵐ p ∂gameLaw Q, ∀ k, p.2 k 0 = 0 :=
  Measure.quasiMeasurePreserving_snd.ae (Filter.eventually_all.2 fun k ↦
    (measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
      TauCeti.ae_eval_zero_wienerMeasure)

variable [Nontrivial α] [DecidableEq α]

/-- **Every arm is a continuous function of its clock**, almost surely
(`ae_exists_eq_comp_clock`, for the perturbed arms with `ε_n = 1 / (n + 1)`). -/
lemma ae_exists_comp_clock {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q) :
    ∀ᵐ p ∂gameLaw Q, ∃ y : α → C(ℝ≥0, ℝ), ∀ k t, p.1.1 t k = y k (p.1.2 t k).toNNReal := by
  have := hQ.isProbabilityMeasure
  choose Y hYm hYe hYlaw using fun n : ℕ ↦
    exists_perturbed_arms hQ (ε := 1 / ((n : ℝ≥0) + 1)) (by positivity)
  have hmem : ∀ᵐ p ∂gameLaw Q, p.1.1 0 = 0 ∧ p.1.2 ∈ halfLineAllocations α :=
    Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem
  have hYW : ∀ n, (gameLaw Q).map (Y n) = Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := by
    intro n
    have h := hYlaw n 0 Set.univ (@MeasurableSet.univ _ (halfLineFiltration α 0))
    rw [Set.preimage_univ, Measure.restrict_univ, measure_univ, one_smul] at h
    rw [← h]
    refine Measure.map_congr ?_
    filter_upwards [ae_snd_eval_zero Q, hmem, hYe n] with p hp0 hp hpY
    funext k
    ext r
    have h0 := hpY k 0
    simp only [hp.1, hp.2.2.1, Pi.zero_apply, Real.toNNReal_zero, mul_zero, add_zero, hp0] at h0
    simp [restartPath, hp.2.2.1, h0]
  exact ae_exists_eq_comp_clock hQ tendsto_one_div_add_atTop_nhds_zero_nat hYm hYe hYW

/-- **The extended arms restarted at a stopping time** [INC-P017, Lemma `lem:fresh`], as a random
vector `Z` of continuous paths: on every event `A ∈ 𝓕^Q_θ` it has the law `Q(A) 𝕎^{⊗α}`. -/
lemma exists_restarted_extendedArm {Q : Measure (OmegaHalfLine α)} (hQ : IsHalfLinePolicy α Q)
    {θ : OmegaHalfLine α → WithTop ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q) θ)
    (hfin : ∀ᵐ ω ∂Q, θ ω ≠ ⊤) :
    ∃ Z : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ), AEMeasurable Z (gameLaw Q) ∧
      (∀ᵐ p ∂gameLaw Q, ∀ k r, Z p k r =
        extendedArm p k ((p.1.2 ((θ p.1).untopD 0) k).toNNReal + r) -
          extendedArm p k (p.1.2 ((θ p.1).untopD 0) k).toNNReal) ∧
      ∀ A, MeasurableSet[hθ.measurableSpace] A →
        ((gameLaw Q).restrict (Prod.fst ⁻¹' A)).map Z =
          Q A • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := by
  classical
  have := hQ.isProbabilityMeasure
  -- the perturbed arms, for `ε_n = 1 / (n + 1)`
  set ε : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1) with hεdef
  have hε : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Y hYm hYe hYlaw using fun n ↦ exists_perturbed_arms hQ (hε n)
  have hβ0 := ae_snd_eval_zero Q
  have hmem : ∀ᵐ p ∂gameLaw Q, p.1.1 0 = 0 ∧ p.1.2 ∈ halfLineAllocations α :=
    Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem
  have hfac := ae_exists_comp_clock hQ
  -- the extended arms as a random vector of continuous paths
  have hlim : ∀ᵐ p ∂gameLaw Q, ∃ z : α → C(ℝ≥0, ℝ), (∀ k r, z k r = extendedArm p k r) ∧
      Tendsto (fun n ↦ Y n p) atTop (𝓝 z) := by
    filter_upwards [hfac, hβ0, hmem, ae_all_iff.2 hYe] with p ⟨y, hy⟩ hp0 hp hpY
    choose z hz hz' using fun k ↦ exists_tendsto_extendedArm hp.2 (hp0 k) (hy k) hε hε0
      (Y := fun n ↦ Y n p k) fun n t ↦ hpY n k t
    exact ⟨z, hz, tendsto_pi_nhds.2 hz'⟩
  -- the times of the grids
  have hTm : AEMeasurable (fun ω ↦ (θ ω).untopD 0) Q := by
    refine NullMeasurable.aemeasurable (@measurable_of_Iic _ (NullMeasurableSpace _ Q) _ _ _ _ _ _ _
      _ fun x ↦ ?_)
    obtain ⟨B, hB, hθB⟩ := (Filtration.measurableSet_nullAugment_iff _ _ _ _).1 (hθ x)
    refine ((halfLineFiltration α).rightCont.le x B hB).nullMeasurableSet.congr
      (hθB.symm.trans ?_)
    filter_upwards [hfin] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    change θ ω ≤ x ↔ (θ ω).untopD 0 ≤ x
    rw [← ht, WithTop.untopD_coe, WithTop.coe_le_coe]
  set T : ℕ → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → ℝ≥0 := fun n p ↦
    ((⌊(θ p.1).untopD 0 * (n + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1) with hTdef
  have hTnm : ∀ n, AEMeasurable (T n) (gameLaw Q) := fun n ↦ by
    have h : Measurable fun t : ℝ≥0 ↦ ((⌊t * ((n : ℝ≥0) + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (n + 1) :=
      ((measurable_of_countable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ≥0)).comp
        (measurable_id.mul_const ((n : ℝ≥0) + 1)).nat_floor).div_const _
    exact h.comp_aemeasurable (hTm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  set W : ℕ → ℝ≥0 → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) := fun n s p k ↦
    restartPath ((p.1.2 s k).toNNReal + ε n * s) (Y n p k) with hW
  have hWm : ∀ n, AEMeasurable (fun p ↦ W n (T n p) p) (gameLaw Q) := fun n ↦ by
    refine Incognita.P001.measurable_restartPaths.comp_aemeasurable ((AEMeasurable.of_eval fun k ↦
      (AEMeasurable.real_toNNReal ?_).add ((hTnm n).const_mul _)).prodMk (hYm n).aemeasurable)
    exact ((measurable_pi_apply k).comp (continuous_eval
      (F := C(ℝ≥0, α → ℝ))).measurable).comp_aemeasurable
        (measurable_fst.snd.aemeasurable.prodMk (hTnm n))
  have hWlaw : ∀ n A, MeasurableSet[hθ.measurableSpace] A →
      ((gameLaw Q).restrict (Prod.fst ⁻¹' A)).map (fun p ↦ W n (T n p) p) =
        Q A • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := fun n A hA ↦
    map_restrict_grid_restart hθ hfin n (hYlaw n) (hWm n) hA
  -- the limit
  choose! z hz hz' using fun p (h : ∃ z : α → C(ℝ≥0, ℝ), (∀ k r, z k r = extendedArm p k r) ∧
    Tendsto (fun n ↦ Y n p) atTop (𝓝 z)) ↦ h
  set Z : OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ) := fun p k ↦
    restartPath (p.1.2 ((θ p.1).untopD 0) k).toNNReal (z p k) with hZ
  have hWZ : ∀ᵐ p ∂gameLaw Q, Tendsto (fun n ↦ W n (T n p) p) atTop (𝓝 (Z p)) := by
    filter_upwards [hlim] with p hp
    refine ((continuous_restartPaths α).tendsto (_, z p)).comp
      ((tendsto_pi_nhds.2 fun k ↦ ?_).prodMk_nhds (hz' p hp))
    have hT := tendsto_grid_time ((θ p.1).untopD 0)
    have h1 : Continuous fun t ↦ (p.1.2 t k).toNNReal := by fun_prop
    have h2 := ((h1.tendsto _).comp hT).add (hε0.mul hT)
    rw [zero_mul, add_zero] at h2
    exact h2
  have hZm : AEMeasurable Z (gameLaw Q) := aemeasurable_of_tendsto_metrizable_ae atTop hWm hWZ
  refine ⟨Z, hZm, hlim.mono fun p hp k r ↦ by
    rw [← hz p hp, ← hz p hp]; rfl, fun A hA ↦ ?_⟩
  have : IsFiniteMeasure (Q A • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hfm : ∀ ν : Measure (α → C(ℝ≥0, ℝ)), AEStronglyMeasurable f ν := fun ν ↦
    f.continuous.measurable.aestronglyMeasurable
  rw [integral_map hZm.restrict (hfm _)]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (F := fun n p ↦ f (W n (T n p) p)) (fun n ↦ ?_) (integrable_const _)
    (fun n ↦ ae_of_all _ fun p ↦ f.norm_coe_le_norm _)
    (ae_restrict_of_ae (hWZ.mono fun p hp ↦ (f.continuous.tendsto _).comp hp))) ?_
  · exact (f.continuous.measurable.comp_aemeasurable (hWm n).restrict).aestronglyMeasurable
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    rw [← hWlaw n A hA, integral_map (hWm n).restrict (hfm _)]

end Restart

/-- [INC-P017, Lemma `lem:fresh`] Let `Q ∈ 𝒲_∞` and let `θ` be an almost surely finite stopping time
of the usual augmentation `(𝓕^Q_t)` of `(𝓕_t)` under `Q`. Conditionally on `𝓕^Q_θ`, the processes
`Ŷ_k(r) = Y_k(τ_k(θ) + r) - Y_k(τ_k(θ))`, `r ≥ 0`, `k ∈ [K]`, are independent standard Brownian
motions. Here `Y_k` are the extended arms of Definition `def:extended`. -/
theorem fresh_arms
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q)
    {θ : Incognita.StochasticBandits.LimitGame.OmegaHalfLine α → WithTop NNReal}
    (hθ : MeasureTheory.IsStoppingTime
      ((Incognita.StochasticBandits.LimitGame.halfLineFiltration α).rightCont.nullAugment Q) θ)
    (hfin : ∀ᵐ ω ∂Q, θ ω ≠ ⊤)
    (Yhat : α → NNReal →
      Incognita.StochasticBandits.LimitGame.OmegaHalfLine α × (α → C(NNReal, ℝ)) → ℝ)
    (hY : ∀ k r p, Yhat k r p =
      Incognita.StochasticBandits.LimitGame.extendedArm p k
          ((p.1.2 ((θ p.1).untopD 0) k).toNNReal + r) -
        Incognita.StochasticBandits.LimitGame.extendedArm p k
          (p.1.2 ((θ p.1).untopD 0) k).toNNReal) :
    ProbabilityTheory.Indep (MeasurableSpace.comap Prod.fst hθ.measurableSpace)
        (MeasurableSpace.comap (fun p k r ↦ Yhat k r p) inferInstance)
        (Incognita.StochasticBandits.LimitGame.gameLaw Q) ∧
      ProbabilityTheory.iIndepFun (fun k p r ↦ Yhat k r p)
        (Incognita.StochasticBandits.LimitGame.gameLaw Q) ∧
      ∀ k, ProbabilityTheory.IsBrownianReal (Yhat k)
        (Incognita.StochasticBandits.LimitGame.gameLaw Q) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨Z₀, hZ₀, hZ₀e, hlaw₀⟩ := exists_restarted_extendedArm hQ hθ hfin
  -- a measurable version of the vector of paths
  set Z := hZ₀.mk Z₀ with hZdef
  have hZm : Measurable Z := hZ₀.measurable_mk
  have hlaw : ∀ A, MeasurableSet[hθ.measurableSpace] A →
      ((gameLaw Q).restrict (Prod.fst ⁻¹' A)).map Z =
        Q A • Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := fun A hA ↦ by
    rw [← hlaw₀ A hA]
    exact Measure.map_congr (ae_restrict_of_ae hZ₀.ae_eq_mk.symm)
  have hZe : ∀ᵐ p ∂gameLaw Q, ∀ k r, Z p k r = Yhat k r p := by
    filter_upwards [hZ₀e, hZ₀.ae_eq_mk] with p hp hp' k r
    rw [hY, ← hp, hp']
  have hW : (gameLaw Q).map Z = Measure.pi fun _ : α ↦ TauCeti.wienerMeasure := by
    have h := hlaw _ (@MeasurableSet.univ _ hθ.measurableSpace)
    rwa [Set.preimage_univ, Measure.restrict_univ, measure_univ, one_smul] at h
  obtain ⟨h1, h2⟩ := Incognita.P001.brownian_of_map_eq_pi hZm hW
  refine ⟨?_, h2.congr fun k ↦ ?_, fun k ↦ ⟨(h1 k).congr fun r ↦ ?_, ?_⟩⟩
  · refine (Indep_iff _ _ _).2 ?_
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    have hc : Measurable fun (y : α → C(ℝ≥0, ℝ)) k (r : ℝ≥0) ↦ y k r :=
      Measurable.of_eval fun k ↦ Measurable.of_eval fun r ↦
        (ContinuousMap.measurable_eval r).comp (measurable_pi_apply k)
    have hae : ((fun p k r ↦ Yhat k r p) ⁻¹' B : Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ))))
        =ᵐ[gameLaw Q] Z ⁻¹' ((fun (y : α → C(ℝ≥0, ℝ)) k (r : ℝ≥0) ↦ y k r) ⁻¹' B) := by
      filter_upwards [hZe] with p hp
      have : (fun k r ↦ Yhat k r p) = fun k (r : ℝ≥0) ↦ Z p k r := by
        funext k r
        exact (hp k r).symm
      exact iff_of_eq (congrArg (· ∈ B) this)
    obtain ⟨A', hA', hAA'⟩ : NullMeasurableSet A Q := by
      have := hθ.measurableSpace_le A hA
      obtain ⟨A', hA', h⟩ := this
      exact hA'.nullMeasurableSet.congr h.symm
    have hPA : gameLaw Q (Prod.fst ⁻¹' A) = Q A := by
      have h : (Prod.fst ⁻¹' A : Set (OmegaHalfLine α × (α → C(ℝ≥0, ℝ)))) =ᵐ[gameLaw Q]
        Prod.fst ⁻¹' A' := Measure.quasiMeasurePreserving_fst.preimage_ae_eq hAA'
      rw [measure_congr h, measure_congr hAA']
      exact (measurePreserving_fst (μ := Q)
        (ν := Measure.pi fun _ : α ↦ TauCeti.wienerMeasure)).measure_preimage hA'.nullMeasurableSet
    rw [measure_congr hae, measure_congr (EventuallyEqSet.inter .rfl hae), Set.inter_comm,
      ← Measure.restrict_apply (hZm (hc hB)), ← Measure.map_apply hZm (hc hB), hlaw A hA,
      ← Measure.map_apply hZm (hc hB), hW, hPA, smul_apply, smul_eq_mul]
  · filter_upwards [hZe] with p hp
    funext r
    exact hp k r
  · filter_upwards [hZe] with p hp using hp k r
  · filter_upwards [hZe] with p hp
    simp_rw [← hp]
    exact (Z p k).continuous

end Incognita.P017
