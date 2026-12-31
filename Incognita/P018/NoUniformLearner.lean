/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.GenericLower
public import Incognita.P018.SlowSchedule
public import Incognita.P018.ValueAlmost
public import Incognita.P018.ValuePointwise
public import Incognita.TransferBandits.StructuredExamples
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.Baire.BaireMeasurable

/-! # P018, `prop:frontier`: no learner attains the value everywhere

The parameters are the points `(b, s, t)` of `[0, 1]^3` with `b ∈ {0, 1}`, and with `t = 0` or
`(b, s, t) = (1, q_i, t_i)` for some `i`. The numbers `q_i` are rational, and every `s` is a cluster
point of `q`; the numbers `t_i > 0` decrease to `0` (`1 / i` in the paper). The arm `true` (`1` in
the paper) has the mean `1/2 + s/10`. The arm `false` has the mean `3/10` if `b = 0` (the paper's
`θ_s`), and `1/2 + s/10 + t/10` if `b = 1` (the paper's `τ_s` and `ϑ_i`).

## Main statements

* `ofReal_gap_div_le_programme`, `programme_le_ofReal_gap_div`: the programme with two arms.
* `closedValue_le_valueEnvelope_of_tendsto`: Step 4 of the proof, for any model with two arms.
* `exists_frontier_model`: Steps 1 and 2, the model and its values.
* `no_uniform_learner` [INC-P018, prop:frontier]. -/

@[expose] public section

open MeasureTheory InformationTheory Bandits Filter Topology Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P018

section TwoArms

variable {Θ : Type*} {M : StructuredModel Θ Bool Empty} {θ : Θ}

/-- With two arms and no source, the information is that of the arm `false`. -/
lemma information_eq_of_bestArm_eq_true (hθ : bestArm (M.target θ) = true) (x : Bool → ℝ≥0)
    (c : Empty → ℝ≥0∞) (ϑ : Θ) :
    M.information θ x c ϑ = x false * M.targetKL false θ ϑ := by
  have h (inst : DecidableEq Bool) : @Finset.erase Bool inst Finset.univ true = {false} := by
    obtain rfl : inst = instDecidableEqBool := Subsingleton.elim _ _
    decide
  rw [StructuredModel.information, hθ, h, Finset.sum_singleton, Finset.univ_eq_empty (α := Empty),
    Finset.sum_empty, add_zero]

/-- One alternative `ϑ` bounds from below the programme with two arms and no source. -/
lemma ofReal_gap_div_le_programme (hθ : bestArm (M.target θ) = true) {D : Set Θ} {ϑ : Θ}
    (hϑ : ϑ ∈ D) (c : Empty → ℝ≥0∞) :
    ENNReal.ofReal (gap (M.target θ) false) / M.targetKL false θ ϑ ≤ M.programme θ D c := by
  refine le_iInf₂ fun x hx ↦ ENNReal.div_le_of_le_mul ?_
  have h1 : 1 ≤ x false * M.targetKL false θ ϑ :=
    information_eq_of_bestArm_eq_true hθ x c ϑ ▸ hx ϑ hϑ
  calc ENNReal.ofReal (gap (M.target θ) false)
      ≤ ENNReal.ofReal (gap (M.target θ) false) * (x false * M.targetKL false θ ϑ) :=
        le_mul_of_one_le_right zero_le h1
    _ = x false * ENNReal.ofReal (gap (M.target θ) false) * M.targetKL false θ ϑ := by ring
    _ ≤ _ := by
        rw [ofReal_allocationCost]
        gcongr
        exact Finset.single_le_sum
          (f := fun k ↦ (x k : ℝ≥0∞) * ENNReal.ofReal (gap (M.target θ) k))
          (fun _ _ ↦ zero_le) (Finset.mem_univ false)

/-- If every alternative has a divergence of at least `κ` at the arm `false`, the programme with two
arms is at most `Δ / κ`. -/
lemma programme_le_ofReal_gap_div (hθ : bestArm (M.target θ) = true) {D : Set Θ} {κ : ℝ≥0∞}
    (h0 : κ ≠ 0) (htop : κ ≠ ∞) (hD : ∀ ϑ ∈ D, κ ≤ M.targetKL false θ ϑ) (c : Empty → ℝ≥0∞) :
    M.programme θ D c ≤ ENNReal.ofReal (gap (M.target θ) false) / κ := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, (y : ℝ≥0∞) = κ⁻¹ :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0)⟩
  refine (iInf₂_le (fun _ ↦ y) fun ϑ hϑ ↦ ?_).trans ?_
  · rw [information_eq_of_bestArm_eq_true hθ, hy, ← ENNReal.inv_mul_cancel h0 htop]
    gcongr
    exact hD ϑ hϑ
  · have h2 : gap (M.target θ) true = 0 := hθ ▸ gap_bestArm
    rw [ofReal_allocationCost]
    simp [hy, h2, ENNReal.div_eq_inv_mul]

variable [MetricSpace Θ]

/-- [INC-P018, proof of Proposition `prop:frontier`, Step 4] Let `τ` be the closed alternative of
`θ` with the least divergence. If `(θ, τ)` is a limit of pairs `(u i, v i)` where `v i` is an
alternative of `u i`, the closed value at `θ` is at most the envelope. -/
lemma closedValue_le_valueEnvelope_of_tendsto (hM : M.HasContinuousDivergences) {τ : Θ}
    (hθ : bestArm (M.target θ) = true) (h0 : M.targetKL false θ τ ≠ 0)
    (hτ : ∀ ϑ ∈ M.closedAlternatives θ, M.targetKL false θ τ ≤ M.targetKL false θ ϑ)
    {F : Filter ℕ} [F.NeBot] {u v : ℕ → Θ} (hu : Tendsto u F (𝓝 θ)) (hv : Tendsto v F (𝓝 τ))
    (hu1 : ∀ i, u i ∈ M.uniqueOptimal) (hub : ∀ i, bestArm (M.target (u i)) = true)
    (huv : ∀ i, v i ∈ M.alternatives (u i)) (c : Empty → ℝ≥0∞) :
    M.closedValue θ c ≤ M.valueEnvelope θ c := by
  refine (programme_le_ofReal_gap_div hθ h0 (hM.targetKL_ne_top _ _ _) hτ c).trans
    (le_iInf₂ fun O hO ↦ ?_)
  have hgap : Tendsto (fun i ↦ ENNReal.ofReal (gap (M.target (u i)) false)) F
      (𝓝 (ENNReal.ofReal (gap (M.target θ) false))) :=
    ENNReal.tendsto_ofReal (((continuous_gap hM false).tendsto θ).comp hu)
  have hkl : Tendsto (fun i ↦ M.targetKL false (u i) (v i)) F (𝓝 (M.targetKL false θ τ)) :=
    ((hM.continuous_targetKL false).tendsto (θ, τ)).comp (hu.prodMk_nhds hv)
  refine le_of_tendsto (ENNReal.Tendsto.div hgap (.inr h0) hkl (.inr ENNReal.ofReal_ne_top)) ?_
  filter_upwards [hu.eventually (hO.1.mem_nhds hO.2)] with i hi
  exact (ofReal_gap_div_le_programme (hub i) (huv i) c).trans
    (le_iSup₂ (f := fun θ' _ ↦ M.value θ' c) (u i) ⟨hi, hu1 i⟩)

end TwoArms

section Model

/-- The divergences of the arms of a Bernoulli model. -/
lemma targetKL_bernoulliSourceModel {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable α] [Countable ι] [MeasurableSingletonClass α] [MeasurableSingletonClass ι]
    (p : Θ → α → I) (q : Θ → ι → I) (k : α) (θ ϑ : Θ) :
    (bernoulliSourceModel p q).targetKL k θ ϑ = LMLExplore.klBer (p θ k) (p ϑ k) := by
  change klDiv (LMLExplore.Bandits.bernoulliBandit (p θ) k)
    (LMLExplore.Bandits.bernoulliBandit (p ϑ) k) = _
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
    LMLExplore.klDiv_bernoulliMeasure one_ne_zero]

/-- A Bernoulli model whose means are continuous and in `(0, 1)` has continuous divergences. -/
lemma hasContinuousDivergences_bernoulliSourceModel {Θ α ι : Type*} [TopologicalSpace Θ]
    [MeasurableSpace α] [MeasurableSpace ι] [Countable α] [Countable ι]
    [MeasurableSingletonClass α] [MeasurableSingletonClass ι] {p : Θ → α → I} {q : Θ → ι → I}
    (hp : ∀ k, Continuous fun θ ↦ (p θ k : ℝ)) (hq : ∀ j, Continuous fun θ ↦ (q θ j : ℝ))
    (hp1 : ∀ θ k, (p θ k : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq1 : ∀ θ j, (q θ j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (bernoulliSourceModel p q).HasContinuousDivergences := by
  have key {f : Θ → I} (hf : Continuous fun θ ↦ (f θ : ℝ))
      (hf1 : ∀ θ, (f θ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
      Continuous fun x : Θ × Θ ↦ LMLExplore.klBer (f x.1) (f x.2) :=
    LMLExplore.continuousOn_klBer.comp_continuous
      (f := fun x : Θ × Θ ↦ ((f x.1 : ℝ), (f x.2 : ℝ)))
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))
      fun x ↦ ⟨(f x.1).property, hf1 x.2⟩
  have hkl := targetKL_bernoulliSourceModel p q
  -- the sources are the arms of the model with the roles exchanged
  have hkl' (j : ι) (θ ϑ : Θ) : (bernoulliSourceModel p q).sourceKL j θ ϑ =
      LMLExplore.klBer (q θ j) (q ϑ j) := targetKL_bernoulliSourceModel q p j θ ϑ
  refine ⟨fun k θ ϑ ↦ ?_, fun j θ ϑ ↦ ?_, fun k ↦ ?_, fun j ↦ ?_⟩
  · exact hkl k θ ϑ ▸ LMLExplore.klBer_ne_top (hp1 ϑ k)
  · exact hkl' j θ ϑ ▸ LMLExplore.klBer_ne_top (hq1 ϑ j)
  · simpa only [hkl] using key (hp k) fun θ ↦ hp1 θ k
  · simpa only [hkl'] using key (hq j) fun θ ↦ hq1 θ j

/-- A sequence of rational numbers of `[0, 1]` that has every `s ∈ [0, 1]` as a cluster point. -/
lemma exists_seq_rational_cluster : ∃ q : ℕ → I, (∀ i, ¬ Irrational (q i)) ∧
    ∀ s, ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Tendsto q U (𝓝 s) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat ℚ
  have hd : DenseRange ((Set.projIcc (0 : ℝ) 1 zero_le_one) ∘ ((↑) : ℚ → ℝ)) :=
    (Set.projIcc_surjective _).denseRange.comp Rat.denseRange_cast continuous_projIcc
  refine ⟨fun i ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (a i.unpair.1), fun i h ↦
    h ⟨max 0 (min 1 (a i.unpair.1)), by simp [Set.coe_projIcc]⟩, fun s ↦ ?_⟩
  refine mapClusterPt_iff_ultrafilter.1 (mapClusterPt_iff_frequently.2 fun V hV ↦
    frequently_atTop.2 fun N ↦ ?_)
  obtain ⟨r, hr⟩ := hd.mem_nhds hV
  obtain ⟨k, rfl⟩ := ha r
  exact ⟨Nat.pair k N, Nat.right_le_pair k N, by simpa using hr⟩

/-- The set of the parameters is closed: the points `(q_i, t_i)` accumulate at `t = 0` only. -/
lemma isClosed_frontier_parameters (q : ℕ → I) {t : ℕ → I} (ht : Antitone t)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    IsClosed {x : I × I × I | x.2.2 = 0 ∨ ∃ i, (1, q i, t i) = x} := by
  have h : {x : I × I × I | x.2.2 = 0 ∨ ∃ i, (1, q i, t i) = x} =
      ⋂ n, ({x | x.2.2 ≤ t n} ∪ (fun i ↦ (1, q i, t i)) '' Set.Iic n) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_union, Set.mem_image, Set.mem_Iic]
    constructor
    · rintro (h | ⟨i, rfl⟩) n
      · exact .inl (h ▸ (t n).property.1)
      · exact (le_total i n).elim (fun h ↦ .inr ⟨i, h, rfl⟩) fun h ↦ .inl (ht h)
    · intro h
      by_cases h' : ∀ n, x.2.2 ≤ t n
      · exact .inl (le_antisymm (ge_of_tendsto' ht0 h') x.2.2.property.1)
      · obtain ⟨n, hn⟩ := not_forall.1 h'
        obtain ⟨i, -, hi⟩ := (h n).resolve_left hn
        exact .inr ⟨i, hi⟩
  rw [h]
  exact isClosed_iInter fun n ↦ (isClosed_le (by fun_prop) continuous_const).union
    ((Set.finite_Iic n).image _).isClosed

/-- [INC-P018, proof of Proposition `prop:frontier`, Steps 1 and 2] **The model**: the value
vanishes at `θ_s` for `s` irrational, and the closed value is positive and at most the envelope for
all `s`. -/
lemma exists_frontier_model :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : CompactSpace Θ) (M : StructuredModel Θ Bool Empty)
      (e : I → Θ), M.HasContinuousDivergences ∧ IsOpenEmbedding e ∧ (∀ s, e s ∈ M.uniqueOptimal) ∧
      (∀ s : I, Irrational s → M.value (e s) 0 = 0) ∧
      ∀ s, 0 < M.closedValue (e s) 0 ∧ M.closedValue (e s) 0 ≤ M.valueEnvelope (e s) 0 := by
  obtain ⟨q, hq, hcl⟩ := exists_seq_rational_cluster
  obtain ⟨t, htm, htI, ht0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : I) < 1)
  set K : Set (I × I × I) := {x | (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.2 = 0 ∨ ∃ i, (1, q i, t i) = x)}
  have hKc : IsClosed K := ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)).inter
      (isClosed_frontier_parameters q htm.antitone ht0)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  -- the means
  set m : K → Bool → ℝ := fun x k ↦ if k then 1 / 2 + (x.val.2.1 : ℝ) / 10 else
    3 / 10 + (x.val.1 : ℝ) * (1 / 5 + (x.val.2.1 : ℝ) / 10 + (x.val.2.2 : ℝ) / 10) with hm
  have hmt (x : K) : m x true = 1 / 2 + (x.val.2.1 : ℝ) / 10 := by simp [hm]
  have hm0 {x : K} (hx : x.val.1 = 0) : m x false = 3 / 10 := by simp [hm, hx]
  have hm1 {x : K} (hx : x.val.1 = 1) :
      m x false = 1 / 2 + (x.val.2.1 : ℝ) / 10 + (x.val.2.2 : ℝ) / 10 := by
    simp only [hm, hx, Bool.false_eq_true, ite_false, Set.Icc.coe_one]
    ring
  have hmI (x : K) (k : Bool) : m x k ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 := x.val.2.1.property
    have h2 := x.val.2.2.property
    cases k
    · rcases x.property.1 with hx | hx
      · rw [hm0 hx]; norm_num
      · rw [hm1 hx]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rw [hmt]; constructor <;> linarith [h1.1, h1.2]
  have hmc (k : Bool) : Continuous fun x ↦ m x k := by
    cases k
    · simp only [hm, Bool.false_eq_true, ite_false]
      fun_prop
    · simp only [hmt]
      fun_prop
  set p : K → Bool → I := fun x k ↦ ⟨m x k, Set.Ioo_subset_Icc_self (hmI x k)⟩ with hp
  set M : StructuredModel K Bool Empty := bernoulliSourceModel p fun _ j ↦ j.elim with hMdef
  have hM : M.HasContinuousDivergences := hasContinuousDivergences_bernoulliSourceModel hmc
    (fun j ↦ j.elim) hmI fun _ j ↦ j.elim
  have hkl (k : Bool) (θ ϑ : K) : M.targetKL k θ ϑ = LMLExplore.klBer (m θ k) (m ϑ k) :=
    targetKL_bernoulliSourceModel p _ k θ ϑ
  have hkl0 (k : Bool) (θ ϑ : K) : M.targetKL k θ ϑ = 0 ↔ m θ k = m ϑ k := by
    rw [hkl, LMLExplore.klBer_eq_zero_iff (Set.Ioo_subset_Icc_self (hmI θ k))
      (Set.Ioo_subset_Icc_self (hmI ϑ k))]
  -- the gaps
  have hgap0 {x : K} (hx : x.val.1 = 0) (k : Bool) : gap (M.target x) k = m x true - m x k :=
    gap_bernoulliSourceModel (a := true) p _ (fun k ↦ Subtype.coe_le_coe.1 (by
      change m x k ≤ m x true
      cases k
      · rw [hm0 hx, hmt]; linarith [x.val.2.1.property.1]
      · exact le_rfl)) k
  have hgap1 {x : K} (hx : x.val.1 = 1) (k : Bool) : gap (M.target x) k = m x false - m x k :=
    gap_bernoulliSourceModel (a := false) p _ (fun k ↦ Subtype.coe_le_coe.1 (by
      change m x k ≤ m x false
      cases k
      · exact le_rfl
      · rw [hm1 hx, hmt]; linarith [x.val.2.2.property.1])) k
  have hsub {x : K} (hx : x ∈ M.suboptimalAt true) : x.val.1 = 1 ∧ x.val.2.2 ≠ 0 := by
    have hx' : 0 < gap (M.target x) true := hx
    rcases x.property.1 with hb | hb
    · simp [hgap0 hb] at hx'
    · refine ⟨hb, fun h ↦ ?_⟩
      simp [hgap1 hb, hm1 hb, hmt, h] at hx'
  -- the parameters `θ_s`, `τ_s` and `ϑ_i`
  set e : I → K := fun s ↦ ⟨(0, s, 0), .inl rfl, .inl rfl⟩ with he
  set τ : I → K := fun s ↦ ⟨(1, s, 0), .inr rfl, .inl rfl⟩ with hτ
  set v : ℕ → K := fun i ↦ ⟨(1, q i, t i), .inr rfl, .inr ⟨i, rfl⟩⟩ with hv
  have hgape (s : I) : 0 < gap (M.target (e s)) false := by
    rw [hgap0 rfl, hmt, hm0 rfl]
    linarith [s.property.1]
  have hbest (s : I) : bestArm (M.target (e s)) = true :=
    BatchedBandits.bestArm_eq_of_forall_gap_pos fun k hk ↦
      Bool.eq_false_of_not_eq_true hk ▸ hgape s
  have he1 (s : I) : e s ∈ M.uniqueOptimal := fun k hk ↦ by
    rw [hbest] at hk
    exact Bool.eq_false_of_not_eq_true hk ▸ hgape s
  have heo : IsOpenEmbedding e := by
    refine ⟨Function.LeftInverse.isEmbedding (f := fun x : K ↦ x.val.2.1) (fun _ ↦ rfl)
      (by fun_prop) (by fun_prop), ?_⟩
    have hr : Set.range e = (fun x : K ↦ x.val.1) ⁻¹' Set.Iio 1 := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact zero_lt_one (α := I)
      · intro hx
        have hx' : x.val.1 = 0 := x.property.1.resolve_right (ne_of_lt hx)
        rcases x.property.2 with h | ⟨i, h⟩
        · exact ⟨x.val.2.1, Subtype.ext (Prod.ext hx'.symm (Prod.ext rfl h.symm))⟩
        · rw [← h] at hx'
          simp at hx'
    rw [hr]
    exact isOpen_Iio.preimage (by fun_prop)
  have hvalt (i : ℕ) : v i ∈ M.alternatives (e (q i)) := by
    refine ⟨?_, ?_⟩
    · rw [hbest]
      change 0 < gap (M.target (v i)) true
      have h : (0 : ℝ) < t i := (htI i).1
      rw [hgap1 rfl, hm1 rfl, hmt]
      linarith
    · rw [hbest, hkl0, hmt, hmt]
  have hτ0 (s : I) : M.targetKL false (e s) (τ s) ≠ 0 := by
    rw [Ne, hkl0, hm0 rfl, hm1 rfl]
    have h0 : (0 : ℝ) ≤ s := s.property.1
    simp only [hτ, Set.Icc.coe_zero]
    intro h
    linarith
  refine ⟨K, inferInstance, inferInstance, M, e, hM, heo, he1, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · -- the value at an irrational `s`
    have hempty : M.alternatives (e s) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ϑ hϑ ↦ ?_
      obtain ⟨h1, h2⟩ := hϑ
      rw [hbest] at h1 h2
      rw [hkl0, hmt, hmt] at h2
      obtain ⟨i, hi⟩ := ϑ.property.2.resolve_left (hsub h1).2
      refine hq i ?_
      have h3 : (s : ℝ) = q i := by
        rw [← hi] at h2
        change 1 / 2 + (s : ℝ) / 10 = 1 / 2 + (q i : ℝ) / 10 at h2
        linarith
      rwa [← h3]
    rw [StructuredModel.value, hempty, StructuredModel.programme_empty]
  · -- the closed value
    obtain ⟨U, hU, hqU⟩ := hcl s
    have hu : Tendsto (fun i ↦ e (q i)) U (𝓝 (e s)) := (heo.continuous.tendsto s).comp hqU
    have hvU : Tendsto v U (𝓝 (τ s)) := tendsto_subtype_rng.2
      (tendsto_const_nhds.prodMk_nhds (hqU.prodMk_nhds (ht0.mono_left hU)))
    have hτmem : τ s ∈ M.closedAlternatives (e s) := by
      refine ⟨?_, ?_⟩
      · rw [hbest]
        refine mem_closure_of_tendsto hvU (.of_forall fun i ↦ ?_)
        have h := (hvalt i).1
        rwa [hbest] at h
      · rw [hbest, hkl0, hmt, hmt]
    refine ⟨(ENNReal.div_pos (ENNReal.ofReal_pos.2 (hgape s)).ne'
      (hM.targetKL_ne_top _ _ _)).trans_le (ofReal_gap_div_le_programme (hbest s) hτmem 0),
      closedValue_le_valueEnvelope_of_tendsto hM (hbest s) (hτ0 s) (fun ϑ hϑ ↦ ?_) hu hvU
        (fun i ↦ he1 _) (fun i ↦ hbest _) hvalt 0⟩
    obtain ⟨h1, h2⟩ := hϑ
    rw [hbest] at h1 h2
    have hϑ1 : ϑ.val.1 = 1 := closure_minimal (fun x hx ↦ (hsub hx).1)
      (isClosed_singleton.preimage (by fun_prop : Continuous fun x : K ↦ x.val.1)) h1
    rw [hkl0, hmt, hmt] at h2
    have h3 : (0 : ℝ) ≤ ϑ.val.2.2 := ϑ.val.2.2.property.1
    have h4 : (0 : ℝ) ≤ s := s.property.1
    have h5 : m (τ s) false = 1 / 2 + (s : ℝ) / 10 := by rw [hm1 rfl]; simp [hτ]
    have h6 : m (τ s) false ≤ m ϑ false := by
      rw [h5, hm1 hϑ1]
      change 1 / 2 + (s : ℝ) / 10 = _ at h2
      linarith
    have h7 : m (e s) false ≤ m (τ s) false := by
      rw [h5, hm0 rfl]
      linarith
    rw [hkl, hkl]
    exact LMLExplore.monotoneOn_klBer _ h7 (h7.trans h6) h6

end Model

/-- Where the value vanishes, a learner whose regret is at most the value, in mean and up to
`o(log T)`, has a mean regret of `o(log T)`. -/
lemma tendsto_meanRegret_div_of_value_eq_zero {Θ : Type*} {M : StructuredModel Θ Bool Empty}
    {θ : Θ} (h0 : M.value θ 0 = 0) {π : ℕ → PriorDataAlgorithm (Source Empty) Bool}
    (h : Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
        (M.value θ (sizeRatio T x.1)).toReal)
      ∂(priorGame (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ) (π T) T)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ (∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
      (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ) (π T) T)) / Real.log T)
        atTop (𝓝 0) := by
  have hv (c : Empty → ℝ≥0∞) : M.value θ c = 0 := Subsingleton.elim 0 c ▸ h0
  simp only [hv, ENNReal.toReal_zero, sub_zero] at h
  simp_rw [← fun T : ℕ ↦ ofReal_integral_onlineRegret_div (M := M) θ (priorGame
    (M.sourcePrior (fun _ ↦ constSize 0) T θ) (M.target θ) (π T) T)
      (Real.log_natCast_nonneg T)] at h
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).congr fun T ↦ ?_
  exact ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ onlineRegret_nonneg _ _)
    (Real.log_natCast_nonneg T))

/-- [INC-P018, Proposition `prop:frontier`] There is a model with `K = 2` and `𝒥 = ∅`, satisfying
`ass:model`, in which `Θ_1` contains an open subset `{θ_s : s ∈ [0, 1]}` homeomorphic to `[0, 1]`
such that:
(i) for every irrational `s`, `V_{θ_s} = 0`, and some consistent learner has
`E_{θ_s}[R_T] = o(log T)`;
(ii) for every consistent learner, there is a meagre set `𝓜 ⊆ [0, 1]` such that, for every
`s ∉ 𝓜`, `limsup_T E_{θ_s}[R_T] / log T ≥ V̄_{θ_s} > 0`;
(iii) one consistent learner has `E_{θ_s}[R_T] = o(log T)` for Lebesgue-almost every `s`. For this
learner, every set `𝓜` as in (ii) has full Lebesgue measure. -/
theorem no_uniform_learner :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : CompactSpace Θ) (M : StructuredModel Θ Bool Empty)
      (e : I → Θ) (E : (ℕ → PriorDataAlgorithm (Source Empty) Bool) → ℕ → I → ℝ),
      M.HasContinuousDivergences ∧ IsOpenEmbedding e ∧ (∀ s, e s ∈ M.uniqueOptimal) ∧
      (∀ π T s, E π T s = ∫ x, onlineRegret (M.target (e s)) x.2 ∂(priorGame
        (M.sourcePrior (fun _ ↦ constSize 0) T (e s)) (M.target (e s)) (π T) T)) ∧
      (∀ s : I, Irrational s → M.value (e s) 0 = 0 ∧
        ∃ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π ∧
          Tendsto (fun T : ℕ ↦ E π T s / Real.log T) atTop (𝓝 0)) ∧
      (∀ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π →
        ∃ 𝓜 : Set I, IsMeagre 𝓜 ∧ ∀ s ∉ 𝓜, 0 < M.closedValue (e s) 0 ∧
          M.closedValue (e s) 0 ≤
            limsup (fun T : ℕ ↦ ENNReal.ofReal (E π T s / Real.log T)) atTop) ∧
      ∃ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π ∧
        (∀ᵐ s : I, Tendsto (fun T : ℕ ↦ E π T s / Real.log T) atTop (𝓝 0)) ∧
        ∀ 𝓜 : Set I, (IsMeagre 𝓜 ∧ ∀ s ∉ 𝓜, 0 < M.closedValue (e s) 0 ∧
          M.closedValue (e s) 0 ≤
            limsup (fun T : ℕ ↦ ENNReal.ofReal (E π T s / Real.log T)) atTop) →
          volume 𝓜ᶜ = 0 := by
  obtain ⟨Θ, _, _, M, e, hM, he, he1, hirr, hcl⟩ := exists_frontier_model
  have hK : 2 ≤ Fintype.card Bool := by simp
  have hρ : IsSourceStrategy fun _ ↦ constSize (0 : Empty → ℕ) := fun _ ↦ isSizeRule_constSize 0
  have : Nonempty Θ := ⟨e 0⟩
  obtain ⟨S, hS⟩ := slow_schedule hK hM
  let o : Fin (Fintype.card Bool) ≃ Bool := (Fintype.equivFin Bool).symm
  -- the embedding with values in `Θ_1`
  set f : I → M.uniqueOptimal := fun s ↦ ⟨e s, he1 s⟩ with hf
  have hfc : Continuous f := he.continuous.subtype_mk _
  have hfo : IsOpenMap f := fun V hV ↦ isOpen_induced_iff.2
    ⟨e '' V, he.isOpenMap V hV, by ext x; simp [hf, Subtype.ext_iff]⟩
  refine ⟨Θ, inferInstance, inferInstance, M, e, fun π T s ↦ ∫ x, onlineRegret (M.target (e s)) x.2
    ∂(priorGame (M.sourcePrior (fun _ ↦ constSize 0) T (e s)) (M.target (e s)) (π T) T),
    hM, he, he1, fun _ _ _ ↦ rfl, fun s hs ↦ ⟨hirr s hs, ?_⟩, fun π hπ ↦ ?_, ?_⟩
  · obtain ⟨g, -, -, hcons, hlim⟩ := value_pointwise hK hM hS o hρ (he1 s)
    exact ⟨_, hcons, tendsto_meanRegret_div_of_value_eq_zero (hirr s hs) hlim⟩
  · refine ⟨_, IsMeagre.preimage_of_isOpenMap hfc hfo (generic_lower hK hM (n := fun _ ↦ 0) (c := 0)
      (fun j ↦ j.elim) hπ), fun s hs ↦ ⟨(hcl s).1, (hcl s).2.trans ?_⟩⟩
    have h := not_lt.1 (show ¬ (_ < M.valueEnvelope (e s) _) from hs)
    rwa [Subsingleton.elim (fun j : Empty ↦ (((0 : Empty → ℝ≥0) j : ℝ≥0) : ℝ≥0∞)) 0] at h
  · borelize Θ
    obtain ⟨g, -, -, hg⟩ := value_almost hK hM hS ((volume : Measure I).map f)
    obtain ⟨hcons, hae⟩ := hg o
    have hae' : ∀ᵐ s : I, Irrational s := by
      have h : {s : I | ¬ Irrational s}.Countable := by
        refine ((Set.countable_range ((↑) : ℚ → ℝ)).preimage
          (Subtype.val_injective (p := (· ∈ I)))).mono fun s hs ↦ ?_
        exact not_not.1 hs
      exact h.measure_zero _
    have hlim : ∀ᵐ s : I, Tendsto (fun T : ℕ ↦ (∫ x, onlineRegret (M.target (e s)) x.2 ∂(priorGame
        (M.sourcePrior (fun _ ↦ constSize 0) T (e s)) (M.target (e s))
          (M.sourcePlanTestCommit o S g T) T)) / Real.log T) atTop (𝓝 0) := by
      filter_upwards [hae', ae_of_ae_map hfc.measurable.aemeasurable hae] with s hs h
      exact tendsto_meanRegret_div_of_value_eq_zero (hirr s hs) (h _ hρ)
    refine ⟨_, hcons _ hρ, hlim, fun 𝓜 h𝓜 ↦ ?_⟩
    change ∀ᵐ s : I, s ∈ 𝓜
    filter_upwards [hlim] with s hs
    by_contra hs'
    obtain ⟨h1, h2⟩ := h𝓜.2 s hs'
    have h3 := (ENNReal.tendsto_ofReal hs).limsup_eq
    rw [ENNReal.ofReal_zero] at h3
    exact (h1.trans_le h2).ne' h3

end Incognita.P018
