/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit
import Incognita.TransferBandits.LMLHistory

/-! # The learner `Plan-Test-Commit` is measurable

The remark after [INC-P018, alg:ptc] (paper `P018-structured-prior-data`): with a prior evidence,
the choices of `Plan-Test-Commit` are measurable. This is a check of the definition of the learner:
`PriorDataAlgorithm.ofArms` returns a fixed arm where the choices are not measurable, and
`StructuredModel.measurable_ptcArm` says that this never happens.

An iteration reads the stacks through finitely many cells (`StructuredModel.ptcStep_congr`). If the
evidence is a function of a variable with countably many values, so is the new state. If `Θ` is
finite, the sets of the estimates and of the plans have finitely many values, and the infimum of the
costs of the real plans is that of the rational ones (`StructuredModel.forall_plans_iff`).

## Main statements

* `StructuredModel.ptcStep_congr`, `StructuredModel.measurable_ptcArm`.
* `StructuredModel.planTestCommit_policy`: the learner pulls the arm `ptcArm`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped ENNReal NNReal

namespace Incognita.TransferBandits

instance {α : Type*} [Countable α] : Countable (PTCPhase α) :=
  Function.Injective.countable (f := fun s : PTCPhase α ↦ match s with
    | .explore => (none : Option (Option α))
    | .commit k => some (some k)
    | .fallback => some none) (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

instance {α : Type*} [Finite α] : Countable (PTCState α) :=
  Function.Injective.countable (f := fun s : PTCState α ↦ (s.counts, s.margin, s.plan, s.phase))
    fun s t h ↦ by cases s; cases t; simp_all

/-- The states are a countable set, with all its subsets measurable. -/
instance {α : Type*} : MeasurableSpace (PTCState α) := ⊤

instance {α : Type*} : DiscreteMeasurableSpace (PTCState α) := ⟨fun _ ↦ trivial⟩

/-- A function that factors through a measurable variable with countably many values is
measurable. -/
lemma measurable_of_factorsThrough {Ω V β : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Countable V] [MeasurableSingletonClass V] [MeasurableSpace β] {v : Ω → V} (hv : Measurable v)
    {f : Ω → β} (hf : ∀ ω ω', v ω = v ω' → f ω = f ω') : Measurable f := by
  intro s _
  have : f ⁻¹' s = v ⁻¹' (v '' (f ⁻¹' s)) := by
    ext ω
    exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨ω', h, h'⟩ ↦ by
      rw [Set.mem_preimage, ← hf _ _ h']; exact h⟩
  rw [this]
  exact hv (Set.to_countable _).measurableSet

/-- A measurable function chosen by a measurable variable with countably many values. -/
lemma measurable_apply_of_countable {Ω V β : Type*} [MeasurableSpace Ω] [Countable V]
    [MeasurableSpace β] {t : Ω → V} (ht : ∀ v, MeasurableSet (t ⁻¹' {v})) {F : V → Ω → β}
    (hF : ∀ v, Measurable (F v)) : Measurable fun ω ↦ F (t ω) ω := by
  let _ : MeasurableSpace V := ⊤
  have _ : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  exact (measurable_from_prod_countable_left (f := fun q : Ω × V ↦ F q.2 q.1) hF).comp
    (measurable_id.prodMk (measurable_to_countable' ht))

/-- The function `f i` at the first index `i` with a measurable property `Q i`. -/
lemma measurable_dite_find {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {f : ℕ → Ω → β}
    {Q : ℕ → Ω → Prop} [∀ ω, DecidablePred fun i ↦ Q i ω] [∀ ω, Decidable (∃ i, Q i ω)]
    (hf : ∀ i, Measurable (f i)) (hQ : ∀ i, MeasurableSet {ω | Q i ω}) (b : β) :
    Measurable fun ω ↦ if h : ∃ i, Q i ω then f (Nat.find h) ω else b := by
  refine Measurable.dite (s := {ω | ∃ i, Q i ω}) (Measurable.find (p := fun i x ↦ Q i x.val)
    (fun i ↦ (hf i).comp measurable_subtypeVal) (fun i ↦ measurable_subtypeVal (hQ i))
      fun x ↦ x.property) measurable_const ?_
  simp only [Set.ofPred_exists]
  exact .iUnion hQ

/-- The evidence reads the observations through their cells. -/
lemma laplaceEvidence_congr {h n : ℕ} {y y' : ℕ → ℝ} (P : Measure ℝ)
    (hy : ∀ i < n, dyadicCell h (y i) = dyadicCell h (y' i)) :
    laplaceEvidence h n y P = laplaceEvidence h n y' P := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  have (c : Fin (2 ^ h)) : pullCount (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) c i y =
      pullCount (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) c i y' := by
    refine congrArg Finset.card (Finset.filter_congr fun u hu ↦ ?_)
    simp only [hy u ((Finset.mem_range.1 hu).trans hi)]
  simp only [LMLExplore.laplacePredictor_def, this, hy i hi]

/-- The distance to the frequencies of the cells reads the observations through their cells. -/
lemma cellDist_congr {h n : ℕ} {y y' : ℕ → ℝ} (P : Measure ℝ)
    (hy : ∀ i < n, dyadicCell h (y i) = dyadicCell h (y' i)) :
    cellDist P h y n = cellDist P h y' n := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have : pullCount (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) c n y =
      pullCount (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) c n y' :=
    congrArg Finset.card (Finset.filter_congr fun u hu ↦ by
      simp only [hy u (Finset.mem_range.1 hu)])
  simp only [cellFreq, this]

namespace StructuredModel

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  (M : StructuredModel Θ α ι)

/-- **An iteration reads the first `n_k` observations of each arm `k`, through their cells.** -/
lemma ptcStep_congr [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) (S : Schedule α)
    (g : ℝ) (T : ℕ) (γ : Θ → EReal) {X X' : α → ℕ → ℝ} (s : PTCState α)
    (hX : ∀ k, ∀ i < s.counts k, dyadicCell (S.level T) (X k i) = dyadicCell (S.level T) (X' k i)) :
    M.ptcStep e S g T γ X s = M.ptcStep e S g T γ X' s := by
  have h1 : M.totalEvidence (S.level T) γ X s.counts =
      M.totalEvidence (S.level T) γ X' s.counts := by
    funext ϑ
    simp only [totalEvidence, laplaceEvidence_congr _ (hX _)]
  have h2 (ϑ : Θ) (k : α) : cellDist (M.target ϑ k) (S.level T) (X k) (s.counts k) =
      cellDist (M.target ϑ k) (S.level T) (X' k) (s.counts k) := cellDist_congr _ (hX k)
  have h3 : M.ptcEstimates (S.level T) (S.radius T) γ X s.counts =
      M.ptcEstimates (S.level T) (S.radius T) γ X' s.counts := by simp only [ptcEstimates, h1, h2]
  unfold ptcStep ptcDecide ptcEstimate
  rw [h1, h3]

lemma IsSufficient.mono {M : StructuredModel Θ α ι} {γ : Θ → EReal} {g L : ℝ} {θ : Θ} {k : α}
    {p q : α → ℝ≥0} (hp : M.IsSufficient γ g L θ k p) (hpq : p ≤ q) :
    M.IsSufficient γ g L θ k q := fun ϑ hϑ ↦ (hp ϑ hϑ).trans <| by
  gcongr
  exact hpq _

/-- In the definition of the plans, the real numbers of pulls can be replaced by rational ones: a
real solution is rounded up to a multiple of `1 / (d + 1)`. -/
lemma forall_plans_iff {γ : Θ → EReal} {g L : ℝ} {m : ℕ} {n : α → ℕ} {θ : Θ} {k : α} {c : ℝ} :
    (∀ q : α → ℝ≥0, (∀ a, n a ≤ q a ∧ q a ≤ m) → M.IsSufficient γ g L θ k q →
      c ≤ Fintype.card α + BatchedBandits.allocationCost q (M.target θ)) ↔
    ∀ (d : ℕ) (r : α → ℕ), (∀ a, (n a : ℝ≥0) ≤ r a / (d + 1) ∧ (r a / (d + 1) : ℝ≥0) ≤ m) →
      M.IsSufficient γ g L θ k (fun a ↦ r a / (d + 1)) →
        c ≤ Fintype.card α +
          BatchedBandits.allocationCost (fun a ↦ (r a / (d + 1) : ℝ≥0)) (M.target θ) := by
  refine ⟨fun h d r ↦ h _, fun h q hq hs ↦ ?_⟩
  by_contra! hlt
  set G := ∑ b, gap (M.target θ) b with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun b _ ↦ gap_nonneg
  obtain ⟨d, hd⟩ := exists_nat_gt (G / (c - (Fintype.card α +
    BatchedBandits.allocationCost q (M.target θ))))
  rw [div_lt_iff₀ (by linarith)] at hd
  have hd0 : (0 : ℝ≥0) < d + 1 := by positivity
  have hle (a : α) : q a ≤ (⌈q a * (d + 1)⌉₊ : ℝ≥0) / (d + 1) :=
    (le_div_iff₀ hd0).2 (Nat.le_ceil _)
  have hm (a : α) : (⌈q a * (d + 1)⌉₊ : ℝ≥0) / (d + 1) ≤ m := by
    rw [div_le_iff₀ hd0]
    have : ⌈q a * (d + 1)⌉₊ ≤ m * (d + 1) := Nat.ceil_le.2 (by
      push_cast; exact mul_le_mul_left (hq a).2 _)
    exact_mod_cast this
  have h1 := h d (fun a ↦ ⌈q a * (d + 1)⌉₊) (fun a ↦ ⟨(hq a).1.trans (hle a), hm a⟩) (hs.mono hle)
  have h2 : BatchedBandits.allocationCost (fun a ↦ (⌈q a * (d + 1)⌉₊ / (d + 1) : ℝ≥0))
      (M.target θ) ≤ BatchedBandits.allocationCost q (M.target θ) + G / (d + 1) := by
    rw [BatchedBandits.allocationCost, BatchedBandits.allocationCost, hG, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h3 : ((⌈q a * (d + 1)⌉₊ / (d + 1) : ℝ≥0) : ℝ) ≤ q a + 1 / (d + 1) := by
      have := (Nat.ceil_lt_add_one (zero_le (a := q a * (d + 1)))).le
      have : (⌈q a * (d + 1)⌉₊ : ℝ) ≤ q a * (d + 1) + 1 := by exact_mod_cast this
      push_cast
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    calc _ ≤ (q a + 1 / (d + 1)) * gap (M.target θ) a := by gcongr; exact gap_nonneg
      _ = _ := by ring
  have h4 : G / (d + 1) < c - (Fintype.card α +
      BatchedBandits.allocationCost q (M.target θ)) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {γ : Ω → Θ → EReal} {X : Ω → α → ℕ → ℝ}

lemma measurableSet_isSufficient [Finite Θ] (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ) (g L : ℝ) (θ : Θ)
    (k : α) (p : α → ℝ≥0) : MeasurableSet {ω | M.IsSufficient (γ ω) g L θ k p} := by
  simp only [IsSufficient, Set.ofPred_forall]
  exact .iInter fun ϑ ↦ .iInter fun _ ↦ measurableSet_le measurable_const ((hγ ϑ).const_add _)

lemma measurableSet_mem_ptcPlans [Finite Θ] (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ) (g L : ℝ) (m : ℕ)
    (n : α → ℕ) (θ : Θ) (k : α) (p : α → ℕ) :
    MeasurableSet {ω | p ∈ M.ptcPlans (γ ω) g L m n θ k} := by
  have hs := M.measurableSet_isSufficient hγ g L θ k
  have h : {ω | p ∈ M.ptcPlans (γ ω) g L m n θ k} = {ω | ∀ a, n a ≤ p a ∧ p a ≤ m} ∩
      ({ω | M.IsSufficient (γ ω) g L θ k fun a ↦ p a} ∩ ⋂ (d : ℕ) (r : α → ℕ),
        {ω | (∀ a, (n a : ℝ≥0) ≤ r a / (d + 1) ∧ (r a / (d + 1) : ℝ≥0) ≤ m) →
          M.IsSufficient (γ ω) g L θ k (fun a ↦ r a / (d + 1)) →
            BatchedBandits.allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤ Fintype.card α +
              BatchedBandits.allocationCost (fun a ↦ (r a / (d + 1) : ℝ≥0)) (M.target θ)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right' (and_congr_right' M.forall_plans_iff)
  rw [h]
  exact (MeasurableSet.const _).inter ((hs _).inter (.iInter fun d ↦ .iInter fun r ↦
    (MeasurableSet.const _).imp ((hs _).imp (.const _))))

lemma measurable_ptcReplan [Finite Θ] (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ) (S : Schedule α) (g : ℝ)
    (T : ℕ) (θ : Θ) (k : α) (s : PTCState α) :
    Measurable fun ω ↦ M.ptcReplan S g T (γ ω) θ k s := by
  classical
  unfold ptcReplan
  set L : ℝ := (1 + (s.margin + 1) * S.slack T) * Real.log T
  have hq (ω : Ω) : (∃ q : α → ℝ≥0, (∀ a, s.counts a ≤ q a ∧ q a ≤ S.maxPulls T) ∧
      M.IsSufficient (γ ω) g L θ k q) ↔ (∀ a, s.counts a ≤ S.maxPulls T) ∧
        M.IsSufficient (γ ω) g L θ k fun _ ↦ S.maxPulls T :=
    ⟨fun ⟨q, h, h'⟩ ↦ ⟨fun a ↦ by exact_mod_cast (h a).1.trans (h a).2, h'.mono fun a ↦ (h a).2⟩,
      fun ⟨h, h'⟩ ↦ ⟨_, fun a ↦ ⟨by exact_mod_cast h a, le_rfl⟩, h'⟩⟩
  have _ : Finite (Set.Iic fun _ : α ↦ S.maxPulls T) := by
    have h : (Set.Iic fun _ : α ↦ S.maxPulls T) = {p | ∀ a, p a ∈ Set.Iic (S.maxPulls T)} := rfl
    rw [h]
    exact (Set.Finite.pi' fun _ ↦ Set.finite_Iic _).to_subtype
  have hp : Measurable fun ω ↦ (Classical.epsilon
      (· ∈ M.ptcPlans (γ ω) g L (S.maxPulls T) s.counts θ k) : α → ℕ) := by
    refine measurable_of_factorsThrough (v := fun ω (p : Set.Iic fun _ : α ↦ S.maxPulls T) ↦
      p.val ∈ M.ptcPlans (γ ω) g L (S.maxPulls T) s.counts θ k) (Measurable.of_eval fun p ↦
        measurableSet_setOfPred.1 (M.measurableSet_mem_ptcPlans hγ ..)) fun ω ω' h ↦ ?_
    congr 1
    funext p
    by_cases hp : p ≤ fun _ ↦ S.maxPulls T
    · exact congrFun h ⟨p, hp⟩
    · exact propext ⟨fun h ↦ (hp fun a ↦ (h.1 a).2).elim, fun h ↦ (hp fun a ↦ (h.1 a).2).elim⟩
  refine Measurable.ite ?_ ((Measurable.of_discrete (f := fun p : α → ℕ ↦ ({
    counts := fun a ↦ min (p a) (2 * s.counts a), margin := s.margin + 1, plan := some (k, p),
    phase := .explore } : PTCState α))).comp hp) measurable_const
  simp only [hq, Set.ofPred_and]
  exact (MeasurableSet.const _).inter (M.measurableSet_isSufficient hγ ..)

omit [Fintype α] [MeasurableSpace α] in
lemma measurable_cells (hX : ∀ k i, Measurable fun ω ↦ X ω k i) (h n : ℕ) (k : α) :
    Measurable fun ω (i : Fin n) ↦ dyadicCell h (X ω k i) :=
  Measurable.of_eval fun i ↦ (measurable_dyadicCell h).comp (hX k i)

lemma measurable_totalEvidence (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ)
    (hX : ∀ k i, Measurable fun ω ↦ X ω k i) (h : ℕ) (n : α → ℕ) (ϑ : Θ) :
    Measurable fun ω ↦ M.totalEvidence h (γ ω) (X ω) n ϑ := by
  unfold totalEvidence
  refine Measurable.add (Finset.measurable_sum _ fun k _ ↦ ?_) (hγ ϑ)
  exact measurable_of_factorsThrough (measurable_cells hX h (n k) k)
    fun _ _ hv ↦ laplaceEvidence_congr _ fun i hi ↦ congrFun hv ⟨i, hi⟩

lemma measurableSet_mem_ptcEstimates [Finite Θ] (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ)
    (hX : ∀ k i, Measurable fun ω ↦ X ω k i) (h : ℕ) (r : ℝ) (n : α → ℕ) (ϑ : Θ) :
    MeasurableSet {ω | ϑ ∈ M.ptcEstimates h r (γ ω) (X ω) n} := by
  classical
  have h1 (ϑ : Θ) : MeasurableSet {ω | ∀ k, cellDist (M.target ϑ k) h (X ω k) (n k) ≤ r} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun k ↦ measurableSet_le (measurable_of_factorsThrough
      (measurable_cells hX h (n k) k) fun _ _ hv ↦
        cellDist_congr _ fun i hi ↦ congrFun hv ⟨i, hi⟩) measurable_const
  refine (h1 ϑ).inter (measurableSet_le (M.measurable_totalEvidence hγ hX ..)
    (Measurable.const_add (Measurable.iInf fun ϑ' ↦ ?_) _))
  simp only [Set.mem_ofPred_eq, iInf_eq_if]
  exact Measurable.ite (h1 ϑ') (M.measurable_totalEvidence hγ hX ..) measurable_const

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) (S : Schedule α) (g : ℝ) (T : ℕ)

omit [Nonempty Θ] in
lemma measurable_ptcDecide [Finite Θ] (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ)
    (hX : ∀ k i, Measurable fun ω ↦ X ω k i) (s : PTCState α) (θ : Θ) :
    Measurable fun ω ↦ M.ptcDecide e S g T (γ ω) (X ω) s θ := by
  classical
  unfold ptcDecide
  refine Measurable.ite ?_ measurable_const ?_
  · simp only [Set.ofPred_forall]
    exact .iInter fun ϑ ↦ .iInter fun _ ↦
      measurableSet_le measurable_const (M.measurable_totalEvidence hγ hX ..)
  · rcases s.plan with _ | ⟨k', p⟩
    · exact M.measurable_ptcReplan hγ ..
    · exact Measurable.ite ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (M.measurableSet_isSufficient hγ ..))) measurable_const (M.measurable_ptcReplan hγ ..)

/-- The states of the exploration are measurable, if `Θ` is finite or if the evidence is a function
of a variable with countably many values ((G3) of [INC-P018, def:evidence]). -/
lemma measurable_ptcState (hγ : ∀ ϑ, Measurable fun ω ↦ γ ω ϑ)
    (hX : ∀ k i, Measurable fun ω ↦ X ω k i)
    (hfc : Finite Θ ∨ ∃ (f : Ω → ℕ) (G : ℕ → Θ → EReal), Measurable f ∧ ∀ ω, γ ω = G (f ω))
    (i : ℕ) :
    Measurable fun ω ↦ M.ptcState e S g T (γ ω) (X ω) i := by
  classical
  suffices hs : ∀ s, Measurable fun ω ↦ M.ptcStep e S g T (γ ω) (X ω) s by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      simp only [ptcState, Function.iterate_succ_apply']
      exact (measurable_from_prod_countable_left
        (f := fun q : Ω × PTCState α ↦ M.ptcStep e S g T (γ q.1) (X q.1) q.2) hs).comp
          (measurable_id.prodMk ih)
  intro s
  obtain hΘ | ⟨f, G, hf, hG⟩ := hfc
  swap
  · refine measurable_of_factorsThrough (v := fun ω ↦ (f ω, fun k (i : Fin (s.counts k)) ↦
      dyadicCell (S.level T) (X ω k i))) (hf.prodMk (Measurable.of_eval fun k ↦
        measurable_cells hX _ _ k)) fun ω ω' h ↦ ?_
    rw [hG, hG, show f ω = f ω' from congrArg Prod.fst h]
    exact M.ptcStep_congr e S g T _ s fun k i hi ↦
      congrFun (congrFun (Prod.ext_iff.1 h).2 k) ⟨i, hi⟩
  rcases hs : s.phase with _ | k | _
  · let _ : MeasurableSpace Θ := ⊤
    have _ : DiscreteMeasurableSpace Θ := ⟨fun _ ↦ trivial⟩
    have hθ : Measurable fun ω ↦ M.ptcEstimate (γ ω) (S.level T) (S.radius T) (X ω) s.counts :=
      measurable_of_factorsThrough
        (v := fun ω ϑ ↦ ϑ ∈ M.ptcEstimates (S.level T) (S.radius T) (γ ω) (X ω) s.counts)
        (Measurable.of_eval fun ϑ ↦
          measurableSet_setOfPred.1 (M.measurableSet_mem_ptcEstimates hγ hX ..))
        fun ω ω' h ↦ congrArg Classical.epsilon h
    simp only [ptcStep, hs]
    exact measurable_apply_of_countable (fun θ ↦ hθ (MeasurableSet.of_discrete (s := {θ})))
      (M.measurable_ptcDecide e S g T hγ hX s)
  · simp only [ptcStep, hs, measurable_const]
  · simp only [ptcStep, hs, measurable_const]

variable [MeasurableSingletonClass α]

omit [Fintype α] in
lemma measurable_observedStack [Countable α] {n : ℕ} (k : α) (i : ℕ) :
    Measurable fun h : Fin n → α × ℝ ↦ observedStack h k i := by
  classical
  have hr : Measurable fun (r : Fin n → ℝ) (s : ℕ) ↦ if hs : s < n then r ⟨s, hs⟩ else 0 :=
    Measurable.of_eval fun s ↦ by split_ifs <;> fun_prop
  have h1 (a : Fin n → α) : Measurable fun r : Fin n → ℝ ↦
      observedStack (fun j ↦ (a j, r j)) k i :=
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
      ((StochasticBandits.ScreenCore.measurable_tableOf n fun s ↦
        if hs : s < n then a ⟨s, hs⟩ else Classical.arbitrary α).comp hr))
  have h2 : Measurable fun h : Fin n → α × ℝ ↦
    ((fun j ↦ (h j).2 : Fin n → ℝ), (fun j ↦ (h j).1 : Fin n → α)) := by fun_prop
  exact (measurable_from_prod_countable_left (f := fun q : (Fin n → ℝ) × (Fin n → α) ↦
    observedStack (fun j ↦ (q.2 j, q.1 j)) k i) h1).comp h2

omit [Nonempty Θ] in
lemma measurable_ptcPlay (s : PTCState α) (n : ℕ) :
    Measurable fun h : Fin n → α × ℝ ↦ ptcPlay e s h := by
  classical
  unfold ptcPlay
  rcases s.phase with _ | k | _
  · exact BatchedBandits.measurable_firstArgmax e fun k ↦
      measurable_const.sub (measurable_from_nat.comp (measurable_onlineCount k))
  · exact measurable_const
  · exact (BatchedBandits.measurable_ucbArm e _).comp ((measurable_pairsHist _).comp (by fun_prop))

/-- **The choices of `Plan-Test-Commit` are measurable** for a prior evidence [INC-P018, the remark
after alg:ptc]. -/
lemma measurable_ptcArm {𝒵 : Type*} [MeasurableSpace 𝒵] {P : Θ → Measure 𝒵} {G : 𝒵 → Θ → EReal}
    (hG : IsPriorEvidence P G) (n : ℕ) :
    Measurable fun p : 𝒵 × (Fin n → α × ℝ) ↦ M.ptcArm e S g T (G p.1) p.2 := by
  classical
  have hst (i : ℕ) : Measurable fun p : 𝒵 × (Fin n → α × ℝ) ↦
      M.ptcState e S g T (G p.1) (observedStack p.2) i :=
    M.measurable_ptcState e S g T (fun ϑ ↦ (hG.measurable ϑ).comp measurable_fst)
      (fun k i ↦ (measurable_observedStack k i).comp measurable_snd)
      (hG.finite_or_countable.imp_right fun ⟨f, G', hf, h⟩ ↦
        ⟨fun p ↦ f p.1, G', hf.comp measurable_fst, fun p ↦ h p.1⟩) i
  unfold ptcArm
  by_cases hT : T < S.start
  · simp only [hT, ite_true]
    exact (BatchedBandits.measurable_ucbArm e n).comp ((measurable_pairsHist n).comp measurable_snd)
  simp only [hT, ite_false]
  let Q (i : ℕ) (p : 𝒵 × (Fin n → α × ℝ)) : Prop :=
    (M.ptcState e S g T (G p.1) (observedStack p.2) i).phase ≠ .explore ∨
      ∃ k, onlineCount k p.2 < (M.ptcState e S g T (G p.1) (observedStack p.2) i).counts k
  have hi (i : ℕ) : MeasurableSet {p | Q i p} := by
    have h1 := hst i (MeasurableSet.of_discrete (s := {s | s.phase ≠ .explore}))
    have h2 (k : α) := measurableSet_lt ((measurable_onlineCount k).comp measurable_snd)
      ((Measurable.of_discrete (f := fun s : PTCState α ↦ s.counts k)).comp (hst i))
    convert h1.union (.iUnion h2) using 1
    ext p
    simp [Q]
  have hplay (i : ℕ) : Measurable fun p : 𝒵 × (Fin n → α × ℝ) ↦
      ptcPlay e (M.ptcState e S g T (G p.1) (observedStack p.2) i) p.2 :=
    (measurable_from_prod_countable_left (f := fun q : (Fin n → α × ℝ) × PTCState α ↦
      ptcPlay e q.2 q.1) fun s ↦ measurable_ptcPlay e s n).comp (measurable_snd.prodMk (hst i))
  exact measurable_dite_find hplay hi _

/-- The learner `Plan-Test-Commit` with a prior evidence pulls the arm `ptcArm`. -/
lemma planTestCommit_policy {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] (g : ℕ → ℝ)
    {G : (T : ℕ) → 𝒵 T → Θ → EReal} {P : Θ → Measure (𝒵 T)} (hG : IsPriorEvidence P (G T)) (n : ℕ)
    (p : 𝒵 T × (Fin n → α × ℝ)) : (M.planTestCommit e S g G T).policy n p =
      Measure.dirac (M.ptcArm e S (g T) T (G T p.1) p.2) :=
  PriorDataAlgorithm.ofArms_policy (M.measurable_ptcArm e S (g T) T hG n) p

end StructuredModel

end Incognita.TransferBandits
