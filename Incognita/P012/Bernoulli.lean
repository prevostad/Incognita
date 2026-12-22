/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.InfoModel
public import Incognita.P012.BoundaryRegret
public import Incognita.P012.Witnesses

/-! # P012, Corollary `cor:bernoulli` and Lemma `lem:kinf-ber`: the Bernoulli class `Θ_B`

Proofs of the frozen statements of [INC-P012, Lemma `lem:kinf-ber` and Corollary `cor:bernoulli`],
each with exactly the type of `Incognita.Statements.P012.<name>`:

* `klBer_continuousOn_monotone`, `kinf_bernoulli_eq_klBer` (`lem:kinf-ber`): from LMLExplore's
  lemmas on `klBer` and [INC-P006, Proposition `prop:kinf`(iv)];
* `bernoulli_constants`: `C_∂(θ) = C(θ) = ∑_{b ≠ a} Δ_b / kl(m_b, m⋆)` on `Θ_B`;
* `bernoulli_regret_lower` (i), `bernoulli_regret_lower_one` (ii), `bernoulli_hy` (iii).

As in the paper, the instances used are `θ` with the mean of one sub-optimal arm `b` moved to `m⋆`
(the alternative at the boundary) or near `m⋆` (the instances `λ^±`): they are
`bernoulliBandit (Function.update p b q)`. In item (ii), the weights `E_θ[N_b(t_ℓ)] / log t_ℓ` are
shown to satisfy the constraints of `C(θ)` up to a factor `c < 1`, instead of summing the lower
bounds of the counts. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

/-! ### `lem:kinf-ber` -/

/-- [INC-P012, Lemma `lem:kinf-ber`(i)] For `p' ∈ (0, 1)`, `q ↦ kl(p', q)` is continuous on
`(0, 1)`, non-increasing on `(0, p']` and non-decreasing on `[p', 1)`. -/
theorem klBer_continuousOn_monotone {p' : ℝ}
    (hp' : p' ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (LMLExplore.klBer p') (Set.Ioo 0 1) ∧
      AntitoneOn (LMLExplore.klBer p') (Set.Ioc 0 p') ∧
      MonotoneOn (LMLExplore.klBer p') (Set.Ico p' 1) := by
  have hp := Set.Ioo_subset_Icc_self hp'
  exact ⟨LMLExplore.continuousOn_klBer.comp (f := fun q : ℝ ↦ (p', q)) (by fun_prop)
      fun q hq ↦ ⟨hp, hq⟩,
    (LMLExplore.strictAntiOn_klBer hp).antitoneOn.mono Set.Ioc_subset_Icc_self,
    (LMLExplore.monotoneOn_klBer p').mono Set.Ico_subset_Ici_self⟩

/-- [INC-P012, Lemma `lem:kinf-ber`(ii)] If `0 < p < m < 1`, then `𝒦_inf(Ber(p), m) = kl(p, m)`: a
case of [INC-P006, Proposition `prop:kinf`(iv)]. The hypothesis `0 < p` is not used; it is named
`_hp`. -/
theorem kinf_bernoulli_eq_klBer {p : unitInterval} {m : ℝ}
    (_hp : 0 < (p : ℝ)) (hpm : (p : ℝ) < m) (hm : m < 1) :
    LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) m = LMLExplore.klBer p m :=
  dInf_unitLaws_bernoulliMeasure hpm.le hm

/-! ### Bernoulli instances with one mean moved -/

section Instances

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] in
/-- The largest mean of a Bernoulli instance is the mean of its best arm `a`. -/
lemma iSup_meanVec_bernoulliBandit [Finite α] {p : α → I} {a : α} (ha : ∀ b ≠ a, (p b : ℝ) < p a) :
    ⨆ c, meanVec (bernoulliBandit p) c = p a := by
  have hm (b : α) : meanVec (bernoulliBandit p) b = p b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
  · rw [hm]
    rcases eq_or_ne b a with rfl | hb
    exacts [le_rfl, (ha b hb).le]
  · rw [← hm a]
    exact le_ciSup (Finite.bddAbove_range _) a

/-- A Bernoulli instance with means in `(0, 1)` and unique maximiser `a` is in `Θ_B`, with optimal
arm `a`. -/
lemma mem_bernoulliClass_and_bestArm_eq {p : α → I} (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1)
    {a : α} (ha : ∀ b ≠ a, (p b : ℝ) < p a) :
    bernoulliBandit p ∈ bernoulliClass α ∧ bestArm (bernoulliBandit p) = a := by
  refine ⟨⟨p, hp, ⟨a, ha⟩, rfl⟩, bestArm_eq_of_forall_gap_pos fun b hb ↦ ?_⟩
  have h : gap (bernoulliBandit p) b =
      (⨆ c, meanVec (bernoulliBandit p) c) - meanVec (bernoulliBandit p) b := rfl
  rw [h, iSup_meanVec_bernoulliBandit ha, meanVec,
    LMLExplore.Bandits.integral_id_bernoulliBandit]
  exact sub_pos.2 (ha b hb)

variable [DecidableEq α]

/-- [INC-P012, proof of Corollary `cor:bernoulli`, Step 3] Moving the mean of a sub-optimal arm `b`
to `q ∈ (0, 1)` gives an instance of `Θ_B`, with optimal arm `a` if `q < m⋆` and `b` if
`q > m⋆`. -/
lemma update_mem_bernoulliClass {p : α → I} (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α}
    (ha : ∀ b ≠ a, (p b : ℝ) < p a) {b : α} (hb : b ≠ a) {q : I} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (hqa : (q : ℝ) ≠ p a) :
    bernoulliBandit (Function.update p b q) ∈ bernoulliClass α ∧
      bestArm (bernoulliBandit (Function.update p b q)) = if (q : ℝ) < p a then a else b := by
  refine mem_bernoulliClass_and_bestArm_eq (fun c ↦ ?_) fun c hc ↦ ?_
  · rcases eq_or_ne c b with rfl | hcb
    · simpa using ⟨hq0, hq1⟩
    · simpa [Function.update_of_ne hcb] using hp c
  · split_ifs at hc ⊢ with h
    · rw [Function.update_of_ne hb.symm]
      rcases eq_or_ne c b with rfl | hcb
      · simpa using h
      · simpa [Function.update_of_ne hcb] using ha c hc
    · rw [Function.update_self, Function.update_of_ne hc]
      have hlt : (p a : ℝ) < q := lt_of_le_of_ne (not_lt.1 h) hqa.symm
      rcases eq_or_ne c a with rfl | hca
      exacts [hlt, (ha c hca).trans hlt]

omit [Fintype α] [Nonempty α] in
/-- Two Bernoulli instances that differ at the arm `b` only: the divergence at each arm. -/
lemma klDiv_bernoulliBandit_update [Countable α] (p : α → I) (b : α) (q : I) (c : α) :
    klDiv (bernoulliBandit p c) (bernoulliBandit (Function.update p b q) c) =
      if c = b then LMLExplore.klBer (p b) q else 0 := by
  split_ifs with h
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- **The alternative at the boundary** [INC-P012, proof of Corollary `cor:bernoulli`, Step 3]: for
`θ ∈ Θ_B` with means `p` and optimal arm `a`, the instance `θ` with the mean of `b ≠ a` moved to
`m⋆ = p_a` is in `∂Λ(θ)`, through the means `m⋆ ± s`. -/
lemma update_mem_boundaryAlternatives {p : α → I} (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α}
    (ha : ∀ b ≠ a, (p b : ℝ) < p a) {b : α} (hb : b ≠ a) :
    bernoulliBandit (Function.update p b (p a)) ∈
      boundaryAlternatives (bernoulliClass α) (bernoulliBandit p) := by
  have hba := (mem_bernoulliClass_and_bestArm_eq hp ha).2
  have hoff (q : I) : bernoulliBandit (Function.update p b q) a = bernoulliBandit p a := by
    simp [Function.update_of_ne hb.symm]
  have hcont (c : α) : ContinuousAt (LMLExplore.klBer (p c)) (p a) :=
    (klBer_continuousOn_monotone (hp c)).1.continuousAt (Ioo_mem_nhds (hp a).1 (hp a).2)
  have hfin : LMLExplore.klBer (p b) (p a) ≠ ∞ := LMLExplore.klBer_ne_top (hp a)
  refine ⟨fun c ↦ ?_, by rw [hba, hoff], fun c ↦ ?_, fun δ hδ ↦ ?_⟩
  · rw [LMLExplore.Bandits.bernoulliBandit_apply]
    exact bernoulliMeasure_mem_unitLaws _
  · rw [klDiv_bernoulliBandit_update]
    split_ifs
    exacts [hfin, ENNReal.zero_ne_top]
  have h1 : ∀ᶠ q in 𝓝 (p a : ℝ), LMLExplore.klBer (p a) q ≤ ENNReal.ofReal δ :=
    ((hcont a).eventually_lt continuousAt_const (by
      simpa [LMLExplore.klBer_self] using hδ)).mono fun _ h ↦ h.le
  have h2 : ∀ᶠ q in 𝓝 (p a : ℝ), LMLExplore.klBer (p b) q ≤
      LMLExplore.klBer (p b) (p a) + ENNReal.ofReal δ :=
    ((hcont b).eventually_lt continuousAt_const
      (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hδ).ne')).mono fun _ h ↦ h.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨s, hs0, hs1, hs2, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s < p a ∧ s < 1 - p a ∧ s < ε := by
    obtain ⟨s, h0, h⟩ := exists_between (lt_min (hp a).1 (lt_min (sub_pos.2 (hp a).2) hε))
    simp only [lt_min_iff] at h
    exact ⟨s, h0, h.1, h.2.1, h.2.2⟩
  obtain ⟨qm, hqm⟩ : ∃ q : I, (q : ℝ) = p a - s :=
    ⟨⟨_, by linarith, by linarith [(hp a).2]⟩, rfl⟩
  obtain ⟨qp, hqp⟩ : ∃ q : I, (q : ℝ) = p a + s :=
    ⟨⟨_, by linarith [(hp a).1], by linarith⟩, rfl⟩
  have hm := update_mem_bernoulliClass hp ha hb (q := qm) (by linarith) (by linarith [(hp a).2])
    (by linarith)
  have hp' := update_mem_bernoulliClass hp ha hb (q := qp) (by linarith [(hp a).1]) (by linarith)
    (by linarith)
  rw [ite_eq_left (by linarith)] at hm
  rw [ite_eq_right (by linarith)] at hp'
  have key (q : I) (hq : dist (q : ℝ) (p a) < ε) (c : α) :
      klDiv (bernoulliBandit (Function.update p b (p a)) c)
          (bernoulliBandit (Function.update p b q) c) ≤ ENNReal.ofReal δ ∧
        klDiv (bernoulliBandit p c) (bernoulliBandit (Function.update p b q) c) ≤
          klDiv (bernoulliBandit p c) (bernoulliBandit (Function.update p b (p a)) c) +
            ENNReal.ofReal δ := by
    rcases eq_or_ne c b with rfl | hcb
    · simpa using hball hq
    · simp [Function.update_of_ne hcb]
  refine ⟨_, hm.1, _, hp'.1, by rw [hba, hoff], by rw [hba, hoff], by rw [hba, hm.2],
    by rwa [hba, hp'.2], ?_⟩
  rintro ρ (rfl | rfl) c
  · refine key qm ?_ c
    rwa [Real.dist_eq, hqm, sub_sub_cancel_left, abs_neg, abs_of_pos hs0]
  · refine key qp ?_ c
    rwa [Real.dist_eq, hqp, add_sub_cancel_left, abs_of_pos hs0]

omit [DecidableEq α] in
/-- [INC-P012, proof of Corollary `cor:bernoulli`, Step 2] A confusing instance `λ` of `θ ∈ Θ_B` has
an arm `c ≠ a⋆(θ)`, its optimal arm, with `KL(θ_c, λ_c) ≥ kl(m_c, m⋆)`. -/
lemma exists_klBer_le_klDiv_of_mem_confusing {p : α → I}
    (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α} (ha : ∀ b ≠ a, (p b : ℝ) < p a)
    {l : Kernel α ℝ} (hl : l ∈ confusing (bernoulliClass α) (bernoulliBandit p)) :
    ∃ c ≠ a, LMLExplore.klBer (p c) (p a) ≤ klDiv (bernoulliBandit p c) (l c) := by
  have hba := (mem_bernoulliClass_and_bestArm_eq hp ha).2
  have hne := bestArm_ne_of_mem_confusing hl
  obtain ⟨⟨⟨q, hq, ⟨c, hc⟩, rfl⟩, hla⟩, -⟩ := hl
  rw [hba, (mem_bernoulliClass_and_bestArm_eq hq hc).2] at hne
  have hqa : (q a : ℝ) = p a := by
    rw [hba] at hla
    have h := congrArg (fun μ : Measure ℝ ↦ μ[id]) hla
    simpa only [LMLExplore.Bandits.integral_id_bernoulliBandit] using h
  refine ⟨c, hne, ?_⟩
  have h1 := ha c hne
  have h2 := hc a hne.symm
  rw [hqa] at h2
  rw [LMLExplore.Bandits.bernoulliBandit_apply, LMLExplore.Bandits.bernoulliBandit_apply,
    LMLExplore.klDiv_bernoulliMeasure one_ne_zero]
  exact LMLExplore.monotoneOn_klBer _ h1.le (h1.trans h2).le h2.le

end Instances

/-! ### `cor:bernoulli` -/

/-- `kl(m_b, m⋆) > 0` for a sub-optimal arm `b` of an instance of `Θ_B`. -/
private lemma klBer_ne_zero_of_lt {p q : I} (hpq : (p : ℝ) < q) : LMLExplore.klBer p q ≠ 0 :=
  fun h ↦ hpq.ne ((LMLExplore.klBer_eq_zero_iff p.property q.property).1 h)

/-- [INC-P012, Corollary `cor:bernoulli`, the class and the constants] `Θ_B` satisfies Assumption
`ass:class`, and `C_∂(θ) = C(θ) = ∑_{b ≠ a⋆(θ)} Δ_b(θ) / kl(m_b(θ), m⋆(θ))` for `θ ∈ Θ_B`. -/
theorem bernoulli_constants {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Incognita.BatchedBandits.IsStructuredClass (Incognita.BatchedBandits.bernoulliClass α) ∧
      ∀ θ ∈ Incognita.BatchedBandits.bernoulliClass α,
        Incognita.BatchedBandits.boundaryConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ =
            Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ ∧
          Incognita.BatchedBandits.structuredConstant
              (Incognita.BatchedBandits.bernoulliClass α) θ =
            ∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
              LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                (⨆ c, Incognita.BatchedBandits.meanVec θ c) := by
  refine ⟨isStructuredClass_bernoulliClass, ?_⟩
  rintro θ ⟨p, hp, ⟨a, ha⟩, rfl⟩
  obtain ⟨hθ, hba⟩ := mem_bernoulliClass_and_bestArm_eq hp ha
  have hm (b : α) : meanVec (bernoulliBandit p) b = p b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  rw [iSup_meanVec_bernoulliBandit ha, hba]
  simp only [hm]
  set S := ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (gap (bernoulliBandit p) b) /
    LMLExplore.klBer (p b) (p a)
  have hkl (b : α) : LMLExplore.klBer (p b) (p a) ≠ ∞ := LMLExplore.klBer_ne_top (hp a)
  -- Step 2: the weights `1 / kl(m_b, m⋆)` satisfy the constraints of `C(θ)`
  have hle : structuredConstant (bernoulliClass α) (bernoulliBandit p) ≤ S := by
    refine (iInf₂_le (fun b ↦ if b = a then 0 else (LMLExplore.klBer (p b) (p a))⁻¹)
      fun l hl ↦ ?_).trans_eq ?_
    · obtain ⟨c, hca, hc⟩ := exists_klBer_le_klDiv_of_mem_confusing hp ha hl
      calc (1 : ℝ≥0∞) = (LMLExplore.klBer (p c) (p a))⁻¹ * LMLExplore.klBer (p c) (p a) :=
            (ENNReal.inv_mul_cancel (klBer_ne_zero_of_lt (ha c hca)) (hkl c)).symm
        _ ≤ (if c = a then 0 else (LMLExplore.klBer (p c) (p a))⁻¹) *
              klDiv (bernoulliBandit p c) (l c) := by
            rw [ite_eq_right hca]
            gcongr
        _ ≤ _ := Finset.single_le_sum (f := fun b ↦
              (if b = a then 0 else (LMLExplore.klBer (p b) (p a))⁻¹) *
                klDiv (bernoulliBandit p b) (l b)) (fun _ _ ↦ zero_le) (Finset.mem_univ c)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      dsimp only
      rw [ite_eq_left rfl, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hb), div_eq_mul_inv, mul_comm]
  -- Step 3: the alternatives at the boundary bound the weights of `C_∂(θ)` from below
  have hge : S ≤ boundaryConstant (bernoulliClass α) (bernoulliBandit p) := by
    refine le_iInf₂ fun η hη ↦ ?_
    refine (Finset.sum_le_sum fun b hb ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset a _))
    have h1 := hη _ (update_mem_boundaryAlternatives hp ha (Finset.ne_of_mem_erase hb))
    simp only [klDiv_bernoulliBandit_update, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    refine ENNReal.div_le_of_le_mul ?_
    calc ENNReal.ofReal (gap (bernoulliBandit p) b)
        = 1 * ENNReal.ofReal (gap (bernoulliBandit p) b) := (one_mul _).symm
      _ ≤ (η b * LMLExplore.klBer (p b) (p a)) * ENNReal.ofReal (gap (bernoulliBandit p) b) := by
          gcongr
      _ = _ := by ring
  -- Step 4
  have hmid := boundary_le_structured isStructuredClass_bernoulliClass hθ
  exact ⟨le_antisymm hmid (hle.trans hge), le_antisymm hle (hge.trans hmid)⟩

/-- [INC-P012, Corollary `cor:bernoulli`(i)] On a grid with ratio limit `x > 1`, every learner
batched on it and consistent at its batch ends on `Θ_B` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C(θ)` for `θ ∈ Θ_B`, with a `liminf` if its counts are
logarithmic: `thm:boundary`, as `C_∂(θ) = C(θ)`. -/
theorem bernoulli_regret_lower {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.bernoulliClass α))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant
        (Incognita.BatchedBandits.bernoulliClass α) θ ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ((∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) →
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant
          (Incognita.BatchedBandits.bernoulliClass α) θ ≤
        Filter.liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
            Real.log (g.t ℓ))) Filter.atTop) := by
  obtain ⟨hS, hC⟩ := bernoulli_constants (α := α)
  rw [← (hC θ hθ).1]
  exact ⟨regret_limsup_boundary hS g hx hg alg hb hc θ hθ,
    regret_liminf_boundary hS g hx hg alg hb hc θ hθ⟩

/-- [INC-P012, proof of Corollary `cor:bernoulli`, Step 6] The count of a sub-optimal arm `b` of
`θ ∈ Θ_B`, for a learner batched on a grid and consistent at its batch ends on `Θ_B`:
`liminf_ℓ kl(m_b, m⋆) E_θ[N_b(t_ℓ)] / log t_ℓ ≥ 1`, by `one_batch_ahead` for `θ` with the mean of
`b` moved to `q > m⋆`, and `q → m⋆`. -/
lemma one_le_liminf_klBer_mul_count {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (bernoulliClass α)) {p : α → I}
    (hp : ∀ b, 0 < (p b : ℝ) ∧ (p b : ℝ) < 1) {a : α} (ha : ∀ b ≠ a, (p b : ℝ) < p a) {b : α}
    (hba : b ≠ a) :
    1 ≤ liminf (fun ℓ : ℕ ↦ LMLExplore.klBer (p b) (p a) *
      (ENNReal.ofReal (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (bernoulliBandit p)))) /
          ENNReal.ofReal (Real.log (g.t ℓ)))) atTop := by
  obtain ⟨hθ, hbest⟩ := mem_bernoulliClass_and_bestArm_eq hp ha
  set n : ℕ → ℝ := fun ℓ ↦ ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit (bernoulliBandit p)))
  rw [ENNReal.liminf_const_mul_of_ne_top (LMLExplore.klBer_ne_top (hp a))]
  set A := liminf (fun ℓ : ℕ ↦ ENNReal.ofReal (n ℓ) / ENNReal.ofReal (Real.log (g.t ℓ))) atTop
  have hlim : Tendsto (fun q : ℝ ↦ LMLExplore.klBer (p b) q * A) (𝓝[>] (p a : ℝ))
      (𝓝 (LMLExplore.klBer (p b) (p a) * A)) :=
    ENNReal.Tendsto.mul_const
      (((klBer_continuousOn_monotone (hp b)).1.continuousAt
        (Ioo_mem_nhds (hp a).1 (hp a).2)).tendsto.mono_left nhdsWithin_le_nhds)
      (Or.inl (klBer_ne_zero_of_lt (ha b hba)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (hp a).2] with q hq
  -- the instance `λ⁺`, with the mean `q > m⋆` at `b`
  have hq0 : 0 < q := (hp a).1.trans hq.1
  obtain ⟨q', rfl⟩ : ∃ q' : I, (q' : ℝ) = q := ⟨⟨q, hq0.le, hq.2.le⟩, rfl⟩
  have hl := update_mem_bernoulliClass hp ha hba hq0 hq.2 hq.1.ne'
  rw [ite_eq_right (not_lt.2 hq.1.le)] at hl
  have h := one_batch_ahead isStructuredClass_bernoulliClass g alg hb hc (bernoulliBandit p) hθ hl.1
    (by rwa [hl.2, hbest])
  simp only [klDiv_bernoulliBandit_update, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [← ENNReal.liminf_const_mul_of_ne_top (LMLExplore.klBer_ne_top ⟨hq0, hq.2⟩)]
  refine h.trans (liminf_le_liminf (Eventually.of_forall fun ℓ ↦ ?_))
  rw [mul_comm (ENNReal.ofReal _), mul_div_assoc]
  exact mul_le_mul_right (ENNReal.div_le_div_left
    (ENNReal.ofReal_le_ofReal (g.logEnd_monotone (Nat.le_succ ℓ))) _) _

/-- [INC-P012, Corollary `cor:bernoulli`(ii)] On a grid with ratio limit `x = 1`, every learner
batched on it and consistent at its batch ends on `Θ_B` satisfies
`liminf_ℓ R_θ(t_ℓ) / log t_ℓ ≥ C(θ)` for `θ ∈ Θ_B`. The ratio limit is not used (the bound holds on
every grid); its hypothesis is named `_hg`. -/
theorem bernoulli_regret_lower_one {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.bernoulliClass α))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass α) :
    Incognita.BatchedBandits.structuredConstant (Incognita.BatchedBandits.bernoulliClass α) θ ≤
      Filter.liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := hθ
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc1 ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have hev : ∀ᶠ ℓ in atTop, ∀ b, b ≠ a → c < LMLExplore.klBer (p b) (p a) *
      (ENNReal.ofReal (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (bernoulliBandit p)))) /
          ENNReal.ofReal (Real.log (g.t ℓ))) := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = a
    · exact Eventually.of_forall fun _ h ↦ absurd hba h
    · exact (eventually_lt_of_lt_liminf (hc1.trans_le
        (one_le_liminf_klBer_mul_count g alg hb hc hp ha hba))).mono fun _ h _ ↦ h
  filter_upwards [hev, eventually_ge_atTop 1] with ℓ hℓ hℓ1
  refine mul_structuredConstant_le (fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (L := Real.log (g.t ℓ)) (g.logEnd_pos hℓ1) (hc1.trans ENNReal.one_lt_top).ne fun l hl ↦ ?_
  obtain ⟨b, hba, hbl⟩ := exists_klBer_le_klDiv_of_mem_confusing hp ha hl
  refine (hℓ b hba).le.trans ?_
  rw [← mul_div_assoc, mul_comm]
  gcongr
  exact (mul_le_mul_right hbl _).trans (Finset.single_le_sum (f := fun b ↦
    ENNReal.ofReal (∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (bernoulliBandit p)))) *
        klDiv (bernoulliBandit p b) (l b)) (fun _ _ ↦ zero_le) (Finset.mem_univ b))

/-- [INC-P012, Corollary `cor:bernoulli`(iii)] HY of [INC-P000] with its default parameters belongs
to `𝓜_0`, and on every grid with ratio limit `x ≥ 1` it is consistent at the batch ends on `Θ_B`,
with `lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² C(θ)` for `θ ∈ Θ_B`: [INC-P000, Theorem `thm:main`], as
`𝒦_inf(Ber(m_b), m⋆) = kl(m_b, m⋆)`. -/
theorem bernoulli_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 ≤ x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ) g
            (Incognita.BatchedBandits.bernoulliClass α) ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Incognita.BatchedBandits.bernoulliClass α →
            Filter.Tendsto (fun ℓ : ℕ ↦
                ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                    ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                      ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy 1 2 g)
                        (Learning.Environment.bandit θ))) /
                    Real.log (g.t ℓ)))
              Filter.atTop (nhds (ENNReal.ofReal (x ^ 2) *
                Incognita.BatchedBandits.structuredConstant
                  (Incognita.BatchedBandits.bernoulliClass α) θ)) := by
  have hK : 2 ≤ Fintype.card α := Fintype.one_lt_card
  obtain ⟨hS, hC⟩ := bernoulli_constants (α := α)
  refine ⟨Incognita.P000.hy_infoModel_zero hK zero_le_one le_rfl, fun g x hx hg ↦
    ⟨(Incognita.P000.hy_isConsistent hK g hx hg zero_le_one le_rfl).mono hS.1, fun θ _ hθ ↦ ?_⟩⟩
  have h := ENNReal.tendsto_ofReal
    (Incognita.P000.hy_tendsto_regret hK g hx hg zero_le_one le_rfl θ (hS.1 hθ))
  convert h using 2
  rw [(hC θ hθ).2, ENNReal.ofReal_mul (sq_nonneg x)]
  congr 1
  obtain ⟨p, hp, ⟨a, ha⟩, rfl⟩ := hθ
  have hba := (mem_bernoulliClass_and_bestArm_eq hp ha).2
  have hsup : ⨆ b, ∫ y, id y ∂(bernoulliBandit p b) = p a := iSup_meanVec_bernoulliBandit ha
  have hset : Finset.univ.filter (fun c ↦ 0 < gap (bernoulliBandit p) c) =
      Finset.univ.erase a := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨fun h h' ↦ ?_, fun h ↦ ?_⟩
    · rw [h', ← hba, gap_bestArm] at h
      exact h.false
    · rw [gap, hsup, LMLExplore.Bandits.integral_id_bernoulliBandit]
      exact sub_pos.2 (ha c h)
  rw [hba, hset, ENNReal.ofReal_sum_of_nonneg fun b _ ↦ div_nonneg gap_nonneg ENNReal.toReal_nonneg,
    iSup_meanVec_bernoulliBandit ha, hsup]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hlt := ha b (Finset.ne_of_mem_erase hb)
  have htop : LMLExplore.klBer (p b) (p a) ≠ ∞ := LMLExplore.klBer_ne_top (hp a)
  rw [LMLExplore.Bandits.bernoulliBandit_apply, kinf_bernoulli_eq_klBer (hp b).1 hlt (hp a).2,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (klBer_ne_zero_of_lt hlt) htop),
    ENNReal.ofReal_toReal htop, meanVec, LMLExplore.Bandits.integral_id_bernoulliBandit]

end Incognita.P012
