/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourMono
public import Incognita.P017.LeaderPolicy
public import Incognita.P017.SpiderPayoff

/-! # Payoffs of the policies that follow a weighted leader

The competitors of our proof of [INC-P017, Lemma `lem:optspider`]
(`Incognita.P017.OptSpider`), which are not those of the paper. Copies of the arms of the local
game, indexed by a finite set `β` with a map `f : β → α` and played by the policy that follows the
leader (`Incognita.P017.LeaderPolicy`), give a limit policy on `α` when the rewards of the copies of
an arm `a` are added, with a sign `ε_a`, and their clocks are added (`exists_isLimitPolicy_merge`).

The payoff is bilinear in the rewards and the clocks: it depends only on the numbers
`J_{ab} = E[∫_0^1 χ_a dω_b]` (`localPayoff_eq_sum`), which are explicit for the policy that follows
the leader up to its symmetries (`exists_leader_matrix`). The mean over the shifts of a group
structure of `β` removes what is unknown, and gives a lower bound of the optimal payoff for all
integer weights (`slope_le_of_forall_localPayoff_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame Incognita.P001

section Merge

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Merging arms**: from a limit policy on the arms `β`, a map `f : β → α` and signs `ε_a = ±1`,
the rewards `ε_a ∑_{f(l) = a} χ_l` and the clocks `∑_{f(l) = a} ω_l` are those of a limit policy
on the arms `α`. -/
lemma exists_isLimitPolicy_merge {Q : Measure (Omega β)} (hQ : IsLimitPolicy β Q) (f : β → α)
    {ε : α → ℝ} (hε : ∀ a, ε a ^ 2 = 1) :
    ∃ Φ : Omega β → Omega α, Measurable Φ ∧ IsLimitPolicy α (Q.map Φ) ∧
      (∀ ω s a, (Φ ω).1 s a = ε a * ∑ l with f l = a, ω.1 s l) ∧
      ∀ ω s a, (Φ ω).2 s a = ∑ l with f l = a, ω.2 s l := by
  have := hQ.isProbabilityMeasure
  let g : (β → ℝ) × (β → ℝ) → (α → ℝ) × (α → ℝ) := fun p ↦
    (fun a ↦ ε a * ∑ l with f l = a, p.1 l, fun a ↦ ∑ l with f l = a, p.2 l)
  have hg : Continuous g := by simp only [g]; fun_prop
  let Φ : Omega β → Omega α := fun ω ↦
    (⟨fun s a ↦ ε a * ∑ l with f l = a, ω.1 s l, by fun_prop⟩,
      ⟨fun s a ↦ ∑ l with f l = a, ω.2 s l, by fun_prop⟩)
  have hc : ∀ r, Measurable fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r) := fun r ↦
    hg.measurable.comp (measurable_coord β r)
  have hΦ : Measurable Φ := (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hc t).fst).prodMk
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hc t).snd)
  have hF : ∀ r s : I, r ≤ s → Measurable[filtration β s] fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r) :=
    fun r s hrs ↦ hg.measurable.comp (((Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord β t).stronglyMeasurable) r).measurable).mono
        ((filtration β).mono hrs) le_rfl)
  -- the merged rewards are linear combinations of the rewards
  let h : α → β → ℝ := fun a l ↦ if f l = a then ε a else 0
  have hh : ∀ ω t a, (Φ ω).1 t a = ∑ l, h a l * ω.1 t l := fun ω t a ↦ by
    simp [Φ, h, Finset.mul_sum, Finset.sum_filter]
  have hlin := martingale_linear_and_sq_sub hQ
  refine ⟨Φ, hΦ, ⟨inferInstance, ?_, fun a ↦ ?_, fun a b ↦ ?_⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  · refine (ae_map_iff hΦ.aemeasurable (measurableSet_setOf_mem_allocations α)).2
      (hQ.ae_mem.mono fun ω ⟨h0, hmono, hz, hsum⟩ ↦ ⟨?_, fun a s t hst ↦ ?_, ?_, fun t ↦ ?_⟩)
    · funext a; simp [Φ, h0]
    · exact Finset.sum_le_sum fun l _ ↦ hmono l hst
    · funext a; simp [Φ, hz]
    · rw [← hsum t]; exact Finset.sum_fiberwise _ _ _
  · refine martingale_map_of_martingale_comp hΦ hF
      (fun t ↦ stronglyMeasurable_comp_coord (g := fun p ↦ p.1 a) (by fun_prop) t) ?_
    simp only [hh]
    exact (hlin (h a)).1
  · refine martingale_map_of_martingale_comp hΦ hF (fun t ↦ ?_) ?_
    · by_cases hab : a = b
      · simpa [hab] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 b * p.1 b - p.2 b) (by fun_prop) t
      · simpa [hab] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 a * p.1 b) (by fun_prop) t
    · -- polarization
      convert (((hlin (h a + h b)).2.sub (hlin (h a)).2).sub (hlin (h b)).2).smul (1 / 2) using 1
      funext t ω
      have h1 : (if a = b then (Φ ω).2 t a else 0) = ∑ l, h a l * h b l * ω.2 t l := by
        by_cases hab : a = b
        · subst hab
          simp [Φ, h, Finset.sum_filter, ← sq, hε]
        · rw [ite_eq_right hab]
          refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
          simp only [h]
          split_ifs with h2 h3 <;> simp_all
      have h2 : ∑ l, (h a + h b) l ^ 2 * ω.2 t l = ∑ l, h a l ^ 2 * ω.2 t l +
          ∑ l, h b l ^ 2 * ω.2 t l + 2 * ∑ l, h a l * h b l * ω.2 t l := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.add_apply]; ring
      have h3 : ∑ l, (h a + h b) l * ω.1 t l = ∑ l, h a l * ω.1 t l + ∑ l, h b l * ω.1 t l := by
        simp [add_mul, Finset.sum_add_distrib]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [h1, h2, h3, hh, hh]
      ring

end Merge

section Matrix

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)}

omit [DecidableEq α] in
private lemma isFiniteMeasure_clockMeasure {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) (j : α) :
    IsFiniteMeasure (clockMeasure τ j) :=
  ⟨by rw [clockMeasure_univ hτ]; exact ENNReal.ofReal_lt_top⟩

/-- The integral of a reward against a clock is integrable. -/
lemma integrable_integral_reward_clock (hR : IsLimitPolicy α R) (l j : α) :
    Integrable (fun p : Omega α ↦ ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 j) R := by
  have := hR.isProbabilityMeasure
  obtain ⟨t, h0, h1, hmono, hmesh⟩ := exists_grid (zero_le_one : (0 : I) ≤ 1)
  have hm : AEStronglyMeasurable
      (fun p : Omega α ↦ ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 j) R := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n p ↦ ∑ i ∈ Finset.range (n + 1),
      p.1 (t n i) l * (p.2 (t n (i + 1)) j - p.2 (t n i) j)) (fun n ↦ ?_)
      (hR.ae_mem.mono fun p hp ↦ ?_)
    · exact (by fun_prop : Continuous fun p : Omega α ↦ ∑ i ∈ Finset.range (n + 1),
        p.1 (t n i) l * (p.2 (t n (i + 1)) j - p.2 (t n i) j)).measurable.aestronglyMeasurable
    · have := isFiniteMeasure_clockMeasure hp.2 j
      refine (tendsto_sum_mul_measureReal_Ioc (clockMeasure p.2 j) (f := fun s ↦ p.1 s l)
        (by fun_prop) h0 h1 hmono hmesh).congr fun n ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [measureReal_def, clockMeasure_Ioc (hp.2.1 j), ENNReal.toReal_ofReal
        (sub_nonneg.2 (hp.2.1 j (hmono n (Nat.le_succ i))))]
  refine (integrable_reward_prod hR l 1).norm.integral_prod_left.mono' hm
    (hR.ae_mem.mono fun p hp ↦ (norm_integral_le_integral_norm _).trans ?_)
  have hle : clockMeasure p.2 j ≤ volume := by
    rw [← sum_clockMeasure hp.2]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rw [sum_apply]
    exact Finset.single_le_sum (f := fun j ↦ clockMeasure p.2 j s) (fun _ _ ↦ bot_le)
      (Finset.mem_univ j)
  exact integral_mono_measure (Measure.restrict_mono le_rfl hle)
    (ae_of_all _ fun s ↦ norm_nonneg _) (((by fun_prop : Continuous fun s ↦
      ‖p.1 s l‖).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self)

/-- The payoff at the horizon `1` is a bilinear form in the rewards and the clocks. -/
lemma localPayoff_eq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : α → E)
    (hR : IsLimitPolicy α R) : localPayoff v 1 R = ∑ b, ∑ a, ⟪v a, v b⟫_ℝ *
      ∫ p, ∫ s in Set.Ioc 0 1, p.1 s a ∂clockMeasure p.2 b ∂R := by
  have hJ := integrable_integral_reward_clock hR
  have hrhs : ∫ p, ∑ b, ∑ a, ⟪v a, v b⟫_ℝ * ∫ s in Set.Ioc 0 1, p.1 s a ∂clockMeasure p.2 b ∂R =
      ∑ b, ∑ a, ⟪v a, v b⟫_ℝ * ∫ p, ∫ s in Set.Ioc 0 1, p.1 s a ∂clockMeasure p.2 b ∂R := by
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦ (hJ a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun a _ ↦ (hJ a b).const_mul _]
    exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
  rw [← hrhs]
  refine integral_congr_ae (hR.ae_mem.mono fun p hp ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  have := isFiniteMeasure_clockMeasure hp.2 b
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ ↦ ((by fun_prop : Continuous fun s ↦
    ⟪v a, v b⟫_ℝ * p.1 s a).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    simp only [sum_inner, real_inner_smul_left, mul_comm])

/-- The integrals of a reward against the clocks have the sum `E[∫_0^1 χ_l ds] = 0`. -/
lemma sum_integral_reward_clock_eq_zero (hR : IsLimitPolicy α R) (l : α) :
    ∑ i, ∫ p, ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 i ∂R = 0 := by
  have := hR.isProbabilityMeasure
  rw [← integral_finsetSum _ fun i _ ↦ integrable_integral_reward_clock hR l i,
    integral_congr_ae (g := fun p ↦ ∫ s in Set.Ioc 0 1, p.1 s l) (hR.ae_mem.mono fun p hp ↦
      sum_setIntegral_clock_eq hp.2 (F := fun s ↦ p.1 s l) (by fun_prop)
        (fun i ↦ ae_of_all _ fun s ↦ rfl) 1),
    integral_integral_swap (f := fun (p : Omega α) (s : I) ↦ p.1 s l)
      (integrable_reward_prod hR l 1)]
  simp [integral_coord_eq_zero hR]

/-- **The matrix of the policy that follows the leader**: `E[∫_0^1 χ_l dω_i] = M_i + 1{l = i} P_i`
with `∑_i P_i = ∫_0^1 √(2 s / π) ds` and `|β| ∑_i M_i = -∫_0^1 √(2 s / π) ds`. -/
lemma exists_leader_matrix (β : Type*) [Fintype β] [Nontrivial β] [DecidableEq β] :
    ∃ Q : Measure (Omega β), IsLimitPolicy β Q ∧ ∃ M P : β → ℝ,
      (∀ l i, ∫ p, ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 i ∂Q =
        M i + if l = i then P i else 0) ∧
      ∑ i, P i = ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi) ∧
      Fintype.card β * ∑ i, M i = -∫ s in (0 : ℝ)..1, √(2 * s / Real.pi) := by
  obtain ⟨Q, hQ, hform⟩ := exists_isLimitPolicy_leader_form β
  refine ⟨Q, hQ, ?_⟩
  have := hQ.isProbabilityMeasure
  have hJ := integrable_integral_reward_clock hQ
  obtain ⟨X, hXc, hX, hXi, hXm⟩ := exists_spider_dist (w := fun _ : β ↦ (1 : ℝ)) (θ := 1)
    (fun j ↦ (exists_ne j).imp fun k hk ↦ ⟨hk.symm, one_ne_zero⟩) hQ one_ne_zero
    (hform.mono fun p hp ↦ ⟨fun s ↦ (hp.1 s).imp fun j h ↦ ⟨one_ne_zero, by simpa using h⟩,
      fun j ↦ (hp.2 j).mono fun s h ↦ ⟨one_ne_zero, by simpa using h⟩⟩)
  have hXq : ∀ x j m q, 0 ≤ q → (∀ l, x l = m + if l = j then q else 0) → X x = q :=
    fun x j m q hq h ↦ by simpa using hX x j m q one_ne_zero hq (by simpa using h)
  choose k hk using fun i : β ↦ exists_ne i
  set J : β → β → ℝ := fun l i ↦ ∫ p, ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 i ∂Q with hJdef
  -- the arms behind have the same reward
  have hoff : ∀ l i, l ≠ i → J l i = J (k i) i := fun l i hl ↦ by
    refine integral_congr_ae (hform.mono fun p hp ↦ integral_congr_ae (ae_restrict_of_ae
      ((hp.2 i).mono fun s ⟨m, q, _, h⟩ ↦ ?_)))
    dsimp only
    rw [h, h, ite_eq_right hl, ite_eq_right (hk i)]
  have hP : ∑ i, (J i i - J (k i) i) = ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi) := by
    have h1 : ∑ i, (J i i - J (k i) i) = ∫ p : Omega β, (∫ s in Set.Ioc 0 1, X (p.1 s)) ∂Q := by
      have hi : ∀ i, Integrable (fun p : Omega β ↦ ∫ s in Set.Ioc 0 1, p.1 s i ∂clockMeasure p.2 i -
          ∫ s in Set.Ioc 0 1, p.1 s (k i) ∂clockMeasure p.2 i) Q := fun i ↦
        (hJ i i).sub (hJ (k i) i)
      refine (Finset.sum_congr rfl fun i _ ↦ (integral_sub (hJ i i) (hJ (k i) i)).symm).trans
        ((integral_finsetSum _ fun i _ ↦ hi i).symm.trans (integral_congr_ae ?_))
      filter_upwards [hform, hQ.ae_mem] with p hp hp2
      rw [← sum_setIntegral_clock_eq hp2.2 (f := fun i s ↦ p.1 s i - p.1 s (k i))
        (F := fun s ↦ X (p.1 s)) (hXc.comp p.1.continuous)
        (fun i ↦ (hp.2 i).mono fun s ⟨m, q, hq, h⟩ ↦ ?_) 1]
      · refine Finset.sum_congr rfl fun i _ ↦ (integral_sub ?_ ?_).symm <;>
        · have := isFiniteMeasure_clockMeasure hp2.2 i
          exact (Continuous.integrableOn_Icc (a := 0) (b := 1) (by fun_prop)).mono_set
            Set.Ioc_subset_Icc_self
      · rw [hXq _ i m q hq.le h, h, h, ite_eq_left rfl, ite_eq_right (hk i)]
        ring
    rw [h1, integral_integral_swap (f := fun (p : Omega β) (s : I) ↦ X (p.1 s)) (hXi 1)]
    simp only [(hXm _).2]
    exact setIntegral_Ioc_unitInterval (fun s ↦ √(2 * s / Real.pi)) 1
  have hsum : ∑ i, ∑ l, J l i = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ ↦ sum_integral_reward_clock_eq_zero hQ l
  have hmat : ∀ l i, J l i = J (k i) i + if l = i then J i i - J (k i) i else 0 := fun l i ↦ by
    split_ifs with h
    · rw [h]; ring
    · rw [hoff l i h, add_zero]
  refine ⟨fun i ↦ J (k i) i, fun i ↦ J i i - J (k i) i, hmat, hP, ?_⟩
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ hmat l i] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  linarith

end Matrix

section Slope

variable {α : Type*} [Fintype α] [DecidableEq α] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {v : α → E}

/-- **The weighted leaders are competitors**: if no limit policy has a payoff larger than
`Υ ∫_0^1 √(2 s / π) ds`, then for all copies `f : β → α` of the arms and all signs `ε`,
`|β| ∑_i ε_{f(i)} |v_{f(i)}|² - ⟨∑_i ε_{f(i)} v_{f(i)}, ∑_i v_{f(i)}⟩ ≤ |β|² Υ`. -/
lemma slope_le_of_forall_localPayoff_le {Υ : ℝ} (hmax : ∀ R' : Measure (Omega α),
      IsLimitPolicy α R' → localPayoff v 1 R' ≤ Υ * ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi))
    {β : Type*} [AddCommGroup β] [Fintype β] [Nontrivial β] (f : β → α) {ε : α → ℝ}
    (hε : ∀ a, ε a ^ 2 = 1) :
    Fintype.card β * ∑ i, ε (f i) * ‖v (f i)‖ ^ 2 -
      ⟪∑ i, ε (f i) • v (f i), ∑ i, v (f i)⟫_ℝ ≤ (Fintype.card β : ℝ) ^ 2 * Υ := by
  classical
  obtain ⟨Q, hQ, M, P, hJ, hP, hM⟩ := exists_leader_matrix β
  set G := ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi)
  have hG : 0 < G := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun s : ℝ ↦ √(2 * s / Real.pi)).intervalIntegrable _ _)
    (fun s hs ↦ Real.sqrt_pos.2 (by have := hs.1; positivity)) one_pos
  have hfib : ∀ (g : β → α) (F : α → β → ℝ), ∑ a, ∑ l with g l = a, F a l = ∑ l, F (g l) l :=
    fun g F ↦ by
      rw [← Finset.sum_fiberwise Finset.univ g fun l ↦ F (g l) l]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l hl ↦ by
        rw [(Finset.mem_filter.1 hl).2]
  let c : β → β → ℝ := fun x y ↦ ε (f x) * ⟪v (f x), v (f y)⟫_ℝ
  -- the payoff of the policy that merges the copies shifted by `t`
  have hpay : ∀ t : β, ∑ i, ∑ l, c (l + t) (i + t) * (M i + if l = i then P i else 0) ≤ Υ * G :=
    fun t ↦ by
      obtain ⟨Φ, hΦ, hR, hΦ₁, hΦ₂⟩ := exists_isLimitPolicy_merge hQ (fun i ↦ f (i + t)) hε
      refine le_trans (le_of_eq ?_) (hmax _ hR)
      have hentry : ∀ a b, ∫ p, ∫ s in Set.Ioc 0 1, p.1 s a ∂clockMeasure p.2 b ∂(Q.map Φ) =
          ∑ i with f (i + t) = b, ∑ l with f (l + t) = a,
            ε a * (M i + if l = i then P i else 0) := fun a b ↦ by
        have hi := integrable_integral_reward_clock hQ
        rw [integral_map hΦ.aemeasurable
          (integrable_integral_reward_clock hR a b).aestronglyMeasurable]
        have hrhs : ∫ p, ∑ i with f (i + t) = b, ∑ l with f (l + t) = a,
            ε a * ∫ s in Set.Ioc 0 1, p.1 s l ∂clockMeasure p.2 i ∂Q =
            ∑ i with f (i + t) = b, ∑ l with f (l + t) = a,
              ε a * (M i + if l = i then P i else 0) := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
            (hi l i).const_mul _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ (hi l i).const_mul _]
          exact Finset.sum_congr rfl fun l _ ↦ (integral_const_mul _ _).trans (by rw [hJ])
        rw [← hrhs]
        refine integral_congr_ae (hQ.ae_mem.mono fun p hp ↦ ?_)
        have hfin := isFiniteMeasure_clockMeasure hp.2
        have hmono : Monotone fun s ↦ (Φ p).2 s b := fun s s' hs ↦ by
          simp only [hΦ₂]; exact Finset.sum_le_sum fun l _ ↦ hp.2.1 l hs
        have hcl : clockMeasure (Φ p).2 b = ∑ i with f (i + t) = b, clockMeasure p.2 i := by
          refine (Measure.ext_of_Icc _ _ fun x y hxy ↦ ?_).symm
          rw [sum_apply, clockMeasure_Icc hmono]
          simp only [clockMeasure_Icc (hp.2.1 _), hΦ₂]
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.2 (hp.2.1 j hxy),
            Finset.sum_sub_distrib]
        have hint : ∀ {F : I → ℝ}, Continuous F → ∀ i,
            Integrable F ((clockMeasure p.2 i).restrict (Set.Ioc 0 1)) := fun hF i ↦
          (hF.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
        have hres : (∑ i with f (i + t) = b, clockMeasure p.2 i).restrict (Set.Ioc 0 1) =
            ∑ i with f (i + t) = b, (clockMeasure p.2 i).restrict (Set.Ioc 0 1) := by
          simp only [← Measure.restrictₗ_apply, map_sum]
        simp only [hΦ₁, hcl, hres]
        rw [integral_finsetSum_measure fun i _ ↦ hint (by fun_prop) i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hint (by fun_prop) i,
          Finset.mul_sum]
      rw [localPayoff_eq_sum v hR]
      simp only [hentry, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm, hfib (fun i ↦ f (i + t)) fun b i ↦
        ∑ a, ∑ l with f (l + t) = a, ⟪v a, v b⟫_ℝ * (ε a * (M i + if l = i then P i else 0))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfib (fun l ↦ f (l + t)) fun a l ↦
        ⟪v a, v (f (i + t))⟫_ℝ * (ε a * (M i + if l = i then P i else 0))]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [c]; ring
  -- the mean over the shifts
  have hA : ∀ i, ∑ t, ∑ l, c (l + t) (i + t) =
      ⟪∑ i, ε (f i) • v (f i), ∑ i, v (f i)⟫_ℝ := fun i ↦
    calc ∑ t, ∑ l, c (l + t) (i + t) = ∑ t, ∑ x, c x (i + t) := Finset.sum_congr rfl fun t _ ↦
          Equiv.sum_comp (Equiv.addRight t) fun x ↦ c x (i + t)
      _ = ∑ y, ∑ x, c x y := Equiv.sum_comp (Equiv.addLeft i) fun y ↦ ∑ x, c x y
      _ = _ := by
        rw [inner_sum]
        simp only [c, sum_inner, real_inner_smul_left]
  have hB : ∀ i, ∑ t, c (i + t) (i + t) = ∑ i, ε (f i) * ‖v (f i)‖ ^ 2 := fun i ↦
    (Equiv.sum_comp (Equiv.addLeft i) fun x ↦ c x x).trans (by simp [c])
  have htot := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpay t
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ show ∑ t, ∑ l, c (l + t) (i + t) *
      (M i + if l = i then P i else 0) = ⟪∑ i, ε (f i) • v (f i), ∑ i, v (f i)⟫_ℝ * M i +
        (∑ i, ε (f i) * ‖v (f i)‖ ^ 2) * P i by
      rw [← hA i, ← hB i, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP] at htot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hn : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ hG
  have h1 := mul_le_mul_of_nonneg_left htot hn.le
  set A := ⟪∑ i, ε (f i) • v (f i), ∑ i, v (f i)⟫_ℝ
  linear_combination h1 - A * hM

end Slope

end Incognita.P017
