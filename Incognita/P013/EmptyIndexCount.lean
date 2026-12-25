/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.P008.Alternative
public import Incognita.P008.ChangeOfMeasure
public import Incognita.P013.RoundedHistory

/-! # P013: two arms whose indices are empty after `m` pulls

The counting argument shared by the proofs of [INC-P013, Propositions `prop:naive` (Steps 2 and 3)
and `prop:grid-barrier` (Steps 4 and 5)]. There are two arms, and an arm pulled more than `m` times
has the index `-∞`, so that the other arm is pulled with probability at least `1/2`
(`inv_two_le_indexPolicyMeasure`). At a round `t ≥ 2 m + 1` one of the two arms has more than `m`
pulls. Hence `N_a + min(N_i, m + 1)` grows by at least `1/2` in expectation at each such round, and
`T - t₀ ≤ 2 E[N_a(T)] + 2 (m + 1) + ∑_t P(D_t)`, with `D_t` the event that the property of the
indices fails at round `t` (`natCast_sub_le_lintegral_onlineKernel`).

The paper bounds the rounds where the arm `i` has few pulls and the other rounds separately; the
function `N_a + min(N_i, m + 1)` does both at once, by induction on the horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {α : Type*} [Fintype α]

/-- With two arms, a sum over the arms has two terms. -/
lemma sum_eq_add_of_card_eq_two {M : Type*} [AddCommMonoid M] (hK : Fintype.card α = 2) {i a : α}
    (hia : i ≠ a) (f : α → M) : ∑ k, f k = f i + f a := by
  classical
  rw [← Finset.eq_univ_of_card ({i, a} : Finset α) (by rw [Finset.card_pair hia, hK]),
    Finset.sum_pair hia]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P013, proof of Proposition `prop:naive`, Step 2] With two arms, when the index of `k` is
`-∞`, the other arm is a maximiser of the index, and it is pulled with probability at least
`1/2`. -/
lemma inv_two_le_indexPolicyMeasure (hK : Fintype.card α = 2) {n : ℕ} (hn : 2 ≤ n) {U : α → EReal}
    {k j : α} (hkj : k ≠ j) (hU : U k = ⊥) : 2⁻¹ ≤ indexPolicyMeasure n U {j} := by
  have hj : j ∈ {k | ∀ b, U b ≤ U k} := fun b ↦ by
    rcases or_iff_not_imp_right.2 (Fintype.eq_of_ne_of_card_eq_two (c := b) hK hkj)
      with rfl | rfl
    · simp [hU]
    · exact le_rfl
  rw [indexPolicyMeasure, dite_eq_right (by omega), uniformOn,
    cond_apply (Set.toFinite _).measurableSet, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hj),
    Measure.count_singleton, mul_one, ENNReal.inv_le_inv]
  refine (measure_mono (Set.subset_univ _)).trans_eq ?_
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, hK]
  rfl

omit [MeasurableSingletonClass α] in
/-- One round of the count: if the next arm has the law `p`, the expectation of
`N_a + min(N_i, m + 1)` grows by `p a`, and by `p i` when `N_i ≤ m`. -/
lemma sum_lintegral_count_snoc_eq (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (m : ℕ) {T : ℕ} (x : Fin T → α × ℝ) {p : α → ℝ≥0∞}
    (hp : ∑ b, p b = 1) :
    ∑ b, (∫⁻ y, ((onlineCount a (Fin.snoc x (b, y) : Fin (T + 1) → α × ℝ) +
        min (onlineCount i (Fin.snoc x (b, y) : Fin (T + 1) → α × ℝ)) (m + 1) : ℕ) : ℝ≥0∞)
          ∂(ν b)) * p b =
      ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞) +
        ((if onlineCount i x ≤ m then p i else 0) + p a) := by
  classical
  rw [sum_eq_add_of_card_eq_two hK hia] at hp ⊢
  simp only [onlineCount_snoc, lintegral_const, measure_univ, mul_one, ite_true, hia, hia.symm,
    ite_false, add_zero]
  generalize onlineCount a x = n
  generalize onlineCount i x = n'
  have h1 : ((n + min n' (m + 1) : ℕ) : ℝ≥0∞) =
      ((n + min n' (m + 1) : ℕ) : ℝ≥0∞) * p i + ((n + min n' (m + 1) : ℕ) : ℝ≥0∞) * p a := by
    rw [← mul_add, hp, mul_one]
  by_cases h : n' ≤ m
  · rw [ite_eq_left h, show min (n' + 1) (m + 1) = min n' (m + 1) + 1 by omega]
    conv_rhs => rw [h1]
    push_cast
    ring
  · rw [ite_eq_right h, show min (n' + 1) (m + 1) = min n' (m + 1) by omega]
    conv_rhs => rw [h1]
    push_cast
    ring

omit [Fintype α] in
/-- The count `N_a + min(N_i, m + 1)` is a measurable function of the history. -/
lemma measurable_count_add_min (i a : α) (m T : ℕ) : Measurable fun x : Fin T → α × ℝ ↦
    ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞) :=
  (measurable_of_countable fun p : ℕ × ℕ ↦ ((p.1 + min p.2 (m + 1) : ℕ) : ℝ≥0∞)).comp
    ((measurable_onlineCount a).prodMk (measurable_onlineCount i))

/-- [INC-P013, proofs of Propositions `prop:naive`, Steps 2 and 3, and `prop:grid-barrier`, Steps 4
and 5] **One round.** At a round `T ≥ 2 m + 1` where, outside the event `D`, an arm is pulled with
probability at least `1/2` when the other one has more than `m` pulls, the expectation of
`N_a + min(N_i, m + 1)` grows by at least `(1 - P(D)) / 2`. -/
lemma lintegral_count_add_inv_two_le (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    (π : TransferAlgorithm α) (ν : Kernel α ℝ) [IsMarkovKernel ν] (s : Source α) {m T : ℕ}
    (hT : 2 * m + 1 ≤ T) (D : Set (Fin T → α × ℝ))
    (hD : ∀ x ∉ D, ∀ k j, k ≠ j → m < onlineCount k x → 2⁻¹ ≤ π.policy T (s, x) {j}) :
    ∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞) ∂(onlineKernel π ν T s) +
        2⁻¹ ≤
      ∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞)
        ∂(onlineKernel π ν (T + 1) s) + 2⁻¹ * onlineKernel π ν T s D := by
  have hpm (b : α) : Measurable fun x ↦ π.policy T (s, x) {b} :=
    ((π.policy T).measurable_coe (measurableSet_singleton b)).comp (by fun_prop)
  have hp (x : Fin T → α × ℝ) : ∑ b, π.policy T (s, x) {b} = 1 := by
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [lintegral_onlineKernel_succ π ν s T (measurable_count_add_min i a m (T + 1))]
  simp_rw [fun x ↦ sum_lintegral_count_snoc_eq hK hia ν m x (hp x)]
  have hgain : Measurable fun x ↦ (if onlineCount i x ≤ m then π.policy T (s, x) {i} else 0) +
      π.policy T (s, x) {a} :=
    (Measurable.ite (measurableSet_le (measurable_onlineCount i) measurable_const) (hpm i)
      measurable_const).add (hpm a)
  rw [lintegral_add_left (measurable_count_add_min i a m T), add_assoc]
  gcongr
  calc 2⁻¹
  _ = ∫⁻ _, 2⁻¹ ∂(onlineKernel π ν T s) := by rw [lintegral_const, measure_univ, mul_one]
  _ ≤ ∫⁻ x, (((if onlineCount i x ≤ m then π.policy T (s, x) {i} else 0) +
      π.policy T (s, x) {a}) + D.indicator (fun _ ↦ 2⁻¹) x) ∂(onlineKernel π ν T s) := by
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact le_add_self
    rw [Set.indicator_of_notMem hx, add_zero]
    by_cases h : onlineCount i x ≤ m
    · have hsum := P002.sum_onlineCount x
      rw [sum_eq_add_of_card_eq_two hK hia] at hsum
      rw [ite_eq_left h]
      exact (hD x hx a i hia.symm (by omega)).trans le_self_add
    · exact (hD x hx i a hia (by omega)).trans le_add_self
  _ ≤ _ := by
    rw [lintegral_add_left hgain]
    gcongr
    exact lintegral_indicator_const_le _ _

/-- [INC-P013, proofs of Propositions `prop:naive`, Steps 2 and 3, and `prop:grid-barrier`, Steps 4
and 5] **The count, given the source.** Let there be two arms `i ≠ a` and `t₀ ≥ 2 m + 1`. Suppose
that at every round `t₀ ≤ t < T`, outside the event `D t`, when an arm has more than `m` pulls the
other one is pulled with probability at least `1/2`. Then
`T - t₀ ≤ 2 E[N_a(T) + min(N_i(T), m + 1)] + ∑_{t₀ ≤ t < T} P(D t)`. -/
lemma natCast_sub_le_lintegral_onlineKernel (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    (π : TransferAlgorithm α) (ν : Kernel α ℝ) [IsMarkovKernel ν] (s : Source α) {m t₀ : ℕ}
    (ht₀ : 2 * m + 1 ≤ t₀) (D : (t : ℕ) → Set (Fin t → α × ℝ)) (T : ℕ)
    (hD : ∀ t, t₀ ≤ t → t < T → ∀ x ∉ D t, ∀ k j, k ≠ j → m < onlineCount k x →
      2⁻¹ ≤ π.policy t (s, x) {j}) :
    ((T - t₀ : ℕ) : ℝ≥0∞) ≤
      2 * ∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞)
        ∂(onlineKernel π ν T s) + ∑ t ∈ Finset.Ico t₀ T, onlineKernel π ν t s (D t) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rcases lt_or_ge T t₀ with hT | hT
    · simp [show T + 1 - t₀ = 0 by omega]
    have hstep := lintegral_count_add_inv_two_le hK hia π ν s (ht₀.trans hT) (D T)
      (hD T hT T.lt_succ_self)
    replace ih := ih fun t h1 h2 ↦ hD t h1 (h2.trans T.lt_succ_self)
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [show T + 1 - t₀ = T - t₀ + 1 by omega, Finset.sum_Ico_succ_top hT, Nat.cast_succ]
    calc ((T - t₀ : ℕ) : ℝ≥0∞) + 1
    _ ≤ 2 * ∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞)
          ∂(onlineKernel π ν T s) + ∑ t ∈ Finset.Ico t₀ T, onlineKernel π ν t s (D t) + 1 := by
      gcongr
    _ = 2 * (∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞)
          ∂(onlineKernel π ν T s) + 2⁻¹) + ∑ t ∈ Finset.Ico t₀ T, onlineKernel π ν t s (D t) := by
      rw [mul_add, h2]
      ring
    _ ≤ 2 * (∫⁻ x, ((onlineCount a x + min (onlineCount i x) (m + 1) : ℕ) : ℝ≥0∞)
          ∂(onlineKernel π ν (T + 1) s) + 2⁻¹ * onlineKernel π ν T s (D T)) +
        ∑ t ∈ Finset.Ico t₀ T, onlineKernel π ν t s (D t) := by gcongr
    _ = _ := by
      rw [mul_add, ← mul_assoc, h2, one_mul]
      ring

/-- [INC-P013, proofs of Propositions `prop:naive`, Steps 2 and 3, and `prop:grid-barrier`, Steps 4
and 5] The count of `natCast_sub_le_lintegral_onlineKernel` for the pulls of `a` alone:
`T - t₀ ≤ 2 (E[N_a(T)] + m + 1) + ∑_{t₀ ≤ t < T} P(D t)`. -/
lemma natCast_sub_le_lintegral_onlineCount (hK : Fintype.card α = 2) {i a : α} (hia : i ≠ a)
    (π : TransferAlgorithm α) (ν : Kernel α ℝ) [IsMarkovKernel ν] (s : Source α) {m t₀ : ℕ}
    (ht₀ : 2 * m + 1 ≤ t₀) (D : (t : ℕ) → Set (Fin t → α × ℝ)) (T : ℕ)
    (hD : ∀ t, t₀ ≤ t → t < T → ∀ x ∉ D t, ∀ k j, k ≠ j → m < onlineCount k x →
      2⁻¹ ≤ π.policy t (s, x) {j}) :
    ((T - t₀ : ℕ) : ℝ≥0∞) ≤
      2 * (∫⁻ x, (onlineCount a x : ℝ≥0∞) ∂(onlineKernel π ν T s) + (m + 1 : ℕ)) +
        ∑ t ∈ Finset.Ico t₀ T, onlineKernel π ν t s (D t) := by
  refine (natCast_sub_le_lintegral_onlineKernel hK hia π ν s ht₀ D T hD).trans ?_
  gcongr
  calc _ ≤ ∫⁻ x, ((onlineCount a x : ℝ≥0∞) + (m + 1 : ℕ)) ∂(onlineKernel π ν T s) := by
        refine lintegral_mono fun x ↦ ?_
        rw [← Nat.cast_add]
        exact Nat.cast_le.2 (Nat.add_le_add_left (min_le_right _ _) _)
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

omit [Fintype α] in
/-- [INC-P013, proofs of Propositions `prop:naive` and `prop:grid-barrier`, last lines] A learner
that pulls a suboptimal arm at least `ε T` times in expectation, for all large `T`, on a pair of
`I`, is not consistent on `I`. -/
lemma not_isConsistentOnSizes_of_eventually_le [Finite α] {I : Set (Kernel α ℝ × Kernel α ℝ)}
    {N' : ℕ → α → ℕ} {π : TransferAlgorithm α} {ν ν' : Kernel α ℝ} (hI : (ν, ν') ∈ I)
    [IsMarkovKernel ν] [IsMarkovKernel ν'] {i a : α} (hμ : (ν a)[id] < (ν i)[id]) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ᶠ T : ℕ in atTop, ENNReal.ofReal (ε * T) ≤
      ∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν π T)) :
    ¬ IsConsistentOnSizes I N' π := by
  intro hcons
  have hlim := hcons ν ν' hI a (hμ.trans_le (P008.integral_id_le_bestMean ν i)) 1 one_pos
  obtain ⟨T, hT, hTε, hT0⟩ :=
    (h.and ((hlim.eventually_lt_const hε).and (eventually_gt_atTop 0))).exists
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  rw [P008.lintegral_onlineCount_eq_ofReal, ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)] at hT
  rw [Real.rpow_one, div_lt_iff₀ hT0'] at hTε
  linarith

end Incognita.P013
