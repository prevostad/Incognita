/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.SequentialLearning.AlgorithmMixture
public import Incognita.P019.GuardGain
public import Incognita.P019.Planning
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # P019, `thm:schedule`: the transfer along an admissible schedule

`schedule_transfer` [INC-P019, Theorem `thm:schedule`]: the learner `Lift` with an admissible
schedule pulls a sub-optimal arm `a` at most `(C_a + o(1)) λ_t` times in expectation.

* On each run, the count of `a` is at most its largest target, plus the number of rounds of the
  periods whose leader can be wrong (`pullCount_le_of_forall_le`).
* The targets are the planned numbers, except if a test fails at some level `j`; then they are at
  most `V_{A³ j}` (`eventually_target_le_or`). The planned number of level `j` is at most
  `(C_a + o(1)) j` (`eventually_numDuels_mul_le`), and the failures have a finite total price
  (`summable_failures`).
* The leader of the period `k` is wrong with probability `o(1 / s_{k+1})`
  (`eventually_stop_mul_wrongLeader_le`), so these rounds are `o(log t)` in expectation.
* The expectation under the learner, a mixture over the seeds, is at most that of a bound valid on
  every run for given seeds and stacks (`lintegral_pullCount_lift_le`, by Kuhn's theorem).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology Finset

namespace Incognita.P019

/-! ### The count of an arm on a run -/

/-- [INC-P019, proof of Theorem `thm:schedule`, Step 1] If, at the rounds `n₀ ≤ n < t` outside `B`
where `a` is pulled, its count is at most `w`, then its count at `t` is at most `n₀ + w + 1` plus
the number of rounds of `B`. -/
lemma pullCount_le_of_forall_le {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α} {a : α} {ω : Ω}
    {w : ℝ≥0∞} {B : Set ℕ} {n₀ t : ℕ} (h : ∀ n, n₀ ≤ n → n < t → A n ω = a → n ∉ B →
      (pullCount A a n ω : ℝ≥0∞) ≤ w) :
    (pullCount A a t ω : ℝ≥0∞) ≤ n₀ + (w + 1) + ∑ n ∈ Finset.Ico n₀ t, B.indicator 1 n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases lt_or_ge t n₀ with ht | ht
    · have h1 : pullCount A a (t + 1) ω ≤ n₀ := (pullCount_le a _ ω).trans ht
      exact (Nat.cast_le.2 h1).trans (le_add_right (le_add_right le_rfl))
    · have ih := ih fun n h1 h2 ↦ h n h1 (by omega)
      rw [Finset.sum_Ico_succ_top ht, pullCount_add_one]
      by_cases ha : A t ω = a
      · simp only [ha, ite_true, Nat.cast_add, Nat.cast_one]
        by_cases hB : t ∈ B
        · rw [Set.indicator_of_mem hB, Pi.one_apply, ← add_assoc]
          gcongr
        · calc (pullCount A a t ω : ℝ≥0∞) + 1 ≤ w + 1 := by gcongr; exact h t ht (by omega) ha hB
            _ ≤ n₀ + (w + 1) := le_add_self
            _ ≤ _ := le_add_right le_rfl
      · simp only [ha, ite_false, add_zero]
        refine ih.trans ?_
        gcongr
        exact le_add_right le_rfl

/-- [INC-P019, proof of Theorem `thm:schedule`] A bound on the count of `a` that holds on every run
of `Lift` with given seeds and stacks gives a bound on its expectation: the seeds and the stacks are
independent, with the laws `seedLaw` and `streamMeasure ν`. -/
lemma lintegral_pullCount_lift_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ} (e : Fin K ≃ α)
    (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (Ψ : TwoSampleStatistic) (D : LiftSchedule)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (t : ℕ)
    {Φ : Lift.Seed α × (ℕ → α → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (h : ∀ (p : Lift.Seed α × (ℕ → α → ℝ)) (ω : ℕ → Round Unit α ℝ),
      (∀ n, IT.action n ω = Lift.next e box β₀ Ψ D p.1 n (IT.hist n ω)) →
      (∀ n, IT.feedback n ω = p.2 (pullCount IT.action (IT.action n ω) n ω) (IT.action n ω)) →
        (pullCount IT.action a t ω : ℝ≥0∞) ≤ Φ p) :
    ∫⁻ ω, (pullCount IT.action a t ω : ℝ≥0∞)
      ∂(trajMeasure (lift e box β₀ Ψ D) (Environment.bandit ν)) ≤
        ∫⁻ p, Φ p ∂((Lift.seedLaw α).prod (streamMeasure ν)) := by
  have hf : Measurable fun h : Hist Unit α ℝ t ↦ (pullCount' t h a : ℝ≥0∞) :=
    measurable_from_nat.comp (measurable_pullCount' t a)
  have hk := (lintegral_hist_mixture (Lift.seedLaw α) (Lift.seeded e box β₀ Ψ D)
    (Lift.measurable_seeded_policy e box β₀ Ψ D) (Environment.bandit ν) t hf).2
  have hc (ω : ℕ → Round Unit α ℝ) : pullCount IT.action a t ω = pullCount' t (IT.hist t ω) a :=
    pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)
  simp only [← hc] at hk
  rw [lift, hk, lintegral_prod _ hΦ.aemeasurable]
  refine lintegral_mono fun u ↦ ?_
  have hseq := IT.isAlgEnvSeq_trajMeasure (Lift.seeded e box β₀ Ψ D u) (Environment.bandit ν)
  rw [hseq.lintegral_pullCount_eq_arrayMeasure _ ν a t]
  have hrun := (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit (Lift.seeded e box β₀ Ψ D u)
    ν).action_ae_all_eq_deterministic
  refine (lintegral_mono_ae (g := fun ω : ArrayModel.ProbSpace α ℝ ↦ Φ (u, ω.2)) ?_).trans_eq
    (measurePreserving_snd.lintegral_comp (f := fun x ↦ Φ (u, x))
      (hΦ.comp measurable_prodMk_left))
  filter_upwards [hrun] with ω hω
  exact h (u, ω.2) (fun n ↦ ⟨(), ArrayModel.action (Lift.seeded e box β₀ Ψ D u) n ω,
    ArrayModel.reward (Lift.seeded e box β₀ Ψ D u) n ω⟩) hω
    fun n ↦ congrFun (ArrayModel.reward_eq (Lift.seeded e box β₀ Ψ D u) n) ω

/-! ### Periods -/

section Schedule

variable {K : ℕ} {g : Grid K} {D : LiftSchedule}

/-- After the decision end `s_k`, the period is at least `k`. -/
lemma period_spec (hD : D.IsSchedule g) {k n : ℕ} (hk : 1 ≤ k) (h : D.stop k ≤ n) :
    k ≤ D.period n ∧ D.stop (D.period n) ≤ n ∧ n < D.stop (D.period n + 1) := by
  have h1 : k ≤ D.period n :=
    Nat.le_findGreatest (P := fun k ↦ 1 ≤ k ∧ D.stop k ≤ n) ((hD.lt_stop hk).le.trans h) ⟨hk, h⟩
  exact ⟨h1, (hD.period_eq_iff (hk.trans h1)).1 rfl⟩

/-- [INC-P019, proof of Theorem `thm:schedule`, Step 5] `log t ≤ 2 λ_t` for `t` large. -/
lemma eventually_log_le_level (hD : D.IsSchedule g) {β₀ : ℝ} (hadm : D.IsAdmissible K β₀) :
    ∀ᶠ t : ℕ in atTop, Real.log t ≤ 2 * D.level t := by
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((hadm.2 1 one_pos).and (eventually_ge_atTop 1))
  have hk1 := (hk₁ k₁ le_rfl).2
  filter_upwards [eventually_ge_atTop (D.stop k₁)] with t ht
  obtain ⟨h1, h2, h3⟩ := period_spec hD hk1 ht
  obtain ⟨h4, h5⟩ := hk₁ _ h1
  have h6 := (hD.conf_mem _ h5).2
  have h7 := hD.lt_stop h5
  have h8 : (D.testLevel (D.period t) : ℝ) ≤ D.level t := by
    exact_mod_cast (hD.testLevel_le _ h5).trans (hD.level_mono _ _ (by omega) h2)
  have h9 : Real.log t ≤ Real.log (D.stop (D.period t + 2)) := by
    refine Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) ?_
    exact_mod_cast h3.le.trans (hD.stop_lt _ (by omega)).le
  have h10 : (0 : ℝ) ≤ D.testLevel (D.period t) := Nat.cast_nonneg _
  nlinarith

end Schedule

/-! ### The price of a test -/

/-- [INC-P019, proof of Theorem `thm:schedule`, Step 4] The planned number of samples of level `j`
is at most `L j` for `j` large, for every `L > C_a`. -/
lemma eventually_numDuels_mul_le {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    {box : Algorithm Unit (Fin 2) ℝ} {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {a : α} {L : ℝ} (hL : boxConstant box ν a < ENNReal.ofReal L) :
    ∀ᶠ j : ℕ in atTop,
      Lift.numDuels β₀ j * (Lift.maxExpectedCost box β₀ ν j a + 3) ≤ L * j := by
  have := Fintype.ofFinite α
  obtain ⟨L', hL'0, hL', hLL⟩ := ENNReal.lt_iff_exists_real_btwn.1 hL
  have hLL' : L' < L := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL'0).1 hLL
  have hexp (j : ℕ) : Real.exp (Lift.beta β₀ j) ≤ Lift.duelLength β₀ j := Nat.le_ceil _
  have hT : Tendsto (Lift.duelLength β₀) atTop atTop := tendsto_natCast_atTop_iff.1
    (tendsto_atTop_mono hexp (Real.tendsto_exp_atTop.comp (tendsto_beta β₀)))
  have hcost : ∀ᶠ j : ℕ in atTop, ∀ o, gap ν o = 0 →
      Lift.expectedCost box β₀ ν j a o ≤ L' * (Lift.beta β₀ j + 1) := by
    refine eventually_all.2 fun o ↦ eventually_imp_distrib_left.2 fun ho ↦ ?_
    have h1 : boxRate box (ν a) (ν o) < ENNReal.ofReal L' :=
      (le_iSup₂ (f := fun o (_ : o ∈ {o | gap ν o = 0}) ↦ boxRate box (ν a) (ν o)) o ho).trans_lt
        hL'
    filter_upwards [hT.eventually (eventually_lt_of_limsup_lt h1)] with j hj
    have h3 : (3 : ℝ) ≤ Lift.duelLength β₀ j := by exact_mod_cast Lift.three_le_duelLength hβ₀ j
    have hlog : 0 < Real.log (Lift.duelLength β₀ j) := Real.log_pos (by linarith)
    have h4 : Real.log (Lift.duelLength β₀ j) ≤ Lift.beta β₀ j + 1 := by
      refine (Real.log_le_log (by linarith) (duelLength_le_two_mul_exp hβ₀ j)).trans ?_
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      linarith [Real.log_two_lt_d9]
    have h5 := (ENNReal.ofReal_lt_ofReal_iff'.1 hj).1
    exact ((div_lt_iff₀ hlog).1 h5).le.trans (mul_le_mul_of_nonneg_left h4 hL'0)
  -- the two factors of `m_j (ξ̄_j + 3)`, divided by `j`
  have hη : Tendsto (Lift.eta β₀) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp (tendsto_beta β₀)
  have hlim : Tendsto (fun j ↦ (1 + 2 * Lift.eta β₀ j) * (L' + (L' + 3) / Lift.beta β₀ j)) atTop
      (𝓝 ((1 + 2 * 0) * (L' + 0))) :=
    ((hη.const_mul 2).const_add 1).mul (((tendsto_beta β₀).const_div_atTop (L' + 3)).const_add L')
  have hδ : 0 < (L - L') / 4 := by linarith
  have hδ' : 0 < (L - L') / 4 / (L' + 1) := by positivity
  filter_upwards [hcost, hlim.eventually_le_const (show (1 + 2 * 0) * (L' + 0) < (L + L') / 2 by
      linarith), eventually_beta_le_mul_rpow β₀ hδ' one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((L' + 3) / ((L - L') / 4))] with j h1 h2 h3 h4
  have hb := one_le_beta hβ₀ j
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hmax : Lift.maxExpectedCost box β₀ ν j a ≤ L' * (Lift.beta β₀ j + 1) := by
    obtain ⟨o, ho, h⟩ := Lift.exists_maxExpectedCost_eq box β₀ ν (gap_bestArm (ν := ν)) j a
    exact h.trans_le (h1 o ho)
  have hm : (Lift.numDuels β₀ j : ℝ) ≤ (1 + 2 * Lift.eta β₀ j) * (j / Lift.beta β₀ j) + 1 :=
    (Nat.ceil_lt_add_one (by have := (eta_mem hβ₀ j).1; positivity)).le
  rw [Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h3
  rw [div_le_iff₀ hδ] at h4
  calc Lift.numDuels β₀ j * (Lift.maxExpectedCost box β₀ ν j a + 3)
    _ ≤ Lift.numDuels β₀ j * (L' * Lift.beta β₀ j + (L' + 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ ((1 + 2 * Lift.eta β₀ j) * (j / Lift.beta β₀ j) + 1) *
        (L' * Lift.beta β₀ j + (L' + 3)) := by gcongr
    _ = (1 + 2 * Lift.eta β₀ j) * (L' + (L' + 3) / Lift.beta β₀ j) * j +
        L' * Lift.beta β₀ j + (L' + 3) := by field_simp; ring
    _ ≤ (L + L') / 2 * j + (L - L') / 4 * j + (L - L') / 4 * j :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2 hj0) (by linarith)) (by linarith)
    _ = L * j := by ring

/-! ### The failures -/

section Runs

variable {F : Set (Measure ℝ)} {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] {box : Algorithm Unit (Fin 2) ℝ} {β₀ : ℝ}
  {g : Grid (Fintype.card α)} {D : LiftSchedule} {Ψ : TwoSampleStatistic} {ν : Kernel α ℝ}
  [IsMarkovKernel ν] {B₄ : ℕ → Set (Lift.Seed α × (α → ℕ → ℝ))}

omit [DecidableEq α] [Nonempty α] in
/-- [INC-P019, Definition `def:bad`] The event `ℬ⁴_j`, with a choice of the constants of (G1); its
price is finite by `gain_summable`. -/
lemma exists_guardFailure (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀) (hν : ν ∈ productClass (fun _ ↦ F))
    (hΨ : (Ψ = 0 ∧ ∀ k, 1 ≤ k → D.conf k = 0) ∨ (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨
      IsStrongGuard F Ψ) : ∃ B₄ : ℕ → Set (Lift.Seed α × (α → ℕ → ℝ)),
    (∀ A : ℕ, 1 ≤ A → Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real {p | (p.1, fun a i ↦ p.2 i a) ∈ B₄ j}) ∧
    ((Ψ = 0 ∧ (∀ k, 1 ≤ k → D.conf k = 0) ∧ ∀ j, B₄ j = ∅) ∨
      (((IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ) ∧
        ∃ b : α → α → ℝ, (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
          (IsStrongGuard F Ψ →
            LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧
          ∀ j, B₄ j = Lift.guardFailure box β₀ Ψ ν b j)) := by
  rcases hΨ with ⟨h1, h2⟩ | hΨ
  · exact ⟨fun _ ↦ ∅, fun _ _ ↦ by simp [summable_zero], Or.inl ⟨h1, h2, fun _ ↦ rfl⟩⟩
  have hguard : IsGuard F Ψ := hΨ.elim And.left IsStrongGuard.toIsGuard
  have hb (c o : α) : ∃ b : ℝ, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) b ∧
      (IsStrongGuard F Ψ →
        LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal b) := by
    by_cases hco : 0 < gap ν c ∧ gap ν o = 0
    · have hmo : ⨆ i, (ν i)[id] = (ν o)[id] := sub_eq_zero.1 hco.2
      have hlt : (ν c)[id] < (ν o)[id] := (sub_lt_sub_iff_left _).1 (hco.2.trans_lt hco.1)
      by_cases hs : IsStrongGuard F Ψ
      · obtain ⟨b, h1, h2⟩ := hs.detects_gt _ (hν c) _ (hν o) hlt
        exact ⟨b, fun _ _ ↦ ⟨h2, fun _ ↦ hmo ▸ h1⟩⟩
      · obtain ⟨b, h⟩ := hguard.detects _ (hν c) _ (hν o) hlt
        exact ⟨b, fun _ _ ↦ ⟨h, fun h' ↦ absurd h' hs⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hco⟩
  choose b hb using hb
  exact ⟨_, fun A hA ↦ gain_summable hF hK hbox hβ₀ Ψ hguard ν hν b hb hA,
    Or.inr ⟨hΨ, b, hb, fun _ ↦ rfl⟩⟩

omit [DecidableEq α] in
/-- [INC-P019, proof of Theorem `thm:schedule`, Step 3] The failures have a finite total price. -/
lemma summable_failures (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀)
    (hν : ν ∈ productClass (fun _ ↦ F)) {A : ℕ} (hA : 1 ≤ A)
    (h4 : Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real {p | (p.1, fun a i ↦ p.2 i a) ∈ B₄ j}) :
    Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      ((Lift.seedLaw α).prod (streamMeasure ν)).real {p | (p.1, fun a i ↦ p.2 i a) ∈
        Lift.wrongVote e box β₀ ν j ∪ Lift.wrongVerdicts box β₀ ν j ∪
          Lift.atypicalCost box β₀ ν j ∪ B₄ j} := by
  set P := (Lift.seedLaw α).prod (streamMeasure ν)
  have h3 : Summable fun j : ℕ ↦ (Lift.maxSamples β₀ (A * j) : ℝ) *
      (P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν j} +
        P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVerdicts box β₀ ν j} +
        P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.atypicalCost box β₀ ν j}) := by
    refine summable_maxSamples_mul hβ₀ hA (C := 2 * (Fintype.card α : ℝ) ^ 2 + 1) one_pos
      (show (0 : ℝ) < 1 / 3 by norm_num) ?_
    filter_upwards [errors hF hK e hbox hβ₀ ν hν, eventually_ge_atTop 1] with j ⟨h1, h2, h3⟩ hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hpow : (j : ℝ) ^ (1 / 3 : ℝ) ≤ j :=
      (Real.rpow_le_rpow_of_exponent_le hj' (by norm_num)).trans_eq (Real.rpow_one _)
    have hη := (eta_mem hβ₀ j).1
    have e1 : Real.exp (-(3 * j / 2)) ≤ Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-((1 + Lift.eta β₀ j / 4) * j)) ≤ Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hj2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj'
    rw [abs_of_nonneg (by positivity), neg_one_mul]
    calc _ ≤ (Fintype.card α : ℝ) ^ 2 * Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) +
          (Fintype.card α : ℝ) ^ 2 * Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) +
          Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) :=
        add_le_add (add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))) h3
      _ = (2 * (Fintype.card α : ℝ) ^ 2 + 1) * 1 * Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) (h3.add h4)
  rw [← mul_add]
  gcongr
  have hU (S T : Set (Lift.Seed α × (α → ℕ → ℝ))) :
      P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ S ∪ T} ≤ P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ S} +
        P.real {p | (p.1, fun a i ↦ p.2 i a) ∈ T} :=
    measureReal_union_le ((fun p : Lift.Seed α × (ℕ → α → ℝ) ↦ (p.1, fun a i ↦ p.2 i a)) ⁻¹' S)
      ((fun p : Lift.Seed α × (ℕ → α → ℝ) ↦ (p.1, fun a i ↦ p.2 i a)) ⁻¹' T)
  exact (hU _ _).trans (add_le_add_left ((hU _ _).trans (add_le_add_left (hU _ _) _)) _)

omit [DecidableEq α] in
/-- [INC-P019, proof of Theorem `thm:schedule`, Step 2] The leader of the period `k` is wrong with
probability `o(1 / s_{k+1})`. -/
lemma eventually_stop_mul_wrongLeader_le (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀)
    (hD : D.IsSchedule g) (hadm : D.IsAdmissible (Fintype.card α) β₀)
    (hν : ν ∈ productClass (fun _ ↦ F))
    (hΨ : (Ψ = 0 ∧ ∀ k, 1 ≤ k → D.conf k = 0) ∨ (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨
      IsStrongGuard F Ψ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    D.stop (k + 1) * ((Lift.seedLaw α).prod (streamMeasure ν)).real
      {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν (D.testLevel k) ∪
        Lift.wrongVote e box β₀ ν (D.testLevel (k - 1)) ∪
        Lift.wrongRejection box β₀ Ψ ν (D.testLevel (k - 1)) (D.conf (k - 1))} ≤ ε := by
  set P := (Lift.seedLaw α).prod (streamMeasure ν)
  have hlev := tendsto_testLevel hD hadm
  -- the wrong rejections, with or without a guard
  obtain ⟨η, C₁, hη, hη4, hC₁, hrej⟩ : ∃ η C₁ : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 0 ≤ C₁ ∧
      ∀ᶠ k : ℕ in atTop, P.real {p | (p.1, fun a i ↦ p.2 i a) ∈
        Lift.wrongRejection box β₀ Ψ ν (D.testLevel k) (D.conf k)} ≤
          C₁ * Real.exp (-((1 + η * D.conf k + Lift.eta β₀ (D.testLevel k) / 4) *
            D.testLevel k)) := by
    rcases hΨ with ⟨-, h0⟩ | hΨ
    · refine ⟨1 / 4, (Fintype.card α : ℝ) ^ 2, by norm_num, le_rfl, by positivity, ?_⟩
      filter_upwards [hlev.eventually (errors hF hK e hbox hβ₀ ν hν), eventually_ge_atTop 1]
        with k hk hk1
      rw [h0 k hk1, Lift.wrongRejection_zero, mul_zero, add_zero]
      exact hk.2.1
    · obtain ⟨η, C₁, h1, h2, h3⟩ := gain_rejection hF hK Ψ
        (hΨ.elim And.left IsStrongGuard.toIsGuard) ν hν
      refine ⟨η, max C₁ 0, h1, h2, le_max_right _ _, ?_⟩
      filter_upwards [h3 box hbox β₀ hβ₀ g D hD hadm (hΨ.imp_left And.right)] with k hk
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  -- `η_j j → ∞`
  have hηj : Tendsto (fun j : ℕ ↦ Lift.eta β₀ j * j / 4) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) (tendsto_atTop_mono' _ ?_
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_beta_le_mul_rpow β₀ one_pos one_pos] with j hj
    rw [one_mul, Real.rpow_one] at hj
    have hb := Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_beta hβ₀ j))
    calc √(j : ℝ) = j / √j := Real.div_sqrt.symm
      _ ≤ j / √(Lift.beta β₀ j) := by gcongr
      _ = Lift.eta β₀ j * j := by rw [eta_eq hβ₀, inv_mul_eq_div]
  have hsmall : Tendsto (fun j : ℕ ↦ (2 * (Fintype.card α : ℝ) ^ 2 + C₁) *
      Real.exp (-(Lift.eta β₀ j * j / 4))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hηj).const_mul
      (2 * (Fintype.card α : ℝ) ^ 2 + C₁)
  have herr := hlev.eventually (errors hF hK e hbox hβ₀ ν hν)
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  simp only [Nat.add_sub_cancel]
  filter_upwards [hrej, herr, (tendsto_add_atTop_nat 1).eventually herr, hadm.2 η hη,
    hlev.eventually (hsmall.eventually_le_const hε), eventually_ge_atTop 1]
    with k h1 h2 h3 h4 h5 hk
  obtain ⟨hφ0, hφ1⟩ := hD.conf_mem k hk
  have hmono : (D.testLevel k : ℝ) ≤ D.testLevel (k + 1) := by
    exact_mod_cast hD.testLevel_mono _ _ hk (by omega)
  have hs : (0 : ℝ) < D.stop (k + 2) := by
    exact_mod_cast (Nat.zero_le _).trans_lt (hD.lt_stop (show 1 ≤ k + 2 by omega))
  set j := D.testLevel k
  have hηj := eta_mem hβ₀ j
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hstop : (D.stop (k + 2) : ℝ) ≤ Real.exp ((1 + η * D.conf k) * j) :=
    (Real.log_le_iff_le_exp hs).1 h4
  have e1 : Real.exp (-(3 * j / 2)) ≤
      Real.exp (-((1 + η * D.conf k + Lift.eta β₀ j / 4) * j)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h6 : 1 + η * D.conf k + Lift.eta β₀ j / 4 ≤ 3 / 2 := by nlinarith
    calc _ ≤ 3 / 2 * (j : ℝ) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (-(3 * D.testLevel (k + 1) / 2)) ≤ Real.exp (-(3 * j / 2)) := by gcongr
  have hP := (measureReal_union_le (μ := P) {p | (p.1, fun a i ↦ p.2 i a) ∈
      Lift.wrongVote e box β₀ ν (D.testLevel (k + 1)) ∪ Lift.wrongVote e box β₀ ν j}
    {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongRejection box β₀ Ψ ν j (D.conf k)}).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (h3.1.trans (mul_le_mul_of_nonneg_left (e2.trans e1) (by positivity)))
          (h2.1.trans (mul_le_mul_of_nonneg_left e1 (by positivity))))) h1)
  calc _ ≤ Real.exp ((1 + η * D.conf k) * j) * _ :=
        mul_le_mul hstop hP measureReal_nonneg (Real.exp_pos _).le
    _ = (2 * (Fintype.card α : ℝ) ^ 2 + C₁) * (Real.exp ((1 + η * D.conf k) * j) *
        Real.exp (-((1 + η * D.conf k + Lift.eta β₀ j / 4) * j))) := by ring
    _ = (2 * (Fintype.card α : ℝ) ^ 2 + C₁) * Real.exp (-(Lift.eta β₀ j * j / 4)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ ε := h5

/-! ### The targets -/

/-- [INC-P019, proof of Theorem `thm:schedule`, Step 3] For `k` large, if the leader of the period
`k` is not wrong, the targets of `a` in this period are the planned numbers, or a test fails at some
level `j` and they are at most `V_{A³ j}`. -/
lemma eventually_target_le_or (hF : IsLawClass F) (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀)
    (hD : D.IsSchedule g) (hadm : D.IsAdmissible (Fintype.card α) β₀) {A k₀ : ℕ} (hA : 1 ≤ A)
    (hk₀ : 1 ≤ k₀) (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (hν : ν ∈ productClass (fun _ ↦ F))
    (hΨ : (Ψ = 0 ∧ (∀ k, 1 ≤ k → D.conf k = 0) ∧ ∀ j, B₄ j = ∅) ∨
      (((IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ) ∧
        ∃ b : α → α → ℝ, (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
          (IsStrongGuard F Ψ →
            LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧
          ∀ j, B₄ j = Lift.guardFailure box β₀ Ψ ν b j)) {a : α} (ha : 0 < gap ν a) :
    ∀ᶠ k : ℕ in atTop, ∀ (u : Lift.Seed α) (X : α → ℕ → ℝ) (ω : ℕ → Round Unit α ℝ),
      (∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω)) →
      (∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω)) →
      (u, X) ∉ Lift.wrongVote e box β₀ ν (D.testLevel k) ∪
        Lift.wrongVote e box β₀ ν (D.testLevel (k - 1)) ∪
        Lift.wrongRejection box β₀ Ψ ν (D.testLevel (k - 1)) (D.conf (k - 1)) →
      ∀ n, D.stop k ≤ n → n < D.stop (k + 1) → IT.action n ω = a →
        (pullCount IT.action a n ω : ℝ) ≤ Lift.numDuels β₀ (D.level (n + 1)) *
          (Lift.maxExpectedCost box β₀ ν (D.level (n + 1)) a + 3) ∨
        ∃ j, (u, X) ∈ Lift.wrongVote e box β₀ ν j ∪ Lift.wrongVerdicts box β₀ ν j ∪
          Lift.atypicalCost box β₀ ν j ∪ B₄ j ∧
            pullCount IT.action a n ω ≤ Lift.maxSamples β₀ (A ^ 3 * j) := by
  filter_upwards [planning hF hK e hbox hβ₀ g D hD hadm hA hk₀ hS Ψ ν hν B₄ hΨ ha,
    eventually_ge_atTop (k₀ + 2)] with k hplan hk u X ω hact hrew hW n hn1 hn2 han
  let N (k : ℕ) (c : α) : ℕ := pullCount IT.action c (D.stop k) ω
  have hN : ∀ k c, N k c = pullCount IT.action c (D.stop k) ω := fun _ _ ↦ rfl
  have hlead (k' : ℕ) (hk' : k₀ + 1 ≤ k') := wrong_leader hK e box hβ₀ Ψ g D hD hA hk₀ hS ν u X ω
    hact hrew hN hk'
  have hgap (c : α) (h : ¬ 0 < gap ν c) : gap ν c = 0 :=
    le_antisymm (not_lt.1 h) (gap_nonneg (ν := ν))
  have hl : gap ν (Lift.leader e box β₀ u X (N k) (D.testLevel k)) = 0 :=
    hgap _ fun h ↦ hW (hlead k (by omega) h)
  have hs1 : D.stop 1 ≤ n := (Nat.le_induction le_rfl (fun m hm ih ↦ ih.trans (hD.stop_lt m hm).le)
    k (show 1 ≤ k by omega) : D.stop 1 ≤ D.stop k).trans hn1
  -- `a` is not the leader, so it is below its target
  have hbelow : Lift.IsBelowTarget e box β₀ Ψ D u (IT.hist n ω) a := by
    by_cases h : ∃ c, Lift.IsBelowTarget e box β₀ Ψ D u (IT.hist n ω) c
    · obtain ⟨c, hc⟩ := h
      have h1 := (Lift.isBelowTarget_next e box β₀ Ψ D u _ hs1 hc).1
      rwa [← hact, han] at h1
    · have h1 := Lift.next_of_forall_not e box β₀ Ψ D u _ hs1 (not_exists.1 h)
      rw [← hact, han] at h1
      exact absurd (h1 ▸ ha) (by rw [currentLeader_hist e box hD hrew (by omega) hn1 hn2, hl]; simp)
  rw [isBelowTarget_hist_iff e box Ψ hD hrew (show 1 ≤ k by omega) hn1 hn2] at hbelow
  refine or_iff_not_imp_right.2 fun hno ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hmono : D.testLevel k ≤ D.testLevel (k + 1) := hD.testLevel_mono _ _ (by omega) (by omega)
  -- no test fails at a level `j ≥ i_{k-2}`
  have hgood (j : ℕ) (hj : D.testLevel k ≤ j) :
      (u, X) ∉ Lift.wrongVote e box β₀ ν j ∪ Lift.wrongVerdicts box β₀ ν j ∪
        Lift.atypicalCost box β₀ ν j ∪ B₄ j := fun hB ↦ by
    have h1 := hbelow.le.trans (Lift.target_le_maxSamples e box β₀ Ψ u X (N (k + 2)) _ _ _ a).1
    refine hno ⟨j, hB, (Nat.cast_le.1 h1).trans (maxSamples_mono hβ₀ ?_)⟩
    have h2 := (hD.level_mono _ _ (by omega) hn2).trans (hS (k + 2) (by omega)).1
    have h3 := (hD.testLevel_le (k + 2) (by omega)).trans (hS (k + 1) (by omega)).1
    have h4 := (hD.testLevel_le (k + 1) (by omega)).trans (hS k (by omega)).1
    calc D.level (n + 1) ≤ A * (A * (A * D.testLevel k)) :=
          h2.trans (Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ h4)))
      _ = A ^ 3 * D.testLevel k := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  have hl' : gap ν (Lift.leader e box β₀ u X (N (k + 1)) (D.testLevel (k + 1))) = 0 :=
    hgap _ fun h ↦ by
      rcases hlead (k + 1) (by omega) h with (h | h) | h
      · exact hgood _ hmono (Or.inl (Or.inl (Or.inl h)))
      · exact hgood _ le_rfl (Or.inl (Or.inl (Or.inl h)))
      · exact hgood _ le_rfl
          (Or.inl (Or.inl (Or.inr (Lift.wrongRejection_subset box β₀ Ψ ν _ _ h))))
  refine hbelow.le.trans (hplan u X ω hact hrew N hN hl' hl (fun j hj h ↦ ?_) (n + 1)
    ⟨by omega, by omega⟩)
  exact hgood j (hmono.trans hj.1) (h.elim (Or.inl ∘ Or.inr) Or.inr)

end Runs

/-! ### The theorem -/

/-- [INC-P019, Theorem `thm:schedule`] The transfer along an admissible schedule. See
`Incognita.Statements.P019.schedule_transfer`. -/
theorem schedule_transfer {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) (Ψ : TwoSampleStatistic)
    (hΨ : (Ψ = 0 ∧ ∀ k, 1 ≤ k → D.conf k = 0) ∨ (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨
      IsStrongGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) :
    limsup (fun t : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (lift e box β₀ Ψ D) (Environment.bandit ν))) / D.level t)) atTop ≤
        boxConstant box ν a := by
  classical
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨L, -, hL, hLc⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  refine le_trans ?_ hLc.le
  obtain ⟨L₁, hL₁0, hL₁, hLL⟩ := ENNReal.lt_iff_exists_real_btwn.1 hL
  have hLL' : L₁ < L := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL₁0).1 hLL
  set ε := (L - L₁) / 4 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨A, k₀, hA, hk₀, hS⟩ := hadm.1
  obtain ⟨B₄, hB₄s, hB₄⟩ := exists_guardFailure hF hK hbox hβ₀ hν hΨ
  set P := (Lift.seedLaw α).prod (streamMeasure ν)
  -- the events, and measurable events of the same probability that contain them
  let W (k : ℕ) : Set (Lift.Seed α × (ℕ → α → ℝ)) :=
    toMeasurable P {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν (D.testLevel k) ∪
      Lift.wrongVote e box β₀ ν (D.testLevel (k - 1)) ∪
      Lift.wrongRejection box β₀ Ψ ν (D.testLevel (k - 1)) (D.conf (k - 1))}
  let B (j : ℕ) : Set (Lift.Seed α × (ℕ → α → ℝ)) :=
    toMeasurable P {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν j ∪
      Lift.wrongVerdicts box β₀ ν j ∪ Lift.atypicalCost box β₀ ν j ∪ B₄ j}
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (eventually_numDuels_mul_le hβ₀ hL₁)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    ((eventually_target_le_or hF hK e hbox hβ₀ hD hadm hA hk₀ hS hν hB₄ ha).and
      ((eventually_stop_mul_wrongLeader_le hF hK e hbox hβ₀ hD hadm hν hΨ hε0).and
        (((tendsto_testLevel hD hadm).eventually_ge_atTop J).and (eventually_ge_atTop 1))))
  have hk1 : 1 ≤ k₁ := (hk₁ k₁ le_rfl).2.2.2
  set n₀ := D.stop k₁
  let V (j : ℕ) : ℝ≥0∞ := Lift.maxSamples β₀ (A ^ 3 * j)
  let Φ (t : ℕ) (p : Lift.Seed α × (ℕ → α → ℝ)) : ℝ≥0∞ :=
    n₀ + (ENNReal.ofReal (L₁ * D.level t) + ∑' j, V j * (B j).indicator 1 p + 1) +
      ∑ n ∈ Finset.Ico n₀ t, (W (D.period n)).indicator 1 p
  have hWm (k : ℕ) : MeasurableSet (W k) := measurableSet_toMeasurable _ _
  have hBm (j : ℕ) : MeasurableSet (B j) := measurableSet_toMeasurable _ _
  have hBi (j : ℕ) : Measurable fun p ↦ V j * (B j).indicator 1 p :=
    (measurable_one.indicator (hBm j)).const_mul _
  have hΦ (t : ℕ) : Measurable (Φ t) :=
    (measurable_const.add ((measurable_const.add (Measurable.tsum hBi)).add_const _)).add
      (Finset.measurable_sum _ fun n _ ↦ measurable_one.indicator (hWm _))
  -- Steps 1 and 3: the bound on each run
  have hrun (t : ℕ) := lintegral_pullCount_lift_le e box β₀ Ψ D ν a t (hΦ t) fun p ω hact hrew ↦ by
    refine (pullCount_le_of_forall_le (B := {n | p ∈ W (D.period n)}) (n₀ := n₀)
      (w := ENNReal.ofReal (L₁ * D.level t) + ∑' j, V j * (B j).indicator 1 p)
      fun n hn hnt han hnW ↦ ?_).trans_eq rfl
    obtain ⟨h1, h2, h3⟩ := period_spec hD hk1 hn
    obtain ⟨htar, -, hlev, h4⟩ := hk₁ _ h1
    rcases htar p.1 (fun a i ↦ p.2 i a) ω hact hrew
      (fun h ↦ hnW (subset_toMeasurable P _ h)) n h2 h3 han with h | ⟨j, hj, h⟩
    · refine le_add_right ?_
      have h5 : J ≤ D.level (n + 1) := hlev.trans ((hD.testLevel_le _ h4).trans
        (hD.level_mono _ _ (by have := hD.lt_stop h4; omega) (by omega)))
      have h6 : (D.level (n + 1) : ℝ) ≤ D.level t := by
        exact_mod_cast hD.level_mono _ _ (by omega) (by omega)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal
        ((h.trans (hJ _ h5)).trans (mul_le_mul_of_nonneg_left h6 hL₁0))
    · refine le_add_left (le_trans ?_ (le_tsum _ j))
      rw [Set.indicator_of_mem (subset_toMeasurable P _ hj), Pi.one_apply, mul_one]
      exact Nat.cast_le.2 h
  -- the failures have a finite total price
  have hSum : ∑' j, V j * P (B j) ≠ ∞ := by
    have hA3 := Nat.one_le_pow 3 A hA
    refine ne_of_eq_of_ne (tsum_congr fun j ↦ ?_)
      (summable_failures hF hK e hbox hβ₀ hν hA3 (hB₄s _ hA3)).tsum_ofReal_ne_top
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_measureReal,
      measure_toMeasurable]
  -- Step 2: the wrong leaders
  have hwrong (t : ℕ) : ∑ n ∈ Finset.Ico n₀ t, P (W (D.period n)) ≤
      ENNReal.ofReal (ε * (1 + Real.log t)) := by
    have h1 (n : ℕ) (hn : n ∈ Finset.Ico n₀ t) :
        P (W (D.period n)) ≤ ENNReal.ofReal (ε * ((n : ℝ) + 1)⁻¹) := by
      obtain ⟨h1, h2, h3⟩ := period_spec hD hk1 (Finset.mem_Ico.1 hn).1
      have h4 := (hk₁ _ h1).2.1
      have h5 : ((n : ℝ) + 1) ≤ D.stop (D.period n + 1) := by exact_mod_cast h3
      rw [measure_toMeasurable, ← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right h5 measureReal_nonneg).trans h4
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hε0.le)
    refine le_trans ?_ (harmonic_le_one_add_log t)
    rw [harmonic]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hn).2) fun n _ _ ↦ by positivity
  set S := (∑' j, V j * P (B j)).toReal
  -- the expectation
  have hE (t : ℕ) : ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (lift e box β₀ Ψ D) (Environment.bandit ν)) ≤
        n₀ + (L₁ * D.level t + S + 1) + ε * (1 + Real.log t) := by
    have hlog : 0 ≤ Real.log t := Real.log_natCast_nonneg t
    have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
    have hm : Measurable fun ω : ℕ → Round Unit α ℝ ↦ (pullCount IT.action a t ω : ℝ) :=
      measurable_from_nat.comp (measurable_pullCount IT.measurable_action a t)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hm.aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((hrun t).trans ?_)
    have h1 : ∫⁻ p, Φ t p ∂P = n₀ + (ENNReal.ofReal (L₁ * D.level t) + ∑' j, V j * P (B j) + 1) +
        ∑ n ∈ Finset.Ico n₀ t, P (W (D.period n)) := by
      simp only [Φ]
      rw [lintegral_add_right _
          (Finset.measurable_sum _ fun n _ ↦ measurable_one.indicator (hWm _)),
        lintegral_add_left measurable_const, lintegral_add_right _ measurable_const,
        lintegral_add_left measurable_const, lintegral_tsum fun j ↦ (hBi j).aemeasurable,
        lintegral_finsetSum _ fun n _ ↦ measurable_one.indicator (hWm _)]
      simp only [lintegral_const, measure_univ, mul_one, lintegral_indicator_one (hWm _)]
      congr 4
      refine tsum_congr fun j ↦ ?_
      rw [lintegral_const_mul _ (measurable_one.indicator (hBm j)), lintegral_indicator_one (hBm j)]
    rw [h1, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
        zero_le_one, ENNReal.ofReal_add (by positivity) hS0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hSum]
    gcongr
    exact hwrong t
  -- Step 5: conclusion
  have hlog := eventually_log_le_level hD hadm
  have hlevel : Tendsto (fun t ↦ (D.level t : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos)
    filter_upwards [hlog] with t ht
    simp only [Function.comp_apply]
    linarith
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hlog, hlevel.eventually_ge_atTop ((n₀ + S + 1 + ε) / (2 * ε)),
    hlevel.eventually_gt_atTop 0] with t h1 h2 h3
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ h3).2 ((hE t).trans ?_))
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hε0.le
  have h6 : L = L₁ + 4 * ε := by rw [hε]; ring
  rw [h6]
  linarith

end Incognita.P019
