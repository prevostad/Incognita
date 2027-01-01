/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels
public import Incognita.P014.Membership

/-! # P019, `lem:levels`: the information used by the learners

* `infoModel_lift`: a family of schedules whose data at a round of batch `ℓ + 1` are functions of
  the ends `t_1, …, t_{ℓ+k}` gives a family of learners `Lift` in `𝓜_k`.
* `infoModel_lift_of_batch`: the case where all the ends are decision ends.
* `infoModel_lift_uninformed`: the schedules on the doubled grid give learners in `𝓜_0`.
* `infoModel_liftThree`, `infoModel_liftTwoFactor`, `infoModel_liftTwoGuard`, `infoModel_liftZero`,
  `infoModel_liftZeroGuard`, `infoModel_liftZeroFactor`: the six learners of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P019

variable {K : ℕ} {g g' : Grid K} {ℓ n : ℕ}

/-! ### From the schedules to the learners -/

section Learner

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : Fin K ≃ α)
  (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (Ψ : TwoSampleStatistic)

/-- At a round of the period `k ≥ 1`, `Lift` reads the schedule only through `s_k`, `i_k`, `φ_k` and
the level of the round. -/
lemma next_eq_of_schedule_eq {D D' : LiftSchedule} (hD : D.IsSchedule g) (hD' : D'.IsSchedule g')
    (h : (n < D.stop 1 ∧ n < D'.stop 1) ∨ ∃ k, 1 ≤ k ∧ (D.stop k ≤ n ∧ n < D.stop (k + 1)) ∧
      n < D'.stop (k + 1) ∧ D.stop k = D'.stop k ∧ D.testLevel k = D'.testLevel k ∧
      D.conf k = D'.conf k ∧ D.level (n + 1) = D'.level (n + 1)) (u : Lift.Seed α) :
    Lift.next e box β₀ Ψ D u n = Lift.next e box β₀ Ψ D' u n := by
  classical
  funext x
  rcases h with ⟨h1, h2⟩ | ⟨k, hk, h1, h2, h3, h4, h5, h6⟩
  · simp only [Lift.next, h1, h2, ite_true]
  have p1 := (hD.period_eq_iff hk).2 h1
  have p2 := (hD'.period_eq_iff hk).2 ⟨h3 ▸ h1.1, h2⟩
  have hmono {g : Grid K} {D : LiftSchedule} (hD : D.IsSchedule g) : D.stop 1 ≤ D.stop k :=
    Nat.le_induction (motive := fun k _ ↦ D.stop 1 ≤ D.stop k) le_rfl
      (fun i hi ih ↦ ih.trans (hD.stop_lt i hi).le) k hk
  have s1 : ¬ n < D.stop 1 := not_lt.2 ((hmono hD).trans h1.1)
  have s2 : ¬ n < D'.stop 1 := not_lt.2 ((hmono hD').trans (h3 ▸ h1.1))
  have hB : Lift.IsBelowTarget e box β₀ Ψ D u x = Lift.IsBelowTarget e box β₀ Ψ D' u x := by
    funext c
    rw [Lift.IsBelowTarget, Lift.IsBelowTarget, p1, p2, h3, h4, h5, h6]
  have hL : Lift.currentLeader e box β₀ D u x = Lift.currentLeader e box β₀ D' u x := by
    rw [Lift.currentLeader, Lift.currentLeader, p1, p2, h3, h4]
  simp only [Lift.next, s1, s2, ite_false, hB, hL]

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Let `D` be a family of schedules. If, at a round `n` of batch `ℓ + 1`, the data of `D g` read by
`Lift` are functions of the ends `t_1, …, t_{ℓ+k}` of `g`, the learner is in `𝓜_k`. -/
lemma infoModel_lift {k : ℕ∞} {D : Grid K → LiftSchedule} (hD : ∀ g, (D g).IsSchedule g)
    (h : ∀ g g' : Grid K, ∀ ℓ n : ℕ, (g.t ℓ ≤ n ∧ n < g.t (ℓ + 1)) →
      (g'.t ℓ ≤ n ∧ n < g'.t (ℓ + 1)) → (∀ j : ℕ, (j : ℕ∞) ≤ ℓ + k → g.t j = g'.t j) →
      (n < (D g).stop 1 ∧ n < (D g').stop 1) ∨ ∃ k, 1 ≤ k ∧
        ((D g).stop k ≤ n ∧ n < (D g).stop (k + 1)) ∧ n < (D g').stop (k + 1) ∧
        (D g).stop k = (D g').stop k ∧ (D g).testLevel k = (D g').testLevel k ∧
        (D g).conf k = (D g').conf k ∧ (D g).level (n + 1) = (D g').level (n + 1)) :
    InfoModel k fun g ↦ lift e box β₀ Ψ (D g) := by
  refine infoModel_mixture (alg := fun u g ↦ Lift.seeded e box β₀ Ψ (D g) u) (Lift.seedLaw α)
    (fun g ↦ Lift.measurable_seeded_policy e box β₀ Ψ (D g)) fun u ↦
      ⟨fun g ↦ Lift.isBatched_seeded e box β₀ Ψ (D g) (hD g) u, fun g g' ℓ n hb hb' ht ↦ ?_⟩
  have hnext := next_eq_of_schedule_eq e box β₀ Ψ (hD g) (hD g')
    (h g g' ℓ n (g.batchOf_eq_iff.1 hb) (g'.batchOf_eq_iff.1 hb') fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · exact ht j hj0 hj) u
  ext x : 1
  rw [Lift.seeded_policy, Lift.seeded_policy, hnext]

/-- The case where every end is a decision end: in batch `ℓ + 1`, `Lift` reads the level `f (ℓ + 1)`
of the round, the level `f ℓ` of the tests and the confidence `φ_ℓ`. -/
lemma infoModel_lift_of_batch {k : ℕ∞} {D : Grid K → LiftSchedule} (hD : ∀ g, (D g).IsSchedule g)
    (hs : ∀ g, (D g).stop = g.t) (f : Grid K → ℕ → ℕ)
    (hl : ∀ g t, (D g).level t = f g (g.batchOf (t - 1)))
    (hi : ∀ g ℓ, 1 ≤ ℓ → (D g).testLevel ℓ = f g ℓ)
    (h : ∀ g g' : Grid K, ∀ ℓ : ℕ, 1 ≤ ℓ → (∀ j : ℕ, (j : ℕ∞) ≤ ℓ + k → g.t j = g'.t j) →
      f g ℓ = f g' ℓ ∧ f g (ℓ + 1) = f g' (ℓ + 1) ∧ (D g).conf ℓ = (D g').conf ℓ) :
    InfoModel k fun g ↦ lift e box β₀ Ψ (D g) := by
  refine infoModel_lift e box β₀ Ψ hD fun g g' ℓ n hb hb' ht ↦ ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Or.inl ⟨hs g ▸ hb.2, hs g' ▸ hb'.2⟩
  obtain ⟨h1, h2, h3⟩ := h g g' ℓ hℓ ht
  refine Or.inr ⟨ℓ, hℓ, hs g ▸ hb, hs g' ▸ hb'.2, ?_, ?_, h3, ?_⟩
  · rw [hs, hs]; exact ht ℓ le_self_add
  · rw [hi g ℓ hℓ, hi g' ℓ hℓ, h1]
  · rw [hl, hl, Nat.add_sub_cancel, g.batchOf_eq_iff.2 hb, g'.batchOf_eq_iff.2 hb', h2]

end Learner

/-! ### The doubled grid -/

/-- The ends of the doubled grid that are at most `n` are functions of the ends of `g` up to the
batch of `n`. -/
lemma doubling_t_eq_of_t_eq (ht : ∀ j ≤ ℓ, g.t j = g'.t j) (hn : n < g.t (ℓ + 1)) {k : ℕ}
    (hk : g.doubling.t k ≤ n) : g'.doubling.t k = g.doubling.t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih ((g.doubling.strictMono k.lt_succ_self).le.trans hk)
    change g'.endFrom (2 * g'.doubling.t k) = g.endFrom (2 * g.doubling.t k)
    rw [h1]
    exact P014.endFrom_eq_of_t_eq ht hn hk

/-- If the ends of the doubled grids that are at most `n` are the same, as well as the factors, the
levels of the rounds `t ≤ n + 1` are the same. -/
lemma uninformedLevel_eq_of_t_eq {y y' : ℕ → ℝ} (ε : ℝ)
    (h : ∀ k, g.doubling.t k ≤ n → g'.doubling.t k = g.doubling.t k)
    (h' : ∀ k, g'.doubling.t k ≤ n → g.doubling.t k = g'.doubling.t k)
    (hy : ∀ k, g.doubling.t k ≤ n → y k = y' k) {t : ℕ} (ht : t ≤ n + 1) :
    LiftSchedule.uninformedLevel g y ε t = LiftSchedule.uninformedLevel g' y' ε t := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (g.doubling.one_le_batchOf (t - 1))
  obtain ⟨h1, h2⟩ := g.doubling.batchOf_eq_iff.1 hb
  have hlt (k : ℕ) (hk : t - 1 < g.doubling.t k) : t - 1 < g'.doubling.t k := by
    by_contra! h3
    have := h' k (by omega)
    omega
  have hb' : g'.doubling.batchOf (t - 1) = b + 1 :=
    g'.doubling.batchOf_eq_iff.2 ⟨(h b (by omega)).trans_le h1, hlt _ h2⟩
  have h3 : t ≤ g.doubling.t 1 ↔ t ≤ g'.doubling.t 1 := by
    have := g.doubling.two_le_t_one
    have := g'.doubling.two_le_t_one
    constructor
    · intro h4
      have := hlt 1 (by omega)
      omega
    · intro h4
      by_contra! h5
      have := h 1 (by omega)
      omega
  have hle (k : ℕ) (hk : k ≤ b) : g.doubling.t k ≤ n := by
    have := g.doubling.strictMono.monotone hk
    omega
  have hlev (k : ℕ) (hk : k ≤ b) :
      LiftSchedule.doublingLevel g y ε k = LiftSchedule.doublingLevel g' y' ε k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases k with _ | k
      · rfl
      · rw [LiftSchedule.doublingLevel, LiftSchedule.doublingLevel, ih (by omega),
          hy (k + 1) (hle _ (by omega)), h (k + 2) (hle _ hk)]
  unfold LiftSchedule.uninformedLevel
  simp only [h3, hb, hb', Nat.add_sub_cancel, hlev b le_rfl, hy b (hle b le_rfl)]

section Learner

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (e : Fin K ≃ α)
  (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (Ψ : TwoSampleStatistic)

/-- [INC-P019, proof of Lemma `lem:levels`, "Information"] The learners on the doubled grid are in
`𝓜_0`, if the factor `y_k` is a function of `r_1, …, r_k`. -/
lemma infoModel_lift_uninformed (y : Grid K → ℕ → ℝ) {ε φ : ℝ} (hε : 0 ≤ ε)
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ g g' : Grid K, ∀ k, (∀ j ≤ k, g.doubling.t j = g'.doubling.t j) → y g k = y g' k) :
    InfoModel (0 : ℕ∞) fun g ↦ lift e box β₀ Ψ (LiftSchedule.uninformed g (y g) ε φ) := by
  refine infoModel_lift e box β₀ Ψ (fun g ↦ LiftSchedule.isSchedule_uninformed g (y g) hε hφ)
    fun g g' ℓ n hb hb' ht ↦ ?_
  have ht' (j : ℕ) (hj : j ≤ ℓ) : g.t j = g'.t j := ht j (by simpa using hj)
  have h1 (k : ℕ) := doubling_t_eq_of_t_eq ht' hb.2 (k := k)
  have h2 (k : ℕ) := doubling_t_eq_of_t_eq (fun j hj ↦ (ht' j hj).symm) hb'.2 (k := k)
  have h3 (k : ℕ) (hk : g.doubling.t k ≤ n) : y g k = y g' k := hy g g' k fun j hj ↦
    (h1 j ((g.doubling.strictMono.monotone hj).trans hk)).symm
  have hlev {t : ℕ} (ht : t ≤ n + 1) := uninformedLevel_eq_of_t_eq (ε := ε) h1 h2 h3 ht
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (g.doubling.one_le_batchOf n)
  obtain ⟨h4, h5⟩ := g.doubling.batchOf_eq_iff.1 hk
  have h6 : n < g'.doubling.t (k + 1) := by
    by_contra! h6
    have := h2 _ h6
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Or.inl ⟨h5, h6⟩
  refine Or.inr ⟨k, hk0, ⟨h4, h5⟩, h6, (h1 k h4).symm, ?_, rfl, hlev le_rfl⟩
  simp only [LiftSchedule.uninformed, h1 k h4]
  rw [hlev (by omega)]

/-- `Lift_3 ∈ 𝓜_3` [INC-P019, Lemma `lem:levels`(i)]. -/
lemma infoModel_liftThree : InfoModel (3 : ℕ∞) (liftThree (K := K) e box β₀) := by
  refine infoModel_lift_of_batch e box β₀ 0 LiftSchedule.isSchedule_threeEnds (fun _ ↦ rfl)
    (fun g ℓ ↦ ⌈Real.log (g.t (ℓ + 2))⌉₊) (fun _ _ ↦ rfl)
    (fun g _ hℓ ↦ LiftSchedule.threeEnds_testLevel g hℓ) fun g g' ℓ _ ht ↦ ?_
  rw [ht (ℓ + 2) (by exact_mod_cast (by omega : ℓ + 2 ≤ ℓ + 3)),
    ht (ℓ + 1 + 2) (by exact_mod_cast (by omega : ℓ + 1 + 2 ≤ ℓ + 3))]
  exact ⟨rfl, rfl, rfl⟩

/-- `Lift_2^{X,ε} ∈ 𝓜_2` [INC-P019, Lemma `lem:levels`(ii)]. -/
lemma infoModel_liftTwoFactor {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε) :
    InfoModel (2 : ℕ∞) (liftTwoFactor (K := K) e box β₀ X ε) := by
  refine infoModel_lift_of_batch e box β₀ 0 (fun g ↦ LiftSchedule.isSchedule_twoEnds g hX hε)
    (fun _ ↦ rfl) (fun g ℓ ↦ ⌈(1 + ε) * X * Real.log (g.t (ℓ + 1))⌉₊) (fun _ _ ↦ rfl)
    (fun g _ hℓ ↦ by simp only [LiftSchedule.twoEnds, g.levelTwo_t _ hℓ]) fun g g' ℓ _ ht ↦ ?_
  rw [ht (ℓ + 1) (by exact_mod_cast (by omega : ℓ + 1 ≤ ℓ + 2)),
    ht (ℓ + 1 + 1) (by exact_mod_cast (by omega : ℓ + 1 + 1 ≤ ℓ + 2))]
  exact ⟨rfl, rfl, rfl⟩

/-- `Lift_2^Ψ ∈ 𝓜_2` [INC-P019, Lemma `lem:levels`(vi)]. -/
lemma infoModel_liftTwoGuard : InfoModel (2 : ℕ∞) (liftTwoGuard (K := K) e box β₀ Ψ) := by
  refine infoModel_lift_of_batch e box β₀ Ψ LiftSchedule.isSchedule_forecast (fun _ ↦ rfl)
    LiftSchedule.forecastLevel (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun g g' ℓ _ ht ↦ ?_
  have ht' (j : ℕ) (hj : j ≤ ℓ + 2) : g.t j = g'.t j := ht j (by exact_mod_cast hj)
  have h1 (m : ℕ) (hm : m ≤ ℓ + 1) :
      LiftSchedule.forecastLevel g m = LiftSchedule.forecastLevel g' m :=
    Finset.sup_congr rfl fun j hj ↦ by
      have := (Finset.mem_Icc.1 hj).2
      rw [ht' j (by omega), ht' (j + 1) (by omega)]
  refine ⟨h1 ℓ (by omega), h1 _ le_rfl, ?_⟩
  simp only [LiftSchedule.forecast, h1 ℓ (by omega), ht' (ℓ + 2) le_rfl]

/-- The factor `x̂_k` is a function of `r_1, …, r_k`. -/
lemma ratio_doubling_eq_of_t_eq (g g' : Grid K) (k : ℕ)
    (h : ∀ j ≤ k, g.doubling.t j = g'.doubling.t j) : g.doubling.ratio k = g'.doubling.ratio k :=
  Grid.ratio_eq_of_t_eq h le_rfl

/-- `Lift_0^ε ∈ 𝓜_0` [INC-P019, Lemma `lem:levels`(iv)]. -/
lemma infoModel_liftZero {ε : ℝ} (hε : 0 ≤ ε) :
    InfoModel (0 : ℕ∞) (liftZero (K := K) e box β₀ ε) :=
  infoModel_lift_uninformed e box β₀ 0 (fun g ↦ g.doubling.ratio) hε ⟨le_rfl, zero_le_one⟩
    ratio_doubling_eq_of_t_eq

/-- `Lift_0^Ψ ∈ 𝓜_0` [INC-P019, Lemma `lem:levels`(v)]. -/
lemma infoModel_liftZeroGuard : InfoModel (0 : ℕ∞) (liftZeroGuard (K := K) e box β₀ Ψ) :=
  infoModel_lift_uninformed e box β₀ Ψ (fun g ↦ g.doubling.ratio) le_rfl ⟨zero_le_one, le_rfl⟩
    ratio_doubling_eq_of_t_eq

/-- `Lift_0^{X,ε} ∈ 𝓜_0` [INC-P019, Lemma `lem:levels`(iii)]. -/
lemma infoModel_liftZeroFactor (X : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    InfoModel (0 : ℕ∞) (liftZeroFactor (K := K) e box β₀ X ε) :=
  infoModel_lift_uninformed e box β₀ 0 (fun _ _ ↦ X) hε ⟨le_rfl, zero_le_one⟩ fun _ _ _ _ ↦ rfl

end Learner

end Incognita.P019
