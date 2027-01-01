/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.GuardSize
public import Incognita.P019.LiftRuns

/-! # P019, `lem:plan`: the targets are the planned numbers

`planning` [INC-P019, Lemma `lem:plan`]: when the leaders at two successive ends are optimal and no
test fails, the sub-optimal arm `a` is rejected at the second end (`testCost_le_of_target_le`: the
samples collected for a level `j` suffice for a test of level `i ≤ j`), and the plan is available
(`eventually_numMeanDuels_mul_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped Finset

namespace Incognita.P019

/-- [INC-P019, proof of Lemma `lem:plan`, Step 1] If an arm `a` has as many samples as its target
at a level `j ≥ i ≥ 1`, computed with the optimal leader `o`, and `ℬ³_i ∪ ℬ³_j` does not hold, these
samples suffice for the duels of the test of level `i` against `o`. -/
lemma testCost_le_of_target_le {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] {K : ℕ}
    (e : Fin K ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ : 1 ≤ β₀) (Ψ : TwoSampleStatistic)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] {u : Lift.Seed α} {X : α → ℕ → ℝ} {N : α → ℕ} {j₀ : ℕ}
    {φ : ℝ} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) {a : α} (ha : 0 < gap ν a)
    (ho : gap ν (Lift.leader e box β₀ u X N j₀) = 0) (h3i : (u, X) ∉ Lift.atypicalCost box β₀ ν i)
    (h3j : (u, X) ∉ Lift.atypicalCost box β₀ ν j) {n : ℕ}
    (hn : Lift.target e box β₀ Ψ u X N j₀ φ j a ≤ n) :
    Lift.testCost box β₀ u X i a (Lift.leader e box β₀ u X N j₀) ≤ n := by
  set o := Lift.leader e box β₀ u X N j₀
  have hao : a ≠ o := fun h ↦ ha.ne' (h ▸ ho)
  have h1 : ¬ _ := fun h ↦ h3i ⟨a, o, ha, ho, h⟩
  have h2 : ¬ _ := fun h ↦ h3j ⟨a, o, ha, ho, h⟩
  simp only [not_or, not_lt] at h1 h2
  have hV : (Lift.testCost box β₀ u X i a o : ℝ) ≤ Lift.maxSamples β₀ j := by
    have h3 : Lift.numDuels β₀ i * Lift.duelLength β₀ i ≤ Lift.maxSamples β₀ i :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast (sum_duelPulls_le box β₀ u X i a o _).trans (h3.trans (maxSamples_mono hβ hij))
  have hm : (Lift.testCost box β₀ u X i a o : ℝ) ≤
      Lift.numDuels β₀ j * (Lift.meanCost box β₀ u X j a o + 2) := by
    have h3 := chain_cost_mono box hβ ν hao (Set.mem_Ici.2 hi) (Set.mem_Ici.2 (hi.trans hij)) hij
    have h4 := (Lift.expectedCost_mem_Icc box β₀ ν i a o).1
    have h5 : (Lift.numDuels β₀ i : ℝ) ≤ Lift.numDuels β₀ j := by
      exact_mod_cast numDuels_mono hβ hij
    have h6 := (abs_le.1 h2.1).1
    dsimp only at h3
    refine h1.2.1.trans (mul_le_mul h5 (by linarith) (by linarith) (Nat.cast_nonneg _))
  suffices h : (Lift.testCost box β₀ u X i a o : ℝ) ≤ Lift.target e box β₀ Ψ u X N j₀ φ j a by
    exact_mod_cast h.trans hn
  unfold Lift.target
  split_ifs
  exacts [le_min hV hm, hV]

/-- [INC-P019, Lemma `lem:plan`] The targets are the planned numbers. See
`Incognita.Statements.P019.planning`. -/
theorem planning {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) {A k₀ : ℕ} (hA : 1 ≤ A) (hk₀ : 1 ≤ k₀)
    (hS : ∀ k, k₀ ≤ k →
      D.level (D.stop (k + 1)) ≤ A * D.testLevel k ∧
      Fintype.card α * Lift.maxSamples β₀ (D.level (D.stop (k + 1))) <
        #{t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | D.testLevel (k + 1) ≤ D.level t})
    (Ψ : TwoSampleStatistic) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ productClass (fun _ ↦ F)) (B₄ : ℕ → Set (Lift.Seed α × (α → ℕ → ℝ)))
    (hΨ : (Ψ = 0 ∧ (∀ k, 1 ≤ k → D.conf k = 0) ∧ ∀ j, B₄ j = ∅) ∨
      (((IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ) ∧
        ∃ b : α → α → ℝ, (∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
          (IsStrongGuard F Ψ →
            LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) ∧
          ∀ j, B₄ j = Lift.guardFailure box β₀ Ψ ν b j))
    {a : α} (ha : 0 < gap ν a) :
    ∀ᶠ k : ℕ in atTop, ∀ (u : Lift.Seed α) (X : α → ℕ → ℝ) (ω : ℕ → Round Unit α ℝ),
      (∀ n, IT.action n ω = Lift.next e box β₀ Ψ D u n (IT.hist n ω)) →
      (∀ n, IT.feedback n ω = X (IT.action n ω) (pullCount IT.action (IT.action n ω) n ω)) →
      ∀ N : ℕ → α → ℕ, (∀ k c, N k c = pullCount IT.action c (D.stop k) ω) →
        gap ν (Lift.leader e box β₀ u X (N (k - 1)) (D.testLevel (k - 1))) = 0 →
        gap ν (Lift.leader e box β₀ u X (N k) (D.testLevel k)) = 0 →
        (∀ j ∈ Set.Icc (D.testLevel (k - 1)) (A * D.testLevel k),
          (u, X) ∉ Lift.atypicalCost box β₀ ν j ∪ B₄ j) →
        ∀ t ∈ Set.Ioc (D.stop k) (D.stop (k + 1)),
          Lift.target e box β₀ Ψ u X (N k) (D.testLevel k) (D.conf k) (D.level t) a ≤
            Lift.numDuels β₀ (D.level t) * (Lift.maxExpectedCost box β₀ ν (D.level t) a + 3) := by
  have hlev := tendsto_testLevel hD hadm
  -- without `ℬ⁴`, the size of a right rejection is the cost of its duels
  have hsize : ∀ᶠ k : ℕ in atTop, ∀ p : Lift.Seed α × (α → ℕ → ℝ), p ∉ B₄ (D.testLevel k) →
      ∀ o, gap ν o = 0 → Lift.testSize box β₀ Ψ p.1 p.2 (D.testLevel k) (D.conf k) a o =
        Lift.testCost box β₀ p.1 p.2 (D.testLevel k) a o := by
    rcases hΨ with ⟨-, h0, -⟩ | ⟨hΨ, b, hb, hB⟩
    · filter_upwards [eventually_ge_atTop 1] with k hk p _ o _
      simp [Lift.testSize, h0 k hk]
    · filter_upwards [gain_size hF hK hbox hβ₀ g D hD hadm Ψ hΨ ν hν b hb] with k hk p hp o ho
      exact hk p (hB _ ▸ hp) a o ha ho
  filter_upwards [hsize, hlev.eventually (eventually_numMeanDuels_mul_le hβ₀ A),
    eventually_ge_atTop (k₀ + 1)] with k hsize hJ hk u X ω hact hrew N hN hl' hl hgood t ht
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hl' hgood
  obtain ⟨⟨s, hs, hsl, hsN⟩, hlead, -, hm⟩ := service hK e box hβ₀ Ψ g D hD hA hk₀ hS u X ω hact
    hrew hN (show k₀ ≤ k by omega)
  have hi1 : 1 ≤ D.testLevel (k + 1) := hD.one_le_testLevel _ (by omega)
  have hmono : D.testLevel k ≤ D.testLevel (k + 1) := hD.testLevel_mono _ _ (by omega) (by omega)
  have hiA : D.testLevel (k + 1) ≤ A * D.testLevel (k + 1) := Nat.le_mul_of_pos_left _ hA
  have h3 (j : ℕ) (h1 : D.testLevel k ≤ j) (h2 : j ≤ A * D.testLevel (k + 1)) :
      (u, X) ∉ Lift.atypicalCost box β₀ ν j := fun h ↦ hgood j ⟨h1, h2⟩ (Or.inl h)
  have h3i := h3 _ hmono hiA
  -- Step 1: `a` is rejected at `s_{k+1}`, by the previous leader
  have hrej : Lift.IsRejected e box β₀ Ψ u X (N (k + 1)) (D.testLevel (k + 1)) (D.conf (k + 1))
      a := by
    refine ⟨fun h ↦ ha.ne' (h ▸ hl), _, hlead, fun h ↦ ha.ne' (h ▸ hl'), ?_, ?_⟩
    · exact not_lt.1 fun h ↦ h3i ⟨a, _, ha, hl', Or.inr (Or.inr h)⟩
    · have h4 := hsize (u, X) (fun h ↦ hgood _ ⟨hmono, hiA⟩ (Or.inr h)) _ hl'
      dsimp only at h4
      rw [h4, Nat.cast_le]
      have h5 : D.level s ≤ A * D.testLevel (k + 1) :=
        ((hD.level_mono _ _ (by have := hs.1; omega) hs.2).trans (hS k (by omega)).1).trans
          (Nat.mul_le_mul_left A hmono)
      exact testCost_le_of_target_le e box hβ₀ Ψ ν hi1 hsl ha hl' h3i
        (h3 _ (hmono.trans hsl) h5) (hsN a)
  -- Step 2: the plan is available
  have hj1 : D.testLevel (k + 1) ≤ D.level t := (hD.testLevel_le _ (by omega)).trans
    (hD.level_mono _ _ (by have := hD.lt_stop (k := k + 1) (by omega); omega) ht.1.le)
  have hj2 : D.level t ≤ A * D.testLevel (k + 1) :=
    (hD.level_mono _ _ (by have := ht.1; omega) ht.2).trans (hS (k + 1) (by omega)).1
  have h3j : ¬ _ := fun h ↦ h3 _ (hmono.trans hj1) hj2 ⟨a, _, ha, hl, h⟩
  simp only [not_or, not_lt] at h3j
  have hmean := (abs_le.1 h3j.1).2
  have hJ' := hJ _ hj2
  have hleadW := Lift.leader_mem_wellSampled e box β₀ u X (N (k + 1)) ⟨_, hlead⟩
  have hT := (Lift.expectedCost_mem_Icc box β₀ ν (D.level t) a
    (Lift.leader e box β₀ u X (N (k + 1)) (D.testLevel (k + 1)))).2
  have havail : Lift.IsAvailable e box β₀ Ψ u X (N (k + 1)) (D.testLevel (k + 1)) (D.conf (k + 1))
      (D.level t) a := by
    refine ⟨hrej, ?_, ?_⟩
    · calc _ ≤ (Lift.numMeanDuels (D.level t) : ℝ) * (Lift.duelLength β₀ (D.level t) + 1) := by
            gcongr
            linarith
        _ ≤ 2 * Lift.numDuels β₀ (D.testLevel (k + 1)) := hJ'
        _ ≤ N (k + 1) a := by exact_mod_cast hm a
    · refine le_trans ?_ hleadW
      have h4 : (Lift.numMeanDuels (D.level t) * Lift.duelLength β₀ (D.level t) : ℝ) ≤
          2 * Lift.numDuels β₀ (D.testLevel (k + 1)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Lift.numMeanDuels (D.level t))]
      have h5 : Lift.numMeanDuels (D.level t) * Lift.duelLength β₀ (D.level t) ≤
          2 * Lift.numDuels β₀ (D.testLevel (k + 1)) := by exact_mod_cast h4
      have h6 := Lift.three_le_duelLength hβ₀ (D.testLevel (k + 1))
      unfold Lift.maxSamples
      nlinarith
  -- Step 3: conclusion
  rw [Lift.target, ite_eq_left havail]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h7 := le_ciSup (f := fun o : {o // gap ν o = 0} ↦
    Lift.expectedCost box β₀ ν (D.level t) a o) (Set.finite_range _).bddAbove ⟨_, hl⟩
  unfold Lift.maxExpectedCost
  linarith

end Incognita.P019
