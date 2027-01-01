/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Evidence
public import Incognita.P018.ExplorationRun
import Incognita.TransferBandits.PlanTestCommitMeasurable
import LMLExplore.Order.ConditionallyCompleteLattice.Group
import Mathlib.Data.EReal.BigOperators

/-! # P018, `lem:run`: one plan is enough

On the good event all the estimates give nearly the same divergences as the true parameter. So the
first plan costs little more than any sufficient plan, it is kept, and it passes the test.

## Main statements

* `ptcEstimates_nonempty`, `ptcEstimate_close`: on the good event the estimate exists, and it is
  close to `θ` [INC-P018, proof of lem:run, Step 1].
* `le_totalEvidence_of_isSufficient`: a plan carried out passes the test (Step 4).
* `ptcStep_of_close_of_level`, `exists_ptcState_commit_of_level`: the first plan is kept until the
  commitment.
* `one_plan` [INC-P018, lem:run]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost firstArgmax firstArgmax_spec)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Deterministic

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι}

/-- A change of the divergences by at most `η` changes the level at which `p ≤ m` suffices by at
most `K η m`. -/
lemma isSufficient_of_close {γ : Θ → EReal} {g L η : ℝ} (hη : 0 ≤ η) {θ θ' : Θ} {k : α}
    (hκ : ∀ a ϑ, M.targetKL a θ ϑ ≤ M.targetKL a θ' ϑ + ENNReal.ofReal η) {p : α → ℝ≥0} {m : ℕ}
    (hp : ∀ a, p a ≤ m) (hs : M.IsSufficient γ g L θ k p) :
    M.IsSufficient γ g (L - Fintype.card α * η * m) θ' k p := by
  intro ϑ hϑ
  have h1 : ∑ a, p a * M.targetKL a θ ϑ ≤
      ∑ a, p a * M.targetKL a θ' ϑ + ENNReal.ofReal (Fintype.card α * η * m) := by
    have h2 : ENNReal.ofReal (Fintype.card α * η * m) =
        ∑ _a : α, (m : ℝ≥0∞) * ENNReal.ofReal η := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast (Fintype.card α),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    calc (p a : ℝ≥0∞) * M.targetKL a θ ϑ ≤ p a * (M.targetKL a θ' ϑ + ENNReal.ofReal η) := by
          gcongr; exact hκ a ϑ
      _ ≤ _ := by
          rw [mul_add]
          gcongr
          exact_mod_cast hp a
  have h3 := (hs ϑ hϑ).trans (add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 h1) (γ ϑ))
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), add_right_comm]
    at h3
  rw [EReal.coe_sub]
  exact EReal.sub_le_of_le_add h3

omit [Fintype α] in
/-- A gap changes by at most `2 η` if the means change by at most `η`. -/
lemma abs_gap_sub_gap_le [Finite α] [Nonempty α] {η : ℝ} {θ θ' : Θ}
    (hμ : ∀ a, |(M.target θ a)[id] - (M.target θ' a)[id]| ≤ η) (a : α) :
    |gap (M.target θ) a - gap (M.target θ') a| ≤ 2 * η := by
  have h1 := abs_ciSup_sub_ciSup_le (f := fun a ↦ (M.target θ a)[id])
    (g := fun a ↦ (M.target θ' a)[id]) (Set.finite_range _).bddAbove hμ
  have h2 := hμ a
  rw [abs_le] at h1 h2 ⊢
  simp only [gap]
  constructor <;> linarith

/-- The costs of a plan `p ≤ m` under two parameters whose means differ by at most `η`. -/
lemma allocationCost_le_of_close [Nonempty α] {η : ℝ} (hη : 0 ≤ η) {θ θ' : Θ}
    (hμ : ∀ a, |(M.target θ a)[id] - (M.target θ' a)[id]| ≤ η) {p : α → ℝ≥0} {m : ℕ}
    (hp : ∀ a, p a ≤ m) :
    allocationCost p (M.target θ) ≤
      allocationCost p (M.target θ') + 2 * Fintype.card α * η * m := by
  have h1 : 2 * Fintype.card α * η * m = ∑ _a : α, (m : ℝ) * (2 * η) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simp only [allocationCost]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h2 := (abs_le.1 (abs_gap_sub_gap_le hμ a)).2
  have h3 : (p a : ℝ) ≤ m := by exact_mod_cast hp a
  calc (p a : ℝ) * gap (M.target θ) a ≤ p a * (gap (M.target θ') a + 2 * η) := by
        gcongr; linarith
    _ ≤ _ := by rw [mul_add]; gcongr

/-- If the means move by less than half of the smallest gap, the best arm stays the first optimal
arm. -/
lemma firstArgmax_eq_bestArm [Nonempty α] (e : Fin (Fintype.card α) ≃ α) {η : ℝ} {θ θ' : Θ}
    (hgap : ∀ a ≠ bestArm (M.target θ), 2 * η < gap (M.target θ) a)
    (hμ : ∀ a, |(M.target θ' a)[id] - (M.target θ a)[id]| ≤ η) :
    firstArgmax e (fun a ↦ (M.target θ' a)[id]) = bestArm (M.target θ) := by
  by_contra hne
  have h1 := firstArgmax_spec e (fun a ↦ (M.target θ' a)[id]) (bestArm (M.target θ))
  have h2 := hgap _ hne
  rw [gap_eq_bestArm_sub] at h2
  have h3 := (abs_le.1 (hμ (firstArgmax e fun a ↦ (M.target θ' a)[id]))).2
  have h4 := (abs_le.1 (hμ (bestArm (M.target θ)))).1
  linarith

/-- [INC-P018, proof of Lemma `lem:run`, Step 1] The estimate exists as soon as one parameter is
compatible with the frequencies of the cells: the evidence is bounded below. -/
lemma ptcEstimates_nonempty {h m : ℕ} {r : ℝ} {γ : Θ → EReal} (hγ : ⨅ ϑ, γ ϑ ≠ ⊥)
    {X : α → ℕ → ℝ} {n : α → ℕ} (hn : ∀ a, n a ≤ m) {θ : Θ}
    (hθ : ∀ a, cellDist (M.target θ a) h (X a) (n a) ≤ r) :
    (M.ptcEstimates h r γ X n).Nonempty := by
  set D : Set Θ := {ϑ | ∀ a, cellDist (M.target ϑ a) h (X a) (n a) ≤ r} with hD
  set I := ⨅ ϑ ∈ D, M.totalEvidence h γ X n ϑ with hI
  have hbot : I ≠ ⊥ := by
    have h1 : (∑ _a : α, ((-(2 ^ h * Real.log (m + 1)) : ℝ) : EReal)) + ⨅ ϑ, γ ϑ ≤ I :=
      le_iInf₂ fun ϑ _ ↦ add_le_add (Finset.sum_le_sum fun a _ ↦
        neg_le_laplaceEvidence (hn a) _ _) (iInf_le _ ϑ)
    refine ne_bot_of_le_ne_bot ?_ h1
    rw [← EReal.coe_finsetSum]
    exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hγ⟩
  by_cases htop : I = ⊤
  · refine ⟨θ, hθ, ?_⟩
    rw [← hD, ← hI, htop]
    exact le_top.trans_eq (EReal.add_top_of_ne_bot (EReal.coe_ne_bot 1)).symm
  have hlt : I < 1 + I := by
    rw [← EReal.coe_toReal htop hbot]
    exact_mod_cast (by linarith : I.toReal < 1 + I.toReal)
  obtain ⟨ϑ, h⟩ := iInf_lt_iff.1 (hI.symm.trans_lt hlt)
  obtain ⟨hϑ, h⟩ := iInf_lt_iff.1 h
  exact ⟨ϑ, hϑ, h.le⟩

/-- [INC-P018, proof of Lemma `lem:run`, (eq:close)] On the good event, the means and the
divergences of the estimate are those of `θ`, up to `η`. -/
lemma ptcEstimate_close [Nonempty Θ] {h m n₀ : ℕ} {r η : ℝ} (hq : M.IsCellPrecision η h r)
    {γ : Θ → EReal} (hγ : ⨅ ϑ, γ ϑ ≠ ⊥) {X : α → ℕ → ℝ} {θ : Θ}
    (hX : X ∈ goodStacks (M.target θ) h r n₀ m) {n : α → ℕ} (hn : ∀ a, n₀ ≤ n a ∧ n a ≤ m) :
    (∀ a, |(M.target (M.ptcEstimate γ h r X n) a)[id] - (M.target θ a)[id]| ≤ η) ∧
      (∀ a ϑ, M.targetKL a (M.ptcEstimate γ h r X n) ϑ ≤
        M.targetKL a θ ϑ + ENNReal.ofReal η) ∧
      ∀ a ϑ, M.targetKL a θ ϑ ≤
        M.targetKL a (M.ptcEstimate γ h r X n) ϑ + ENNReal.ofReal η := by
  have hθ (a : α) : cellDist (M.target θ a) h (X a) (n a) ≤ r := hX (n a) (hn a) a
  have h1 : ∀ a, cellDist (M.target (M.ptcEstimate γ h r X n) a) h (X a) (n a) ≤ r :=
    (Classical.epsilon_spec (ptcEstimates_nonempty hγ (fun a ↦ (hn a).2) hθ)).1
  have h2 {θ₁ θ₂ : Θ} (h₁ : ∀ a, cellDist (M.target θ₁ a) h (X a) (n a) ≤ r)
      (h₂ : ∀ a, cellDist (M.target θ₂ a) h (X a) (n a) ≤ r) (a : α) :
      ∑ i, |(cellLaw (M.target θ₁ a) h).real {i} - (cellLaw (M.target θ₂ a) h).real {i}| ≤
        2 * r := by
    calc _ ≤ cellDist (M.target θ₁ a) h (X a) (n a) + cellDist (M.target θ₂ a) h (X a) (n a) := by
          unfold cellDist
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_sub_comm (cellFreq h (X a) (n a) i)]
          exact abs_sub_le _ _ _
      _ ≤ 2 * r := by linarith [h₁ a, h₂ a]
  exact ⟨fun a ↦ (hq.target_close a _ _ (h2 h1 hθ a)).1,
    fun a ↦ (hq.target_close a _ _ (h2 h1 hθ a)).2,
    fun a ↦ (hq.target_close a _ _ (h2 hθ h1 a)).2⟩

/-- [INC-P018, proof of Lemma `lem:run`, Step 4] If the evidence of each arm is at least its
information up to `c`, numbers of pulls that suffice at the level `L + K c` pass the test at the
level `L`. -/
lemma le_totalEvidence_of_isSufficient {h : ℕ} {γ : Θ → EReal} {X : α → ℕ → ℝ} {g L c : ℝ} {θ : Θ}
    (hfin : ∀ a ϑ, M.targetKL a θ ϑ ≠ ∞) {k : α} {p : α → ℕ}
    (hev : ∀ a ϑ, ((p a * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) - (c : EReal) ≤
      laplaceEvidence h (p a) (X a) (M.target ϑ a))
    (hs : M.IsSufficient γ g (L + Fintype.card α * c) θ k (fun a ↦ (p a : ℝ≥0))) :
    ∀ ϑ ∈ M.suboptimalBy k g, (L : EReal) ≤ M.totalEvidence h γ X p ϑ := by
  intro ϑ hϑ
  have h1 (a : α) : (p a * M.targetKL a θ ϑ : ℝ≥0∞) =
      ENNReal.ofReal (p a * (M.targetKL a θ ϑ).toReal) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (hfin a ϑ)]
  have h2 : (((∑ a, (p a * (M.targetKL a θ ϑ).toReal)) - Fintype.card α * c : ℝ) : EReal) ≤
      ∑ a, laplaceEvidence h (p a) (X a) (M.target ϑ a) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ ↦ hev a ϑ)
    simp_rw [h1, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (Nat.cast_nonneg (p _))
      (ENNReal.toReal_nonneg (a := M.targetKL _ θ ϑ))), ← EReal.coe_sub, ← EReal.coe_finsetSum]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 := hs ϑ hϑ
  have h4 : (∑ a, ((p a : ℝ≥0) : ℝ≥0∞) * M.targetKL a θ ϑ : ℝ≥0∞) =
      ENNReal.ofReal (∑ a, p a * (M.targetKL a θ ϑ).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← h1]; simp
  rw [h4, EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun a _ ↦ by positivity)] at h3
  refine le_trans ?_ (add_le_add_left h2 (γ ϑ))
  rw [EReal.coe_sub, sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  rw [EReal.coe_add] at h3
  exact EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)) |>.2 h3

lemma isSufficient_of_le {γ : Θ → EReal} {g L L' : ℝ} (hL : L' ≤ L) {θ : Θ} {k : α} {p : α → ℝ≥0}
    (hs : M.IsSufficient γ g L θ k p) : M.IsSufficient γ g L' θ k p :=
  fun ϑ hϑ ↦ (EReal.coe_le_coe_iff.2 hL).trans (hs ϑ hϑ)

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) {S : Schedule α} {g : ℝ} {T : ℕ}
  {γ : Θ → EReal} {X : α → ℕ → ℝ} {θ : Θ} {η c : ℝ} {n' : α → ℕ}

/-- [INC-P018, proof of Lemma `lem:run`, Steps 2 to 4] **One iteration.** Let the estimate be
`η`-close to `θ`. The state has no plan yet, or a plan which suffices for `θ` and costs little more
than `n°`. Then the learner commits to `k⋆`, or the next state has such a plan; if there was already
a plan, it is kept, and an arm is pulled. The numbers `n°` suffice at the level
`(1 + ξ_T) log T + K η m_T`; for `η = 0` this is the level that [INC-P018, prop:fixed] uses. -/
lemma ptcStep_of_close_of_level (hη : 0 ≤ η) (hc : 0 ≤ c) (hn₀ : 1 ≤ initialPulls T)
    (hfin : ∀ a ϑ, M.targetKL a θ ϑ ≠ ∞)
    (hgap : ∀ a ≠ bestArm (M.target θ), 2 * η < gap (M.target θ) a)
    (hnum : 4 * Fintype.card α * η * S.maxPulls T + Fintype.card α * c ≤
      S.slack T * Real.log T)
    (hn' : ∀ a, initialPulls T ≤ n' a ∧ n' a ≤ S.maxPulls T)
    (hs' : M.IsSufficient γ g ((1 + S.slack T) * Real.log T +
      Fintype.card α * η * S.maxPulls T) θ (bestArm (M.target θ)) (fun a ↦ (n' a : ℝ≥0)))
    {s : PTCState α} (hphase : s.phase = .explore)
    (hb : ∀ a, initialPulls T ≤ s.counts a ∧ s.counts a ≤ S.maxPulls T)
    (hp : ∀ k p, s.plan = some (k, p) → ∀ a, s.counts a ≤ p a ∧ p a ≤ S.maxPulls T)
    (hclose : (∀ a, |(M.target (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) a)[id] -
        (M.target θ a)[id]| ≤ η) ∧
      (∀ a ϑ, M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) ϑ ≤
        M.targetKL a θ ϑ + ENNReal.ofReal η) ∧
      ∀ a ϑ, M.targetKL a θ ϑ ≤
        M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) ϑ + ENNReal.ofReal η)
    (hev : ∀ a ϑ, ((s.counts a * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) -
      ((η * S.maxPulls T + c : ℝ) : EReal) ≤
        laplaceEvidence (S.level T) (s.counts a) (X a) (M.target ϑ a))
    (hJ : (s.plan = none ∧ s.margin = 0 ∧ ∀ a, s.counts a = initialPulls T) ∨
      ∃ p, s.plan = some (bestArm (M.target θ), p) ∧
        M.IsSufficient γ g ((1 + S.slack T) * Real.log T - Fintype.card α * η * S.maxPulls T) θ
          (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) ∧
        allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
          allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
            4 * Fintype.card α * η * S.maxPulls T) :
    M.ptcStep e S g T γ X s = { s with phase := .commit (bestArm (M.target θ)) } ∨
      (M.ptcStep e S g T γ X s).phase = .explore ∧
      (s.plan ≠ none → ∃ a, s.counts a < (M.ptcStep e S g T γ X s).counts a) ∧
      ∃ p, (M.ptcStep e S g T γ X s).plan = some (bestArm (M.target θ), p) ∧
        M.IsSufficient γ g ((1 + S.slack T) * Real.log T - Fintype.card α * η * S.maxPulls T) θ
          (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) ∧
        allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
          allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
            4 * Fintype.card α * η * S.maxPulls T := by
  obtain ⟨hμ, hκ, hκ'⟩ := hclose
  have hm0 : (0 : ℝ) ≤ Fintype.card α * η * S.maxPulls T := by positivity
  have hc0 : (0 : ℝ) ≤ Fintype.card α * c := by positivity
  have hcast {p : α → ℕ} (h : ∀ a, p a ≤ S.maxPulls T) (a : α) :
      ((p a : ℕ) : ℝ≥0) ≤ (S.maxPulls T : ℕ) := by exact_mod_cast h a
  have hbest := firstArgmax_eq_bestArm e hgap hμ
  unfold StructuredModel.ptcStep
  rw [hphase]
  dsimp only
  generalize M.ptcEstimate γ (S.level T) (S.radius T) X s.counts = θ' at hμ hκ hκ' hbest ⊢
  unfold StructuredModel.ptcDecide
  dsimp only
  rw [hbest]
  split_ifs with htest
  · exact .inl rfl
  right
  rcases hJ with ⟨hplan, hmargin, hcounts⟩ | ⟨p, hplan, hsuff, hcost⟩
  · -- the first plan
    have h1 : M.IsSufficient γ g ((1 + (s.margin + 1) * S.slack T) * Real.log T) θ'
        (bestArm (M.target θ)) (fun a ↦ (n' a : ℝ≥0)) := by
      refine isSufficient_of_le ?_ (isSufficient_of_close hη hκ' (hcast fun a ↦ (hn' a).2) hs')
      rw [hmargin, Nat.cast_zero]
      linarith
    have hle (a : α) : (s.counts a : ℝ≥0) ≤ n' a := by
      rw [hcounts a]; exact_mod_cast (hn' a).1
    have hex : ∃ q : α → ℝ≥0, (∀ a, s.counts a ≤ q a ∧ q a ≤ S.maxPulls T) ∧
        M.IsSufficient γ g ((1 + (s.margin + 1) * S.slack T) * Real.log T) θ'
          (bestArm (M.target θ)) q := ⟨_, fun a ↦ ⟨hle a, hcast (fun a ↦ (hn' a).2) a⟩, h1⟩
    have hspec := Classical.epsilon_spec (ptcPlans_nonempty
      (fun a ↦ ⟨hle a, hcast (fun a ↦ (hn' a).2) a⟩) h1)
    simp only [hplan, StructuredModel.ptcReplan, ite_eq_left hex]
    refine ⟨trivial, fun h ↦ (h rfl).elim, _, rfl, ?_, ?_⟩
    · have h2 := isSufficient_of_close hη hκ (hcast fun a ↦ (hspec.1 a).2) hspec.2.1
      exact isSufficient_of_le (by rw [hmargin, Nat.cast_zero, zero_add, one_mul]) h2
    · have h2 := hspec.2.2 _ (fun a ↦ ⟨hle a, hcast (fun a ↦ (hn' a).2) a⟩) h1
      have h3 := allocationCost_le_of_close (M := M) hη (fun a ↦ (abs_sub_comm _ _).trans_le (hμ a))
        (hcast fun a ↦ (hspec.1 a).2)
      have h4 := allocationCost_le_of_close (M := M) hη hμ (hcast fun a ↦ (hn' a).2)
      linarith
  · -- the plan is kept
    have hpb := hp _ _ hplan
    have h1 : M.IsSufficient γ g ((1 + 1 / 2 * S.slack T) * Real.log T) θ'
        (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) :=
      isSufficient_of_le (by linarith)
        (isSufficient_of_close hη hκ' (hcast fun a ↦ (hpb a).2) hsuff)
    have hne : p ≠ s.counts := by
      rintro rfl
      refine htest (le_totalEvidence_of_isSufficient hfin hev (isSufficient_of_le ?_ hsuff))
      linarith
    simp only [hplan, ite_eq_left (And.intro rfl (And.intro hne h1))]
    refine ⟨hphase, fun _ ↦ ?_, p, rfl, hsuff, hcost⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
    have h2 := (hpb a).1
    have h3 := (hb a).1
    exact ⟨a, lt_min (by omega) (by omega)⟩

/-- [INC-P018, proof of Lemma `lem:run`] **The run commits to `k⋆`**, if all the estimates are
`η`-close to `θ`, and its exploration costs little more than `n°`. The numbers `n°` suffice at the
level of `ptcStep_of_close_of_level`. -/
lemma exists_ptcState_commit_of_level (hT : S.start ≤ T) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hn₀ : 1 ≤ initialPulls T) (hfin : ∀ a ϑ, M.targetKL a θ ϑ ≠ ∞)
    (hgap : ∀ a ≠ bestArm (M.target θ), 2 * η < gap (M.target θ) a)
    (hnum : 4 * Fintype.card α * η * S.maxPulls T + Fintype.card α * c ≤
      S.slack T * Real.log T)
    (hn' : ∀ a, initialPulls T ≤ n' a ∧ n' a ≤ S.maxPulls T)
    (hs' : M.IsSufficient γ g ((1 + S.slack T) * Real.log T +
      Fintype.card α * η * S.maxPulls T) θ (bestArm (M.target θ)) (fun a ↦ (n' a : ℝ≥0)))
    (hclose : ∀ n : α → ℕ, (∀ a, initialPulls T ≤ n a ∧ n a ≤ S.maxPulls T) →
      (∀ a, |(M.target (M.ptcEstimate γ (S.level T) (S.radius T) X n) a)[id] -
        (M.target θ a)[id]| ≤ η) ∧
      (∀ a ϑ, M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X n) ϑ ≤
        M.targetKL a θ ϑ + ENNReal.ofReal η) ∧
      ∀ a ϑ, M.targetKL a θ ϑ ≤
        M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X n) ϑ + ENNReal.ofReal η)
    (hev : ∀ a ϑ, ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
      ((n * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) - ((η * S.maxPulls T + c : ℝ) : EReal) ≤
        laplaceEvidence (S.level T) n (X a) (M.target ϑ a)) :
    ∃ i, (∀ j < i, (M.ptcState e S g T γ X j).phase = .explore) ∧
      (M.ptcState e S g T γ X i).phase = .commit (bestArm (M.target θ)) ∧
      allocationCost (fun a ↦ ((M.ptcState e S g T γ X i).counts a : ℝ≥0)) (M.target θ) ≤
        allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
          4 * Fintype.card α * η * S.maxPulls T := by
  have hb (i : ℕ) (a : α) : initialPulls T ≤ (M.ptcState e S g T γ X i).counts a ∧
      (M.ptcState e S g T γ X i).counts a ≤ S.maxPulls T :=
    ⟨ptcState_counts_mono e g γ X hT a (Nat.zero_le i), (ptcState_bounds e g γ X hT i).1 a⟩
  have hmono {p q : α → ℕ} (h : ∀ a, p a ≤ q a) :
      allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
        allocationCost (fun a ↦ (q a : ℝ≥0)) (M.target θ) :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
      (by dsimp only; exact_mod_cast h a) gap_nonneg
  have hm0 : (0 : ℝ) ≤ 4 * Fintype.card α * η * S.maxPulls T := by positivity
  -- the invariant of the exploration
  have hJ (i : ℕ) (hi : ∀ j ≤ i, (M.ptcState e S g T γ X j).phase = .explore) :
      ((M.ptcState e S g T γ X i).plan = none ∧ (M.ptcState e S g T γ X i).margin = 0 ∧
        ∀ a, (M.ptcState e S g T γ X i).counts a = initialPulls T) ∨
      ∃ p, (M.ptcState e S g T γ X i).plan = some (bestArm (M.target θ), p) ∧
        M.IsSufficient γ g ((1 + S.slack T) * Real.log T - Fintype.card α * η * S.maxPulls T) θ
          (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) ∧
        allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
          allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
            4 * Fintype.card α * η * S.maxPulls T := by
    induction i with
    | zero => exact .inl ⟨rfl, rfl, fun _ ↦ rfl⟩
    | succ i ih =>
      rcases ptcStep_of_close_of_level e hη hc hn₀ hfin hgap hnum hn' hs' (hi i i.le_succ) (hb i)
        (ptcState_bounds e g γ X hT i).2 (hclose _ (hb i)) (fun a ϑ ↦ hev a ϑ _ (hb i a))
        (ih fun j hj ↦ hi j (hj.trans i.le_succ)) with h | ⟨-, -, h⟩
      · have := hi (i + 1) le_rfl
        rw [ptcState_succ, h] at this
        cases this
      · rw [ptcState_succ]
        exact .inr h
  have hstep (i : ℕ) (hi : ∀ j ≤ i, (M.ptcState e S g T γ X j).phase = .explore) :=
    ptcStep_of_close_of_level e hη hc hn₀ hfin hgap hnum hn' hs' (hi i le_rfl) (hb i)
      (ptcState_bounds e g γ X hT i).2 (hclose _ (hb i)) (fun a ϑ ↦ hev a ϑ _ (hb i a)) (hJ i hi)
  -- the exploration ends, since every iteration but the first one makes a pull
  have hex : ∃ i, (M.ptcState e S g T γ X i).phase ≠ .explore := by
    by_contra! hcon
    have hsum (i : ℕ) : i ≤ ∑ a, (M.ptcState e S g T γ X (i + 1)).counts a := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hpl : (M.ptcState e S g T γ X (i + 1)).plan ≠ none := by
          rcases hstep i (fun j _ ↦ hcon j) with h | ⟨-, -, p, h, -⟩
          · have := hcon (i + 1)
            rw [ptcState_succ, h] at this
            cases this
          · rw [ptcState_succ, h]; exact Option.some_ne_none _
        rcases hstep (i + 1) (fun j _ ↦ hcon j) with h | ⟨-, h, -⟩
        · have := hcon (i + 1 + 1)
          rw [ptcState_succ, h] at this
          cases this
        · obtain ⟨a, ha⟩ := h hpl
          rw [← ptcState_succ] at ha
          exact Nat.succ_le_of_lt (ih.trans_lt (Finset.sum_lt_sum (fun b _ ↦
            ptcState_counts_mono e g γ X hT b (Nat.le_succ _)) ⟨a, Finset.mem_univ a, ha⟩))
    have h1 := hsum (Fintype.card α * S.maxPulls T + 1)
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      (hb (Fintype.card α * S.maxPulls T + 1 + 1) a).2
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    omega
  classical
  have hlt : ∀ j < Nat.find hex, (M.ptcState e S g T γ X j).phase = .explore := fun j hj ↦
    not_not.1 (Nat.find_min hex hj)
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ Nat.find_spec hex (by rw [h]; rfl)
  have hle : ∀ j ≤ i, (M.ptcState e S g T γ X j).phase = .explore := fun j hj ↦
    hlt j (by omega)
  rcases hstep i hle with h | ⟨h, -⟩
  swap
  · exact (Nat.find_spec hex (by rw [hi, ptcState_succ, h])).elim
  refine ⟨i + 1, hi ▸ hlt, by rw [ptcState_succ, h], ?_⟩
  rw [ptcState_succ, h]
  rcases hJ i hle with ⟨-, -, h1⟩ | ⟨p, h1, -, h2⟩
  · have := hmono fun a ↦ (h1 a).trans_le (hn' a).1
    have hK : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    dsimp only
    linarith
  · exact (hmono fun a ↦ ((ptcState_bounds e g γ X hT i).2 _ _ h1 a).1).trans h2

omit [Nonempty Θ] in
/-- The level `(1 + 2 ξ_T) log T` of [INC-P018, (eq:good-plan)] is at least that of
`ptcStep_of_close_of_level`. -/
lemma isSufficient_level_of_two_mul (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hnum : 4 * Fintype.card α * η * S.maxPulls T + Fintype.card α * c ≤
      S.slack T * Real.log T)
    (hs' : M.IsSufficient γ g ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
      (fun a ↦ (n' a : ℝ≥0))) :
    M.IsSufficient γ g ((1 + S.slack T) * Real.log T + Fintype.card α * η * S.maxPulls T) θ
      (bestArm (M.target θ)) (fun a ↦ (n' a : ℝ≥0)) := by
  have hm0 : (0 : ℝ) ≤ Fintype.card α * η * S.maxPulls T := by positivity
  have hc0 : (0 : ℝ) ≤ Fintype.card α * c := by positivity
  exact isSufficient_of_le (by linarith) hs'

/-- `ptcStep_of_close_of_level` at the level `(1 + 2 ξ_T) log T`. -/
lemma ptcStep_of_close (hη : 0 ≤ η) (hc : 0 ≤ c) (hn₀ : 1 ≤ initialPulls T)
    (hfin : ∀ a ϑ, M.targetKL a θ ϑ ≠ ∞)
    (hgap : ∀ a ≠ bestArm (M.target θ), 2 * η < gap (M.target θ) a)
    (hnum : 4 * Fintype.card α * η * S.maxPulls T + Fintype.card α * c ≤
      S.slack T * Real.log T)
    (hn' : ∀ a, initialPulls T ≤ n' a ∧ n' a ≤ S.maxPulls T)
    (hs' : M.IsSufficient γ g ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
      (fun a ↦ (n' a : ℝ≥0)))
    {s : PTCState α} (hphase : s.phase = .explore)
    (hb : ∀ a, initialPulls T ≤ s.counts a ∧ s.counts a ≤ S.maxPulls T)
    (hp : ∀ k p, s.plan = some (k, p) → ∀ a, s.counts a ≤ p a ∧ p a ≤ S.maxPulls T)
    (hclose : (∀ a, |(M.target (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) a)[id] -
        (M.target θ a)[id]| ≤ η) ∧
      (∀ a ϑ, M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) ϑ ≤
        M.targetKL a θ ϑ + ENNReal.ofReal η) ∧
      ∀ a ϑ, M.targetKL a θ ϑ ≤
        M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts) ϑ + ENNReal.ofReal η)
    (hev : ∀ a ϑ, ((s.counts a * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) -
      ((η * S.maxPulls T + c : ℝ) : EReal) ≤
        laplaceEvidence (S.level T) (s.counts a) (X a) (M.target ϑ a))
    (hJ : (s.plan = none ∧ s.margin = 0 ∧ ∀ a, s.counts a = initialPulls T) ∨
      ∃ p, s.plan = some (bestArm (M.target θ), p) ∧
        M.IsSufficient γ g ((1 + S.slack T) * Real.log T - Fintype.card α * η * S.maxPulls T) θ
          (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) ∧
        allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
          allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
            4 * Fintype.card α * η * S.maxPulls T) :
    M.ptcStep e S g T γ X s = { s with phase := .commit (bestArm (M.target θ)) } ∨
      (M.ptcStep e S g T γ X s).phase = .explore ∧
      (s.plan ≠ none → ∃ a, s.counts a < (M.ptcStep e S g T γ X s).counts a) ∧
      ∃ p, (M.ptcStep e S g T γ X s).plan = some (bestArm (M.target θ), p) ∧
        M.IsSufficient γ g ((1 + S.slack T) * Real.log T - Fintype.card α * η * S.maxPulls T) θ
          (bestArm (M.target θ)) (fun a ↦ (p a : ℝ≥0)) ∧
        allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
          allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
            4 * Fintype.card α * η * S.maxPulls T :=
  ptcStep_of_close_of_level e hη hc hn₀ hfin hgap hnum hn'
    (isSufficient_level_of_two_mul hη hc hnum hs') hphase hb hp hclose hev hJ

/-- `exists_ptcState_commit_of_level` at the level `(1 + 2 ξ_T) log T`, that of
[INC-P018, (eq:good-plan)]. -/
lemma exists_ptcState_commit (hT : S.start ≤ T) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hn₀ : 1 ≤ initialPulls T) (hfin : ∀ a ϑ, M.targetKL a θ ϑ ≠ ∞)
    (hgap : ∀ a ≠ bestArm (M.target θ), 2 * η < gap (M.target θ) a)
    (hnum : 4 * Fintype.card α * η * S.maxPulls T + Fintype.card α * c ≤
      S.slack T * Real.log T)
    (hn' : ∀ a, initialPulls T ≤ n' a ∧ n' a ≤ S.maxPulls T)
    (hs' : M.IsSufficient γ g ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
      (fun a ↦ (n' a : ℝ≥0)))
    (hclose : ∀ n : α → ℕ, (∀ a, initialPulls T ≤ n a ∧ n a ≤ S.maxPulls T) →
      (∀ a, |(M.target (M.ptcEstimate γ (S.level T) (S.radius T) X n) a)[id] -
        (M.target θ a)[id]| ≤ η) ∧
      (∀ a ϑ, M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X n) ϑ ≤
        M.targetKL a θ ϑ + ENNReal.ofReal η) ∧
      ∀ a ϑ, M.targetKL a θ ϑ ≤
        M.targetKL a (M.ptcEstimate γ (S.level T) (S.radius T) X n) ϑ + ENNReal.ofReal η)
    (hev : ∀ a ϑ, ∀ n ∈ Set.Icc (initialPulls T) (S.maxPulls T),
      ((n * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) - ((η * S.maxPulls T + c : ℝ) : EReal) ≤
        laplaceEvidence (S.level T) n (X a) (M.target ϑ a)) :
    ∃ i, (∀ j < i, (M.ptcState e S g T γ X j).phase = .explore) ∧
      (M.ptcState e S g T γ X i).phase = .commit (bestArm (M.target θ)) ∧
      allocationCost (fun a ↦ ((M.ptcState e S g T γ X i).counts a : ℝ≥0)) (M.target θ) ≤
        allocationCost (fun a ↦ (n' a : ℝ≥0)) (M.target θ) + Fintype.card α +
          4 * Fintype.card α * η * S.maxPulls T :=
  exists_ptcState_commit_of_level e hT hη hc hn₀ hfin hgap hnum hn'
    (isSufficient_level_of_two_mul hη hc hnum hs') hclose hev

end Deterministic

/-- [INC-P018, (eq:T1)] For a slow schedule and `T` large,
`4 K η_T m_T + K M_T log (m_T + 1) ≤ ξ_T log T`. -/
lemma eventually_margin_le {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
    {M : StructuredModel Θ α ι} {S : Schedule α} (hS : M.IsSlowSchedule S) :
    ∀ᶠ T : ℕ in atTop, 4 * Fintype.card α * (S.width T ^ 3)⁻¹ * S.maxPulls T +
      Fintype.card α * (2 ^ S.level T * Real.log (S.maxPulls T + 1)) ≤
        S.slack T * Real.log T := by
  have h1 : Tendsto (fun T : ℕ ↦ S.width T ^ (3 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (hS.tendsto_width.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually_ge_atTop (9 * Fintype.card α : ℝ), eventually_ge_atTop S.start]
    with T hw hT
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hw0 : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT')
  have hL := one_le_log_of_start_le hS hT'
  have h2 := inv_width_mul_maxPulls_le hS hT'
  have h3 := hS.cells_mul_log_le T hT'
  have h4 : S.slack T = S.width T ^ (3 / 2 : ℝ) / S.width T ^ 2 := by
    rw [Schedule.slack, ← Real.rpow_natCast, ← Real.rpow_sub hw0]
    norm_num
  calc _ = 4 * Fintype.card α * ((S.width T ^ 3)⁻¹ * S.maxPulls T) +
        Fintype.card α * (2 ^ S.level T * Real.log (S.maxPulls T + 1)) := by ring
    _ ≤ 4 * Fintype.card α * (2 * Real.log T / S.width T ^ 2) +
        Fintype.card α * (Real.log T / S.width T ^ 2) := by gcongr
    _ = 9 * Fintype.card α / S.width T ^ 2 * Real.log T := by ring
    _ ≤ S.slack T * Real.log T := by rw [h4]; gcongr

/-- [INC-P018, Lemma `lem:run`] Let the schedule be slow and `θ ∈ Θ_1`. There is `T_1`, which
depends on `θ` and on the schedule only, such that the following holds for every `T ≥ T_1`, every
prior evidence and every `g_T ∈ [0, 1]`. On the good event `Ω_T`, suppose that there is
`n° ∈ {n_0, …, m_T}^K` with `∑_k n°_k κ_k(θ, ϑ) + 𝔾_T(ϑ) ≥ (1 + 2 ξ_T) log T` for every
`ϑ ∈ 𝓑^{g_T}_{k⋆}`. Then `Plan-Test-Commit` commits to `k⋆`, and
`R_T ≤ ∑_{k ≠ k⋆} Δ_k n°_k + K + 4 K η_T m_T`, with `η_T = w_T^{-3}`. Of the prior evidence, only
(G2) is used, and `g_T ∈ [0, 1]` is not used. -/
@[nolint unusedArguments]
theorem one_plan {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    {S : Schedule α} (hS : M.IsSlowSchedule S) {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ T₁ : ℕ, ∀ (e : Fin (Fintype.card α) ≃ α) (T : ℕ), T₁ ≤ T →
      ∀ (𝒵 : Type*) [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵) (G : 𝒵 → Θ → EReal),
        (∀ ϑ, IsProbabilityMeasure (P ϑ)) → IsPriorEvidence P G → ∀ g ∈ Set.Icc (0 : ℝ) 1,
      ∀ (z : 𝒵), ∀ X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T)
          (S.maxPulls T),
      ∀ n : α → ℕ, (∀ k, n k ∈ Set.Icc (initialPulls T) (S.maxPulls T)) →
        M.IsSufficient (G z) g ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
          (fun k ↦ (n k : ℝ≥0)) →
        M.PTCCommits e S g T (G z) X (bestArm (M.target θ)) ∧
        onlineRegret (M.target θ) (M.ptcHist e S g T (G z) X) ≤
          ∑ k, gap (M.target θ) k * n k + Fintype.card α +
            4 * Fintype.card α * (S.width T ^ 3)⁻¹ * S.maxPulls T := by
  have hη : Tendsto (fun T : ℕ ↦ 2 * (S.width T ^ 3)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop three_ne_zero).comp
      (hS.tendsto_width.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop.const_mul 2
  have hgap : ∀ᶠ T : ℕ in atTop, ∀ a, a ≠ bestArm (M.target θ) →
      2 * (S.width T ^ 3)⁻¹ < gap (M.target θ) a := eventually_all.2 fun a ↦ by
    by_cases ha : a = bestArm (M.target θ)
    · simp [ha]
    · filter_upwards [hη.eventually_lt_const (hθ a ha)] with T hT _ using hT
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (hgap.and ((eventually_margin_le hS).and (eventually_ge_atTop S.start)))
  refine ⟨T₁, fun e T hT 𝒵 _ P G _ hG g _ z X hX n hn hs ↦ ?_⟩
  obtain ⟨hgapT, hnum, hST⟩ := hT₁ T hT
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  have hw0 : 0 < S.width T := zero_lt_one.trans_le (S.one_le_width T hT')
  have hn₀ : 1 ≤ initialPulls T := Nat.one_le_ceil_iff.2
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_log_of_start_le hS hT')))
  obtain ⟨i, hi, hk, hcost⟩ := exists_ptcState_commit (n' := n) e hST
    (inv_nonneg.2 (pow_nonneg hw0.le 3))
    (mul_nonneg (by positivity) (Real.log_nonneg (by simp))) hn₀
    (fun a ϑ ↦ hM.targetKL_ne_top a θ ϑ) hgapT hnum hn hs
    (fun n hn ↦ ptcEstimate_close (hS.isCellPrecision T hT') (hG.iInf_ne_bot z) hX hn)
    ((evidence_ge hK hM hS θ hT').2.1 X hX)
  refine ⟨⟨i, hk⟩, (onlineRegret_ptcHist_le e g (G z) X hST hi hk gap_bestArm).trans ?_⟩
  simpa only [allocationCost, NNReal.coe_natCast, mul_comm (gap _ _)] using hcost

end Incognita.P018
