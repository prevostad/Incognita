/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmBoxPrior
public import Incognita.P001.TwoArmReductionPrior
public import Incognita.P001.TwoArmRelaxLattice
public import Incognita.P001.TwoArmRelaxPath

/-! # P001, `prop:K2-relax`: the block-revealing relaxation

The proof of the frozen statement `Incognita.Statements.P001.twoArm_relaxation`, as in the paper.
Fix a discrete policy `π` (the proof does not use that it is batched) and write `τ` for its
allocation run on the data `x = (ζ, Y)`.

* **The two hypotheses** (`lintegral_risk_twoPointPrior_eq`): under `h = (m + v, m - v)` the gap is
  `2|v|`, so `∫ r(π, h) Π_{λ,d}(dh) = ½ E_{ℙ_{-d}}[2d τ_1(1)] + ½ E_{ℙ_{+d}}[2d τ_2(1)]`.
* **Step 1, the lattice path of the completed blocks.** Block `a` of arm `1` (`[(a-1)ε, aε]`) is
  completed when `τ_1` reaches `aε`; block `b` of arm `2` when `τ_2` reaches `bε`. With
  `H_{ba} = {∃ s, bε ≤ τ_2(s) ∧ τ_1(s) < aε}` (block `b` of arm `2` is completed before block `a` of
  arm `1`), the path steps right from `(a, b)` (in the paper's coordinates shifted by `(1, 1)`) on
  `R_{ab} = {aε ≤ τ_1(1)} ∖ H_{ba} ∩ (H_{b-1,a} or b = 1)` and up on
  `A_{ab} = H_{ba} ∖ H_{b,a-1}` (or `a = 1`); ties go to the right step first, as in the paper.
* **Step 2**: `R_{ab}, A_{ab} ∈ 𝒦_{o_{ab}}`, `o_{ab} = (aε, bε)` (`TwoArmRelaxPath`).
* **Step 3**: each completed block of arm `1` is one right step, so `ε ∑ 1_{R_{ab}} ≤ τ_1(1)`, and
  the same upward (`sum_indicator_le`); with the cost identity (`twoArm_reduction_prior`), the
  Bayes risk is at least the cost of the lattice path under `ℚ`.
* **Step 4**: the cost of the lattice path is at least `L_ε(d, λ)` (`revealValue_le_cost`).

## Main statements

* `Incognita.P001.lintegral_risk_twoPointPrior_eq`: the Bayes risk under the two hypotheses.
* `Incognita.P001.revealValue_le_lintegral_risk`: the first claim of `prop:K2-relax`.
* `Incognita.P001.twoArm_relaxation` [INC-P001, Proposition `prop:K2-relax`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.TwoArm

section Risk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- Under `h = (m + v, m - v)`, `v ≥ 0`, the regret is `2v τ_2(1)`. -/
lemma loss_add_sub {m v : ℝ} (hv : 0 ≤ v) (ω : Omega (Fin 2)) :
    loss (Fin 2) ![m + v, m - v] ω = 2 * v * ω.2 1 1 := by
  have hsup : (⨆ i, (![m + v, m - v] : Fin 2 → ℝ) i) = m + v :=
    le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_rfl, by simp; linarith⟩))
      (le_ciSup_of_le (Finite.bddAbove_range _) 0 le_rfl)
  rw [loss, hsup, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Under `h = (m - v, m + v)`, `v ≥ 0`, the regret is `2v τ_1(1)`. -/
lemma loss_sub_add {m v : ℝ} (hv : 0 ≤ v) (ω : Omega (Fin 2)) :
    loss (Fin 2) ![m - v, m + v] ω = 2 * v * ω.2 1 0 := by
  have hsup : (⨆ i, (![m - v, m + v] : Fin 2 → ℝ) i) = m + v :=
    le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨by simp; linarith, le_rfl⟩))
      (le_ciSup_of_le (Finite.bddAbove_range _) 1 le_rfl)
  rw [loss, hsup, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `ℙ_v` is a probability for `λ > 0`. -/
lemma isProbabilityMeasure_priorLaw (hP : IsStrongModel (Fin 2) P U Y) {lam : ℝ}
    (hlam : 0 < lam) (v : ℝ) : IsProbabilityMeasure (priorLaw P U Y lam v) := by
  have := hP.isProbabilityMeasure
  rw [priorLaw, meanPrior_of_pos hlam]
  infer_instance

/-- An integral under `ℙ_v` is the integral over the common mean `m ∼ π_λ` of the integral under the
instance `h = (m + v, m - v)`. -/
lemma lintegral_priorLaw (hP : IsStrongModel (Fin 2) P U Y) (lam v : ℝ)
    {G : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂priorLaw P U Y lam v =
      ∫⁻ m, ∫⁻ ω, G (U ω, drift (Fin 2) ![m + v, m - v] (Y ω)) ∂P ∂meanPrior lam := by
  have := sFinite_meanPrior lam
  have := hP.isProbabilityMeasure
  rw [priorLaw, lintegral_map hG (measurable_priorLaw_map hP v),
    lintegral_prod (fun p : ℝ × Ω ↦ G (U p.2, drift (Fin 2) ![p.1 + v, p.1 - v] (Y p.2)))
      (hG.comp (measurable_priorLaw_map hP v)).aemeasurable]

/-- **The Bayes risk under the two hypotheses** [INC-P001, Proposition `prop:K2-relax`, Step 3,
first line]: `∫ r(π, h) Π_{λ,d}(dh) = ½ E_{ℙ_{-d}}[2d τ_1(1)] + ½ E_{ℙ_{+d}}[2d τ_2(1)]`. -/
lemma lintegral_risk_twoPointPrior_eq (hP : IsStrongModel (Fin 2) P U Y)
    (π : DiscretePolicy (Fin 2)) {lam d : ℝ} (hlam : 0 < lam) (hd : 0 ≤ d) :
    ∫⁻ h, π.risk P U Y h ∂twoPointPrior lam d =
      (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 0) ∂priorLaw P U Y lam (-d) +
        (1 / 2 : ℝ≥0∞) *
          ∫⁻ x, ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 1) ∂priorLaw P U Y lam d := by
  have := hP.isProbabilityMeasure
  have hrm : Measurable fun h ↦ π.risk P U Y h := by
    simp_rw [risk_eq_risk_law hP π]
    have : IsFiniteMeasure (π.law P U Y) := by unfold DiscretePolicy.law; infer_instance
    exact measurable_risk _
  have hfm : Measurable fun p : ℝ × ℝ ↦ (![p.1 + p.2, p.1 - p.2] : Fin 2 → ℝ) := by fun_prop
  have hG : ∀ k : Fin 2, Measurable fun x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) ↦
      ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 k) := fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_alloc_data_apply π 1 k))
  have hrisk : ∀ m, π.risk P U Y ![m + d, m - d] =
      ∫⁻ ω, ENNReal.ofReal (2 * d * π.alloc (U ω) (drift (Fin 2) ![m + d, m - d] (Y ω)) 1 1) ∂P :=
    fun m ↦ lintegral_congr fun ω ↦ by rw [loss_add_sub hd]; rfl
  have hrisk' : ∀ m, π.risk P U Y ![m + -d, m - -d] =
      ∫⁻ ω, ENNReal.ofReal (2 * d * π.alloc (U ω) (drift (Fin 2) ![m + -d, m - -d] (Y ω)) 1 0)
        ∂P := fun m ↦ lintegral_congr fun ω ↦ by
    rw [show (![m + -d, m - -d] : Fin 2 → ℝ) = ![m - d, m + d] by
      ext k; fin_cases k <;> simp [sub_eq_add_neg], loss_sub_add hd]
    rfl
  rw [lintegral_priorLaw hP _ _ (hG 0), lintegral_priorLaw hP _ _ (hG 1), meanPrior_of_pos hlam,
    twoPointPrior, lintegral_map hrm hfm,
    lintegral_prod (fun p : ℝ × ℝ ↦ π.risk P U Y ![p.1 + p.2, p.1 - p.2])
      (hrm.comp hfm).aemeasurable,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left]
  · refine lintegral_congr fun m ↦ ?_
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac, hrisk,
      hrisk', smul_eq_mul, mul_add, add_comm]
  · have := sFinite_meanPrior lam
    exact ((hG 0).comp (measurable_priorLaw_map hP (-d))).lintegral_prod_right'.const_mul _

end Risk

section Path

/-! ### The lattice path of the completed blocks

The combinatorics of Steps 1 and 3, for a predicate `H b a` ("block `b` of arm `2` is completed
before block `a` of arm `1`"), antitone in `b` and monotone in `a`, and `reach a` ("block `a` of arm
`1` is completed"). The right step from `(a, b)` is
`1 ≤ a ∧ 1 ≤ b ∧ (reach a ∧ ¬H b a) ∧ (b = 1 ∨ H (b - 1) a)`, the up step
`1 ≤ a ∧ 1 ≤ b ∧ H b a ∧ (a = 1 ∨ ¬H b (a - 1))`. -/

variable {H : ℕ → ℕ → Prop} {reach : ℕ → Prop}

/-- **A visited state is left by a step**: if `H b a` fails then block `a` of arm `1` is completed
(`hreach`, for `a + b ≤ n`). -/
lemma step_of_visit (hanti : ∀ b b' a, H b a → b' ≤ b → H b' a)
    (hmono : ∀ b a a', H b a → a ≤ a' → H b a') {n : ℕ}
    (hreach : ∀ a b, a + b ≤ n → ¬H b a → reach a) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ n)
    (hvis : (a = 1 ∧ b = 1) ∨
      (1 ≤ a - 1 ∧ 1 ≤ b ∧ (reach (a - 1) ∧ ¬H b (a - 1)) ∧ (b = 1 ∨ H (b - 1) (a - 1))) ∨
      (1 ≤ a ∧ 1 ≤ b - 1 ∧ H (b - 1) a ∧ (a = 1 ∨ ¬H (b - 1) (a - 1)))) :
    (1 ≤ a ∧ 1 ≤ b ∧ (reach a ∧ ¬H b a) ∧ (b = 1 ∨ H (b - 1) a)) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ H b a ∧ (a = 1 ∨ ¬H b (a - 1))) := by
  by_cases hH : H b a
  · refine Or.inr ⟨ha, hb, hH, ?_⟩
    rcases Nat.eq_or_lt_of_le ha with h1 | h1
    · exact Or.inl h1.symm
    refine Or.inr ?_
    rcases hvis with hv | hv | hv
    · omega
    · exact hv.2.2.1.2
    · rcases hv.2.2.2 with h | h
      · omega
      · exact fun h' ↦ h (hanti _ _ _ h' (Nat.sub_le b 1))
  · refine Or.inl ⟨ha, hb, ⟨hreach a b hab hH, hH⟩, ?_⟩
    rcases Nat.eq_or_lt_of_le hb with h1 | h1
    · exact Or.inl h1.symm
    refine Or.inr ?_
    rcases hvis with hv | hv | hv
    · omega
    · rcases hv.2.2.2 with h | h
      · omega
      · exact hmono _ _ _ h (Nat.sub_le a 1)
    · exact hv.2.2.1

/-- **A state is reached from one side only**: the right step from `(a, b + 1)` and the up step
from `(a + 1, b)` exclude each other. -/
lemma not_right_and_up {a b : ℕ}
    (hR : 1 ≤ a ∧ 1 ≤ b + 1 ∧ (reach a ∧ ¬H (b + 1) a) ∧ (b + 1 = 1 ∨ H (b + 1 - 1) a))
    (hA : 1 ≤ a + 1 ∧ 1 ≤ b ∧ H b (a + 1) ∧ (a + 1 = 1 ∨ ¬H b (a + 1 - 1))) : False := by
  obtain ⟨-, hb, -, h2 | h2⟩ := hA
  · omega
  obtain ⟨-, -, -, h1 | h1⟩ := hR
  · omega
  simp only [Nat.add_sub_cancel] at h1 h2
  exact h2 h1

/-- **Counting the steps**: if each counted state `(a, j - a)` has a key in `[1, N]`, and the key
determines the state, at most `N` states are counted. -/
lemma sum_sum_ite_le {n : ℕ} (Q : ℕ → ℕ → Prop) [∀ a b, Decidable (Q a b)] (key : ℕ → ℕ → ℕ)
    (N : ℕ) (hkey : ∀ j a, a ≤ j → Q a (j - a) → 1 ≤ key a (j - a) ∧ key a (j - a) ≤ N)
    (hinj : ∀ j a j' a', a ≤ j → a' ≤ j' → Q a (j - a) → Q a' (j' - a') →
      key a (j - a) = key a' (j' - a') → j = j' ∧ a = a') :
    ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
      (if Q a (j - a) then (1 : ℝ≥0∞) else 0) ≤ N := by
  rw [Finset.sum_sigma', Finset.sum_boole]
  refine Nat.cast_le.2 ((Finset.card_le_card_of_injOn (t := Finset.Icc 1 N)
    (fun p ↦ key p.2 (p.1 - p.2)) ?_ ?_).trans (by simp))
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_range, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact hkey p.1 p.2 (Nat.lt_succ_iff.1 hp.1.2) hp.2
  · intro p hp p' hp' he
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_range, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨h1, h2⟩ := hinj p.1 p.2 p'.1 p'.2 (Nat.lt_succ_iff.1 hp.1.2)
      (Nat.lt_succ_iff.1 hp'.1.2) hp.2 hp'.2 he
    obtain ⟨j, a⟩ := p
    obtain ⟨j', a'⟩ := p'
    simp only at h1 h2
    subst h1 h2
    rfl

/-- A block of arm `1` is completed in one right step: the right steps from `(a, b)` and `(a, b')`
coincide. -/
lemma right_unique (hanti : ∀ b b' a, H b a → b' ≤ b → H b' a) {a b b' : ℕ}
    (hR : 1 ≤ a ∧ 1 ≤ b ∧ (reach a ∧ ¬H b a) ∧ (b = 1 ∨ H (b - 1) a))
    (hR' : 1 ≤ a ∧ 1 ≤ b' ∧ (reach a ∧ ¬H b' a) ∧ (b' = 1 ∨ H (b' - 1) a)) : b = b' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases hR'.2.2.2 with h1 | h1
    · omega
    · exact hR.2.2.1.2 (hanti _ _ _ h1 (by omega))
  · rcases hR.2.2.2 with h1 | h1
    · omega
    · exact hR'.2.2.1.2 (hanti _ _ _ h1 (by omega))

/-- A block of arm `2` is completed in one up step: the up steps from `(a, b)` and `(a', b)`
coincide. -/
lemma up_unique (hmono : ∀ b a a', H b a → a ≤ a' → H b a') {a a' b : ℕ}
    (hA : 1 ≤ a ∧ 1 ≤ b ∧ H b a ∧ (a = 1 ∨ ¬H b (a - 1)))
    (hA' : 1 ≤ a' ∧ 1 ≤ b ∧ H b a' ∧ (a' = 1 ∨ ¬H b (a' - 1))) : a = a' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · rcases hA'.2.2.2 with h1 | h1
    · omega
    · exact h1 (hmono _ _ _ hA.2.2.1 (by omega))
  · rcases hA.2.2.2 with h1 | h1
    · omega
    · exact h1 (hmono _ _ _ hA'.2.2.1 (by omega))

end Path

section Relaxation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
  {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)}

/-- `½ · ofReal (2 d t) = ofReal (d t)`. -/
lemma half_mul_ofReal_two_mul (d t : ℝ) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * d * t) = ENNReal.ofReal (d * t) := by
  rw [show 2 * d * t = 2 * (d * t) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Step 3, counting**: `ε d ∑ 1_{E_{ab}} ≤ d t` when at most `⌊n t⌋` states are counted. -/
lemma mul_sum_indicator_le {n : ℕ} (hn : 0 < n) {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    (E : ℕ → ℕ → Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))) (x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)))
    (hcount : ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
      (E a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x ≤ (⌊n * t⌋₊ : ℝ≥0∞)) :
    ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
      ENNReal.ofReal (1 / n) * ENNReal.ofReal d *
        (E a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x ≤
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * d * t) := by
  simp_rw [← Finset.mul_sum]
  rw [half_mul_ofReal_two_mul]
  calc ENNReal.ofReal (1 / n) * ENNReal.ofReal d * ∑ j ∈ Finset.Ico 2 (n + 1),
        ∑ a ∈ Finset.range (j + 1), (E a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x
      ≤ ENNReal.ofReal (1 / n) * ENNReal.ofReal d * ENNReal.ofReal (n * t) := by
        gcongr
        refine hcount.trans ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
    _ = ENNReal.ofReal (d * t) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **The first claim of `prop:K2-relax`** [INC-P001, Proposition `prop:K2-relax`]: every discrete
policy (in particular every batched one) has a Bayes risk at least `L_ε(d, λ)` under `Π_{λ,d}`. The
lattice path of the completed blocks (Step 1) has steps in `𝒦_o` (Step 2,
`measurableSet_obsSigma_reach`, `measurableSet_obsSigma_hit`), its cost is at most the Bayes risk
(Step 3, `lintegral_risk_twoPointPrior_eq` and the cost identity), and it is at least `L_ε(d, λ)`
(Step 4, `revealValue_le_cost`). -/
theorem revealValue_le_lintegral_risk (hP : IsStrongModel (Fin 2) P U Y)
    (π : DiscretePolicy (Fin 2)) {lam d : ℝ} (hlam : 0 < lam) (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (revealValue d lam n) ≤ ∫⁻ h, π.risk P U Y h ∂twoPointPrior lam d := by
  classical
  have := hP.isProbabilityMeasure
  have hQ := isProbabilityMeasure_priorLaw hP hlam 0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set Q := priorLaw P U Y lam 0 with hQdef
  -- the observation points, the statistics, the steps of the lattice path
  set o : ℕ → ℕ → Fin 2 → ℝ≥0 := fun a b ↦ ![(a : ℝ≥0) / n, (b : ℝ≥0) / n] with ho
  have ho0 : ∀ a b, ((o a b 0 : ℝ≥0) : ℝ) = (a : ℝ) / n := fun a b ↦ by simp [ho]
  have ho1 : ∀ a b, ((o a b 1 : ℝ≥0) : ℝ) = (b : ℝ) / n := fun a b ↦ by simp [ho]
  have hI : ∀ a b, infoClock lam (o a b 0) (o a b 1) = latticeClock lam n a b := fun a b ↦ by
    rw [ho0, ho1, latticeClock]
  have hle1 : ∀ a b, o a b ≤ o (a + 1) b := fun a b ↦ by
    refine Fin.forall_fin_two.2 ⟨?_, le_rfl⟩
    simp only [ho, Matrix.cons_val_zero]
    gcongr
    exact Nat.le_succ a
  have hle2 : ∀ a b, o a b ≤ o a (b + 1) := fun a b ↦ by
    refine Fin.forall_fin_two.2 ⟨le_rfl, ?_⟩
    simp only [ho, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    gcongr
    exact Nat.le_succ b
  set S : ℕ → ℕ → ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ := fun a b x ↦ statU lam (o a b) x.2 with hS
  set H : ℕ → ℕ → ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → Prop := fun b a x ↦
    ∃ s, (b : ℝ) / n ≤ π.alloc x.1 x.2 s 1 ∧ π.alloc x.1 x.2 s 0 < (a : ℝ) / n with hH
  set R : ℕ → ℕ → Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) := fun a b ↦ {x | 1 ≤ a ∧ 1 ≤ b ∧
    ((a : ℝ) / n ≤ π.alloc x.1 x.2 1 0 ∧ ¬H b a x) ∧ (b = 1 ∨ H (b - 1) a x)} with hR
  set A : ℕ → ℕ → Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ))) := fun a b ↦ {x | 1 ≤ a ∧ 1 ≤ b ∧
    H b a x ∧ (a = 1 ∨ ¬H b (a - 1) x)} with hA
  -- the properties of the first passages
  have hanti : ∀ x b b' a, H b a x → b' ≤ b → H b' a x := fun x b b' a ⟨s, h1, h2⟩ hb ↦
    ⟨s, (div_le_div_of_nonneg_right (Nat.cast_le.2 hb) hn0.le).trans h1, h2⟩
  have hmono : ∀ x b a a', H b a x → a ≤ a' → H b a' x := fun x b a a' ⟨s, h1, h2⟩ ha ↦
    ⟨s, h1, h2.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.2 ha) hn0.le)⟩
  have hsum1 : ∀ x : ℝ × (Fin 2 → C(ℝ≥0, ℝ)), π.alloc x.1 x.2 1 0 + π.alloc x.1 x.2 1 1 = 1 :=
    fun x ↦ by simpa [Fin.sum_univ_two] using (alloc_mem_allocations π x.1 x.2).2.2 1
  have hnn : ∀ (x : ℝ × (Fin 2 → C(ℝ≥0, ℝ))) k, 0 ≤ π.alloc x.1 x.2 1 k := fun x k ↦ by
    simpa [(alloc_mem_allocations π x.1 x.2).2.1] using
      (alloc_mem_allocations π x.1 x.2).1 k (unitInterval.nonneg' (t := 1))
  have hreach : ∀ x a b, a + b ≤ n → ¬H b a x → (a : ℝ) / n ≤ π.alloc x.1 x.2 1 0 := by
    intro x a b hab hnot
    by_contra hlt
    refine hnot ⟨1, ?_, not_le.1 hlt⟩
    have h1 := hsum1 x
    have : ((a : ℝ) + b) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hab)
    rw [add_div] at this
    linarith [not_le.1 hlt]
  -- Step 2: the steps are in `𝒦_o`
  have hRm : ∀ a b, MeasurableSet[obsSigma (o a b)] (R a b) := by
    intro a b
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · have e : R a b = {x | (a : ℝ) / n ≤ π.alloc x.1 x.2 1 0 ∧ ¬H b a x} ∩
          {x | b = 1 ∨ H (b - 1) a x} := by
        ext x
        simp only [hR, Set.mem_ofPred_eq, Set.mem_inter_iff, hab.1, hab.2, true_and]
      rw [e]
      have h1 := measurableSet_obsSigma_reach π (by positivity) (by positivity) (ho0 a b).ge
        (ho1 a b).ge
      have h2 : MeasurableSet[obsSigma (o a b)] {x | b = 1 ∨ H (b - 1) a x} := by
        by_cases hb1 : b = 1
        · simp [hb1]
        · simp only [hb1, false_or]
          refine measurableSet_obsSigma_hit π (by positivity) (ho0 a b).ge ?_
          rw [ho1]
          exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le b 1)) hn0.le
      exact @MeasurableSet.inter _ (obsSigma (o a b)) _ _ h1 h2
    · have e : R a b = ∅ := by
        ext x
        simp only [hR, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hab ⟨h.1, h.2.1⟩
      rw [e]
      exact @MeasurableSet.empty _ (obsSigma (o a b))
  have hAm : ∀ a b, MeasurableSet[obsSigma (o a b)] (A a b) := by
    intro a b
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · have e : A a b = {x | H b a x} ∩ {x | a = 1 ∨ ¬H b (a - 1) x} := by
        ext x
        simp only [hA, Set.mem_ofPred_eq, Set.mem_inter_iff, hab.1, hab.2, true_and]
      rw [e]
      have h1 := measurableSet_obsSigma_hit π (by positivity) (ho0 a b).ge (ho1 a b).ge
      have h2 : MeasurableSet[obsSigma (o a b)] {x | a = 1 ∨ ¬H b (a - 1) x} := by
        by_cases ha1 : a = 1
        · simp [ha1]
        · simp only [ha1, false_or]
          have h3 := measurableSet_obsSigma_hit π (o := o a b) (by positivity)
            (α := ((a - 1 : ℕ) : ℝ) / n) (β := (b : ℝ) / n) ?_ (ho1 a b).ge
          · exact @MeasurableSet.compl _ _ (obsSigma (o a b)) h3
          rw [ho0]
          exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le a 1)) hn0.le
      exact @MeasurableSet.inter _ (obsSigma (o a b)) _ _ h1 h2
    · have e : A a b = ∅ := by
        ext x
        simp only [hA, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hab ⟨h.1, h.2.1⟩
      rw [e]
      exact @MeasurableSet.empty _ (obsSigma (o a b))
  have hRm' : ∀ a b, MeasurableSet (R a b) := fun a b ↦ obsSigma_le _ _ (hRm a b)
  have hAm' : ∀ a b, MeasurableSet (A a b) := fun a b ↦ obsSigma_le _ _ (hAm a b)
  -- the increments of the statistic (`lem:K2-gauss`(ii))
  have hind1 : ∀ a b, Indep (MeasurableSpace.comap (fun x ↦ S (a + 1) b x - S a b x)
      inferInstance) (obsSigma (o a b)) Q := fun a b ↦
    (twoArm_reduction_prior P U Y hP lam hlam (o a b) (o (a + 1) b) (hle1 a b)).2.1
  have hind2 : ∀ a b, Indep (MeasurableSpace.comap (fun x ↦ S a (b + 1) x - S a b x)
      inferInstance) (obsSigma (o a b)) Q := fun a b ↦
    (twoArm_reduction_prior P U Y hP lam hlam (o a b) (o a (b + 1)) (hle2 a b)).2.1
  have hlaw1 : ∀ a b, Q.map (fun x ↦ S (a + 1) b x - S a b x) =
      gaussianReal 0 (latticeClock lam n (a + 1) b - latticeClock lam n a b).toNNReal := by
    intro a b
    rw [← hI, ← hI]
    exact (twoArm_reduction_prior P U Y hP lam hlam (o a b) (o (a + 1) b) (hle1 a b)).2.2.1
  have hlaw2 : ∀ a b, Q.map (fun x ↦ S a (b + 1) x - S a b x) =
      gaussianReal 0 (latticeClock lam n a (b + 1) - latticeClock lam n a b).toNNReal := by
    intro a b
    rw [← hI, ← hI]
    exact (twoArm_reduction_prior P U Y hP lam hlam (o a b) (o a (b + 1)) (hle2 a b)).2.2.1
  have hlaw : Q.map (S 1 1) = gaussianReal 0 (latticeClock lam n 1 1).toNNReal := by
    have h := twoArm_reduction_prior P U Y hP lam hlam 0 (o 1 1) (fun k ↦ by simp)
    have hm : Q.map (S 1 1) = Q.map (fun x ↦ statU lam (o 1 1) x.2 - statU lam 0 x.2) :=
      Measure.map_congr (by filter_upwards [h.2.2.2.1] with x hx; simp [hS, hx])
    rw [hm, h.2.2.1, ← hI]
    simp [h.2.2.2.2]
  -- Step 4
  have hL := revealValue_le_cost (Q := Q) (F := fun a b ↦ obsSigma (o a b)) (S := S) (R := R)
    (A := A) hd hlam hn (fun a b ↦ obsSigma_le _) (fun a b ↦ measurable_obsSigma_statU lam (o a b))
    hRm hAm hind1 hlaw1 hind2 hlaw2 hlaw
    (fun b ↦ by ext x; simp [hR]) (fun a ↦ by ext x; simp [hR])
    (fun b ↦ by ext x; simp [hA]) (fun a ↦ by ext x; simp [hA])
    (fun a b ↦ Set.disjoint_left.2 fun x hx hx' ↦
      not_right_and_up (H := fun b a ↦ H b a x)
        (reach := fun a ↦ (a : ℝ) / n ≤ π.alloc x.1 x.2 1 0) hx hx')
    (fun a b ha hb hab x hx ↦ step_of_visit (H := fun b a ↦ H b a x)
        (reach := fun a ↦ (a : ℝ) / n ≤ π.alloc x.1 x.2 1 0) (hanti x) (hmono x)
        (fun a b hab h ↦ hreach x a b hab h) ha hb hab hx)
  -- Step 3: the cost identity
  have hcost1 : ∀ a b, ∫⁻ x in R a b, ENNReal.ofReal (costRate1 d (S a b x)
      (latticeClock lam n a b)) ∂Q = ENNReal.ofReal d * priorLaw P U Y lam (-d) (R a b) := by
    intro a b
    rw [(twoArm_reduction_prior P U Y hP lam hlam (o a b) (o a b) le_rfl).1 (-d) (R a b) (hRm a b),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [costRate1, ENNReal.ofReal_mul hd.le, ← hI]
    congr 3
    ring
  have hcost2 : ∀ a b, ∫⁻ x in A a b, ENNReal.ofReal (costRate2 d (S a b x)
      (latticeClock lam n a b)) ∂Q = ENNReal.ofReal d * priorLaw P U Y lam d (A a b) := by
    intro a b
    rw [(twoArm_reduction_prior P U Y hP lam hlam (o a b) (o a b) le_rfl).1 d (A a b) (hAm a b),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [costRate2, ENNReal.ofReal_mul hd.le, ← hI]
  -- the expected number of completed blocks
  have hpart : ∀ (v : ℝ) (E : ℕ → ℕ → Set (ℝ × (Fin 2 → C(ℝ≥0, ℝ)))) (k : Fin 2),
      (∀ a b, MeasurableSet (E a b)) →
      (∀ x, ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
        (E a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x ≤
          (⌊n * π.alloc x.1 x.2 1 k⌋₊ : ℝ≥0∞)) →
      ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
        ENNReal.ofReal (1 / n) * (ENNReal.ofReal d * priorLaw P U Y lam v (E a (j - a))) ≤
      (1 / 2 : ℝ≥0∞) *
        ∫⁻ x, ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 k) ∂priorLaw P U Y lam v := by
    intro v E k hE hcount
    rw [← lintegral_const_mul' _ _ (by simp)]
    calc ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
          ENNReal.ofReal (1 / n) * (ENNReal.ofReal d * priorLaw P U Y lam v (E a (j - a)))
        = ∫⁻ x, ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
            ENNReal.ofReal (1 / n) * ENNReal.ofReal d *
              (E a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x
            ∂priorLaw P U Y lam v := by
          rw [lintegral_finsetSum _ fun j _ ↦ Finset.measurable_sum _ fun a _ ↦
            (measurable_one.indicator (hE _ _)).const_mul _]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [lintegral_finsetSum _ fun a _ ↦ (measurable_one.indicator (hE _ _)).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top), lintegral_indicator_one (hE _ _), mul_assoc]
      _ ≤ _ := lintegral_mono fun x ↦
          mul_sum_indicator_le (by omega) hd.le (hnn x k) E x (hcount x)
  -- counting the completed blocks
  have hcountR : ∀ x, ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
      (R a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x ≤
        (⌊n * π.alloc x.1 x.2 1 0⌋₊ : ℝ≥0∞) := by
    intro x
    simp only [Set.indicator_apply, Pi.one_apply]
    refine sum_sum_ite_le (fun a b ↦ x ∈ R a b) (fun a _ ↦ a) _ (fun j a _ h ↦ ⟨h.1, ?_⟩)
      (fun j a j' a' haj ha'j' h h' he ↦ ?_)
    · refine Nat.le_floor ?_
      have := h.2.2.1.1
      rw [div_le_iff₀ hn0] at this
      linarith
    · subst he
      have := right_unique (H := fun b a ↦ H b a x)
        (reach := fun a ↦ (a : ℝ) / n ≤ π.alloc x.1 x.2 1 0) (hanti x) h h'
      exact ⟨by omega, rfl⟩
  have hcountA : ∀ x, ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
      (A a (j - a)).indicator (1 : ℝ × (Fin 2 → C(ℝ≥0, ℝ)) → ℝ≥0∞) x ≤
        (⌊n * π.alloc x.1 x.2 1 1⌋₊ : ℝ≥0∞) := by
    intro x
    simp only [Set.indicator_apply, Pi.one_apply]
    refine sum_sum_ite_le (fun a b ↦ x ∈ A a b) (fun _ b ↦ b) _ (fun j a _ h ↦ ⟨h.2.1, ?_⟩)
      (fun j a j' a' haj ha'j' h h' he ↦ ?_)
    · refine Nat.le_floor ?_
      obtain ⟨s, hs, -⟩ := h.2.2.1
      have h1 : π.alloc x.1 x.2 s 1 ≤ π.alloc x.1 x.2 1 1 :=
        (alloc_mem_allocations π x.1 x.2).1 1 s.property.2
      have := hs.trans h1
      rw [div_le_iff₀ hn0] at this
      linarith
    · rw [← he] at h'
      have := up_unique (H := fun b a ↦ H b a x) (hmono x) h h'
      exact ⟨by omega, this⟩
  calc ENNReal.ofReal (revealValue d lam n)
      ≤ _ := hL
    _ = ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
          ENNReal.ofReal (1 / n) * (ENNReal.ofReal d * priorLaw P U Y lam (-d) (R a (j - a))) +
        ∑ j ∈ Finset.Ico 2 (n + 1), ∑ a ∈ Finset.range (j + 1),
          ENNReal.ofReal (1 / n) * (ENNReal.ofReal d * priorLaw P U Y lam d (A a (j - a))) := by
        simp_rw [hcost1, hcost2, mul_add, Finset.sum_add_distrib]
    _ ≤ (1 / 2 : ℝ≥0∞) *
          ∫⁻ x, ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 0) ∂priorLaw P U Y lam (-d) +
        (1 / 2 : ℝ≥0∞) *
          ∫⁻ x, ENNReal.ofReal (2 * d * π.alloc x.1 x.2 1 1) ∂priorLaw P U Y lam d :=
        add_le_add (hpart (-d) R 0 hRm' hcountR) (hpart d A 1 hAm' hcountA)
    _ = _ := (lintegral_risk_twoPointPrior_eq hP π hlam hd.le).symm

end Relaxation

/-- [INC-P001, Proposition `prop:K2-relax`] Let `λ, d > 0` and `n ≥ 2`. Then every batched policy
`π` satisfies `∫ r(π, h) Π_{λ,d}(dh) ≥ L_ε(d, λ)`, `ε = 1/n` (`revealValue_le_lintegral_risk`, for
every discrete policy). Hence `B^♭(Π_{λ,d}) ≥ L_ε(d, λ)` and, by `lem:K2-box`
(`twoArm_box_prior`), `V_2 ≥ L_ε(d, λ)`. -/
theorem twoArm_relaxation
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d) (n : ℕ) (hn : 2 ≤ n) :
    (∀ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2), π.IsBatched →
      ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d) ∧
    ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
      ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d ∧
    ENNReal.ofReal (Incognita.StochasticBandits.TwoArm.revealValue d lam n) ≤
      Incognita.StochasticBandits.LimitGame.value (Fin 2) := by
  have hB : ENNReal.ofReal (revealValue d lam n) ≤
      ⨅ (π : DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂twoPointPrior lam d :=
    le_iInf₂ fun π _ ↦ revealValue_le_lintegral_risk hP π hlam hd hn
  exact ⟨fun π _ ↦ revealValue_le_lintegral_risk hP π hlam hd hn, hB,
    hB.trans (twoArm_box_prior P U Y hP lam d hlam hd)⟩

end Incognita.P001
