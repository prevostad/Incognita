/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PrepareWrong
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # P014, `lem:prep-path`: the count of a sub-optimal arm under Prepare

* `Prepare.request_le`: [INC-P014, proof of Lemma `lem:prep-path`, Step 1], the last request of an
  arm whose estimates are right.
* `Prepare.pullCount_le_add_sum`: Step 2, the count from a bound of the requests.

The maxima over the ranks in the paper's `W_ℓ` are bounded by weighted sums of the increments of
`ψ_ℓ` and `γ_ℓ ψ_ℓ` (`mul_sub_le_sum`), whose weights tend to `0` (`isLittleO_sum_mul_sub`).
The frozen statement is in `PreparePath.lean`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Asymptotics
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P014

namespace Prepare

/-! ### Weighted sums of increments -/

/-- If `ψ` is non-decreasing from the rank `i₁` on and tends to `∞`, and `w → 0`, then
`∑_{i₁ ≤ i < ℓ} w_i (ψ_{i+1} - ψ_i) = o(ψ_ℓ)`. -/
lemma isLittleO_sum_mul_sub {ψ w : ℕ → ℝ} {i₁ : ℕ} (hψ : MonotoneOn ψ (Set.Ici i₁))
    (htop : Tendsto ψ atTop atTop) (hw : Tendsto w atTop (𝓝 0)) :
    (fun ℓ ↦ ∑ i ∈ Finset.Ico i₁ ℓ, w i * (ψ (i + 1) - ψ i)) =o[atTop] ψ := by
  have hs (n : ℕ) : ∑ i ∈ range n, (ψ (i₁ + i + 1) - ψ (i₁ + i)) = ψ (i₁ + n) - ψ i₁ :=
    sum_range_sub (fun n ↦ ψ (i₁ + n)) n
  have hadd : Tendsto (fun n ↦ i₁ + n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n i₁) tendsto_id
  have h1 : (fun n ↦ w (i₁ + n) * (ψ (i₁ + n + 1) - ψ (i₁ + n))) =o[atTop]
      fun n ↦ ψ (i₁ + n + 1) - ψ (i₁ + n) := by
    simpa using ((isLittleO_one_iff ℝ).mpr (hw.comp hadd)).mul_isBigO
      (isBigO_refl (fun n ↦ ψ (i₁ + n + 1) - ψ (i₁ + n)) atTop)
  have h2 := h1.sum_range (fun n ↦ sub_nonneg.mpr (hψ (Set.mem_Ici.mpr (by omega))
    (Set.mem_Ici.mpr (by omega)) (Nat.le_succ _))) (by
      simp only [hs]
      exact tendsto_atTop_add_const_right _ _ (htop.comp hadd))
  simp only [hs] at h2
  have h3 : (fun ℓ ↦ ψ (i₁ + (ℓ - i₁)) - ψ i₁) =O[atTop] ψ := by
    refine (((isBigO_refl ψ atTop).sub (isLittleO_const_left (c := ψ i₁).mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp htop))).isBigO).congr' ?_ .rfl)
    filter_upwards [eventually_ge_atTop i₁] with ℓ hℓ
    rw [Nat.add_sub_cancel' hℓ]
  refine ((h2.comp_tendsto (tendsto_sub_atTop_nat i₁)).congr' ?_ .rfl).trans_isBigO h3
  filter_upwards with ℓ
  rw [sum_Ico_eq_sum_range]
  rfl

/-- If `ψ` is non-decreasing from the rank `i₁` on and the weights `w ≥ 0` are at least `x` at the
ranks `i₁, …, i`, `i < ℓ`, then `x (ψ_{i+1} - ψ_{i₁}) ≤ ∑_{i₁ ≤ j < ℓ} w_j (ψ_{j+1} - ψ_j)`. -/
lemma mul_sub_le_sum {ψ w : ℕ → ℝ} {i₁ i ℓ : ℕ} (hψ : MonotoneOn ψ (Set.Ici i₁)) (hi : i₁ ≤ i)
    (hℓ : i < ℓ) (hw : ∀ j, i₁ ≤ j → 0 ≤ w j) {x : ℝ} (hx : ∀ j, i₁ ≤ j → j ≤ i → x ≤ w j) :
    x * (ψ (i + 1) - ψ i₁) ≤ ∑ j ∈ Finset.Ico i₁ ℓ, w j * (ψ (j + 1) - ψ j) := by
  have hd {j : ℕ} (hj : i₁ ≤ j) : 0 ≤ ψ (j + 1) - ψ j :=
    sub_nonneg.mpr (hψ hj (Set.mem_Ici.mpr (by omega)) j.le_succ)
  rw [← sum_Ico_sub ψ (show i₁ ≤ i + 1 by omega), mul_sum]
  refine (sum_le_sum fun j hj ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico le_rfl hℓ) fun j hj _ ↦ ?_)
  · have := mem_Ico.mp hj
    exact mul_le_mul_of_nonneg_right (hx j this.1 (by omega)) (hd this.1)
  · have := mem_Ico.mp hj
    exact mul_nonneg (hw j this.1) (hd this.1)

/-! ### Along a run -/

section Run

variable {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] {P : Prepare.Input}
  {e : Fin K ≃ α} {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ}

/-- `V_ℓ ≤ 2 γ_ℓ ψ_ℓ`. -/
lemma net_le_two_mul (h : 1 ≤ P.γ ℓ * P.ψ ℓ) : (P.net K ℓ : ℝ) ≤ 2 * (P.γ ℓ * P.ψ ℓ) := by
  refine le_trans (Nat.cast_le.mpr (?_ : P.net K ℓ ≤ ⌈P.γ ℓ * P.ψ ℓ⌉₊))
    (Nat.ceil_le_two_mul (by norm_num; linarith))
  have h1 : 1 ≤ ⌈P.γ ℓ * P.ψ ℓ⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  unfold Prepare.Input.net
  split_ifs
  · exact h1
  · exact max_le h1 (min_le_left _ _)

/-- `V⁻_ℓ ≤ 2 γ_ℓ log t_{ℓ+1}`. -/
lemma hurriedNet_le_two_mul (h : 1 ≤ P.γ ℓ * Real.log (P.t (ℓ + 1))) :
    (P.hurriedNet K ℓ : ℝ) ≤ 2 * (P.γ ℓ * Real.log (P.t (ℓ + 1))) := by
  refine le_trans (Nat.cast_le.mpr (?_ : P.hurriedNet K ℓ ≤ ⌈P.γ ℓ * Real.log (P.t (ℓ + 1))⌉₊))
    (Nat.ceil_le_two_mul (by norm_num; linarith))
  unfold Prepare.Input.hurriedNet
  split_ifs
  · exact Nat.one_le_ceil_iff.mpr (by linarith)
  · exact min_le_right _ _

/-- [INC-P014, proof of Lemma `lem:prep-path`, Step 1] If the estimates `q̂_ℓ(a)` and `q̂_{ℓ+1}(a)`
are equal to `k > 0` up to the factors `1 ± ψ^(-1/3) / 4`, `ℓ ≥ k₀`, then `a` is rejected at
`t_{ℓ+1}`, and its request is at most the maximum of `(1 + 2 ψ_{ℓ+1}^(-1/3)) ψ_{ℓ+2} / k + 1` and,
if `t_{ℓ+1}` is hurried, `V⁻_{ℓ+2}`. The paper's hypothesis that `a` is not the played arm is not
used. -/
lemma request_le (hω : P.Follows e ω) (hmono : Monotone P.t)
    (hY : ∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) (hℓ : P.k₀ ≤ ℓ) (hψ : 1 ≤ P.ψ ℓ)
    (hψ1 : P.ψ ℓ ≤ P.ψ (ℓ + 1)) (hψ2 : 0 ≤ P.ψ (ℓ + 2)) {k : ℝ} (hk : 0 < k)
    (hV : P.ψ (ℓ + 1) ≤ 3 / 4 * k * P.net K (ℓ + 1)) {a : α}
    (hG : ∀ j, j = ℓ ∨ j = ℓ + 1 → P.kinfHat e j (IT.hist (P.t j) ω) a ≠ ⊤ ∧
      |(P.kinfHat e j (IT.hist (P.t j) ω) a).toReal - k| ≤ P.ψ j ^ (-(1 / 3 : ℝ)) / 4 * k) :
    (P.request e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a : ℝ) ≤
        P.ψ (ℓ + 2) / k + 2 / k * (P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ)) * P.ψ (ℓ + 2)) + 1 ∨
      ℓ + 1 ∈ P.hurried ∧
        P.request e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a ≤ P.hurriedNet K (ℓ + 2) := by
  obtain ⟨htop', hE'⟩ := hG ℓ (Or.inl rfl)
  obtain ⟨htop, hE⟩ := hG (ℓ + 1) (Or.inr rfl)
  have hw1 : P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ)) ≤ P.ψ ℓ ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hψ1 (by norm_num)
  have hw0 : 0 < P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hwl : P.ψ ℓ ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hψ (by norm_num)
  have hℓ1 : P.k₀ ≤ ℓ + 1 := hℓ.trans ℓ.le_succ
  have hcount := HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) (ω := ω)
    (le_refl (P.t (ℓ + 1))) a
  rw [IT.history_obs_action_feedback] at hcount
  have hn1 := one_le_pullCount hω hℓ1 hmono a
  have hY' : ∀ i, (IT.hist (P.t (ℓ + 1)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  -- `a` is not the reference
  have hne : a ≠ P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) := by
    intro h
    rw [Prepare.Input.kinfHat, ← h, empKinf] at htop hE
    split_ifs at htop hE with hμ
    · rw [HY.pseudoKinf_eq_zero_of_le_pseudoMean le_rfl hμ (fun i ↦ (hY' i).2)
        (by rw [hcount, add_zero]; exact_mod_cast hn1) le_rfl, ENNReal.toReal_zero, zero_sub,
        abs_neg, abs_of_pos hk] at hE
      nlinarith
    · exact htop rfl
  have hcase := net_le_or_isRejected hω hℓ hmono a
  set w := P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ))
  set w' := P.ψ ℓ ^ (-(1 / 3 : ℝ))
  set q := P.kinfHat e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a with hq
  have hql : (1 - w / 4) * k ≤ q.toReal := by linarith [(abs_le.mp hE).1]
  have hq0 : 0 < q.toReal := lt_of_lt_of_le (mul_pos (by linarith) hk) hql
  set n := pullCount IT.action a (P.t (ℓ + 1)) ω
  -- `a` is rejected
  have hN : P.ψ (ℓ + 1) ≤ n * q.toReal := by
    rcases hcase with h | ⟨hrej, -, h⟩
    · calc P.ψ (ℓ + 1) ≤ 3 / 4 * k * P.net K (ℓ + 1) := hV
        _ ≤ q.toReal * n := by
          refine mul_le_mul (le_trans ?_ hql) (Nat.cast_le.mpr h) (Nat.cast_nonneg _) hq0.le
          gcongr
          linarith
        _ = _ := mul_comm _ _
    · set q' := P.kinfHat e ℓ (IT.hist (P.t ℓ) ω) a
      have hq'0 : 0 < q'.toReal := ENNReal.toReal_pos
        (P.kinfHat_pos_of_isRejected e (by linarith) hrej).ne' htop'
      have hq'u : q'.toReal ≤ (1 + w' / 4) * k := by linarith [(abs_le.mp hE').2]
      rw [div_le_iff₀ hq'0] at h
      -- `(1 + w') (1 - w / 4) ≥ 1 + w' / 4`
      have h1 : 1 + w' / 4 ≤ (1 + w') * (1 - w / 4) := by nlinarith
      have h2 : (1 + w' / 4) * k * P.ψ (ℓ + 1) ≤ (1 + w' / 4) * k * (n * q.toReal) := by
        calc (1 + w' / 4) * k * P.ψ (ℓ + 1) ≤ (1 + w') * (1 - w / 4) * k * P.ψ (ℓ + 1) := by
              gcongr
              linarith
          _ = (1 + w') * P.ψ (ℓ + 1) * ((1 - w / 4) * k) := by ring
          _ ≤ n * q'.toReal * q.toReal := by
              refine mul_le_mul h hql (mul_nonneg (by linarith) hk.le) (by positivity)
          _ ≤ n * ((1 + w' / 4) * k) * q.toReal := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 (mul_pos (by linarith) hk)
  have hrej : P.IsRejected e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a := by
    refine ⟨hne, ?_⟩
    rw [hcount, ← hq, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hN
  rw [Prepare.Input.request, ite_eq_left hrej]
  set x := (1 + w) * P.ψ (ℓ + 1 + 1) / q.toReal
  have hx : (⌈x⌉₊ : ℝ) ≤ P.ψ (ℓ + 2) / k + 2 / k * (w * P.ψ (ℓ + 2)) + 1 := by
    have h1 : x ≤ P.ψ (ℓ + 2) / k + 2 / k * (w * P.ψ (ℓ + 2)) := by
      rw [div_le_iff₀ hq0]
      -- `1 + w ≤ (1 + 2 w) (1 - w / 4)`
      have h2 : 1 + w ≤ (1 + 2 * w) * (1 - w / 4) := by nlinarith
      calc (1 + w) * P.ψ (ℓ + 2) ≤ (1 + 2 * w) * (1 - w / 4) * P.ψ (ℓ + 2) := by gcongr
        _ = (P.ψ (ℓ + 2) / k + 2 / k * (w * P.ψ (ℓ + 2))) * ((1 - w / 4) * k) := by
          field_simp
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ x := by positivity
    linarith [Nat.ceil_lt_add_one h3]
  classical
  rcases le_total (min (P.net K (ℓ + 1 + 1)) ⌈x⌉₊)
    (if ℓ + 1 ∈ P.hurried then P.hurriedNet K (ℓ + 1 + 1) else 0) with h | h
  · rw [max_eq_right h]
    split_ifs with hh
    · exact Or.inr ⟨hh, le_rfl⟩
    · refine Or.inl ?_
      rw [Nat.cast_zero]
      positivity
  · rw [max_eq_left h]
    exact Or.inl ((Nat.cast_le.mpr (min_le_right _ _)).trans hx)

/-- [INC-P014, proof of Lemma `lem:prep-path`, Step 2] If the requests of `a` are at most `M` at the
ranks `i₁ ≤ i < ℓ` where it is not the played arm, then `N_a(t_ℓ)` is at most `t_{i₁} + M` plus the
lengths of the batches where it is the played arm. -/
lemma pullCount_le_add_sum (hω : P.Follows e ω) (hmono : Monotone P.t) {a : α} {i₁ : ℕ}
    (h₁ : P.k₀ ≤ i₁) {M : ℝ} (hM0 : 0 ≤ M) (hℓ : i₁ ≤ ℓ)
    (hM : ∀ i, i₁ ≤ i → i < ℓ → a ≠ P.played e i (IT.hist (P.t i) ω) →
      (P.request e i (IT.hist (P.t i) ω) a : ℝ) ≤ M) :
    (pullCount IT.action a (P.t ℓ) ω : ℝ) ≤ P.t i₁ + M + ∑ i ∈ Finset.Ico i₁ ℓ,
      {ω | P.played e i (IT.hist (P.t i) ω) = a}.indicator 1 ω * ((P.t (i + 1) : ℝ) - P.t i) := by
  have hB (i : ℕ) : 0 ≤ (P.t (i + 1) : ℝ) - P.t i :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hmono i.le_succ))
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty, add_zero]
    exact (Nat.cast_le.mpr (pullCount_le _ _ _)).trans (le_add_of_nonneg_right hM0)
  | succ i hi ih =>
    replace ih := ih fun j h1 h2 ↦ hM j h1 (by omega)
    rw [sum_Ico_succ_top hi, ← add_assoc]
    by_cases ha : a = P.played e i (IT.hist (P.t i) ω)
    · have h1 := card_filter_mem_eq_sum (A := IT.action) (ω := ω) {a}
        (hmono (Nat.le_add_right i 1))
      have h2 := card_filter_le (Finset.Ico (P.t i) (P.t (i + 1))) fun u ↦
        IT.action u ω ∈ ({a} : Finset α)
      rw [h1, sum_singleton, Nat.card_Ico] at h2
      have h3 : (pullCount IT.action a (P.t (i + 1)) ω : ℝ) ≤
          pullCount IT.action a (P.t i) ω + ((P.t (i + 1) : ℝ) - P.t i) := by
        rw [← Nat.cast_sub (hmono i.le_succ)]
        exact_mod_cast (by omega : pullCount IT.action a (P.t (i + 1)) ω ≤
          pullCount IT.action a (P.t i) ω + (P.t (i + 1) - P.t i))
      rw [Set.indicator_of_mem (show ω ∈ {ω | P.played e i (IT.hist (P.t i) ω) = a} from ha.symm),
        Pi.one_apply, one_mul]
      linarith
    · rw [Set.indicator_of_notMem (fun h ↦ ha (Eq.symm h)), zero_mul, add_zero,
        pullCount_eq_max hω (h₁.trans hi) hmono ha, Nat.cast_max]
      refine max_le ih ((hM i hi (by omega) ha).trans ?_)
      have : 0 ≤ ∑ j ∈ Finset.Ico i₁ i, {ω | P.played e j (IT.hist (P.t j) ω) = a}.indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ) ω * ((P.t (j + 1) : ℝ) - P.t j) :=
        sum_nonneg fun j _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hB j)
      have : (0 : ℝ) ≤ P.t i₁ := Nat.cast_nonneg _
      linarith

end Run

end Prepare

end Incognita.P014
