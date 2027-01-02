/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.UpperBound
public import Incognita.TransferBandits.RobustRuns

/-! # P021: the exact number of pulls of Robust-Transfer, and its exponents for the own profile

The last sentence of thm:main and cor:complete (i) of [INC-P021] (paper
`P021-price-of-unknown-drift`): the lower bound applies to Robust-Transfer, and the upper bound to
the own profile of any learner. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

/-- [INC-P021, Theorem `thm:main`, last sentence ("Hence…")] For size rules, `N_a(T)/log T` of
Robust-Transfer is `D_a(N'_a(T)/log T) + o(1)`: in probability if `β_j(δ_j) < 1` for a best arm `j`,
and in `L¹` if `β_j(δ_j) = 0`. -/
theorem exact_pulls {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hreg : IsTightOrNoJump β ν ν' ρ a) :
    (β j (meanDrift ν ν' j) < 1 → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν (fun _ ↦ π) T
        {x | ε < |onlineCount a x.2 / Real.log T -
          robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|})
        atTop (𝓝 0)) ∧
    (β j (meanDrift ν ν' j) = 0 →
      Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |onlineCount a x.2 / Real.log T -
        robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)|
          ∂(sourceGame ν' ρ ν (fun _ ↦ π) T)) atTop (𝓝 0)) := by
  have hρm : ∀ T, Measurable (ρ T) := fun T ↦ (hρ T).measurable
  have hlow := fun (ε : ℝ) (hε : 0 < ε) ↦ lower_bound hK hM hβ hρ
    (transfer_robust hK hM hβ hρm hπ) hνν' ha hreg hε
  refine ⟨fun hβj ε hε ↦ ?_, fun hβj ↦ ?_⟩
  · have h := (hlow ε hε).add (upper_bound hK hM hβ hρm hπ hνν' hj hβj ha hreg hε)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
    rcases lt_abs.1 (show ε < |_| from hx) with h1 | h1
    · exact .inr ((lt_div_iff₀ hL).1 (by linarith))
    · exact .inl ((div_lt_iff₀ hL).1 (by linarith))
  · have := hνν'.1.1
    have := hνν'.2.1.1
    have hgame : ∀ T, IsProbabilityMeasure (sourceGame ν' ρ ν (fun _ ↦ π) T) := fun T ↦ by
      unfold sourceGame
      infer_instance
    have hup := upper_bound_mean hK hM hβ hρm hπ hνν' hj hβj ha hreg
    obtain ⟨A, hA⟩ : ∃ A, A = (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ := ⟨_, rfl⟩
    rw [ENNReal.tendsto_nhds_zero] at hup ⊢
    intro e he
    have he3 : 0 < e / 3 := ENNReal.div_pos he.ne' ENNReal.ofNat_ne_top
    obtain ⟨ε, hε, hεe⟩ := exists_pos_ofReal_le he3
    have hneg := ENNReal.Tendsto.const_mul (hlow ε hε) (.inr (ENNReal.ofReal_ne_top (r := A)))
    rw [mul_zero] at hneg
    filter_upwards [hup _ he3, hneg.eventually_le_const he3, eventually_ge_atTop 2] with T h1 h2 hT
    have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    have hm : Measurable fun x : Source (α × Fin M) × (Fin T → α × ℝ) ↦
        ENNReal.ofReal (onlineCount a x.2 / Real.log T -
          robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)) :=
      (((measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)).div_const
        _).sub (measurable_robustConstant_ratio β ν ν' a T)).ennreal_ofReal
    obtain ⟨E, hE⟩ : ∃ E : Set (Source (α × Fin M) × (Fin T → α × ℝ)), E = {x |
      (onlineCount a x.2 : ℝ) < (robustConstant β ν ν' a
        (fun i ↦ sourceCount (a, i) x.1 / Real.log T) - ε) * Real.log T} := ⟨_, rfl⟩
    rw [← hE] at h2
    -- the negative part is at most `ε`, and at most `1/𝒦_a` on an event of small probability
    calc _ ≤ ∫⁻ x, (ENNReal.ofReal (onlineCount a x.2 / Real.log T -
          robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T)) +
            (ENNReal.ofReal ε + E.indicator (fun _ ↦ ENNReal.ofReal A) x))
              ∂(sourceGame ν' ρ ν (fun _ ↦ π) T) := lintegral_mono fun x ↦ by
          have hD := (robustConstant_mem_Icc hνν' ha hβ (c := fun i ↦
            (sourceCount (a, i) x.1 : ℝ) / Real.log T) fun i ↦
              div_nonneg (Nat.cast_nonneg _) hL.le).2
          rw [← hA] at hD
          have hN : 0 ≤ (onlineCount a x.2 : ℝ) / Real.log T := by positivity
          rcases le_total 0 ((onlineCount a x.2 : ℝ) / Real.log T - robustConstant β ν ν' a
            (fun i ↦ sourceCount (a, i) x.1 / Real.log T)) with h3 | h3
          · rw [abs_of_nonneg h3]
            exact le_self_add
          · rw [abs_of_nonpos h3]
            refine le_add_left ?_
            by_cases hx : x ∈ E
            · rw [Set.indicator_of_mem hx]
              exact le_add_left (ENNReal.ofReal_le_ofReal (by linarith))
            · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
              rw [hE] at hx
              have := (le_div_iff₀ hL).2 (not_lt.1 hx)
              linarith
      _ ≤ e / 3 + (e / 3 + e / 3) := by
          rw [lintegral_add_left hm, lintegral_add_left measurable_const, lintegral_const,
            measure_univ, mul_one]
          exact add_le_add h1 (add_le_add hεe ((lintegral_indicator_const_le _ _).trans h2))
      _ = e := by rw [← add_assoc, ENNReal.add_thirds]

/-- [INC-P021, Corollary `cor:complete`(i)] **Complete class, the exponents**: with the own profile
of a learner `π`, the regret exponent of Robust-Transfer at an instance with a single best arm `k`
is at most the worst exponent of `π` over the instances with the best arm `k` and no larger
drift. -/
theorem complete_class {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ} (hρ : IsSourceStrategy ρ)
    (π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α)
    {π' : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ' : IsRobustTransfer (ownProfile ρ π) π') :
    IsRobustUnder (ownProfile ρ π) ρ fun _ ↦ π' :=
  transfer_robust hK hM (isRobustnessProfile_ownProfile ρ π) (fun T ↦ (hρ T).measurable) hπ'

end Incognita.P021
