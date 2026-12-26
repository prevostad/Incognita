/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PreparePath

/-! # P014: the learner Prepare with a chosen set of hurried ends

What the proofs of [INC-P014, Corollaries `cor:infinite` and `cor:liminf`, Theorem
`thm:adapt`(iii)] share, all of them applications of `dichotomy_upper_prepare`:

* `exists_plan_of_hurried`: for every set `E` of ranks and every `ϑ_ℓ → ∞`, a plan whose hurried
  ends are those of rank in `E`, with a speed that is eventually at most `ϑ`;
* `isConsistentAtBatchEnds_prepare`: the consistency, when `ψ_ℓ = O(log t_{ℓ+2})` and `log t_{ℓ+2}`
  is smaller than every power of `t_ℓ`;
* `eventually_count_prepare_div_lt`: the counts are at most `(1 + o(1)) ψ_ℓ / 𝒦_a` along the ranks
  at which the maximum over the hurried ends is `o(ψ_ℓ)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter
open Incognita.BatchedBandits

namespace Incognita.P014

/-- A sequence that tends to infinity is at least a non-decreasing one that tends to infinity: the
infimum of its tails. -/
lemma exists_monotone_tendsto_atTop_le {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℝ, Monotone v ∧ Tendsto v atTop atTop ∧ ∀ n, v n ≤ u n := by
  have hbdd (n : ℕ) : BddBelow (Set.range fun i ↦ u (n + i)) := by
    obtain ⟨b, hb⟩ := bddBelow_range_of_tendsto_atTop_atTop hu
    exact ⟨b, by rintro _ ⟨i, rfl⟩; exact hb ⟨n + i, rfl⟩⟩
  refine ⟨fun n ↦ ⨅ i, u (n + i), fun n m h ↦ le_ciInf fun i ↦ ?_, ?_, fun n ↦ ciInf_le (hbdd n) 0⟩
  · refine (ciInf_le (hbdd n) (m - n + i)).trans_eq ?_
    rw [← add_assoc, Nat.add_sub_cancel' h]
  · refine tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_ge_atTop b)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact le_ciInf fun i ↦ hN _ (by omega)

section Grid

variable {K : ℕ} (g : Grid K)

/-- **A plan with chosen hurried ends** [INC-P014, proofs of Corollaries `cor:infinite` and
`cor:liminf`]: `ψ_ℓ = log t_{ℓ+1}` for `ℓ ∈ E` and `ψ_ℓ = log t_{ℓ+2}` otherwise, with a speed that
tends to infinity and is eventually at most `ϑ`. -/
lemma exists_plan_of_hurried
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (E : Set ℕ) {ϑ : ℕ → ℝ} (hϑ : Tendsto ϑ atTop atTop) :
    ∃ ψ γ : ℕ → ℝ, IsPlan ψ γ ∧ g.PlanFits ψ γ 1 ∧ (∀ ℓ ∈ E, ψ ℓ = g.logEnd (ℓ + 1)) ∧
      (∀ ℓ ∉ E, ψ ℓ = g.logEnd (ℓ + 2)) ∧ ∀ᶠ ℓ in atTop, γ ℓ ≤ ϑ ℓ := by
  classical
  obtain ⟨v, hv, hvt, hvϑ⟩ := exists_monotone_tendsto_atTop_le hϑ
  set ψ : ℕ → ℝ := fun ℓ ↦ if ℓ ∈ E then g.logEnd (ℓ + 1) else g.logEnd (ℓ + 2) with hψ
  have hlow (ℓ : ℕ) : g.logEnd (ℓ + 1) ≤ ψ ℓ := by
    simp only [hψ]
    split_ifs
    exacts [le_rfl, g.logEnd_monotone (Nat.le_succ _)]
  have hup (ℓ : ℕ) : ψ ℓ ≤ g.logEnd (ℓ + 2) := by
    simp only [hψ]
    split_ifs
    exacts [g.logEnd_monotone (Nat.le_succ _), le_rfl]
  have hpos (ℓ : ℕ) : 0 < ψ ℓ := (g.logEnd_pos (by omega)).trans_le (hlow ℓ)
  have hγ : Monotone fun ℓ ↦ max 1 (min (g.fullSpeed ℓ) (v ℓ)) := fun _ _ h ↦
    max_le_max le_rfl (min_le_min (g.monotone_fullSpeed h) (hv h))
  refine ⟨ψ, fun ℓ ↦ max 1 (min (g.fullSpeed ℓ) (v ℓ)),
    ⟨(monotone_nat_of_le_succ fun ℓ ↦ (hup ℓ).trans (hlow (ℓ + 1))).monotoneOn _, hγ.monotoneOn _,
      fun ℓ _ ↦ hpos ℓ, fun ℓ _ ↦ le_max_left _ _⟩,
    ⟨fun ℓ _ ↦ hlow ℓ, fun ℓ _ ↦ max_le (g.one_le_fullSpeed ℓ) (min_le_left _ _), ?_, ?_⟩,
    fun ℓ h ↦ by simp [hψ, h], fun ℓ h ↦ by simp [hψ, h], ?_⟩
  · refine tendsto_atTop_mono (fun ℓ ↦ ?_) hlen
    exact div_le_div_of_nonneg_left (sub_nonneg.2 (g.t_le_t (Nat.sub_le ℓ 1))) (hpos ℓ) (hup ℓ)
  · refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [g.tendsto_fullSpeed.eventually_ge_atTop b, hvt.eventually_ge_atTop b]
      with ℓ h1 h2 using (le_min h1 h2).trans (le_max_right _ _)
  · filter_upwards [hϑ.eventually_ge_atTop 1] with ℓ h
    exact max_le h ((min_le_right _ _).trans (hvϑ ℓ))

end Grid

section Learner

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
  {g : Grid (Fintype.card α)} {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) (hfit : g.PlanFits ψ γ 1)

include hK hplan hfit

/-- **Consistency of `Prepare`** [INC-P014, proofs of Corollaries `cor:infinite` and `cor:liminf`
and of Theorem `thm:adapt`(iii)]: the bound of `dichotomy_upper_prepare` is `O((log t_{ℓ+2})²)`. -/
lemma isConsistentAtBatchEnds_prepare {C : ℝ} (hψ : ∀ᶠ ℓ in atTop, ψ ℓ ≤ C * g.logEnd (ℓ + 2))
    (hsmall : ∀ p : ℝ, 0 < p → ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 2) ≤ (g.t ℓ : ℝ) ^ p) :
    IsConsistentAtBatchEnds (prepare e g ψ γ) g (unitBandits α) := by
  refine (dichotomy_upper_prepare hK e g hplan hfit).2 fun ν _ hν a ha p hp ↦ ?_
  have hk := P000.toReal_dInf_pos hν ha
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  refine ⟨max (C / k) 4, ?_⟩
  filter_upwards [hψ, hsmall (p / 2) (by linarith), eventually_ge_atTop 1,
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop 1]
    with ℓ h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  have h5 : g.logEnd (ℓ + 2) ^ 2 ≤ (g.t ℓ : ℝ) ^ p := by
    refine (pow_le_pow_left₀ (by linarith) h2 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h6 : 4 ≤ max (C / k) 4 := le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by linarith))
  refine max_le ?_ (Real.sSup_le ?_ (by positivity))
  · rw [div_le_iff₀ hk]
    have h7 : C ≤ max (C / k) 4 * k := (div_le_iff₀ hk).1 (le_max_left _ _)
    calc ψ ℓ ≤ C * g.logEnd (ℓ + 2) := h1
      _ ≤ max (C / k) 4 * k * g.logEnd (ℓ + 2) := by gcongr
      _ ≤ max (C / k) 4 * k * g.logEnd (ℓ + 2) ^ 2 := by
        have : g.logEnd (ℓ + 2) ≤ g.logEnd (ℓ + 2) ^ 2 := by nlinarith
        gcongr
      _ = _ := by ring
  · rintro _ ⟨j, ⟨hj2, hjℓ, -⟩, rfl⟩
    have h7 : γ j ≤ 2 * g.logEnd (ℓ + 2) := by
      have h8 := hfit.speed_le j (by omega)
      have h9 : g.logEnd (max (j - 2) 1) ≤ g.logEnd (ℓ + 2) := g.logEnd_monotone (by omega)
      change γ j ≤ 1 + g.logEnd (max (j - 2) 1) at h8
      linarith
    have h8 : g.logEnd (j + 1) ≤ g.logEnd (ℓ + 2) := g.logEnd_monotone (by omega)
    have h9 := g.logEnd_nonneg (j + 1)
    change 2 * γ j * g.logEnd (j + 1) ≤ _
    calc 2 * γ j * g.logEnd (j + 1) ≤ 2 * (2 * g.logEnd (ℓ + 2)) * g.logEnd (ℓ + 2) := by gcongr
      _ = 4 * g.logEnd (ℓ + 2) ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- **The counts of `Prepare` along a set `J` of ranks** [INC-P014, proofs of Corollaries
`cor:infinite`(iii) and `cor:liminf` and of Theorem `thm:adapt`(iii)]: if the costs
`γ_j log t_{j+1}` of the hurried ends `t_{j-1}`, `j ≤ ℓ`, are `o(ψ_ℓ)` for `ℓ ∈ J`, then
`E_ν[N_a(t_ℓ)] ≤ (1 + o(1)) ψ_ℓ / 𝒦_a` for `ℓ ∈ J`. -/
lemma eventually_count_prepare_div_lt {J : Set ℕ}
    (hJ : ∀ δ > (0 : ℝ), ∀ᶠ j in atTop, g.IsHurried ψ (j - 1) → ∀ ℓ ∈ J, j ≤ ℓ →
      γ j * g.logEnd (j + 1) ≤ δ * ψ ℓ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (a : α) (ha : 0 < gap ν a) :
    ∀ c > 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, ℓ ∈ J → (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (prepare e g ψ γ) (Environment.bandit ν))) / ψ ℓ < c := by
  intro c hc
  have hk := P000.toReal_dInf_pos hν ha
  have h := (dichotomy_upper_prepare hK e g hplan hfit).1 ν hν a ha
  set k := (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hJ (1 / (2 * k)) (by positivity))
  have hψ : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1))
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using hfit.log_le_horizon ℓ hℓ
  filter_upwards [h (c * k) ((div_lt_iff₀ hk).1 hc), eventually_ge_atTop 1,
    hψ.eventually_ge_atTop (k * (2 * γ (i + 1) * g.logEnd (i + 1 + 1)))] with ℓ h1 h2 h3 hℓ
  have hψℓ := hplan.horizon_pos ℓ h2
  rw [max_eq_left (Real.sSup_le ?_ (by positivity)), div_div_eq_mul_div,
    div_lt_iff₀ hψℓ] at h1
  · rw [div_lt_iff₀ hψℓ]
    nlinarith
  rintro _ ⟨j, ⟨hj2, hjℓ, hhur⟩, rfl⟩
  change 2 * γ j * g.logEnd (j + 1) ≤ _
  rw [le_div_iff₀' hk]
  rcases Nat.lt_or_ge j i with hji | hji
  · -- the first hurried ends have a bounded cost
    have h4 : γ j ≤ γ (i + 1) := hplan.monotoneOn_speed (Set.mem_Ici.2 (by omega))
      (Set.mem_Ici.2 (by omega)) (by omega)
    have h5 : g.logEnd (j + 1) ≤ g.logEnd (i + 1 + 1) := g.logEnd_monotone (by omega)
    have h6 := hplan.one_le_speed (i + 1) (by omega)
    have h7 := g.logEnd_nonneg (j + 1)
    refine le_trans ?_ h3
    gcongr
  · have h4 := hi j hji hhur ℓ hℓ hjℓ
    calc k * (2 * γ j * g.logEnd (j + 1)) = 2 * k * (γ j * g.logEnd (j + 1)) := by ring
      _ ≤ 2 * k * (1 / (2 * k) * ψ ℓ) := by gcongr
      _ = ψ ℓ := by field_simp

end Learner

/-- The cost of a hurried end, when the speed `y` is at most the square root of the growth `s` of
the logarithms: `y a ≤ √s a = s a / √s ≤ δ b`. -/
lemma mul_le_mul_of_le_sqrt {y s a b δ : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hδ : 0 < δ)
    (hy : y ≤ √s) (hδs : 1 / δ ≤ √s) (hab : s * a ≤ b) : y * a ≤ δ * b := by
  have h1 : 1 ≤ δ * √s := by rwa [div_le_iff₀' hδ] at hδs
  have h2 : √s ≤ δ * s := by
    calc √s ≤ δ * √s * √s := le_mul_of_one_le_left (Real.sqrt_nonneg s) h1
      _ = δ * s := by rw [mul_assoc, Real.mul_self_sqrt hs]
  calc y * a ≤ δ * s * a := mul_le_mul_of_nonneg_right (hy.trans h2) ha
    _ = δ * (s * a) := mul_assoc _ _ _
    _ ≤ δ * b := mul_le_mul_of_nonneg_left hab hδ.le

end Incognita.P014
