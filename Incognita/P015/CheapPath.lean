/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.PathCost

/-! # P015, `prop:key`: a cheap path creates a bad instance

Proof of the frozen statement `Incognita.Statements.P015.cheap_path` [INC-P015, Proposition
`prop:key`]. The event that the path is cheap is covered by finitely many slices
(`measureReal_cheap_le_sum`), so one of them has a probability bounded below; the bound
`exists_slice_bound` on the probability of this slice gives the bad instance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- **The slices cover the event that the path is cheap** [INC-P015, proof of Lemma `lem:middle`,
Step 1]: the part of the cost that is paid against `ξ` is between `0` and `log t_{ℓ+3} / β`. -/
lemma measureReal_cheap_le_sum {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    {ρ : Measure ℝ} {β : ℝ} (hβ : 0 < β) (g : Grid (Fintype.card α))
    (P : Measure (ℕ → Round Unit α ℝ)) [IsFiniteMeasure P] {μ : α → ℝ} {a : α} {r ξ : ℝ}
    (hμ : μ a ∈ ρ.expFamilyMeans id) (hM : ⨆ c, μ c ∈ ρ.expFamilyMeans id)
    (hr : r ∈ ρ.expFamilyMeans id) (hξ : ξ ∈ ρ.expFamilyMeans id) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (ℓ : ℕ) :
    P.real {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3))} ≤
      ∑ k ∈ Finset.range (⌊1 / (β * η)⌋₊ + 1), P.real {ω |
        pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3)) ∧
        k * η * Real.log (g.t (ℓ + 3)) ≤
          ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
            ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
              pullCount IT.action a (g.t ℓ) ω) ∧
        ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω +
          ρ.expFamilyDiv id r ξ * ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
            pullCount IT.action a (g.t ℓ) ω) < (k * η + η) * Real.log (g.t (ℓ + 3))} := by
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hω : pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3)) := hω
  have hL : 0 < Real.log (g.t (ℓ + 3)) := g.logEnd_pos (by omega)
  have h : (0 : ℝ) ≤ (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) -
      pullCount IT.action a (g.t ℓ) ω :=
    sub_nonneg.2 (Nat.cast_le.2 (pullCount_mono a (g.strictMono.monotone ℓ.le_succ) ω))
  have h0 : (0 : ℝ) ≤ pullCount IT.action a (g.t ℓ) ω := Nat.cast_nonneg _
  set Γ := ρ.expFamilyDiv id (μ a) ξ * pullCount IT.action a (g.t ℓ) ω + ρ.expFamilyDiv id r ξ *
    ((pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) with hΓdef
  have hΓ0 : 0 ≤ Γ := add_nonneg (mul_nonneg (Measure.expFamilyDiv_nonneg hμ hξ) h0)
    (mul_nonneg (Measure.expFamilyDiv_nonneg hr hξ) h)
  have hΓ : β * Γ ≤ pathCost ρ β g μ IT.action a r ξ ℓ ω := by
    have h1 := mul_nonneg (Measure.expFamilyDiv_nonneg hμ hM) h0
    have h2 := mul_nonneg (Measure.expFamilyDiv_nonneg hr hM) h
    simp only [hΓdef, pathCost, tiltCost]
    linarith
  have h1 : Γ / (η * Real.log (g.t (ℓ + 3))) ≤ 1 / (β * η) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : β * Γ ≤ Real.log (g.t (ℓ + 3)) := by nlinarith [hΓ.trans hω, mul_pos hε hL]
    nlinarith [mul_le_mul_of_nonneg_left h2 hη.le]
  have h3 := Nat.floor_le (div_nonneg hΓ0 (by positivity : 0 ≤ η * Real.log (g.t (ℓ + 3))))
  have h4 := Nat.lt_floor_add_one (Γ / (η * Real.log (g.t (ℓ + 3))))
  rw [le_div_iff₀ (by positivity)] at h3
  rw [div_lt_iff₀ (by positivity)] at h4
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Nat.floor_mono h1)))
    ⟨hω, by linarith, by linarith⟩

/-- [INC-P015, Proposition `prop:key`] For a consistent batched learner, if the path costs at most
`(1 - ε) log t_{ℓ+3}` with probability at least `p`, then for some `σ ∈ (0, 1)` the expected number
of pulls at `t_{ℓ+3}` of the sub-optimal arms is at least `σ^{-2β} t_{ℓ+3}^{ε - η}` in one of the
two instances where `a` has the mean `μ⋆ - σ` or `μ⋆ + σ`. The hypotheses on the grid and on the
number of arms are not used (frozen type). -/
@[nolint unusedArguments]
theorem cheap_path {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id)
    {x : ℝ} (_hx : 1 < x) (g : Grid (Fintype.card α)) (_hg : Tendsto g.ratio atTop (nhds x))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (meanClass ρ (Set.Icc j₀ j₁)))
    {μ : α → ℝ} [IsMarkovKernel (meanBandit ρ μ)] (hμ : ∀ c, μ c ∈ Set.Icc j₀ j₁)
    (hM : ⨆ c, μ c < j₁) {a : α} (ha : μ a < ⨆ c, μ c) {β : ℝ} (hβ : 0 < β)
    {r ξ : ℝ} (hr : r ∈ Set.Icc (μ a) (⨆ c, μ c)) (hξ : ξ ∈ Set.Ico (μ a) (⨆ c, μ c))
    {p η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ioo 0 1) :
    ∃ ℓ₀ : ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ℓ, ℓ₀ ≤ ℓ →
      p ≤ (trajMeasure alg (Environment.bandit (meanBandit ρ μ))).real
        {ω | pathCost ρ β g μ IT.action a r ξ ℓ ω ≤ (1 - ε) * Real.log (g.t (ℓ + 3))} →
      ∃ σ ∈ Set.Ioo (0 : ℝ) 1, (⨆ c, μ c) - σ ∈ Set.Icc j₀ j₁ ∧ (⨆ c, μ c) + σ ∈ Set.Icc j₀ j₁ ∧
        ∃ (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))
          (_ : IsMarkovKernel (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))),
          σ ^ (-2 * β) * (g.t (ℓ + 3) : ℝ) ^ (ε - η) ≤
            max (∫ ω, (pullCount IT.action a (g.t (ℓ + 3)) ω : ℝ) ∂(trajMeasure alg
                (Environment.bandit (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ))))))
              (∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t (ℓ + 3)) ω : ℝ)
                ∂(trajMeasure alg (Environment.bandit
                  (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))))) := by
  have hp0 := hp.1
  have hη0 := hη.1
  set η₁ := η / (8 * (1 + β)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  set N := ⌊1 / (β * η₁)⌋₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hTt : Tendsto (fun ℓ ↦ (g.t (ℓ + 3) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (g.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 3))
  choose v hv hev using fun k : ℕ ↦ exists_slice_bound hj hJ g hβ alg hb hc hμ hM ha hr hξ
    (show 0 ≤ k * η₁ by positivity) hη₁0
  -- the rank depends on the finitely many slices only
  have hvall : ∀ᶠ ℓ in atTop, ∀ k ∈ Finset.range N, v k ℓ ≤ p / (2 * N) :=
    (Filter.eventually_all_finset _).2 fun k _ ↦
      (hv k).eventually_le_const (by positivity)
  have hsmall : ∀ᶠ ℓ in atTop, (g.t (ℓ + 3) : ℝ) ^ (-(η / 2)) ≤ p / (8 * N) :=
    ((tendsto_rpow_neg_atTop (half_pos hη0)).comp hTt).eventually_le_const (by positivity)
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1
    ((hvall.and hsmall).and ((Filter.eventually_all_finset (Finset.range N)).2 fun k _ ↦ hev k))
  refine ⟨ℓ₀, fun ε hε ℓ hℓ hpP ↦ ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hℓ₀ ℓ hℓ
  -- one slice has a probability of at least `p / N`
  have hcov := hpP.trans (measureReal_cheap_le_sum hβ g _ (hJ (hμ a))
    (hJ ⟨(hμ a).1.trans ha.le, hM.le⟩) (hJ ⟨(hμ a).1.trans hr.1, hr.2.trans hM.le⟩)
    (hJ ⟨(hμ a).1.trans hξ.1, hξ.2.le.trans hM.le⟩) hε.1 hη₁0 ℓ)
  obtain ⟨k, hk, hkp⟩ := Finset.exists_le_of_sum_le (s := Finset.range N)
    (f := fun _ ↦ p / N) ⟨0, by simp [hN]⟩ (by
      refine le_trans (le_of_eq ?_) hcov
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp)
  obtain ⟨hm, hp', hkm, hkp', hle⟩ := h3 k hk _ rfl
  have hT1 : (1 : ℝ) < g.t (ℓ + 3) := by
    exact_mod_cast one_lt_two.trans_le (g.two_le_t (show 1 ≤ ℓ + 3 by omega))
  have hT0 : (0 : ℝ) < g.t (ℓ + 3) := one_pos.trans hT1
  have hbound := hkp.trans (hle ε hε.1)
  have hvk := h1 k hk
  set T := (g.t (ℓ + 3) : ℝ) with hT
  set σ := T ^ (-((k * η₁ + 4 * η₁) / 2)) with hσ
  refine ⟨σ, ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg hT1
    (neg_neg_of_pos (by positivity))⟩, by simpa using hm a, by simpa using hp' a, hkm, hkp', ?_⟩
  set X := ∫ ω, (pullCount IT.action a (g.t (ℓ + 3)) ω : ℝ) ∂(trajMeasure alg
    (Environment.bandit (meanBandit ρ (Function.update μ a ((⨆ c, μ c) - σ)))))
  set Y := ∑ c ∈ Finset.univ.erase a, ∫ ω, (pullCount IT.action c (g.t (ℓ + 3)) ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit (meanBandit ρ (Function.update μ a ((⨆ c, μ c) + σ)))))
  set e := ε + β * (k * η₁) - 4 * η₁ with he
  have hXY : X + Y ≤ 2 * max X Y := by linarith [le_max_left X Y, le_max_right X Y]
  have h4 : p / (8 * N) ≤ T ^ (-e) * max X Y := by
    have h5 : p / (2 * N) + p / (2 * N) = p / N := by field_simp; ring
    have h6 : p / (8 * N) * 4 = p / (2 * N) := by field_simp; ring
    have h7 := mul_le_mul_of_nonneg_left hXY (by positivity : 0 ≤ 2 * T ^ (-e))
    linarith
  -- the comparison of the exponents
  have h5 : σ ^ (-2 * β) * T ^ (ε - η) = T ^ e * T ^ (-(η / 2)) := by
    rw [hσ, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    congr 1
    rw [he, hη₁]
    field_simp
    ring
  calc σ ^ (-2 * β) * T ^ (ε - η) = T ^ e * T ^ (-(η / 2)) := h5
    _ ≤ T ^ e * (T ^ (-e) * max X Y) := by gcongr; exact h2.trans h4
    _ = max X Y := by rw [← mul_assoc, ← Real.rpow_add hT0, add_neg_cancel, Real.rpow_zero, one_mul]

end Incognita.P015
