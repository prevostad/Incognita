/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.UpperBound
public import Incognita.P008.ChangeOfMeasure

/-! # P002: KL-UCB-`d`-Transfer is consistent

Proof of the first claim of [INC-P002, cor:optimal] (`optimal_isLawConsistent`): on every pair
of `Θ`, each arm `i` has `d(ν_i, ν'_i) < L_i`, so some optimal arm does, and thm:main (i)
(`upper_bound_klucb`) bounds `E[N_k(T)]` by `B log T` eventually for every suboptimal arm `k`
(`1/K_S(ν_k, μ⋆) < ∞` since `K_S(ν_k, μ⋆) > 0`); then `B log T / T^c → 0`. Only thm:main (i)
is used, not thm:main (ii), and the rates `c_k` of the corollary play no role.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P002

/-- [INC-P002, cor:optimal] KL-UCB-`d`-Transfer belongs to `Cons(N'')` for every sequence `N''`.
The pair `(ν, ν')`, the sizes `N'` and the rates `c_k` are not used (decision 14 of the
blueprint: the paper states the claim under them). -/
theorem optimal_isLawConsistent {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (_hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) (_N' : ℕ → α → ℕ) {c : α → ℝ}
    (_hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (_N' T k : ℝ) / Real.log T) atTop (𝓝 (c k))) :
    ∀ N'' : ℕ → α → ℕ, IsLawConsistent 𝓕 L N'' (klucbLawTransfer 𝓕 L) := by
  intro N'' ν₁ ν₁' hΘ k hk p hp
  obtain ⟨hν₁, hν₁', hd⟩ := hΘ
  have := hν₁.1
  have := hν₁'.1
  obtain ⟨i, hi⟩ : ∃ i, (ν₁ i)[id] = bestMean ν₁ := exists_eq_ciSup_of_finite
  have hup := upper_bound_klucb hK hS hS2 h𝓕 hL hν₁ hν₁' ⟨i, hi, hd i⟩ N'' hk
  -- `1 / K_S(ν_k, μ⋆)` is finite
  have hfin : (vecKs S (lawVec S (ν₁ k)) (bestMean ν₁))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (vecKs_lawVec_pos hS hν₁ hk).ne'
  set B : ℝ := (vecKs S (lawVec S (ν₁ k)) (bestMean ν₁))⁻¹.toReal + 1
  have hB : (vecKs S (lawVec S (ν₁ k)) (bestMean ν₁))⁻¹ < ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  -- eventually `E[N_k(T)] ≤ B log T`
  have hev : ∀ᶠ T : ℕ in atTop, ∫ x, (onlineCount k x.2 : ℝ)
      ∂(gameMeasure ν₁' (constSize (N'' T)) ν₁ (klucbLawTransfer 𝓕 L) T) ≤ B * Real.log T := by
    filter_upwards [eventually_lt_of_limsup_lt (hup.trans_lt hB), eventually_ge_atTop 3]
      with T hT hT3
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    rw [P008.lintegral_onlineCount_eq_ofReal, ← ENNReal.ofReal_div_of_pos hlog,
      ENNReal.ofReal_lt_ofReal_iff'] at hT
    exact ((div_lt_iff₀ hlog).1 hT.1).le
  have hlim : Tendsto (fun T : ℕ ↦ B * (Real.log T / (T : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun T ↦ div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)) ?_
  filter_upwards [hev] with T hT
  rw [← mul_div_assoc]
  gcongr

end Incognita.P002
