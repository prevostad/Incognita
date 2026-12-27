/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.UpperBound
public import Incognita.TransferBandits.LogPulls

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
  exact tendsto_integral_onlineCount_div_rpow_of_limsup_le k _ hfin hup hp

end Incognita.P002
