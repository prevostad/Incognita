/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredExamples

/-! # P018, `prop:shift`(ii)-(iv): the value of data with a common shift -/

@[expose] public section

open Bandits Incognita.TransferBandits
open LMLExplore (klBer)

open scoped ENNReal

namespace Incognita.Statements.P018

open Classical in
/-- [INC-P018, Proposition `prop:shift`(ii), (iii) and (iv)] In the model of a common shift, let
`θ = (μ, b) ∈ Θ_1` satisfy `μ_k, μ_k + b ∈ (μlow, 1 - μlow)` for every `k`, and `|b| < bmax`.
(ii) Without source data, `V_θ(0) = ∑_{k ≠ k⋆} Δ_k / kl(μ_k, μ⋆)`.
(iii) If `𝒥` is the set of the arms `k ≠ k⋆` and all the sizes are infinite, `V_θ(∞, …, ∞)` is
`min_{k ≠ k⋆} Δ_k / kl(μ_k, μ_k + Δ_min)` if `b - Δ_min > -bmax`, and `0` if `b - Δ_min < -bmax`.
(iv) If `𝒥 = [K]` and all the sizes are infinite, `V_θ(∞, …, ∞) = 0`.

Form: that of `Incognita.Statements.P018.shift_regular` for the model. `kl` is LMLExplore's `klBer`,
in `[0, ∞]`, positive and finite here, so the quotients have no junk value. `μ⋆` is `θ.val.1 kstar`,
where `kstar` is the best arm `k⋆`, and `Δ_min` is `minGap`. Item (ii) is stated for every `𝒥`, as
in the paper. -/
theorem shift_value {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {μlow bmax : ℝ}
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hbmax : 0 < bmax) (J : Set α) [Fintype J]
    {θ : CommonShiftParam α μlow bmax} (hθ : θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal)
    (hμ : ∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow))
    (hμb : ∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) (hb : |θ.val.2| < bmax) {kstar : α}
    (hk : kstar = bestArm ((commonShiftModel J μlow bmax).target θ)) {Δ : α → ℝ}
    (hΔ : Δ = gap ((commonShiftModel J μlow bmax).target θ)) {Δmin : ℝ}
    (hΔmin : Δmin = BatchedBandits.minGap ((commonShiftModel J μlow bmax).target θ)) :
    (commonShiftModel J μlow bmax).value θ 0 = ∑ k ∈ Finset.univ.erase kstar,
        ENNReal.ofReal (Δ k) / klBer (θ.val.1 k) (θ.val.1 kstar) ∧
      (J = {kstar}ᶜ → -bmax < θ.val.2 - Δmin →
        (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) =
          ⨅ k ∈ {k | k ≠ kstar}, ENNReal.ofReal (Δ k) / klBer (θ.val.1 k) (θ.val.1 k + Δmin)) ∧
      (J = {kstar}ᶜ → θ.val.2 - Δmin < -bmax →
        (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) = 0) ∧
      (J = Set.univ → (commonShiftModel J μlow bmax).value θ (fun _ ↦ ∞) = 0) := by
  sorry

end Incognita.Statements.P018
