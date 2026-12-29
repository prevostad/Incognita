/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PurchasePrice
public import Mathlib.Topology.Algebra.Ring.Real

/-! # P018, `lem:paths`: monotone purchases -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal Pointwise

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:paths`] Let `d ≥ 1`, let `δ_1, …, δ_d > 0`, let `I` be a finite or
infinite interval of `ℕ`, and let `(S_u)_{u ∈ I}` be nonempty closed convex subsets of `[0, ∞)^d`
with `S_{u'} ⊆ S_u` for `u ≤ u'` and `S_u + [0, ∞)^d ⊆ S_u`. Let `c_u` be the minimum of
`∑_k δ_k x_k` over `S_u`. There are points `z_u ∈ S_u`, nondecreasing in `u` coordinatewise, with
`∑_k δ_k z_{u,k} ≤ Γ_d c_u` for every `u`.

Form: an interval of `ℕ` is an order-connected set. The sets are given for every `u : ℕ`, and only
those with `u ∈ I` are constrained; so are the points. The minimum is written as an infimum; it is
attained, since the set is closed and the costs are positive. The last inequality is in `[0, ∞]`,
where `Γ_d` is; both of its sides are nonnegative. -/
theorem monotone_purchases {d : ℕ} (hd : 1 ≤ d) {δ : Fin d → ℝ} (hδ : ∀ k, 0 < δ k)
    {I : Set ℕ} (hI : I.OrdConnected) {S : ℕ → Set (Fin d → ℝ)}
    (hne : ∀ u ∈ I, (S u).Nonempty) (hcl : ∀ u ∈ I, IsClosed (S u))
    (hconv : ∀ u ∈ I, Convex ℝ (S u)) (h0 : ∀ u ∈ I, S u ⊆ Set.Ici 0) (hanti : AntitoneOn S I)
    (hadd : ∀ u ∈ I, S u + Set.Ici 0 ⊆ S u) :
    ∃ z : ℕ → Fin d → ℝ, (∀ u ∈ I, z u ∈ S u) ∧ MonotoneOn z I ∧
      ∀ u ∈ I, ENNReal.ofReal (∑ k, δ k * z u k) ≤
        priceOfGoods d * ENNReal.ofReal (sInf ((fun x ↦ ∑ k, δ k * x k) '' S u)) := by
  sorry

end Incognita.Statements.P018
