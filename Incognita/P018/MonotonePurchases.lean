/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Goods

/-! # P018, `lem:paths`: monotone purchases

The definition of `Γ_d` gives a path for the first `n + 1` sets, with the factor
`Γ_d + 1 / (n + 1)`, since the infimum in `purchasePrice` is not known to be attained. The paths on
all the integers are in a product of compact sets, where the constraints for `n` define a decreasing
sequence of closed sets: this replaces the diagonal subsequence of the paper.

## Main statements

* `exists_purchase_path`: the path for finitely many sets.
* `exists_monotone_purchases`: the lemma when the sets are indexed by all the integers.
* `monotone_purchases` [INC-P018, lem:paths]. -/

@[expose] public section

open Finset Filter Incognita.TransferBandits

open scoped ENNReal NNReal Pointwise Topology

namespace Incognita.P018

variable {d : ℕ} {δ : Fin d → ℝ}

/-- The points of a closed subset of the orthant with a bounded cost form a compact set. -/
lemma isCompact_inter_cost_le (hδ : ∀ k, 0 < δ k) {S : Set (Fin d → ℝ)} (hcl : IsClosed S)
    (h0 : S ⊆ Set.Ici 0) (M : ℝ) : IsCompact (S ∩ {x | ∑ k, δ k * x k ≤ M}) := by
  refine (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun k ↦ M / δ k)).of_isClosed_subset
    (hcl.inter (isClosed_le (by fun_prop) continuous_const)) fun x hx ↦ ⟨h0 hx.1, fun k ↦ ?_⟩
  rw [le_div_iff₀ (hδ k), mul_comm]
  exact (single_le_sum (f := fun k ↦ δ k * x k)
    (fun k _ ↦ mul_nonneg (hδ k).le (h0 hx.1 k)) (mem_univ k)).trans hx.2

/-- A nonempty closed subset of the orthant has a cheapest point. -/
lemma exists_isLeast_cost (hδ : ∀ k, 0 < δ k) {S : Set (Fin d → ℝ)} (hne : S.Nonempty)
    (hcl : IsClosed S) (h0 : S ⊆ Set.Ici 0) :
    ∃ p ∈ S, IsLeast ((fun x ↦ ∑ k, δ k * x k) '' S) (∑ k, δ k * p k) := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨p, hp, hmin⟩ := (isCompact_inter_cost_le hδ hcl h0 (∑ k, δ k * y k)).exists_isMinOn
    ⟨y, hy, show _ ≤ _ from le_rfl⟩ (f := fun x ↦ ∑ k, δ k * x k) (by fun_prop)
  refine ⟨p, hp.1, ⟨p, hp.1, rfl⟩, Set.forall_mem_image.2 fun x hx ↦ ?_⟩
  rcases le_total (∑ k, δ k * x k) (∑ k, δ k * y k) with h | h
  · exact hmin ⟨hx, h⟩
  · exact hp.2.trans h

/-- [INC-P018, lem:paths] For finitely many sets, and any factor `β > Γ_d`, the definition of `Γ_d`
in the variables `δ_k x_k` gives a path. -/
lemma exists_purchase_path (hδ : ∀ k, 0 < δ k) {S : ℕ → Set (Fin d → ℝ)}
    (hconv : ∀ u, Convex ℝ (S u)) (h0 : ∀ u, S u ⊆ Set.Ici 0) (hanti : Antitone S)
    (hadd : ∀ u, S u + Set.Ici 0 ⊆ S u) {p : ℕ → Fin d → ℝ} (hp : ∀ u, p u ∈ S u)
    (hmono : Monotone fun u ↦ ∑ k, δ k * p u k) {β : ℝ} (hβ : priceOfGoods d < ENNReal.ofReal β)
    (n : ℕ) :
    ∃ z : Fin (n + 1) → Fin d → ℝ, Monotone z ∧ ∀ u : Fin (n + 1), z u ∈ S u ∧
      ∑ k, δ k * z u k ≤ β * ∑ k, δ k * p u k := by
  let q : Fin (n + 1) → Fin d → ℝ := fun u k ↦ δ k * p u k
  have hq0 : 0 ≤ q := fun u k ↦ mul_nonneg (hδ k).le (h0 u (hp u) k)
  have h := (purchasePrice_le_priceOfGoods hq0 fun u v huv ↦ hmono huv).trans_lt hβ
  simp only [purchasePrice, iInf_lt_iff] at h
  obtain ⟨β', ⟨-, z, hz⟩, hβ'⟩ := h
  have hβ'' : (β' : ℝ) ≤ β :=
    ((ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hβ').le
  let L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ := LinearMap.pi fun k ↦ (δ k)⁻¹ • LinearMap.proj k
  have hL : ∀ x k, L x k = (δ k)⁻¹ * x k := fun x k ↦ by simp [L]
  refine ⟨fun u ↦ L (z u), fun u v huv k ↦ ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · simp only [hL]
    exact mul_le_mul_of_nonneg_left (hz.monotone huv k) (inv_nonneg.2 (hδ k).le)
  · refine purchaseSet_subset (S := L ⁻¹' S u) ((hconv u).linear_preimage L) ?_ (fun v huv ↦ ?_)
      (hz.mem u)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Set.mem_preimage, map_add]
      refine hadd u ⟨L x, hx, L y, fun k ↦ ?_, rfl⟩
      rw [hL]
      exact mul_nonneg (inv_nonneg.2 (hδ k).le) (Set.mem_Ici.1 hy k)
    · have : L (q v) = p v := by
        ext k
        rw [hL, inv_mul_cancel_left₀ (hδ k).ne']
      rw [Set.mem_preimage, this]
      exact hanti (show (u : ℕ) ≤ v from huv) (hp v)
  · calc ∑ k, δ k * L (z u) k = ∑ k, z u k :=
          sum_congr rfl fun k _ ↦ by rw [hL, mul_inv_cancel_left₀ (hδ k).ne']
      _ ≤ β' * ∑ k, q u k := hz.sum_le u
      _ ≤ β * ∑ k, δ k * p u k :=
          mul_le_mul_of_nonneg_right hβ'' (sum_nonneg fun k _ ↦ hq0 u k)

/-- [INC-P018, lem:paths] The lemma for sets indexed by all the integers. -/
lemma exists_monotone_purchases (hδ : ∀ k, 0 < δ k) {S : ℕ → Set (Fin d → ℝ)}
    (hne : ∀ u, (S u).Nonempty) (hcl : ∀ u, IsClosed (S u)) (hconv : ∀ u, Convex ℝ (S u))
    (h0 : ∀ u, S u ⊆ Set.Ici 0) (hanti : Antitone S) (hadd : ∀ u, S u + Set.Ici 0 ⊆ S u) :
    ∃ z : ℕ → Fin d → ℝ, (∀ u, z u ∈ S u) ∧ Monotone z ∧
      ∀ u, ENNReal.ofReal (∑ k, δ k * z u k) ≤
        priceOfGoods d * ENNReal.ofReal (sInf ((fun x ↦ ∑ k, δ k * x k) '' S u)) := by
  choose p hp hmin using fun u ↦ exists_isLeast_cost hδ (hne u) (hcl u) (h0 u)
  set c : ℕ → ℝ := fun u ↦ ∑ k, δ k * p u k with hc
  have hc0 : ∀ u, 0 ≤ c u := fun u ↦ sum_nonneg fun k _ ↦ mul_nonneg (hδ k).le (h0 u (hp u) k)
  have hcm : Monotone c := fun u v huv ↦ (hmin u).2 ⟨p v, hanti huv (hp v), rfl⟩
  have hΓ : priceOfGoods d ≠ ∞ := ((priceOfGoods_le_exp d).trans_lt ENNReal.ofReal_lt_top).ne
  set G := (priceOfGoods d).toReal with hG
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  -- the paths that satisfy the constraints for the first `n + 1` sets
  let F : ℕ → Set (ℕ → Fin d → ℝ) := fun n ↦
    (Set.univ.pi fun u ↦ S u ∩ {x | ∑ k, δ k * x k ≤ (G + 1) * c u}) ∩
      ({z | ∀ u ≤ n, ∑ k, δ k * z u k ≤ (G + 1 / ((n : ℝ) + 1)) * c u} ∩
        {z | ∀ u v, u ≤ v → v ≤ n → z u ≤ z v})
  have hK : IsCompact (Set.univ.pi fun u ↦ S u ∩ {x | ∑ k, δ k * x k ≤ (G + 1) * c u}) :=
    isCompact_univ_pi fun u ↦ isCompact_inter_cost_le hδ (hcl u) (h0 u) _
  have hFclosed : ∀ n, IsClosed (F n) := fun n ↦ by
    refine hK.isClosed.inter (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
        isClosed_le (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_le (continuous_apply u) (continuous_apply v)
  have hstep : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦ by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hFne : ∀ n, (F n).Nonempty := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨z, hz, hzS⟩ := exists_purchase_path hδ hconv h0 hanti hadd hp hcm
      (β := G + 1 / ((n : ℝ) + 1))
      ((ENNReal.lt_ofReal_iff_toReal_lt hΓ).2 (by linarith)) n
    let z' : ℕ → Fin d → ℝ := fun u ↦ if h : u < n + 1 then z ⟨u, h⟩ else p u
    have hz' : ∀ u (h : u < n + 1), z' u = z ⟨u, h⟩ := fun u h ↦ by simp only [z', h, dite_true]
    refine ⟨z', fun u _ ↦ ?_, fun u hu ↦ ?_, fun u v huv hv ↦ ?_⟩
    · by_cases h : u < n + 1
      · rw [hz' u h]
        exact ⟨(hzS ⟨u, h⟩).1, (hzS ⟨u, h⟩).2.trans
          (mul_le_mul_of_nonneg_right (by linarith [hstep n]) (hc0 u))⟩
      · simp only [z', h, dite_false]
        exact ⟨hp u, le_mul_of_one_le_left (hc0 u) (by linarith)⟩
    · rw [hz' u (by omega)]
      exact (hzS ⟨u, by omega⟩).2
    · rw [hz' u (by omega), hz' v (by omega)]
      exact hz (Fin.mk_le_mk.2 huv)
  have hFanti : ∀ n, F (n + 1) ⊆ F n := fun n z hz ↦ by
    refine ⟨hz.1, fun u hu ↦ (hz.2.1 u (by omega)).trans
      (mul_le_mul_of_nonneg_right ?_ (hc0 u)), fun u v huv hv ↦ hz.2.2 u v huv (by omega)⟩
    push_cast
    gcongr
    linarith
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hFanti hFne
    (hK.of_isClosed_subset (hFclosed 0) Set.inter_subset_left) hFclosed
  rw [Set.mem_iInter] at hz
  refine ⟨z, fun u ↦ ((hz 0).1 u (Set.mem_univ u)).1, fun u v huv ↦ (hz v).2.2 u v huv le_rfl,
    fun u ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ (G + 1 / ((n : ℝ) + 1)) * c u) atTop (𝓝 ((G + 0) * c u)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add G).mul_const _
  have hle : ∑ k, δ k * z u k ≤ G * c u := by
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim ((eventually_ge_atTop u).mono fun n hn ↦ (hz n).2.1 u hn)
  rw [(hmin u).csInf_eq]
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ENNReal.ofReal_mul hG0, hG, ENNReal.ofReal_toReal hΓ]

/-- [INC-P018, Lemma `lem:paths`] Let `d ≥ 1`, let `δ_1, …, δ_d > 0`, let `I` be a finite or
infinite interval of `ℕ`, and let `(S_u)_{u ∈ I}` be nonempty closed convex subsets of `[0, ∞)^d`
with `S_{u'} ⊆ S_u` for `u ≤ u'` and `S_u + [0, ∞)^d ⊆ S_u`. Let `c_u` be the minimum of
`∑_k δ_k x_k` over `S_u`. There are points `z_u ∈ S_u`, nondecreasing in `u` coordinatewise, with
`∑_k δ_k z_{u,k} ≤ Γ_d c_u` for every `u`. That `d ≥ 1` and that `I` is an interval are not used:
for `u ∉ I`, the intersection of the `S_v`, `v ∈ I`, `v ≤ u`, is a set of the same kind. -/
@[nolint unusedArguments]
theorem monotone_purchases {d : ℕ} (_hd : 1 ≤ d) {δ : Fin d → ℝ} (hδ : ∀ k, 0 < δ k)
    {I : Set ℕ} (_hI : I.OrdConnected) {S : ℕ → Set (Fin d → ℝ)}
    (hne : ∀ u ∈ I, (S u).Nonempty) (hcl : ∀ u ∈ I, IsClosed (S u))
    (hconv : ∀ u ∈ I, Convex ℝ (S u)) (h0 : ∀ u ∈ I, S u ⊆ Set.Ici 0) (hanti : AntitoneOn S I)
    (hadd : ∀ u ∈ I, S u + Set.Ici 0 ⊆ S u) :
    ∃ z : ℕ → Fin d → ℝ, (∀ u ∈ I, z u ∈ S u) ∧ MonotoneOn z I ∧
      ∀ u ∈ I, ENNReal.ofReal (∑ k, δ k * z u k) ≤
        priceOfGoods d * ENNReal.ofReal (sInf ((fun x ↦ ∑ k, δ k * x k) '' S u)) := by
  let S' : ℕ → Set (Fin d → ℝ) := fun u ↦ Set.Ici 0 ∩ ⋂ v ∈ {v | v ∈ I ∧ v ≤ u}, S v
  have hS' : ∀ u ∈ I, S' u = S u := fun u hu ↦ by
    refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.1 hx.2 u ⟨hu, le_rfl⟩)
      fun x hx ↦ ⟨h0 u hu hx, Set.mem_iInter₂.2 fun v hv ↦ hanti hv.1 hu hv.2 hx⟩
  have hS'ne : ∀ u, (S' u).Nonempty := fun u ↦ by
    -- the last set of index `v ≤ u` is contained in the others
    rcases {v | v ∈ I ∧ v ≤ u}.eq_empty_or_nonempty with h | h
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp [h]⟩
    · obtain ⟨w, hw, hmax⟩ := ((Set.finite_Iic u).subset
        (show {v | v ∈ I ∧ v ≤ u} ⊆ Set.Iic u from fun v hv ↦ hv.2)).exists_maximal h
      obtain ⟨x, hx⟩ := hne w hw.1
      refine ⟨x, h0 w hw.1 hx, Set.mem_iInter₂.2 fun v hv ↦ hanti hv.1 hw.1 ?_ hx⟩
      exact (le_total v w).elim id fun h ↦ hmax hv h
  have hS'add : ∀ u, S' u + Set.Ici 0 ⊆ S' u := by
    rintro u _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_nonneg (Set.mem_Ici.1 hx.1) (Set.mem_Ici.1 hy), Set.mem_iInter₂.2 fun v hv ↦
      hadd v hv.1 ⟨x, Set.mem_iInter₂.1 hx.2 v hv, y, hy, rfl⟩⟩
  obtain ⟨z, hz, hzm, hzc⟩ := exists_monotone_purchases hδ hS'ne
    (fun u ↦ isClosed_Ici.inter (isClosed_biInter fun v hv ↦ hcl v hv.1))
    (fun u ↦ (convex_Ici 0).inter (convex_iInter₂ fun v hv ↦ hconv v hv.1))
    (fun u ↦ Set.inter_subset_left)
    (fun u u' huu ↦ Set.inter_subset_inter_right _
      (Set.biInter_subset_biInter_left fun v hv ↦ ⟨hv.1, hv.2.trans huu⟩)) hS'add
  refine ⟨z, fun u hu ↦ hS' u hu ▸ hz u, hzm.monotoneOn I, fun u hu ↦ ?_⟩
  rw [← hS' u hu]
  exact hzc u

end Incognita.P018
