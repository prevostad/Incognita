/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Profile

/-! # P011, `lem:trivial`: the trivial level

[INC-P011, Lemma `lem:trivial`]: on a grid with ratio limit `x ≥ 1`, a non-negative,
non-decreasing function of the round whose values at the batch ends have
`liminf_ℓ φ(t_ℓ) / log t_ℓ ≥ L` has `liminf_t φ(t) / log t ≥ L / x` over all rounds: for
`t_ℓ < t ≤ t_(ℓ+1)`, `φ(t) / log t ≥ φ(t_ℓ) / log t_(ℓ+1) = (φ(t_ℓ) / log t_ℓ) / x_(ℓ+1)`.

## Main statements

* `Incognita.P011.eventually_lt_div_log_of_monotoneOn`: the bound for one function `φ : ℕ → ℝ`
  (the paper's proof, which only uses property (a) of a profile, on the grid `g`).
* `Incognita.P011.trivial_level`: the frozen statement `Incognita.Statements.P011.trivial_level`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, proof of Lemma `lem:trivial`] Let `g` be a grid with `x_ℓ → x > 0`, and
`φ : ℕ → ℝ` non-negative and non-decreasing on the rounds `t ≥ 1`, with
`liminf_ℓ φ(t_ℓ) / log t_ℓ ≥ L`. Then `liminf_t φ(t) / log t ≥ L / x`. Only property (a) of a
profile, for the grid `g`, is used. -/
lemma eventually_lt_div_log_of_monotoneOn {K : ℕ} {x L : ℝ} (hx : 0 < x) {φ : ℕ → ℝ}
    (hφ0 : ∀ t, 1 ≤ t → 0 ≤ φ t) (hφ : MonotoneOn φ (Set.Ici 1)) (g : Grid K)
    (hg : Tendsto g.ratio atTop (𝓝 x))
    (hends : ∀ c < L, ∀ᶠ ℓ in atTop, c < φ (g.t ℓ) / Real.log (g.t ℓ)) :
    ∀ c < L / x, ∀ᶠ t : ℕ in atTop, c < φ t / Real.log t := by
  intro c hc
  have hcx : c * x < L := (lt_div_iff₀ hx).1 hc
  obtain ⟨c₁, hc₁, hc₁L⟩ := exists_between hcx
  -- `c₁ / x_(ℓ+1) → c₁ / x > c`
  have hlim : Tendsto (fun ℓ ↦ c₁ / g.ratio (ℓ + 1)) atTop (𝓝 (c₁ / x)) :=
    tendsto_const_nhds.div ((tendsto_add_atTop_iff_nat 1).2 hg) hx.ne'
  have hcc₁ : c < c₁ / x := (lt_div_iff₀ hx).2 hc₁
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 (((hends c₁ hc₁L).and
    ((tendsto_order.1 hlim).1 c hcc₁)).and (eventually_ge_atTop 1))
  refine eventually_atTop.2 ⟨g.t ℓ₀ + 1, fun t ht ↦ ?_⟩
  -- the batch `ℓ + 1` of the round `t`: `t_ℓ < t ≤ t_(ℓ+1)`
  set ℓ := g.batchOf (t - 1) - 1 with hℓdef
  have hb := g.one_le_batchOf (t - 1)
  have hbeq : g.batchOf (t - 1) = ℓ + 1 := by omega
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hbeq
  have hℓℓ₀ : ℓ₀ ≤ ℓ := by
    by_contra hlt
    have := g.strictMono.monotone (show ℓ + 1 ≤ ℓ₀ by omega)
    omega
  obtain ⟨⟨hφℓ, hrat⟩, hℓ1⟩ := hℓ₀ ℓ hℓℓ₀
  have hlogℓ : 0 < Real.log (g.t ℓ) := g.logEnd_pos hℓ1
  have hlogℓ1 : 0 < Real.log (g.t (ℓ + 1)) := g.logEnd_pos (by omega)
  have htpos : (0 : ℝ) < t := by have := g.two_le_t hℓ1; exact_mod_cast (by omega : 0 < t)
  have hlogt : 0 < Real.log t :=
    Real.log_pos (by have := g.two_le_t hℓ1; exact_mod_cast (by omega : 1 < t))
  have hlogt_le : Real.log t ≤ Real.log (g.t (ℓ + 1)) :=
    Real.log_le_log htpos (by exact_mod_cast (by omega : t ≤ g.t (ℓ + 1)))
  have hφt : φ (g.t ℓ) ≤ φ t :=
    hφ (Set.mem_Ici.2 (by have := g.two_le_t hℓ1; omega)) (Set.mem_Ici.2 (by omega))
      (by omega)
  have hφℓ0 : 0 ≤ φ (g.t ℓ) := hφ0 _ (by have := g.two_le_t hℓ1; omega)
  have hratio : g.ratio (ℓ + 1) = Real.log (g.t (ℓ + 1)) / Real.log (g.t ℓ) := by
    rw [g.ratio_of_two_le (by omega)]
    rfl
  have hratpos : 0 < g.ratio (ℓ + 1) := by rw [hratio]; positivity
  -- `c < c₁ / x_(ℓ+1) < (φ(t_ℓ) / log t_ℓ) / x_(ℓ+1) = φ(t_ℓ) / log t_(ℓ+1) ≤ φ(t) / log t`
  calc c < c₁ / g.ratio (ℓ + 1) := hrat
    _ < (φ (g.t ℓ) / Real.log (g.t ℓ)) / g.ratio (ℓ + 1) := div_lt_div_of_pos_right hφℓ hratpos
    _ = φ (g.t ℓ) / Real.log (g.t (ℓ + 1)) := by
      rw [hratio]
      field_simp
    _ ≤ φ (g.t ℓ) / Real.log t := div_le_div_of_nonneg_left hφℓ0 hlogt hlogt_le
    _ ≤ φ t / Real.log t := div_le_div_of_nonneg_right hφt hlogt.le

/-- [INC-P011, Lemma `lem:trivial`] Let `x ≥ 1`, `γ > 0`, `φ` a profile and `g ∈ 𝒢_x` such that
`liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ`. Then `liminf_(t → ∞) φ_g(t) / log t ≥ x γ`.
The hypothesis `γ > 0` and property (b) of a profile are not used
(`eventually_lt_div_log_of_monotoneOn`). -/
theorem trivial_level {K : ℕ} {x γ : ℝ} (hx : 1 ≤ x) (_hγ : 0 < γ)
    {φ : Incognita.BatchedBandits.Grid K → ℕ → ℝ} (hφ : Incognita.BatchedBandits.IsProfile φ)
    (g : Incognita.BatchedBandits.Grid K) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (hends : ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in Filter.atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ)) :
    ∀ c < x * γ, ∀ᶠ t : ℕ in Filter.atTop, c < φ g t / Real.log t := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have h := eventually_lt_div_log_of_monotoneOn hx0 (hφ.nonneg g) (hφ.monotoneOn g) g hg hends
  rwa [sq, mul_assoc, mul_div_cancel_left₀ _ hx0.ne'] at h

end Incognita.P011
