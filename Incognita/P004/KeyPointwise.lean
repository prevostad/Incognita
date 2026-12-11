/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KeyBound

/-! # P004, Proposition `prop:key`: the pointwise split of the weight `w_s`

Steps 2–4 of the proof of [INC-P004, Proposition `prop:key`], for one sequence `x` with values at
most `1`. Write `Z_l = x_l - μ`, `Y_l = (μ - x_l)⁺`, the big jumps `B_s = {l < s : Y_l > β s}` and
the good part `G_s = ∑_{l < s, l ∉ B_s} Z_l`. Then (`devWeight_le_split`)

`w_s(x; μ) ≤ 1{G_s < sδ/2} s e ∑_{k ≤ 2s} ∏_{l < s} (1 - λ_k Z_l)`
`  + ∑_{2 ≤ k ≤ s} ∑_{|B| = k, B ⊆ [0, s)} s ∏_{l ∈ B} (k D / s) Y_l 1{Y_l > β s}`
`  + D ∑_{l ≥ 0} Y_l 1{Y_l > β (l + 1)}`,

with `λ_k = k/(2(1-μ)s)` and `D = 1/β + 2/δ`. The first term is the event `G_s < sδ/2`
(the paper's `E1_s ∪ E2_s`), bounded through the grid of [INC-P004, Lemma `lem:grid`]; the others
use [INC-P004, Lemma `lem:goodpart`] with `h = sδ/2`: one big jump (`E4_s`) gives the last term,
several (`E3_s`, and also the paper's `E1_s` when the good part is large) the middle one, where
the constant `kD` depends on the number `k` of big jumps.
-/

@[expose] public section

open MeasureTheory Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- Products over a filter of `Fin s` are products over the same filter of `range s`. -/
lemma prod_filter_fin_eq {M : Type*} [CommMonoid M] {s : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → M) :
    ∏ l ∈ (univ : Finset (Fin s)).filter (fun l : Fin s ↦ p (l : ℕ)), f (l : ℕ) =
      ∏ l ∈ (range s).filter p, f l := by
  rw [prod_filter, prod_filter, Fin.prod_univ_eq_prod_range (fun l ↦ if p l then f l else 1)]

/-- Sums over a filter of `Fin s` are sums over the same filter of `range s`. -/
lemma sum_filter_fin_eq {M : Type*} [AddCommMonoid M] {s : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → M) :
    ∑ l ∈ (univ : Finset (Fin s)).filter (fun l : Fin s ↦ p (l : ℕ)), f (l : ℕ) =
      ∑ l ∈ (range s).filter p, f l := by
  rw [sum_filter, sum_filter, Fin.sum_univ_eq_sum_range (fun l ↦ if p l then f l else 0)]

/-- **The pointwise split** [INC-P004, proof of Proposition `prop:key`, Steps 2–4]; see the
module docstring. On `G_s ≥ sδ/2` there is a big jump, since otherwise `∑_{l<s} Z_l = G_s > 0`
and `w_s = 0`; with `k` big jumps, each `Y_l > βs` gives
`max{1, 2k Y_l/(sδ)} ≤ (1/β + 2k/δ) Y_l/s ≤ k D Y_l / s`. -/
lemma devWeight_le_split {μ δ β : ℝ} (hμ : μ < 1) (hδ : 0 < δ) (hβ : 0 < β) {s : ℕ} (hs : 1 ≤ s)
    {x : ℕ → ℝ} (hx : ∀ l, x l ≤ 1) :
    devWeight μ s x ≤
      (if ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2 then
          ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
            ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))
        else 0) +
      ∑ k ∈ Icc 2 s, ∑ B ∈ powersetCard k (range s), ENNReal.ofReal s *
        ∏ l ∈ B, ENNReal.ofReal (k * (1 / β + 2 / δ) / s *
          (if β * s < μ - x l then μ - x l else 0)) +
      ENNReal.ofReal (1 / β + 2 / δ) *
        ∑' l : ℕ, ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) := by
  set c := 1 - μ with hcdef
  have hc : 0 < c := by linarith
  set D := 1 / β + 2 / δ with hD
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hmean : (∑ l ∈ range s, x l) / s ≤ μ
  swap
  · simp only [devWeight, hmean, ↓reduceIte]
    exact bot_le
  obtain ⟨hfin, hgr⟩ := kinf_empirical_dual hμ hs (x := x) fun l _ ↦ hx l
  obtain ⟨lam, hlam, hlamPr0⟩ := hgr.1
  simp only [devWeight, hmean, hfin, ↓reduceIte]
  rw [← hlamPr0]
  set Pr0 := ∏ l ∈ range s, (1 - lam * (x l - μ)) with hPr0
  set G := ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) with hG
  by_cases hGs : G < s * δ / 2
  · -- the good part is small: the grid
    simp only [hGs, ↓reduceIte]
    rw [add_assoc]
    refine le_add_right ?_
    obtain ⟨k, hk, hgrid⟩ := grid_max_le hc hs (z := fun l : Fin s ↦ x l - μ)
      (fun l ↦ by linarith [hx l]) lam hlam
    rw [Fin.prod_univ_eq_prod_range (fun l ↦ 1 - lam * (x l - μ)),
      Fin.prod_univ_eq_prod_range (fun l ↦ 1 - k / (2 * c * s) * (x l - μ))] at hgrid
    have hnn : ∀ j : ℕ, j ≤ 2 * s → ∀ l, 0 ≤ 1 - j / (2 * c * s) * (x l - μ) := by
      intro j hj l
      have hj' : (j : ℝ) / (2 * c * s) ≤ 1 / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        have : (j : ℝ) ≤ 2 * s := by exact_mod_cast hj
        nlinarith
      have hj0 : (0 : ℝ) ≤ j / (2 * c * s) := by positivity
      rcases le_total 0 (x l - μ) with h | h
      · have : j / (2 * c * s) * (x l - μ) ≤ 1 / c * c :=
          mul_le_mul hj' (by linarith [hx l]) h (by positivity)
        rw [one_div, inv_mul_cancel₀ hc.ne'] at this
        linarith
      · nlinarith
    calc (s : ℝ≥0∞) * ENNReal.ofReal Pr0
        ≤ (s : ℝ≥0∞) * ENNReal.ofReal (Real.exp 1 *
            ∏ l ∈ range s, (1 - k / (2 * c * s) * (x l - μ))) := by gcongr
      _ = ENNReal.ofReal (s * Real.exp 1) *
            ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hnn k hk l, ENNReal.ofReal_natCast]
          ring
      _ ≤ _ := by
          gcongr
          exact single_le_sum (f := fun k : ℕ ↦ ∏ l ∈ range s,
            ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ))) (fun _ _ ↦ by positivity)
            (mem_range.2 (by omega))
  simp only [hGs, ↓reduceIte, zero_add]
  replace hGs := not_lt.1 hGs
  -- the big jumps
  set p : ℕ → Prop := fun l ↦ β * s < μ - x l with hp
  set B := (range s).filter p with hB
  have hBne : B.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    have hGS : G = ∑ l ∈ range s, (x l - μ) := by
      refine sum_congr rfl fun l hl ↦ ?_
      have : ¬ p l := fun h ↦ by
        have : l ∈ B := mem_filter.2 ⟨hl, h⟩
        rw [hBe] at this
        exact absurd this (notMem_empty l)
      simp only [hp] at this
      simp only [this, ↓reduceIte]
    have hsum : ∑ l ∈ range s, (x l - μ) ≤ 0 := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [div_le_iff₀ hs0] at hmean
      linarith
    nlinarith
  set k := B.card with hk
  have hk1 : 1 ≤ k := card_pos.2 hBne
  have hks : k ≤ s := by
    calc k ≤ (range s).card := card_filter_le _ _
      _ = s := card_range s
  -- Lemma `lem:goodpart`
  have hgood := goodpart_prod_le hc hs (z := fun l : Fin s ↦ x l - μ)
    (fun l ↦ by linarith [hx l]) (B := (univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ))
    (by
      obtain ⟨l, hl⟩ := hBne
      rw [mem_filter, Finset.mem_range] at hl
      exact ⟨⟨l, hl.1⟩, mem_filter.2 ⟨mem_univ _, hl.2⟩⟩)
    (fun l hl ↦ by
      have := (mem_filter.1 hl).2
      simp only [hp] at this
      have : 0 ≤ β * s := by positivity
      linarith)
    (h := s * δ / 2) (by positivity)
    (by
      rw [compl_filter]
      rw [sum_filter_fin_eq (fun l ↦ ¬ p l) (fun l ↦ x l - μ), sum_filter]
      refine hGs.trans (le_of_eq ?_)
      refine sum_congr rfl fun l _ ↦ ?_
      by_cases h : β * s < μ - x l
      · have h' : p l := h
        simp [h, h']
      · have h' : ¬ p l := h
        simp [h, h'])
    lam hlam
  rw [Fin.prod_univ_eq_prod_range (fun l ↦ 1 - lam * (x l - μ)),
    prod_filter_fin_eq p (fun l ↦ max 1
      (((univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ)).card * |x l - μ| /
        (s * δ / 2)))] at hgood
  have hcard : ((univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ)).card = k := by
    rw [hk, hB, card_filter, card_filter,
      Fin.sum_univ_eq_sum_range (fun l ↦ if p l then 1 else 0)]
  rw [hcard, ← hB] at hgood
  -- each factor is at most `k D Y_l / s`
  have hfac : ∀ l ∈ B, max 1 (k * |x l - μ| / (s * δ / 2)) ≤
      k * D / s * (if β * s < μ - x l then μ - x l else 0) := by
    intro l hl
    have hpl : β * s < μ - x l := (mem_filter.1 hl).2
    simp only [hpl, ↓reduceIte]
    rw [abs_of_neg (by nlinarith [hβ, hs0] : x l - μ < 0), neg_sub]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hy : 0 < μ - x l := lt_trans (by positivity) hpl
    refine max_le ?_ ?_
    · -- `1 < Y_l / (β s) ≤ k Y_l/(β s)`
      have h1 : 1 ≤ (μ - x l) / (β * s) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : (μ - x l) / (β * s) ≤ k * D / s * (μ - x l) := by
        rw [hD, div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_pos hy hδ]
      linarith
    · rw [hD]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [mul_pos hy hβ, mul_pos (mul_pos hy hβ) hδ]
  have hPr0le : Pr0 ≤ ∏ l ∈ B, (k * D / s * (if β * s < μ - x l then μ - x l else 0)) :=
    hgood.trans (Finset.prod_le_prod₀ (fun l _ ↦ zero_le_one.trans (le_max_left _ _)) hfac)
  have hnn : ∀ l ∈ B, 0 ≤ k * D / s * (if β * s < μ - x l then μ - x l else 0) := by
    intro l hl
    have hpl : β * s < μ - x l := (mem_filter.1 hl).2
    simp only [hpl, ↓reduceIte]
    have : 0 ≤ μ - x l := le_trans (by positivity) hpl.le
    positivity
  have hsPr0 : (s : ℝ≥0∞) * ENNReal.ofReal Pr0 ≤ ENNReal.ofReal s *
      ∏ l ∈ B, ENNReal.ofReal (k * D / s * (if β * s < μ - x l then μ - x l else 0)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg hnn, ENNReal.ofReal_natCast]
    gcongr
  rcases (Nat.lt_or_ge 1 k) with hk2 | hk2
  · -- at least two big jumps: one term of the middle sum
    refine le_add_right (hsPr0.trans ?_)
    refine le_trans ?_ (single_le_sum (f := fun k : ℕ ↦ ∑ B ∈ powersetCard k (range s),
      ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (k * D / s *
        (if β * s < μ - x l then μ - x l else 0))) (fun _ _ ↦ by positivity)
      (mem_Icc.2 ⟨hk2, hks⟩))
    exact single_le_sum (f := fun B : Finset ℕ ↦ ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal
      (k * D / s * (if β * s < μ - x l then μ - x l else 0))) (fun _ _ ↦ by positivity)
      (mem_powersetCard.2 ⟨filter_subset _ _, rfl⟩)
  · -- one big jump `l⋆`: at most `D Y_{l⋆}`, and `β (l⋆ + 1) ≤ β s < Y_{l⋆}`
    have hk1e : k = 1 := le_antisymm hk2 hk1
    obtain ⟨l₀, hl₀⟩ := card_eq_one.1 hk1e
    refine le_add_left (hsPr0.trans ?_)
    have hl₀B : l₀ ∈ B := by rw [hl₀]; exact mem_singleton_self l₀
    have hl₀s : l₀ < s := Finset.mem_range.1 (mem_filter.1 hl₀B).1
    have hpl : β * s < μ - x l₀ := (mem_filter.1 hl₀B).2
    have hpl' : β * (l₀ + 1) < μ - x l₀ := by
      have : (l₀ : ℝ) + 1 ≤ s := by exact_mod_cast hl₀s
      nlinarith
    rw [hl₀, Finset.prod_singleton]
    simp only [hpl, ↓reduceIte]
    rw [hk1e, Nat.cast_one, one_mul,
      ← ENNReal.ofReal_mul hs0.le]
    have heq : (s : ℝ) * (D / s * (μ - x l₀)) = D * (μ - x l₀) := by field_simp
    rw [heq, ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine le_trans (le_of_eq ?_) (le_tsum (fun l : ℕ ↦ ENNReal.ofReal
      (if β * (l + 1) < μ - x l then μ - x l else 0)) l₀)
    simp only [hpl', ↓reduceIte]

end Incognita.P004
