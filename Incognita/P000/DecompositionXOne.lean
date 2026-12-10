/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.P000.ConsistencyTest
public import Incognita.P000.Tools

/-! # P000: the decomposition of the pulls of a sub-optimal arm when `x = 1`

Proof of the frozen statement `Incognita.Statements.P000.decomposition_xone`
([INC-P000, Lemma `lem:decompC`]), with exactly the frozen type, for every outcome `X` of the
reward stacks and every run of HY on it.

The proof is the abstract form `le_add_sum_of_classes` (`Counting.lean`) with the four classes of
a batch `j ∈ (ℓ₄, L]` read along the run:
* *bad*: `X ∈ 𝒟_j ∪ 𝒱⋆_j ∪ 𝒱^a_j`, where the batch is paid (`n_j ≤ B_j`);
* *good* and *other*: outside the bad events, the batch `j` is not activated or `a` is rejected
  at `t_(j-1)`, and `D = 𝒦_inf(ν̂_a(t_(j-1)), m⋆ - 2ε)` is above or below `D'_ε`; Lemma
  `lem:fewC` (`few_observations_xone`) puts the outcome in `𝒢_j ∪ 𝒪_j`, and Lemma `lem:pullsC`(ii)
  (`pulls_xone`) with Lemmas `lem:constC`(b) and `lem:logcountC` bounds the count;
* *ambiguous*: `a` is ambiguous in an activated batch; Lemma `lem:pullsC`(iii) bounds the
  increment by `c_(j-1)`, and Lemma `lem:amb` (`consistency_test_xone`) puts the outcome in
  `E^amb_(j-1)(ε)`.
The class-`𝒪` sum is bounded by Lemma `lem:distinct`(i) (`distinct_counts`).
-/

@[expose] public section

open Learning MeasureTheory
open scoped ENNReal

namespace Incognita.P000

open Incognita.BatchedBandits

/-- [INC-P000, proof of Lemma `lem:decompC`, Step 1, the whole batches] A batch whose outcome
lies in one of three events pays at most the sum of the three indicators: if `bad j` implies
`x ∈ S₁ j ∪ S₂ j ∪ S₃ j` and `B j ≥ 0` on `s`, then
`∑_(j ∈ s) B_j 𝟙(bad j) ≤ ∑_(j ∈ s) B_j (𝟙_(S₁ j)(x) + 𝟙_(S₂ j)(x) + 𝟙_(S₃ j)(x))`. -/
lemma sum_ite_le_sum_indicator_three {β : Type*} (s : Finset ℕ) (bad : ℕ → Prop)
    [DecidablePred bad] (S₁ S₂ S₃ : ℕ → Set β) (B : ℕ → ℝ) (x : β) (hB : ∀ j, 0 ≤ B j)
    (hbad : ∀ j, bad j → x ∈ S₁ j ∨ x ∈ S₂ j ∨ x ∈ S₃ j) :
    ∑ j ∈ s, (if bad j then B j else 0) ≤ ∑ j ∈ s, ((S₁ j).indicator (fun _ ↦ B j) x +
      (S₂ j).indicator (fun _ ↦ B j) x + (S₃ j).indicator (fun _ ↦ B j) x) := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h₁ : 0 ≤ (S₁ j).indicator (fun _ ↦ B j) x := Set.indicator_nonneg (fun _ _ ↦ hB j) x
  have h₂ : 0 ≤ (S₂ j).indicator (fun _ ↦ B j) x := Set.indicator_nonneg (fun _ _ ↦ hB j) x
  have h₃ : 0 ≤ (S₃ j).indicator (fun _ ↦ B j) x := Set.indicator_nonneg (fun _ _ ↦ hB j) x
  by_cases hb : bad j
  · rw [ite_eq_left hb]
    rcases hbad j hb with h | h | h
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_mem h]; linarith
    · rw [Set.indicator_of_mem h]; linarith
  · rw [ite_eq_right hb]
    linarith

/-- [INC-P000, proof of Lemma `lem:decompC`, Step 2, the nets of an ambiguous `a`] If a batch
`j = ℓ + 1 ∈ (l, L]` of the class `Am` has its previous batch `ℓ` activated (`act ℓ`) and the
outcome in `E ℓ`, then `∑_(j ∈ (l, L]) c'_j 𝟙(Am j) ≤ ∑_(ℓ ∈ [l, L), act ℓ) c_ℓ 𝟙_(E ℓ)(x)`, where
`c'_(ℓ+1) = c_ℓ ≥ 0`. -/
lemma sum_Ioc_ite_le_sum_filter_indicator {β : Type*} {l L : ℕ} (Am act : ℕ → Prop)
    [DecidablePred Am] [DecidablePred act] (E : ℕ → Set β) (c' c : ℕ → ℝ) (x : β)
    (hc : ∀ ℓ, 0 ≤ c ℓ) (hcc : ∀ ℓ, c' (ℓ + 1) = c ℓ)
    (hAm : ∀ ℓ, l ≤ ℓ → Am (ℓ + 1) → act ℓ ∧ x ∈ E ℓ) :
    ∑ j ∈ Finset.Ioc l L, (if Am j then c' j else 0) ≤
      ∑ ℓ ∈ (Finset.Ico l L).filter act, (E ℓ).indicator (fun _ ↦ c ℓ) x := by
  have hIoc : Finset.Ioc l L = Finset.Ico (l + 1) (L + 1) := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIoc, ← Finset.sum_Ico_add', Finset.sum_filter]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [hcc]
  by_cases h : Am (ℓ + 1)
  · obtain ⟨h₁, h₂⟩ := hAm ℓ (Finset.mem_Ico.mp hℓ).1 h
    rw [ite_eq_left h, ite_eq_left h₁, Set.indicator_of_mem h₂]
  · rw [ite_eq_right h]
    split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ hc ℓ) x
    · exact le_rfl

/-- [INC-P000, Lemma `lem:decompC`] With `ε ∈ (0, ε₀]`, `ℓ₅(ε) = ℓ₄(ε) + 1` (the rank unfolded
into every `l4` with its properties), every outcome `X` of the stacks and every run of HY reading
it: for every `L ≥ ℓ₅(ε)`, `N_a(t_L)` is at most the main term `log t_L/d_a + C₁ ε log t_L`, plus
`t_(ℓ₅-1) + K`, the whole batches on `𝒟_j ∪ 𝒱⋆_j ∪ 𝒱^a_j`, the class-`𝒪` sum and the nets
`c_ℓ 𝟙(E^amb_ℓ(ε))` of the activated batches.

Proof: `le_add_sum_of_classes` with the classes read by Lemmas `lem:fewC`, `lem:pullsC`,
`lem:logcountC`, `lem:constC`(b) and `lem:amb` (`consistency_test_xone`) at each batch
`j ∈ (ℓ₄, L]`, then Lemma `lem:distinct`(i) for the class-`𝒪` sum. -/
theorem decomposition_xone {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {as a : α} (has : Bandits.gap ν as = 0) (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ η₀ δ C0 yb : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀)))
    (hC0 : C0 = (4 + 2 * Real.log (1 / (1 - (ms + ε₀)))) * Real.exp (2 * (1 + 2 * η₀)))
    (hyb : yb = ⨆ ℓ, g.ratio ℓ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀)
    {Dp Ce C1 : ℝ} (hDp : Dp = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (ms - 2 * ε)).toReal - ε)
    (hCe : Ce = Fintype.card α + 16 * yb * (Real.log (1 / (1 - (ms + ε))) + 1) /
      ((1 - δ) * ε ^ 2))
    (hC1 : C1 = 2 / da + 4 * cs / da ^ 2)
    {Me : ℕ} (hMe : (Me : ℤ) = max 1 ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
      (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉)
    (n : ℕ → ℕ) (hn : ∀ ℓ, n ℓ = ⌈(1 - δ) * Real.log (g.t ℓ) /
      (Real.log (1 / (1 - (ms + ε))) + 1)⌉₊)
    -- the failure event `E^amb_ℓ(ε)`
    (Eamb : ℕ → Set (α → ℕ → ℝ))
    (hEamb : ∀ ℓ, Eamb ℓ =
      (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t ℓ)) ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2))))ᶜ ∪
        Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t (ℓ + 1))) ((1 + η₀) * Real.log (g.t (ℓ + 1)) / (2 * ε ^ 2)) ∪
        (Incognita.BatchedBandits.EvA.accurate ν (g.hyGamma ℓ * da * (1 - ms) / 64)
          (g.netSize β (ℓ - 1)))ᶜ ∪
        (Incognita.BatchedBandits.EvA.lowDiv a ms (da - g.hyGamma ℓ * da / 32) (n ℓ) ∪
          Incognita.BatchedBandits.EvA.highDiv a ms
            (ENNReal.ofReal (da + g.hyGamma ℓ * da / 32)) (n ℓ)))
    (X : α → ℕ → ℝ) (hX : ∀ c k, X c k ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hXY : ∀ n, Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω))
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.HY.next w₀ β ωs g.hyTheta g.hyGamma g n
      (Learning.history O A Y n ω))
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → Ω → Unit) (A' : ℕ → Ω → α) (Y' : ℕ → Ω → ℝ) (ω' : Ω),
      (∀ n, Y' n ω' ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n, A' n ω' = Incognita.BatchedBandits.HY.next w₀' β ωs' g.hyTheta g.hyGamma g n
        (Learning.history O' A' Y' n ω')) →
      ∀ L : ℕ, l10 ≤ L →
        Me + Fintype.card α + 2 ≤ ((Finset.Ico 2 L).filter fun i ↦
          (((1 - δ) * Real.log (g.t L) : ℝ) : EReal) ≤
            ⨅ c, ((((Learning.pullCount A' c (g.t i) ω' : ENNReal) *
                Incognita.BatchedBandits.HY.imedKinf w₀'
                  (Learning.history O' A' Y' (g.t (i - 1)) ω') (g.t (i - 1)) c /
                ENNReal.ofReal (g.ratio (i - 1) ^ 2) : ENNReal) : EReal) +
              ((Real.log (Learning.pullCount A' c (g.t i) ω') : ℝ) : EReal))).card)
    -- the rank `ℓ₄(ε)`: `l4 - 1 ≥ ℓ₀(ε)`
    {l4 : ℕ}
    (hl4₀ : max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t (l4 - 1)) ∧
      (∀ j' : ℕ, l4 - 1 ≤ j' → (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε) ∧
      lW ≤ l4 - 1 ∧ l10 ≤ l4 - 1)
    -- and (a)–(f) at every `ℓ' ≥ l4`
    (hl4 : ∀ ℓ' : ℕ, l4 ≤ ℓ' →
      -- (a)
      (∀ j : ℕ, ℓ' ≤ j → j ≤ ℓ' + 1 →
        (g.netSize β (j - 1) : ℝ) / 2 ≤ (g.t j : ℝ) ^ (1 - δ) ∧
        (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) ≤ (g.netSize β (j - 1) : ℝ) / 2 ∧
        2 * w₀ ≤ ε * g.netSize β (j - 1) ∧
        (Fintype.card α : ℝ) * g.netSize β (j - 1) ≤ g.t (j - 1)) ∧
      -- (b)
      yb * Real.log (g.t ℓ') ≤ (g.netSize β ℓ' : ℝ) / 2 * (ε ^ 2 / 8) ∧
      -- (c)
      Real.exp 1 ≤ (n ℓ' : ℝ) ∧
      16 * yb / (g.hyGamma ℓ' * ε ^ 2) ≤ (n ℓ' : ℝ) / Real.log (n ℓ') ∧
      -- (d)
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ g.hyGamma ℓ' * da / 32 * n ℓ' ∧
      2 * w₀ / g.netSize β ℓ' ≤ g.hyGamma ℓ' * da * (1 - ms) / 64 ∧
      2 * (g.hyGamma ℓ' * da * (1 - ms) / 64) ≤ min ε (min ms (1 - ms)) ∧
      -- (e)
      16 ≤ Real.log (g.t ℓ') ∧ Real.log (g.t ℓ') / 4 ≤ Real.log (g.t (ℓ' - 2)) ∧
      -- (f)
      AntitoneOn (fun y : ℝ ↦ (2 * Fintype.card α / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η₀) / (2 * ε ^ 2) * y) ^ 4)) * Real.exp (-((1 + η₀) * y)))
        (Set.Ici (Real.log (g.t ℓ')))) :
    ∀ L : ℕ, l4 + 1 ≤ L →
      (Learning.pullCount A a (g.t L) ω : ℝ) ≤
        -- the main term
        Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) + g.t l4 + Fintype.card α +
        -- whole batches
        ∑ j ∈ Finset.Icc (l4 + 1) L,
          (Set.indicator (Incognita.BatchedBandits.EvA.accurate ν ε
              (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))))ᶜ
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
            Set.indicator (Incognita.BatchedBandits.EvC.optExplored as (ms - Δ + ε)
              ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
            Set.indicator (Incognita.BatchedBandits.EvC.exploredClimbs a ms ε
              ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))
                (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X) +
        -- class `𝒪`
        Ce * ∑ m ∈ Finset.Icc 1 (g.t L),
          (if LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
              ((m : ENNReal)⁻¹ • ∑ i ∈ Finset.range m, MeasureTheory.Measure.dirac (X a i))
              (ms - 2 * ε) ≤ ENNReal.ofReal Dp then (m : ℝ) else 0) +
        -- nets of an ambiguous `a`
        ∑ ℓ ∈ (Finset.Ico l4 L).filter (fun ℓ ↦ 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)),
          (Eamb ℓ).indicator (fun _ ↦ (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) X := by
  classical
  intro L hL
  have h4 := hl4₀
  obtain ⟨hj0', hjy', hlW4, hl104⟩ := h4
  have hl43 : 3 ≤ l4 := by omega
  -- the constants (Lemma `lem:constC`(b)–(d))
  obtain ⟨-, ⟨hb1, hb2, -, hb4⟩, ⟨-, h2ε, -, -, -, hmsε1, -⟩, ⟨hda1, hda2, -, -, -, hδ1, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hC1 hε hεε₀
  have hda0 : 0 < da := lt_of_lt_of_le hda2 hda1
  have hms1 : ms < 1 := by linarith
  have hDp0 : 0 < Dp := by rw [hDp]; linarith
  have hcs0 : 0 < cs := by rw [hcs]; exact div_pos (by linarith) (by linarith)
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hy : ∀ j, g.ratio j ^ 2 ≤ yb := fun j ↦ hyb ▸ le_ciSup ((hg.pow 2).bddAbove_range) j
  have hyb1 : 1 ≤ yb := (one_le_pow₀ (g.one_le_ratio 0)).trans (hy 0)
  have hκ0 : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
  have hlog0 : ∀ j, 0 ≤ Real.log (g.t j) := fun j ↦ Real.log_natCast_nonneg _
  have hCe0 : 0 ≤ Ce := by
    rw [hCe]
    exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity)
      (mul_nonneg (by linarith) (by positivity)))
  have hB0 : ∀ j, 0 ≤ (g.t j : ℝ) - g.t (j - 1) := fun j ↦
    sub_nonneg.mpr (by exact_mod_cast g.strictMono.monotone (Nat.sub_le j 1))
  -- the ranks at every batch `j ≥ l4`
  have hj0 : ∀ j, l4 - 1 ≤ j → max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j) :=
    fun j hj ↦ hj0'.trans (g.logEnd_monotone hj)
  have hjy : ∀ j, l4 - 1 ≤ j → ∀ j' : ℕ, j ≤ j' →
      (1 + ωs (j' - 1)) * g.ratio (j' - 1) ^ 2 ≤ 1 + ε :=
    fun j hj j' hj' ↦ hjy' j' (hj.trans hj')
  -- the threshold `h_(j-1)` of the test before batch `j`, as in `pulls_xone`
  obtain ⟨thr, hthr⟩ : ∃ f : ℕ → ℝ, ∀ j, f j = (1 - g.hyGamma (j - 1)) * g.ratio (j - 2) ^ 2 *
      (if j - 1 = 1 then g.logEnd 1 else HY.threshold w₀ (g.logEnd (j - 1)) (g.ratio (j - 2) ^ 2)
        (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.t (j - 2)) (g.netSize β (j - 1))
        (g.netSize β (j - 2))) := ⟨_, fun _ ↦ rfl⟩
  -- Lemmas `lem:fewC`, `lem:pullsC` and `lem:logcountC` at a batch `j ≥ l4`
  have hfew := fun j (hj : l4 ≤ j) ↦ few_observations_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti
    hωs_lim ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun
    (hj0 j (by omega)) (hjy j (by omega)) hlW hW (by omega) hl10 (by omega)
  have hlc := fun j (hj : l4 ≤ j) ↦ log_count_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti hωs_lim
    ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hε hεε₀ hMe X hX O A Y ω hXY hrun
    (hj0 j (by omega)) (hjy j (by omega)) hlW hW (by omega) hl10 (by omega)
  have hpl := fun j (hj : l4 + 1 ≤ j) ↦ pulls_xone (j := j) hK g hg hw₀ hβ hωs hωs_anti hωs_lim
    ν hν has ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hyb hε hεε₀ hDp hMe X hX O A Y ω hXY hrun
    (hj0 j (by omega)) (hjy j (by omega)) hlW hW (by omega) hl10 (by omega)
    ((hl4 (j - 1) (by omega)).1 j (by omega) (by omega)).1
    ((hl4 (j - 1) (by omega)).1 j (by omega) (by omega)).2.1
    ((hl4 (j - 1) (by omega)).1 j (by omega) (by omega)).2.2.1
    ((hl4 (j - 1) (by omega)).1 j (by omega) (by omega)).2.2.2 (thr j) (hthr j)
  -- the classes of a batch
  obtain ⟨bad, hbad⟩ : ∃ P : ℕ → Prop, ∀ j, P j ↔
      (X ∉ EvA.accurate ν ε (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) ∨
        X ∈ EvC.optExplored as (ms - Δ + ε) ((1 - 4 * δ) * Real.log (g.t j))
          ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ∨
        X ∈ EvC.exploredClimbs a ms ε ((1 - 4 * δ) * Real.log (g.t j))
          ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P : ℕ → Prop, ∀ j, P j ↔ (¬ g.imedEnd g.hyTheta (j - 1) < g.t j ∨
      (0 < HY.testKinf w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1)) (g.netSize β (j - 1)) a ∧
        ENNReal.ofReal (thr j) ≤ (pullCount A a (g.t (j - 1)) ω : ℝ≥0∞) *
          HY.testKinf w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
            (g.netSize β (j - 1)) a)) := ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ P : ℕ → Prop, ∀ m, P m ↔ LMLExplore.Bandits.dInf unitLaws
      ((m : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range m, Measure.dirac (X a i)) (ms - 2 * ε) ≤
        ENNReal.ofReal Dp := ⟨_, fun _ ↦ Iff.rfl⟩
  -- outside the bad events: the leader is high and the mean of `a` is low (Lemma `lem:fewC`)
  have hgood : ∀ j, l4 + 1 ≤ j → ¬ bad j →
      X ∈ EvA.accurate ν ε (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) ∧
      X ∉ EvC.optExplored as (ms - Δ + ε) ((1 - 4 * δ) * Real.log (g.t j))
        ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)) ∧
      ms - 2 * ε ≤ HY.pseudoMean w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1))
        (HY.leader w₀ (history O A Y (g.t (j - 1)) ω) (g.t (j - 1))) ∧
      (∑ k ∈ Finset.range (pullCount A a (g.t (j - 1)) ω), X a k) /
        pullCount A a (g.t (j - 1)) ω < ms - 3 * ε := by
    intro j hj hnb
    rw [hbad] at hnb
    push Not at hnb
    obtain ⟨hD, hV, hVa⟩ := hnb
    exact ⟨hD, hV, not_lt.mp fun h ↦ hV ((hfew j (by omega) hD).1 h),
      not_le.mp fun h ↦ hVa ((hfew j (by omega) hD).2 h)⟩
  -- the bound of the good class
  set M : ℝ := Fintype.card α + Real.log (g.t L) / da + C1 * ε * Real.log (g.t L) with hM
  have hM0 : 0 ≤ M := by
    have := hlog0 L
    positivity
  have hG : ∀ j, l4 < j → j ≤ L →
      (¬ bad j ∧ P1 j ∧ ENNReal.ofReal Dp < LMLExplore.Bandits.dInf unitLaws
        (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range
          (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε)) →
      pullCount A a (g.t (j - 1)) ω < pullCount A a (g.t j) ω →
      (pullCount A a (g.t j) ω : ℝ) ≤ M := by
    rintro j hj hjL ⟨hnb, hp1, hlt⟩ hpull
    obtain ⟨hD, hV, hlead, -⟩ := hgood j hj hnb
    have hb := (hpl j hj hD hV hlead (Or.inl hlt)).2.1 ((hP1 j).mp hp1) hpull
    set D := LMLExplore.Bandits.dInf unitLaws (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ •
      ∑ k ∈ Finset.range (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε)
    have hLL := hlog0 L
    by_cases htop : D = ⊤
    · rw [htop, ENNReal.toReal_top, div_zero, add_zero] at hb
      linarith only [hb, div_nonneg hLL hda0.le, mul_nonneg (mul_nonneg hC10 hε.le) hLL]
    have hDr : Dp < D.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hDp0.le htop).mp hlt
    have hω0 := (hωs (j - 1) (by omega)).1
    have hM' := le_add_div_add_mul_of_le_add_div hb hDp0 hDr.le
      (mul_nonneg (by linarith only [hω0]) (sq_nonneg _)) (hjy j (by omega) j le_rfl) (hlog0 j)
      (show Real.log (g.t j) ≤ Real.log (g.t L) from g.logEnd_monotone hjL) (by rw [hDp]; exact hb4)
    rw [hM]
    linarith only [hM']
  -- the bound of the other class
  have hO : ∀ j, l4 < j → j ≤ L →
      (¬ bad j ∧ P1 j ∧ LMLExplore.Bandits.dInf unitLaws
        (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range
          (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε) ≤
            ENNReal.ofReal Dp) →
      pullCount A a (g.t (j - 1)) ω < pullCount A a (g.t j) ω →
      (pullCount A a (g.t j) ω : ℝ) ≤ Ce * pullCount A a (g.t (j - 1)) ω ∧
        Q (pullCount A a (g.t (j - 1)) ω) := by
    rintro j hj hjL ⟨hnb, hp1, hle⟩ hpull
    refine ⟨?_, (hQ _).mpr hle⟩
    obtain ⟨hD, hV, hlead, hmean⟩ := hgood j hj hnb
    obtain ⟨⟨-, -, -, -, hD8, -⟩, hii, -⟩ := hpl j hj hD hV hlead (Or.inr ⟨hle, hmean⟩)
    have hb := hii ((hP1 j).mp hp1) hpull
    set D := LMLExplore.Bandits.dInf unitLaws (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ •
      ∑ k ∈ Finset.range (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε)
    have htop : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hD8r : ε ^ 2 / 8 ≤ D.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hD8
    have hε8 : 0 < ε ^ 2 / 8 := by positivity
    have hω1 := hωs (j - 1) (by omega)
    have hωy : (1 + ωs (j - 1)) * g.ratio (j - 1) ^ 2 ≤ 2 * yb :=
      mul_le_mul (by linarith only [hω1.2]) (hy _) (sq_nonneg _) (by norm_num)
    have h1 : (1 + ωs (j - 1)) * g.ratio (j - 1) ^ 2 * Real.log (g.t j) / D.toReal ≤
        16 * yb * Real.log (g.t j) / ε ^ 2 := by
      calc _ ≤ 2 * yb * Real.log (g.t j) / (ε ^ 2 / 8) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hωy (hlog0 j)) hε8 hD8r
        _ = 16 * yb * Real.log (g.t j) / ε ^ 2 := by rw [div_div_eq_mul_div]; ring
    have hN1 : (1 : ℝ) ≤ pullCount A a (g.t (j - 1)) ω := by
      exact_mod_cast one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun
        (by omega) a
    have hb' : (pullCount A a (g.t j) ω : ℝ) ≤
        Fintype.card α + 16 * yb * Real.log (g.t j) / ε ^ 2 := by linarith only [hb, h1]
    have hO' := le_mul_of_le_add_div_sq hb' (Nat.cast_nonneg _)
      (by linarith only [hyb1]) hε hN1 (by linarith only [hδ1]) hκ0 (hlc j (by omega) hD a)
    rw [hCe]
    exact hO'
  -- the bound of an ambiguous `a` (Lemma `lem:pullsC`(iii))
  have hA : ∀ j, l4 < j → j ≤ L → (¬ bad j ∧ ¬ P1 j) →
      (pullCount A a (g.t j) ω : ℝ) - pullCount A a (g.t (j - 1)) ω ≤
        (g.netSize β j : ℝ) + Fintype.card α + 16 * yb * Real.log (g.t (j - 1)) / ε ^ 2 := by
    rintro j hj hjL ⟨hnb, hp1⟩
    obtain ⟨hD, hV, hlead, hmean⟩ := hgood j hj hnb
    rw [hP1, not_or, not_not] at hp1
    exact (hpl j hj hD hV hlead ((lt_or_ge _ _).imp_right fun h ↦ ⟨h, hmean⟩)).2.2 hp1.1 hp1.2
  -- an ambiguous `a` in batch `ℓ + 1 > l4` puts the outcome in `E^amb_ℓ(ε)` (Lemma `lem:amb`)
  have hamb : ∀ ℓ, l4 ≤ ℓ → ¬ P1 (ℓ + 1) → X ∈ Eamb ℓ := by
    intro ℓ hℓ hp1
    by_contra hXE
    have hct := consistency_test_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ
      hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ hMe n hn Eamb hEamb X hX O A Y ω hXY hrun
      hlW hW hl10 hl4₀ hl4 hℓ (thr (ℓ + 1)) (by rw [hthr]; rfl) hXE
    exact hp1 ((hP1 (ℓ + 1)).mpr (Or.inr hct.2.2.2))
  -- the abstract decomposition (`le_add_sum_of_classes`)
  have hmain := le_add_sum_of_classes (N := fun j ↦ pullCount A a (g.t j) ω)
    (fun i j hij ↦ pullCount_mono a (g.strictMono.monotone hij) ω) (j₀ := l4) (L := L)
    (by omega) (by omega) bad
    (fun j ↦ ¬ bad j ∧ P1 j ∧ ENNReal.ofReal Dp < LMLExplore.Bandits.dInf unitLaws
        (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range
          (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε))
    (fun j ↦ ¬ bad j ∧ P1 j ∧ LMLExplore.Bandits.dInf unitLaws
        (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range
          (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε) ≤
            ENNReal.ofReal Dp)
    (fun j ↦ ¬ bad j ∧ ¬ P1 j) Q (B := fun j ↦ (g.t j : ℝ) - g.t (j - 1))
    (c := fun j ↦ (g.netSize β j : ℝ) + Fintype.card α + 16 * yb * Real.log (g.t (j - 1)) / ε ^ 2)
    (M := M) (C := Ce)
    hB0 (fun j ↦ by positivity) hM0 hCe0
    (fun j _ _ ↦ by
      by_cases hb : bad j
      · exact Or.inl hb
      by_cases hp : P1 j
      · rcases lt_or_ge (ENNReal.ofReal Dp) (LMLExplore.Bandits.dInf unitLaws
          (((pullCount A a (g.t (j - 1)) ω : ℝ≥0∞))⁻¹ • ∑ k ∈ Finset.range
            (pullCount A a (g.t (j - 1)) ω), Measure.dirac (X a k)) (ms - 2 * ε)) with h | h
        · exact Or.inr (Or.inl ⟨hb, hp, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hb, hp, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hb, hp⟩)))
    (fun j hj hjL _ ↦ by
      have h := pullCount_le_add_sub (A := A) (ω := ω) a (g.strictMono.monotone (Nat.sub_le j 1))
      have hle : g.t (j - 1) ≤ g.t j := g.strictMono.monotone (Nat.sub_le j 1)
      rw [show ((g.t j : ℝ) - g.t (j - 1)) = ((g.t j - g.t (j - 1) : ℕ) : ℝ) by
        rw [Nat.cast_sub hle]]
      have : (pullCount A a (g.t j) ω : ℝ) ≤ pullCount A a (g.t (j - 1)) ω +
          ((g.t j - g.t (j - 1) : ℕ) : ℝ) := by exact_mod_cast h
      linarith)
    hG hO hA
  -- the terms of the abstract bound
  have hN0 : (pullCount A a (g.t l4) ω : ℝ) ≤ g.t l4 := by exact_mod_cast pullCount_le a _ ω
  have hIoc : Finset.Ioc l4 L = Finset.Icc (l4 + 1) L := by
    ext; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  have hbadsum : ∑ j ∈ Finset.Ioc l4 L, (if bad j then (g.t j : ℝ) - g.t (j - 1) else 0) ≤
      ∑ j ∈ Finset.Icc (l4 + 1) L,
        (Set.indicator (EvA.accurate ν ε (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))))ᶜ
            (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
          Set.indicator (EvC.optExplored as (ms - Δ + ε) ((1 - 4 * δ) * Real.log (g.t j))
            ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))) (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X +
          Set.indicator (EvC.exploredClimbs a ms ε ((1 - 4 * δ) * Real.log (g.t j))
            ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2)))
              (fun _ ↦ (g.t j : ℝ) - g.t (j - 1)) X) := by
    rw [hIoc]
    exact sum_ite_le_sum_indicator_three _ bad _ _ _ (fun j ↦ (g.t j : ℝ) - g.t (j - 1)) X hB0
      (fun j hb ↦ (hbad j).mp hb)
  have hOsum : ∑ j ∈ Finset.Ico 2 (L + 1),
      (if Q (pullCount A a (g.t (j - 1)) ω) ∧
          pullCount A a (g.t (j - 1)) ω < pullCount A a (g.t j) ω
        then (pullCount A a (g.t (j - 1)) ω : ℝ) else 0) ≤
      ∑ m ∈ Finset.Icc 1 (g.t L),
        (if LMLExplore.Bandits.dInf unitLaws
            ((m : ENNReal)⁻¹ • ∑ i ∈ Finset.range m, Measure.dirac (X a i))
            (ms - 2 * ε) ≤ ENNReal.ofReal Dp then (m : ℝ) else 0) := by
    have hIco : Finset.Ico 2 (L + 1) = Finset.Icc 2 L := by
      ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    have h := (distinct_counts g A a ω L).1
      (one_le_pullCount_of_run g w₀ β ωs g.hyTheta g.hyGamma O A Y ω hrun le_rfl a)
      (fun m ↦ (m : ℝ)) (fun m ↦ Nat.cast_nonneg m) Q
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun m _ ↦ ?_))
    simp only [hQ]
  have hAsum : ∑ j ∈ Finset.Ioc l4 L, (if ¬ bad j ∧ ¬ P1 j then
        (g.netSize β j : ℝ) + Fintype.card α + 16 * yb * Real.log (g.t (j - 1)) / ε ^ 2 else 0) ≤
      ∑ ℓ ∈ (Finset.Ico l4 L).filter (fun ℓ ↦ 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)),
        (Eamb ℓ).indicator (fun _ ↦ (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
          16 * yb * Real.log (g.t ℓ) / ε ^ 2) X := by
    refine sum_Ioc_ite_le_sum_filter_indicator _ _ Eamb _
      (fun ℓ ↦ (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α + 16 * yb * Real.log (g.t ℓ) / ε ^ 2) X
      (fun ℓ ↦ by positivity) (fun ℓ ↦ by simp only [Nat.add_sub_cancel]) fun ℓ hℓ h ↦ ?_
    refine ⟨⟨by omega, ?_⟩, hamb ℓ hℓ h.2⟩
    have h2 := h.2
    rw [hP1, not_or, not_not] at h2
    exact h2.1
  have hCO := mul_le_mul_of_nonneg_left hOsum hCe0
  rw [hM] at hmain
  linarith only [hmain, hN0, hbadsum, hCO, hAsum]

end Incognita.P000
