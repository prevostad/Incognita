/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.ControlXOne
public import Incognita.P000.DivergenceTail

/-! # P000, `lem:amb`: the nets paid for an ambiguous arm have a finite total

Proof of the frozen statement `Incognita.Statements.P000.consistency_test_sum_xone`
([INC-P000, Lemma `lem:amb`, "Moreover, `C₄(ε) < ∞`"]) with exactly the frozen type, following
Steps 5–6 of the paper's proof on independent reward stacks:

* Step 5: the eight events of `E^amb_ℓ(ε)`. The events `𝒟_j`, `𝒱⋆_j`, `𝒱^a_j` at `j = ℓ` and
  `j = ℓ + 1` by Lemma `lem:controlC`(a)–(c) (`Incognita.P000.control_xone`), with
  `u³ + u⁴ ≤ 2(1 + u⁴)` (`add_pow_three_pow_four_le`) and (f) of Definition `def:amb`; the event
  `Acc_ℓᶜ` by Lemma `lem:hoeffding`(b) and a union bound over the arms, bounded by `p_A(log t_ℓ)`
  (`Incognita.BatchedBandits.mul_exp_neg_div_one_sub_exp_neg_le`); the event `KC_ℓᶜ` by Lemma
  `lem:KCtail` (`Incognita.P000.divergence_tail_xone`).
* Step 6: `c_ℓ ≤ cost(log t_ℓ)`, and the sums of `f(log t_ℓ) = cost(log t_ℓ)(2π + p_A + p̄_dv)` over
  the activated batches are bounded (Lemma `lem:sparse`, through
  `Incognita.BatchedBandits.Grid.exists_sum_activated_rpow_add_mul_exp_neg_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P000

/-- `P₀ E + C₀ u³ E + C₀ u⁴ E ≤ (P₀ + 2C₀(1 + u⁴)) E` for `C₀, u, E ≥ 0` (the paper's
`u³ + u⁴ ≤ 2(1 + u⁴)` in Step 5 of the proof of Lemma `lem:amb`). -/
lemma add_pow_three_pow_four_le {P₀ C₀ u E : ℝ} (hC₀ : 0 ≤ C₀) (hu : 0 ≤ u) (hE : 0 ≤ E) :
    P₀ * E + C₀ * u ^ 3 * E + C₀ * u ^ 4 * E ≤ (P₀ + 2 * C₀ * (1 + u ^ 4)) * E := by
  have h3 : u ^ 3 ≤ 1 + u ^ 4 := by
    rcases le_total u 1 with h | h
    · have : u ^ 3 ≤ 1 := pow_le_one₀ hu h
      linarith [pow_nonneg hu 4]
    · have : u ^ 3 ≤ u ^ 4 := pow_le_pow_right₀ h (by norm_num)
      linarith
  have : C₀ * u ^ 3 + C₀ * u ^ 4 ≤ 2 * C₀ * (1 + u ^ 4) := by nlinarith
  nlinarith

/-- [INC-P000, Lemma `lem:amb`, "Moreover"] In the setting of the appendix "Upper bound when
`x = 1`", on independent reward stacks with `X_(c,k) ∼ ν_c`, for `ε ∈ (0, ε₀]`:
`C₄(ε) = ∑_(ℓ ∈ Act, ℓ ≥ ℓ₄(ε)) c_ℓ P(E^amb_ℓ(ε)) < ∞`.

Proof (the paper's Steps 5–6): for `ℓ ≥ ℓ₄(ε)` and `y = log t_ℓ ≥ 16`,
`c_ℓ P(E^amb_ℓ(ε)) ≤ f(y) = cost(y)(2π(y) + p_A(y) + p̄_dv(y))`, with
`cost(y) = y^β + 1 + K + 16 ȳ y/ε²`: Lemma `lem:controlC`(a)–(c) at `j = ℓ` and `j = ℓ + 1` with
(f) of Definition `def:amb`, Lemma `lem:hoeffding`(b) at `U_(ℓ-1)/2` with `U_(ℓ-1) ≥ (y/4)^β`
((e)), and Lemma `lem:KCtail`; the sums of `f(log t_ℓ)` over the activated batches with
`t_ℓ ≥ e^e` are bounded (Lemma `lem:sparse`). -/
@[nolint unusedArguments]
theorem consistency_test_sum_xone {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α]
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
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : α → ℕ → Ω → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P)
    (hlaw : ∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P)
    -- the rank `ℓ_W`
    {lW : ℕ} (hlW : 2 ≤ lW)
    (hW : ∀ j' : ℕ, lW ≤ j' → Real.exp (Real.exp 1) ≤ (g.t (j' - 1) : ℝ) ∧
      (g.netSize β j' : ℝ) + Fintype.card α ≤ g.t (j' - 1) ∧
      (Fintype.card α : ℝ) * g.t (j' - 1) ≤
        (g.t (j' - 1) : ℝ) ^ (1 + g.hyTheta (j' - 1)) - g.t (j' - 1) - 1)
    -- the rank `ℓ_(1,0)(ε)`, for the runs of HY on the space of trajectories
    {l10 : ℕ}
    (hl10 : ∀ (w₀' : ℝ) (ωs' : ℕ → ℝ), 0 ≤ w₀' → (∀ ℓ, 1 ≤ ℓ → ωs' ℓ ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs' ℓ' ≤ ωs' ℓ) → Filter.Tendsto ωs' Filter.atTop (nhds 0) →
      ∀ (O' : ℕ → (ℕ → Unit × α × ℝ) → Unit) (A' : ℕ → (ℕ → Unit × α × ℝ) → α)
        (Y' : ℕ → (ℕ → Unit × α × ℝ) → ℝ) (ω' : ℕ → Unit × α × ℝ),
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
    ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧ l4 ≤ ℓ},
        ENNReal.ofReal ((g.netSize β ((ℓ : ℕ) + 1) : ℝ) + Fintype.card α +
            16 * yb * Real.log (g.t ℓ) / ε ^ 2) *
          P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ} < ⊤ := by
  -- the constants (Lemma `lem:constC`)
  obtain ⟨-, -, ⟨-, h2ε, -, -, -, hmsε, -, hκ₁, -, -, -, -⟩, ⟨hda1, hda2, -, hη₀0, hδ0, hδ12, -⟩⟩ :=
    constants_xone hK g hg hw₀ ν hν ha hms hΔ hda hθ hcθ hεθ hcs hε₀ hη₀ hδ rfl hε hεε₀
  have hms0 : 0 ≤ ms := by linarith
  have hms1 : ms < 1 := by linarith
  have hda0 : 0 < da := lt_of_lt_of_le hda2 hda1
  have hκ₀ : 0 ≤ Real.log (1 / (1 - (ms + ε₀))) := hκ₁.trans'
    (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  have hyb0 : 0 ≤ yb := by rw [hyb]; exact Real.iSup_nonneg fun ℓ ↦ sq_nonneg _
  have hq2 : 0 < 1 - Real.exp (-(2 * ε ^ 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (show -(2 * ε ^ 2) < 0 by nlinarith)]
  have hβ0 : 0 ≤ β := by linarith
  -- the constants of `f`: `π`, `p_A`, `p̄_dv`
  set P₀ := 2 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * ε ^ 2))) with hP₀
  set P₂ := (1 + η₀) / (2 * ε ^ 2) with hP₂
  set cζ := da * (1 - ms) / 64 with hcζ
  set adv := min (da / 128) 1 with hadv
  set Adv := 1 / 4 + (Real.log (1 / (1 - ms)) + Real.log (2 / adv)) / Real.log 16 with hAdv
  set cdv := da ^ 2 / (2048 * Adv ^ 2) with hcdv
  set Cdv := 3 + 512 / (da * adv * (1 - ms)) with hCdv
  set cu := (1 - δ) / (Real.log (1 / (1 - (ms + ε))) + 1) with hcu
  have hK0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hP₀0 : 0 ≤ P₀ := by rw [hP₀]; positivity
  have hcζ0 : 0 < cζ := by rw [hcζ]; exact div_pos (mul_pos hda0 (by linarith)) (by norm_num)
  have hadv0 : 0 < adv := lt_min (by positivity) one_pos
  have hAdv0 : 0 < Adv := by
    have : 0 ≤ Real.log (1 / (1 - ms)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    have : 0 ≤ Real.log (2 / adv) :=
      Real.log_nonneg (by rw [le_div_iff₀ hadv0]; linarith [min_le_right (da / 128) 1])
    have : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  have hcdv0 : 0 < cdv := by positivity
  have hCdv0 : 0 < Cdv := by
    have : 0 < 1 - ms := by linarith
    positivity
  have hcu0 : 0 < cu := by
    have : 0 ≤ Real.log (1 / (1 - (ms + ε))) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    exact div_pos (by linarith) (by linarith)
  set π : ℝ → ℝ := fun y ↦ (P₀ + 2 * C0 * (1 + (P₂ * y) ^ 4)) * Real.exp (-((1 + η₀) * y))
    with hπ
  set f : ℝ → ℝ := fun y ↦ if 16 ≤ y then
      (y ^ β + (1 + (Fintype.card α : ℝ)) + 16 * yb / ε ^ 2 * y) *
      (2 * ((P₀ + 2 * C0 * (1 + (P₂ * y) ^ 4)) * Real.exp (-((1 + η₀) * y))) +
        2 * (Fintype.card α : ℝ) * (1 + Real.sqrt y / (2 * cζ ^ 2)) *
          Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * y ^ (β - 1 / 2))) +
        Cdv * (1 + 1 / cdv) * y * Real.log y ^ 2 *
          Real.exp (-(cdv * cu * Real.sqrt y / Real.log y ^ 2))) else 0 with hf
  obtain ⟨B, hB⟩ := g.exists_sum_activated_rpow_add_mul_exp_neg_le (by linarith : (1 : ℝ) / 2 < β)
    (by positivity : (0 : ℝ) ≤ 1 + (Fintype.card α : ℝ)) (by positivity : 0 ≤ 16 * yb / ε ^ 2) hP₀0
    (by positivity : 0 ≤ 2 * C0) (by linarith : 0 < 1 + η₀) hK0 hcζ0
    (by positivity : 0 ≤ Cdv * (1 + 1 / cdv)) (by positivity : 0 < cdv * cu) (f := f)
    fun y ↦ by rw [hf]
  -- the ranks: `t_j ≥ t_(ℓ₄-1)` and the conditions of `ℓ₀(ε)` at every `j ≥ ℓ₄ - 1`
  obtain ⟨hl4a, hl4y, hlWl4, hl10l4⟩ := hl4₀
  have hlog0 : 0 < Real.log (g.t (l4 - 1)) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 / δ ^ 2)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hl4a))
  have hj₀ : ∀ j, l4 - 1 ≤ j → max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
      (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t j) :=
    fun j hj ↦ hl4a.trans (g.logEnd_monotone hj)
  -- Step 5, the events `𝒟_j`, `𝒱⋆_j`, `𝒱^a_j`: their probabilities sum to at most `π(log t_j)`
  have hπj : ∀ j, l4 - 1 ≤ j →
      P {ω | (fun c k ↦ X c k ω) ∈ (EvA.accurate ν ε
          (2 * ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))))ᶜ} +
        P {ω | (fun c k ↦ X c k ω) ∈ EvC.optExplored as (ms - Δ + ε)
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} +
        P {ω | (fun c k ↦ X c k ω) ∈ EvC.exploredClimbs a ms ε
          ((1 - 4 * δ) * Real.log (g.t j)) ((1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2))} ≤
      ENNReal.ofReal (π (Real.log (g.t j))) := fun j hj ↦ by
    obtain ⟨h1, h2, h3, -⟩ := control_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ
      hda hθ hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ rfl rfl rfl rfl hMe P X hindep hlaw (hj₀ j hj)
      (fun j' hj' ↦ hl4y j' (hj.trans hj')) hlW hW (hlWl4.trans hj) hl10 (hl10l4.trans hj)
    have hlogj : 0 < Real.log (g.t j) := hlog0.trans_le (g.logEnd_monotone hj)
    have ht0 : 0 < (g.t j : ℝ) := by
      rcases (Nat.cast_nonneg (α := ℝ) (g.t j)).lt_or_eq with h | h
      · exact h
      · rw [← h, Real.log_zero] at hlogj; exact absurd hlogj (lt_irrefl 0)
    have hrpow : (g.t j : ℝ) ^ (-(1 + η₀)) = Real.exp (-((1 + η₀) * Real.log (g.t j))) := by
      rw [Real.rpow_def_of_pos ht0]
      ring_nf
    have hu : (1 + η₀) * Real.log (g.t j) / (2 * ε ^ 2) = P₂ * Real.log (g.t j) := by
      rw [hP₂]; ring
    have hu0 : 0 ≤ P₂ * Real.log (g.t j) := by
      rw [← hu]
      exact div_nonneg (mul_nonneg (by linarith) hlogj.le) (by positivity)
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    rw [hrpow, hu]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans
      (add_pow_three_pow_four_le hC00 hu0 (Real.exp_pos _).le))
    rw [hP₀]
  have hf0 : ∀ y, 0 ≤ f y := fun y ↦ by
    rw [hf]
    beta_reduce
    split_ifs with h
    · have hy0 : 0 ≤ y := by linarith
      have := Real.rpow_nonneg hy0 β
      have : 0 ≤ Real.log y ^ 2 := sq_nonneg _
      have : 0 ≤ P₀ + 2 * C0 * (1 + (P₂ * y) ^ 4) := by positivity
      positivity
    · exact le_rfl
  -- Step 5, the event `Acc_ℓᶜ`: Lemma `lem:hoeffding`(b) and a union bound, at most `p_A(log t_ℓ)`
  have hAcc : ∀ ℓ, l4 ≤ ℓ →
      P {ω | (fun c k ↦ X c k ω) ∈ (EvA.accurate ν (g.hyGamma ℓ * da * (1 - ms) / 64)
          (g.netSize β (ℓ - 1)))ᶜ} ≤
        ENNReal.ofReal (2 * (Fintype.card α : ℝ) *
          (1 + Real.sqrt (Real.log (g.t ℓ)) / (2 * cζ ^ 2)) *
          Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * Real.log (g.t ℓ) ^ (β - 1 / 2)))) := fun ℓ hℓ ↦ by
    obtain ⟨-, -, -, -, -, -, -, h16, h4, -⟩ := hl4 ℓ hℓ
    have hy0 : 0 < Real.log (g.t ℓ) := by linarith
    set ζ := g.hyGamma ℓ * da * (1 - ms) / 64 with hζdef
    have hζ : ζ = cζ * Real.log (g.t ℓ) ^ (-(1 / 4 : ℝ)) := by
      rw [hζdef, hyGamma_eq_of_sixteen_le g h16, hcζ]
      ring
    have hζ0 : 0 < ζ := by rw [hζ]; exact mul_pos hcζ0 (Real.rpow_pos_of_pos hy0 _)
    set U := g.netSize β (ℓ - 1) with hUdef
    have hU : (Real.log (g.t ℓ) / 4) ^ β ≤ (U : ℝ) := by
      have hℓ3 : ℓ - 2 + 1 = ℓ - 1 := by omega
      rw [hUdef, ← hℓ3, Grid.netSize_succ g β (by omega)]
      refine (Real.rpow_le_rpow (by linarith) ?_ hβ0).trans (Nat.le_ceil _)
      exact h4
    have hU0 : (0 : ℝ) < U / 2 := by
      have : (1 : ℝ) ≤ U := by exact_mod_cast g.one_le_netSize β (ℓ - 1)
      linarith
    set F : α → Set Ω := fun c ↦ {ω | ∃ n : ℕ, (U : ℝ) / 2 ≤ n ∧
      ζ < |(∑ i ∈ Finset.range n, X c i ω) / n - ∫ x, x ∂(ν c)|} with hF
    refine (measure_mono (t := ⋃ c, F c) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, EvA.accurate] at hω
      push Not at hω
      obtain ⟨c, n, -, hUn, hlt⟩ := hω
      exact Set.mem_iUnion.mpr ⟨c, n, by linarith, hlt⟩
    have hb0 : 0 ≤ 2 * Real.exp (-(2 * ζ ^ 2 * (U / 2))) / (1 - Real.exp (-(2 * ζ ^ 2))) :=
      div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
        have := sq_nonneg ζ; linarith)))
    refine (sum_le_ofReal_mul_of_le (s := Finset.univ) (N := Fintype.card α) hb0
      (by rw [Finset.card_univ]) fun c _ ↦
        (hoeffding (hν.1 c) (iIndepFun_stack hindep c) (hlaw c)).2 ζ (U / 2) hζ0 hU0).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_exp_neg_div_one_sub_exp_neg_le hK0 hcζ0 hy0 hζ hU)
  -- the bound of one term: `c_ℓ P(E^amb_ℓ(ε)) ≤ f(log t_ℓ)`
  have hterm : ∀ ℓ, 1 ≤ ℓ → l4 ≤ ℓ →
      ENNReal.ofReal ((g.netSize β (ℓ + 1) : ℝ) + Fintype.card α +
          16 * yb * Real.log (g.t ℓ) / ε ^ 2) * P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ} ≤
        ENNReal.ofReal (f (g.logEnd ℓ)) := fun ℓ hℓ1 hℓ ↦ by
    have hKC := divergence_tail_xone hK g hg hw₀ hβ hωs hωs_anti hωs_lim ν hν has ha hms hΔ hda hθ
      hcθ hεθ hcs hε₀ hη₀ hδ hC0 hyb hε hεε₀ hMe n hn hadv hAdv hcdv hCdv hcu P X hindep hlaw hlW
      hW hl10 ⟨hl4a, hl4y, hlWl4, hl10l4⟩ hl4 ℓ hℓ
    obtain ⟨-, -, -, -, -, -, -, h16, -, hanti⟩ := hl4 ℓ hℓ
    set y := Real.log (g.t ℓ) with hy
    have hmono : π (Real.log (g.t (ℓ + 1))) ≤ π y :=
      hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (g.logEnd_monotone (Nat.le_succ ℓ)))
        (g.logEnd_monotone (Nat.le_succ ℓ))
    have hπy : 0 ≤ π y := by
      have : 0 ≤ P₀ + 2 * C0 * (1 + (P₂ * y) ^ 4) := by positivity
      exact mul_nonneg this (Real.exp_pos _).le
    set pA := 2 * (Fintype.card α : ℝ) * (1 + Real.sqrt y / (2 * cζ ^ 2)) *
      Real.exp (-(cζ ^ 2 * (4 : ℝ) ^ (-β) * y ^ (β - 1 / 2))) with hpA
    set pK := Cdv * (1 + 1 / cdv) * y * Real.log y ^ 2 *
      Real.exp (-(cdv * cu * Real.sqrt y / Real.log y ^ 2)) with hpK
    have hpA0 : 0 ≤ pA := by positivity
    have hpK0 : 0 ≤ pK := by
      have : 0 ≤ Real.log y ^ 2 := sq_nonneg _
      have : 0 ≤ y := by linarith
      positivity
    -- the eight events
    have hP : P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ} ≤ ENNReal.ofReal (2 * π y + pA + pK) := by
      rw [hEamb ℓ]
      have hunion : ∀ S T : Set (α → ℕ → ℝ), P {ω | (fun c k ↦ X c k ω) ∈ S ∪ T} ≤
          P {ω | (fun c k ↦ X c k ω) ∈ S} + P {ω | (fun c k ↦ X c k ω) ∈ T} := fun S T ↦
        measure_union_le {ω | (fun c k ↦ X c k ω) ∈ S} {ω | (fun c k ↦ X c k ω) ∈ T}
      refine le_trans ?_ ((add_le_add (add_le_add (add_le_add (hπj ℓ (by omega))
        ((hπj (ℓ + 1) (by omega)).trans (ENNReal.ofReal_le_ofReal hmono))) (hAcc ℓ hℓ)) hKC).trans
          (le_of_eq ?_))
      · refine (hunion _ _).trans (add_le_add ?_ le_rfl)
        refine (hunion _ _).trans (add_le_add ?_ le_rfl)
        rw [← add_assoc, ← add_assoc]
        iterate 4 refine (hunion _ _).trans (add_le_add ?_ le_rfl)
        exact hunion _ _
      · rw [← ENNReal.ofReal_add hπy hπy, ← ENNReal.ofReal_add (add_nonneg hπy hπy) hpA0,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hπy hπy) hpA0) hpK0]
        congr 1
        ring
    -- the cost: `c_ℓ ≤ cost(y)`
    have hcost : (g.netSize β (ℓ + 1) : ℝ) + Fintype.card α + 16 * yb * y / ε ^ 2 ≤
        y ^ β + (1 + Fintype.card α) + 16 * yb / ε ^ 2 * y := by
      rw [Grid.netSize_succ g β hℓ1]
      have := (Nat.ceil_lt_add_one (Real.rpow_nonneg (show 0 ≤ g.logEnd ℓ by
        change 0 ≤ y; linarith) β)).le
      change _ ≤ y ^ β + 1 at this
      have e : 16 * yb * y / ε ^ 2 = 16 * yb / ε ^ 2 * y := by ring
      linarith
    have hf' : f (g.logEnd ℓ) = (y ^ β + (1 + Fintype.card α) + 16 * yb / ε ^ 2 * y) *
        (2 * π y + pA + pK) := by
      rw [hf]
      beta_reduce
      split_ifs with h
      · rfl
      · exact absurd h16 h
    rw [hf']
    calc ENNReal.ofReal ((g.netSize β (ℓ + 1) : ℝ) + Fintype.card α + 16 * yb * y / ε ^ 2) *
          P {ω | (fun c k ↦ X c k ω) ∈ Eamb ℓ}
        ≤ ENNReal.ofReal ((g.netSize β (ℓ + 1) : ℝ) + Fintype.card α + 16 * yb * y / ε ^ 2) *
          ENNReal.ofReal (2 * π y + pA + pK) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcost (by positivity))
  -- Step 6: the series over the activated batches is at most `B`
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  refine (Finset.sum_le_sum fun x _ ↦ hterm x.val x.prop.1 x.prop.2.2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf0 _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hB (s.map (Function.Embedding.subtype _)) fun ℓ hℓ ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hℓ
    refine ⟨x.prop.2.1, ?_⟩
    have := (hW ((x : ℕ) + 1) (by have := x.prop.2.2; omega)).1
    rwa [Nat.add_sub_cancel] at this
  rwa [Finset.sum_map] at h

end Incognita.P000
