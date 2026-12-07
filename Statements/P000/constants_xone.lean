/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid
public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:constC`: the constants when `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:constC`(a)–(d)] In the setting of the appendix "Upper bound when
`x = 1`" (`x_ℓ → 1`, `w₀ ≥ 0`), let `ν ∈ 𝒫` and `a` a sub-optimal arm, and take the constants of
[INC-P000, Definition `def:constC`]: a tilt `θ > 0` of Lemma `lem:theta`(i) for `ν_a`
(`Φ_(ν_a)(θ, m⋆) < 1`, `Ψ_(ν_a)(θ, m⋆) < 1 - m⋆`) with its `c_θ`, `ε_θ` of Lemma `lem:theta`(ii);
`ε₀ = min((m⋆ - m₂)/5, ε_θ, d_a/(4c⋆))`,
`η₀ = min(c_θ/(2κ(m⋆ + ε₀)), (m⋆ - m₂ - ε₀)/(2(m₂ + ε₀)))`, `δ = η₀/(6(1 + 2η₀))`,
`C₁ = 2/d_a + 4c⋆/d_a²`, where `d_a = 𝒦_inf(ν_a, m⋆)`, `c⋆ = (2 - m⋆)/(1 - m⋆)`,
`κ(μ) = log (1/(1-μ))`; and, for `ε`, `D'_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`,
`M_ε = max(1, ⌈log((1 + 2η₀)κ(m⋆ + ε)/(2ε²)) / log(1/(1-δ))⌉)` and
`u_ℓ = (1 + η₀) log t_ℓ/(2ε²)`. Let `ε ∈ (0, ε₀]`. Then:
(a) if `log t_ℓ ≥ max(4/δ², (2/δ) log((1+η₀)/(2ε²)), w₀κ(m⋆+ε₀)/δ, 2w₀)`, then
`1 ≤ u_ℓ ≤ t_ℓ^(1-δ)`; `(1-δ) log t_ℓ - log u_ℓ ≥ (1-2δ) log t_ℓ > 0`;
`(1-δ)^(-M_ε) (1-2δ) log t_ℓ/κ(m⋆+ε) ≥ u_ℓ`; `w₀κ(m⋆+ε) ≤ δ log t_ℓ` and `w₀ ≤ ε u_ℓ`;
(b) `D'_ε ≥ d_a - 2c⋆ε ≥ d_a/2 ≥ ε²/8` and `(1+ε)/D'_ε ≤ 1/d_a + C₁ε`;
(c) means: `ε < 1`, `2ε < m⋆`, `m_a + ε < m⋆ - 3ε`, `0 < m₂ + ε < m⋆`, `m⋆ + ε < 1`; levels:
`κ(m₂+ε) ≤ κ(m⋆+ε) ≤ κ(m⋆+ε₀)`; gains: `2η₀(m₂+ε) ≤ m⋆ - m₂ - ε` and, with `q = m⋆ - 3ε`,
`e^(2η₀κ(m⋆+ε)) Φ_(ν_a)(θ, q) ≤ 1`, `e^(2η₀κ(m⋆+ε)) Ψ_(ν_a)(θ, q) ≤ 1 - m⋆ - ε`; exponent:
`(1+2η₀)(1-4δ) ≥ 1+η₀`;
(d) `d_a ≥ (m⋆ - m_a)²/8 > 0`, `ε₀ > 0`, `η₀ > 0`, `0 < δ < 1/12`, `(1-δ)(1-2δ) ≥ 1-3δ`.

Differences of form with the paper:
* Arms, instances, `m⋆` (`ms`), `Δ = m⋆ - m₂` (so `m₂` is `ms - Δ`) and `d_a` (`da`, the `toReal`
  of the primal `dInf unitLaws (ν a) m⋆`) as in `Incognita.Statements.P000.constants_xsup`;
  `𝒦_inf(ν_a, m⋆ - 2ε)` in `D'_ε` is also the `toReal` of the primal `dInf` (finite, as
  `m⋆ - 2ε ∈ [0, 1)`).
* The tilt is a choice ("given by Lemma `lem:theta`"): the statement is made for every `θ`
  satisfying Lemma `lem:theta`(i) for `ν_a` (`hθ`), with `c_θ`, `ε_θ` given by their defining
  equations (`hcθ`, `hεθ`), so it holds whatever the choice. `ε₀`, `η₀`, `δ`, `C₁`, `c⋆` are
  variables with their defining equations; `κ` is written out; `M_ε` is an integer (`ℤ`, with
  `Int.ceil`) and `(1-δ)^(-M_ε)` a `zpow`.
* (a) is stated for every batch end `t_ℓ` of the grid `g`, `log t_ℓ` being `Real.log (g.t ℓ)` and
  `t_ℓ^(1-δ)` a real power. The setting of the appendix is kept as hypotheses: the grid
  `g : Grid (Fintype.card α)` with `x_ℓ → 1`, and the pseudo-count `w₀ ≥ 0` (the other parameters
  of HY do not appear in the lemma). The chains of inequalities are conjunctions. -/
theorem Incognita.Statements.P000.constants_xone {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1)) {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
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
    {cs ε₀ η₀ δ C₁ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs)))
    (hη₀ : η₀ = min (cθ / (2 * Real.log (1 / (1 - (ms + ε₀)))))
      ((ms - (ms - Δ) - ε₀) / (2 * (ms - Δ + ε₀))))
    (hδ : δ = η₀ / (6 * (1 + 2 * η₀))) (hC₁ : C₁ = 2 / da + 4 * cs / da ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεε₀ : ε ≤ ε₀) :
    -- (a)
    (∀ ℓ : ℕ, max (max (4 / δ ^ 2) (2 / δ * Real.log ((1 + η₀) / (2 * ε ^ 2))))
        (max (w₀ * Real.log (1 / (1 - (ms + ε₀))) / δ) (2 * w₀)) ≤ Real.log (g.t ℓ) →
      (1 ≤ (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ∧
        (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ≤ (g.t ℓ : ℝ) ^ (1 - δ)) ∧
      ((1 - 2 * δ) * Real.log (g.t ℓ) ≤
          (1 - δ) * Real.log (g.t ℓ) - Real.log ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2)) ∧
        0 < (1 - 2 * δ) * Real.log (g.t ℓ)) ∧
      (1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2) ≤
        (1 - δ) ^ (-max (1 : ℤ) ⌈Real.log ((1 + 2 * η₀) * Real.log (1 / (1 - (ms + ε))) /
            (2 * ε ^ 2)) / Real.log (1 / (1 - δ))⌉) *
          ((1 - 2 * δ) * Real.log (g.t ℓ)) / Real.log (1 / (1 - (ms + ε))) ∧
      w₀ * Real.log (1 / (1 - (ms + ε))) ≤ δ * Real.log (g.t ℓ) ∧
      w₀ ≤ ε * ((1 + η₀) * Real.log (g.t ℓ) / (2 * ε ^ 2))) ∧
    -- (b)
    (da - 2 * cs * ε ≤
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms - 2 * ε)).toReal -
          ε ∧
      da / 2 ≤ da - 2 * cs * ε ∧ ε ^ 2 / 8 ≤ da / 2 ∧
      (1 + ε) / ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (ms - 2 * ε)).toReal - ε) ≤ 1 / da + C₁ * ε) ∧
    -- (c)
    (ε < 1 ∧ 2 * ε < ms ∧ ∫ y, id y ∂(ν a) + ε < ms - 3 * ε ∧ 0 < ms - Δ + ε ∧
      ms - Δ + ε < ms ∧ ms + ε < 1 ∧
      Real.log (1 / (1 - (ms - Δ + ε))) ≤ Real.log (1 / (1 - (ms + ε))) ∧
      Real.log (1 / (1 - (ms + ε))) ≤ Real.log (1 / (1 - (ms + ε₀))) ∧
      2 * η₀ * (ms - Δ + ε) ≤ ms - (ms - Δ) - ε ∧
      Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 ∧
      Real.exp (2 * η₀ * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, (1 - y) * Real.exp (θ * (y - (ms - 3 * ε))) ∂(ν a) ≤ 1 - ms - ε ∧
      1 + η₀ ≤ (1 + 2 * η₀) * (1 - 4 * δ)) ∧
    -- (d)
    ((ms - ∫ y, id y ∂(ν a)) ^ 2 / 8 ≤ da ∧ 0 < (ms - ∫ y, id y ∂(ν a)) ^ 2 / 8 ∧ 0 < ε₀ ∧
      0 < η₀ ∧ 0 < δ ∧ δ < 1 / 12 ∧ 1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ)) := by
  sorry
