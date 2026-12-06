/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:constA`: the constants when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:constA`] Let `ν ∈ 𝒫`, `a` a sub-optimal arm and `a⋆` an optimal arm, and
take the constants of [INC-P000, Definition `def:constA`]: for every sub-optimal `c`, a tilt
`θ_c > 0` of Lemma `lem:theta`(i) for `ν_c` (`Φ_(ν_c)(θ_c, m⋆) < 1`,
`Ψ_(ν_c)(θ_c, m⋆) < 1 - m⋆`) with its `c_(θ,c)`, `ε_(θ,c)` of Lemma `lem:theta`(ii);
`ε̄ = min(Δ/5, (1 - m⋆)/2, min_c ε_(θ,c))`,
`η_g = min(1, (Δ - ε̄)/(2(m₂ + ε̄)), min_c c_(θ,c)/(2κ(m⋆ + ε̄)))`,
`C_η = (4 + 2κ(m⋆ + ε̄)) e^(2(1+2η_g))`, `c⋆ = (2 - m⋆)/(1 - m⋆)`, and, for `ε`,
`D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε`, `K⁺_ε = 𝒦_inf(ν_a, m⋆ + ε) + 2ε`; `d_a = 𝒦_inf(ν_a, m⋆)` and,
for a margin `ω`, `ε_ω = ω d_a / (16 c⋆)`. Let `ε ∈ (0, ε̄]`. Then:
(a) `m⋆ + ε < 1`; every sub-optimal `c` has `m_c + ε < m⋆ - 3ε`; and `m₂ + ε < m⋆ - 2ε`;
(b) for `n ≥ 1` and `z ∈ ℝ`, `P(n 𝒦_inf(ν̂_(a⋆,n), m₂ + ε) ≥ z) ≤ C_η n² e^(-(1+2η_g) z)`;
(c) for a sub-optimal `c`, integers `1 ≤ n ≤ n'` and `z ∈ ℝ`,
`P(n 𝒦_inf(ν̂_(c,n), m⋆ + ε) ≥ z, m̂_(c,n') ≥ m⋆ - 3ε) ≤ C_η n² e^(-(1+2η_g) z)`;
(d) if moreover `ε ≤ ε_ω` for a margin `ω ∈ (0, 1]`: `D_ε ≥ d_a - 2c⋆ε ≥ (7/8) d_a`,
`1/D_ε ≤ 1/d_a + 3c⋆ε/d_a²`, `K⁺_ε ≤ d_a + 2c⋆ε` and `(1 + ω) D_ε ≥ K⁺_ε`.

Differences of form with the paper:
* Arms and instances as in `Incognita.Statements.P000.hy_tendsto_count`: `α` finite with
  `K = Fintype.card α ≥ 2`, `ν ∈ unitBandits α` (the class `𝒫`), a sub-optimal arm is
  `0 < Bandits.gap ν a`, an optimal one `Bandits.gap ν a⋆ = 0` (`as`); `m⋆` is `ms`, given by
  its defining equation `hms`, and `m_c = ∫ y, id y ∂(ν c)`.
* `Δ = m⋆ - m₂` (Definition `def:model`, `m₂` the largest sub-optimal mean) is the variable `Δ`,
  characterised by `hΔ` as the smallest positive gap (it is attained, and every positive gap is at
  least `Δ`); `m₂` is written `ms - Δ`.
* The paper takes for each sub-optimal `c` the `θ_c`, `c_(θ,c)`, `ε_(θ,c)` "given by
  Lemma `lem:theta`": the tilt is a choice. The statement is made for every family `θ` satisfying
  the conditions of Lemma `lem:theta`(i) at the sub-optimal arms (`hθ`), with `c_(θ,c)` and
  `ε_(θ,c)` given by their defining equations (`hcθ`, `hεθ`, as in
  `Incognita.Statements.P000.exists_good_tilt`), so it holds whatever the choice. The minima over
  the sub-optimal arms are infima over the subtype `{c // 0 < Bandits.gap ν c}` (finite and
  nonempty, as `a` is in it). `ε̄`, `η_g`, `C_η`, `c⋆`, `d_a` are variables with their defining
  equations; `κ(μ) = log (1/(1-μ))` is written out.
* `𝒦_inf(ν_a, μ)` is `LMLExplore.Bandits.dInf unitLaws (ν a) μ` (the primal formula, as in the
  other frozen statements of P000), and `D_ε`, `K⁺_ε`, `d_a` use its `toReal`, faithful since it is
  finite for `μ < 1` (here `μ ∈ {m⋆ - 2ε, m⋆, m⋆ + ε} ⊂ [0, 1)`).
* (b), (c): the stack of an arm (Definition `def:stacks`) is a sequence `Y : ℕ → Ω → ℝ`
  (indexed from `0`) of independent variables of law `ν_a⋆` (resp. `ν_c`) on a probability space
  `(Ω, P)`, as in `Incognita.Statements.P000.single_gain`; `ν̂_n` is
  `(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (Y i ω)`, `m̂_(c,n')` the average of the
  first `n'` values, `𝒦_inf(ν̂_n, r)` the primal `dInf unitLaws ν̂_n r`, the event
  `n 𝒦_inf ≥ z` is `ENNReal.ofReal z ≤ n * 𝒦_inf`, the probabilities are `P {ω | …} : ℝ≥0∞` and
  the bounds `ENNReal.ofReal` of the paper's. The type `Ω` and `P` are parameters of the
  statement, so (b), (c) hold on every probability space.
* (d): "a margin `ω ∈ (0, 1]`" is `ω' ∈ Set.Ioc 0 1` (`ω` names outcomes elsewhere); the chains of
  inequalities are conjunctions, and `D_ε`, `K⁺_ε` are written out. -/
theorem Incognita.Statements.P000.constants_xsup {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) {as : α} (has : Bandits.gap ν as = 0)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : α → ℝ}
    (hθ : ∀ c, 0 < Bandits.gap ν c → 0 < θ c ∧ ∫ y, Real.exp (θ c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θ c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg Cη cs : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb))))))
    (hCη : Cη = (4 + 2 * Real.log (1 / (1 - (ms + εb)))) * Real.exp (2 * (1 + 2 * ηg)))
    (hcs : cs = (2 - ms) / (1 - ms))
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) (hεb_le : ε ≤ εb) :
    -- (a)
    (ms + ε < 1 ∧ (∀ c, 0 < Bandits.gap ν c → ∫ y, id y ∂(ν c) + ε < ms - 3 * ε) ∧
      ms - Δ + ε < ms - 2 * ε) ∧
    -- (b)
    (∀ Y : ℕ → Ω → ℝ, ProbabilityTheory.iIndepFun Y P →
      (∀ i, ProbabilityTheory.HasLaw (Y i) (ν as) P) → ∀ n : ℕ, 1 ≤ n → ∀ z : ℝ,
        P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω))
            (ms - Δ + ε)} ≤
          ENNReal.ofReal (Cη * n ^ 2 * Real.exp (-(1 + 2 * ηg) * z))) ∧
    -- (c)
    (∀ c, 0 < Bandits.gap ν c → ∀ Y : ℕ → Ω → ℝ, ProbabilityTheory.iIndepFun Y P →
      (∀ i, ProbabilityTheory.HasLaw (Y i) (ν c) P) → ∀ n n' : ℕ, 1 ≤ n → n ≤ n' → ∀ z : ℝ,
        P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω))
            (ms + ε) ∧ ms - 3 * ε ≤ (∑ i ∈ Finset.range n', Y i ω) / n'} ≤
          ENNReal.ofReal (Cη * n ^ 2 * Real.exp (-(1 + 2 * ηg) * z))) ∧
    -- (d)
    (∀ ω' ∈ Set.Ioc (0 : ℝ) 1, ε ≤ ω' * da / (16 * cs) →
      da - 2 * cs * ε ≤
          (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms - 2 * ε)).toReal -
            ε ∧
        7 / 8 * da ≤ da - 2 * cs * ε ∧
        1 / ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε) ≤ 1 / da + 3 * cs * ε / da ^ 2 ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
            2 * ε ≤ da + 2 * cs * ε ∧
        (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (ms + ε)).toReal +
            2 * ε ≤ (1 + ω') * ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
              (ms - 2 * ε)).toReal - ε)) := by
  sorry
