/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.KInf

/-! # P000, `lem:ranksA`: the ranks when `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:ranksA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0`; `w₀ ≥ 0`, `β ≥ 2`), with `ν ∈ 𝒫`, `a` a
sub-optimal arm and the constants `ε̄`, `η_g` of [INC-P000, Definition `def:constA`]: the rank
`ℓ_A` exists, and `ℓ₁(ε, ε')` exists; for `k ≥ ℓ_A - 4` and `i ≥ 0`,
`log t_(k+i) ≤ (2x)^i log t_k`. Here [INC-P000, Definition `def:ranksA`] `ℓ_A` is the smallest
`ℓ ≥ 5` such that every `ℓ' ≥ ℓ - 3` satisfies
(R1) `log t_(ℓ'-1) ≥ 1`, `t_(ℓ'-1) ≥ e^e` and `x_(ℓ') ≤ 2x`;
(R2) `ℓ' - 1 ∈ Act` (`t_(ℓ') > s_(ℓ'-1)`), `t_(ℓ') - s_(ℓ'-1) ≥ K(U_(ℓ') + K)`,
`s_(ℓ'-1) log s_(ℓ'-1) ≥ 2(K-1)U_(ℓ')` and `t_(ℓ') ≥ K U_(ℓ')`;
(R3) `(1 + 2η_g)(h̄_(ℓ') - w₀κ(m⋆ + ε̄)) ≥ (1 + η_g) log t_(ℓ'+2)`, with
`h̄_ℓ = (1 - γ_ℓ) x_(ℓ-1)² log t_ℓ`;
and, for `ε, ε' ∈ (0, ε̄]` with `D_ε = 𝒦_inf(ν_a, m⋆ - 2ε) - ε > 0`, `ℓ₁(ε, ε')` is the smallest
`ℓ ≥ ℓ_A + 3` such that every `ℓ' ≥ ℓ` satisfies
(T1) `κ(m⋆ + ε)(log t_(ℓ'-2))^(β-1) ≥ 1`; (T2) `D_ε (log t_(ℓ'-1))^(β-1) ≥ 2(2x)³`;
(T3) `2w₀ ≤ min(ε, ε') U_(ℓ'-2)` and `w₀κ(m⋆ + ε̄) ≤ ε log t_(ℓ'-2) / κ(m⋆ + ε̄)`;
(T4) `K + 1 + 8(2x)² log t_(ℓ'+1) / ε'² ≤ U_(ℓ'+1)`.

Differences of form with the paper:
* Arms, grid, instances, `m⋆` (`ms`), `Δ` and the constants `ε̄` (`εb`), `η_g` (`ηg`), with the
  tilts `θc` of Lemma `lem:theta` for the sub-optimal arms, as in
  `Incognita.Statements.P000.constants_xsup` (every choice of the tilts); `κ(μ) = log (1/(1-μ))`
  is written out; `D_ε` uses the `toReal` of the primal `dInf unitLaws (ν a) (m⋆ - 2ε)`.
* The parameters of HY that the ranks read are the activation exponents `θ` (`s_ℓ` is
  `g.imedEnd θ ℓ`, `ϑ_ℓ ∈ (0, 1]` for `ℓ ≥ 1`, `θ → 0`), the consistency margins `γ`
  (`γ_ℓ ∈ (0, 1/2]` for `ℓ ≥ 1`, `γ → 0`), `w₀ ≥ 0` and `β ≥ 2` (`U_j` is `g.netSize β j`); the
  margins `ω` of the setting do not appear. `K` is `Fintype.card α`.
* The conditions (R1)–(R3) and (T1)–(T4) are written out, in `ℝ`, with the natural subtractions
  `ℓ' - 1`, `ℓ' - 2` (`ℓ' ≥ 2` wherever they are read). "`ℓ_A` exists" is
  `∃ lA, 5 ≤ lA ∧ ∀ ℓ' ≥ lA - 3, (R1) ∧ (R2) ∧ (R3)` (the least such `lA` is `ℓ_A`). The other two
  claims are stated for every `lA` with this property: this is equivalent to the claims for the
  least one, `ℓ_A`, since `ℓ_A` has it, and a larger `lA` gives a weaker condition `k ≥ lA - 4` and
  a smaller set of `ℓ ≥ lA + 3` (the conditions (T) at every `ℓ' ≥ ℓ` are upward closed, so
  "`ℓ₁` exists" is `∃ l1, lA + 3 ≤ l1 ∧ ∀ ℓ' ≥ l1, (T1) ∧ … ∧ (T4)`). -/
theorem Incognita.Statements.P000.ranks_xsup {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    {θc cθ εθ : α → ℝ}
    (hθc : ∀ c, 0 < Bandits.gap ν c → 0 < θc c ∧ ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c) < 1 - ms)
    (hcθ : ∀ c, cθ c = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θc c * (y - ms)) ∂(ν c)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θc c * (y - ms)) ∂(ν c))))
    (hεθ : ∀ c, εθ c = min (cθ c / (6 * θc c)) ((1 - ms) * (1 - Real.exp (-(cθ c / 2)))))
    {εb ηg : ℝ}
    (hεb : εb = min (min (Δ / 5) ((1 - ms) / 2))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, εθ c))
    (hηg : ηg = min (min 1 ((Δ - εb) / (2 * (ms - Δ + εb))))
      (⨅ c : {c : α // 0 < Bandits.gap ν c}, cθ c / (2 * Real.log (1 / (1 - (ms + εb)))))) :
    -- `ℓ_A` exists
    (∃ lA : ℕ, 5 ≤ lA ∧ ∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      -- (R1)
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      -- (R2)
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      -- (R3)
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb))))) ∧
    -- `ℓ₁(ε, ε')` exists, and the last claim, for every rank `lA` with the property of `ℓ_A`
    ∀ lA : ℕ, 5 ≤ lA → (∀ ℓ' : ℕ, lA - 3 ≤ ℓ' →
      (1 ≤ Real.log (g.t (ℓ' - 1)) ∧ Real.exp (Real.exp 1) ≤ (g.t (ℓ' - 1) : ℝ) ∧
        g.ratio ℓ' ≤ 2 * x) ∧
      (g.imedEnd θ (ℓ' - 1) < g.t ℓ' ∧
        (Fintype.card α : ℝ) * ((g.netSize β ℓ' : ℝ) + Fintype.card α) ≤
          (g.t ℓ' : ℝ) - g.imedEnd θ (ℓ' - 1) ∧
        2 * ((Fintype.card α : ℝ) - 1) * g.netSize β ℓ' ≤
          (g.imedEnd θ (ℓ' - 1) : ℝ) * Real.log (g.imedEnd θ (ℓ' - 1)) ∧
        (Fintype.card α : ℝ) * g.netSize β ℓ' ≤ g.t ℓ') ∧
      (1 + ηg) * Real.log (g.t (ℓ' + 2)) ≤
        (1 + 2 * ηg) * ((1 - γ ℓ') * g.ratio (ℓ' - 1) ^ 2 * Real.log (g.t ℓ') -
          w₀ * Real.log (1 / (1 - (ms + εb))))) →
      (∀ ε ∈ Set.Ioc (0 : ℝ) εb, ∀ ε' ∈ Set.Ioc (0 : ℝ) εb,
        0 < (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (ms - 2 * ε)).toReal - ε →
        ∃ l1 : ℕ, lA + 3 ≤ l1 ∧ ∀ ℓ' : ℕ, l1 ≤ ℓ' →
          -- (T1)
          1 ≤ Real.log (1 / (1 - (ms + ε))) * Real.log (g.t (ℓ' - 2)) ^ (β - 1) ∧
          -- (T2)
          2 * (2 * x) ^ 3 ≤ ((LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (ms - 2 * ε)).toReal - ε) * Real.log (g.t (ℓ' - 1)) ^ (β - 1) ∧
          -- (T3)
          2 * w₀ ≤ min ε ε' * g.netSize β (ℓ' - 2) ∧
          w₀ * Real.log (1 / (1 - (ms + εb))) ≤
            ε * Real.log (g.t (ℓ' - 2)) / Real.log (1 / (1 - (ms + εb))) ∧
          -- (T4)
          (Fintype.card α : ℝ) + 1 + 8 * (2 * x) ^ 2 * Real.log (g.t (ℓ' + 1)) / ε' ^ 2 ≤
            g.netSize β (ℓ' + 1)) ∧
      ∀ k i : ℕ, lA - 4 ≤ k → Real.log (g.t (k + i)) ≤ (2 * x) ^ i * Real.log (g.t k) := by
  sorry
