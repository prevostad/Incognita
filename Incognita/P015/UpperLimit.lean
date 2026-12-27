/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.PhaseLimit

/-! # P015, `thm:upper`: (ii), the exact constant of NAP

Proof of the frozen statement `Incognita.Statements.P015.upper_limit` [INC-P015, Theorem
`thm:upper`(ii); Theorem `thm:main`(ii), the limit]. It is the case of a constant pair in
`exists_phase_limit`.

* `recPoint_ofReal`: the fixed point `z⋆` for a finite degree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P015

/-- [INC-P015, Definition `def:recursion`] The fixed point `z⋆` for a finite degree `β > 0`. -/
lemma recPoint_ofReal (x : ℝ) {β : ℝ} (hβ : 0 < β) (w : ℝ) :
    NAP.recPoint x (ENNReal.ofReal β) w = (1 + β) / ((1 + w) * x ^ 2 * (x + β)) := by
  rw [NAP.recPoint, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hβ.le]

/-- [INC-P015, Theorem `thm:upper`(ii)] The exact constant of NAP. -/
theorem upper_limit {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) {β ω : ℝ} (hβ : x < β) (hω : ω ∈ Set.Ioc 0 1)
    (hωβ : (1 + ω) * x ≤ β) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (e : Fin (Fintype.card α) ≃ α) {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1)
    {c : α} (hc : μ c < ⨆ b, μ b) :
    Tendsto (fun ℓ ↦ (∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
        ∂(trajMeasure (nap e g (fun _ ↦ β) (fun _ ↦ ω))
          (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
      (nhds ((1 + ω) * (2 / ((⨆ b, μ b) - μ c) ^ 2) * x ^ 2 * ((x + β) / (1 + β)))) := by
  have hx0 : 0 < x := by linarith
  have hβ0 : 0 < β := by linarith
  have hω0 := hω.1
  have hzs := recPoint_ofReal x hβ0 ω
  obtain ⟨φ, -, -, -, -, -, _, -, h⟩ := exists_phase_limit hK hx g hg (bβ := fun _ ↦ β)
    (bω := fun _ ↦ ω) monotone_const antitone_const (fun _ ↦ hω) hωβ
    ((ENNReal.ofReal_lt_ofReal_iff hβ0).2 hβ) ⟨hω0.le, hω.2⟩ (ENNReal.ofReal_le_ofReal hωβ)
    (by rw [hzs]; positivity) (τ := fun _ ↦ 0) tendsto_const_nhds
    (fun _ z _ ↦ by rw [sub_self, abs_zero]) fun _ ↦ 0
  have hΔ : 0 < (⨆ b, μ b) - μ c := sub_pos.2 hc
  convert (h e μ hμ c hc).2 using 2
  rw [hzs]
  field_simp

end Incognita.P015
