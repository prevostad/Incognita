/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.MainExists

/-! # P011, `cor:infimum`: the trivial level is the infimum, from the learners of `thm:approach`

[INC-P011, Corollary `cor:infimum`]: for `x > 1`, `ν ∈ 𝒫` and a sub-optimal arm `a`, every learner
`π ∈ 𝒞` (a learner of `𝓜_0` with (H1)–(H2) on every grid of `𝒢_x`) has
`λ(π) = sup_(g ∈ 𝒢_x) liminf_t E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`, and the infimum of `λ`
over `𝒞`, and over the learners of `𝒞` with the limit and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)`, is
`x / 𝒦_inf(ν_a, m⋆)`.

The proof is that of the paper. The strict inequality is Theorem `thm:main`(ii)
(`Incognita.P011.main_exists_grid`, on a grid extending any prefix). The infima are at least
`x / 𝒦_inf(ν_a, m⋆)` by the strict inequality, and at most `(x + η) / 𝒦_inf(ν_a, m⋆)` for every
`η > 0` by the learner of Theorem `thm:approach`. That theorem is not proved yet (its learner, the
postponement of HY, Definition `def:postponed`, is not defined in Lean): this file proves the
corollary from its conclusion, `infimum_of_approach`, whose hypothesis is what the proof uses of
Theorem `thm:approach`: for every `η > 0`, a learner of `𝒞'` whose `liminf_t` is at most
`(x + η) / 𝒦_inf(ν_a, m⋆)` on every grid of `𝒢_x`.

## Main statements

* `Incognita.P011.lt_lam_of_mem`: `λ(π) > x / 𝒦_inf(ν_a, m⋆)` for every `π ∈ 𝒞` (the first claim
  of `Incognita.Statements.P011.infimum`).
* `Incognita.P011.infimum_of_approach`: the three claims of `Incognita.Statements.P011.infimum`,
  given the learners of Theorem `thm:approach`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, Corollary `cor:infimum`, first claim] For `x > 1`, `ν ∈ 𝒫`, a sub-optimal arm `a`
and a learner `π ∈ 𝓜_0` with (H1)–(H2) on every grid of `𝒢_x`,
`sup_(g ∈ 𝒢_x) liminf_t E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)` (in `EReal`): Theorem
`thm:main`(ii) gives a grid of `𝒢_x` (extending the one-end prefix `(max 2 K)`) where the
`liminf` exceeds that level. -/
lemma lt_lam_of_mem {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    (((x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
        (⨆ b, ∫ y, id y ∂(ν b))).toReal : ℝ)) : EReal) <
      ⨆ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
        (_ : Filter.Tendsto g.ratio Filter.atTop (nhds x)),
        Filter.liminf (fun t : ℕ ↦ (((∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
          ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t : ℝ) :
            EReal)) Filter.atTop := by
  let p : GridPrefix (Fintype.card α) :=
    ⟨1, fun _ ↦ max 2 (Fintype.card α), le_rfl, le_rfl, fun _ h1 h2 ↦ absurd h2 (by omega)⟩
  obtain ⟨g, hg, -, -, c, hc, hev⟩ := main_exists_grid hK hx π hπ ν hν ha hcons hlog p
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hc) (le_iSup₂_of_le g hg ?_)
  exact Filter.le_liminf_of_le (h := hev.mono fun t ht ↦ EReal.coe_le_coe_iff.2 ht.le)

/-- In `EReal`, a lower limit is at most `L` when, for every real `c > L`, the sequence is
frequently below `c` (the encoding of `liminf u ≤ L` of the frozen statements). -/
lemma liminf_coe_le_of_frequently {u : ℕ → ℝ} {L : ℝ}
    (h : ∀ c > L, ∃ᶠ t in Filter.atTop, u t < c) :
    Filter.liminf (fun t ↦ ((u t : ℝ) : EReal)) Filter.atTop ≤ (L : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun d hd ↦ ?_
  obtain ⟨c, hLc, hcd⟩ := EReal.lt_iff_exists_real_btwn.1 hd
  refine le_trans (Filter.liminf_le_of_frequently_le' ?_) hcd.le
  exact (h c (EReal.coe_lt_coe_iff.1 hLc)).mono fun t ht ↦ EReal.coe_le_coe_iff.2 ht.le

/-- [INC-P011, Corollary `cor:infimum`] The frozen statement `Incognita.Statements.P011.infimum`,
under the conclusion of Theorem `thm:approach` that its proof uses: for every `η > 0`, a learner of
`𝒞'` whose `liminf_t E_ν[N_a(t)] / log t` is at most `(x + η) / 𝒦_inf(ν_a, m⋆)` on every grid of
`𝒢_x` (Theorem `thm:approach` gives one: it has (H1), the limit at the batch ends, which gives
(H2), and the `limsup` of `𝒞'`). The strict inequality is `lt_lam_of_mem`; the infima are at least
`x / 𝒦_inf(ν_a, m⋆)` by it, and at most `(x + η) / 𝒦_inf(ν_a, m⋆)` for every `η > 0`. -/
lemma infimum_of_approach {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    let kinf : ℝ := (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal
    let u : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        Incognita.BatchedBandits.Grid (Fintype.card α) → ℕ → ℝ := fun π g t ↦
      (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t
    let lam : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        EReal := fun π ↦
      ⨆ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
        (_ : Filter.Tendsto g.ratio Filter.atTop (nhds x)),
        Filter.liminf (fun t : ℕ ↦ ((u π g t : ℝ) : EReal)) Filter.atTop
    let C : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
        ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
          Filter.Tendsto g.ratio Filter.atTop (nhds x) →
            Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
              (Incognita.BatchedBandits.unitBandits α) ∧
            ∃ C₀ : ℝ, ∀ᶠ ℓ in Filter.atTop, u π g (g.t ℓ) ≤ C₀}
    let C' : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | π ∈ C ∧ ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Filter.Tendsto (fun ℓ : ℕ ↦ u π g (g.t ℓ)) Filter.atTop (nhds (x ^ 2 / kinf)) ∧
          (∀ c > x ^ 2 / kinf, ∀ᶠ t : ℕ in Filter.atTop, u π g t < c) ∧
          (∀ c < x ^ 2 / kinf, ∃ᶠ t : ℕ in Filter.atTop, c < u π g t)}
    (∀ η > 0, ∃ π ∈ C', ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c > (x + η) / kinf, ∃ᶠ t : ℕ in Filter.atTop, u π g t < c) →
    (∀ π ∈ C, (((x / kinf : ℝ)) : EReal) < lam π) ∧
      (⨅ π ∈ C, lam π) = ((x / kinf : ℝ) : EReal) ∧
      (⨅ π ∈ C', lam π) = ((x / kinf : ℝ) : EReal) := by
  intro kinf u lam C C' happ
  have hKa : 0 < kinf := Incognita.P000.toReal_dInf_pos hν ha
  have hlt : ∀ π ∈ C, (((x / kinf : ℝ)) : EReal) < lam π := fun π hπ ↦
    lt_lam_of_mem hK hx π hπ.1 ν hν ha (fun g hg ↦ (hπ.2 g hg).1) (fun g hg ↦ (hπ.2 g hg).2)
  -- every level above `x / kinf` bounds `lam π` for some `π ∈ C'`
  have hup : ∀ d : EReal, ((x / kinf : ℝ) : EReal) < d → ∃ π ∈ C', lam π ≤ d := by
    intro d hd
    obtain ⟨c, hxc, hcd⟩ := EReal.lt_iff_exists_real_btwn.1 hd
    have hxc' : x / kinf < c := EReal.coe_lt_coe_iff.1 hxc
    obtain ⟨π, hπ, hlim⟩ := happ (c * kinf - x) (by
      have := (div_lt_iff₀ hKa).1 hxc'
      linarith)
    refine ⟨π, hπ, iSup₂_le fun g hg ↦ le_trans ?_ hcd.le⟩
    have hc : (x + (c * kinf - x)) / kinf = c := by field_simp; ring
    exact hc ▸ liminf_coe_le_of_frequently (hlim g hg)
  have hinf : ∀ S ⊆ C, (∀ d : EReal, ((x / kinf : ℝ) : EReal) < d → ∃ π ∈ S, lam π ≤ d) →
      (⨅ π ∈ S, lam π) = ((x / kinf : ℝ) : EReal) := by
    intro S hS h
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun d hd ↦ ?_)
      (le_iInf₂ fun π hπ ↦ (hlt π (hS hπ)).le)
    obtain ⟨π, hπ, hπd⟩ := h d hd
    exact (iInf₂_le π hπ).trans hπd
  refine ⟨hlt, hinf C le_rfl fun d hd ↦ ?_, hinf C' (fun π hπ ↦ hπ.1) hup⟩
  obtain ⟨π, hπ, hπd⟩ := hup d hd
  exact ⟨π, hπ.1, hπd⟩

/-- [INC-P011, Corollary `cor:infimum`] The frozen statement `Incognita.Statements.P011.infimum`,
from the conclusion of Theorem `thm:approach` (the type of `Incognita.Statements.P011.approach`, for
this `x` and every `η > 0`): its learner is in `𝒞'` (consistent, with the limit at the batch ends,
which gives (H2), and the `limsup` `x² / 𝒦_inf(ν_a, m⋆)`) and has
`liminf ≤ (x + η) / 𝒦_inf(ν_a, m⋆)` on every grid of `𝒢_x`; then `infimum_of_approach`. The regret
claims and the determinism of the learner are not used. -/
lemma infimum_of_approach_type {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (happ : ∀ {η : ℝ}, 0 < η →
    ∃ π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ,
      (∀ g, (π g).IsDeterministic) ∧ Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
      ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
            (Incognita.BatchedBandits.unitBandits α) ∧
          ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
            ν ∈ Incognita.BatchedBandits.unitBandits α →
            (∀ a : α, 0 < Bandits.gap ν a →
              Filter.Tendsto (fun ℓ : ℕ ↦
                  (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log (g.t ℓ))
                Filter.atTop (nhds (x ^ 2 / (LMLExplore.Bandits.dInf
                  Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
              (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∀ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c) ∧
              (∀ c < x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t) ∧
              (∀ c > (x + η) / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
                ∃ᶠ t : ℕ in Filter.atTop,
                  (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                    Real.log t < c)) ∧
            (Filter.Tendsto (fun ℓ : ℕ ↦
                (∑ c, Bandits.gap ν c *
                  ∫ ω, (Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ)
                    ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log (g.t ℓ))
              Filter.atTop (nhds (x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal)) ∧
            (∀ c' > x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∀ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c') ∧
            (∀ c' < x ^ 2 * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                c' < (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t) ∧
            (∀ c' > (x + η) * ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < Bandits.gap ν c),
                Bandits.gap ν c / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν c)
                  (⨆ b, ∫ y, id y ∂(ν b))).toReal,
              ∃ᶠ t : ℕ in Filter.atTop,
                (∑ c, Bandits.gap ν c * ∫ ω, (Learning.pullCount Learning.IT.action c t ω : ℝ)
                  ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
                  Real.log t < c'))) :
    let kinf : ℝ := (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b))).toReal
    let u : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        Incognita.BatchedBandits.Grid (Fintype.card α) → ℕ → ℝ := fun π g t ↦
      (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t
    let lam : (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) →
        EReal := fun π ↦
      ⨆ (g : Incognita.BatchedBandits.Grid (Fintype.card α))
        (_ : Filter.Tendsto g.ratio Filter.atTop (nhds x)),
        Filter.liminf (fun t : ℕ ↦ ((u π g t : ℝ) : EReal)) Filter.atTop
    let C : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π ∧
        ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
          Filter.Tendsto g.ratio Filter.atTop (nhds x) →
            Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
              (Incognita.BatchedBandits.unitBandits α) ∧
            ∃ C₀ : ℝ, ∀ᶠ ℓ in Filter.atTop, u π g (g.t ℓ) ≤ C₀}
    let C' : Set (Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ) :=
      {π | π ∈ C ∧ ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
          Filter.Tendsto (fun ℓ : ℕ ↦ u π g (g.t ℓ)) Filter.atTop (nhds (x ^ 2 / kinf)) ∧
          (∀ c > x ^ 2 / kinf, ∀ᶠ t : ℕ in Filter.atTop, u π g t < c) ∧
          (∀ c < x ^ 2 / kinf, ∃ᶠ t : ℕ in Filter.atTop, c < u π g t)}
    (∀ π ∈ C, (((x / kinf : ℝ)) : EReal) < lam π) ∧
      (⨅ π ∈ C, lam π) = ((x / kinf : ℝ) : EReal) ∧
      (⨅ π ∈ C', lam π) = ((x / kinf : ℝ) : EReal) := by
  refine infimum_of_approach hK hx ν hν ha fun η hη ↦ ?_
  obtain ⟨π, -, hπ, hall⟩ := happ hη
  refine ⟨π, ⟨⟨hπ, fun g hg ↦ ⟨(hall g hg).1, ?_⟩⟩, fun g hg ↦ ?_⟩, fun g hg ↦ ?_⟩
  · obtain ⟨hT, -⟩ := ((hall g hg).2 ν hν).1 a ha
    exact ⟨_, (hT.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le⟩
  · obtain ⟨hT, hsup, hinf, -⟩ := ((hall g hg).2 ν hν).1 a ha
    exact ⟨hT, hsup, hinf⟩
  · exact (((hall g hg).2 ν hν).1 a ha).2.2.2

end Incognita.P011
