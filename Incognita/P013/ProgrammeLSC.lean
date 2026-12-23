/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.DistanceLSC
public import LMLExplore.Topology.Semicontinuity.Berge
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-! # P013: lower semicontinuity of the programme

[INC-P013, Lemma `lem:lsc-unit`]. The programme `Ψ_x(r, r', β, μ)`, the infimum of
`x KL(r, q) + β KL(r', q')` over the pairs of laws of `[0, 1]` with `m(q) ≥ μ` and `d(q, q') ≤ L_a`,
is lower semicontinuous for the weak topology in `(r, r')`, jointly with `β ≥ 0` and `μ`, and so is
`𝒦_inf`; the neighbourhoods can be taken in `W₁`.

The objective, with the value `∞` off the constraint set, is lower semicontinuous, because the
relative entropy is, and because the constraint set is closed (Lemma `lem:lsc-d`). The infimum is
over the compact set of the pairs of laws on `[0, 1]`, so Berge's theorem applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- A product `(β, r, q) ↦ β KL(r, q)` with a nonnegative weight is jointly weakly lower
semicontinuous, also at `β = 0` (with `0 · ∞ = 0`). -/
lemma eventually_lt_ofReal_mul_klDiv {ι : Type*} {L : Filter ι} {βn : ι → ℝ}
    {rn qn : ι → ProbabilityMeasure ℝ} {β : ℝ} {r q : ProbabilityMeasure ℝ}
    (hβ : Tendsto βn L (𝓝 β)) (hr : Tendsto rn L (𝓝 r)) (hq : Tendsto qn L (𝓝 q)) {b : ℝ≥0∞}
    (hb : b < ENNReal.ofReal β * klDiv (r : Measure ℝ) q) :
    ∀ᶠ n in L, b < ENNReal.ofReal (βn n) * klDiv (rn n : Measure ℝ) (qn n) := by
  obtain ⟨a, ha, k, hk, hak⟩ : ∃ a < ENNReal.ofReal β, ∃ k < klDiv (r : Measure ℝ) q,
      b < a * k := by
    by_contra! h
    exact hb.not_ge (ENNReal.mul_le_of_forall_lt h)
  filter_upwards [(ENNReal.tendsto_ofReal hβ).eventually_const_lt ha,
    (hr.prodMk_nhds hq).eventually
      (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (r, q) k hk)] with n h1 h2
  exact hak.trans (ENNReal.mul_lt_mul h1 h2)

/-- The programme is lower semicontinuous in the two laws, the weight of the source and the level,
at every point: the laws `P`, `P'` need not be on `[0, 1]`, only the alternatives are. -/
lemma lowerSemicontinuous_unitProgramme {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (l x : ℝ) :
    LowerSemicontinuous fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ ↦
        unitProgramme 𝓕 l z.1 z.2.1 z.2.2.2 x z.2.2.1 := by
  classical
  -- the objective, with the value `∞` off the constraint set
  set f : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ) →
      ProbabilityMeasure ℝ × ProbabilityMeasure ℝ → ℝ≥0∞ := fun z p ↦
    if p ∈ unitAltPairs 𝓕 l z.2.2.2 then ENNReal.ofReal x * klDiv (z.1 : Measure ℝ) p.1 +
      ENNReal.ofReal z.2.2.1 * klDiv (z.2.1 : Measure ℝ) p.2 else ∞ with hf
  have heq : (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ ↦
      unitProgramme 𝓕 l z.1 z.2.1 z.2.2.2 x z.2.2.1) =
      fun z ↦ ⨅ p ∈ unitIntervalLaws ×ˢ unitIntervalLaws, f z p := by
    ext z
    refine le_antisymm (le_iInf₂ fun p _ ↦ ?_) (le_iInf₂ fun p hp ↦ ?_)
    · by_cases h : p ∈ unitAltPairs 𝓕 l z.2.2.2
      · simpa only [unitProgramme, hf, ite_eq_left h] using iInf₂_le p h
      · simp only [hf, ite_eq_right h, le_top]
    · exact (iInf₂_le p ⟨hp.1, hp.2.1⟩).trans (by simp only [hf, ite_eq_left hp, le_refl])
  rw [heq, ← lowerSemicontinuousOn_univ_iff]
  intro z _
  refine UpperHemicontinuousWithinAt.const.lowerSemicontinuousWithinAt_biInf
    (isCompact_unitIntervalLaws.prod isCompact_unitIntervalLaws) fun p hp ↦ ?_
  refine LowerSemicontinuousAt.lowerSemicontinuousWithinAt _ fun b hb ↦ ?_
  have t1 : Tendsto (fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ) ×
      ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦ w) (𝓝 (z, p)) (𝓝 (z, p)) := tendsto_id
  have hq1 := t1.snd_nhds.fst_nhds
  have hq2 := t1.snd_nhds.snd_nhds
  by_cases h : p ∈ unitAltPairs 𝓕 l z.2.2.2
  · have hobj : LowerSemicontinuousAt (fun w : (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ×
        ℝ × ℝ) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
        ENNReal.ofReal x * klDiv (w.1.1 : Measure ℝ) w.2.1 +
          ENNReal.ofReal w.1.2.2.1 * klDiv (w.1.2.1 : Measure ℝ) w.2.2) (z, p) :=
      LowerSemicontinuousAt.add
        (fun _ h' ↦ eventually_lt_ofReal_mul_klDiv tendsto_const_nhds t1.fst_nhds.fst_nhds hq1 h')
        (fun _ h' ↦ eventually_lt_ofReal_mul_klDiv t1.fst_nhds.snd_nhds.snd_nhds.fst_nhds
          t1.fst_nhds.snd_nhds.fst_nhds hq2 h')
    have hb' : b < ENNReal.ofReal x * klDiv (z.1 : Measure ℝ) p.1 +
        ENNReal.ofReal z.2.2.1 * klDiv (z.2.1 : Measure ℝ) p.2 := by
      simpa only [Function.HasUncurry.uncurry, id_eq, hf, ite_eq_left h] using hb
    filter_upwards [hobj b hb'] with w hw
    simp only [Function.HasUncurry.uncurry, id_eq, hf]
    split_ifs
    exacts [hw, hb.trans_le le_top]
  · -- the constraint set is closed
    have hb' : b < ∞ := hb.trans_le le_top
    suffices ∀ᶠ w in 𝓝 (z, p), w.2 ∉ unitAltPairs 𝓕 l w.1.2.2.2 by
      filter_upwards [this] with w hw
      simpa only [Function.HasUncurry.uncurry, id_eq, hf, ite_eq_right hw] using hb'
    set S : Set ((ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ) ×
      ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) :=
      {w | w.2 ∈ unitIntervalLaws ×ˢ unitIntervalLaws}
    suffices ∀ᶠ w in 𝓝 (z, p) ⊓ 𝓟 S, w.2 ∉ unitAltPairs 𝓕 l w.1.2.2.2 by
      rw [eventually_inf_principal] at this
      filter_upwards [this] with w hw hw'
      exact hw ⟨hw'.1, hw'.2.1⟩ hw'
    have hS : ∀ᶠ w in 𝓝 (z, p) ⊓ 𝓟 S, w ∈ S := mem_inf_of_right (mem_principal_self S)
    have hq1' := hq1.mono_left (inf_le_left (b := 𝓟 S))
    have hq2' := hq2.mono_left (inf_le_left (b := 𝓟 S))
    by_cases hm : z.2.2.2 ≤ (p.1 : Measure ℝ)[id]
    · have hd : l < unitIpm 𝓕 p.1 p.2 := by
        by_contra! hd
        exact h ⟨hp.1, hp.2, hm, hd⟩
      filter_upwards [eventually_lt_unitIpm h𝓕 (hS.mono fun _ h ↦ h.1) (hS.mono fun _ h ↦ h.2)
        hp.1 hp.2 hq1' hq2' hd] with w hw hw'
      exact hw.not_ge hw'.2.2.2
    · have hmean := (tendsto_integral_of_continuousOn (hS.mono fun _ h ↦ h.1) hp.1 hq1'
        (f := id) continuousOn_id)
      filter_upwards [hmean.eventually_lt (t1.fst_nhds.snd_nhds.snd_nhds.snd_nhds.mono_left
        inf_le_left) (not_le.1 hm)] with w hw hw'
      exact hw.not_ge hw'.2.2.1

/-- [INC-P013, Lemma `lem:lsc-unit`], first claim: the programme is lower semicontinuous on
`𝒫 × 𝒫 × [0, ∞) × ℝ`. -/
lemma lowerSemicontinuousOn_unitProgramme {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (l x : ℝ) :
    LowerSemicontinuousOn (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ ↦
        unitProgramme 𝓕 l z.1 z.2.1 z.2.2.2 x z.2.2.1)
      (unitIntervalLaws ×ˢ unitIntervalLaws ×ˢ Set.Ici 0 ×ˢ Set.univ) :=
  (lowerSemicontinuous_unitProgramme h𝓕 l x).lowerSemicontinuousOn _

/-- On the laws of `[0, 1]`, a small ball for `W₁` is inside any given weak neighbourhood. -/
lemma exists_forall_unitIpm_unitW1Class_le_mem {r₀ : ProbabilityMeasure ℝ}
    (hr₀ : r₀ ∈ unitIntervalLaws) {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 r₀) :
    ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, unitIpm unitW1Class r r₀ ≤ ϱ → r ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := ℝ)).continuousAt
      (x := LevyProkhorov.ofMeasure r₀) hU)
  refine ⟨(ε / 2) ^ 2 / 2, by positivity, fun r hr hle ↦ ?_⟩
  rw [mem_unitIntervalLaws_iff] at hr hr₀
  have hmom := TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (p := 1) 0
    (Metric.isBounded_Icc (0 : ℝ) 1) hr
  have hmom₀ := TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (p := 1) 0
    (Metric.isBounded_Icc (0 : ℝ) 1) hr₀
  have htop : TauCeti.wassersteinEDist 1 (r : Measure ℝ) r₀ ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hmom).1 hmom₀
  rw [unitIpm_unitW1Class_eq_toReal_wassersteinEDist hr hr₀] at hle
  have hW : TauCeti.wassersteinEDist 1 (r : Measure ℝ) r₀ <
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.lt_ofReal_iff_toReal_lt htop]
    nlinarith [hle, sq_pos_of_pos hε]
  have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist
    le_rfl hW
  refine hball (a := LevyProkhorov.ofMeasure r) ?_
  rw [Metric.mem_ball, LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact ((ENNReal.toReal_mono (by finiteness) hLP).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (half_lt_self hε)

/-- [INC-P013, Lemma `lem:lsc-unit`] The programme and `𝒦_inf` are lower semicontinuous in the laws
(weak topology), the weight of the source and the level, with neighbourhoods in `W₁`. -/
theorem programme_lsc {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (hl : 0 < l)
    {x : ℝ} (_hx : 0 ≤ x) {Kinf : ProbabilityMeasure ℝ → ℝ → ℝ≥0∞}
    (hK : Kinf =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id])) :
    LowerSemicontinuousOn (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ × ℝ × ℝ ↦
        unitProgramme 𝓕 l z.1 z.2.1 z.2.2.2 x z.2.2.1)
      (unitIntervalLaws ×ˢ unitIntervalLaws ×ˢ Set.Ici 0 ×ˢ Set.univ) ∧
    LowerSemicontinuousOn (fun z : ProbabilityMeasure ℝ × ℝ ↦ Kinf z.1 z.2)
      (unitIntervalLaws ×ˢ Set.univ) ∧
    (∀ r ∈ unitIntervalLaws, ∀ μ : ℝ, Kinf r μ = unitProgramme 𝓕 l r r μ 1 0) ∧
    (∀ r₀ ∈ unitIntervalLaws, ∀ r₀' ∈ unitIntervalLaws, ∀ β₀ : ℝ, 0 ≤ β₀ → ∀ (μ₀ : ℝ) (ℓ : ℝ≥0∞),
      ℓ < unitProgramme 𝓕 l r₀ r₀' μ₀ x β₀ →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, ∀ r' ∈ unitIntervalLaws, ∀ β : ℝ, 0 ≤ β → ∀ μ : ℝ,
        unitIpm unitW1Class r r₀ ≤ ϱ → unitIpm unitW1Class r' r₀' ≤ ϱ → |β - β₀| ≤ ϱ →
        |μ - μ₀| ≤ ϱ → ℓ < unitProgramme 𝓕 l r r' μ x β) ∧
    ∀ r₀ ∈ unitIntervalLaws, ∀ (μ₀ : ℝ) (ℓ : ℝ≥0∞), ℓ < Kinf r₀ μ₀ →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, ∀ μ : ℝ,
        unitIpm unitW1Class r r₀ ≤ ϱ → |μ - μ₀| ≤ ϱ → ℓ < Kinf r μ := by
  have hKeq : ∀ r : ProbabilityMeasure ℝ, ∀ μ : ℝ, Kinf r μ = unitProgramme 𝓕 l r r μ 1 0 :=
    fun r μ ↦ by rw [unitProgramme_zero_right 𝓕 hl.le one_pos, ENNReal.ofReal_one, one_mul, hK]
  -- the neighbourhoods, for any `x`
  have hnhds : ∀ y : ℝ, ∀ r₀ ∈ unitIntervalLaws, ∀ r₀' ∈ unitIntervalLaws, ∀ β₀ : ℝ, 0 ≤ β₀ →
      ∀ (μ₀ : ℝ) (ℓ : ℝ≥0∞), ℓ < unitProgramme 𝓕 l r₀ r₀' μ₀ y β₀ →
      ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ r ∈ unitIntervalLaws, ∀ r' ∈ unitIntervalLaws, ∀ β : ℝ, 0 ≤ β → ∀ μ : ℝ,
        unitIpm unitW1Class r r₀ ≤ ϱ → unitIpm unitW1Class r' r₀' ≤ ϱ → |β - β₀| ≤ ϱ →
        |μ - μ₀| ≤ ϱ → ℓ < unitProgramme 𝓕 l r r' μ y β := by
    intro y r₀ hr₀ r₀' hr₀' β₀ hβ₀ μ₀ ℓ hℓ
    have h := eventually_nhdsWithin_iff.1 (lowerSemicontinuousOn_unitProgramme h𝓕 l y
      (r₀, r₀', β₀, μ₀) ⟨hr₀, hr₀', hβ₀, trivial⟩ ℓ hℓ)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨U', hU', W, hW, hUW⟩ := mem_nhds_prod_iff.1 hV
    obtain ⟨ϱ₁, h1, H1⟩ := exists_forall_unitIpm_unitW1Class_le_mem hr₀ hU
    obtain ⟨ϱ₂, h2, H2⟩ := exists_forall_unitIpm_unitW1Class_le_mem hr₀' hU'
    obtain ⟨ϱ₃, h3, H3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
    refine ⟨min ϱ₁ (min ϱ₂ ϱ₃), by positivity, fun r hr r' hr' β hβ μ h4 h5 h6 h7 ↦ ?_⟩
    simp only [le_min_iff] at h4 h5 h6 h7
    refine hUV (Set.mk_mem_prod (H1 r hr h4.1) (hUW (Set.mk_mem_prod (H2 r' hr' h5.2.1)
      (H3 (?_ : (β, μ) ∈ _))))) ⟨hr, hr', hβ, trivial⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le h6.2.2 h7.2.2
  refine ⟨lowerSemicontinuousOn_unitProgramme h𝓕 l x, ?_, fun r _ μ ↦ hKeq r μ, hnhds x, ?_⟩
  · simp only [hKeq]
    exact (lowerSemicontinuousOn_unitProgramme h𝓕 l 1).comp
      (g := fun z : ProbabilityMeasure ℝ × ℝ ↦ (z.1, z.1, (0 : ℝ), z.2))
      (by fun_prop) fun z hz ↦ ⟨hz.1, hz.1, Set.self_mem_Ici, trivial⟩
  · intro r₀ hr₀ μ₀ ℓ hℓ
    rw [hKeq] at hℓ
    obtain ⟨ϱ, h, H⟩ := hnhds 1 r₀ hr₀ r₀ hr₀ 0 le_rfl μ₀ ℓ hℓ
    refine ⟨ϱ, h, fun r hr μ h1 h2 ↦ ?_⟩
    rw [hKeq]
    exact H r hr r hr 0 le_rfl μ h1 h1 (by simpa using h.le) h2

end Incognita.P013
