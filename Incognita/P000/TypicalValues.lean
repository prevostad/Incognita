/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P000.BoundaryTilts
public import Incognita.P000.WitnessesTilt
public import Incognita.TransferBandits.LawTransferUpper
public import Incognita.BatchedBandits.Consistency
public import LMLExplore.Bandits.LaiRobbins

/-! # P000, `lem:typ`: the typical values of the log-likelihood ratios under the tilted measure

Proof of the frozen statement `Incognita.Statements.P000.typical_values`
[INC-P000, Lemma `lem:typ`], with exactly its type: under the tilted measure `𝐐 = 𝐐^G_ℓ`, each of
the four events whose union is `T_bᶜ` (two sums `𝓛_1^ρ`, `𝓛_2^ρ`, two mixtures `ρ⁻`, `ρ⁺`) has
probability at most `p_T(b) / 4 = e^(-4 ε_H b / D²) / (1 - e^(-2 ε_H² / D²))`.

* `Incognita.P000.measure_exists_mul_add_lt_sum_comp_le`: the bound for the sums of `f(Y_j)`, `Y_j`
  i.i.d., uniformly in the number of terms (`Incognita.measure_exists_mul_add_lt_sum_range_le`
  applied to `Z_j = f(Y_j)`).
* `Incognita.P000.typical_values`: the paper's union bound over the value `n` of `N_a(t_(ℓ-1))`
  (and `m` of `N_a(t_ℓ) - N_a(t_(ℓ-1))`). Under `𝐐`, the count `N_a(t_(ℓ-1))` of the tilted point
  is that of the untilted point (the prior game reads only the first `N_a(t_(ℓ-1))` values of the
  stack of `a`, `PriorStrategy.state_eq_of_eqOn_box`), so the first sum reads the untilted stack of
  `a` (i.i.d. `ν_a`) and the second one the sequence `Y` (i.i.d. `G`). The means are the
  divergences: `KL(ν_a, ρ) = E_(ν_a)[log dν_a/dρ]` and `KL(G, ρ) = E_G[log dG/dρ]`, the absolute
  continuity coming from `Incognita.P000.boundary_tilts_mix`.

The hypotheses on the learner (`hb`, `hc`, `hσ`), `K ≥ 2` beyond its use in `boundary_tilts_mix`,
and `ℓ ≥ 2` are not used: the bound holds for every strategy of the prior game and every `ℓ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open Incognita.BatchedBandits Incognita.TransferBandits

namespace Incognita.P000

/-- [INC-P000, proof of Lemma `lem:typ`, Step 1] For `Y_j` i.i.d. of law `μ₀`, `f` measurable
with `f(Y_j)` in an interval of length `D > 0`, `ε > 0` and `c ≥ 0`,
`P(∃ n, ∑_(j<n) f(Y_j) > n (E_(μ₀)[f] + ε) + c) ≤ e^(-4εc/D²) / (1 - e^(-2ε²/D²))`. -/
lemma measure_exists_mul_add_lt_sum_comp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ : Measure ℝ} {Y : ℕ → Ω → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ j, HasLaw (Y j) μ₀ P) {f : ℝ → ℝ} (hf : Measurable f)
    {l D : ℝ} (hD : 0 < D) (hfb : ∀ᵐ y ∂μ₀, f y ∈ Set.Icc l (l + D)) {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 ≤ c) :
    P {ω | ∃ n : ℕ, n * (∫ y, f y ∂μ₀ + ε) + c < ∑ j ∈ range n, f (Y j ω)} ≤
      ENNReal.ofReal (Real.exp (-4 * ε * c / D ^ 2) / (1 - Real.exp (-2 * ε ^ 2 / D ^ 2))) := by
  have h := Incognita.measure_exists_mul_add_lt_sum_range_le (Z := fun j ω ↦ f (Y j ω))
    (m := ∫ y, f y ∂μ₀) (hind.comp (fun _ ↦ f) fun _ ↦ hf)
    (fun j ↦ hf.comp_aemeasurable (hlaw j).aemeasurable) (a := l) (b := l + D) (by linarith)
    (fun j ↦ ae_of_ae_map (hlaw j).aemeasurable (by rwa [(hlaw j).map_eq]))
    (fun j ↦ (hlaw j).integral_comp hf.aestronglyMeasurable) hε hc
  simpa only [add_sub_cancel_left] using h

/-- [INC-P000, Lemma `lem:typ`] In the setting of `lem:com` (a batched learner consistent on `𝒫`
realized on the reward stacks, `ν ∈ 𝒫`, a sub-optimal arm `a`, a boundary tilt `G` of `ν_a`,
`s ∈ (0, 1)`, `ρ^± = (1 - s) G + s δ_(0/1)`, `ℓ ≥ 2`, the tilted measure `𝐐 = 𝐐^G_ℓ` and the
log-likelihood ratios `𝓛_1^ρ`, `𝓛_2^ρ`), let `D > 0` bound the ranges of the log-densities,
`ε_H > 0` and `b > 0`. Then `𝐐(T_bᶜ) ≤ p_T(b) = 4 e^(-4 ε_H b / D²) / (1 - e^(-2 ε_H² / D²))`, and
`p_T(b) → 0` as `b → ∞`. The hypotheses `hb`, `hc`, `hσ` and `hℓ` are not used. -/
theorem typical_values {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (alg : Learning.Algorithm Unit α ℝ)
    (_hb : Incognita.BatchedBandits.IsBatched alg g)
    (_hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (σ : Incognita.TransferBandits.PriorStrategy α)
    (_hσ : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : unitInterval → α,
      (∀ u : ℕ → unitInterval, σ.act r (u, h) = f (u r)) ∧
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval).map f =
        alg.policy r (Incognita.TransferBandits.pairsHist h, ()))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (G : MeasureTheory.Measure ℝ) (hG : G ∈ Incognita.BatchedBandits.unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
      G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℕ} (_hℓ : 2 ≤ ℓ)
    (Q : MeasureTheory.Measure (Incognita.TransferBandits.SourceSpace α))
    (hQ : Q = ((Incognita.TransferBandits.sourceMeasure ν).prod
        (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ G)).map
      fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
        else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a)))
    (S₁ S₂ : MeasureTheory.Measure ℝ → Incognita.TransferBandits.SourceSpace α → ℝ)
    (hS₁ : ∀ ρ ω, S₁ ρ ω = ∑ j ∈ Finset.range (σ.counts (g.t (ℓ - 1)) ω a),
      Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal)
    (hS₂ : ∀ ρ ω, S₂ ρ ω =
      ∑ j ∈ Finset.Ico (σ.counts (g.t (ℓ - 1)) ω a) (σ.counts (g.t ℓ) ω a),
        Real.log (G.rnDeriv ρ (ω.2 a j)).toReal)
    (D : ℝ) (hD₀ : 0 < D)
    (hD : ∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)))
    {εH : ℝ} (hεH : 0 < εH) :
    -- `𝐐(T_bᶜ) ≤ p_T(b)` for every `b > 0`
    (∀ b > (0 : ℝ),
      Q {ω | ∃ ρ : MeasureTheory.Measure ℝ,
          (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
            ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) ∧
          ((σ.counts (g.t (ℓ - 1)) ω a : ℝ) *
                ((InformationTheory.klDiv (ν a) ρ).toReal + εH) + b < S₁ ρ ω ∨
            ((σ.counts (g.t ℓ) ω a : ℝ) - σ.counts (g.t (ℓ - 1)) ω a) *
                ((InformationTheory.klDiv G ρ).toReal + εH) + b < S₂ ρ ω)} ≤
        ENNReal.ofReal
          (4 * Real.exp (-4 * εH * b / D ^ 2) / (1 - Real.exp (-2 * εH ^ 2 / D ^ 2)))) ∧
    -- `p_T(b) → 0` as `b → ∞`
    Filter.Tendsto
      (fun b : ℝ ↦ 4 * Real.exp (-4 * εH * b / D ^ 2) / (1 - Real.exp (-2 * εH ^ 2 / D ^ 2)))
      Filter.atTop (nhds 0) := by
  have hGprob : IsProbabilityMeasure G := hG.1
  have hD2 : 0 < D ^ 2 := by positivity
  have hq1 : 0 < 1 - Real.exp (-2 * εH ^ 2 / D ^ 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) hD2))
  refine ⟨fun b hb0 ↦ ?_, ?_⟩
  swap
  · -- `p_T(b) → 0`
    have h1 : Tendsto (fun b : ℝ ↦ -4 * εH * b / D ^ 2) atTop atBot := by
      refine (tendsto_id.const_mul_atTop_of_neg (r := -4 * εH / D ^ 2)
        (div_neg_of_neg_of_pos (by linarith) hD2)).congr fun b ↦ ?_
      simp only [id]
      ring
    have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul 4).div_const
      (1 - Real.exp (-2 * εH ^ 2 / D ^ 2))
    rw [mul_zero, zero_div] at h2
    exact h2
  -- the mixtures: probability measures, `ν_a ≪ ρ`, `G ≪ ρ`, and the divergences as means
  obtain ⟨-, ⟨D', hD'⟩, -⟩ := boundary_tilts_mix hK ν hν ha G hG hGmean hGtilt hs
  have hρprob : ∀ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
      IsProbabilityMeasure ρ := by
    rintro ρ (rfl | rfl)
    · exact (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs.1.le hs.2.le).1.1
    · exact (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs.1.le hs.2.le).1.1
  have hKL₁ : ∀ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
      (klDiv (ν a) ρ).toReal = ∫ y, Real.log ((ν a).rnDeriv ρ y).toReal ∂(ν a) := fun ρ hρ ↦ by
    have := hρprob ρ hρ
    exact toReal_klDiv_of_measure_eq (hD' ρ hρ).1 (by simp)
  have hKL₂ : ∀ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
      (klDiv G ρ).toReal = ∫ y, Real.log (G.rnDeriv ρ y).toReal ∂G := fun ρ hρ ↦ by
    have := hρprob ρ hρ
    exact toReal_klDiv_of_measure_eq (hD' ρ hρ).2.1 (by simp)
  -- the tilting map `Φ`, and what it does to the stacks and to the counts
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SourceSpace α × (ℕ → ℝ) → SourceSpace α,
      Φ = fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
        else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a)) := ⟨_, rfl⟩
  rw [← hΦ] at hQ
  have hΦm : Measurable Φ := hΦ ▸ measurable_tilt σ a (g.t (ℓ - 1))
  have hval : ∀ p j, j < σ.counts (g.t (ℓ - 1)) p.1 a → (Φ p).2 a j = p.1.2 a j :=
    fun p j hj ↦ by simp [hΦ, hj]
  have hval₂ : ∀ p i, (Φ p).2 a (σ.counts (g.t (ℓ - 1)) p.1 a + i) = p.2 i :=
    fun p i ↦ by simp [hΦ]
  have hcount : ∀ p, σ.counts (g.t (ℓ - 1)) (Φ p) a = σ.counts (g.t (ℓ - 1)) p.1 a := fun p ↦ by
    have hst := PriorStrategy.state_eq_of_eqOn_box σ (n := (σ.state p.1 (g.t (ℓ - 1))).1)
      (ω := p.1) (ω' := Φ p) (by simp [hΦ]) (fun c j hj ↦ by
        by_cases hc : c = a
        · subst hc
          exact (hval p j hj).symm
        · simp [hΦ, Function.update_of_ne hc]) (g.t (ℓ - 1)) fun _ ↦ le_rfl
    simp only [PriorStrategy.counts, hst]
  have hN₀m : Measurable fun ω : SourceSpace α ↦ σ.counts (g.t (ℓ - 1)) ω a :=
    (measurable_pi_apply a).comp (σ.measurable_state _).fst
  have hN₁m : Measurable fun ω : SourceSpace α ↦ σ.counts (g.t ℓ) ω a :=
    (measurable_pi_apply a).comp (σ.measurable_state _).fst
  have hstack : ∀ j, Measurable fun ω : SourceSpace α ↦ ω.2 a j := fun j ↦ by fun_prop
  -- the bound `p_T(b) / 4`
  set x := Real.exp (-4 * εH * b / D ^ 2) / (1 - Real.exp (-2 * εH ^ 2 / D ^ 2)) with hx
  have hx0 : 0 ≤ x := div_nonneg (Real.exp_pos _).le hq1.le
  -- the events of the first sums, and their bound
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Measure ℝ → Set (SourceSpace α), ∀ ρ, A₁ ρ =
      ⋃ n : ℕ, {ω | σ.counts (g.t (ℓ - 1)) ω a = n} ∩
        {ω | (n : ℝ) * (∫ y, Real.log ((ν a).rnDeriv ρ y).toReal ∂(ν a) + εH) + b <
          ∑ j ∈ range n, Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal} := ⟨_, fun _ ↦ rfl⟩
  have hQA₁ : ∀ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
      Q (A₁ ρ) ≤ ENNReal.ofReal x := fun ρ hρ ↦ by
    obtain ⟨⟨l, hl⟩, -⟩ := hD ρ hρ
    have hf : Measurable fun y ↦ Real.log ((ν a).rnDeriv ρ y).toReal :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.log
    have hAm : MeasurableSet (A₁ ρ) := by
      rw [hA₁]
      exact MeasurableSet.iUnion fun n ↦ (hN₀m (measurableSet_singleton n)).inter
        (measurableSet_lt measurable_const
          (Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (hstack j)))
    set B := {ω : SourceSpace α | ∃ n : ℕ,
      (n : ℝ) * (∫ y, Real.log ((ν a).rnDeriv ρ y).toReal ∂(ν a) + εH) + b <
        ∑ j ∈ range n, Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal} with hB
    have hBm : MeasurableSet B := by
      have : B = ⋃ n : ℕ, {ω : SourceSpace α |
          (n : ℝ) * (∫ y, Real.log ((ν a).rnDeriv ρ y).toReal ∂(ν a) + εH) + b <
            ∑ j ∈ range n, Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal} := by
        ext ω
        simp [hB]
      rw [this]
      exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const
        (Finset.measurable_fun_sum _ fun j _ ↦ hf.comp (hstack j))
    rw [hQ, Measure.map_apply hΦm hAm]
    refine (measure_mono (t :=Prod.fst ⁻¹' B) fun p hp ↦ ?_).trans ?_
    · rw [Set.mem_preimage, hA₁, Set.mem_iUnion] at hp
      obtain ⟨n, hn, hsum⟩ := hp
      simp only [Set.mem_ofPred_eq, hcount] at hn
      subst hn
      refine ⟨σ.counts (g.t (ℓ - 1)) p.1 a, hsum.trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)⟩
      rw [hval p j (Finset.mem_range.mp hj)]
    · rw [← Measure.map_apply measurable_fst hBm, Measure.map_fst_prod, measure_univ, one_smul]
      exact measure_exists_mul_add_lt_sum_comp_le (iIndepFun_stack_sourceMeasure ν a)
        (fun j ↦ ⟨(hstack j).aemeasurable, map_eval_sourceMeasure ν a j⟩) hf hD₀ hl hεH hb0.le
  -- the events of the second sums, and their bound
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : Measure ℝ → Set (SourceSpace α), ∀ ρ, A₂ ρ =
      ⋃ n : ℕ, ⋃ m : ℕ, {ω | σ.counts (g.t (ℓ - 1)) ω a = n} ∩
        {ω | σ.counts (g.t ℓ) ω a = n + m} ∩
        {ω | (m : ℝ) * (∫ y, Real.log (G.rnDeriv ρ y).toReal ∂G + εH) + b <
          ∑ i ∈ range m, Real.log (G.rnDeriv ρ (ω.2 a (n + i))).toReal} := ⟨_, fun _ ↦ rfl⟩
  have hQA₂ : ∀ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) →
      Q (A₂ ρ) ≤ ENNReal.ofReal x := fun ρ hρ ↦ by
    obtain ⟨-, ⟨l, hl⟩⟩ := hD ρ hρ
    have hf : Measurable fun y ↦ Real.log (G.rnDeriv ρ y).toReal :=
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.log
    have hAm : MeasurableSet (A₂ ρ) := by
      rw [hA₂]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦
        ((hN₀m (measurableSet_singleton n)).inter (hN₁m (measurableSet_singleton (n + m)))).inter
          (measurableSet_lt measurable_const
            (Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (hstack (n + i))))
    set B := {y : ℕ → ℝ | ∃ m : ℕ,
      (m : ℝ) * (∫ y, Real.log (G.rnDeriv ρ y).toReal ∂G + εH) + b <
        ∑ i ∈ range m, Real.log (G.rnDeriv ρ (y i)).toReal} with hB
    have hBm : MeasurableSet B := by
      have : B = ⋃ m : ℕ, {y : ℕ → ℝ |
          (m : ℝ) * (∫ y, Real.log (G.rnDeriv ρ y).toReal ∂G + εH) + b <
            ∑ i ∈ range m, Real.log (G.rnDeriv ρ (y i)).toReal} := by
        ext y
        simp [hB]
      rw [this]
      exact MeasurableSet.iUnion fun m ↦ measurableSet_lt measurable_const
        (Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i))
    rw [hQ, Measure.map_apply hΦm hAm]
    refine (measure_mono (t :=Prod.snd ⁻¹' B) fun p hp ↦ ?_).trans ?_
    · rw [Set.mem_preimage, hA₂, Set.mem_iUnion] at hp
      obtain ⟨n, hp⟩ := hp
      rw [Set.mem_iUnion] at hp
      obtain ⟨m, ⟨hn, -⟩, hsum⟩ := hp
      simp only [Set.mem_ofPred_eq, hcount] at hn
      subst hn
      refine ⟨m, hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
      rw [hval₂ p i]
    · rw [← Measure.map_apply measurable_snd hBm, Measure.map_snd_prod, measure_univ, one_smul]
      exact measure_exists_mul_add_lt_sum_comp_le
        (iIndepFun_infinitePi (P := fun _ : ℕ ↦ G) (X := fun _ y ↦ y) fun _ ↦ measurable_id)
        (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
        hf hD₀ hl hεH hb0.le
  -- `T_bᶜ` is covered by the four events
  have hcover : {ω | ∃ ρ : Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) ∧
      ((σ.counts (g.t (ℓ - 1)) ω a : ℝ) * ((klDiv (ν a) ρ).toReal + εH) + b < S₁ ρ ω ∨
        ((σ.counts (g.t ℓ) ω a : ℝ) - σ.counts (g.t (ℓ - 1)) ω a) *
            ((klDiv G ρ).toReal + εH) + b < S₂ ρ ω)} ⊆
      (A₁ (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0) ∪
        A₂ (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0)) ∪
      (A₁ (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1) ∪
        A₂ (ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)) := by
    rintro ω ⟨ρ, hρ, h⟩
    have hcov : ω ∈ A₁ ρ ∪ A₂ ρ := by
      rcases h with h | h
      · left
        rw [hS₁, hKL₁ ρ hρ] at h
        rw [hA₁, Set.mem_iUnion]
        exact ⟨_, rfl, h⟩
      · right
        have hle : σ.counts (g.t (ℓ - 1)) ω a ≤ σ.counts (g.t ℓ) ω a :=
          PriorStrategy.state_fst_mono σ ω (g.strictMono.monotone (Nat.sub_le ℓ 1)) a
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
        rw [hS₂, hKL₂ ρ hρ, hm, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
          Nat.cast_add, add_sub_cancel_left] at h
        rw [hA₂, Set.mem_iUnion]
        refine ⟨_, Set.mem_iUnion.mpr ⟨m, ⟨rfl, hm⟩, h⟩⟩
    rcases hρ with rfl | rfl
    · exact Or.inl hcov
    · exact Or.inr hcov
  have hρm : ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 =
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 =
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1 := Or.inl rfl
  have hρp : ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1 =
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1 =
      ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1 := Or.inr rfl
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add (hQA₁ _ hρm) (hQA₂ _ hρm)))
    ((measure_union_le _ _).trans (add_le_add (hQA₁ _ hρp) (hQA₂ _ hρp)))).trans_eq ?_
  rw [← ENNReal.ofReal_add hx0 hx0, ← ENNReal.ofReal_add (by positivity) (by positivity), hx]
  congr 1
  ring

end Incognita.P000
