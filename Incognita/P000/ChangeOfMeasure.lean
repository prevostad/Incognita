/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.TypicalValues
public import Incognita.TransferBandits.SourceLaw
public import LMLExplore.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-! # P000, `lem:com`: the change of measure on the stack

Proof of the frozen statement `Incognita.Statements.P000.change_of_measure_stack`
[INC-P000, Lemma `lem:com`], with exactly its type.

The point of the source space is `ω = (U, X)`. Write `R(ω, z)` for the point `ω` in which the
stack of `a` is replaced by `z : ℕ → ℝ`; for a law `μ'` of the stack of `a`, the image of
`P_ν ⊗ μ'` by `R` is the law of `(U, X)` when the stack of `a` has the law `μ'`
(`Incognita.P000.prod_infinitePi_update_eq_map`). Then:
* `P_ρ` is this image for `μ' = ρ^⊗ℕ`;
* on `{N_a(t_(ℓ-1)) = n}` (an event of the tilted point and of the untilted one alike), `𝐐` is this
  image for `μ' = ν_a^⊗n ⊗ G^⊗ℕ` (`Incognita.P000.map_splice_infinitePi`, `map_tilt_eq`);
* on `{N_a(t_ℓ) = M}`, the events of `𝓗_ℓ` read only the first `M` values of the stack of `a`
  (`PriorStrategy.state_eq_of_eqOn_box`), and on these values the law `ν_a^⊗n ⊗ G^⊗(M-n)` has the
  density `∏ (dν_a/dρ) ∏ (dG/dρ)` with respect to `ρ^⊗M` (`ν_a ≪ ρ`, `G ≪ ρ`:
  `Incognita.P000.boundary_tilts_mix`), whose product with `e^(-𝓛^ρ)` is at most `1`.
Summing over the values `(n, M)` gives (i). For (ii), the tilted point has the same randomisation
and the same first `t_(ℓ-1)` rounds as the untilted one.

The hypotheses on the learner (`hb`, `hc`, `hσ`), `K ≥ 2` beyond its use in `boundary_tilts_mix`,
the mean of `G` beyond the same use, and `ℓ ≥ 2` are not used: the change of measure holds for
every strategy of the prior game and every rank.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Incognita.BatchedBandits Incognita.TransferBandits

namespace Incognita.P000

/-- The stack `x` up to the index `n` (excluded), followed by the sequence `y`, is distributed as
`μ₁^⊗n ⊗ μ₂^⊗ℕ` when `x ∼ μ₁^⊗ℕ` and `y ∼ μ₂^⊗ℕ` are independent. -/
lemma map_splice_infinitePi (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (n : ℕ) :
    ((Measure.infinitePi fun _ : ℕ ↦ μ₁).prod (Measure.infinitePi fun _ : ℕ ↦ μ₂)).map
        (fun q k ↦ if k < n then q.1 k else q.2 (k - n)) =
      Measure.infinitePi fun k ↦ if k < n then μ₁ else μ₂ := by
  have : ∀ k, IsProbabilityMeasure (if k < n then μ₁ else μ₂) := fun k ↦ by
    split_ifs <;> infer_instance
  have hm : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ if k < n then q.1 k else q.2 (k - n) :=
    measurable_pi_iff.2 fun k ↦ by
      by_cases hk : k < n
      · simp only [hk, ite_true]
        fun_prop
      · simp only [hk, ite_false]
        fun_prop
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : (fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦ if k < n then q.1 k else q.2 (k - n)) ⁻¹'
      (s : Set ℕ).pi t = ((s.filter (· < n) : Finset ℕ) : Set ℕ).pi t ×ˢ
        (((s.filter fun k ↦ ¬ k < n).image (· - n) : Finset ℕ) : Set ℕ).pi
          (fun i ↦ t (i + n)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      Finset.mem_image]
    refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun h k hk ↦ ?_⟩
    · simpa [hk.2] using h k hk.1
    · rintro i ⟨k, ⟨hks, hkn⟩, rfl⟩
      simpa [hkn, Nat.sub_add_cancel (not_lt.1 hkn)] using h k hks
    · by_cases hkn : k < n
      · simpa [hkn] using h.1 k ⟨hk, hkn⟩
      · simpa [hkn, Nat.sub_add_cancel (not_lt.1 hkn)] using h.2 (k - n) ⟨k, ⟨hk, hkn⟩, rfl⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ ht i,
    Measure.infinitePi_pi _ fun i _ ↦ ht (i + n), Finset.prod_image fun i hi j hj hij ↦ by
      have := (Finset.mem_filter.1 hi).2
      have := (Finset.mem_filter.1 hj).2
      omega]
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun k ↦ k < n)]
  congr 1
  · exact Finset.prod_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_filter.1 hk).2]
  · exact Finset.prod_congr rfl fun k hk ↦ by
      rw [ite_eq_right (Finset.mem_filter.1 hk).2,
        Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hk).2)]

section Update

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- The law of the source point when the stack of `a` has the law `μ'` (the other stacks and the
randomisation as under `P_ν`) is the image of `P_ν ⊗ μ'` by the map that puts the second
component in place of the stack of `a`. -/
lemma prod_infinitePi_update_eq_map (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α)
    (μ' : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ'] :
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi (Function.update (fun c ↦ Measure.infinitePi fun _ : ℕ ↦ ν c) a μ')) =
      ((sourceMeasure ν).prod μ').map fun p ↦ (p.1.1, Function.update p.1.2 a p.2) := by
  rw [Measure.infinitePi_update, sourceMeasure]
  conv_lhs =>
    rw [← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))]
  rw [Measure.map_prod_map _ _ measurable_id measurable_update', ← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- On the event `{N_a(t_(ℓ-1)) = n}`, the tilted point is the untilted one in which the stack of
`a` is spliced at the fixed index `n`: the image of `P_ν ⊗ G^⊗ℕ` by this splice is the law of the
source point when the stack of `a` has the law `ν_a^⊗n ⊗ G^⊗ℕ`. -/
lemma map_tilt_eq (ν : Kernel α ℝ) [IsMarkovKernel ν] (a : α) (G : Measure ℝ)
    [IsProbabilityMeasure G] (n : ℕ) :
    ((sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ G)).map
        (fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
          if k < n then p.1.2 a k else p.2 (k - n))) =
      ((sourceMeasure ν).prod (Measure.infinitePi fun k : ℕ ↦ if k < n then ν a else G)).map
        fun p ↦ (p.1.1, Function.update p.1.2 a p.2) := by
  have hP : sourceMeasure ν = ((sourceMeasure ν).prod
      (Measure.infinitePi fun _ : ℕ ↦ ν a)).map fun p ↦ (p.1.1, Function.update p.1.2 a p.2) := by
    rw [← prod_infinitePi_update_eq_map, Function.update_eq_self]
    rfl
  have hR : Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a p.2) :=
    measurable_fst.fst.prodMk (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))
  have hspl : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦
      if k < n then q.1 k else q.2 (k - n) :=
    measurable_pi_iff.2 fun k ↦ by
      by_cases hk : k < n
      · simp only [hk, ite_true]
        fun_prop
      · simp only [hk, ite_false]
        fun_prop
  have hT : Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a
      fun k ↦ if k < n then p.1.2 a k else p.2 (k - n)) := by
    refine measurable_fst.fst.prodMk (measurable_update'.comp (measurable_fst.snd.prodMk ?_))
    exact hspl.comp (Measurable.prodMk (by fun_prop) measurable_snd)
  rw [← map_splice_infinitePi (ν a) G n]
  conv_lhs => rw [hP, ← Measure.map_id (μ := Measure.infinitePi fun _ : ℕ ↦ G)]
  conv_rhs => rw [← Measure.map_id (μ := sourceMeasure ν)]
  rw [Measure.map_prod_map _ _ hR measurable_id, Measure.map_map hT (hR.prodMap measurable_id),
    Measure.map_prod_map _ _ measurable_id hspl, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap hspl) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map hR ((measurable_id.prodMap hspl).comp MeasurableEquiv.prodAssoc.measurable)]
  congr 1
  funext p
  simp [MeasurableEquiv.prodAssoc, Function.update_idem]

end Update

/-- The pointwise bound behind the change of measure: for densities `x_i < ∞`,
`(∏ x_i) e^(-∑ log x_i) ≤ 1` (`log` of the real part, `log 0 = 0`). -/
lemma prod_mul_ofReal_exp_neg_sum_log_le_one {ι : Type*} (s : Finset ι) {x : ι → ℝ≥0∞}
    (hx : ∀ i ∈ s, x i < ∞) :
    (∏ i ∈ s, x i) * ENNReal.ofReal (Real.exp (-∑ i ∈ s, Real.log (x i).toReal)) ≤ 1 := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one fun i hi ↦ ?_
  rcases eq_or_ne (x i) 0 with h0 | h0
  · simp [h0]
  have hpos : 0 < (x i).toReal := ENNReal.toReal_pos h0 (hx i hi).ne
  rw [Real.exp_neg, Real.exp_log hpos, ← ENNReal.ofReal_toReal (hx i hi).ne,
    ← ENNReal.ofReal_mul hpos.le, ENNReal.toReal_ofReal hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one]


/-- [INC-P000, Lemma `lem:com`] For a strategy `σ` of the prior game, `ν ∈ 𝒫`, a sub-optimal arm
`a`, a boundary tilt `G` of `ν_a`, `s ∈ (0, 1)`, `ρ ∈ {ρ⁻, ρ⁺}` and `ℓ`: (i) for `F ∈ 𝓗_ℓ`,
`E_𝐐[1_F e^(-𝓛^ρ)] ≤ P_ρ(F)`; (ii) for `F ∈ 𝓗_(ℓ-1)`, `𝐐(F) = P_ν(F)`. The hypotheses on the
learner (`hb`, `hc`, `hσ`) and `ℓ ≥ 2` are not used. -/
theorem change_of_measure_stack {α : Type*}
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
        Real.log (G.rnDeriv ρ (ω.2 a j)).toReal) :
    -- (i) for `ρ ∈ {ρ⁻, ρ⁺}` and `F ∈ 𝓗_ℓ`, `E_𝐐[1_F e^(-𝓛^ρ)] ≤ P_ρ(F)`
    (∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      ∀ F : Set (Incognita.TransferBandits.SourceSpace α),
        @MeasurableSet _ (σ.histSigma (g.t ℓ)) F →
        ∫⁻ ω in F, ENNReal.ofReal (Real.exp (-(S₁ ρ ω + S₂ ρ ω))) ∂Q ≤
          Incognita.TransferBandits.sourceMeasure
            (ProbabilityTheory.Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ)) F) ∧
    -- (ii) for `F ∈ 𝓗_(ℓ-1)`, `𝐐(F) = P_ν(F)`
    ∀ F : Set (Incognita.TransferBandits.SourceSpace α),
      @MeasurableSet _ (σ.histSigma (g.t (ℓ - 1))) F →
      Q F = Incognita.TransferBandits.sourceMeasure ν F := by
  have hGprob : IsProbabilityMeasure G := hG.1
  obtain ⟨-, ⟨_, hD'⟩, -⟩ := boundary_tilts_mix hK ν hν ha G hG hGmean hGtilt hs
  -- the tilting map `T`, and the counts of `a` at `t_(ℓ-1)` and `t_ℓ`
  obtain ⟨T, hT⟩ : ∃ T : SourceSpace α × (ℕ → ℝ) → SourceSpace α,
      T = fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
        else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a)) := ⟨_, rfl⟩
  rw [← hT] at hQ
  have hTm : Measurable T := hT ▸ measurable_tilt σ a (g.t (ℓ - 1))
  have hle : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
  have hhist : ∀ r, σ.histSigma r ≤ (inferInstance : MeasurableSpace (SourceSpace α)) :=
    fun r ↦ (measurable_fst.prodMk (σ.measurable_state r).snd).comap_le
  have hN₀m : Measurable fun ω : SourceSpace α ↦ σ.counts (g.t (ℓ - 1)) ω a :=
    (measurable_pi_apply a).comp (σ.measurable_state _).fst
  have hN₁m : Measurable fun ω : SourceSpace α ↦ σ.counts (g.t ℓ) ω a :=
    (measurable_pi_apply a).comp (σ.measurable_state _).fst
  -- the first `t_(ℓ-1)` rounds on the tilted point are those on the untilted one
  have hstate : ∀ p, σ.state (T p) (g.t (ℓ - 1)) = σ.state p.1 (g.t (ℓ - 1)) := fun p ↦ by
    refine (PriorStrategy.state_eq_of_eqOn_box σ (n := (σ.state p.1 (g.t (ℓ - 1))).1)
      (ω := p.1) (ω' := T p) (by simp [hT]) (fun c j hj ↦ ?_) (g.t (ℓ - 1)) fun _ ↦ le_rfl).symm
    by_cases hc : c = a
    · subst hc
      simp [hT, PriorStrategy.counts, hj]
    · simp [hT, Function.update_of_ne hc]
  refine ⟨fun ρ hρ F hF ↦ ?_, fun F hF ↦ ?_⟩
  swap
  · -- (ii)
    have hFm : MeasurableSet F := hhist _ _ hF
    rw [hQ, Measure.map_apply hTm hFm]
    have hpre : T ⁻¹' F = F ×ˢ Set.univ := by
      obtain ⟨S, -, rfl⟩ := hF
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hstate]
      simp [hT]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  -- (i)
  obtain ⟨hνρ, hGρ, -⟩ := hD' ρ hρ
  have hρprob : IsProbabilityMeasure ρ := by
    rcases hρ with rfl | rfl
    · exact (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs.1.le hs.2.le).1.1
    · exact (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs.1.le hs.2.le).1.1
  -- `R ω z`: the point `ω` with the stack of `a` replaced by `z`; `P_ρ` is the image of
  -- `P_ν ⊗ ρ^⊗ℕ` by `R`
  have hR : Measurable fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a p.2) :=
    measurable_fst.fst.prodMk (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))
  have hPρ : sourceMeasure (Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ)) =
      ((sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ ρ)).map
        fun p ↦ (p.1.1, Function.update p.1.2 a p.2) := by
    rw [← prod_infinitePi_update_eq_map, sourceMeasure]
    congr 2
    funext c
    rcases eq_or_ne c a with rfl | hc
    · simp [Kernel.ofFunOfCountable]
    · simp [Kernel.ofFunOfCountable, Function.update_of_ne hc]
  have hFm : MeasurableSet F := hhist _ _ hF
  obtain ⟨S, -, rfl⟩ := hF
  -- the events `E (n, M) = F ∩ {N_a(t_(ℓ-1)) = n} ∩ {N_a(t_ℓ) = M}`
  obtain ⟨E, hE⟩ : ∃ E : ℕ × ℕ → Set (SourceSpace α), E = fun q ↦
      (fun ω ↦ (ω.1, (σ.state ω (g.t ℓ)).2)) ⁻¹' S ∩
        {ω | σ.counts (g.t (ℓ - 1)) ω a = q.1} ∩ {ω | σ.counts (g.t ℓ) ω a = q.2} := ⟨_, rfl⟩
  have hEm : ∀ q, MeasurableSet (E q) := fun q ↦ hE ▸
    (hFm.inter (hN₀m (measurableSet_singleton q.1))).inter (hN₁m (measurableSet_singleton q.2))
  have hEd : Pairwise (Function.onFun Disjoint E) := fun q q' hqq' ↦ by
    rw [hE]
    exact Set.disjoint_left.2 fun ω h h' ↦
      hqq' (Prod.ext (h.1.2.symm.trans h'.1.2) (h.2.symm.trans h'.2))
  have hFU : (fun ω ↦ (ω.1, (σ.state ω (g.t ℓ)).2)) ⁻¹' S = ⋃ q, E q := by
    ext ω
    rw [hE]
    exact ⟨fun h ↦ Set.mem_iUnion.2 ⟨(σ.counts (g.t (ℓ - 1)) ω a, σ.counts (g.t ℓ) ω a),
      ⟨⟨h, rfl⟩, rfl⟩⟩, fun h ↦ (Set.mem_iUnion.1 h).choose_spec.1.1⟩
  rw [hFU, lintegral_iUnion hEm hEd, measure_iUnion hEd hEm]
  refine tsum_le_tsum fun q ↦ ?_
  obtain ⟨n, M⟩ := q
  -- membership in `E (n, M)` only reads the randomisation and the box of `M` values of `a`
  have hbox : ∀ ω₁ ω₂ : SourceSpace α, ω₁.1 = ω₂.1 →
      (∀ c j, (c = a → j < M) → ω₁.2 c j = ω₂.2 c j) → ω₁ ∈ E (n, M) → ω₂ ∈ E (n, M) := by
    intro ω₁ ω₂ h1 h2 hω
    rw [hE] at hω ⊢
    obtain ⟨⟨hF1, h01⟩, h11⟩ := hω
    have key : ∀ r ≤ g.t ℓ, σ.state ω₁ r = σ.state ω₂ r := fun r hr ↦
      PriorStrategy.state_eq_of_eqOn_box σ (n := (σ.state ω₁ (g.t ℓ)).1) h1
        (fun c j hj ↦ h2 c j fun hc ↦ by
          subst hc
          exact hj.trans_eq h11) r
        fun c ↦ PriorStrategy.state_fst_mono σ ω₁ hr c
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (ω₂.1, (σ.state ω₂ (g.t ℓ)).2) ∈ S
      rw [← h1, ← key _ le_rfl]
      exact hF1
    · change (σ.state ω₂ (g.t (ℓ - 1))).1 a = n
      rw [← key _ hle]
      exact h01
    · change (σ.state ω₂ (g.t ℓ)).1 a = M
      rw [← key _ le_rfl]
      exact h11
  by_cases hnM : n ≤ M
  swap
  · have h0 : E (n, M) = ∅ := by
      rw [hE]
      ext ω
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h0⟩, h1⟩
      have h0' : (σ.state ω (g.t (ℓ - 1))).1 a = n := h0
      have h1' : (σ.state ω (g.t ℓ)).1 a = M := h1
      exact hnM (h0' ▸ h1' ▸ PriorStrategy.state_fst_mono σ ω hle a)
    simp [h0]
  -- the laws `λ_k` of the stack of `a` under `𝐐` on `{N_a(t_(ℓ-1)) = n}`, and the integrand
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → Measure ℝ, lam = fun k ↦ if k < n then ν a else G :=
    ⟨_, rfl⟩
  have hlamP : ∀ k, IsProbabilityMeasure (lam k) := fun k ↦ by
    rw [hlam]
    dsimp only
    split_ifs <;> infer_instance
  have hlamρ : ∀ k, lam k ≪ ρ := fun k ↦ by
    rw [hlam]
    dsimp only
    split_ifs
    exacts [hνρ, hGρ]
  obtain ⟨f', hf'⟩ : ∃ f' : (Fin M → ℝ) → ℝ≥0∞, f' = fun w ↦
      ENNReal.ofReal (Real.exp (-∑ j : Fin M, Real.log ((lam j).rnDeriv ρ (w j)).toReal)) :=
    ⟨_, rfl⟩
  have hf'm : Measurable f' := hf' ▸ ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (Finset.measurable_sum _ fun j _ ↦
      (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply j) |>.ennreal_toReal.log).neg)
  have hfm : Measurable fun z : ℕ → ℝ ↦ f' fun i ↦ z i := by fun_prop
  have hfa : Measurable fun ω : SourceSpace α ↦ f' fun i ↦ ω.2 a i := by fun_prop
  -- step 1: on `E (n, M)`, `e^(-𝓛^ρ)` is `f'` of the first `M` values of the stack of `a`
  have h1 : ∫⁻ ω in E (n, M), ENNReal.ofReal (Real.exp (-(S₁ ρ ω + S₂ ρ ω))) ∂Q =
      ∫⁻ ω in E (n, M), f' (fun i ↦ ω.2 a i) ∂Q := by
    refine setLIntegral_congr_fun (hEm _) fun ω hω ↦ ?_
    rw [hE] at hω
    obtain ⟨⟨-, h0⟩, h1⟩ := hω
    have h0' : σ.counts (g.t (ℓ - 1)) ω a = n := h0
    have h1' : σ.counts (g.t ℓ) ω a = M := h1
    rw [hS₁, hS₂, h0', h1', hf']
    beta_reduce
    rw [← Finset.sum_range
      (fun j ↦ Real.log ((lam j).rnDeriv ρ (ω.2 a j)).toReal),
      ← Finset.sum_range_add_sum_Ico _ hnM]
    congr 4
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hlam]
        dsimp only
        rw [ite_eq_left (Finset.mem_range.1 hj)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hlam]
        dsimp only
        rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hj).1)]
  -- step 2: on `E (n, M)`, the tilted point is spliced at the fixed index `n`
  obtain ⟨Tn, hTn⟩ : ∃ Tn : SourceSpace α × (ℕ → ℝ) → SourceSpace α,
      Tn = fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < n then p.1.2 a k else p.2 (k - n)) := ⟨_, rfl⟩
  have hTnm : Measurable Tn := by
    have hspl : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun k ↦
        if k < n then q.1 k else q.2 (k - n) :=
      measurable_pi_iff.2 fun k ↦ by
        by_cases hk : k < n
        · simp only [hk, ite_true]
          fun_prop
        · simp only [hk, ite_false]
          fun_prop
    rw [hTn]
    refine measurable_fst.fst.prodMk (measurable_update'.comp (measurable_fst.snd.prodMk ?_))
    exact hspl.comp (Measurable.prodMk (by fun_prop) measurable_snd)
  have hTTn : ∀ p, T p ∈ E (n, M) ∨ Tn p ∈ E (n, M) → T p = Tn p := by
    intro p hp
    have hcn : σ.counts (g.t (ℓ - 1)) p.1 a = n := by
      rcases hp with hp | hp
      · rw [hE] at hp
        have h0 : σ.counts (g.t (ℓ - 1)) (T p) a = n := hp.1.2
        rwa [PriorStrategy.counts, hstate] at h0
      · have hst := PriorStrategy.state_eq_of_eqOn_box σ
          (n := (σ.state (Tn p) (g.t (ℓ - 1))).1) (ω := Tn p) (ω' := p.1) (by simp [hTn])
          (fun c j hj ↦ ?_) (g.t (ℓ - 1)) fun _ ↦ le_rfl
        · rw [hE] at hp
          have h0 : σ.counts (g.t (ℓ - 1)) (Tn p) a = n := hp.1.2
          rwa [PriorStrategy.counts, hst] at h0
        · by_cases hc : c = a
          · subst hc
            rw [hE] at hp
            have h0 : (σ.state (Tn p) (g.t (ℓ - 1))).1 c = n := hp.1.2
            simp [hTn, h0 ▸ hj]
          · simp [hTn, Function.update_of_ne hc]
    rw [hT, hTn]
    simp only [hcn]
  have hpre : T ⁻¹' E (n, M) = Tn ⁻¹' E (n, M) := by
    ext p
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change Tn p ∈ E (n, M)
      rw [← hTTn p (Or.inl h)]
      exact h
    · change T p ∈ E (n, M)
      rw [hTTn p (Or.inr h)]
      exact h
  rw [h1]
  calc ∫⁻ ω in E (n, M), f' (fun i ↦ ω.2 a i) ∂Q
      = ∫⁻ p in T ⁻¹' E (n, M), f' (fun i ↦ (T p).2 a i)
          ∂(sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ G) := by
        rw [hQ, setLIntegral_map (hEm _) hfa hTm]
    _ = ∫⁻ p in Tn ⁻¹' E (n, M), f' (fun i ↦ (Tn p).2 a i)
          ∂(sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ G) := by
        rw [← hpre]
        exact setLIntegral_congr_fun (hTm (hEm _)) fun p hp ↦ by rw [hTTn p (Or.inl hp)]
    _ = ∫⁻ ω in E (n, M), f' (fun i ↦ ω.2 a i)
          ∂((sourceMeasure ν).prod (Measure.infinitePi lam)).map
            fun p ↦ (p.1.1, Function.update p.1.2 a p.2) := by
        rw [← setLIntegral_map (hEm _) hfa hTnm, hTn, hlam, map_tilt_eq]
    _ = ∫⁻ p in (fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a p.2)) ⁻¹'
          E (n, M), f' (fun i ↦ p.2 i) ∂(sourceMeasure ν).prod (Measure.infinitePi lam) := by
        rw [setLIntegral_map (hEm _) hfa hR]
        simp only [Function.update_self]
    _ ≤ ((sourceMeasure ν).prod (Measure.infinitePi fun _ : ℕ ↦ ρ))
          ((fun p : SourceSpace α × (ℕ → ℝ) ↦ (p.1.1, Function.update p.1.2 a p.2)) ⁻¹'
            E (n, M)) := by
        -- step 3: Fubini, and the change of measure on the first `M` values of the stack of `a`
        rw [← lintegral_indicator (hR (hEm _)),
          lintegral_prod _ (Measurable.indicator (f := fun p : SourceSpace α × (ℕ → ℝ) ↦
            f' fun i ↦ p.2 i) (by fun_prop) (hR (hEm _))).aemeasurable,
          Measure.prod_apply (hR (hEm _))]
        refine lintegral_mono fun ω ↦ ?_
        obtain ⟨ext, hext⟩ : ∃ ext : (Fin M → ℝ) → ℕ → ℝ,
            ext = fun w k ↦ if h : k < M then w ⟨k, h⟩ else 0 := ⟨_, rfl⟩
        have hextm : Measurable ext := by
          rw [hext]
          refine measurable_pi_iff.2 fun k ↦ ?_
          by_cases hk : k < M
          · simp only [hk, dite_true]
            exact measurable_pi_apply _
          · simp only [hk, dite_false]
            exact measurable_const
        obtain ⟨A', hA'⟩ : ∃ A' : Set (Fin M → ℝ), A' =
            (fun w ↦ ((ω.1, Function.update ω.2 a (ext w)) : SourceSpace α)) ⁻¹' E (n, M) :=
          ⟨_, rfl⟩
        have hA'm : MeasurableSet A' :=
          hA' ▸ (measurable_const.prodMk ((measurable_update ω.2).comp hextm)) (hEm _)
        have hinit : Measurable fun z : ℕ → ℝ ↦ fun i : Fin M ↦ z i := by fun_prop
        have hA : Prod.mk ω ⁻¹' ((fun p : SourceSpace α × (ℕ → ℝ) ↦
            (p.1.1, Function.update p.1.2 a p.2)) ⁻¹' E (n, M)) =
            (fun z : ℕ → ℝ ↦ fun i : Fin M ↦ z i) ⁻¹' A' := by
          have hagree : ∀ z : ℕ → ℝ, ∀ c j, (c = a → j < M) →
              Function.update ω.2 a z c j =
                Function.update ω.2 a (ext fun i : Fin M ↦ z i) c j := by
            intro z c j hcj
            rcases eq_or_ne c a with rfl | hc
            · simp [hext, hcj rfl]
            · simp [Function.update_of_ne hc]
          ext z
          rw [hA']
          exact ⟨fun h ↦ hbox (ω.1, Function.update ω.2 a z)
              (ω.1, Function.update ω.2 a (ext fun i : Fin M ↦ z i)) rfl (hagree z) h,
            fun h ↦ hbox (ω.1, Function.update ω.2 a (ext fun i : Fin M ↦ z i))
              (ω.1, Function.update ω.2 a z) rfl (fun c j hcj ↦ (hagree z c j hcj).symm) h⟩
        have hmap : ∀ μs : ℕ → Measure ℝ, (∀ k, IsProbabilityMeasure (μs k)) →
            (Measure.infinitePi μs).map (fun z : ℕ → ℝ ↦ fun i : Fin M ↦ z i) =
              Measure.pi fun i : Fin M ↦ μs i := fun μs _ ↦ by
          rw [Measure.map_infinitePi_infinitePi_of_inj (f := (Fin.val : Fin M → ℕ))
            Fin.val_injective, Measure.infinitePi_eq_pi]
        have hind : ∀ y : ℕ → ℝ, ((fun p : SourceSpace α × (ℕ → ℝ) ↦
            (p.1.1, Function.update p.1.2 a p.2)) ⁻¹' E (n, M)).indicator
              (fun p ↦ f' fun i ↦ p.2 i) (ω, y) =
            (Prod.mk ω ⁻¹' ((fun p : SourceSpace α × (ℕ → ℝ) ↦
              (p.1.1, Function.update p.1.2 a p.2)) ⁻¹' E (n, M))).indicator
                (fun z ↦ f' fun i ↦ z i) y := fun y ↦ rfl
        rw [lintegral_congr hind, lintegral_indicator (measurable_prodMk_left (hR (hEm _))), hA,
          ← setLIntegral_map hA'm hf'm hinit, ← Measure.map_apply hinit hA'm, hmap lam hlamP,
          hmap _ fun _ ↦ hρprob]
        -- the law of the first `M` values under `𝐐` has a density with respect to `ρ^⊗M`
        have hw : ∀ i : Fin M, lam i = ρ.withDensity ((lam i).rnDeriv ρ) := fun i ↦
          (Measure.withDensity_rnDeriv_eq _ _ (hlamρ i)).symm
        have : ∀ i : Fin M, SigmaFinite (ρ.withDensity ((lam i).rnDeriv ρ)) := fun i ↦ by
          rw [← hw i]
          infer_instance
        have hpi : Measure.pi (fun i : Fin M ↦ lam i) =
            (Measure.pi fun _ : Fin M ↦ ρ).withDensity
              fun w ↦ ∏ i : Fin M, (lam i).rnDeriv ρ (w i) := by
          conv_lhs => rw [show (fun i : Fin M ↦ lam i) =
            fun i : Fin M ↦ ρ.withDensity ((lam i).rnDeriv ρ) from funext hw]
          exact TauCeti.pi_withDensity (fun _ ↦ ρ) fun i ↦ Measure.measurable_rnDeriv _ _
        have hDm : Measurable fun w : Fin M → ℝ ↦ ∏ i : Fin M, (lam i).rnDeriv ρ (w i) :=
          Finset.measurable_prod _ fun i _ ↦
            (Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply i)
        have hfin : ∀ᵐ w ∂(Measure.pi fun _ : Fin M ↦ ρ), ∀ i : Fin M,
            (lam i).rnDeriv ρ (w i) < ∞ :=
          ae_all_iff.2 fun i ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin M ↦ ρ) i).ae
            (Measure.rnDeriv_lt_top (lam i) ρ)
        rw [hpi, setLIntegral_withDensity_eq_setLIntegral_mul _ hDm hf'm hA'm, ← setLIntegral_one]
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hfin] with w hw
        rw [Pi.mul_apply, hf']
        exact prod_mul_ofReal_exp_neg_sum_log_le_one _ fun i _ ↦ hw i
    _ = _ := by rw [hPρ, Measure.map_apply hR (hEm _)]

end Incognita.P000
