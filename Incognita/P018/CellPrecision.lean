/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ModelContinuity
public import Incognita.TransferBandits.EvidenceSchedule
public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.MapSequence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TauCeti.InformationTheory.KullbackLeibler.Variational
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete
import TauCeti.Topology.Order.Sublevel

/-! # P018, `lem:quant`: uniform approximation on the cells

The divergences of the laws on the dyadic cells increase to those of the laws on `[0, 1]`
(`klDiv_eq_iSup_cellLaw`). For a family of laws with finite and continuous divergences on a compact
space of parameters, both claims of the lemma follow from the compactness of the space.

## Main statements

* `klDiv_eq_iSup_cellLaw`: Step 1 of the proof of [INC-P018, lem:quant].
* `eventually_klDiv_le_klDiv_add` (claim (a)) and `eventually_mem_of_cellLaw_close` (claim (b)), for
  one family of laws.
* `cell_precision` [INC-P018, lem:quant]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-! ### The cells generate the Borel sets of the unit interval -/

/-- The cell of level `h` of a point is a function of its cell of level `h + 1`. -/
lemma exists_dyadicCell_eq_comp (h : ℕ) :
    ∃ F : Fin (2 ^ (h + 1)) → Fin (2 ^ h), dyadicCell h = F ∘ dyadicCell (h + 1) := by
  refine ⟨fun i ↦ ⟨i / 2, Nat.div_lt_of_lt_mul (i.isLt.trans_eq (pow_succ' 2 h))⟩,
    funext fun x ↦ ?_⟩
  have h1 : ⌈x * 2 ^ (h + 1)⌉₊ ≤ 2 * ⌈x * 2 ^ h⌉₊ := Nat.ceil_le.2 (by
    rw [pow_succ]; push_cast; linarith [Nat.le_ceil (x * 2 ^ h)])
  have h2 (hc : 1 ≤ ⌈x * 2 ^ h⌉₊) : 2 * (⌈x * 2 ^ h⌉₊ - 1) < ⌈x * 2 ^ (h + 1)⌉₊ :=
    Nat.lt_ceil.2 (by
      have := Nat.lt_ceil.1 (Nat.sub_one_lt_of_lt hc)
      rw [pow_succ]; push_cast at this ⊢; linarith)
  have h3 := Nat.one_le_two_pow (n := h)
  simp only [dyadicCell, Function.comp_apply, Fin.mk.injEq, pow_succ] at h1 h2 ⊢
  omega

/-- A point of `[0, 1]` is at distance at most `2^{-h}` from the left end of its cell. -/
lemma abs_sub_dyadicCell_div_le (h : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |((dyadicCell h x : ℕ) : ℝ) / 2 ^ h - x| ≤ (1 / 2) ^ h := by
  rcases hx.1.eq_or_lt with rfl | h0
  · simp
  have h1 := (dyadicCell_eq_iff ⟨h0, hx.2⟩ (dyadicCell h x)).1 rfl
  rw [add_div] at h1
  rw [abs_le, one_div_pow]
  constructor <;> linarith [h1.1, h1.2, show (0 : ℝ) < 1 / 2 ^ h by positivity]

/-- **The divergence on the cells increases to the divergence** [INC-P018, lem:quant, Step 1]: the
divergence of two laws on `[0, 1]` is the supremum over `h` of the divergences of their laws on the
cells of level `h`. -/
lemma klDiv_eq_iSup_cellLaw {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) :
    klDiv μ ν = ⨆ h, klDiv (cellLaw μ h) (cellLaw ν h) := by
  refine le_antisymm ?_ (iSup_le fun h ↦ klDiv_map_le μ ν (measurable_dyadicCell h))
  let π : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hπ : Measurable π := continuous_projIcc.measurable
  have hmap {ρ : Measure ℝ} (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) :
      (ρ.map π).map ((↑) : unitInterval → ℝ) = ρ := by
    rw [Measure.map_map measurable_subtypeVal hπ]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hρ] with x hx
    simp [π, Set.projIcc_of_mem zero_le_one hx]
  have hg (h : ℕ) : Measurable fun x : unitInterval ↦ dyadicCell h x :=
    (measurable_dyadicCell h).comp measurable_subtypeVal
  have hcell {ρ : Measure ℝ} (hρ : ∀ᵐ x ∂ρ, x ∈ Set.Icc (0 : ℝ) 1) (h : ℕ) :
      (ρ.map π).map (fun x : unitInterval ↦ dyadicCell h x) = cellLaw ρ h := by
    conv_rhs => rw [cellLaw, ← hmap hρ, Measure.map_map (measurable_dyadicCell h)
      measurable_subtypeVal]
    rfl
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hπ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hπ.aemeasurable).2 inferInstance
  calc klDiv μ ν
      = klDiv ((μ.map π).map ((↑) : unitInterval → ℝ)) ((ν.map π).map (↑)) := by
        rw [hmap hμ, hmap hν]
    _ ≤ klDiv (μ.map π) (ν.map π) := klDiv_map_le _ _ measurable_subtypeVal
    _ = ⨆ h, klDiv ((μ.map π).map fun x : unitInterval ↦ dyadicCell h x)
          ((ν.map π).map fun x : unitInterval ↦ dyadicCell h x) := by
        refine klDiv_eq_iSup_map hg (monotone_nat_of_le_succ fun h ↦ ?_)
          (le_antisymm (iSup_le fun h ↦ (hg h).comap_le) ?_)
        · obtain ⟨F, hF⟩ := exists_dyadicCell_eq_comp h
          rw [show (fun x : unitInterval ↦ dyadicCell h x) =
            F ∘ fun x : unitInterval ↦ dyadicCell (h + 1) x by rw [hF]; rfl,
            ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_of_finite F).comap_le
        · refine Measurable.comap_le (@measurable_of_tendsto_metrizable _ _ (_) _ _ _ _
            (fun h (x : unitInterval) ↦ ((dyadicCell h x : ℕ) : ℝ) / 2 ^ h) _ (fun h ↦ ?_)
            (tendsto_pi_nhds.2 fun x ↦ tendsto_iff_dist_tendsto_zero.2 ?_))
          · exact ((measurable_of_finite fun i : Fin (2 ^ h) ↦ ((i : ℕ) : ℝ) / 2 ^ h).comp
              (comap_measurable _)).mono (le_iSup (fun h ↦ MeasurableSpace.comap
                (fun x : unitInterval ↦ dyadicCell h x) inferInstance) h) le_rfl
          · exact squeeze_zero (fun _ ↦ dist_nonneg)
              (fun h ↦ abs_sub_dyadicCell_div_le h x.property)
              (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    _ = _ := by simp_rw [hcell hμ, hcell hν]

/-- The divergence on the cells is nondecreasing in the level. -/
lemma monotone_klDiv_cellLaw (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Monotone fun h ↦ klDiv (cellLaw μ h) (cellLaw ν h) := by
  refine monotone_nat_of_le_succ fun h ↦ ?_
  obtain ⟨F, hF⟩ := exists_dyadicCell_eq_comp h
  have h1 (ρ : Measure ℝ) : cellLaw ρ h = (cellLaw ρ (h + 1)).map F := by
    rw [cellLaw, cellLaw, Measure.map_map (measurable_of_finite F) (measurable_dyadicCell _), hF]
  rw [h1, h1]
  exact klDiv_map_le _ _ (measurable_of_finite F)

/-! ### Compactness -/

section Compactness

variable {X : Type*} [TopologicalSpace X]

lemma isOpen_setOf_lt_of_lowerSemicontinuous {f g : X → ℝ≥0∞} (hf : Continuous f)
    (hg : LowerSemicontinuous g) : IsOpen {x | f x < g x} := by
  simpa [Set.compl_ofPred] using
    (hg.isClosed_epigraph.preimage (continuous_id.prodMk hf)).isOpen_compl

/-- On a compact space, an increasing sequence of open sets that covers the space is eventually the
whole space. -/
lemma eventually_forall_mem_of_monotone [CompactSpace X] {V : ℕ → Set X} (hV : ∀ h, IsOpen (V h))
    (hmono : Monotone V) (hcov : ∀ x, ∃ h, x ∈ V h) : ∀ᶠ h in atTop, ∀ x, x ∈ V h := by
  obtain ⟨h₀, hh⟩ := isCompact_univ.elim_directed_cover V hV
    (fun x _ ↦ Set.mem_iUnion.2 (hcov x)) hmono.directed_le
  filter_upwards [eventually_ge_atTop h₀] with h hle x using hmono hle (hh (Set.mem_univ x))

end Compactness

/-! ### One family of laws -/

section Family

variable {Θ : Type*} [TopologicalSpace Θ] {κ : Θ → Measure ℝ} [∀ θ, IsProbabilityMeasure (κ θ)]

/-- Laws at `ℓ₁` distance at most `0` on a finite type are equal. -/
lemma eq_of_sum_abs_measureReal_le_zero {n : ℕ} {p q : Measure (Fin n)} [IsFiniteMeasure p]
    [IsFiniteMeasure q] (h : ∑ i, |p.real {i} - q.real {i}| ≤ 0) : p = q := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).1
    (h.antisymm (Finset.sum_nonneg fun i _ ↦ abs_nonneg (p.real {i} - q.real {i})))
  exact Measure.ext_of_measureReal_singleton fun i ↦
    sub_eq_zero.1 (abs_eq_zero.1 (h1 i (Finset.mem_univ i)))

/-- The mass of a cell is continuous in the parameter. -/
lemma continuous_cellLaw_real (hfin : ∀ θ ϑ, klDiv (κ θ) (κ ϑ) ≠ ∞)
    (hcont : Continuous fun x : Θ × Θ ↦ klDiv (κ x.1) (κ x.2)) (h : ℕ) (i : Fin (2 ^ h)) :
    Continuous fun θ ↦ (cellLaw (κ θ) h).real {i} := by
  refine continuous_iff_continuousAt.2 fun θ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 := (tendsto_tvDist_of_continuous_klDiv (fun ϑ ↦ hfin ϑ θ)
    (hcont.comp (Continuous.prodMk_left θ))).div_const 2
  rw [zero_div] at h1
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun ϑ ↦ ?_) h1
  have hi : MeasurableSet ({i} : Set (Fin (2 ^ h))) := .singleton i
  have hm (ϑ : Θ) : (cellLaw (κ ϑ) h).real {i} = (κ ϑ).real (dyadicCell h ⁻¹' {i}) :=
    map_measureReal_apply (measurable_dyadicCell h) hi
  simp only [Real.dist_eq, hm]
  exact abs_measureReal_sub_measureReal_le_tvDist_div_two (by simp) (measurable_dyadicCell h hi)

/-- The law on the cells is continuous in the parameter, for the topology of weak convergence. -/
lemma continuous_cellLaw (hfin : ∀ θ ϑ, klDiv (κ θ) (κ ϑ) ≠ ∞)
    (hcont : Continuous fun x : Θ × Θ ↦ klDiv (κ x.1) (κ x.2)) (h : ℕ) :
    Continuous (Y := ProbabilityMeasure (Fin (2 ^ h)))
      fun θ ↦ ⟨cellLaw (κ θ) h, inferInstance⟩ := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun f ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, integral_fintype (Integrable.of_finite)]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_cellLaw_real hfin hcont h i).smul continuous_const

variable [CompactSpace Θ] {η : ℝ}

/-- **Claim (a) of [INC-P018, lem:quant]** for one family of laws. -/
lemma eventually_klDiv_le_klDiv_add (hsupp : ∀ θ, ∀ᵐ x ∂(κ θ), x ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ θ ϑ, klDiv (κ θ) (κ ϑ) ≠ ∞)
    (hcont : Continuous fun x : Θ × Θ ↦ klDiv (κ x.1) (κ x.2)) (hη : 0 < η) :
    ∀ᶠ h in atTop, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (θ' ϑ : Θ) (p : Measure (Fin (2 ^ h))),
      IsProbabilityMeasure p → ∑ i, |p.real {i} - (cellLaw (κ θ') h).real {i}| ≤ ρ →
        klDiv (κ θ') (κ ϑ) ≤ klDiv p (cellLaw (κ ϑ) h) + ENNReal.ofReal η := by
  have hη' : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  -- Step 2: the convergence is uniform
  have huni : ∀ᶠ h in atTop, ∀ x : Θ × Θ, x ∈ {x : Θ × Θ | klDiv (κ x.1) (κ x.2) <
      klDiv (cellLaw (κ x.1) h) (cellLaw (κ x.2) h) + ENNReal.ofReal η} := by
    refine eventually_forall_mem_of_monotone (fun h ↦ ?_) (fun h h' hle x hx ↦ ?_) fun x ↦ ?_
    · refine isOpen_setOf_lt_of_lowerSemicontinuous hcont
        (LowerSemicontinuous.add ?_ lowerSemicontinuous_const)
      exact TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (((continuous_cellLaw hfin hcont h).comp continuous_fst).prodMk
          ((continuous_cellLaw hfin hcont h).comp continuous_snd))
    · exact lt_of_lt_of_le hx (add_le_add_left (monotone_klDiv_cellLaw (κ x.1) (κ x.2) hle) _)
    · have h1 : klDiv (κ x.1) (κ x.2) <
          (⨆ h, klDiv (cellLaw (κ x.1) h) (cellLaw (κ x.2) h)) + ENNReal.ofReal η := by
        rw [← klDiv_eq_iSup_cellLaw (hsupp _) (hsupp _)]
        exact ENNReal.lt_add_right (hfin _ _) hη'.ne'
      rw [ENNReal.iSup_add] at h1
      exact lt_iSup_iff.1 h1
  -- Step 3: at a fixed level, compactness of the parameters and of the laws on the cells
  filter_upwards [huni] with h hh
  have hreal (i : Fin (2 ^ h)) := continuous_cellLaw_real hfin hcont h i
  obtain ⟨δ, hδ, h1⟩ := TauCeti.exists_pos_sublevel_subset_of_mem_nhdsSet
    (X := (Θ × Θ) × ProbabilityMeasure (Fin (2 ^ h)))
    (f := fun x ↦ ∑ i, |(x.2 : Measure (Fin (2 ^ h))).real {i} - (cellLaw (κ x.1.1) h).real {i}|)
    (A := {x | ∑ i, |(x.2 : Measure (Fin (2 ^ h))).real {i} -
      (cellLaw (κ x.1.1) h).real {i}| ≤ 0})
    (W := {x | klDiv (κ x.1.1) (κ x.1.2) <
      klDiv (x.2 : Measure (Fin (2 ^ h))) (cellLaw (κ x.1.2) h) + ENNReal.ofReal η})
    (continuous_finsetSum _ fun i _ ↦ (((NNReal.continuous_coe.comp
      (ProbabilityMeasure.continuous_iff_forall_continuous_singleton.1 continuous_id i)).comp
        continuous_snd).sub ((hreal i).comp (continuous_fst.comp continuous_fst))).abs)
    (fun x hx ↦ not_le.1 hx) ((isOpen_setOf_lt_of_lowerSemicontinuous (hcont.comp continuous_fst)
      (LowerSemicontinuous.add (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_snd.prodMk ((continuous_cellLaw hfin hcont h).comp
          (continuous_snd.comp continuous_fst)))) lowerSemicontinuous_const)).mem_nhdsSet.2
      fun x hx ↦ by
        change klDiv (κ x.1.1) (κ x.1.2) <
          klDiv (x.2 : Measure (Fin (2 ^ h))) (cellLaw (κ x.1.2) h) + ENNReal.ofReal η
        rw [eq_of_sum_abs_measureReal_le_zero hx]
        exact hh x.1)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ θ' ϑ p hp hle
  exact (h1 (a := ((θ', ϑ), ⟨p, hp⟩)) (hle.trans hρ.2.le)).le

omit [CompactSpace Θ] in
/-- **Claim (b) of [INC-P018, lem:quant]** for one family of laws, in a general form: if an open set
`U` of a compact space contains the points `x` where the laws of the parameters `a x` and `b x` are
equal, it contains those where these laws are close on the cells. -/
lemma eventually_mem_of_cellLaw_close {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hsupp : ∀ θ, ∀ᵐ x ∂(κ θ), x ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ θ ϑ, klDiv (κ θ) (κ ϑ) ≠ ∞)
    (hcont : Continuous fun x : Θ × Θ ↦ klDiv (κ x.1) (κ x.2)) {a b : X → Θ} (ha : Continuous a)
    (hb : Continuous b) {U : Set X} (hU : IsOpen U) (heq : ∀ x, κ (a x) = κ (b x) → x ∈ U) :
    ∀ᶠ h in atTop, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x,
      ∑ i, |(cellLaw (κ (a x)) h).real {i} - (cellLaw (κ (b x)) h).real {i}| ≤ 2 * ρ → x ∈ U := by
  have huni : ∀ᶠ h in atTop, ∀ x,
      x ∈ {x | 0 < klDiv (cellLaw (κ (a x)) h) (cellLaw (κ (b x)) h)} ∪ U := by
    refine eventually_forall_mem_of_monotone (fun h ↦ (IsOpen.union ?_ hU))
      (fun h h' hle ↦ Set.union_subset_union_left _ fun x hx ↦
        lt_of_lt_of_le hx (monotone_klDiv_cellLaw (κ (a x)) (κ (b x)) hle)) fun x ↦ ?_
    · exact isOpen_setOf_lt_of_lowerSemicontinuous continuous_const
        (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
          (((continuous_cellLaw hfin hcont h).comp ha).prodMk
            ((continuous_cellLaw hfin hcont h).comp hb)))
    · rcases eq_or_ne (klDiv (κ (a x)) (κ (b x))) 0 with h0 | h0
      · exact ⟨0, .inr (heq x (klDiv_eq_zero_iff.1 h0))⟩
      · rw [klDiv_eq_iSup_cellLaw (hsupp _) (hsupp _), ← pos_iff_ne_zero] at h0
        exact (lt_iSup_iff.1 h0).imp fun _ ↦ .inl
  filter_upwards [huni] with h hh
  have hreal (i : Fin (2 ^ h)) := continuous_cellLaw_real hfin hcont h i
  obtain ⟨δ, hδ, h1⟩ := TauCeti.exists_pos_sublevel_subset_of_mem_nhdsSet
    (f := fun x ↦ ∑ i, |(cellLaw (κ (a x)) h).real {i} - (cellLaw (κ (b x)) h).real {i}|)
    (A := {x | ∑ i, |(cellLaw (κ (a x)) h).real {i} - (cellLaw (κ (b x)) h).real {i}| ≤ 0})
    (continuous_finsetSum _ fun i _ ↦ (((hreal i).comp ha).sub ((hreal i).comp hb)).abs)
    (fun x hx ↦ not_le.1 hx) (hU.mem_nhdsSet.2 fun x hx ↦ by
      refine (hh x).resolve_left fun h0 ↦ ?_
      rw [Set.mem_ofPred_eq, eq_of_sum_abs_measureReal_le_zero hx, klDiv_self] at h0
      exact h0.false)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ρ hρ x hx
    using h1 (hx.trans (by linarith [hρ.2]))

/-- **Claim (b) of [INC-P018, lem:quant]** for the divergences of one family of laws. -/
lemma eventually_klDiv_le_of_cellLaw_close (hsupp : ∀ θ, ∀ᵐ x ∂(κ θ), x ∈ Set.Icc (0 : ℝ) 1)
    (hfin : ∀ θ ϑ, klDiv (κ θ) (κ ϑ) ≠ ∞)
    (hcont : Continuous fun x : Θ × Θ ↦ klDiv (κ x.1) (κ x.2)) (hη : 0 < η) :
    ∀ᶠ h in atTop, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ' θ'' : Θ,
      ∑ i, |(cellLaw (κ θ') h).real {i} - (cellLaw (κ θ'') h).real {i}| ≤ 2 * ρ →
        ∀ ϑ, klDiv (κ θ') (κ ϑ) ≤ klDiv (κ θ'') (κ ϑ) + ENNReal.ofReal η := by
  have h1 := eventually_mem_of_cellLaw_close (X := (Θ × Θ) × Θ) hsupp hfin hcont
    (a := fun x ↦ x.1.1) (b := fun x ↦ x.1.2) (by fun_prop) (by fun_prop)
    (U := {x | klDiv (κ x.1.1) (κ x.2) < klDiv (κ x.1.2) (κ x.2) + ENNReal.ofReal η})
    (isOpen_lt (hcont.comp (by fun_prop : Continuous fun x : (Θ × Θ) × Θ ↦ (x.1.1, x.2)))
      ((hcont.comp (by fun_prop : Continuous fun x : (Θ × Θ) × Θ ↦ (x.1.2, x.2))).add
        continuous_const)) fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hx]
      exact ENNReal.lt_add_right (hfin _ _) (ENNReal.ofReal_pos.2 hη).ne'
  filter_upwards [h1] with h hh
  filter_upwards [hh] with ρ hρ θ' θ'' hle ϑ using (hρ ((θ', θ''), ϑ) hle).le

end Family

/-- [INC-P018, Lemma `lem:quant`] For every `η > 0` there is `h_0` such that, for every `h ≥ h_0`,
there is `ρ > 0` with the properties (a) and (b) of the lemma, for all the parameters, all the
probability vectors on the `2^h` cells, all the arms and all the sources. That `K ≥ 2` is not
used. -/
@[nolint unusedArguments]
theorem cell_precision {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ ρ : ℝ, 0 < ρ ∧ M.IsCellPrecision η h ρ := by
  have h1 := eventually_all.2 fun k ↦ eventually_klDiv_le_klDiv_add
    (κ := fun θ ↦ M.target θ k) (fun θ ↦ (M.target_mem θ).2 k) (hM.targetKL_ne_top k)
    (hM.continuous_targetKL k) hη
  have h2 := eventually_all.2 fun j ↦ eventually_klDiv_le_klDiv_add
    (κ := fun θ ↦ M.source θ j) (fun θ ↦ (M.source_mem θ).2 j) (hM.sourceKL_ne_top j)
    (hM.continuous_sourceKL j) hη
  have h3 := eventually_all.2 fun k ↦ eventually_klDiv_le_of_cellLaw_close
    (κ := fun θ ↦ M.target θ k) (fun θ ↦ (M.target_mem θ).2 k) (hM.targetKL_ne_top k)
    (hM.continuous_targetKL k) hη
  have h4 := eventually_all.2 fun j ↦ eventually_klDiv_le_of_cellLaw_close
    (κ := fun θ ↦ M.source θ j) (fun θ ↦ (M.source_mem θ).2 j) (hM.sourceKL_ne_top j)
    (hM.continuous_sourceKL j) hη
  have h5 := eventually_all.2 fun k ↦ eventually_mem_of_cellLaw_close
    (κ := fun θ ↦ M.target θ k) (fun θ ↦ (M.target_mem θ).2 k) (hM.targetKL_ne_top k)
    (hM.continuous_targetKL k) (continuous_fst (X := Θ) (Y := Θ)) continuous_snd
    (U := {x | |(M.target x.1 k)[id] - (M.target x.2 k)[id]| < η})
    (isOpen_lt (((continuous_mean hM k).comp continuous_fst).sub
      ((continuous_mean hM k).comp continuous_snd)).abs continuous_const)
    fun x hx ↦ by simpa [hx] using hη
  refine eventually_atTop.1 ?_
  filter_upwards [h1, h2, h3, h4, h5] with h h1 h2 h3 h4 h5
  obtain ⟨ρ, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hρ⟩⟩ := (((((eventually_all.2 h1).and
    (eventually_all.2 h2)).and (eventually_all.2 h3)).and (eventually_all.2 h4)).and
      (eventually_all.2 h5)).and self_mem_nhdsWithin |>.exists
  exact ⟨ρ, hρ, h1, h2, fun k θ' θ'' hle ↦ ⟨(h5 k (θ', θ'') hle).le, h3 k θ' θ'' hle⟩, h4⟩

end Incognita.P018
