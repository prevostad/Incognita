/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass
public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.StochasticBandits.GravesLai
public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.LawDrift

/-! # Structured bandits with source laws, and the value of the prior data

The objects of [INC-P018, def:model, ass:model, def:value, def:regular, def:tolvalue and
def:envelope] (paper `P018-structured-prior-data`). The laws of the arms and of the sources depend
on one parameter `θ : Θ`. The arms are a finite type `α` (the paper's `[K]`), the sources a finite
type `ι` (the paper's `𝒥`, possibly empty).

## Conventions

* `KL` is Mathlib's `klDiv`, in `ℝ≥0∞`; the gaps and the best arm are LML's `gap` and `bestArm`.
  For `θ ∈ Θ_1` the best arm `k⋆` is `bestArm (M.target θ)`, the only arm of gap `0`.
* The programme is computed in `ℝ≥0∞`, where `0 * ∞ = 0` and `⨅ ∅ = ∞`, the paper's conventions. Its
  variables `x_k` are finite (`ℝ≥0`), and only the coordinates `k ≠ k⋆` matter. The cost of an
  allocation is `allocationCost` of [INC-P012], where `k⋆` costs `0` (`ofReal_allocationCost`).
* Compactness, the metric and nonemptiness of `Θ`, and `K ≥ 2`, are hypotheses of the statements.

## Main definitions

* `StructuredModel Θ α ι`, `StructuredModel.targetKL`, `StructuredModel.sourceKL`,
  `StructuredModel.uniqueOptimal` (`Θ_1`), `StructuredModel.suboptimalAt` (`𝓑_k`).
* `StructuredModel.HasContinuousDivergences` (ass:model), `StructuredModel.divergenceBound` (`κ̄`).
* `StructuredModel.alternatives`, `StructuredModel.closedAlternatives`,
  `StructuredModel.programme` (`W_θ(𝒟; c)`), `StructuredModel.value` (`V_θ`),
  `StructuredModel.closedValue` (`V̄_θ`), `StructuredModel.valueBound` (`H_θ`),
  `StructuredModel.IsRegular`.
* `StructuredModel.toleranceSet` (`𝒟^g_θ`), `StructuredModel.toleranceValue` (`Φ^g_θ`),
  `StructuredModel.valueEnvelope` (`V^♯_θ`).

## Main statements

* `StructuredModel.value_eq_gravesLai` (known case): without sources, `V_θ` is the Graves–Lai
  constant of [INC-P007] on the class of the target instances.
* `StructuredModel.valueEnvelope_eq_limsup` (known case): the envelope is an upper limit.
* `StructuredModel.value_le_closedValue`, `StructuredModel.toleranceValue_zero`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.TransferBandits

/-- The cost `∑_{k ≠ k⋆} Δ_k x_k` of an allocation [INC-P018, def:value] is the `allocationCost` of
[INC-P012, def:covering]: its sum is over all the arms, and the gap of `k⋆` is `0`. -/
lemma ofReal_allocationCost {α : Type*} [MeasurableSpace α] [Fintype α] (ν : Kernel α ℝ)
    (x : α → ℝ≥0) : ENNReal.ofReal (BatchedBandits.allocationCost x ν) =
      ∑ k, x k * ENNReal.ofReal (gap ν k) := by
  rw [BatchedBandits.allocationCost,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg]
  simp [ENNReal.ofReal_mul]

/-- A **structured bandit model with sources** [INC-P018, def:model]: for each parameter `θ`, the
target laws `ν_{θ,k}` of the arms and the source laws `ν'_{θ,j}`, all on `[0, 1]`. -/
structure StructuredModel (Θ α ι : Type*) [MeasurableSpace α] [MeasurableSpace ι] where
  /-- The laws `ν_{θ,k}` of the arms. -/
  target : Θ → Kernel α ℝ
  /-- The laws `ν'_{θ,j}` of the sources. -/
  source : Θ → Kernel ι ℝ
  /-- The target laws are laws on `[0, 1]`. -/
  target_mem : ∀ θ, target θ ∈ unitBandits α
  /-- The source laws are laws on `[0, 1]`. -/
  source_mem : ∀ θ, source θ ∈ unitBandits ι

namespace StructuredModel

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] (M : StructuredModel Θ α ι)

instance isMarkovKernel_target (θ : Θ) : IsMarkovKernel (M.target θ) := (M.target_mem θ).1

instance isMarkovKernel_source (θ : Θ) : IsMarkovKernel (M.source θ) := (M.source_mem θ).1

/-- The divergence `κ_k(θ, ϑ) = KL(ν_{θ,k}, ν_{ϑ,k})` of the arm `k` [INC-P018, def:model]. -/
noncomputable def targetKL (k : α) (θ ϑ : Θ) : ℝ≥0∞ := klDiv (M.target θ k) (M.target ϑ k)

/-- The divergence `κ'_j(θ, ϑ) = KL(ν'_{θ,j}, ν'_{ϑ,j})` of the source `j` [INC-P018, def:model]. -/
noncomputable def sourceKL (j : ι) (θ ϑ : Θ) : ℝ≥0∞ := klDiv (M.source θ j) (M.source ϑ j)

/-- The set `𝓑_k` of the parameters under which the arm `k` is not optimal, `μ_k(ϑ) < μ⋆(ϑ)`
[INC-P018, def:model], written with LML's gap. -/
def suboptimalAt (k : α) : Set Θ := {ϑ | 0 < gap (M.target ϑ) k}

/-- The set `𝓑^g_k` of [INC-P018, def:ptc]: `𝓑_k` for the tolerance `g = 0`, and the parameters
under which the gap of `k` is at least `g` for `g > 0`. -/
def suboptimalBy (k : α) (g : ℝ) : Set Θ :=
  {ϑ | 0 < gap (M.target ϑ) k ∧ g ≤ gap (M.target ϑ) k}

/-- **Continuous divergences** [INC-P018, ass:model]: the functions `κ_k` and `κ'_j` are finite and
continuous on `Θ × Θ`. -/
structure HasContinuousDivergences [TopologicalSpace Θ] : Prop where
  /-- The divergences of the arms are finite. -/
  targetKL_ne_top : ∀ k θ ϑ, M.targetKL k θ ϑ ≠ ∞
  /-- The divergences of the sources are finite. -/
  sourceKL_ne_top : ∀ j θ ϑ, M.sourceKL j θ ϑ ≠ ∞
  /-- The divergences of the arms are continuous. -/
  continuous_targetKL : ∀ k, Continuous fun p : Θ × Θ ↦ M.targetKL k p.1 p.2
  /-- The divergences of the sources are continuous. -/
  continuous_sourceKL : ∀ j, Continuous fun p : Θ × Θ ↦ M.sourceKL j p.1 p.2

/-- The number `κ̄ = 1 + max_{k,j} max_{Θ × Θ} (κ_k ∨ κ'_j)` of [INC-P018, lem:cont], in
`ℝ≥0∞`, where it is a supremum; that it is finite is a claim of the lemma. -/
noncomputable def divergenceBound : ℝ≥0∞ :=
  1 + ((⨆ (k : α) (θ : Θ) (ϑ : Θ), M.targetKL k θ ϑ) ⊔
    ⨆ (j : ι) (θ : Θ) (ϑ : Θ), M.sourceKL j θ ϑ)

lemma mem_suboptimalAt_iff {k : α} {ϑ : Θ} :
    ϑ ∈ M.suboptimalAt k ↔ (M.target ϑ k)[id] < bestMean (M.target ϑ) := by
  simp [suboptimalAt, gap, bestMean]

/-- Known case: for the tolerance `0`, `𝓑^0_k = 𝓑_k`. -/
lemma suboptimalBy_zero (k : α) : M.suboptimalBy k 0 = M.suboptimalAt k := by
  ext ϑ
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le⟩⟩

/-- Known case: for `g > 0`, `𝓑^g_k` is the set of the parameters with `μ⋆ - μ_k ≥ g`. -/
lemma suboptimalBy_of_pos (k : α) {g : ℝ} (hg : 0 < g) :
    M.suboptimalBy k g = {ϑ | g ≤ gap (M.target ϑ) k} := by
  ext ϑ
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hg.trans_le h, h⟩⟩

variable [Fintype α] [Nonempty α]

/-- The set `Θ_1` of the parameters with a single optimal arm [INC-P018, def:model]: every arm
other than `k⋆ = bestArm (M.target θ)` has a positive gap. -/
def uniqueOptimal : Set Θ := {θ | ∀ k ≠ bestArm (M.target θ), 0 < gap (M.target θ) k}

/-- The **alternatives** `𝓐_θ` [INC-P018, def:value]: the parameters under which `k⋆` keeps its law
but is not optimal. -/
def alternatives (θ : Θ) : Set Θ :=
  {ϑ ∈ M.suboptimalAt (bestArm (M.target θ)) | M.targetKL (bestArm (M.target θ)) θ ϑ = 0}

/-- The **closed set of alternatives** [INC-P018, def:value]: the parameters of the closure of
`𝓑_{k⋆}` under which `k⋆` keeps its law. -/
def closedAlternatives [TopologicalSpace Θ] (θ : Θ) : Set Θ :=
  {ϑ ∈ closure (M.suboptimalAt (bestArm (M.target θ))) |
    M.targetKL (bestArm (M.target θ)) θ ϑ = 0}

variable [Fintype ι]

open Classical in
/-- The left-hand side `∑_{k ≠ k⋆} x_k κ_k(θ, ϑ) + ∑_j c_j κ'_j(θ, ϑ)` of the constraint of the
alternative `ϑ` [INC-P018, (eq:constraint)]. -/
noncomputable def information (θ : Θ) (x : α → ℝ≥0) (c : ι → ℝ≥0∞) (ϑ : Θ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * M.targetKL k θ ϑ +
    ∑ j, c j * M.sourceKL j θ ϑ

/-- The **programme** `W_θ(𝒟; c)` [INC-P018, def:value]: the least cost of the allocations
`x ∈ [0, ∞)^{k ≠ k⋆}` whose information, with that of `c ∈ [0, ∞]^𝒥` source samples, is at least `1`
against every `ϑ ∈ 𝒟`. The cost is that of [INC-P012] (`ofReal_allocationCost`). -/
noncomputable def programme (θ : Θ) (D : Set Θ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ x ∈ {x : α → ℝ≥0 | ∀ ϑ ∈ D, 1 ≤ M.information θ x c ϑ},
    ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ))

/-- The **value** `V_θ(c) = W_θ(𝓐_θ; c)` [INC-P018, def:value]. -/
noncomputable def value (θ : Θ) (c : ι → ℝ≥0∞) : ℝ≥0∞ := M.programme θ (M.alternatives θ) c

/-- The **closed value** `V̄_θ(c)` [INC-P018, def:value]: the programme on the closed set of
alternatives. -/
noncomputable def closedValue [TopologicalSpace Θ] (θ : Θ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  M.programme θ (M.closedAlternatives θ) c

omit [Fintype ι] in
open Classical in
/-- The bound `H_θ = ∑_{k ≠ k⋆} Δ_k / (2 Δ_min²)` of the values [INC-P018, lem:value], with the
smallest positive gap `minGap` of [INC-P014], which is `Δ_min` for `θ ∈ Θ_1`. -/
noncomputable def valueBound (θ : Θ) : ℝ :=
  ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
    gap (M.target θ) k / (2 * BatchedBandits.minGap (M.target θ) ^ 2)

/-- A **regular parameter** [INC-P018, def:regular]: `θ ∈ Θ_1` and `V_θ(c) = V̄_θ(c)` for every
`c ∈ [0, ∞]^𝒥`. -/
def IsRegular [TopologicalSpace Θ] (θ : Θ) : Prop :=
  θ ∈ M.uniqueOptimal ∧ ∀ c : ι → ℝ≥0∞, M.value θ c = M.closedValue θ c

omit [Fintype ι] in
open Classical in
/-- The set `𝒟^g_θ` [INC-P018, def:tolvalue]: the closure of `𝓑_{k⋆}` for `g = 0`, and the
parameters under which the gap of `k⋆` is at least `g` for `g > 0`. -/
noncomputable def toleranceSet [TopologicalSpace Θ] (θ : Θ) (g : ℝ) : Set Θ :=
  if g = 0 then closure (M.suboptimalAt (bestArm (M.target θ)))
  else {ϑ | g ≤ gap (M.target ϑ) (bestArm (M.target θ))}

/-- The **value with a tolerance** `Φ^g_θ(c)` [INC-P018, def:tolvalue]: the programme on the
parameters of `𝒟^g_θ` under which `k⋆` keeps its law. -/
noncomputable def toleranceValue [TopologicalSpace Θ] (θ : Θ) (g : ℝ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  M.programme θ {ϑ ∈ M.toleranceSet θ g | M.targetKL (bestArm (M.target θ)) θ ϑ = 0} c

/-- The **envelope of the value** `V^♯_θ(c)` [INC-P018, def:envelope]: the infimum, over the open
sets `O` that contain `θ`, of the supremum of `V_{θ'}(c)` over `θ' ∈ O ∩ Θ_1`. -/
noncomputable def valueEnvelope [TopologicalSpace Θ] (θ : Θ) (c : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ O ∈ {O : Set Θ | IsOpen O ∧ θ ∈ O}, ⨆ θ' ∈ O ∩ M.uniqueOptimal, M.value θ' c

/-! ### Basic properties and known cases -/

variable {M}

/-- The programme increases with the set of alternatives. -/
lemma programme_mono {θ : Θ} {D D' : Set Θ} (h : D ⊆ D') (c : ι → ℝ≥0∞) :
    M.programme θ D c ≤ M.programme θ D' c :=
  biInf_mono fun _ hx ϑ hϑ ↦ hx ϑ (h hϑ)

/-- Source samples decrease the programme. -/
lemma programme_antitone (θ : Θ) (D : Set Θ) : Antitone (M.programme θ D) := fun c c' hc ↦
  biInf_mono fun _ hx ϑ hϑ ↦ (hx ϑ hϑ).trans (by unfold information; gcongr; exact hc _)

/-- Exclusion of a trivial constraint: without alternatives, the programme is `0`. -/
lemma programme_empty (θ : Θ) (c : ι → ℝ≥0∞) : M.programme θ ∅ c = 0 :=
  le_antisymm ((iInf₂_le (0 : α → ℝ≥0) (by simp)).trans
    (by simp [BatchedBandits.allocationCost])) zero_le

/-- The value is at most the closed value. -/
lemma value_le_closedValue [TopologicalSpace Θ] (θ : Θ) (c : ι → ℝ≥0∞) :
    M.value θ c ≤ M.closedValue θ c := by
  refine programme_mono ?_ c
  exact fun _ h ↦ ⟨subset_closure h.1, h.2⟩

/-- Known case: the value with the tolerance `0` is the closed value. -/
lemma toleranceValue_zero [TopologicalSpace Θ] (θ : Θ) (c : ι → ℝ≥0∞) :
    M.toleranceValue θ 0 c = M.closedValue θ c := by
  simp [toleranceValue, toleranceSet, closedValue, closedAlternatives]

/-- The value with a positive tolerance is at most the value. -/
lemma toleranceValue_le_value [TopologicalSpace Θ] (θ : Θ) {g : ℝ} (hg : 0 < g) (c : ι → ℝ≥0∞) :
    M.toleranceValue θ g c ≤ M.value θ c := by
  refine programme_mono ?_ c
  exact fun ϑ h ↦ ⟨hg.trans_le (by simpa [toleranceSet, hg.ne'] using h.1), h.2⟩

/-- Known case: the envelope is the upper limit of the value at `θ` along `Θ_1`. -/
lemma valueEnvelope_eq_limsup [TopologicalSpace Θ] (θ : Θ) (c : ι → ℝ≥0∞) :
    M.valueEnvelope θ c = limsup (fun θ' ↦ M.value θ' c) (𝓝[M.uniqueOptimal] θ) := by
  rw [(nhdsWithin_basis_open θ M.uniqueOptimal).limsup_eq_iInf_iSup]
  exact iInf_congr fun O ↦ iInf_congr_Prop and_comm fun _ ↦ rfl

/-- At a parameter of `Θ_1` the envelope is at least the value. -/
lemma value_le_valueEnvelope [TopologicalSpace Θ] {θ : Θ} (hθ : θ ∈ M.uniqueOptimal)
    (c : ι → ℝ≥0∞) : M.value θ c ≤ M.valueEnvelope θ c :=
  le_iInf₂ fun _ hO ↦ le_iSup₂ (f := fun θ' _ ↦ M.value θ' c) θ ⟨hO.2, hθ⟩

/-- **Known case**: without sources, the value at `θ ∈ Θ_1` is the Graves–Lai constant
[INC-P007, def:gl] of the target instance `ν_θ` in the class `{ν_ϑ : ϑ ∈ Θ}`. The constant of
[INC-P007] has no condition on the law of `k⋆`, but it allows an infinite weight on this arm, whose
cost is `0`. -/
lemma value_eq_gravesLai [IsEmpty ι] {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) (c : ι → ℝ≥0∞) :
    M.value θ c = StochasticBandits.gravesLai (Set.range M.target) (M.target θ) := by
  classical
  set s := bestArm (M.target θ) with hs
  have hsplit : ∀ f : α → ℝ≥0∞, ∑ k, f k = f s + ∑ k ∈ Finset.univ.erase s, f k := fun f ↦
    (Finset.add_sum_erase _ f (Finset.mem_univ s)).symm
  refine le_antisymm (le_iInf₂ fun w hw ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · by_cases htop : ∃ k ≠ s, w k = ∞
    · obtain ⟨k, hk, hwk⟩ := htop
      refine le_top.trans (le_of_eq_of_le ?_ (Finset.single_le_sum
        (f := fun a ↦ w a * ENNReal.ofReal (gap (M.target θ) a)) (fun _ _ ↦ zero_le)
        (Finset.mem_univ k)))
      rw [hwk, ENNReal.top_mul (by simpa using hθ k hk)]
    · push Not at htop
      refine (iInf₂_le (fun k ↦ (w k).toNNReal) fun ϑ hϑ ↦ ?_).trans ?_
      · have h1 := hw (M.target ϑ)
          ((StochasticBandits.mem_alt_iff_of_unique hθ).2 ⟨⟨ϑ, rfl⟩, hϑ.1⟩)
        have h0 : klDiv (M.target θ s) (M.target ϑ s) = 0 := hϑ.2
        rw [hsplit, h0, mul_zero, zero_add] at h1
        simp only [information, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact h1.trans_eq (Finset.sum_congr rfl fun k hk ↦ by
          rw [ENNReal.coe_toNNReal (htop k (Finset.ne_of_mem_erase hk))]; rfl)
      · rw [ofReal_allocationCost]
        gcongr
        exact ENNReal.coe_toNNReal_le_self
  · refine (iInf₂_le (fun k ↦ if k = s then ∞ else (x k : ℝ≥0∞)) fun ν' hν' ↦ ?_).trans ?_
    · obtain ⟨⟨ϑ, rfl⟩, hgap⟩ := (StochasticBandits.mem_alt_iff_of_unique hθ).1 hν'
      rw [hsplit]
      by_cases h0 : klDiv (M.target θ s) (M.target ϑ s) = 0
      · refine ((hx ϑ ⟨hgap, h0⟩).trans_eq ?_).trans le_add_self
        simp only [information, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]; rfl
      · simp [ENNReal.top_mul h0]
    · rw [ofReal_allocationCost]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = bestArm (M.target θ) <;> simp [hk, hs]

end StructuredModel

end Incognita.TransferBandits
