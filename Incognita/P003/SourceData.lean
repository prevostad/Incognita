/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.SourceKL

/-! # P003, lem:source-law and prop:source-kl: the law of the source data

Proofs of [INC-P003, lem:source-law] and [INC-P003, prop:source-kl].

* `source_law` follows the paper's proof: since `{N' = n} ∈ 𝒢_n`, it is `{(U', X'_{B(n)}) ∈ F}` for
  a measurable `F`; the randomisation `U'` is uniform and independent of the box values, which have
  law `⊗_{(k,j) ∈ B(n)} ν'_k` (`Incognita.TransferBandits.map_boxRestrict_sourceMeasure`), so
  `g_n(x) := P(U' ∈ F_x)` (the probability of the section of `F` at `x`) does not depend on `ν'`.
* `source_kl` is the library's `Incognita.TransferBandits.klDiv_sourceLaw`.

## Main statements

* `source_law`: the frozen statement of lem:source-law.
* `source_kl`: the frozen statement of prop:source-kl.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P003

/-- [INC-P003, lem:source-law] For a size rule `N'` and `n ∈ ℕ^K`, there is a measurable
`g_n : 𝒮_n → [0, 1]`, independent of `ν'`, such that for every `ν' ∈ 𝒫^K` and measurable
`G ⊆ 𝒮_n`, `P^D_{ν',N'}({n} × G) = ∫_G g_n d(⊗_{(k,j) ∈ B(n)} ν'_k)`. -/
theorem source_law {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N) (n : α → ℕ) :
    ∃ g : ((a : α) → Fin (n a) → ℝ) → ℝ≥0∞,
      Measurable g ∧ (∀ x, g x ≤ 1) ∧
      ∀ (ν' : Kernel α ℝ), ν' ∈ unitBandits α →
        ∀ (G : Set ((a : α) → Fin (n a) → ℝ)), MeasurableSet G →
          sourceLaw ν' N {s : Source α | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G} =
            ∫⁻ x in G, g x ∂(Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν' a) := by
  -- `{N' = n}` is the event `{(U', X'_{B(n)}) ∈ F}` of the box `𝒢_n`.
  obtain ⟨F, hF, hFeq⟩ := hN.measurableSet_eq n
  set μU : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  refine ⟨fun x ↦ μU ((fun u ↦ (u, x)) ⁻¹' F), measurable_measure_prodMk_right hF,
    fun x ↦ prob_le_one, fun ν' hν' G hG ↦ ?_⟩
  have : IsMarkovKernel ν' := hν'.1
  have hS : MeasurableSet
      {s : Source α | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G} :=
    ((measurableSet_singleton n).preimage measurable_fst).inter (hG.preimage (by fun_prop))
  have hFG : MeasurableSet (F ∩ Set.univ ×ˢ G) := hF.inter (MeasurableSet.univ.prod hG)
  have hpre : sourceData N ⁻¹'
      {s : Source α | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G} =
      boxRestrict n ⁻¹' (F ∩ Set.univ ×ˢ G) := by
    ext ω
    have hω : boxRestrict n ω ∈ F ↔ N ω = n := by
      rw [← Set.mem_preimage, hFeq]
      rfl
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, hω,
      Set.mem_ofPred_eq, sourceData]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      simpa [boxRestrict] using h
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      simpa [boxRestrict] using h
  rw [sourceLaw, Measure.map_apply (measurable_sourceData hN.measurable) hS, hpre,
    ← Measure.map_apply (measurable_boxRestrict n) hFG, map_boxRestrict_sourceMeasure,
    Measure.prod_apply_symm hFG, ← lintegral_indicator hG]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ G
  · rw [Set.indicator_of_mem hx]
    congr 1
    ext u
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    convert measure_empty (μ := μU)
    ext u
    simp [hx]

/-- [INC-P003, prop:source-kl] For a size rule `N'` with `E_{ν'}[N'_k] < ∞` for every arm,
`KL(P^D_{ν',N'}, P^D_{ν₂',N'}) = ∑_k E_{ν'}[N'_k] KL(ν'_k, ν₂'_k)` in `[0, ∞]`. -/
theorem source_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' ν₂' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α)
    (hfin : ∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) :
    klDiv (sourceLaw ν' N) (sourceLaw ν₂' N) =
      ∑ a, (∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a) := by
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  exact klDiv_sourceLaw hN ν' ν₂' fun a ↦ (hfin a).ne

end Incognita.P003
