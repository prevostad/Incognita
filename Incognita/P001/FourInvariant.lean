/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.HuntStein
public import Incognita.P001.ValuesAttained

/-! # P001, `prop:four`(c): an invariant minimax limit policy

The proof of the frozen statement `Incognita.Statements.P001.four_invariant`, by Step 2 of the
paper's proof of `prop:four`(c):

* a minimax limit policy `Q⋆` exists (`values_attained`, `lem:g-min`(iii));
* a weak limit point `Q̄` of its Hunt–Stein averages over translations is a limit policy (`𝒲` is
  closed, `isClosed_setOf_isLimitPolicy`), invariant by translation, with `sup_h r(Q̄, h) ≤ V_K`
  (`huntStein_average`, `lem:g-avg`);
* the average `Q̂ = (1/K!) ∑_σ 𝒫_σ Q̄` over the permutations of the arms, written as the mixture
  `λ.bind (σ ↦ 𝒫_σ Q̄)` for the uniform probability `λ` on the permutations (with the discrete
  σ-algebra), is a limit policy with `r(Q̂, h) = ∫ r(Q̄, h ∘ σ⁻¹) λ(dσ) ≤ V_K` (`act_mixture`,
  `act_relabel`), symmetric in the arms (`𝒫_ρ 𝒫_σ = 𝒫_{σρ}` and the invariance of `λ` under
  `σ ↦ σρ`) and invariant by translation (`translate_bind`, `𝒯_a 𝒫_σ = 𝒫_σ 𝒯_a`).

## Main statements

* `Incognita.P001.four_invariant` [INC-P001, Proposition `prop:four`(c)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- [INC-P001, Lemma `lem:g-avg`, with `lem:g-min`(iii)] There is a limit policy `Q̄`, invariant by
translation, with `sup_h r(Q̄, h) ≤ V_K`: a weak limit point of the Hunt–Stein averages of a minimax
limit policy. -/
lemma exists_translate_invariant_le_value {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] :
    ∃ Q : Measure (Omega α), IsLimitPolicy α Q ∧ (∀ a : ℝ, translate α a Q = Q) ∧
      (⨆ h, risk α Q h) ≤ value α := by
  obtain ⟨Q₀, hQ₀, hQ₀V⟩ :=
    (values_attained (H := Set.univ) Set.univ_nonempty (Measure.dirac (0 : α → ℝ))).2.2
  have hHS := huntStein_average Q₀ hQ₀ _ (fun _ ↦ rfl)
  obtain ⟨Cs, Q', hCs, hlim⟩ := hHS.2.1
  obtain ⟨hinv, hrisk⟩ := hHS.2.2 Cs Q' hCs hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hCs.eventually_gt_atTop 0)
  let Qb : ℝ → Measure (Omega α) := fun C ↦ ENNReal.ofReal (1 / (2 * C)) •
    (volume.restrict (Set.Icc (-C) C)).bind fun c ↦ translate α c Q₀
  have hPs : ∀ n, IsLimitPolicy α (Qb (Cs (n + N))) := fun n ↦
    (hHS.1 _ (hN _ (Nat.le_add_left N n))).1
  let Ps : ℕ → ProbabilityMeasure (Omega α) := fun n ↦
    ⟨Qb (Cs (n + N)), (hPs n).isProbabilityMeasure⟩
  have hPlim : Tendsto Ps atTop (𝓝 Q') :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦
      (hlim φ).comp (tendsto_add_atTop_nat N)
  have hQ' : IsLimitPolicy α (Q' : Measure _) :=
    isClosed_setOf_isLimitPolicy.mem_of_tendsto hPlim (Eventually.of_forall hPs)
  exact ⟨Q', hQ', hinv, hrisk.trans hQ₀V.le⟩

-- The frozen statement's `⨆` in `ℝ≥0∞` is elaborated without Mathlib's
-- `CompleteLattice.toCompletePartialOrder` (not imported there): erased here too, so that the
-- `SupSet` instance, hence the type, is the same term (as for `huntStein_average`).
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- [INC-P001, Proposition `prop:four`(c), the invariant minimax policy] For every `K ≥ 2` there is
a minimax limit policy `Q` that is symmetric in the arms and invariant by translation:
`sup_h r(Q, h) = V_K`, `𝒫_e Q = Q` for every permutation `e` of the arms, and `𝒯_c Q = Q` for
every `c ∈ ℝ`. -/
theorem four_invariant
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
      (⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h) =
        Incognita.StochasticBandits.LimitGame.value α ∧
      (∀ e : Equiv.Perm α, Incognita.StochasticBandits.LimitGame.relabel α e Q = Q) ∧
      ∀ c : ℝ, Incognita.StochasticBandits.LimitGame.translate α c Q = Q := by
  obtain ⟨Qb, hQb, hinv, hV⟩ := exists_translate_invariant_le_value (α := α)
  let : MeasurableSpace (Equiv.Perm α) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
  set n : ℝ≥0∞ := (Fintype.card (Equiv.Perm α) : ℝ≥0∞) with hn
  have hn0 : n ≠ 0 := by simp [hn]
  have hntop : n ≠ ⊤ := ENNReal.natCast_ne_top _
  let lam : Measure (Equiv.Perm α) := n⁻¹ • Measure.count
  have hlam : IsProbabilityMeasure lam :=
    ⟨by simp [lam, Measure.count_univ, ← hn, ENNReal.inv_mul_cancel hn0 hntop]⟩
  let f : Equiv.Perm α → Measure (Omega α) := fun σ ↦ relabel α σ Qb
  have hf : ∀ σ, IsLimitPolicy α (f σ) := fun σ ↦ (act_relabel Qb hQb σ 1).1
  have hfm : ∀ A : Set (Omega α), MeasurableSet A → Measurable fun σ ↦ f σ A :=
    fun _ _ ↦ measurable_from_top
  have hmix := act_mixture f hf hfm lam
  -- integrals against `lam` are averages over the permutations
  have hint : ∀ g : Equiv.Perm α → ℝ≥0∞, ∫⁻ σ, g σ ∂lam = n⁻¹ * ∑ σ, g σ := fun g ↦ by
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  refine ⟨lam.bind f, hmix.1, le_antisymm (iSup_le fun h ↦ ?_) ?_, fun ρ ↦ ?_, fun c ↦ ?_⟩
  · rw [hmix.2 h]
    calc ∫⁻ σ, risk α (f σ) h ∂lam ≤ ∫⁻ _, value α ∂lam := by
          refine lintegral_mono fun σ ↦ ?_
          rw [(act_relabel Qb hQb σ 1).2.1 h]
          exact (le_iSup (risk α Qb) _).trans hV
      _ = value α := by simp
  · exact iInf₂_le (f := fun (Q : Measure (Omega α)) (_ : IsLimitPolicy α Q) ↦
      ⨆ h, risk α Q h) _ hmix.1
  · ext A hA
    have hA' := measurable_relabelMap α ρ hA
    have hbm : Measurable f := Measure.measurable_of_measurable_coe _ hfm
    rw [relabel, Measure.map_apply (measurable_relabelMap α ρ) hA,
      Measure.bind_apply hA' hbm.aemeasurable, Measure.bind_apply hA hbm.aemeasurable,
      hint, hint]
    congr 1
    have hstep : ∀ σ, f σ (relabelMap α ρ ⁻¹' A) = f (σ * ρ) A := fun σ ↦ by
      change relabel α σ Qb _ = relabel α (σ * ρ) Qb A
      rw [← (act_relabel Qb hQb σ ρ).2.2.1]
      exact (Measure.map_apply (measurable_relabelMap α ρ) hA).symm
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun _ ↦ rfl
  · rw [translate_bind c f lam hfm]
    congr 1
    funext σ
    rw [← (act_relabel Qb hQb σ 1).2.2.2 c, hinv]

end Incognita.P001
