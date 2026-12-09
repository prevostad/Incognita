/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P001.RiskSemicontinuous
public import Incognita.StochasticBandits.LimitGameChecks

/-! # P001, `prop:four`(b): `V_K = V_K^loc`

The proof of the frozen statement `Incognita.Statements.P001.four_local`, by Step 3 of the paper's
proof of `prop:four`(b). The inequality `V_K^loc ≤ V_K` is the monotonicity of `V_K(H)` in `H`.
Conversely, when `𝒲` is nonempty, `V_K(H)` is attained on every nonempty `H`
(`exists_supRisk_eq_valueOn`: a lower semicontinuous function on the compact set `𝒲`, `lem:g-min`(i)
and `lem:g-compact`(iii), which is `lem:g-min`(iii) given a limit policy); a limit point `Q*` of
minimizers `Q_M` on the boxes `[-M, M]^K` has `r(Q*, h) = lim r(Q_M, h) ≤ V_K^loc` for every `h`
(`lem:g-cont`). When `𝒲` is empty both sides are `∞`.

## Main statements

* `Incognita.P001.four_local` [INC-P001, Proposition `prop:four`(b)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Attained

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- [INC-P001, Lemma `lem:g-min`(iii)] for `V_K(H)`, given a limit policy: for a nonempty `H`, the
infimum `V_K(H) = inf_{Q ∈ 𝒲} sup_{h ∈ H} r(Q, h)` is attained (a lower semicontinuous function on
the compact set `𝒲`). -/
lemma exists_supRisk_eq_valueOn {H : Set (α → ℝ)} (hH : H.Nonempty)
    (hW : ∃ Q : Measure (Omega α), IsLimitPolicy α Q) :
    ∃ Q : ProbabilityMeasure (Omega α), IsLimitPolicy α (Q : Measure _) ∧
      ⨆ h ∈ H, risk α (Q : Measure _) h = valueOn α H := by
  obtain ⟨Q₀, hQ₀⟩ := hW
  have := hQ₀.isProbabilityMeasure
  obtain ⟨Q, hQ, hmin⟩ := (supRisk_semicontinuous hH).1.exists_isMinOn
    ⟨⟨Q₀, inferInstance⟩, hQ₀⟩ (limitPolicies_convex_compact (α := α)).2
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩ <;> unfold valueOn
  · refine le_iInf₂ fun Q' hQ' ↦ ?_
    have := hQ'.isProbabilityMeasure
    exact hmin (show IsLimitPolicy α ((⟨Q', inferInstance⟩ : ProbabilityMeasure _) : Measure _)
      from hQ')
  · exact iInf₂_le (f := fun (Q' : Measure (Omega α)) (_ : IsLimitPolicy α Q') ↦
      ⨆ h ∈ H, risk α Q' h) _ hQ

end Attained

/-- [INC-P001, Proposition `prop:four`(b), `V_K = V_K^loc`] For every `K ≥ 2`,
`V_K = V_K^loc = sup_{M > 0} V_K([-M, M]^K)`. -/
theorem four_local
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α =
      Incognita.StochasticBandits.LimitGame.localValue α := by
  set box : ℝ → Set (α → ℝ) := fun M ↦ Set.univ.pi fun _ ↦ Set.Icc (-M) M
  have hbox : ∀ M : ℕ, (box (M + 1)).Nonempty := fun M ↦
    ⟨0, fun k _ ↦ by
      simp only [Pi.zero_apply, Set.mem_Icc]
      constructor <;> linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]⟩
  have hle : ∀ M : ℕ, valueOn α (box (M + 1)) ≤ localValue α := fun M ↦
    le_iSup₂_of_le (f := fun (M : ℝ) (_ : 0 < M) ↦ valueOn α (box M)) ((M : ℝ) + 1)
      (by positivity) le_rfl
  refine le_antisymm ?_ (iSup₂_le fun M _ ↦ value_eq_valueOn_univ α ▸ valueOn_mono α
    (Set.subset_univ _))
  by_cases hW : ∃ Q : Measure (Omega α), IsLimitPolicy α Q
  swap
  · -- `𝒲` is empty: every value is `∞`.
    simp only [not_exists] at hW
    refine le_trans ?_ (hle 0)
    simp [valueOn, hW]
  -- Minimizers on the boxes `[-(M+1), M+1]^K`, and a limit point `Q*`.
  choose Qs hQs hQsv using fun M : ℕ ↦ exists_supRisk_eq_valueOn (hbox M) hW
  obtain ⟨Q, hQ, ψ, hψ, hlim⟩ := (limitPolicies_convex_compact (α := α)).2.tendsto_subseq
    (x := Qs) hQs
  refine (iInf₂_le (Q : Measure _) hQ).trans (iSup_le fun h ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ k, |h k|)
  refine le_of_tendsto ((continuousOn_risk_left h).continuousWithinAt hQ |>.tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ hQs (ψ n)⟩)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmem : h ∈ box (ψ n + 1) := fun k _ ↦ by
    have h1 : |h k| ≤ ∑ j, |h j| :=
      Finset.single_le_sum (f := fun j ↦ |h j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have h2 : (N : ℝ) ≤ ψ n := by exact_mod_cast hn.trans (hψ.id_le n)
    exact abs_le.1 (by linarith)
  calc risk α (Qs (ψ n) : Measure _) h ≤ ⨆ h' ∈ box (ψ n + 1), risk α (Qs (ψ n) : Measure _) h' :=
        le_iSup₂_of_le h hmem le_rfl
    _ = valueOn α (box (ψ n + 1)) := hQsv (ψ n)
    _ ≤ localValue α := by exact_mod_cast hle (ψ n)

end Incognita.P001
