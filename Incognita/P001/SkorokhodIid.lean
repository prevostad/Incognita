/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.SkorokhodIteration
public import Incognita.P001.SkorokhodMoment
public import TauCeti.Probability.BrownianMotion.StrongMarkov
public import TauCeti.Probability.BrownianMotion.WienerMeasure
public import TauCeti.Probability.Independence.Sup
public import Incognita.ForMathlib.Probability.Process.Stopping
public import LeanMachineLearning.ForMathlib.Probability.Independence.Basic

/-! # P001, `lem:skor`: the iteration and its i.i.d. pairs

The stopping times of [INC-P001, Lemma `lem:skor`] are `ρ_{j+1} = ρ_j + σ_j`, where `σ_j` is the
exit time of the path restarted at `ρ_j`, `W^{(j)}_u = B_{ρ_j + u} - B_{ρ_j}`, from the interval
`G(V_j)`.

* One step (`exit_after_embedding`): at an almost surely finite stopping time `ρ` and for a uniform
  `V` measurable at time `0`, the restarted path is a Brownian motion relative to the filtration
  `σ(V) ∨ σ(W_v : v ≤ u)` (Tau Ceti's strong Markov property), so the step `σ` has the properties
  of the first stopping time.
* The `ρ_j` are stopping times of every filtration `σ(V_{j ∧ n} : j) ∨ σ(B_v : v ≤ u)` up to
  `n + 1` (`isStoppingTime_iterate`, `exists_brownian_iterate`).
* The pair `(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` is almost surely a fixed Borel function of
  `(V_j, W^{(j)})` on `ℝ × C(ℝ≥0, ℝ)` (`ae_pair_eq_exitPair`, `measurable_exitPair`), and
  `W^{(j)}` is Wiener-distributed and independent of what is measurable at `ρ_j`
  (`restartPath_indepFun_hasLaw`); with `indepFun_uniform_pairs`, the pairs are i.i.d.
  (`iterate_embedding`).

## Main statements

* `Incognita.P001.skorokhod_embedding` [INC-P001, Lemma `lem:skor`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability

open scoped NNReal ENNReal Topology

namespace Incognita.P001

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} {V : Ω → ℝ}

/-- **One step of the iteration** [INC-P001, Lemma `lem:skor`]: for a map `G` with the properties
of `exists_exit_embedding_moment`, a Brownian motion `B` relative to `ℱ` with continuous paths, an
almost surely finite stopping time `ρ` and a uniform `V` measurable at time `0`, the exit time `σ`
of the restarted path `W_u = B_{ρ + u} - B_ρ` from `G(V)` is almost surely finite, `W_σ ∼ ν`,
`E σ = 1` and `E σ² ≤ (5/3 + 2 √(2/3)) m₄`. The restarted path is a Brownian motion relative to
the filtration `σ(V) ∨ σ(W_v : v ≤ u)`: it is one for its own filtration (Tau Ceti's strong Markov
property) and is independent of `V`, measurable at time `ρ` (`isFilteredPreBrownianReal_skorokhod`
with the constant family `V`). -/
lemma exit_after_embedding {ν : Measure ℝ} {G : ℝ → ℝ × ℝ}
    (hGe : ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}, IsFilteredPreBrownianReal ℱ W P →
        (∀ ω, Continuous fun t ↦ W t ω) → ∀ {V : Ω → ℝ}, Measurable[ℱ 0] V →
        pdf.IsUniform V (Icc 0 1) P →
        IsStoppingTime ℱ (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0) ∧
        (∀ᵐ ω ∂P, hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω ≠ ⊤) ∧
        HasLaw (stoppedValue W (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0)) ν P ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
          ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂ν))
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hρ : IsStoppingTime ℱ ρ) (hfin : ∀ᵐ ω ∂P, ρ ω ≠ ⊤) (hV : Measurable[ℱ 0] V)
    (hu : pdf.IsUniform V (Icc 0 1) P) :
    (∀ᵐ ω ∂P, hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V ω)).1 - (stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω))
        ((stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω) - (G (V ω)).2))
          (Ici 0) 0 ω ≠ ⊤) ∧
    HasLaw (stoppedValue (fun (u : ℝ≥0) ω ↦
        stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω)
      (hittingAfter (fun (u : ℝ≥0) ω ↦
        max ((G (V ω)).1 - (stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω))
          ((stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω) - (G (V ω)).2))
            (Ici 0) 0)) ν P ∧
    ∫⁻ ω, ((hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V ω)).1 - (stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω))
        ((stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω) - (G (V ω)).2))
          (Ici 0) 0 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
    ∫⁻ ω, ((hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V ω)).1 - (stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω))
        ((stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω) - (G (V ω)).2))
          (Ici 0) 0 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
      ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂ν) := by
  set W : ℝ≥0 → Ω → ℝ := fun u ω ↦ stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω
    with hW
  have hprog := hB.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hBc
  have hWm : ∀ u, Measurable (W u) := fun u ↦
    ((measurable_stoppedValue hprog (hρ.add_nnreal u)).mono
      (hρ.add_nnreal u).measurableSpace_le le_rfl).sub
    ((measurable_stoppedValue hprog hρ).mono hρ.measurableSpace_le le_rfl)
  have hWc : ∀ ω, Continuous fun u ↦ W u ω := fun ω ↦
    continuous_stoppedValue_add_const_sub_stoppedValue ρ (hBc ω)
  have hWB : IsPreBrownianReal W P :=
    hB.isPreBrownianReal_stoppedValue_shift (ae_of_all _ fun ω ↦ (hBc ω).isRightContinuous) hρ
      hfin
  have hVρ : Measurable[hρ.measurableSpace] fun ω (_ : ℕ) ↦ V ω :=
    (@measurable_pi_iff Ω ℕ (fun _ ↦ ℝ) hρ.measurableSpace _ _).mpr fun _ ↦ hV.mono
      (hρ.le_measurableSpace_of_const_le (fun _ ↦ zero_le)) le_rfl
  have hind : IndepFun (fun ω (_ : ℕ) ↦ V ω) (fun ω u ↦ W u ω) P :=
    (hB.indepFun_stoppedValue_shift (ae_of_all _ fun ω ↦ (hBc ω).isRightContinuous) hρ hfin
      hVρ).symm
  have hVm : Measurable V := hV.mono (ℱ.le 0) le_rfl
  -- the filtration `σ(V) ∨ σ(W_v : v ≤ u)`
  let 𝒢 : Filtration ℝ≥0 mΩ :=
    { seq := fun u ↦ (⨆ _ : ℕ, MeasurableSpace.comap V inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (W v) inferInstance
      mono' := fun s t hst ↦ sup_le_sup_left (iSup₂_le fun v hv ↦
        le_iSup₂ (f := fun v (_ : v ≤ t) ↦ MeasurableSpace.comap (W v) inferInstance) v
          (hv.trans hst)) _
      le' := fun u ↦ sup_le (iSup_le fun _ ↦ hVm.comap_le)
        (iSup₂_le fun v _ ↦ (hWm v).comap_le) }
  have hW𝒢 : IsFilteredPreBrownianReal 𝒢 W P :=
    isFilteredPreBrownianReal_skorokhod hWB hWm (fun _ ↦ V) (fun _ ↦ hVm) hind 𝒢 fun _ ↦ rfl
  have hV𝒢 : Measurable[𝒢 0] V :=
    Measurable.of_comap_le ((le_iSup (fun _ : ℕ ↦ MeasurableSpace.comap V inferInstance) 0).trans
      le_sup_left)
  obtain ⟨-, hfin', hlaw, hmean, hsq⟩ := hGe hW𝒢 hWc hV𝒢 hu
  exact ⟨hfin', hlaw, hmean, hsq⟩

omit [IsProbabilityMeasure P] in
/-- **Strong Markov property, on the path space** (Tau Ceti's `indepFun_stoppedValue_shift` and
`isPreBrownianReal_stoppedValue_shift`): at an almost surely finite stopping time `ρ`, the
restarted path `u ↦ B_{ρ + u} - B_ρ`, as a random element of `C(ℝ≥0, ℝ)`, has Wiener's law and is
independent of every variable measurable at time `ρ`. -/
lemma restartPath_indepFun_hasLaw {E : Type*} [MeasurableSpace E]
    (hB : IsFilteredPreBrownianReal ℱ B P) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hρ : IsStoppingTime ℱ ρ) (hfin : ∀ᵐ ω ∂P, ρ ω ≠ ⊤) {Z : Ω → E}
    (hZ : Measurable[hρ.measurableSpace] Z) :
    IndepFun (fun ω ↦ (⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω,
      continuous_stoppedValue_add_const_sub_stoppedValue ρ (hBc ω)⟩ : C(ℝ≥0, ℝ))) Z P ∧
    HasLaw (fun ω ↦ (⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω,
      continuous_stoppedValue_add_const_sub_stoppedValue ρ (hBc ω)⟩ : C(ℝ≥0, ℝ)))
      TauCeti.wienerMeasure P := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (B · ω) := ae_of_all _ fun ω ↦ (hBc ω).isRightContinuous
  refine ⟨?_, TauCeti.hasLaw_wienerMeasure_iff.2
    (IsFilteredPreBrownianReal.isPreBrownianReal_stoppedValue_shift hB hrc hρ hfin)⟩
  have hind := IsFilteredPreBrownianReal.indepFun_stoppedValue_shift hB hrc hρ hfin hZ
  have hYc : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦
      stoppedValue B (fun ω' ↦ ρ ω' + t) ω - stoppedValue B ρ ω) inferInstance]
      (fun ω ↦ (⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ ω' + u) ω - stoppedValue B ρ ω,
        continuous_stoppedValue_add_const_sub_stoppedValue ρ (hBc ω)⟩ : C(ℝ≥0, ℝ))) := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦
      stoppedValue B (fun ω' ↦ ρ ω' + t) ω - stoppedValue B ρ ω) inferInstance
    exact ContinuousMap.measurable_iff_eval.2
      fun t ↦ (measurable_pi_apply t).comp (comap_measurable _)
  rw [IndepFun_iff_Indep] at hind ⊢
  exact indep_of_indep_of_le_left hind hYc.comap_le

/-- The filtration `σ(V_{j ∧ n} : j ∈ ℕ) ∨ σ(B_v : v ≤ u)` (the first `n + 1` uniform variables and
the past of `B`), relative to any σ-algebra `m₀` for which `B` and `V` are measurable. -/
lemma exists_filtration_iterate {m₀ : MeasurableSpace Ω} {V : ℕ → Ω → ℝ}
    (hBm : ∀ t, Measurable[m₀] (B t)) {n : ℕ} (hVm : ∀ j ≤ n, Measurable[m₀] (V j)) :
    ∃ 𝔉 : @Filtration Ω ℝ≥0 _ m₀, ∀ u, 𝔉 u =
      (⨆ j, MeasurableSpace.comap (V (min j n)) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance :=
  ⟨{ seq := fun u ↦ (⨆ j, MeasurableSpace.comap (V (min j n)) inferInstance) ⊔
        ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance
     mono' := fun _ t hst ↦ sup_le_sup_left (iSup₂_le fun v hv ↦
        le_iSup₂ (f := fun v (_ : v ≤ t) ↦ MeasurableSpace.comap (B v) inferInstance) v
          (hv.trans hst)) _
     le' := fun _ ↦ sup_le (iSup_le fun j ↦ (hVm (min j n) (min_le_right _ _)).comap_le)
        (iSup₂_le fun v _ ↦ (hBm v).comap_le) }, fun _ ↦ rfl⟩

section Iteration

variable {G : ℝ → ℝ × ℝ} {ρ σ : ℕ → Ω → WithTop ℝ≥0} {V : ℕ → Ω → ℝ}

/-- The stopping times `ρ_{j+1} = ρ_j + σ_j` of the iteration, `σ_j` the exit time of the path
restarted at `ρ_j` from `G(V_j)`, are stopping times up to `n` for every filtration of any
σ-algebra for which `B` is adapted and `V_0, …, V_{n-1}` are measurable at time `0`. -/
lemma isStoppingTime_iterate {m₀ : MeasurableSpace Ω} {𝔉 : @Filtration Ω ℝ≥0 _ m₀}
    (hBa : Adapted 𝔉 B) (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hG : Measurable G) {n : ℕ}
    (hV : ∀ k < n, Measurable[𝔉 0] (V k))
    (hσ : ∀ j, σ j = hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
        ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
          (Ici 0) 0)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (hρs : ∀ j ω, ρ (j + 1) ω = ρ j ω + σ j ω) :
    ∀ k ≤ n, IsStoppingTime 𝔉 (ρ k) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [show ρ 0 = fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) from funext hρ0]
    exact isStoppingTime_const 𝔉 0
  | succ k ih =>
    intro hk
    rw [show ρ (k + 1) = fun ω ↦ ρ k ω + σ k ω from funext (hρs k), hσ k]
    have hVk := hV k (by omega)
    exact isStoppingTime_add_exit hBa hBc (ih (by omega))
      (measurable_fst.comp (hG.comp hVk)) (measurable_snd.comp (hG.comp hVk))

/-- The times `ρ_k`, `k ≤ N`, and the values `B(ρ_k)` are measurable at the stopping time `ρ_N`. -/
lemma measurable_iterate_at {m₀ : MeasurableSpace Ω} {𝔉 : @Filtration Ω ℝ≥0 _ m₀}
    (hBa : Adapted 𝔉 B) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {N : ℕ}
    (hρ : ∀ k ≤ N, IsStoppingTime 𝔉 (ρ k)) (hmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω) {k : ℕ}
    (hk : k ≤ N) :
    Measurable[(hρ N le_rfl).measurableSpace] (fun ω ↦ ((ρ k ω).untopA : ℝ)) ∧
      Measurable[(hρ N le_rfl).measurableSpace] (stoppedValue B (ρ k)) := by
  have hle : (hρ k hk).measurableSpace ≤ (hρ N le_rfl).measurableSpace :=
    (hρ k hk).measurableSpace_mono (hρ N le_rfl) fun ω ↦
      monotone_nat_of_le_succ (fun j ↦ hmono j ω) hk
  have hprog := hBa.stronglyAdapted.isStronglyProgressive_of_continuous hBc
  refine ⟨?_, (measurable_stoppedValue hprog (hρ k hk)).mono hle le_rfl⟩
  exact ((WithTop.measurable_untopA.comp (hρ k hk).measurable).coe_nnreal_real).mono hle le_rfl

/-- In the setting of [INC-P001, Lemma `lem:skor`], for every `n` there is a filtration for which
`B` is a Brownian motion, `V_0, …, V_n` are measurable at time `0` and `ρ_0, …, ρ_{n+1}` are
stopping times: `σ(V_{j ∧ n} : j ∈ ℕ) ∨ σ(B_v : v ≤ u)` (`isFilteredPreBrownianReal_skorokhod`). -/
lemma exists_brownian_iterate (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hG : Measurable G) (hVm : ∀ j, Measurable (V j))
    (hVB : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (hσ : ∀ j, σ j = hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
        ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
          (Ici 0) 0)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (hρs : ∀ j ω, ρ (j + 1) ω = ρ j ω + σ j ω) (n : ℕ) :
    ∃ 𝔉 : Filtration ℝ≥0 mΩ, IsFilteredPreBrownianReal 𝔉 B P ∧
      (∀ k ≤ n, Measurable[𝔉 0] (V k)) ∧ ∀ k ≤ n + 1, IsStoppingTime 𝔉 (ρ k) := by
  obtain ⟨𝔉, h𝔉⟩ := exists_filtration_iterate hBm (n := n) (fun j _ ↦ hVm j)
  have hVB' : IndepFun (fun ω j ↦ V (min j n) ω) (fun ω t ↦ B t ω) P :=
    hVB.comp (φ := fun x j ↦ x (min j n)) (ψ := id)
      (measurable_pi_iff.2 fun j ↦ measurable_pi_apply _) measurable_id
  have h𝔉B := isFilteredPreBrownianReal_skorokhod hB hBm (fun j ↦ V (min j n))
    (fun j ↦ hVm _) hVB' 𝔉 h𝔉
  have hV0 : ∀ k ≤ n, Measurable[𝔉 0] (V k) := fun k hk ↦ by
    have hk' : V k = V (min k n) := by rw [min_eq_left hk]
    rw [h𝔉 0, hk']
    exact Measurable.of_comap_le ((le_iSup (fun j ↦
      MeasurableSpace.comap (V (min j n)) inferInstance) k).trans le_sup_left)
  exact ⟨𝔉, h𝔉B, hV0, isStoppingTime_iterate h𝔉B.adapted hBc hG (n := n + 1)
    (fun k hk ↦ hV0 k (by omega)) hσ hρ0 hρs⟩

omit [IsProbabilityMeasure P] in
/-- **The pair of a step is the exit pair of the restarted path**: where `ρ_j` and `σ_j` are finite,
`(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` is the canonical exit pair (`measurable_exitPair`) of
`(V_j, W^{(j)})`, `W^{(j)}` the path restarted at `ρ_j` as an element of `C(ℝ≥0, ℝ)`. -/
lemma ae_pair_eq_exitPair (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hσ : ∀ j, σ j = hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
        ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
          (Ici 0) 0)
    (hρs : ∀ j ω, ρ (j + 1) ω = ρ j ω + σ j ω) {j : ℕ} (hfin : ∀ᵐ ω ∂P, ρ j ω ≠ ⊤)
    (hfinσ : ∀ᵐ ω ∂P, σ j ω ≠ ⊤) :
    ∀ᵐ ω ∂P, ((((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
        stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω)) =
      (fun p : ℝ × C(ℝ≥0, ℝ) ↦
        (((hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
            max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0 p).untopA : ℝ),
          p.2 (hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
            max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0 p).untopA))
        (V j ω, (⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω,
          continuous_stoppedValue_add_const_sub_stoppedValue (ρ j) (hBc ω)⟩ : C(ℝ≥0, ℝ))) := by
  filter_upwards [hfin, hfinσ] with ω h1 h2
  have huA : ∀ x : ℝ≥0, (x : WithTop ℝ≥0).untopA = x := fun x ↦ by
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hh : hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
      max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0
        (V j ω, (⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω,
          continuous_stoppedValue_add_const_sub_stoppedValue (ρ j) (hBc ω)⟩ : C(ℝ≥0, ℝ))) =
        σ j ω := by
    rw [hσ j]
    rfl
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h2
  rw [hh]
  simp only [ContinuousMap.coe_mk, stoppedValue, hρs j ω, ← hr, ← hs, ← WithTop.coe_add, huA]
  ext <;> simp

end Iteration

section Canonical

variable {G : ℝ → ℝ × ℝ}

/-- On the canonical space `ℝ × C(ℝ≥0, ℝ)` of a uniform variable and a path, the exit time of the
path from `G(v)` and the exit value form a measurable function of `(v, w)`. -/
lemma measurable_exitPair (hG : Measurable G) :
    Measurable fun p : ℝ × C(ℝ≥0, ℝ) ↦
      (((hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦ max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2))
          (Ici 0) 0 p).untopA : ℝ),
        p.2 (hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
          max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0 p).untopA) := by
  obtain ⟨𝒞, h𝒞⟩ := exists_filtration_iterate (Ω := ℝ × C(ℝ≥0, ℝ))
    (B := fun t q ↦ q.2 t) (V := fun _ q ↦ q.1)
    (fun t ↦ (continuous_eval_const t).measurable.comp measurable_snd)
    (n := 0) (fun _ _ ↦ measurable_fst)
  have hWa : Adapted 𝒞 fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦ q.2 t := fun u ↦ by
    rw [h𝒞 u]
    exact Measurable.of_comap_le ((le_iSup₂ (f := fun v (_ : v ≤ u) ↦
      MeasurableSpace.comap (fun q : ℝ × C(ℝ≥0, ℝ) ↦ q.2 v) inferInstance) u le_rfl).trans
        le_sup_right)
  have hV : Measurable[𝒞 0] fun q : ℝ × C(ℝ≥0, ℝ) ↦ q.1 := by
    rw [h𝒞 0]
    exact Measurable.of_comap_le ((le_iSup (fun j : ℕ ↦
      MeasurableSpace.comap (fun q : ℝ × C(ℝ≥0, ℝ) ↦ q.1) inferInstance) 0).trans le_sup_left)
  have hWc : ∀ q : ℝ × C(ℝ≥0, ℝ), Continuous fun t ↦ q.2 t := fun q ↦ q.2.continuous
  have hτ := isStoppingTime_exit hWa hWc (measurable_fst.comp (hG.comp hV))
    (measurable_snd.comp (hG.comp hV))
  have hprog := hWa.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  exact (measurable_untopA_real hτ).prodMk
    ((measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl)

end Canonical

section Main

variable {G : ℝ → ℝ × ℝ} {ρ σ : ℕ → Ω → WithTop ℝ≥0} {V : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The pairs `(ρ_{i+1} - ρ_i, B(ρ_{i+1}) - B(ρ_i))`, `i ≤ n`, are measurable at the stopping time
`ρ_{n+1}`. -/
lemma measurable_pairs_iterate {m₀ : MeasurableSpace Ω} {𝔉 : @Filtration Ω ℝ≥0 _ m₀}
    (hBa : Adapted 𝔉 B) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω) {n : ℕ} (hst : ∀ k ≤ n + 1, IsStoppingTime 𝔉 (ρ k)) :
    Measurable[(hst (n + 1) le_rfl).measurableSpace] (fun ω (i : Finset.Iic n) ↦
      (((ρ (i + 1) ω).untopA : ℝ) - ((ρ i ω).untopA : ℝ),
        stoppedValue B (ρ (i + 1)) ω - stoppedValue B (ρ i) ω)) := by
  refine (@measurable_pi_iff Ω (Finset.Iic n) (fun _ ↦ ℝ × ℝ)
    (hst (n + 1) le_rfl).measurableSpace _ _).2 fun i ↦ ?_
  have hi : (i : ℕ) ≤ n := Finset.mem_Iic.1 i.property
  obtain ⟨a1, b1⟩ := measurable_iterate_at hBa hBc hst hmono (k := i + 1) (by omega)
  obtain ⟨a0, b0⟩ := measurable_iterate_at hBa hBc hst hmono (k := i) (by omega)
  exact (a1.sub a0).prodMk (b1.sub b0)

/-- **The next uniform variable is independent of the past pairs**: `V_{n+1}` is independent of the
pairs `(ρ_{i+1} - ρ_i, B(ρ_{i+1}) - B(ρ_i))`, `i ≤ n`. These are measurable for the σ-algebra
`σ(V_0, …, V_n) ∨ σ(B)` (`measurable_pairs_iterate`, for the filtration of that σ-algebra), and
`V_{n+1}` is independent of `σ(V_{j ∧ n} : j) ⊔ σ(B)` (Tau Ceti's `Indep.sup_left`). -/
lemma indepFun_uniform_pairs (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hG : Measurable G) (hVm : ∀ j, Measurable (V j))
    (hVi : iIndepFun V P) (hVB : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (hσ : ∀ j, σ j = hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
        ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
          (Ici 0) 0)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (hρs : ∀ j ω, ρ (j + 1) ω = ρ j ω + σ j ω)
    (hmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω) (n : ℕ) :
    IndepFun (V (n + 1)) (fun ω (i : Finset.Iic n) ↦
      (((ρ (i + 1) ω).untopA : ℝ) - ((ρ i ω).untopA : ℝ),
        stoppedValue B (ρ (i + 1)) ω - stoppedValue B (ρ i) ω)) P := by
  have hBm' : ∀ t, Measurable[⨆ u : ℝ≥0, ((⨆ j, MeasurableSpace.comap (V (min j n))
      inferInstance) ⊔ ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance)] (B t) :=
    fun t ↦ Measurable.of_comap_le ((le_iSup₂ (f := fun v (_ : v ≤ t) ↦
      MeasurableSpace.comap (B v) inferInstance) t le_rfl).trans (le_sup_right.trans
        (le_iSup (fun u : ℝ≥0 ↦ (⨆ j, MeasurableSpace.comap (V (min j n)) inferInstance) ⊔
          ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance) t)))
  have hVm' : ∀ j ≤ n, Measurable[⨆ u : ℝ≥0, ((⨆ j, MeasurableSpace.comap (V (min j n))
      inferInstance) ⊔ ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance)] (V j) :=
    fun j hj ↦ by
      have hj' : V j = V (min j n) := by rw [min_eq_left hj]
      rw [hj']
      exact Measurable.of_comap_le ((le_iSup (fun j ↦
        MeasurableSpace.comap (V (min j n)) inferInstance) j).trans (le_sup_left.trans
          (le_iSup (fun u : ℝ≥0 ↦ (⨆ j, MeasurableSpace.comap (V (min j n)) inferInstance) ⊔
            ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance) 0)))
  obtain ⟨𝔉, h𝔉⟩ := exists_filtration_iterate hBm' hVm'
  have hBa : Adapted 𝔉 B := fun u ↦ by
    rw [h𝔉 u]
    exact Measurable.of_comap_le ((le_iSup₂ (f := fun v (_ : v ≤ u) ↦
      MeasurableSpace.comap (B v) inferInstance) u le_rfl).trans le_sup_right)
  have hV0 : ∀ k ≤ n, Measurable[𝔉 0] (V k) := fun k hk ↦ by
    have hk' : V k = V (min k n) := by rw [min_eq_left hk]
    rw [h𝔉 0, hk']
    exact Measurable.of_comap_le ((le_iSup (fun j ↦
      MeasurableSpace.comap (V (min j n)) inferInstance) k).trans le_sup_left)
  have hst := isStoppingTime_iterate hBa hBc hG (n := n + 1) (fun k hk ↦ hV0 k (by omega)) hσ
    hρ0 hρs
  have hZ := (measurable_pairs_iterate hBa hBc hmono hst).mono
    (hst (n + 1) le_rfl).measurableSpace_le le_rfl
  have hQ : (⨆ u : ℝ≥0, ((⨆ j, MeasurableSpace.comap (V (min j n)) inferInstance) ⊔
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance)) ≤
      MeasurableSpace.comap (fun ω j ↦ V (min j n) ω) inferInstance ⊔
        MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
    refine iSup_le fun u ↦ sup_le (iSup_le fun j ↦ ?_) (iSup₂_le fun v _ ↦ ?_)
    · exact ((measurable_pi_apply j).comp
        (comap_measurable (fun ω (j : ℕ) ↦ V (min j n) ω))).comap_le.trans le_sup_left
    · exact ((measurable_pi_apply v).comp
        (comap_measurable (fun ω (t : ℝ≥0) ↦ B t ω))).comap_le.trans le_sup_right
  have hXV' : IndepFun (V (n + 1)) (fun ω j ↦ V (min j n) ω) P := by
    have h := hVi.indepFun_finset {n + 1} (Finset.range (n + 1))
      (Finset.disjoint_singleton_left.2 (by simp)) hVm
    have h1 : Measurable fun x : ({n + 1} : Finset ℕ) → ℝ ↦
        x ⟨n + 1, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
    have h2 : Measurable fun (x : Finset.range (n + 1) → ℝ) (j : ℕ) ↦
        x ⟨min j n, Finset.mem_range.2 (by omega)⟩ :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
    exact h.comp h1 h2
  have hXV'B : IndepFun (fun ω ↦ (V (n + 1) ω, fun j ↦ V (min j n) ω)) (fun ω t ↦ B t ω) P :=
    hVB.comp (φ := fun x ↦ (x (n + 1), fun j ↦ x (min j n))) (ψ := id)
      ((measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_apply _))
      measurable_id
  -- `σ(V_{j ∧ n} : j) ⊔ σ(B)` is independent of `V_{n + 1}` (Tau Ceti's `Indep.sup_left`)
  rw [IndepFun_iff_Indep] at hXV' hXV'B ⊢
  change Indep (MeasurableSpace.comap (fun ω ↦ (V (n + 1) ω, fun j ↦ V (min j n) ω))
    (MeasurableSpace.prod _ _)) _ P at hXV'B
  rw [MeasurableSpace.comap_prodMk, sup_comm] at hXV'B
  have hXQ := hXV'.symm.sup_left hXV'B.symm (measurable_pi_iff.2 fun j ↦ hVm _).comap_le
    (measurable_pi_iff.2 hBm).comap_le (hVm (n + 1)).comap_le
  exact indep_of_indep_of_le_right hXQ.symm (hZ.comap_le.trans hQ)

/-- **The iteration** [INC-P001, Lemma `lem:skor`]: for a map `G` with the properties of
`exists_exit_embedding_moment` and the stopping times `ρ_{j+1} = ρ_j + σ_j`, the `ρ_j` are almost
surely finite, the pairs `(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` are i.i.d., `B(ρ_1) ∼ ν`,
`E ρ_1 = 1` and `E ρ_1² ≤ (5/3 + 2 √(2/3)) m₄`.

Each pair is, almost surely, a fixed measurable function of `(V_j, W^{(j)})`, `W^{(j)}` the path
restarted at `ρ_j` in `C(ℝ≥0, ℝ)` (`ae_pair_eq_exitPair`, `measurable_exitPair`), and
`(V_j, W^{(j)})` has the law `law(V_0) ⊗ wienerMeasure` (`restartPath_indepFun_hasLaw` for the
filtration of `exists_brownian_iterate`): the pairs are identically distributed. For the
independence, the pair `j = n + 1` is independent of the pairs `≤ n`, `Z`: `W^{(n+1)}` is
independent of `(V_{n+1}, Z)`, measurable at `ρ_{n+1}` (strong Markov property), and `V_{n+1}`
is independent of `Z`, which is measurable for `σ(V_0, …, V_n) ∨ σ(B)` (the same stopping times,
for the filtration of that σ-algebra, `indepFun_uniform_pairs`); then
Tau Ceti's `Indep.sup_left` and LML's `iIndepFun_nat_iff_forall_indepFun`. -/
theorem iterate_embedding {ν : Measure ℝ} (hG : Measurable G)
    (hGe : ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}, IsFilteredPreBrownianReal ℱ W P →
        (∀ ω, Continuous fun t ↦ W t ω) → ∀ {V : Ω → ℝ}, Measurable[ℱ 0] V →
        pdf.IsUniform V (Icc 0 1) P →
        IsStoppingTime ℱ (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0) ∧
        (∀ᵐ ω ∂P, hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω ≠ ⊤) ∧
        HasLaw (stoppedValue W (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0)) ν P ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
          ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂ν))
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hVm : ∀ j, Measurable (V j))
    (hV : ∀ j, pdf.IsUniform (V j) (Icc 0 1) P) (hVi : iIndepFun V P)
    (hVB : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (hσ : ∀ j, σ j = hittingAfter (fun (u : ℝ≥0) ω ↦
      max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
        ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
          (Ici 0) 0)
    (hρ0 : ∀ ω, ρ 0 ω = 0) (hρs : ∀ j ω, ρ (j + 1) ω = ρ j ω + σ j ω) :
    (∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤) ∧
      iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω)) P ∧
      (∀ j, IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          stoppedValue B (ρ 1) ω - stoppedValue B (ρ 0) ω)) P P) ∧
      HasLaw (stoppedValue B (ρ 1)) ν P ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
        ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂ν) := by
  have hM0 := exists_brownian_iterate hB hBm hBc hG hVm hVB hσ hρ0 hρs
  have hmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω := fun j ω ↦ by
    rw [hρs]
    exact le_self_add
  -- one step at every `ρ_j`
  have hstep : ∀ j, (∀ᵐ ω ∂P, ρ j ω ≠ ⊤) → ∀ᵐ ω ∂P, σ j ω ≠ ⊤ := fun j hj ↦ by
    obtain ⟨𝔉, h𝔉B, hV0, hst⟩ := hM0 j
    have := (exit_after_embedding hGe h𝔉B hBc (hst j (by omega)) hj (hV0 j le_rfl) (hV j)).1
    rwa [← hσ j] at this
  have hfin : ∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤ := by
    intro j
    induction j with
    | zero => exact ae_of_all _ fun ω ↦ by rw [hρ0]; exact WithTop.zero_ne_top
    | succ j ih =>
      filter_upwards [ih, hstep j ih] with ω h1 h2
      rw [hρs]
      exact WithTop.add_ne_top.2 ⟨h1, h2⟩
  have hfinσ : ∀ j, ∀ᵐ ω ∂P, σ j ω ≠ ⊤ := fun j ↦ hstep j (hfin j)
  -- the first step: the law of `B(ρ_1)` and the moments of `ρ_1 = σ_0`
  have hρ1 : ∀ ω, ρ 1 ω = σ 0 ω := fun ω ↦ by rw [hρs, hρ0, zero_add]
  obtain ⟨𝔉₀, h𝔉₀B, hV₀, hst₀⟩ := hM0 0
  obtain ⟨-, hlaw0, hmean0, hsq0⟩ :=
    exit_after_embedding hGe h𝔉₀B hBc (hst₀ 0 (by omega)) (hfin 0) (hV₀ 0 le_rfl) (hV 0)
  rw [← hσ 0] at hlaw0 hmean0 hsq0
  have hlaw1 : HasLaw (stoppedValue B (ρ 1)) ν P := by
    refine hlaw0.congr ?_
    filter_upwards [hfinσ 0, hB.eval_zero_ae_eq_zero] with ω h1 h2
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h1
    have huA : ∀ x : ℝ≥0, (x : WithTop ℝ≥0).untopA = x := fun x ↦ by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    simp only [stoppedValue, hρ1, hρ0, ← hs, zero_add, huA]
    rw [show ((0 : WithTop ℝ≥0)).untopA = 0 from rfl, h2, sub_zero]
  -- the canonical exit pair and the restarted paths
  set F : ℝ × C(ℝ≥0, ℝ) → ℝ × ℝ := fun p ↦
    (((hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
        max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0 p).untopA : ℝ),
      p.2 (hittingAfter (fun t (q : ℝ × C(ℝ≥0, ℝ)) ↦
        max ((G q.1).1 - q.2 t) (q.2 t - (G q.1).2)) (Ici 0) 0 p).untopA) with hF
  have hFm : Measurable F := measurable_exitPair hG
  set Y : ℕ → Ω → C(ℝ≥0, ℝ) := fun j ω ↦
    ⟨fun u ↦ stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω,
      continuous_stoppedValue_add_const_sub_stoppedValue (ρ j) (hBc ω)⟩ with hY
  have hpe : ∀ j, (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
      stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω)) =ᵐ[P]
        fun ω ↦ F (V j ω, Y j ω) := fun j ↦
    ae_pair_eq_exitPair hBc hσ hρs (hfin j) (hfinσ j)
  have hYm : ∀ j, Measurable (Y j) := fun j ↦ by
    obtain ⟨𝔉, h𝔉B, -, hst⟩ := hM0 j
    have hprog := h𝔉B.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hBc
    have hτ := hst j (by omega)
    refine ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_
    exact ((measurable_stoppedValue hprog (hτ.add_nnreal t)).mono
      (hτ.add_nnreal t).measurableSpace_le le_rfl).sub
      ((measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl)
  have hgm : ∀ j, Measurable fun ω ↦ (V j ω, Y j ω) := fun j ↦ (hVm j).prodMk (hYm j)
  have hmap : ∀ j, P.map (fun ω ↦ (V j ω, Y j ω)) =
      (P.map (V 0)).prod TauCeti.wienerMeasure := fun j ↦ by
    obtain ⟨𝔉, h𝔉B, hV0, hst⟩ := hM0 j
    have hτ := hst j (by omega)
    obtain ⟨hind, hlaw⟩ := restartPath_indepFun_hasLaw h𝔉B hBc hτ (hfin j) (Z := V j)
      ((hV0 j le_rfl).mono (hτ.le_measurableSpace_of_const_le fun _ ↦ zero_le) le_rfl)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hVm j).aemeasurable
      (hYm j).aemeasurable).1 hind.symm, hlaw.map_eq, (hV j).map_eq, (hV 0).map_eq]
  have hpm : ∀ j, AEMeasurable (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
      stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω)) P := fun j ↦
    (hFm.comp (hgm j)).aemeasurable.congr (hpe j).symm
  refine ⟨hfin, ?_, ?_, hlaw1, by simp_rw [hρ1]; exact hmean0, by simp_rw [hρ1]; exact hsq0⟩
  · -- independence
    refine (iIndepFun_nat_iff_forall_indepFun hpm).2 fun n ↦ ?_
    obtain ⟨𝔉, h𝔉B, hV0, hst⟩ := hM0 (n + 1)
    have hst' : ∀ k ≤ n + 1, IsStoppingTime 𝔉 (ρ k) := fun k hk ↦ hst k (by omega)
    have hτ := hst' (n + 1) le_rfl
    have hZτ := measurable_pairs_iterate h𝔉B.adapted hBc hmono hst'
    have hXτ : Measurable[hτ.measurableSpace] (V (n + 1)) :=
      (hV0 (n + 1) le_rfl).mono (hτ.le_measurableSpace_of_const_le fun _ ↦ zero_le) le_rfl
    obtain ⟨hYXZ, -⟩ := restartPath_indepFun_hasLaw h𝔉B hBc hτ (hfin (n + 1))
      (hXτ.prodMk hZτ)
    have hZm := hZτ.mono hτ.measurableSpace_le le_rfl
    have hXZ := indepFun_uniform_pairs hBm hBc hG hVm hVi hVB hσ hρ0 hρs hmono n
    -- `σ(V_{n + 1}) ⊔ σ(W^{(n+1)})` is independent of the past pairs (`Indep.sup_left`)
    rw [IndepFun_iff_Indep] at hXZ hYXZ
    have hXYZ := hXZ.sup_left
      (indep_of_indep_of_le_right hYXZ (MeasurableSpace.comap_prodMk (V (n + 1)) _).ge)
      (hVm _).comap_le (hYm (n + 1)).comap_le hZm.comap_le
    have hXYZ' : Indep (MeasurableSpace.comap (fun ω ↦ (V (n + 1) ω, Y (n + 1) ω)) inferInstance)
        _ P := indep_of_indep_of_le_left hXYZ (MeasurableSpace.comap_prodMk _ _).le
    rw [← IndepFun_iff_Indep] at hXYZ'
    exact (hXYZ'.comp hFm measurable_id).congr (hpe (n + 1)).symm EventuallyEq.rfl
  · -- identical distribution
    intro j
    have hpe0 : (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
        stoppedValue B (ρ 1) ω - stoppedValue B (ρ 0) ω)) =ᵐ[P] fun ω ↦ F (V 0 ω, Y 0 ω) := hpe 0
    refine ⟨hpm j, hpm 0, ?_⟩
    calc P.map (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          stoppedValue B (ρ (j + 1)) ω - stoppedValue B (ρ j) ω))
        = P.map (fun ω ↦ F (V j ω, Y j ω)) := Measure.map_congr (hpe j)
      _ = (P.map fun ω ↦ (V j ω, Y j ω)).map F := (Measure.map_map hFm (hgm j)).symm
      _ = (P.map fun ω ↦ (V 0 ω, Y 0 ω)).map F := by rw [hmap j, hmap 0]
      _ = P.map (fun ω ↦ F (V 0 ω, Y 0 ω)) := Measure.map_map hFm (hgm 0)
      _ = _ := (Measure.map_congr hpe0).symm

end Main

/-- [INC-P001, Lemma `lem:skor`] **Skorokhod embedding of a random walk**: the frozen statement
`Incognita.Statements.P001.skorokhod_embedding`. The map `G` of `exists_exit_embedding_moment` draws
the intervals; `ρ_0 = 0` and `ρ_{j+1} = ρ_j + σ_j`, `σ_j` the exit time from `G(V_j)` of the path
restarted at `ρ_j` (defined by recursion on `j`). They are stopping times of `𝔅`
(`isStoppingTime_iterate`), nondecreasing, and `iterate_embedding` gives the rest. -/
theorem skorokhod_embedding
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (nubar : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure nubar]
    (h1 : ∫ y, y ∂nubar = 0) (h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (h4 : MeasureTheory.Integrable (fun y ↦ y ^ 4) nubar)
    (m₄ vbar : ℝ) (hm₄ : m₄ = ∫ y, y ^ 4 ∂nubar)
    (hvbar : vbar = (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄)
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (V : ℕ → Ω → ℝ) (hVm : ∀ j, Measurable (V j))
    (hV : ∀ j, MeasureTheory.pdf.IsUniform (V j) (Set.Icc 0 1) P)
    (hVi : ProbabilityTheory.iIndepFun V P)
    (hVB : ProbabilityTheory.IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ B t ω) P)
    (𝔅 : MeasureTheory.Filtration NNReal mΩ)
    (h𝔅 : ∀ u, 𝔅 u = (⨆ j, MeasurableSpace.comap (V j) inferInstance) ⊔
      ⨆ v, ⨆ (_ : v ≤ u), MeasurableSpace.comap (B v) inferInstance) :
    ∃ ρ : ℕ → Ω → WithTop NNReal,
      (∀ ω, ρ 0 ω = 0) ∧ (∀ j ω, ρ j ω ≤ ρ (j + 1) ω) ∧
      (∀ j, MeasureTheory.IsStoppingTime 𝔅 (ρ j)) ∧ (∀ j, ∀ᵐ ω ∂P, ρ j ω ≠ ⊤) ∧
      ProbabilityTheory.iIndepFun (fun j ω ↦
        (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω)) P ∧
      (∀ j, ProbabilityTheory.IdentDistrib
        (fun ω ↦ (((ρ (j + 1) ω).untopA : ℝ) - ((ρ j ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ (j + 1)) ω - MeasureTheory.stoppedValue B (ρ j) ω))
        (fun ω ↦ (((ρ 1 ω).untopA : ℝ) - ((ρ 0 ω).untopA : ℝ),
          MeasureTheory.stoppedValue B (ρ 1) ω - MeasureTheory.stoppedValue B (ρ 0) ω)) P P) ∧
      ProbabilityTheory.HasLaw (MeasureTheory.stoppedValue B (ρ 1)) nubar P ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ∂P = 1 ∧
      ∫⁻ ω, ((ρ 1 ω).untopA : ENNReal) ^ 2 ∂P ≤ ENNReal.ofReal vbar := by
  obtain ⟨G, hG, -, hGe⟩ := exists_exit_embedding_moment h1 h2 h4
  subst hvbar hm₄
  have h𝔅B := isFilteredPreBrownianReal_skorokhod hB hBm V hVm hVB 𝔅 h𝔅
  -- the stopping times, by recursion
  obtain ⟨ρ, hρ0, hρs⟩ : ∃ ρ : ℕ → Ω → WithTop ℝ≥0, (∀ ω, ρ 0 ω = 0) ∧
      ∀ j ω, ρ (j + 1) ω = ρ j ω + hittingAfter (fun (u : ℝ≥0) ω ↦
        max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω))
          ((stoppedValue B (fun ω' ↦ ρ j ω' + u) ω - stoppedValue B (ρ j) ω) - (G (V j ω)).2))
            (Ici 0) 0 ω :=
    ⟨fun n ↦ Nat.rec (fun _ ↦ 0) (fun j r ω ↦ r ω + hittingAfter (fun (u : ℝ≥0) ω ↦
        max ((G (V j ω)).1 - (stoppedValue B (fun ω' ↦ r ω' + u) ω - stoppedValue B r ω))
          ((stoppedValue B (fun ω' ↦ r ω' + u) ω - stoppedValue B r ω) - (G (V j ω)).2))
            (Ici 0) 0 ω) n, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hmono : ∀ j ω, ρ j ω ≤ ρ (j + 1) ω := fun j ω ↦ by
    rw [hρs]
    exact le_self_add
  have hV0 : ∀ k, Measurable[𝔅 0] (V k) := fun k ↦ by
    rw [h𝔅 0]
    exact Measurable.of_comap_le ((le_iSup (fun j ↦
      MeasurableSpace.comap (V j) inferInstance) k).trans le_sup_left)
  have hst : ∀ j, IsStoppingTime 𝔅 (ρ j) := fun j ↦
    isStoppingTime_iterate h𝔅B.adapted hBc hG (n := j) (fun k _ ↦ hV0 k) (fun _ ↦ rfl) hρ0 hρs
      j le_rfl
  obtain ⟨hfin, hind, hid, hlaw, hmean, hsq⟩ :=
    iterate_embedding hG hGe hB hBm hBc hVm hV hVi hVB (fun _ ↦ rfl) hρ0 hρs
  exact ⟨ρ, hρ0, hmono, hst, hfin, hind, hid, hlaw, hmean, hsq⟩

end Incognita.P001
