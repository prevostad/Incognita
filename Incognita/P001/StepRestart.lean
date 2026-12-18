/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ClockFrozen
public import Incognita.P001.RestartFrozen

/-! # P001, `lem:g-step`, Step 3: nothing is read from the future

Step 3 of the proof of [INC-P001, Lemma `lem:g-step`], second claim: the process `Ŷ` (the arms
read at their own clocks) restarted at the level `q_j` of the copy cell `j`,
`Ŷ^{(j)}_k(r) = Ŷ_k(q_{jk} + r) - Ŷ_k(q_{jk})`, is a `K`-dimensional standard Brownian motion
independent of `ℐ_j = ℋ_{S_j} ∨ σ(Ŷ_k(r ∧ q_{jk}) : r ≥ 0, k)`.

The proof is the paper's: the clock level `L = C(S_j)` is below `q_j`; before `L`, the path of
`Ŷ` is known at time `S_j` (a hypothesis here, `hpast`); after `L`, `Ŷ^{S_j}` is a Brownian
motion independent of `ℋ_{S_j}` (`lem:g-time` at `s = S_j`, a hypothesis here); the path of `Ŷ`
stopped at `q_j` is the path stopped at `L` plus `Ŷ^{S_j}` stopped at `b = q_j - L`; and
`lem:g-restart`(a) (`restart_level`) restarts `Ŷ^{S_j}` at the `ℋ_{S_j}`-measurable level `b`.

## Main statements

* `Incognita.P001.restart_at_clock_level`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace Incognita.P001

/-- [INC-P001, Lemma `lem:g-step`, Step 3, first bullet of the second claim] **Before the clock
level `C(S)`, all is known at time `S`**: for adapted continuous `Z, C` with strictly increasing
clocks, `C(0) = 0`, and `Ŷ` with `Ŷ_k(C_k(t)) = Z_k(t)`, the variable `Ŷ_k(ℓ ∧ C_k(S))` is
`ℋ_S`-measurable for every `ℋ_S`-measurable level `ℓ ≥ 0` (the paper: `ℓ = r` constant). As in
the paper, it is `Z_k(σ)` with `C_k(σ) = ℓ ∧ C_k(S)`, `σ ≤ S` (the intermediate value theorem),
and `{σ ≤ v} = {ℓ ∧ C_k(S) ≤ C_k(v ∧ S)} ∈ ℋ_S`. -/
lemma measurable_yhat_min_clock {α : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (H : Filtration ℝ≥0 mΩ) (Z C : ℝ≥0 → Ω → α → ℝ) (hZa : Adapted H Z) (hCa : Adapted H C)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hC0 : ∀ ω, C 0 ω = 0) (hCm : ∀ ω k, StrictMono fun t ↦ C t ω k)
    (Yhat : ℝ → Ω → α → ℝ) (hYhat : ∀ t ω k, Yhat (C t ω k) ω k = Z t ω k) (S : ℝ≥0)
    (ℓ : Ω → ℝ) (hℓm : Measurable[H S] ℓ) (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (k : α) :
    Measurable[H S] fun ω ↦ Yhat (min (ℓ ω) (C S ω k)) ω k := by
  have hex : ∀ ω, ∃ u : ℝ≥0, u ≤ S ∧ C u ω k = min (ℓ ω) (C S ω k) := by
    intro ω
    have hc : ContinuousOn (fun t ↦ C t ω k) (Set.Icc 0 S) :=
      ((continuous_apply k).comp (hCc ω)).continuousOn
    have hCS : 0 ≤ C S ω k := by
      have h := (hCm ω k).monotone (zero_le : (0 : ℝ≥0) ≤ S)
      simp only [hC0] at h
      exact h
    obtain ⟨u, hu, hcu⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ S) hc
      (show min (ℓ ω) (C S ω k) ∈ Set.Icc (C 0 ω k) (C S ω k) by
        rw [hC0]
        exact ⟨le_min (hℓ0 ω) hCS, min_le_right _ _⟩)
    exact ⟨u, hu.2, hcu⟩
  choose σ hσS hσC using hex
  have hσm : Measurable[H S] σ := by
    let _ := H S
    refine measurable_of_Iic fun v ↦ ?_
    have hset : σ ⁻¹' Set.Iic v = {ω | min (ℓ ω) (C S ω k) ≤ C (min v S) ω k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, ← hσC ω]
      rw [(hCm ω k).le_iff_le]
      exact ⟨fun h ↦ le_min h (hσS ω), fun h ↦ h.trans (min_le_left _ _)⟩
    rw [hset]
    exact measurableSet_le (hℓm.min ((measurable_pi_apply k).comp (hCa S)))
      ((measurable_pi_apply k).comp ((hCa (min v S)).mono (H.mono (min_le_right _ _)) le_rfl))
  have hval : (fun ω ↦ Yhat (min (ℓ ω) (C S ω k)) ω k) = fun ω ↦ Z (min (σ ω) S) ω k := by
    funext ω
    rw [← hσC ω, hYhat, min_eq_left (hσS ω)]
  rw [hval]
  have hu : ∀ u : ℝ≥0, Measurable[H S] fun ω ↦ Z (min u S) ω k := fun u ↦
    (measurable_pi_apply k).comp ((hZa (min u S)).mono (H.mono (min_le_right _ _)) le_rfl)
  have huc := measurable_uncurry_of_continuous_of_measurable (m := H S)
    (u := fun u ω ↦ Z (min u S) ω k)
    (fun ω ↦ ((continuous_apply k).comp (hZc ω)).comp (continuous_id.min continuous_const)) hu
  exact huc.comp (hσm.prodMk (@measurable_id Ω (H S)))

/-- [INC-P001, Lemma `lem:g-step`, Step 3, second claim] **Restarting `Ŷ` at a level known in
advance.** Let `𝒢` be a σ-algebra (the paper's `ℋ_{S_j}`), `L` a `𝒢`-measurable level (the
paper's `C(S_j) ≥ 0`; the sign is not used) such that `Ŷ^L_k(r) = Ŷ_k(L_k + r) - Ŷ_k(L_k)` is
a `K`-dimensional standard Brownian motion independent of `𝒢`, with `Ŷ_k(r ∧ L_k)`
`𝒢`-measurable for every `r ≥ 0`, and `q ≥ L` a `𝒢`-measurable level. Then
`Ŷ_k(q_k + r) - Ŷ_k(q_k)` is a `K`-dimensional standard Brownian motion independent of
`𝒢 ∨ σ(Ŷ_k(r ∧ q_k) : r ≥ 0, k)`. -/
theorem restart_at_clock_level {α : Type*} [Finite α] {Ω : Type*} (G : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    (Yhat : ℝ → Ω → α → ℝ) (L : Ω → α → ℝ) (hLm : Measurable[G] L)
    (hWm : ∀ r : ℝ≥0, Measurable fun ω k ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k)
    (hWc : ∀ ω k, Continuous fun r : ℝ≥0 ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k)
    (hW : ∀ k, IsPreBrownianReal (fun r ω ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k) P)
    (hWi : iIndepFun (fun k ω (r : ℝ≥0) ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k) P)
    (hWG : Indep (MeasurableSpace.comap
      (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k) inferInstance) G P)
    (hpast : ∀ (r : ℝ≥0) k, Measurable[G] fun ω ↦ Yhat (min (r : ℝ) (L ω k)) ω k)
    (q : Ω → α → ℝ) (hqm : Measurable[G] q) (hLq : ∀ ω k, L ω k ≤ q ω k) :
    (∀ k, IsPreBrownianReal (fun r ω ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) P) ∧
    iIndepFun (fun k ω (r : ℝ≥0) ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) P ∧
    (∀ ω k, Continuous fun r : ℝ≥0 ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) ∧
    Indep (MeasurableSpace.comap
        (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) inferInstance)
      (G ⊔ MeasurableSpace.comap (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (min (r : ℝ) (q ω k)) ω k)
        inferInstance) P := by
  set W : ℝ≥0 → Ω → α → ℝ := fun r ω k ↦ Yhat (L ω k + r) ω k - Yhat (L ω k) ω k with hWdef
  set b : Ω → α → ℝ≥0 := fun ω k ↦ Real.toNNReal (q ω k - L ω k) with hb
  have hbm : Measurable[G] b :=
    (measurable_pi_iff.2 fun k ↦ (measurable_pi_apply k).real_toNNReal).comp (hqm.sub hLm)
  have hLb : ∀ ω k, L ω k + b ω k = q ω k := fun ω k ↦ by
    rw [hb, Real.coe_toNNReal _ (sub_nonneg.2 (hLq ω k))]
    ring
  obtain ⟨h1, h2, h3, h4⟩ := restart_level P G hG W hWm (fun ω ↦ continuous_pi (hWc ω)) hW hWi
    hWG b hbm
  -- the restarted `Ŷ^L` is the restarted `Ŷ`
  have hid : ∀ (r : ℝ≥0) ω k, W (b ω k + r) ω k - W (b ω k) ω k =
      Yhat (q ω k + r) ω k - Yhat (q ω k) ω k := fun r ω k ↦ by
    simp only [hWdef, NNReal.coe_add, ← add_assoc, hLb]
    ring
  simp only [hid] at h1 h2 h3 h4
  refine ⟨h1, h2, h3, indep_of_indep_of_le_right h4 (sup_le le_sup_left ?_)⟩
  -- `Ŷ_k(r ∧ q_k) = Ŷ_k(r ∧ L_k) + Ŷ^L_k((r - L_k)^+ ∧ b_k)`
  have hsplit : ∀ (r : ℝ≥0) ω k, Yhat (min (r : ℝ) (q ω k)) ω k =
      Yhat (min (r : ℝ) (L ω k)) ω k + W (min (Real.toNNReal (r - L ω k)) (b ω k)) ω k := by
    intro r ω k
    rcases le_total (r : ℝ) (L ω k) with h | h
    · have h0 : Real.toNNReal (r - L ω k) = 0 := Real.toNNReal_of_nonpos (by linarith)
      rw [min_eq_left (h.trans (hLq ω k)), min_eq_left h, h0, min_eq_left zero_le]
      simp [hWdef]
    · have e : L ω k + ((min (Real.toNNReal (r - L ω k)) (b ω k) : ℝ≥0) : ℝ) =
          min (r : ℝ) (q ω k) := by
        rw [NNReal.coe_min, Real.coe_toNNReal _ (sub_nonneg.2 h), hb,
          Real.coe_toNNReal _ (sub_nonneg.2 (hLq ω k)), min_sub_sub_right]
        ring
      rw [min_eq_right h]
      simp only [hWdef]
      rw [e]
      ring
  -- the stopped `Ŷ^L` read at a `𝒢`-measurable time
  set S : Ω → ℝ≥0 → α → ℝ := fun ω r k ↦ W (min r (b ω k)) ω k with hS
  have hstop : ∀ (r : ℝ≥0) k, Measurable[G ⊔ MeasurableSpace.comap S inferInstance] fun ω ↦
      W (min (Real.toNNReal (r - L ω k)) (b ω k)) ω k := by
    intro r k
    have hu : ∀ ρ : ℝ≥0, Measurable[MeasurableSpace.comap S inferInstance]
        fun ω ↦ W (min ρ (b ω k)) ω k := fun ρ ↦
      (measurable_pi_apply k).comp ((measurable_pi_apply ρ).comp (comap_measurable S))
    have huc := measurable_uncurry_of_continuous_of_measurable
      (m := MeasurableSpace.comap S inferInstance)
      (u := fun ρ ω ↦ W (min ρ (b ω k)) ω k)
      (fun ω ↦ (hWc ω k).comp (continuous_id.min continuous_const)) hu
    have hτ : Measurable[G ⊔ MeasurableSpace.comap S inferInstance]
        fun ω ↦ Real.toNNReal (r - L ω k) :=
      ((measurable_const.sub ((measurable_pi_apply k).comp hLm)).real_toNNReal).mono
        le_sup_left le_rfl
    have hid' : @Measurable Ω Ω (G ⊔ MeasurableSpace.comap S inferInstance)
        (MeasurableSpace.comap S inferInstance) id :=
      (@measurable_id Ω (MeasurableSpace.comap S inferInstance)).mono le_sup_right le_rfl
    exact huc.comp (hτ.prodMk hid')
  refine Measurable.comap_le ?_
  refine @Measurable.of_eval Ω ℝ≥0 (fun _ ↦ α → ℝ) (G ⊔ MeasurableSpace.comap S inferInstance)
    _ _ fun r ↦ ?_
  refine @Measurable.of_eval Ω α (fun _ ↦ ℝ) (G ⊔ MeasurableSpace.comap S inferInstance)
    _ _ fun k ↦ ?_
  simp only [hsplit]
  exact ((hpast r k).mono le_sup_left le_rfl).add (hstop r k)

/-- [INC-P001, Lemma `lem:g-step`, Step 3, second claim] **Nothing is read from the future**, in
the setting of `lem:g-time` (the hypotheses of `clock_brownian`): for a time `S` and an
`ℋ_S`-measurable level `q ≥ C(S)`, the process `Ŷ^{(q)}_k(r) = Ŷ_k(q_k + r) - Ŷ_k(q_k)` is a
`K`-dimensional standard Brownian motion independent of `ℋ_S ∨ σ(Ŷ_k(r ∧ q_k) : r ≥ 0, k)`.
`clock_brownian` at `s = S`, `measurable_yhat_min_clock` and `restart_at_clock_level`; the
values of `Ŷ^{C(S)}` are measurable as limits of `Ŷ_k((C_k(S) + r) ∧ C_k(S + N))`, which are
eventually constant since the clocks have slopes at least `c₋ > 0`. -/
theorem restart_clock_at_level {α : Type*} [Fintype α] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (H : Filtration ℝ≥0 mΩ) (Z C : ℝ≥0 → Ω → α → ℝ)
    (hZa : Adapted H Z) (hCa : Adapted H C)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hZ0 : ∀ ω, Z 0 ω = 0) (hC0 : ∀ ω, C 0 ω = 0)
    (cminus cplus : ℝ) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus)
    (hslope : ∀ ω k (u t : ℝ≥0), u ≤ t →
      cminus * ((t : ℝ) - u) ≤ C t ω k - C u ω k ∧ C t ω k - C u ω k ≤ cplus * ((t : ℝ) - u))
    (hexp : ∀ h : α → ℝ, Martingale
      (fun t ω ↦ Real.exp (∑ k, h k * Z t ω k - 1 / 2 * ∑ k, h k ^ 2 * C t ω k)) H P)
    (Yhat : ℝ → Ω → α → ℝ) (hYhat : ∀ t ω k, Yhat (C t ω k) ω k = Z t ω k)
    (S : ℝ≥0) (q : Ω → α → ℝ) (hqm : Measurable[H S] q) (hCq : ∀ ω k, C S ω k ≤ q ω k) :
    (∀ k, IsPreBrownianReal (fun r ω ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) P) ∧
    iIndepFun (fun k ω (r : ℝ≥0) ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) P ∧
    (∀ ω k, Continuous fun r : ℝ≥0 ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) ∧
    Indep (MeasurableSpace.comap
        (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (q ω k + r) ω k - Yhat (q ω k) ω k) inferInstance)
      (H S ⊔ MeasurableSpace.comap (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (min (r : ℝ) (q ω k)) ω k)
        inferInstance) P := by
  obtain ⟨hW, hWi, hWc, hWG⟩ := clock_brownian P H Z C hZa hCa hZc hCc hZ0 hC0 cminus cplus
    hcminus hcc hslope hexp Yhat hYhat S
  have hCm : ∀ ω k, StrictMono fun t ↦ C t ω k := fun ω k u t hut ↦ by
    have h1 := (hslope ω k u t hut.le).1
    have h2 : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 (NNReal.coe_lt_coe.2 hut)
    nlinarith
  have hmin := measurable_yhat_min_clock H Z C hZa hCa hZc hCc hC0 hCm Yhat hYhat
  have hCS0 : ∀ ω k, 0 ≤ C S ω k := fun ω k ↦ by
    simpa [hC0] using (hCm ω k).monotone (zero_le : (0 : ℝ≥0) ≤ S)
  have hCSm : ∀ k, Measurable[H S] fun ω ↦ C S ω k := fun k ↦
    (measurable_pi_apply k).comp (hCa S)
  have hWm : ∀ r : ℝ≥0, Measurable fun ω k ↦ Yhat (C S ω k + r) ω k - Yhat (C S ω k) ω k := by
    intro r
    refine measurable_pi_iff.2 fun k ↦ Measurable.sub ?_ ?_
    · refine measurable_of_tendsto_metrizable
        (f := fun (N : ℕ) ω ↦ Yhat (min (C S ω k + r) (C (S + N) ω k)) ω k)
        (fun N ↦ (hmin (S + N) (fun ω ↦ C S ω k + r)
          (((hCSm k).mono (H.mono le_self_add) le_rfl).add_const _)
          (fun ω ↦ add_nonneg (hCS0 ω k) r.coe_nonneg) k).mono (H.le _) le_rfl)
        (tendsto_pi_nhds.2 fun ω ↦ tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_atTop.2 ⟨⌈(r : ℝ) / cminus⌉₊, fun N hN ↦ ?_⟩
      have h1 := (hslope ω k S (S + N) le_self_add).1
      have h2 : (r : ℝ) / cminus ≤ N := Nat.ceil_le.1 hN
      have h3 : (r : ℝ) ≤ cminus * N := by
        rwa [div_le_iff₀ hcminus, mul_comm] at h2
      simp only [NNReal.coe_add, NNReal.coe_natCast, add_sub_cancel_left] at h1
      change Yhat (C S ω k + r) ω k = Yhat (min (C S ω k + r) (C (S + N) ω k)) ω k
      rw [min_eq_left (by linarith)]
    · have h := (hmin S (fun ω ↦ C S ω k) (hCSm k) (fun ω ↦ hCS0 ω k) k).mono (H.le S) le_rfl
      simpa only [min_self] using h
  exact restart_at_clock_level (H S) P (H.le S) Yhat (C S) (hCa S) hWm hWc hW hWi hWG
    (fun r k ↦ hmin S (fun _ ↦ r) measurable_const (fun _ ↦ r.coe_nonneg) k) q hqm hCq

end Incognita.P001
