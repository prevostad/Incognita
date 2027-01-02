/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Exchange
public import Incognita.TransferBandits.RobustProfile

/-! # P021, prop:exchange: information against one alternative

[INC-P021, Proposition `prop:exchange`]: a learner whose regret exponent at an alternative
`(ν̃, ν̃')` is at most `b` collects an information of at least `(1 - b - γ) log T` against it, with
probability tending to `1`. For `b = 0` this is [INC-P016, Proposition `prop:exchange`]
(`Incognita.P016.exchange_rate_source`), whose bound at one horizon, `T^{-δ/4} Ẽ[T - N_a(T)]` for
the level `(1 - δ) log T`, is too weak for `b > 0`. So the proof starts again from the change of
measure (`Incognita.P016.change_of_measure`).

## Main statements

* `exists_measure_le_integral_onlineRegret` (Step 3): a learner that pulls the single best arm at
  most `T/2` times has a large regret.
* `tendsto_exchange`: prop:exchange.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P021

variable {α σ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P021, proof of Proposition `prop:exchange`, Steps 3 and 4] Markov's inequality: if `a` is
the single best arm of `ν`, there is `g > 0` such that an event on which `a` is pulled at most `T/2`
times has probability at most `2 E[R_T] / (g T)`. -/
lemma exists_measure_le_integral_onlineRegret {ν : Kernel α ℝ} {a : α}
    (ha : ∀ k, k ≠ a → 0 < gap ν k) :
    ∃ g : ℝ, 0 < g ∧ ∀ {𝒵 : Type*} [MeasurableSpace 𝒵] {T : ℕ}, 1 ≤ T →
      ∀ (Q : Measure (𝒵 × (Fin T → α × ℝ))) [IsProbabilityMeasure Q]
        {A : Set (𝒵 × (Fin T → α × ℝ))}, (∀ x ∈ A, (onlineCount a x.2 : ℝ) ≤ T / 2) →
        Q A ≤ ENNReal.ofReal (2 / (g * T) * ∫ x, onlineRegret ν x.2 ∂Q) := by
  classical
  obtain ⟨g, hg, hgle⟩ : ∃ g : ℝ, 0 < g ∧ ∀ k, k ≠ a → g ≤ gap ν k := by
    rcases (Finset.univ.erase a).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun k hk ↦ ?_⟩
      have : k ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
      simp [h] at this
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (gap ν) h
      exact ⟨gap ν k, ha k (Finset.ne_of_mem_erase hk), fun j hj ↦
        hmin j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)⟩
  refine ⟨g, hg, fun {𝒵} _ {T} hT Q _ {A} hA ↦ ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hint : Integrable (fun x : 𝒵 × (Fin T → α × ℝ) ↦ onlineRegret ν x.2) Q :=
    integrable_finsetSum _ fun k _ ↦ (integrable_onlineCount_snd k Q).const_mul _
  have hsub : A ⊆ {x | g * T / 2 ≤ onlineRegret ν x.2} := fun x hx ↦ by
    have h1 : (∑ k, (onlineCount k x.2 : ℝ)) = T := by exact_mod_cast P002.sum_onlineCount x.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
    have h2 : g * ∑ k ∈ Finset.univ.erase a, (onlineCount k x.2 : ℝ) ≤ onlineRegret ν x.2 := by
      rw [Finset.mul_sum, onlineRegret, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      exact le_add_of_nonneg_of_le (mul_nonneg gap_nonneg (Nat.cast_nonneg _))
        (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hgle k (Finset.ne_of_mem_erase hk)) (Nat.cast_nonneg _))
    have h3 := hA x hx
    change g * T / 2 ≤ onlineRegret ν x.2
    nlinarith
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all Q fun x ↦ onlineRegret_nonneg ν x.2) hint (g * T / 2)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

variable [Fintype σ] [MeasurableSpace σ]

/-- [INC-P021, Proposition `prop:exchange`] **Information against one alternative.** Let the sizes
form a size rule, let `a` be suboptimal for `ν`, and let `ν̃` differ from `ν` at `a` only, with
`m(ν̃_a) > μ⋆`. If the regret exponent of the learner at `(ν̃, ν̃')` is at most `b ≥ 0`, then, for
every `γ > 0`, the probability that `κ N_a(T) + ∑_j κ'_j N'_j(T) ≤ (1 - b - γ) log T` tends to `0`.
The paper's source laws differ at `a` only; this is not used, and the sum is over all the stacks. -/
lemma tendsto_exchange (hK : 2 ≤ Fintype.card α) {ν νt : Kernel α ℝ} {ν' νt' : Kernel (α × σ) ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits (α × σ)) (hνt : νt ∈ unitBandits α)
    (hνt' : νt' ∈ unitBandits (α × σ)) {ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ}
    (hρ : IsSourceStrategy ρ) {π : ℕ → PriorDataAlgorithm (Source (α × σ)) α} {a : α}
    (ha : (ν a)[id] < bestMean ν) (hoff : ∀ k, k ≠ a → νt k = ν k) (hat : bestMean ν < (νt a)[id])
    (hκ : klDiv (ν a) (νt a) ≠ ∞) (hκ' : ∀ j, klDiv (ν' j) (νt' j) ≠ ∞) {b γ : ℝ} (hb : 0 ≤ b)
    (hπ : regretExponent νt' ρ νt π ≤ b) (hγ : 0 < γ) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν π T
      {x | (klDiv (ν a) (νt a)).toReal * onlineCount a x.2 +
        ∑ j, (klDiv (ν' j) (νt' j)).toReal * sourceCount j x.1 ≤ (1 - b - γ) * Real.log T})
      atTop (𝓝 0) := by
  classical
  have hν1 := hν.1
  have hν'1 := hν'.1
  have hνt1 := hνt.1
  have hνt'1 := hνt'.1
  have hne : Nonempty α := ⟨a⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = (klDiv (ν a) (νt a)).toReal := ⟨_, rfl⟩
  obtain ⟨κ', hκ'def⟩ : ∃ κ' : α × σ → ℝ, κ' = fun j ↦ (klDiv (ν' j) (νt' j)).toReal := ⟨_, rfl⟩
  have hκ0 : 0 < klDiv (ν a) (νt a) := pos_iff_ne_zero.2 fun h ↦ by
    rw [klDiv_eq_zero_iff.1 h] at ha
    exact lt_asymm ha hat
  have hκpos : 0 < κ := hκdef ▸ ENNReal.toReal_pos hκ0.ne' hκ
  have hκ'0 : ∀ j, 0 ≤ κ' j := fun j ↦ by rw [hκ'def]; exact ENNReal.toReal_nonneg
  obtain ⟨g, hg, hmarkov⟩ := exists_measure_le_integral_onlineRegret (ν := νt) (a := a)
    fun k hk ↦ by
      rw [Relations.gap_eq_bestMean_sub, hoff k hk]
      linarith [P008.integral_id_le_bestMean ν k, P008.integral_id_le_bestMean νt a]
  -- the pair of instances as a structured model, for the likelihood ratio of the source data
  let M : StructuredModel Bool α (α × σ) :=
    { target := fun θ ↦ bif θ then νt else ν
      source := fun θ ↦ bif θ then νt' else ν'
      target_mem := fun θ ↦ by cases θ <;> assumption
      source_mem := fun θ ↦ by cases θ <;> assumption }
  -- a common bound `B log T` for the counts on the event
  obtain ⟨B, hB, hBκ, hBκ'⟩ : ∃ B : ℝ, 0 < B ∧ κ⁻¹ ≤ B ∧ ∀ j, (κ' j)⁻¹ ≤ B :=
    ⟨κ⁻¹ + ∑ j, (κ' j)⁻¹, add_pos_of_pos_of_nonneg (inv_pos.2 hκpos)
      (Finset.sum_nonneg fun j _ ↦ inv_nonneg.2 (hκ'0 j)),
      le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ inv_nonneg.2 (hκ'0 j)),
      fun j ↦ (Finset.single_le_sum (fun j _ ↦ inv_nonneg.2 (hκ'0 j)) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (inv_nonneg.2 hκpos.le))⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (α × σ), ∀ j, j ∈ S ↔ κ' j = 0 :=
    ⟨Finset.univ.filter fun j ↦ κ' j = 0, by simp⟩
  -- Step 1: the exceptional events of the source data and of the stack of `a`
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Set (Source (α × σ)), C = fun T : ℕ ↦ {s |
    (∀ j ∉ S, (sourceCount j s : ℝ) ≤ B * Real.log T) ∧
      ((∑ j ∈ {j | j ∉ S}, κ' j * sourceCount j s + γ / 4 * Real.log T : ℝ) : EReal) <
        priorLogRatio (sourceLaw ν' (ρ T)) (sourceLaw νt' (ρ T)) s} := ⟨_, rfl⟩
  have hClim : Tendsto (fun T ↦ sourceLaw ν' (ρ T) (C T)) atTop (𝓝 0) :=
    P018.tendsto_sourcePrior_lt_priorLogRatio (M := M) (θ := false) (ϑ := true) hκ' hρ hB
      (η := γ / 4) (by positivity) (S := S)
      (fun j hj ↦ ((ENNReal.toReal_eq_zero_iff _).1
        ((congrFun hκ'def j).symm.trans ((hS j).1 hj))).resolve_right (hκ' j))
      (fun T ↦ by rw [hC, hκ'def]; dsimp only; congr!)
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Set (ℕ → ℝ), D = fun T : ℕ ↦ {y | ∃ s : ℕ, (s : ℝ) ≤ B * Real.log T ∧
      (klDiv (ν a) (νt a)).toReal * s + γ / 4 * Real.log T <
        ∑ i ∈ Finset.range s, llr (ν a) (νt a) (y i)} := ⟨_, rfl⟩
  have hDlim : Tendsto (fun T ↦ (Measure.infinitePi fun _ : ℕ ↦ ν a) (D T)) atTop (𝓝 0) := by
    rw [hD]
    exact P016.tendsto_measure_exists_lt_sum_llr_of_measurePreserving hκ.lt_top
      (MeasurePreserving.id _) hB (by positivity)
  -- Steps 2 and 3, at one horizon
  have hstep : ∀ᶠ T : ℕ in atTop, sourceGame ν' ρ ν π T
      {x | κ * onlineCount a x.2 + ∑ j, κ' j * sourceCount j x.1 ≤ (1 - b - γ) * Real.log T} ≤
      sourceLaw ν' (ρ T) (C T) + (Measure.infinitePi fun _ : ℕ ↦ ν a) (D T) +
        ENNReal.ofReal (2 / g * (T : ℝ) ^ (-(γ / 4))) := by
    have hlog : ∀ᶠ T : ℕ in atTop, B * Real.log T ≤ T / 2 := by
      have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
        (c := (2 * B)⁻¹) (by positivity)
      filter_upwards [h] with T hT
      simp only [Function.comp_apply, id, Real.norm_natCast] at hT
      have h1 := (le_abs_self _).trans hT
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
      linarith
    filter_upwards [hlog, eventually_ge_atTop 1,
      (regretExponent_le_iff hνt hνt' hb).1 hπ (b + γ / 4) (by linarith)] with T hT hT1 hreg
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
    obtain ⟨E, hE⟩ : ∃ E : Set (Source (α × σ) × (Fin T → α × ℝ)), E = {x | κ * onlineCount a x.2 +
      ∑ j, κ' j * sourceCount j x.1 ≤ (1 - b - γ) * Real.log T} := ⟨_, rfl⟩
    have hEm : MeasurableSet E := by
      rw [hE]
      exact measurableSet_le ((measurable_const.mul (measurable_from_top.comp
        ((measurable_onlineCount a).comp measurable_snd))).add
        (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
          (measurable_from_top.comp ((measurable_pi_apply j).comp measurable_fst.fst))))
        measurable_const
    have hterm : ∀ (s : Source (α × σ)) j, 0 ≤ κ' j * sourceCount j s := fun s j ↦
      mul_nonneg (hκ'0 j) (Nat.cast_nonneg _)
    -- on the event, the counts are at most `B log T`
    have hcount : ∀ x ∈ E, (onlineCount a x.2 : ℝ) ≤ B * Real.log T ∧
        ∀ j ∉ S, (sourceCount j x.1 : ℝ) ≤ B * Real.log T := fun x hx ↦ by
      rw [hE] at hx
      have hx' : κ * onlineCount a x.2 + ∑ j, κ' j * sourceCount j x.1 ≤
        (1 - b - γ) * Real.log T := hx
      have h1 : (1 - b - γ) * Real.log T ≤ Real.log T :=
        mul_le_of_le_one_left hl (by linarith)
      have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hterm x.1 j
      have h3 : 0 ≤ κ * (onlineCount a x.2 : ℝ) := by positivity
      have key : ∀ {c n : ℝ}, 0 < c → c⁻¹ ≤ B → c * n ≤ Real.log T → n ≤ B * Real.log T :=
        fun {c n} hc hcB hn ↦ by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hcB hl)
          rw [inv_mul_eq_div, le_div_iff₀ hc]
          linarith
      refine ⟨key hκpos hBκ (by linarith), fun j hj ↦ key ((hκ'0 j).lt_of_ne fun h ↦
        hj ((hS j).2 h.symm)) (hBκ' j) ?_⟩
      have := Finset.single_le_sum (fun j _ ↦ hterm x.1 j) (Finset.mem_univ j)
      linarith
    -- the stack model
    obtain ⟨f, hfm, hf⟩ := P016.exists_priorGame_eq_map_priorStackHist (π T)
    have hφ : Measurable fun x : Source (α × σ) × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦
        (x.1, priorStackHist f T x) :=
      measurable_fst.prodMk (P016.measurable_priorStackHist hfm T)
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = priorStackMeasure (sourceLaw ν' (ρ T))
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν := ⟨_, rfl⟩
    have hgame : sourceGame ν' ρ ν π T E = μ {x | (x.1, priorStackHist f T x) ∈ E} := by
      rw [sourceGame, hf, Measure.map_apply hφ hEm, hμ]
      rfl
    have hgamet : priorStackMeasure (sourceLaw νt' (ρ T))
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) νt
          {x | (x.1, priorStackHist f T x) ∈ E} = sourceGame νt' ρ νt π T E := by
      rw [sourceGame, hf, Measure.map_apply hφ hEm]
      rfl
    have hcover : {x : Source (α × σ) × (ℕ → unitInterval) × (α → ℕ → ℝ) |
        (x.1, priorStackHist f T x) ∈ E} ⊆ Prod.fst ⁻¹' C T ∪ (fun x ↦ x.2.2 a) ⁻¹' D T ∪
        {x | (x.1, x.2.1, priorStackHist f T x) ∈ {p | (p.1, p.2.2) ∈ E} ∧
          priorLogRatio (sourceLaw ν' (ρ T)) (sourceLaw νt' (ρ T)) x.1 +
            ((∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
              llr (ν a) (νt a) (x.2.2 a i) : ℝ) : EReal) ≤
                (((1 - b - γ / 2) * Real.log T : ℝ) : EReal)} := fun x hx ↦ by
      obtain ⟨h1, h2⟩ := hcount _ hx
      by_cases hxC : x.1 ∈ C T
      · exact .inl (.inl hxC)
      by_cases hxD : x.2.2 a ∈ D T
      · exact .inl (.inr hxD)
      refine .inr ⟨hx, ?_⟩
      have hlam : priorLogRatio (sourceLaw ν' (ρ T)) (sourceLaw νt' (ρ T)) x.1 ≤
          ((∑ j ∈ {j | j ∉ S}, κ' j * sourceCount j x.1 + γ / 4 * Real.log T : ℝ) : EReal) :=
        not_lt.1 fun hlt ↦ hxC (by rw [hC]; exact ⟨h2, hlt⟩)
      have hsum : ∑ i ∈ Finset.range (onlineCount a (priorStackHist f T x)),
          llr (ν a) (νt a) (x.2.2 a i) ≤
            κ * onlineCount a (priorStackHist f T x) + γ / 4 * Real.log T :=
        not_lt.1 fun hlt ↦ hxD (by rw [hD]; exact ⟨_, h1, by rwa [← hκdef]⟩)
      refine (add_le_add hlam (EReal.coe_le_coe_iff.2 hsum)).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have h3 : ∑ j ∈ {j | j ∉ S}, κ' j * (sourceCount j x.1 : ℝ) ≤
          ∑ j, κ' j * (sourceCount j x.1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hterm x.1 j
      have h4 : (x.1, priorStackHist f T x) ∈ E := hx
      rw [hE] at h4
      have h5 : κ * onlineCount a (priorStackHist f T x) + ∑ j, κ' j * (sourceCount j x.1 : ℝ) ≤
        (1 - b - γ) * Real.log T := h4
      linarith
    rw [← hE, hgame]
    refine (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
    · have h : μ.map Prod.fst = sourceLaw ν' (ρ T) := by
        rw [hμ, priorStackMeasure, Measure.map_fst_prod, measure_univ, one_smul]
      rw [← h]
      exact Measure.le_map_apply measurable_fst.aemeasurable _
    · have h := P016.measurePreserving_stack_priorStackMeasure (sourceLaw ν' (ρ T))
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν a
      rw [← hμ] at h
      rw [← h.map_eq]
      exact Measure.le_map_apply h.measurable.aemeasurable _
    · have hEm' : MeasurableSet {p : Source (α × σ) × (ℕ → unitInterval) × (Fin T → α × ℝ) |
          (p.1, p.2.2) ∈ E} := (measurable_fst.prodMk measurable_snd.snd) hEm
      rw [hμ]
      refine (P016.change_of_measure hK hν hνt hoff hκ0 hκ.lt_top hfm T hEm' _).trans ?_
      have hPt : IsProbabilityMeasure (sourceGame νt' ρ νt π T) := by
        unfold sourceGame
        infer_instance
      have h := hmarkov hT1 (sourceGame νt' ρ νt π T) fun x hx ↦ (hcount x hx).1.trans hT
      refine (mul_le_mul_right (hgamet.trans_le h) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.exp ((1 - b - γ / 2) * Real.log T) *
            (2 / (g * T) * ∫ x, onlineRegret νt x.2 ∂(sourceGame νt' ρ νt π T))
          ≤ Real.exp ((1 - b - γ / 2) * Real.log T) * (2 / (g * T) * (T : ℝ) ^ (b + γ / 4)) := by
            gcongr
            exact hreg
        _ = 2 / g * ((T : ℝ) ^ (1 - b - γ / 2) * (T : ℝ) ^ (b + γ / 4) * (T : ℝ) ^ (-1 : ℝ)) := by
            rw [mul_comm _ (Real.log T), ← Real.rpow_def_of_pos hT0, Real.rpow_neg_one]
            field_simp
        _ = 2 / g * (T : ℝ) ^ (-(γ / 4)) := by
            rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
            congr 2
            ring
  -- Step 4
  have hpow : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (2 / g * (T : ℝ) ^ (-(γ / 4)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((tendsto_rpow_neg_atTop (y := γ / 4) (by positivity)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 / g))
  have hlim := (hClim.add hDlim).add hpow
  simp only [add_zero] at hlim
  subst hκdef hκ'def
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) hstep

end Incognita.P021
