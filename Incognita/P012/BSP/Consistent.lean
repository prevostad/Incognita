/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.Leader

/-! # P012, `thm:struct-upper`(i): `BSP(ε)` is consistent at the batch ends

`bsp_isConsistent`: `BSP(ε)` is consistent at the batch ends on every `Θ ⊆ Θ_B`, on every grid with
ratio limit `x > 1` [INC-P012, Theorem `thm:struct-upper`(i)].

* `integral_le_of_ae_le_sum_indicator`: the expectation of a count bounded by two sums of
  indicators; the events need not be measurable.
* `BSP.pullCount_le_sum`: a batch with the right leader adds at most `K + U_{j+1}` pulls of a
  sub-optimal arm, a batch with a wrong leader at most its size.
* `Grid.exists_natCast_le_mul_logEnd`: there are `O(log t_L)` batches before `t_L`. The paper uses
  `O(log log t_L)`; the weaker bound is enough here. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter
open Incognita.BatchedBandits

open scoped ENNReal Topology

namespace Incognita.P012

/-- If `N ≤ c + ∑_j v_j 1(F_j) + ∑_j w_j 1(W_j)` almost surely, with non-negative weights, then
`E[N] ≤ c + ∑_j v_j P(F_j) + ∑_j w_j P(W_j)`. The events need not be measurable. -/
lemma integral_le_of_ae_le_sum_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ℝ} (hN : Integrable N μ) {c : ℝ} {s : Finset ℕ}
    {v w : ℕ → ℝ} (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) {F W : ℕ → Set Ω}
    (h : ∀ᵐ ω ∂μ, N ω ≤ c + ∑ j ∈ s, (F j).indicator (fun _ ↦ v j) ω +
      ∑ j ∈ s, (W j).indicator (fun _ ↦ w j) ω) :
    ∫ ω, N ω ∂μ ≤ c + ∑ j ∈ s, v j * μ.real (F j) + ∑ j ∈ s, w j * μ.real (W j) := by
  have hI (u : ℕ → ℝ) (E : ℕ → Set Ω) (j : ℕ) :
      Integrable ((toMeasurable μ (E j)).indicator fun _ ↦ u j) μ :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hint (u : ℕ → ℝ) (E : ℕ → Set Ω) (j : ℕ) :
      ∫ ω, (toMeasurable μ (E j)).indicator (fun _ ↦ u j) ω ∂μ = u j * μ.real (E j) := by
    rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), measureReal_def,
      measure_toMeasurable, ← measureReal_def, smul_eq_mul, mul_comm]
  have hS (u : ℕ → ℝ) (E : ℕ → Set Ω) :
      Integrable (fun ω ↦ ∑ j ∈ s, (toMeasurable μ (E j)).indicator (fun _ ↦ u j) ω) μ :=
    integrable_finsetSum _ fun j _ ↦ hI u E j
  have hcF : Integrable
      (fun ω ↦ c + ∑ j ∈ s, (toMeasurable μ (F j)).indicator (fun _ ↦ v j) ω) μ :=
    (integrable_const c).add (hS v F)
  calc ∫ ω, N ω ∂μ ≤ ∫ ω, (c + ∑ j ∈ s, (toMeasurable μ (F j)).indicator (fun _ ↦ v j) ω +
        ∑ j ∈ s, (toMeasurable μ (W j)).indicator (fun _ ↦ w j) ω) ∂μ := by
        refine integral_mono_ae hN (hcF.add (hS w W)) ?_
        filter_upwards [h] with ω hω
        refine hω.trans (add_le_add (add_le_add le_rfl ?_) ?_)
        · exact sum_le_sum fun j _ ↦
            Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ ↦ hv j) ω
        · exact sum_le_sum fun j _ ↦
            Set.indicator_le_indicator_of_subset (subset_toMeasurable _ _) (fun _ ↦ hw j) ω
    _ = _ := by
        rw [integral_add hcF (hS w W),
          integral_add (integrable_const c) (hS v F), integral_finsetSum _ fun j _ ↦ hI v F j,
          integral_finsetSum _ fun j _ ↦ hI w W j]
        simp only [hint, integral_const, probReal_univ, one_smul]

/-- On a grid with ratio limit `x > 1`, there are `O(log t_L)` batches before `t_L`. -/
lemma Grid.exists_natCast_le_mul_logEnd {K : ℕ} (g : Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, (L : ℝ) ≤ C * g.logEnd L := by
  obtain ⟨hr, ℓ₀, hℓ₀, hG⟩ :=
    bsp_grid_ranks (ε := 1 / 2) (by norm_num) g hx hg rfl
  set r := (1 + x) / 2
  have hl0 : 0 < g.logEnd ℓ₀ := g.logEnd_pos (by omega)
  have hd : 0 < g.logEnd ℓ₀ * (r - 1) := mul_pos hl0 (sub_pos.2 hr)
  refine ⟨1 / (g.logEnd ℓ₀ * (r - 1)) + ℓ₀, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ℓ₀, g.tendsto_logEnd_atTop.eventually_ge_atTop 1]
    with L hL hL1
  have h1 : r ^ (L - ℓ₀) * g.logEnd ℓ₀ ≤ g.logEnd L := (hG ℓ₀ le_rfl).2.2.2.2.2.2.2 L hL
  have h2 := one_add_mul_le_pow (a := r - 1) (by linarith) (L - ℓ₀)
  rw [add_sub_cancel, Nat.cast_sub hL] at h2
  have h3 : ((L : ℝ) - ℓ₀) * (g.logEnd ℓ₀ * (r - 1)) ≤ g.logEnd L := by
    have := mul_le_mul_of_nonneg_right h2 hl0.le
    linarith
  have h4 : (L : ℝ) - ℓ₀ ≤ 1 / (g.logEnd ℓ₀ * (r - 1)) * g.logEnd L := by
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hd).2 h3
  have h5 : (ℓ₀ : ℝ) ≤ ℓ₀ * g.logEnd L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL1
  linarith

namespace BSP

variable {α Ω : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Θ : Set (Kernel α ℝ)} {ε : ℝ}

/-- [INC-P012, proof of Theorem `thm:struct-upper`, Step 2] Pathwise, for `L ≥ 1` and `b ≠ a`,
`N_b(t_L) ≤ t_1 + ∑_{1 ≤ j < L} (K + U_{j+1}) 1(ĉ_j = a) + ∑_{1 ≤ j < L} B_{j+1} 1(ĉ_j ≠ a)`. -/
lemma pullCount_le_sum (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
    {Y : ℕ → Ω → ℝ} {ω : Ω} (hrun : ∀ n, A n ω = BSP.next Θ e ε g n (history O A Y n ω)) {a b : α}
    (hb : b ≠ a) {L : ℕ} (hL : 1 ≤ L) :
    (pullCount A b (g.t L) ω : ℝ) ≤ g.t 1 +
      ∑ j ∈ Ico 1 L, {ω | BSP.leader e g j (history O A Y (g.t j) ω) = a}.indicator
        (fun _ ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ)) ω +
      ∑ j ∈ Ico 1 L, {ω | BSP.leader e g j (history O A Y (g.t j) ω) ≠ a}.indicator
        (fun _ ↦ (g.t (j + 1) : ℝ) - g.t j) ω := by
  induction L, hL using Nat.le_induction with
  | base => simpa using pullCount_le b (g.t 1) ω
  | succ L hL ih =>
    rw [sum_Ico_succ_top hL, sum_Ico_succ_top hL]
    have hmono : g.t L ≤ g.t (L + 1) := g.strictMono.monotone L.le_succ
    by_cases hlead : BSP.leader e g L (history O A Y (g.t L) ω) = a
    · have h := (Nat.cast_le (α := ℝ)).mpr
        ((bsp_batch_bounds hΘ e hε g O A Y ω hrun hL rfl).1 b (hlead ▸ hb)).2
      push_cast at h
      rw [Set.indicator_of_mem (by exact hlead), Set.indicator_of_notMem (by simpa using hlead)]
      linarith
    · have h := (Nat.cast_le (α := ℝ)).mpr
        (pullCount_le_add_sub (A := A) (ω := ω) (c := b) hmono)
      rw [Nat.cast_add, Nat.cast_sub hmono] at h
      rw [Set.indicator_of_notMem (by exact hlead), Set.indicator_of_mem (by exact hlead)]
      linarith

/-- [INC-P012, Lemma `lem:bsp-leader`] The series of the batches with a wrong leader, from the rank
`0`. -/
lemma summable_wrong_leader (hΘ : Θ ⊆ bernoulliClass α) (e : Fin (Fintype.card α) ≃ α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (θ : Kernel α ℝ) [IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    Summable fun j : ℕ ↦ ((g.t (j + 1) : ℝ) - g.t j) *
      (trajMeasure (bsp Θ e ε g) (Environment.bandit θ)).real
        {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) ≠ bestArm θ} :=
  (summable_nat_add_iff 1).1 (bsp_wrong_leader_summable hΘ e hε g hx hg θ hθ)

end BSP

/-- [INC-P012, Theorem `thm:struct-upper`(i)] For `Θ ⊆ Θ_B`, `ε ∈ (0, 1)` and every grid with ratio
limit `x ∈ (1, ∞)`, `BSP(ε)` is consistent at the batch ends on `Θ`: the expected count of a
sub-optimal arm at `t_L` is `O((log t_L)³)`. -/
theorem bsp_isConsistent {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds
      (Incognita.BatchedBandits.bsp Θ e ε g) g Θ := by
  intro θ hθ _ b hb p hp
  have hb' : b ≠ bestArm θ := by
    rintro rfl
    exact hb.ne' gap_bestArm
  set μ := trajMeasure (bsp Θ e ε g) (Environment.bandit θ)
  obtain ⟨C, hC0, hC⟩ := Grid.exists_natCast_le_mul_logEnd g hx hg
  have hsum := BSP.summable_wrong_leader hΘ e hε g hx hg θ hθ
  have hB (j : ℕ) : 0 ≤ (g.t (j + 1) : ℝ) - g.t j := sub_nonneg.2 (g.t_le_t j.le_succ)
  set T := ∑' j : ℕ, ((g.t (j + 1) : ℝ) - g.t j) *
    μ.real {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) ≠ bestArm θ}
  have hT : 0 ≤ T := tsum_nonneg fun j ↦ mul_nonneg (hB j) measureReal_nonneg
  set D : ℝ := g.t 1 + C * (Fintype.card α + 4) + T
  have hlim : Tendsto (fun L ↦ D * (Real.log (g.t L) ^ 3 / (g.t L : ℝ) ^ p)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (3 : ℕ) hp).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop)
    simp only [Real.rpow_natCast] at h
    simpa using h.const_mul D
  refine squeeze_zero' (Eventually.of_forall fun ℓ ↦ div_nonneg
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [hC, eventually_ge_atTop 1, g.tendsto_logEnd_atTop.eventually_ge_atTop 1]
    with L hCL hL1 hlog
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine (integral_le_of_ae_le_sum_indicator
    (integrable_pullCount (fun n ↦ IT.measurable_action n) b _) (fun j ↦ by positivity) hB
    ((BSP.ae_run Θ e ε g θ).mono fun τ hrun ↦
      BSP.pullCount_le_sum hΘ e hε g hrun hb' hL1)).trans ?_
  have h1 := hsum.sum_le_tsum (Ico 1 L) fun j _ ↦ mul_nonneg (hB j) measureReal_nonneg
  -- the batches with the right leader
  set Λ := g.logEnd L
  have h2 : ∑ j ∈ Ico 1 L, (Fintype.card α + g.netSize 2 (j + 1) : ℝ) *
      μ.real {τ | BSP.leader e g j (history IT.obs IT.action IT.feedback (g.t j) τ) = bestArm θ} ≤
      C * (Fintype.card α + 4) * Λ ^ 3 := by
    calc _ ≤ ∑ _j ∈ Ico 1 L, (Fintype.card α + 4) * Λ ^ 2 := by
          refine sum_le_sum fun j hj ↦ ?_
          have h3 := g.netSize_le_one_add_rpow (β := 2) one_le_two (j := j + 1) (ℓ := L)
            (by have := (mem_Ico.1 hj).2; omega)
          rw [Real.rpow_two] at h3
          have h4 : 1 ≤ Λ ^ 2 := one_le_pow₀ hlog
          have h5 : (Fintype.card α : ℝ) ≤ Fintype.card α * Λ ^ 2 :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) h4
          refine (mul_le_of_le_one_right (by positivity) measureReal_le_one).trans ?_
          nlinarith
      _ ≤ L * ((Fintype.card α + 4) * Λ ^ 2) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          gcongr
          omega
      _ ≤ C * Λ * ((Fintype.card α + 4) * Λ ^ 2) := by gcongr
      _ = _ := by ring
  have h6 : 1 ≤ Λ ^ 3 := one_le_pow₀ hlog
  have h7 : (g.t 1 : ℝ) + T ≤ (g.t 1 + T) * Λ ^ 3 := le_mul_of_one_le_right (by positivity) h6
  change _ ≤ D * Λ ^ 3
  have h8 : D * Λ ^ 3 = (g.t 1 + T) * Λ ^ 3 + C * (Fintype.card α + 4) * Λ ^ 3 := by
    simp only [D]
    ring
  linarith

end Incognita.P012
