/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.P012.BSP.Consistent
public import Incognita.P015.CalmBatch
public import Incognita.P015.LastNoisy
public import Incognita.P015.Noisy

/-! # P015, `thm:upper`(ii) and `thm:boundary`: the limit for NAP with slowly changing parameters

A learner that keeps a pair of parameters `(bβ k, bω k)` for a long time, the phase `k`, then takes
the next one. The pairs may be constant, which gives Theorem `thm:upper`(ii). The proof is the one
of Theorem `thm:boundary`, Steps 1, 2, 5 and 6 [INC-P015].

* `exists_phase`: the phases, when the phase `k` must start after a given rank `r k` (Step 1).
* `exists_calm_level`: Lemma `lem:path` for two possible previous pairs and a given error (Step 2).
* `exists_phase_limit`: the limit of the expected counts (Steps 5 and 6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:boundary`, Step 1] Phases `φ ℓ` that increase one by one to
infinity, where the phase `k ≥ 1` starts after the rank `r k`. -/
lemma exists_phase (r : ℕ → ℕ) : ∃ φ : ℕ → ℕ, Monotone φ ∧ (∀ ℓ, φ (ℓ + 1) ≤ φ ℓ + 1) ∧
    Tendsto φ atTop atTop ∧ ∀ ℓ, φ ℓ ≠ 0 → r (φ ℓ) ≤ ℓ := by
  obtain ⟨φ, h0, hφ⟩ : ∃ φ : ℕ → ℕ, φ 0 = 0 ∧
      ∀ ℓ, φ (ℓ + 1) = if r (φ ℓ + 1) ≤ ℓ + 1 then φ ℓ + 1 else φ ℓ :=
    ⟨fun n ↦ Nat.rec 0 (fun ℓ p ↦ if r (p + 1) ≤ ℓ + 1 then p + 1 else p) n, rfl, fun _ ↦ rfl⟩
  have hmono : Monotone φ := monotone_nat_of_le_succ fun ℓ ↦ by
    rw [hφ]
    split_ifs <;> omega
  refine ⟨φ, hmono, fun ℓ ↦ by rw [hφ]; split_ifs <;> omega,
    tendsto_atTop_atTop_of_monotone hmono fun k ↦ ?_, fun ℓ ↦ ?_⟩
  · induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      by_contra! h
      have h1 : φ (max m (r (k + 1))) = k :=
        le_antisymm (Nat.lt_succ_iff.1 (h _)) (hm.trans (hmono (le_max_left _ _)))
      have h2 := hφ (max m (r (k + 1)))
      rw [h1, ite_eq_left (by omega)] at h2
      exact (h (max m (r (k + 1)) + 1)).ne h2
  · induction ℓ with
    | zero => exact fun h ↦ absurd h0 h
    | succ ℓ ih =>
      rw [hφ]
      split_ifs with h
      · exact fun _ ↦ h
      · exact fun h1 ↦ (ih h1).trans (Nat.le_succ ℓ)

/-- The finite sums of a summable sequence over large indices are small. -/
lemma exists_forall_sum_le {q : ℕ → ℝ} (hq : Summable q) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ T : Finset ℕ, (∀ j ∈ T, m ≤ j) → ∑ j ∈ T, q j ≤ ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hq ε hε
  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
  refine ⟨m, fun T hT ↦ (le_abs_self _).trans (hs T ?_).le⟩
  exact Finset.disjoint_left.2 fun j hj hjs ↦
    (Finset.mem_range.1 (hm hjs)).not_ge (hT j hj)

/-- [INC-P015, proof of Theorem `thm:upper`(ii), Steps 4 and 5] If the normalised inverse count
`z = L / (d n)` is close to `zs > 0`, then the count `n` is close to `L / (d zs)`. -/
lemma exists_abs_sub_le_of_inverse {d zs ε : ℝ} (hd : 0 < d) (hzs : 0 < zs) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L n : ℝ, 0 < L → 0 < n → |L / (d * n) - zs| ≤ δ →
      |n - 1 / (d * zs) * L| ≤ ε * L := by
  have h1 : ContinuousAt (fun z : ℝ ↦ 1 / (d * z)) zs :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h1.eventually (Metric.closedBall_mem_nhds _ hε))
  refine ⟨δ, hδ, fun L n hL hn h ↦ ?_⟩
  have h3 := h2 (x := L / (d * n)) (by rwa [Metric.mem_closedBall, Real.dist_eq])
  rw [Real.dist_eq] at h3
  have h4 : n - 1 / (d * zs) * L = (1 / (d * (L / (d * n))) - 1 / (d * zs)) * L := by
    field_simp
  rw [h4, abs_mul, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_right h3 hL.le

section Phases

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- [INC-P015, proof of Theorem `thm:boundary`, Step 2] Lemma `lem:path` with a level of noise `η`
chosen for a given error `ϱ`, when the previous pair is one of two given pairs. -/
lemma exists_calm_level (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x))
    (b w b₁ w₁ b₂ w₂ : ℝ) {g₀ ϱ : ℝ} (hg₀ : g₀ ∈ Set.Ioc 0 1) (hϱ : 0 < ϱ) :
    ∃ η : ℝ, 0 < η ∧ ∃ m : ℕ, ∀ ℓ, m ≤ ℓ → ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w →
      (β (ℓ - 1) = b₁ ∧ ω (ℓ - 1) = w₁ ∨ β (ℓ - 1) = b₂ ∧ ω (ℓ - 1) = w₂) →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) → ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω) (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ ≤ η * Real.log (g.t ℓ) →
        ∀ z : ℕ → ℝ, (∀ k, z k = Real.log (g.t k) /
            (((⨆ i, μ i) - μ c) ^ 2 / 2 * pullCount IT.action c (g.t k) ω')) →
          z ℓ ∈ Set.Icc 0 (1 / x ^ 2) ∧
          (min ((1 - ϱ) * x * z ℓ) (NAP.recMap x (ENNReal.ofReal b) w (z ℓ) - ϱ) ≤ z (ℓ + 1) ∧
            z (ℓ + 1) ≤ NAP.recMap x (ENNReal.ofReal b) w (z ℓ) + ϱ) ∧
          (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤
            max (pullCount IT.action c (g.t ℓ) ω' : ℝ)
              (16 * x ^ 3 / ((⨆ i, μ i) - μ c) ^ 2 * Real.log (g.t (ℓ + 1))) + 1 := by
  obtain ⟨η₁, hη₁, C₁, hC₁, h1⟩ := calm_batch hK hx g hg b w b₁ w₁ hg₀
  obtain ⟨η₂, hη₂, C₂, hC₂, h2⟩ := calm_batch hK hx g hg b w b₂ w₂ hg₀
  have hC : 0 < max C₁ C₂ := by linarith [le_max_left C₁ C₂]
  set η := min (min η₁ η₂) ((ϱ / max C₁ C₂) ^ 2)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (by positivity)
  have hηϱ : max C₁ C₂ * √η ≤ ϱ := by
    have h3 : √η ≤ ϱ / max C₁ C₂ := Real.sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩
    rwa [le_div_iff₀ hC, mul_comm] at h3
  have hle₁ : C₁ * √η ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hηϱ
  have hle₂ : C₂ * √η ≤ ϱ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hηϱ
  obtain ⟨m₁, h1⟩ := h1 η ⟨hη, (min_le_left _ _).trans (min_le_left _ _)⟩
  obtain ⟨m₂, h2⟩ := h2 η ⟨hη, (min_le_left _ _).trans (min_le_right _ _)⟩
  have hx0 : 0 < x := by linarith
  -- a larger error
  have hweak : ∀ {C z z' F : ℝ}, C * √η ≤ ϱ → 0 ≤ z →
      min ((1 - C * √η) * x * z) (F - C * √η) ≤ z' ∧ z' ≤ F + C * √η →
      min ((1 - ϱ) * x * z) (F - ϱ) ≤ z' ∧ z' ≤ F + ϱ := fun hC hz h ↦
    ⟨(min_le_min (by gcongr) (by linarith)).trans h.1, h.2.trans (by linarith)⟩
  refine ⟨η, hη, max m₁ m₂, fun ℓ hℓ e β ω hs hb hw hprev μ hμ hgap c hc ↦ ?_⟩
  have hz0 : ∀ ω' : ℕ → Round Unit α ℝ, 0 ≤ Real.log (g.t ℓ) /
      (((⨆ i, μ i) - μ c) ^ 2 / 2 * pullCount IT.action c (g.t ℓ) ω') := fun ω' ↦
    div_nonneg (g.logEnd_nonneg ℓ) (by positivity)
  rcases hprev with ⟨hb', hw'⟩ | ⟨hb', hw'⟩
  · filter_upwards [h1 ℓ (le_of_max_le_left hℓ) e β ω hs hb hw hb' hw' μ hμ hgap c hc]
      with ω' h hZ z hz
    obtain ⟨h3, h4, h5⟩ := h hZ z hz
    have h6 : 0 ≤ z ℓ := hz ℓ ▸ hz0 ω'
    exact ⟨⟨h6, h3.2⟩, hweak hle₁ h6 h4, h5⟩
  · filter_upwards [h2 ℓ (le_of_max_le_right hℓ) e β ω hs hb hw hb' hw' μ hμ hgap c hc]
      with ω' h hZ z hz
    obtain ⟨h3, h4, h5⟩ := h hZ z hz
    have h6 : 0 ≤ z ℓ := hz ℓ ▸ hz0 ω'
    exact ⟨⟨h6, h3.2⟩, hweak hle₂ h6 h4, h5⟩

/-- [INC-P015, proof of Theorem `thm:boundary`, Steps 1, 2, 5 and 6] Let `(bβ k, bω k)` be pairs of
parameters whose maps `F` tend to that of the pair `(b, w)`, uniformly on `[0, 1/x²]`. If the
phases `φ` are long enough, the learner `NAP` with the pair of index `φ ℓ` at `t_ℓ` satisfies the
first claim of Lemma `lem:onestep` from some rank on, and
`E_μ[N_c(t_ℓ)] / log t_ℓ → 2 / (Δ_c² z⋆)`, where `z⋆` is the fixed point for the pair `(b, w)`. The
phase `k ≥ 1` can be asked to start after any given rank `r k`. -/
lemma exists_phase_limit (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (𝓝 x))
    {bβ bω : ℕ → ℝ} (hβm : Monotone bβ) (hωm : Antitone bω) (hω : ∀ k, bω k ∈ Set.Ioc 0 1)
    (hfirst : (1 + bω 0) * x ≤ bβ 0) {b : ENNReal} (hb : ENNReal.ofReal x < b) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hwb : ENNReal.ofReal ((1 + w) * x) ≤ b)
    (hzs : 0 < NAP.recPoint x b w) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (hF : ∀ k, ∀ z ∈ Set.Icc 0 (1 / x ^ 2),
      |NAP.recMap x (ENNReal.ofReal (bβ k)) (bω k) z - NAP.recMap x b w z| ≤ τ k) (r : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, Monotone φ ∧ (∀ ℓ, φ (ℓ + 1) ≤ φ ℓ + 1) ∧ Tendsto φ atTop atTop ∧
      (∀ ℓ, φ ℓ ≠ 0 → r (φ ℓ) ≤ ℓ) ∧ NAP.IsSchedule x (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)) ∧
      ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ),
        (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ c, μ c < ⨆ i, μ i →
        (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)))
          (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
          (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
            3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
              ((⨆ i, μ i) - μ c) ^ (-2 * bβ (φ i)) *
                Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ)
                  (NAP.ceiling g (bω (φ i)) i)) *
                  (g.t i : ℝ) ^ (-NAP.driftRate x (bβ (φ i)) (bω (φ i)))) ∧
        Tendsto (fun ℓ ↦ (∫ ω', (pullCount IT.action c (g.t ℓ) ω' : ℝ)
          ∂(trajMeasure (nap e g (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)))
            (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) / Real.log (g.t ℓ)) atTop
          (𝓝 (1 / (((⨆ i, μ i) - μ c) ^ 2 / 2 * NAP.recPoint x b w))) := by
  have hx0 : 0 < x := by linarith
  -- the ranks
  choose _ _ M hM using fun k k' ↦ one_batch hK hx g hg (bβ k) (bω k) (bβ k') (bω k')
  set ℓ₀ := max (M 0 0) 1
  have hinv0 : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ Nat.one_div_pos_of_nat
  have hinv1 : ∀ k : ℕ, (1 : ℝ) / (k + 1) ≤ 1 := fun k ↦ by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose η hη m hm using fun k ↦ exists_calm_level hK hx g hg (bβ k) (bω k) (bβ (k - 1))
    (bω (k - 1)) (bβ k) (bω k) ⟨hinv0 k, hinv1 k⟩ (hinv0 k)
  choose q hq hnoisy using fun k ↦ noisy_paths hK hx g hg (le_max_right (M 0 0) 1)
    ⟨hinv0 k, hinv1 k⟩ (hη k) (bβ k) (bω k)
  choose m' hm' using fun k ↦ exists_forall_sum_le (hq k) (pow_pos (one_half_pos (α := ℝ)) k)
  obtain ⟨φ, hφm, hφ1, hφt, hφr⟩ := exists_phase fun k ↦
    max (r k) (max (max ℓ₀ (max (M k (k - 1)) (M k k))) (max (m k) (m' k)))
  simp only [max_le_iff] at hφr
  have hs : NAP.IsSchedule x (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)) :=
    { degree_mono := fun i j _ hij ↦ hβm (hφm hij)
      margin_anti := fun i j _ hij ↦ hωm (hφm hij)
      margin_pos := fun i _ ↦ (hω _).1
      margin_le_one := fun i _ ↦ (hω _).2
      first_le := (mul_le_mul_of_nonneg_right (by linarith [hωm (Nat.zero_le (φ 1))]) hx0.le).trans
        (hfirst.trans (hβm (Nat.zero_le _))) }
  -- the index of the previous pair
  have hprev : ∀ i, φ (i - 1) = φ i - 1 ∨ φ (i - 1) = φ i := fun i ↦ by
    have h1 := hφm (Nat.sub_le i 1)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inr rfl
    · have h2 := hφ1 (i - 1)
      rw [Nat.sub_add_cancel hi] at h2
      omega
  refine ⟨φ, hφm, hφ1, hφt, fun ℓ hℓ ↦ (hφr ℓ hℓ).1, hs, ℓ₀, le_max_right _ _,
    fun e μ hμ c hc ↦ ?_⟩
  have hone := fun i (hi : ℓ₀ ≤ i) ↦ show ∀ᵐ ω' ∂(trajMeasure
      (nap e g (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)))
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))), _ from by
    have h1 : M (φ i) (φ (i - 1)) ≤ i := by
      by_cases h0 : φ i = 0
      · have h2 : φ (i - 1) = 0 := by have := hφm (Nat.sub_le i 1); omega
        rw [h0, h2]
        exact (le_max_left _ _).trans hi
      · obtain ⟨-, ⟨-, h2, h3⟩, -⟩ := hφr i h0
        rcases hprev i with h | h <;> rw [h]
        exacts [h2, h3]
    exact (hM _ _ i h1 e _ _ hs rfl rfl rfl rfl μ hμ c hc).mono fun _ h ↦ h.1
  refine ⟨hone, ?_⟩
  have hΔ : 0 < (⨆ i, μ i) - μ c := sub_pos.2 hc
  set d := ((⨆ i, μ i) - μ c) ^ 2 / 2
  have hd0 : 0 < d := by positivity
  -- the smallest positive gap
  have hgapμ : ∀ i, gap (meanBandit (gaussianReal 0 1) μ) i = (⨆ j, μ j) - μ i :=
    gap_meanBandit fun i ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero (μ i)
  set g₀ := minGap (meanBandit (gaussianReal 0 1) μ)
  have hg₀ : 0 < g₀ := by
    obtain ⟨i, hi, h⟩ := exists_gap_eq_minGap ⟨c, (hgapμ c).symm ▸ hΔ⟩
    exact hi.trans_eq h
  have hgap : ∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i := fun i hi ↦
    (minGap_le ((hgapμ i).symm ▸ sub_pos.2 hi)).trans_eq (hgapμ i)
  obtain ⟨ϱ₀, hϱ₀, C, hC, hrec⟩ := exists_rec_abs_sub_le hx hb hw hwb
  have hC0 : 0 < C := by linarith
  obtain ⟨A, -, hA⟩ := P012.Grid.exists_natCast_le_mul_logEnd g hx hg
  set P := trajMeasure (nap e g (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)))
    (Environment.bandit (meanBandit (gaussianReal 0 1) μ))
  have hpos : ∀ᵐ ω' ∂P, ∀ ℓ, 1 ≤ ℓ → (1 : ℝ) ≤ pullCount IT.action c (g.t ℓ) ω' := by
    filter_upwards [(IT.isAlgEnvSeq_trajMeasure (nap e g (fun ℓ ↦ bβ (φ ℓ)) (fun ℓ ↦ bω (φ ℓ)))
      (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).action_ae_all_eq_deterministic]
      with ω' hrun ℓ hℓ
    exact_mod_cast one_le_pullCount hrun hℓ c
  refine tendsto_integral_div_of_noisy (P := P)
    (N := fun ℓ ω' ↦ (pullCount IT.action c (g.t ℓ) ω' : ℝ)) (L := g.logEnd)
    (D := 16 * x ^ 3 / ((⨆ b, μ b) - μ c) ^ 2) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun ℓ ↦ integrable_pullCount IT.measurable_action c (g.t ℓ)) g.logEnd_nonneg
    g.logEnd_monotone g.tendsto_logEnd_atTop hA (by positivity) (by positivity) fun ε hε ↦ ?_
  -- the first phase that is used
  obtain ⟨δ, hδ, hinv⟩ := exists_abs_sub_le_of_inverse hd0 hzs hε
  set ϱ := min ϱ₀ (δ / C)
  have hϱ : 0 < ϱ := lt_min hϱ₀ (by positivity)
  obtain ⟨k₁, hk₁⟩ := exists_forall_sum_le summable_geometric_two hε
  have hlim1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + τ k) atTop (𝓝 0) := by
    simpa using hlim1.add hτ
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((hφt.eventually ((hlim2.eventually_le_const hϱ).and
    ((hlim1.eventually_le_const hg₀).and ((eventually_ge_atTop k₁).and
      (eventually_ge_atTop 1))))).and (eventually_ge_atTop ℓ₀))
  have hj1 : 1 ≤ j₀ := (le_max_right _ _).trans (hj₀ j₀ le_rfl).2
  have hstep := fun j (hj : j₀ ≤ j) ↦ by
    obtain ⟨⟨-, h1, -, h2⟩, -⟩ := hj₀ j hj
    obtain ⟨-, -, h3, -⟩ := hφr j (by omega)
    exact hm (φ j) j h3 e _ _ hs rfl rfl ((hprev j).imp (fun h ↦ ⟨congrArg bβ h, congrArg bω h⟩)
      fun h ↦ ⟨congrArg bβ h, congrArg bω h⟩) μ hμ (fun i hi ↦ h1.trans (hgap i hi)) c hc
  refine ⟨fun j ↦ {ω' | η (φ j) * Real.log (g.t j) <
      NAP.information g j (IT.hist (g.t j) ω') μ}, j₀,
    fun j ↦ measurableSet_lt measurable_const (measurable_information_hist g j μ),
    fun j hj ↦ ?_, ?_, fun ℓ ↦ ?_⟩
  · filter_upwards [hstep j hj] with ω' h hB
    exact (h (not_lt.1 hB) _ fun _ ↦ rfl).2.2
  · -- the runs without noisy rank
    have hL₀ : 0 < Real.log (g.t j₀) := g.logEnd_pos hj1
    have ht₀ : (0 : ℝ) < g.t j₀ := g.t_pos hj1
    obtain ⟨k₀, hk₀⟩ := hrec ϱ ⟨hϱ, min_le_left _ _⟩
      (Real.log (g.t j₀) / (d * g.t j₀)) (by positivity)
    filter_upwards [eventually_ge_atTop (j₀ + k₀ + 1)] with ℓ hℓ
    have hall := ae_all_iff.2 fun k ↦ hstep (j₀ + k) (Nat.le_add_right _ _)
    filter_upwards [hall, hpos] with ω' h hN hno
    have hrun := fun k (hk : k ≤ ℓ - 1 - j₀) ↦
      h k (not_lt.1 (hno (j₀ + k) (by omega) (by omega))) _ fun _ ↦ rfl
    have hz := hk₀ (ℓ - 1 - j₀) (by omega) (fun k ↦ Real.log (g.t (j₀ + k)) /
      (d * pullCount IT.action c (g.t (j₀ + k)) ω')) (fun k hk ↦ ⟨?_, (hrun k hk).1.2⟩) ?_
      fun k hk ↦ ?_
    · simp only [show j₀ + (ℓ - 1 - j₀ + 1) = ℓ by omega] at hz
      refine hinv _ _ (g.logEnd_pos (by omega)) (by linarith [hN ℓ (by omega)]) (hz.trans ?_)
      have h1 := mul_le_mul_of_nonneg_left (min_le_right ϱ₀ (δ / C)) hC0.le
      rwa [mul_div_cancel₀ _ hC0.ne'] at h1
    · have h1 := hN (j₀ + k) (by omega)
      exact div_pos (g.logEnd_pos (by omega)) (mul_pos hd0 (by linarith))
    · have h1 := hN j₀ hj1
      have h2 : (pullCount IT.action c (g.t j₀) ω' : ℝ) ≤ g.t j₀ := by
        exact_mod_cast pullCount_le c (g.t j₀) ω'
      rw [add_zero]
      exact div_le_div_of_nonneg_left hL₀.le (mul_pos hd0 (by linarith))
        (mul_le_mul_of_nonneg_left h2 hd0.le)
    · -- the map of the phase is close to the limit map
      obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hrun k hk
      have h4 := (hj₀ (j₀ + k) (by omega)).1.1
      have h5 := abs_le.1 (hF (φ (j₀ + k)) _ h1)
      have h6 := (abs_nonneg _).trans (hF (φ (j₀ + k)) _ h1)
      refine ⟨(min_le_min ?_ ?_).trans h2, h3.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0.le) h1.1
      · linarith
      · linarith
  · -- the noisy ranks, phase by phase
    have h1 : ∀ j ∈ Finset.Ico j₀ ℓ, φ j ∈ Finset.Ico k₁ (φ ℓ + 1) := fun j hj ↦ by
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hj
      exact Finset.mem_Ico.2 ⟨(hj₀ j h2).1.2.2.1, Nat.lt_succ_of_le (hφm h3.le)⟩
    refine (Finset.sum_le_sum (g := fun j ↦ q (φ j) j) fun j hj ↦ ?_).trans ?_
    · obtain ⟨⟨-, h2, -, -⟩, h3⟩ := hj₀ j (Finset.mem_Ico.1 hj).1
      exact hnoisy (φ j) e _ _ hs μ hμ (fun i hi ↦ h2.trans (hgap i hi)) c hc hone j h3 rfl rfl
    · rw [← Finset.sum_fiberwise_of_maps_to h1]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
        (hk₁ _ fun k hk ↦ (Finset.mem_Ico.1 hk).1)
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]]
      refine hm' k _ fun j hj ↦ ?_
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hj
      obtain ⟨⟨-, -, -, h4⟩, -⟩ := hj₀ j (Finset.mem_Ico.1 h2).1
      obtain ⟨-, -, -, h5⟩ := hφr j (by omega)
      rwa [h3] at h5

end Phases

end Incognita.P015
