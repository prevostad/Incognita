/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.StepCopy
public import Incognita.P001.StepRealize
public import Incognita.P001.StepRestart

/-! # P001, `lem:g-step`, Steps 2–4: the copy is a discrete policy

Steps 2, 3 and 4 of the proof of [INC-P001, Lemma `lem:g-step`], in the setting of `lem:g-time`
(the hypotheses of `clock_brownian`) with the clocks of Step 1: slopes in `[δ, 1 + δ]`,
`δ = 1/N`, `N > K`, and `∑_k C_k(t) = (1 + Kδ) t` on `[0, 1]`. Let `Ŷ` be the arms read at their
own clocks (`Ŷ_k(C_k(t)) = Z_k(t)`). The copy plays the proportions `p_j = (q_{j+1} - q_j)/δ` of
Step 2 on the uniform grid `(j/N)_{j ≤ N}` (`cell_props`), so its allocation `τ^N` has the value
`q_j` at `t_j`, and its observed path is `X^N_k = Ŷ_k ∘ τ^N_k`. Then
(`exists_discretePolicy_of_clocks`)
the law of `(X^N, τ^N)` is that of a discrete policy on the grid, and `τ^N` is within `4(K + 1)/N`
of the clocks (`(eq:g-delay)`, `allocFrom_clock_delay`).

As in the paper: `ℐ_j = ℋ_{S_j} ∨ σ(Ŷ_k(r ∧ q_{jk}) : r ≥ 0, k)` (Step 3); `X^N` on `[0, t_j]` is
the path of `Ŷ` stopped at `q_j` read at the `ℋ_{S_j}`-measurable times `τ^N(t)`, so it is
`ℐ_j`-measurable; the `ℐ_j` increase since `q_j ≤ q_{j+1}`; `Ŷ^{(j)}` is a Brownian motion
independent of `ℐ_j` (`restart_clock_at_level`, Step 3); Step 4 is
`exists_discretePolicy_of_cells`.

## Main statements

* `Incognita.P001.exists_discretePolicy_of_clocks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- [INC-P001, Lemma `lem:g-step`, Steps 2–4] **The copy of the clocks is a discrete policy.** Let
`Z, C` be adapted continuous processes with `Z(0) = C(0) = 0`, the clocks `C_k` with slopes in
`[δ, 1 + δ]`, `δ = 1/N`, `N > K`, `∑_k C_k(t) = (1 + Kδ) t` on `[0, 1]`, and
`exp(∑_k h_k Z_k(t) - ½ ∑_k h_k² C_k(t))` a martingale for every `h`; let `Ŷ_k(C_k(t)) = Z_k(t)`.
Then there is a discrete policy `π` on the uniform grid `(j/N)_{j ≤ N}` and paths `X^N, τ^N` with
`Q^π = Law(X^N, τ^N)`, `X^N_k(t) = Ŷ_k(τ^N_k(t))`, `τ^N_k(t) ∈ [0, 1]` and
`|τ^N_k(t) - C_k(t)| ≤ 4(K + 1)/N` for `t ∈ [0, 1]`. -/
theorem exists_discretePolicy_of_clocks {α : Type*} [Fintype α] [Nontrivial α]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (U : Ω₀ → ℝ) (Y : Ω₀ → α → C(ℝ≥0, ℝ))
    (hM : IsStrongModel α P₀ U Y)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Filtration ℝ≥0 mΩ) (Z C : ℝ≥0 → Ω → α → ℝ) (hZa : Adapted H Z) (hCa : Adapted H C)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hZ0 : ∀ ω, Z 0 ω = 0) (hC0 : ∀ ω, C 0 ω = 0) {N : ℕ} (hKN : Fintype.card α < N)
    (hslope : ∀ ω k (u t : ℝ≥0), u ≤ t →
      (N : ℝ)⁻¹ * ((t : ℝ) - u) ≤ C t ω k - C u ω k ∧
        C t ω k - C u ω k ≤ (1 + (N : ℝ)⁻¹) * ((t : ℝ) - u))
    (hsum : ∀ ω (t : ℝ≥0), (t : ℝ) ≤ 1 →
      ∑ k, C t ω k = (1 + Fintype.card α * (N : ℝ)⁻¹) * t)
    (hexp : ∀ h : α → ℝ, Martingale
      (fun t ω ↦ Real.exp (∑ k, h k * Z t ω k - 1 / 2 * ∑ k, h k ^ 2 * C t ω k)) H P)
    (Yhat : ℝ → Ω → α → ℝ) (hYhat : ∀ t ω k, Yhat (C t ω k) ω k = Z t ω k) :
    ∃ π : DiscretePolicy α, π.grid = TimeGrid.uniform N ((Nat.zero_le _).trans_lt hKN) ∧
      ∃ Xn τn : Ω → C(I, α → ℝ), π.law P₀ U Y = P.map (fun ω ↦ ((Xn ω, τn ω) : Omega α)) ∧
        Measurable (fun ω ↦ ((Xn ω, τn ω) : Omega α)) ∧
        (∀ ω t k, Xn ω t k = Yhat (τn ω t k) ω k) ∧
        (∀ ω t k, 0 ≤ τn ω t k ∧ τn ω t k ≤ 1) ∧
        (∀ ω (t : I) k, |τn ω t k - C (Real.toNNReal t) ω k| ≤ 4 * (Fintype.card α + 1) / N) ∧
        ∀ (r : ℝ≥0) k, Measurable fun ω ↦ Yhat r ω k := by
  classical
  set K := Fintype.card α with hK
  have hN0 : 0 < N := (Nat.zero_le _).trans_lt hKN
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hK0 : 0 < K := Fintype.card_pos
  set δ : ℝ := (N : ℝ)⁻¹ with hδ
  set δ' : ℝ := δ / (1 + K * δ) with hδ'
  have hδ0 : 0 < δ := by positivity
  have hδ'0 : 0 < δ' := by positivity
  -- the times `T_j = (j - K)^+ δ'` (`S_j = T_{j+1}`), the levels and the proportions
  set T : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (((j - K : ℕ) : ℝ) * δ') with hT
  have hTm : Monotone T := fun i j hij ↦ Real.toNNReal_le_toNNReal
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hij K) hδ'0.le)
  set q : ℕ → Ω → α → ℝ := fun j ω k ↦
    if j < K then j * δ / K else C (T j) ω k + δ with hq
  set p : ℕ → Ω → α → ℝ := fun j ω k ↦ (q (j + 1) ω k - q j ω k) / δ with hp
  have hslope' : ∀ ω k (u t : ℝ≥0), u ≤ t → δ * ((t : ℝ) - u) ≤ C t ω k - C u ω k :=
    fun ω k u t h ↦ (hslope ω k u t h).1
  have hcell := fun ω (j : ℕ) (hj : j < N) ↦
    cell_props (c := fun t ↦ C t ω) hKN hδ hδ' (hC0 ω) (hslope' ω) (hsum ω)
      (q := fun j ↦ q j ω) (fun _ _ ↦ rfl) hj
  -- the paths of `Ŷ` are continuous (`clock_brownian` at `s = 0`)
  have hY0 : ∀ ω k, Yhat 0 ω k = 0 := fun ω k ↦ by
    have := hYhat 0 ω k
    rwa [hC0, Pi.zero_apply, hZ0] at this
  have hYc : ∀ ω k, Continuous fun r : ℝ≥0 ↦ Yhat r ω k := by
    have h := (clock_brownian P H Z C hZa hCa hZc hCc hZ0 hC0 δ (1 + δ) hδ0 (by linarith) hslope
      hexp Yhat hYhat 0).2.2.1
    intro ω k
    simpa [hC0, hY0] using h ω k
  have hCnn : ∀ t ω k, 0 ≤ C t ω k := fun t ω k ↦ by
    have := hslope' ω k 0 t (zero_le : (0 : ℝ≥0) ≤ t)
    simp only [hC0, Pi.zero_apply, sub_zero, NNReal.coe_zero] at this
    exact (mul_nonneg hδ0.le t.coe_nonneg).trans this
  have hqnn : ∀ j ω k, 0 ≤ q j ω k := fun j ω k ↦ by
    simp only [hq]
    split_ifs
    · positivity
    · exact add_nonneg (hCnn _ _ _) hδ0.le
  have hqm : ∀ j, Measurable[H (T j)] (q j) := by
    intro j
    refine @Measurable.of_eval Ω α (fun _ ↦ ℝ) (H (T j)) _ _ fun k ↦ ?_
    by_cases hj : j < K
    · simp only [hq, hj, ↓reduceIte]
      exact @measurable_const ℝ Ω _ (H (T j)) _
    · simp only [hq, hj, ↓reduceIte]
      exact ((measurable_pi_apply k).comp (hCa (T j))).add_const δ
  have hpm : ∀ j, Measurable[H (T (j + 1))] (p j) := fun j ↦
    @Measurable.of_eval Ω α (fun _ ↦ ℝ) (H (T (j + 1))) _ _ fun k ↦
      (((measurable_pi_apply k).comp (hqm (j + 1))).sub
        ((measurable_pi_apply k).comp
          ((hqm j).mono (H.mono (hTm (Nat.le_succ j))) le_rfl))).div_const δ
  -- the grid and the allocation `τ^N`
  set g : TimeGrid := TimeGrid.uniform N hN0 with hg
  set π₀ : DiscretePolicy α := ⟨g, fun _ _ _ ↦ (K : ℝ)⁻¹, fun _ ↦ measurable_const,
    fun _ _ ↦ LMLExplore.uniform_mem_simplex α⟩ with hπ₀
  have hm : π₀.grid.m = N := rfl
  have hgt : ∀ j : Fin (π₀.grid.m + 1), (π₀.grid.t j : ℝ) = j / N := fun j ↦ rfl
  have hdelay := fun ω (t : I) k ↦ allocFrom_clock_delay π₀ hm hgt hKN hδ hδ'
    (c := fun t ↦ C t ω) (hC0 ω) (hslope ω) (hsum ω) (q := fun j ↦ q j ω) (fun _ _ ↦ rfl)
    t.prop.1 t.prop.2 k
  have hq0 : ∀ ω, q 0 ω = 0 := fun ω ↦ funext fun k ↦ by simp [hq, hK0]
  have hlevel : ∀ ω j, j ≤ N → π₀.allocFrom (fun j ↦ p j ω) N (π₀.grid.time j) = q j ω := by
    intro ω j hj
    rw [allocFrom_of_le π₀ _ hj le_rfl]
    exact allocFrom_time_eq_of_uniform π₀ hm hgt (fun j ↦ q j ω) (hq0 ω) hj
  have hpnn : ∀ ω j, j < N → ∀ k, 0 ≤ p j ω k := fun ω j hj k ↦ ((hcell ω j hj).1 k).le
  have hτle : ∀ ω j, j ≤ N → ∀ s k, s ≤ g.time j →
      π₀.allocFrom (fun j ↦ p j ω) N s k ≤ q j ω k := fun ω j hj s k hs ↦ by
    have := allocFrom_mono π₀ (n := N) (k := k) (fun i hi ↦ hpnn ω i hi k) hs
    simp only at this
    rwa [hlevel ω j hj] at this
  -- the values of `Ŷ` at measurable levels are measurable
  have hCm : ∀ ω k, StrictMono fun t ↦ C t ω k := fun ω k u t hut ↦ by
    have h1 := hslope' ω k u t hut.le
    have h2 : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 (NNReal.coe_lt_coe.2 hut)
    nlinarith
  have hmin := measurable_yhat_min_clock H Z C hZa hCa hZc hCc hC0 hCm Yhat hYhat
  have hval : ∀ (S : ℝ≥0) (ℓ : Ω → ℝ), Measurable[H S] ℓ → (∀ ω, 0 ≤ ℓ ω) → ∀ k,
      Measurable fun ω ↦ Yhat (ℓ ω) ω k := by
    intro S ℓ hℓ hℓ0 k
    refine measurable_of_tendsto_metrizable
      (f := fun (n : ℕ) ω ↦ Yhat (min (ℓ ω) (C (S + n) ω k)) ω k)
      (fun n ↦ (hmin (S + n) ℓ (hℓ.mono (H.mono le_self_add) le_rfl) hℓ0 k).mono (H.le _) le_rfl)
      (tendsto_pi_nhds.2 fun ω ↦ tendsto_const_nhds.congr' ?_)
    refine Filter.eventually_atTop.2 ⟨⌈ℓ ω / δ⌉₊, fun n hn ↦ ?_⟩
    have h1 := hslope' ω k 0 (S + n) (zero_le : (0 : ℝ≥0) ≤ S + n)
    simp only [hC0, Pi.zero_apply, sub_zero, NNReal.coe_zero, NNReal.coe_add,
      NNReal.coe_natCast] at h1
    have h2 : ℓ ω / δ ≤ n := Nat.ceil_le.1 hn
    have h3 : ℓ ω ≤ δ * n := by rwa [div_le_iff₀ hδ0, mul_comm] at h2
    change Yhat (ℓ ω) ω k = Yhat (min (ℓ ω) (C (S + n) ω k)) ω k
    rw [min_eq_left (by nlinarith [S.coe_nonneg])]
  -- the σ-algebras `ℐ_j` of Step 3
  set ℐ : ℕ → MeasurableSpace Ω := fun j ↦ H (T (j + 1)) ⊔
    MeasurableSpace.comap (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (min (r : ℝ) (q j ω k)) ω k)
      inferInstance with hℐdef
  have hHℐ : ∀ j, H (T (j + 1)) ≤ ℐ j := fun j ↦ le_sup_left
  have hcℐ : ∀ j, MeasurableSpace.comap
      (fun ω (r : ℝ≥0) (k : α) ↦ Yhat (min (r : ℝ) (q j ω k)) ω k) inferInstance ≤ ℐ j :=
    fun j ↦ le_sup_right
  have heval : ∀ j k (ρ : Ω → ℝ), Measurable[ℐ j] ρ → (∀ ω, 0 ≤ ρ ω) →
      Measurable[ℐ j] fun ω ↦ Yhat (min (ρ ω) (q j ω k)) ω k := by
    intro j k ρ hρ hρ0
    have hu : ∀ r : ℝ≥0, Measurable[ℐ j] fun ω ↦ Yhat (min (r : ℝ) (q j ω k)) ω k := by
      intro r
      set F : Ω → ℝ≥0 → α → ℝ := fun ω (r : ℝ≥0) (k : α) ↦ Yhat (min (r : ℝ) (q j ω k)) ω k
      have h1 : Measurable[MeasurableSpace.comap F inferInstance] fun ω ↦ F ω r :=
        (measurable_pi_apply r).comp (comap_measurable F)
      have h0 : Measurable[MeasurableSpace.comap F inferInstance] fun ω ↦ F ω r k :=
        Measurable.comp (g := fun f : α → ℝ ↦ f k) (f := fun ω ↦ F ω r)
          (measurable_pi_apply k) h1
      exact h0.mono (hcℐ j) le_rfl
    have hc : ∀ ω, Continuous fun r : ℝ≥0 ↦ Yhat (min (r : ℝ) (q j ω k)) ω k := fun ω ↦ by
      have : (fun r : ℝ≥0 ↦ Yhat (min (r : ℝ) (q j ω k)) ω k) =
          (fun r : ℝ≥0 ↦ Yhat r ω k) ∘ fun r ↦ min r (Real.toNNReal (q j ω k)) := by
        funext r
        simp [NNReal.coe_min, Real.coe_toNNReal _ (hqnn j ω k)]
      rw [this]
      exact (hYc ω k).comp (continuous_id.min continuous_const)
    have huc := measurable_uncurry_of_continuous_of_measurable (m := ℐ j)
      (u := fun (r : ℝ≥0) ω ↦ Yhat (min (r : ℝ) (q j ω k)) ω k) hc hu
    have := huc.comp (hρ.real_toNNReal.prodMk (@measurable_id Ω (ℐ j)))
    convert this using 1
    funext ω
    simp [Real.coe_toNNReal _ (hρ0 ω)]
  have hHI : ∀ j, H (T (j + 1)) ≤ ℐ j := fun j ↦ le_sup_left
  -- the allocation before `t_n` is `ℋ_{T_n}`-measurable
  have hτm : ∀ n ≤ N, ∀ s : ℝ, s ≤ g.time n → ∀ k,
      Measurable[H (T n)] fun ω ↦ π₀.allocFrom (fun j ↦ p j ω) N s k := by
    intro n hn s hs k
    have : (fun ω ↦ π₀.allocFrom (fun j ↦ p j ω) N s k) =
        fun ω ↦ π₀.allocFrom (fun j ↦ p j ω) n s k := by
      funext ω
      rw [allocFrom_of_le π₀ _ hn hs]
    rw [this]
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun j hj ↦
      ((measurable_pi_apply k).comp ((hpm j).mono
        (H.mono (hTm (Nat.succ_le_of_lt (Finset.mem_range.1 hj)))) le_rfl)).const_mul _
  have hτnn : ∀ ω s k, 0 ≤ π₀.allocFrom (fun j ↦ p j ω) N s k := fun ω s k ↦ by
    simp only [DiscretePolicy.allocFrom, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun j hj ↦
      mul_nonneg (cellTime_nonneg _ _ _) (hpnn ω j (Finset.mem_range.1 hj) k)
  -- Step 3, first claim: the copy before `t_j` is `ℐ_j`-measurable
  have hpast : ∀ j ≤ N, ∀ s : ℝ, s ≤ g.time j → ∀ k,
      Measurable[ℐ j] fun ω ↦ Yhat (π₀.allocFrom (fun j ↦ p j ω) N s k) ω k := by
    intro j hj s hs k
    have := heval j k _ (((hτm j hj s hs k).mono (H.mono (hTm (Nat.le_succ j))) le_rfl).mono
      (hHℐ j) le_rfl) (fun ω ↦ hτnn ω s k)
    convert this using 2 with ω
    rw [min_eq_left (hτle ω j hj s k hs)]
  -- the `ℐ_j` increase
  have hqq : ∀ ω j, j < N → ∀ k, q j ω k ≤ q (j + 1) ω k := fun ω j hj k ↦ by
    have := hpnn ω j hj k
    simp only [hp] at this
    have := (div_nonneg_iff.1 this).resolve_right (fun h ↦ absurd h.2 (not_le.2 hδ0))
    linarith [this.1]
  have hℐsucc : ∀ j, j < N → ℐ j ≤ ℐ (j + 1) := by
    intro j hj
    refine sup_le ((H.mono (hTm (Nat.le_succ _))).trans (hHℐ (j + 1))) (Measurable.comap_le ?_)
    refine @Measurable.of_eval Ω ℝ≥0 (fun _ ↦ α → ℝ) (ℐ (j + 1)) _ _ fun r ↦ ?_
    refine @Measurable.of_eval Ω α (fun _ ↦ ℝ) (ℐ (j + 1)) _ _ fun k ↦ ?_
    have hm : Measurable[ℐ (j + 1)] fun ω ↦ min (r : ℝ) (q j ω k) :=
      (@measurable_const ℝ Ω _ (ℐ (j + 1)) _).min ((((measurable_pi_apply k).comp (hqm j)).mono
        (H.mono (hTm (by omega))) le_rfl).mono (hHℐ (j + 1)) le_rfl)
    have := heval (j + 1) k _ hm (fun ω ↦ le_min r.prop (hqnn j ω k))
    convert this using 2 with ω
    rw [min_eq_left ((min_le_right _ _).trans (hqq ω j hj k))]
  have hℐmono : ∀ a b, a ≤ b → b ≤ N → ℐ a ≤ ℐ b := by
    intro a b hab hbN
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact (ih (by omega)).trans (hℐsucc b (by omega))
  have hℐle : ∀ j, ℐ j ≤ mΩ := fun j ↦ sup_le (H.le _) (Measurable.comap_le
    (measurable_pi_iff.2 fun r ↦ measurable_pi_iff.2 fun k ↦
      hval (T j) (fun ω ↦ min (r : ℝ) (q j ω k))
        (measurable_const.min ((measurable_pi_apply k).comp (hqm j)))
        (fun ω ↦ le_min r.prop (hqnn j ω k)) k))
  -- Step 3, second claim: `Ŷ^{(j)}` is a Brownian motion independent of `ℐ_j`
  have hrestart := fun (j : ℕ) (hj : j < N) ↦ restart_clock_at_level P H Z C hZa hCa hZc hCc hZ0
    hC0 δ (1 + δ) hδ0 (by linarith) hslope hexp Yhat hYhat (T (j + 1)) (q j)
    ((hqm j).mono (H.mono (hTm (Nat.le_succ j))) le_rfl) (fun ω k ↦ (hcell ω j hj).2.2.2 k)
  -- the copy `(X^N, τ^N)`
  set τn : Ω → C(I, α → ℝ) := fun ω ↦ ⟨fun s ↦ π₀.allocFrom (fun j ↦ p j ω) N s,
    (π₀.continuous_allocFrom _ _).comp continuous_subtypeVal⟩ with hτn
  set Xn : Ω → C(I, α → ℝ) := fun ω ↦ ⟨fun s k ↦
    Yhat (Real.toNNReal (π₀.allocFrom (fun j ↦ p j ω) N s k)) ω k,
    continuous_pi fun k ↦ (hYc ω k).comp (continuous_real_toNNReal.comp ((continuous_apply k).comp
      ((π₀.continuous_allocFrom _ _).comp continuous_subtypeVal)))⟩ with hXn
  have hXeq : ∀ ω t k, Xn ω t k = Yhat (τn ω t k) ω k := fun ω t k ↦ by
    simp only [hXn, hτn, ContinuousMap.coe_mk, Real.coe_toNNReal _ (hτnn ω _ k)]
  have htN : g.time N = 1 := by
    rw [time_of_uniform _ hm hgt le_rfl, div_self hN.ne']
  have hτm' : ∀ t : I, Measurable fun ω ↦ τn ω t := fun t ↦ measurable_pi_iff.2 fun k ↦
    (hτm N le_rfl t (htN ▸ t.prop.2) k).mono (H.le _) le_rfl
  have hXm : ∀ t : I, Measurable fun ω ↦ Xn ω t := fun t ↦ by
    refine measurable_pi_iff.2 fun k ↦ ?_
    simp only [hXeq]
    exact hval (T N) _ (hτm N le_rfl t (htN ▸ t.prop.2) k) (fun ω ↦ hτnn ω t k) k
  -- on the cell `j`, `τ^N(t) = q_j + (t - t_j) p_j`
  have hcellτ : ∀ ω (j : Fin g.m) (t : I), g.t j.castSucc ≤ t → t ≤ g.t j.succ → ∀ k,
      τn ω t k = q j ω k + ((t : ℝ) - g.t j.castSucc) * p j ω k ∧
        τn ω (g.t j.castSucc) k = q j ω k := by
    intro ω j t h1 h2 k
    have e1 : (g.t j.castSucc : ℝ) = g.time j := grid_time_castSucc g j
    have e2 : (g.t j.succ : ℝ) = g.time (j + 1) := grid_time_succ g j
    have h1' : g.time j ≤ t := e1 ▸ Subtype.coe_le_coe.2 h1
    have h2' : (t : ℝ) ≤ g.time (j + 1) := e2 ▸ Subtype.coe_le_coe.2 h2
    have hjN : (j : ℕ) < N := j.isLt
    have hA := congrFun (allocFrom_eq_of_mem_cell π₀ (fun j ↦ p j ω) hjN h1' h2') k
    rw [← allocFrom_of_le π₀ _ hjN.le le_rfl, hlevel ω j hjN.le] at hA
    have hB := hlevel ω j j.isLt.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA
    refine ⟨?_, ?_⟩
    · change π₀.allocFrom (fun j ↦ p j ω) N t k = _
      rw [hA, e1]
    · change π₀.allocFrom (fun j ↦ p j ω) N (g.t j.castSucc) k = _
      rw [e1, hB]
  -- Step 4: the copy is a discrete policy
  obtain ⟨π, hπg, hπlaw⟩ := exists_discretePolicy_of_cells P₀ U Y hM P g (fun j ↦ ℐ j)
    (fun j ↦ hℐle j) (fun a b hab ↦ hℐmono a b hab b.isLt.le)
    (fun j r ω k ↦ Yhat (q j ω k + r) ω k - Yhat (q j ω k) ω k)
    (fun j r ↦ measurable_pi_iff.2 fun k ↦
      (hval (T j) (fun ω ↦ q j ω k + r) (((measurable_pi_apply k).comp (hqm j)).add_const _)
        (fun ω ↦ add_nonneg (hqnn j ω k) r.prop) k).sub
      (hval (T j) (fun ω ↦ q j ω k) ((measurable_pi_apply k).comp (hqm j))
        (fun ω ↦ hqnn j ω k) k))
    (fun j ω ↦ continuous_pi fun k ↦ (hrestart j j.isLt).2.2.1 ω k)
    (fun j ↦ (hrestart j j.isLt).1) (fun j ↦ (hrestart j j.isLt).2.1)
    (fun j ↦ (hrestart j j.isLt).2.2.2) (fun j ↦ p j) (fun j ↦ (hpm j).mono (hHℐ j) le_rfl)
    (fun j ω ↦ LMLExplore.mem_simplex_iff.2
      ⟨fun k ↦ hpnn ω j j.isLt k, (hcell ω j j.isLt).2.1⟩)
    (fun j ω k ↦ (hcell ω j j.isLt).1 k) Xn τn hXm
    (fun j t ht ↦ by
      refine @Measurable.of_eval Ω α (fun _ ↦ ℝ) (ℐ j) _ _ fun k ↦ ?_
      simp only [hXeq]
      exact hpast j j.isLt.le t ((grid_time_castSucc g j) ▸ Subtype.coe_le_coe.2 ht) k)
    (fun ω ↦ by
      ext k
      rw [hXeq]
      have : τn ω 0 k = 0 := le_antisymm (by
        have := hτle ω 0 (Nat.zero_le _) 0 k (by rw [time_zero])
        rwa [hq0 ω] at this) (hτnn ω 0 k)
      rw [this, hY0]
      rfl)
    (fun ω ↦ by
      ext k
      exact le_antisymm (by
        have := hτle ω 0 (Nat.zero_le _) 0 k (by rw [time_zero])
        rwa [hq0 ω] at this) (hτnn ω 0 k))
    (fun ω j t h1 h2 k ↦ by rw [(hcellτ ω j t h1 h2 k).1, (hcellτ ω j t h1 h2 k).2])
    (fun ω j t h1 h2 k ↦ by
      have hd : 0 ≤ ((t : ℝ) - g.t j.castSucc) * p j ω k :=
        mul_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h1)) (hpnn ω j j.isLt k)
      rw [hXeq, hXeq, (hcellτ ω j t h1 h2 k).1, (hcellτ ω j t h1 h2 k).2,
        Real.coe_toNNReal _ hd]
      ring)
  refine ⟨π, hπg, Xn, τn, hπlaw, (measurable_continuousMap_unitInterval_of_eval hXm).prodMk
    (measurable_continuousMap_unitInterval_of_eval hτm'), hXeq,
    fun ω t k ↦ ⟨(hdelay ω t k).1, (hdelay ω t k).2.1⟩, fun ω t k ↦ (hdelay ω t k).2.2,
    fun r k ↦ hval 0 (fun _ ↦ r) measurable_const (fun _ ↦ r.coe_nonneg) k⟩

end Incognita.P001
