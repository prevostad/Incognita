/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PrepareEstimates
public import Incognita.P014.TwoAheadExplicit

/-! # P014, `lem:prep-bad`: wrong estimates of Prepare are rare

* `Prepare.kinfHat_accurate`: the pathwise part of [INC-P014, Lemma `lem:prep-bad`].
* `prepare_wrong_estimates_rare`: [INC-P014, Lemma `lem:prep-bad`], the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset Filter Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P014

namespace Prepare

/-- A union bound over a set of integers, with a summable bound of the terms and a common factor. -/
private lemma measure_exists_mem_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {I : Set ℕ}
    {S : ℕ → Set Ω} {b : ℕ → ℝ} {E : ℝ} (hb : ∀ n, 0 ≤ b n) (hs : Summable b)
    (hS : ∀ n ∈ I, Q (S n) ≤ ENNReal.ofReal (b n * E)) :
    Q {ω | ∃ n ∈ I, ω ∈ S n} ≤ ENNReal.ofReal ((∑' n, b n) * E) := by
  rw [ENNReal.ofReal_mul (tsum_nonneg hb), ENNReal.ofReal_tsum_of_nonneg hb hs,
    ← ENNReal.tsum_mul_right]
  have h : {ω | ∃ n ∈ I, ω ∈ S n} ⊆ ⋃ n, {ω | n ∈ I ∧ ω ∈ S n} :=
    fun ω ⟨n, h⟩ ↦ Set.mem_iUnion.mpr ⟨n, h⟩
  refine (measure_mono h).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_))
  by_cases hn : n ∈ I
  · exact (measure_mono (t := S n) (by rintro ω ⟨-, h⟩; exact h)).trans
      ((hS n hn).trans_eq (ENNReal.ofReal_mul (hb n)))
  · simp [hn]

/-- A union bound over the counts `n` with `n^(1/q) ≥ y`: half of the exponent sums the series, the
other half gives the decay in `y`. -/
private lemma measure_exists_count_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {I : Set ℕ}
    {S : ℕ → Set Ω} {D p c q y : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (hq : 0 < q)
    (hI : ∀ n ∈ I, y ≤ (n : ℝ) ^ (1 / q))
    (hS : ∀ n ∈ I, Q (S n) ≤
      ENNReal.ofReal (D * (n : ℝ) ^ p * Real.exp (-c * (n : ℝ) ^ (1 / q)))) :
    Q {ω | ∃ n ∈ I, ω ∈ S n} ≤ ENNReal.ofReal
      ((∑' n : ℕ, D * ((n : ℝ) ^ p * Real.exp (-(c / 2) * (n : ℝ) ^ (1 / q)))) *
        Real.exp (-(c / 2 * y))) := by
  refine measure_exists_mem_le (fun n ↦ by positivity) (((summable_nat_add_iff 1).mp
    (TwoAhead.summable_series p (half_pos hc) hq)).mul_left D)
    fun n hn ↦ (hS n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := hI n hn
  calc _ = D * ((n : ℝ) ^ p * Real.exp (-(c / 2) * (n : ℝ) ^ (1 / q))) *
        Real.exp (-(c / 2 * (n : ℝ) ^ (1 / q))) := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ _ := by gcongr

/-- [INC-P014, proof of Lemma `lem:prep-bad`] Let `ℓ ≥ k₀` and `V_{ℓ+1} ≥ ψ_{ℓ+1} ≥ 1`. If the
reference at `t_{ℓ+1}` is optimal, the empirical means over at least `ψ_{ℓ+1}` rewards are right,
`a` has at least `ψ_{ℓ+1} / κ̄` pulls and its empirical divergence at the level `ms` is right, then
`q̂_{ℓ+1}(a)` is finite and equal to `k` up to the factors `1 ± ψ_{ℓ+1}^(-1/3) / 4`. -/
lemma kinfHat_accurate {K : ℕ} {α : Type*} [DecidableEq α] [Nonempty α] [Finite α]
    {P : Prepare.Input} {e : Fin K ≃ α} {ω : ℕ → Round Unit α ℝ} {ℓ : ℕ} (hω : P.Follows e ω)
    (hmono : Monotone P.t) (hY : ∀ n, IT.feedback n ω ∈ Set.Icc (0 : ℝ) 1) (hℓ : P.k₀ ≤ ℓ)
    (hψ : 1 ≤ P.ψ (ℓ + 1)) (hV : P.ψ (ℓ + 1) ≤ P.net K (ℓ + 1)) {m : α → ℝ} {ms k : ℝ}
    (hms0 : 0 ≤ ms) (hms : ms < 1) (hk : 0 < k) {a : α}
    (hR : m (P.reference e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω)) = ms)
    (h2 : ∀ c, P.ψ (ℓ + 1) ≤ pullCount IT.action c (P.t (ℓ + 1)) ω →
      |HY.pseudoMean 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) c - m c| ≤
        TwoAhead.rhoBar ms k * (pullCount IT.action c (P.t (ℓ + 1)) ω : ℝ) ^ (-(1 / 3 : ℝ)))
    (hN : P.ψ (ℓ + 1) ≤ TwoAhead.kappaBar ms * pullCount IT.action a (P.t (ℓ + 1)) ω)
    (h3 : |(HY.pseudoKinf 0 (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) a ms).toReal - k| ≤
      TwoAhead.zetaBar k / 8 * (TwoAhead.kappaBar ms *
        pullCount IT.action a (P.t (ℓ + 1)) ω) ^ (-(1 / 3 : ℝ))) :
    P.kinfHat e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a ≠ ⊤ ∧
      |(P.kinfHat e (ℓ + 1) (IT.hist (P.t (ℓ + 1)) ω) a).toReal - k| ≤
        P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ)) / 4 * k := by
  have hψ0 : 0 < P.ψ (ℓ + 1) := by linarith
  have hζ : 0 < TwoAhead.zetaBar k := lt_min hk one_pos
  have hanti {x : ℝ} (hx : P.ψ (ℓ + 1) ≤ x) :
      x ^ (-(1 / 3 : ℝ)) ≤ P.ψ (ℓ + 1) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hψ0 hx (by norm_num)
  have hY' : ∀ i, (IT.hist (P.t (ℓ + 1)) ω i).feedback ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hY i
  have hcount : 1 ≤ HY.count (IT.hist (P.t (ℓ + 1)) ω) (P.t (ℓ + 1)) a :=
    (one_le_pullCount hω (hℓ.trans ℓ.le_succ) hmono a).trans_eq
      (HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) le_rfl a).symm
  have hRN := hV.trans (Nat.cast_le.mpr (reference_succ_spec (e := e) hω hℓ hmono).1)
  have h2' := h2 _ hRN
  rw [hR] at h2'
  refine empKinf_ne_top_and_abs_sub_le hY' hcount (HY.pseudoMean_nonneg le_rfl hY' _) hms0 hms hk
    (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hψ (by norm_num))
    (h2'.trans (mul_le_mul_of_nonneg_left (hanti hRN) ?_))
    (h3.trans (mul_le_mul_of_nonneg_left (hanti hN) (by positivity)))
  unfold TwoAhead.rhoBar
  exact div_nonneg (mul_nonneg (by linarith) hζ.le) (by norm_num)

end Prepare

/-- **Wrong estimates of the divergence are rare** [INC-P014, Lemma `lem:prep-bad`]: from some rank
on, by `Prepare.kinfHat_accurate`, a wrong estimate has four causes, each with a union bound over
the ranks (`prepare_leader_rare`, `prepare_min_count`) or over the counts; the first ranks enter the
constant `C`. -/
theorem prepare_wrong_estimates_rare {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hfit : g.PlanFits ψ γ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) {ms Ka : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hKa : Ka = (LMLExplore.Bandits.dInf unitLaws (ν a) ms).toReal) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (e : Fin (Fintype.card α) ≃ α) (alg : Algorithm Unit α ℝ),
      IsBatched alg g →
      (∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)), P.Follows e ω) →
      ∀ ℓ, k₀ ≤ ℓ →
        (trajMeasure alg (Environment.bandit ν)).real
            {ω | ∃ j, ℓ ≤ j ∧ (P.kinfHat e j (IT.hist (g.t j) ω) a = ⊤ ∨
              ψ j ^ (-(1 / 3 : ℝ)) * Ka / 4 <
                |(P.kinfHat e j (IT.hist (g.t j) ω) a).toReal - Ka|)} ≤
          C * Real.exp (-(c₀ * Real.log (g.t ℓ) ^ (1 / 4 : ℝ))) := by
  obtain ⟨C₁, hC₁, hlead⟩ := prepare_leader_rare hK g hplan hk₀ hfit hP ν hν ⟨a, ha⟩
  obtain ⟨C₄, c₄, hC₄, hc₄, hmin⟩ := prepare_min_count hK g hplan hk₀ hfit hP ν hν ⟨a, ha⟩
  subst hP
  have hΔ := (TwoAhead.minGap_pos_le_one hν ⟨a, ha⟩).1
  obtain ⟨-, hma, -, -⟩ := P000.gap_eq_and_two_mul_sq_le_toReal_dInf hν a
  have hm (c : α) : ∫ y, id y ∂(ν c) ≤ ms :=
    hms ▸ le_ciSup (Set.finite_range fun b ↦ ∫ y, id y ∂(ν b)).bddAbove c
  have hms0 : 0 ≤ ms := hma.1.trans (hm a)
  have hms1 : ms < 1 := hms ▸ hν.2
  have hk : 0 < Ka := by rw [hKa, hms]; exact P000.toReal_dInf_pos hν ha
  have hκ := TwoAhead.kappaBar_pos hms0 hms1
  obtain ⟨hr1, hr2, -⟩ := TwoAhead.rates_pos hms0 hms1 hk
  have hρ : 0 < TwoAhead.rhoBar ms Ka := by
    have : 0 < TwoAhead.zetaBar Ka := lt_min hk one_pos
    have : 0 < 1 - ms := by linarith
    unfold TwoAhead.rhoBar
    positivity
  have hD : 0 ≤ TwoAhead.devConst ms Ka := by
    have : 0 < 1 - ms := by linarith
    unfold TwoAhead.devConst
    positivity
  rw [← hms] at hmin
  have hmono : Monotone (Prepare.gridInput g ψ γ k₀).t := g.strictMono.monotone
  obtain ⟨E, hE⟩ := eventually_atTop.mp (((Prepare.eventually_mul_le_net Fintype.card_pos hfit
    zero_le_one).and (eventually_ge_atTop (k₀ + 1))).and
      (g.tendsto_logEnd_atTop.eventually_ge_atTop 1))
  set κ := TwoAhead.kappaBar ms
  set ρ := TwoAhead.rhoBar ms Ka
  set r := TwoAhead.devRate ms Ka
  set θ := minGap ν / 6 with hθ
  have hθ0 : 0 < θ := by positivity
  set A₁ := ∑' j : ℕ, C₁ * (j : ℝ) ^ (-(1 + θ))
  set A₂ := ∑' n : ℕ, (2 * Fintype.card α : ℝ) *
    ((n : ℝ) ^ (0 : ℝ) * Real.exp (-(2 * ρ ^ 2 / 2) * (n : ℝ) ^ (1 / 3 : ℝ)))
  set A₃ := ∑' n : ℕ, TwoAhead.devConst ms Ka *
    ((n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(r / 2) * (n : ℝ) ^ (1 / 4 : ℝ)))
  have hA₁ : 0 ≤ A₁ := tsum_nonneg fun _ ↦ by positivity
  have hA₂ : 0 ≤ A₂ := tsum_nonneg fun _ ↦ by positivity
  have hA₃ : 0 ≤ A₃ := tsum_nonneg fun _ ↦ by positivity
  set c₀ := min (min θ (2 * ρ ^ 2 / 2)) (min (r / 2 / κ ^ (1 / 4 : ℝ)) c₄)
  have hc₀ : 0 < c₀ := by
    refine lt_min (lt_min hθ0 (by positivity)) (lt_min (by positivity) hc₄)
  refine ⟨A₁ + A₂ + A₃ + C₄ + Real.exp (c₀ * Real.log (g.t E) ^ (1 / 4 : ℝ)), c₀, by positivity,
    hc₀, fun e alg hb hfol ℓ hℓ ↦ ?_⟩
  set Q := trajMeasure alg (Environment.bandit ν)
  set y := Real.log (g.t ℓ) ^ (1 / 4 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (g.logEnd_nonneg ℓ) _
  rcases Nat.lt_or_ge ℓ E with h | h
  · -- the first ranks
    have h1 : y ≤ Real.log (g.t E) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (g.logEnd_nonneg ℓ) (g.logEnd_monotone h.le) (by norm_num)
    calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ Real.exp (c₀ * Real.log (g.t E) ^ (1 / 4 : ℝ)) * Real.exp (-(c₀ * y)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have := mul_le_mul_of_nonneg_left h1 hc₀.le
          linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have hx : 1 ≤ Real.log (g.t ℓ) := (hE ℓ h).2
  have hyx : y ≤ Real.log (g.t ℓ) :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_eq (Real.rpow_one _)
  have hψx {j : ℕ} (hj : ℓ ≤ j) : Real.log (g.t ℓ) ≤ ψ j :=
    (g.logEnd_monotone (by omega)).trans (hfit.log_le_horizon j (hℓ.trans hj))
  -- each cause has a probability of the right order
  have hexp {A c z : ℝ} (hA : 0 ≤ A) (hcz : c₀ * y ≤ c * z) :
      ENNReal.ofReal (A * Real.exp (-(c * z))) ≤ ENNReal.ofReal (A * Real.exp (-(c₀ * y))) := by
    gcongr
  -- (1) the reference is sub-optimal at some rank
  have h1 := (Prepare.measure_exists_mem_le (Q := Q) (I := Set.Ici ℓ)
    (S := fun j ↦ {ω | 0 < gap ν ((Prepare.gridInput g ψ γ k₀).reference e j
      (IT.hist (g.t j) ω))}) (b := fun j ↦ C₁ * (j : ℝ) ^ (-(1 + θ)))
    (E := Real.exp (-(θ * Real.log (g.t ℓ)))) (fun j ↦ by positivity)
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left C₁) fun j hj ↦ ?_).trans
      (hexp hA₁ (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) hyx hy0 hθ0.le))
  swap
  · have hj' : ℓ ≤ j := hj
    have h0 := g.t_pos (ℓ := j) (by omega)
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (((hlead e alg hb hfol j (hℓ.trans hj')).2).trans ?_)
    rw [mul_assoc, show -(1 + minGap ν / 3) = -(1 + θ) + -θ by rw [hθ]; ring, Real.rpow_add h0]
    refine mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hj0 (Nat.cast_le.mpr (g.le_t j)) (by linarith)) ?_
      (by positivity) (by positivity)) hC₁.le
    rw [Real.rpow_def_of_pos h0, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (g.logEnd_monotone hj') hθ0.le
    unfold Grid.logEnd at this
    linarith
  -- (2) an empirical mean over many rewards is wrong
  have hn1 {n : ℕ} (hn : Real.log (g.t ℓ) ≤ n) : (1 : ℝ) ≤ n := hx.trans hn
  have h2 := (Prepare.measure_exists_count_le (Q := Q) (I := {n : ℕ | Real.log (g.t ℓ) ≤ n})
    (D := 2 * Fintype.card α) (p := 0) (c := 2 * ρ ^ 2) (q := 3) (y := y) (by positivity) hr1
    three_pos (fun n hn ↦ (Real.rpow_le_rpow (by linarith) hn (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (hn1 hn) (by norm_num)))
    fun n hn ↦ (TwoAhead.measure_exists_mean_dev_le (alg := alg) hν hρ
      (Nat.one_le_cast.mp (hn1 hn))).trans_eq (by rw [Real.rpow_zero]; ring_nf)).trans
    (hexp hA₂ (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hy0))
  -- (3) the empirical divergence of `a` at the level `ms` is wrong
  have h3 := (Prepare.measure_exists_count_le (Q := Q) (I := {n : ℕ | Real.log (g.t ℓ) ≤ κ * n})
    (D := TwoAhead.devConst ms Ka) (p := 2 / 3) (c := r) (q := 4) (y := y / κ ^ (1 / 4 : ℝ)) hD hr2
    four_pos (fun n hn ↦ by
      rw [hy, ← Real.div_rpow (by linarith) hκ.le]
      exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hκ).mpr hn) (by norm_num))
    fun n hn ↦ measure_exists_pullCount_eq_lt_abs_pseudoKinf_sub_le (alg := alg) hν a
      (Nat.cast_pos.mp (pos_of_mul_pos_right ((by linarith : 0 < Real.log (g.t ℓ)).trans_le hn)
        hκ.le)) hms0 hms1 hk hKa).trans
    (hexp hA₃ (by
      rw [← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hy0))
  -- (4) an arm has a small count
  have h4 := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    (hmin e alg hb hfol ℓ (by have := (hE ℓ h).1.2; omega))
  replace h4 := h4.trans (hexp hC₄.le (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
    (hyx.trans ((g.logEnd_monotone (by omega)).trans (hfit.log_le_horizon (ℓ - 1)
      (by have := (hE ℓ h).1.2; omega)))) hy0 hc₄.le))
  refine (ENNReal.toReal_le_of_le_ofReal (b := (A₁ + A₂ + A₃ + C₄) * Real.exp (-(c₀ * y)))
    (by positivity) ?_).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [add_mul, add_mul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) h3)) h4))
  filter_upwards [hfol, ae_feedback_mem_Icc (alg := alg) hν] with ω hω hY ⟨j, hj, hbad⟩
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hcon
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have hi := (hE (i + 1) (by omega)).1
  have hψj := hψx hj
  have hN : ψ (i + 1) ≤ κ * pullCount IT.action a (g.t (i + 1)) ω :=
    (div_le_iff₀' hκ).mp (not_lt.mp fun h' ↦ n4 ⟨a, i + 1, hj, h'⟩)
  obtain ⟨h5, h6⟩ := Prepare.kinfHat_accurate (P := Prepare.gridInput g ψ γ k₀) (e := e)
    (m := fun c ↦ ∫ y, id y ∂(ν c)) hω hmono hY (Nat.le_of_succ_le_succ hi.2) (hx.trans hψj)
    ((one_mul _).ge.trans hi.1.1) hms0 hms1 hk (a := a)
    (le_antisymm (hm _) (not_lt.mp fun h' ↦ n1 ⟨i + 1, hj, sub_pos.mpr (hms ▸ h')⟩))
    (fun c hc ↦ not_lt.mp fun h' ↦ n2 ⟨_, hψj.trans hc, c, _, rfl, h'⟩) hN
    (not_lt.mp fun h' ↦ n3 ⟨_, hψj.trans hN, _, rfl, h'⟩)
  rcases hbad with h' | h'
  · exact h5 h'
  · exact absurd (h6.trans_eq (show ψ (i + 1) ^ (-(1 / 3 : ℝ)) / 4 * Ka = _ by ring))
      (not_le.mpr h')

end Incognita.P014
