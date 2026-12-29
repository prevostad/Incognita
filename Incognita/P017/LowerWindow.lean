/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LocalFamily
public import Incognita.P017.SelfSimilar
public import Incognita.P017.TransferRegret
public import Incognita.P017.ValueBounds
public import Incognita.P017.ValueWindow

/-!
# P017, `thm:lower` and `thm:main`(i): the lower bound for a policy that does not know the horizon

Proof of [INC-P017, Theorem `thm:lower`], as in the paper. If the theorem fails, there are policies
that are too good on the whole window `[η T, T]`, for `T` arbitrarily large. Their limit policy
(`transfer_regret`) is then too good for the game on the window `[2 η, 1]`.

* `exists_forall_riskAt_le_of_directions`: a bound of the risks in the instances of `D^K` gives the
  same bound in all the instances, for another limit policy (a limit of translations).
* `mul_windowValue_add_le`: the contradiction hypothesis, in the limit.
* `Incognita.P017.lower_window` [INC-P017, Theorem `thm:lower`].
* `Incognita.P017.main_lower` [INC-P017, Theorem `thm:main`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Directions

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **From `D^K` to `ℝ^K`**: let `D` be `ℝ`, `[0, ∞)` or `(-∞, 0]`. If the risks of a limit policy
at the times `u ∈ S` are at most `b u` in the instances of `D^K`, those of another limit policy are
at most `b u` in all the instances. -/
lemma exists_forall_riskAt_le_of_directions {D : Set ℝ}
    (hD : D = Set.univ ∨ D = Set.Ici 0 ∨ D = Set.Iic 0) {Q : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q) {S : Set I} (hS : ∀ u ∈ S, 0 < u) {b : I → ℝ≥0∞}
    (hb : ∀ u ∈ S, ∀ h : α → ℝ, (∀ k, h k ∈ D) → riskAt Q h u ≤ b u) :
    ∃ Q' : Measure (Omega α), IsLimitPolicy α Q' ∧ ∀ u ∈ S, ∀ h : α → ℝ, riskAt Q' h u ≤ b u := by
  -- translations that bring every instance into `D^K`
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ x : ℝ, ∀ᶠ n in atTop, x - a n ∈ D := by
    rcases hD with rfl | rfl | rfl
    · exact ⟨0, fun x ↦ .of_forall fun _ ↦ Set.mem_univ _⟩
    · refine ⟨fun n ↦ -n, fun x ↦ ?_⟩
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-x)] with n hn
      rw [Set.mem_Ici]
      linarith
    · refine ⟨fun n ↦ n, fun x ↦ ?_⟩
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x] with n hn
      rw [Set.mem_Iic]
      linarith
  obtain ⟨φ, hφ, Q', hQ', hlim⟩ := exists_tendsto_riskAt_unit (fun n ↦ translate α (a n) Q)
    fun n ↦ Incognita.P001.isLimitPolicy_translate hQ (a n)
  refine ⟨Q', hQ', fun u hu h ↦ le_of_tendsto (hlim u (hS u hu) h) ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_all.2 fun k ↦ ha (h k))] with n hn
  rw [riskAt_translate hQ _ _ (hS u hu)]
  exact hb u hu _ hn

end Directions

section Window

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {C : Set (Measure ℝ)}

/-- **The bound on the window, in the limit**: let policies `π_j` and horizons `T_j → ∞` satisfy
`sup_ν R_n(π_j, ν) / √n + e ≤ B` for all the rounds `n ∈ [x T_j / 2, T_j]`. Then `c W_K^x + e ≤ B`,
for the constant `c` of a local family in the class. -/
lemma mul_windowValue_add_le {ν₀ : Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ} {c : ℝ}
    {p : ℕ → ℝ → ℝ → ℝ} (hloc : IsLocalFamily C ν₀ D s c p) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) (alg : ℕ → Learning.Algorithm Unit α ℝ)
    {e B : ℝ≥0∞} (he : e ≠ ⊤) (hB : ∀ j, ∀ n : ℕ, x / 2 * T j ≤ n → n ≤ T j →
      worstCaseRegret (alg j) (productClass fun _ : α ↦ C) n / ENNReal.ofReal √n + e ≤ B) :
    ENNReal.ofReal c * windowValue α x + e ≤ B := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hloc.pos).ne'
  have heB : e ≤ B := le_add_self.trans
    (hB 0 (T 0) (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)) le_rfl)
  obtain ⟨Q, φ, hQ, hφ, hlim⟩ := transfer_regret hloc hT alg
  have hpos : ∀ u ∈ {u : I | x ≤ u}, 0 < u := fun u hu ↦ unitInterval.coe_pos.1 (hx.trans_le hu)
  -- the bound of the risks in the instances of `D^K`
  have hrisk : ∀ u ∈ {u : I | x ≤ u}, ∀ h : α → ℝ, (∀ k, h k ∈ D) →
      riskAt Q h u ≤ (B - e) * ENNReal.ofReal √(u : ℝ) / ENNReal.ofReal c := fun u hu h hh ↦ by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_of_tendsto (hlim u (hpos u hu) h hh) ?_
    have hTφ := hT.comp hφ.tendsto_atTop
    have hlaw : ∀ᶠ j in atTop, ∀ k, localLaw ν₀ p (T (φ j)) (h k) ∈ C := eventually_all.2 fun k ↦
      hTφ.eventually ((hloc.eventually_law (h k) (hh k)).mono fun _ hj ↦ hj.2.2.2.2)
    filter_upwards [hlaw, hTφ.eventually_ge_atTop ⌈2 / x⌉₊] with j hj hTj
    set N : ℕ := T (φ j)
    have hN2 : 2 ≤ x * N := (div_le_iff₀' hx).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hTj))
    have hN0 : (0 : ℝ) < N := (mul_pos_iff_of_pos_left hx).1 (by linarith)
    have huN : x * N ≤ u * N := mul_le_mul_of_nonneg_right hu hN0.le
    set n : ℕ := ⌊(u : ℝ) * N⌋₊
    have hn1 : (u : ℝ) * N < n + 1 := Nat.lt_floor_add_one _
    have hn2 : (n : ℝ) ≤ u * N := Nat.floor_le (mul_nonneg u.property.1 hN0.le)
    have hnN : n ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left hN0.le u.property.2)
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq : ENNReal.ofReal √(n : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hn0)).ne'
    have hsub : worstCaseRegret (alg (φ j)) {localInstance ν₀ p N h} n ≤
        worstCaseRegret (alg (φ j)) (productClass fun _ : α ↦ C) n :=
      biSup_mono fun ν hν ↦ by
        rw [Set.mem_singleton_iff.1 hν]
        exact hj
    have hbound := ENNReal.le_sub_of_add_le_right he (hB (φ j) n (by linarith) hnN)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hsq) (Or.inl ENNReal.ofReal_ne_top)] at hbound
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hN0)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul u.property.1]
    refine hsub.trans (hbound.trans ?_)
    gcongr
  -- the same bound in all the instances, for another policy
  obtain ⟨Q', hQ', hle⟩ := exists_forall_riskAt_le_of_directions hloc.directions hQ hpos hrisk
  have hW : windowValue α x ≤ (B - e) / ENNReal.ofReal c := by
    refine iInf₂_le_of_le Q' hQ' (iSup₂_le fun u hu ↦ iSup_le fun h ↦ ?_)
    have hsu : ENNReal.ofReal √(u : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (hx.trans_le hu))).ne'
    rw [ENNReal.div_le_iff_le_mul (Or.inl hsu) (Or.inl ENNReal.ofReal_ne_top)]
    refine (hle u hu h).trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hW
  exact (add_le_add_left hW e).trans_eq (tsub_add_cancel_of_le heB)

end Window

/-- [INC-P017, Theorem `thm:lower`] Let `K ≥ 2` and let `𝒞` be rich at variance `σ̄²`. For every `ε
> 0` there are `η ∈ (0, 1)` and `T₀` such that, for every `T ≥ T₀` and every policy `π`, which may
depend on `T`, `max_{ηT ≤ n ≤ T} sup_{ν ∈ 𝒞^K} R_n(π, ν) / √n ≥ σ̄ W_K - ε`. -/
theorem lower_window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ, ∃ n : ℕ, η * T ≤ n ∧ n ≤ T ∧
        ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
          Incognita.StochasticBandits.worstCaseRegret alg
              (Incognita.StochasticBandits.productClass fun _ : α ↦ C) n /
            ENNReal.ofReal (Real.sqrt n) + ENNReal.ofReal ε := by
  rcases le_or_gt σbar 0 with hσ | hσ
  · refine ⟨1 / 2, by norm_num, 0, fun T _ alg ↦ ⟨T, ?_, le_rfl, ?_⟩⟩
    · linarith [Nat.cast_nonneg (α := ℝ) T]
    · rw [ENNReal.ofReal_of_nonpos hσ, zero_mul]
      exact zero_le
  have hWtop : anytimeValue α ≠ ⊤ :=
    ((value_bounds (α := α)).2.2.1.trans_lt value_bounds.2.2.2.1).ne
  set B := ENNReal.ofReal σbar * anytimeValue α with hBdef
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop
  -- the choice of the parameters: one `x` for `ε'` and for the window
  obtain ⟨x, hx, hx0, hx1⟩ : ∃ x : ℝ,
      B < ENNReal.ofReal (σbar - x) * windowValue α x + ENNReal.ofReal ε ∧ 0 < x ∧ x < 1 := by
    have h1 : Tendsto (fun x : ℝ ↦ ENNReal.ofReal (σbar - x)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal σbar)) := by
      have h : Continuous fun x : ℝ ↦ ENNReal.ofReal (σbar - x) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := (ENNReal.Tendsto.mul h1 (Or.inr hWtop) (value_window (α := α)).2.2
      (Or.inr ENNReal.ofReal_ne_top)).add_const (ENNReal.ofReal ε)
    have h3 := h2.eventually (lt_mem_nhds
      (ENNReal.lt_add_right hBtop (ENNReal.ofReal_pos.2 hε).ne'))
    exact (h3.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨ν₀, D, s, c, p, hloc, hc⟩ := local_family hσ hC hx0
  refine ⟨x / 2, ⟨by positivity, by linarith⟩, ?_⟩
  by_contra! hneg
  choose T hT alg hbad using hneg
  refine (mul_windowValue_add_le hloc hx0 hx1 (tendsto_atTop_mono hT tendsto_id) alg
    ENNReal.ofReal_ne_top fun j n h1 h2 ↦ (hbad j n h1 h2).le).not_gt (hx.trans_le ?_)
  gcongr

/-- [INC-P017, Theorem `thm:main`(i)] For every `K ≥ 2`, every class `𝒞` that is rich at variance
`σ̄²` and every anytime policy `π`, `limsup_{T → ∞} sup_{ν ∈ 𝒞^K} R_T(π, ν) / √T ≥ σ̄ W_K`. -/
theorem main_lower
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar)
    (alg : Learning.Algorithm Unit α ℝ) :
    ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
      Filter.limsup (fun T : ℕ ↦
        Incognita.StochasticBandits.worstCaseRegret alg
            (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T /
          ENNReal.ofReal (Real.sqrt T)) Filter.atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨η, hη, T₀, hT₀⟩ := lower_window (α := α) hC (NNReal.coe_pos.2 hε)
  rw [← tsub_le_iff_right]
  refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ?_)
  obtain ⟨n, hn, -, h⟩ := hT₀ (max T₀ ⌈N / η⌉₊) (le_max_left _ _) alg
  refine ⟨n, ?_, ?_⟩
  · have h1 := (Nat.le_ceil (N / η)).trans (Nat.cast_le.2 (le_max_right T₀ _))
    exact_mod_cast ((div_le_iff₀' hη.1).1 h1).trans hn
  · rwa [ENNReal.ofReal_coe_nnreal, ← tsub_le_iff_right] at h

end Incognita.P017
