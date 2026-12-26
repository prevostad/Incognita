/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Relations
public import Incognita.P006.KInf
public import Incognita.P014.TwoAheadLimits

/-! # P014, `lem:bench`: properties of the benchmark

* `isLeast_sharingValue`: the minimum of the linear programs of [INC-P014, Definition `def:bench`]
  is attained as soon as some vector is admissible.
* `exists_windowLevel_le`: `β_j(ϑ) ≤ C log t_j` for every `j ≥ 1`.
* `eventually_sum_max_le`: the constraints with `t_j ≥ 2 t_ℓ` hold for every `κ`.
* `mem_sharingSet_of_forall`: an admissible vector.
* `benchmark_properties`: Lemma `lem:bench`, the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

/-- The minimum of a linear program of [INC-P014, Definition `def:bench`] with positive weights is
attained, if some vector is admissible. The admissible set is closed, for any number of constraints,
and the vectors of small value are bounded. -/
lemma isLeast_sharingValue {α ι : Type*} {S : Finset α} {w lo : α → ℝ} {m : ι → α → ℝ}
    {D : ι → ℝ} (hw : ∀ a ∈ S, 0 < w a) (hlo : ∀ a ∈ S, 0 ≤ lo a)
    (hne : (sharingSet S lo m D).Nonempty) :
    IsLeast ((fun κ : α → ℝ ↦ ∑ a ∈ S, w a * κ a) '' sharingSet S lo m D)
      (sharingValue S w lo m D) := by
  classical
  obtain ⟨κ₀, hκ₀⟩ := hne
  set f : (α → ℝ) → ℝ := fun κ ↦ ∑ a ∈ S, w a * κ a
  -- the values outside `S` can be replaced by `0`
  let cut : (α → ℝ) → α → ℝ := fun κ a ↦ if a ∈ S then κ a else 0
  have hcut {κ : α → ℝ} (h : κ ∈ sharingSet S lo m D) : cut κ ∈ sharingSet S lo m D :=
    ⟨fun a ha ↦ by simpa [cut, ha] using h.1 a ha, fun i ↦
      (Finset.sum_congr rfl fun a ha ↦ by simp [cut, ha]).trans_le (h.2 i)⟩
  have hfcut (κ : α → ℝ) : f (cut κ) = f κ := Finset.sum_congr rfl fun a ha ↦ by simp [cut, ha]
  have hf : Continuous f := by fun_prop
  have hclosed : IsClosed (sharingSet S lo m D) := by
    have h : sharingSet S lo m D = (⋂ a ∈ S, {κ : α → ℝ | lo a ≤ κ a}) ∩
        ⋂ i, {κ : α → ℝ | ∑ a ∈ S, max (m i a - κ a) 0 ≤ D i} := by
      ext κ; simp [sharingSet]
    rw [h]
    exact (isClosed_biInter fun a _ ↦ isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop))
  let R : α → ℝ := fun a ↦ if a ∈ S then f κ₀ / w a else 0
  have hbox {κ : α → ℝ} (h : κ ∈ sharingSet S lo m D) (hle : f κ ≤ f κ₀) :
      cut κ ∈ sharingSet S lo m D ∩ Set.Icc 0 R := by
    refine ⟨hcut h, fun a ↦ ?_, fun a ↦ ?_⟩ <;> by_cases ha : a ∈ S <;> simp only [cut, R, ha,
      ite_true, ite_false, Pi.zero_apply, le_refl]
    · exact (hlo a ha).trans (h.1 a ha)
    · rw [le_div_iff₀' (hw a ha)]
      exact (Finset.single_le_sum (f := fun a ↦ w a * κ a) (fun b hb ↦
        mul_nonneg (hw b hb).le ((hlo b hb).trans (h.1 b hb))) ha).trans hle
  obtain ⟨κ, hκ, hmin⟩ := (isCompact_Icc.inter_left hclosed).exists_isMinOn
    ⟨_, hbox hκ₀ le_rfl⟩ hf.continuousOn
  have hleast : IsLeast (f '' sharingSet S lo m D) (f κ) := by
    refine ⟨⟨κ, hκ.1, rfl⟩, ?_⟩
    rintro _ ⟨κ', hκ', rfl⟩
    rcases le_total (f κ') (f κ₀) with h | h
    · exact (hmin (hbox hκ' h)).trans_eq (hfcut κ')
    · exact ((hmin (hbox hκ₀ le_rfl)).trans_eq (hfcut κ₀)).trans h
  rwa [sharingValue, hleast.csInf_eq]

section Window

variable {K : ℕ} {g : Grid K} {θ : ℕ → ℝ}

lemma windowLevel_nonneg (hθ : g.IsWindow θ) (ℓ : ℕ) : 0 ≤ g.windowLevel θ ℓ :=
  (g.logEnd_nonneg (ℓ + 2)).trans (g.log_t_add_two_le_windowLevel (hθ.pos _ (by omega)).le)

/-- [INC-P014, Lemma `lem:bench`, first claim] If the ratios are bounded, `β_j(ϑ) ≤ C log t_j` for
every `j ≥ 1`. -/
lemma exists_windowLevel_le (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hθ : g.IsWindow θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, 1 ≤ j → g.windowLevel θ j ≤ C * Real.log (g.t j) := by
  obtain ⟨X, hX⟩ := hratio
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  obtain ⟨D, hD0, hD⟩ := Asymptotics.bound_of_isBigO_nat_atTop hθ.isBigO
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set E := Real.log (1 + 4 * D)
  have hE : 0 ≤ E := Real.log_nonneg (by linarith)
  -- the last end `t_q` of the window is at most `(1 + 4 D) t_{j+1}`
  have h1 : g.windowLevel θ =O[atTop] g.logEnd := by
    refine Asymptotics.IsBigO.of_bound (X * (E / Real.log 2 + X)) ?_
    have hXr := TwoAhead.eventually_logEnd_succ_le_mul hX
    filter_upwards [hXr, eventually_forall_ge_atTop.2 hXr, eventually_ge_atTop 1] with j h2 h3 h4
    rw [Real.norm_of_nonneg (windowLevel_nonneg hθ j), Real.norm_of_nonneg (g.logEnd_nonneg j)]
    have hL : 0 < Real.log (g.t (j + 1)) := g.logEnd_pos (by omega)
    have ht : (0 : ℝ) < g.t (j + 1) := g.t_pos (by omega)
    obtain ⟨q, hq, hq'⟩ := g.exists_windowLevel_eq (ℓ := j) (hθ.pos _ (by omega)).le
    have h5 : θ (j + 1) ≤ D * Real.log (g.t (j + 1)) := by
      have := hD hL.ne'
      rwa [Real.norm_of_nonneg (hθ.pos _ (by omega)).le, Real.norm_of_nonneg hL.le] at this
    have h6 : Real.log (g.t (j + 1)) ^ 2 ≤ 4 * g.t (j + 1) := by
      have h7 : Real.log (g.t (j + 1)) ≤ 2 * √(g.t (j + 1)) := by
        have := Real.log_le_self (Real.sqrt_nonneg (g.t (j + 1) : ℝ))
        rw [Real.log_sqrt ht.le] at this
        linarith
      calc _ ≤ (2 * √(g.t (j + 1) : ℝ)) ^ 2 := pow_le_pow_left₀ hL.le h7 2
        _ = 4 * g.t (j + 1) := by rw [mul_pow, Real.sq_sqrt ht.le]; norm_num
    have h8 : (g.t q : ℝ) ≤ (1 + 4 * D) * g.t (j + 1) := by
      have h9 := mul_le_mul_of_nonneg_right h5 hL.le
      have h10 := mul_le_mul_of_nonneg_left h6 hD0.le
      nlinarith [hq.2]
    have h11 : g.logEnd q ≤ E + g.logEnd (j + 1) := by
      rw [Grid.logEnd, Grid.logEnd, ← Real.log_mul (by positivity) ht.ne']
      exact Real.log_le_log (g.t_pos (by have := hq.1; omega)) h8
    have h12 : E ≤ E / Real.log 2 * g.logEnd j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left (g.log_two_le_logEnd h4) hE
    rw [hq', mul_assoc]
    refine (h3 q (by have := hq.1; omega)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    linarith
  obtain ⟨C, hC0, hC⟩ := Asymptotics.bound_of_isBigO_nat_atTop h1
  refine ⟨C, hC0, fun j hj ↦ ?_⟩
  have := hC (g.logEnd_pos hj).ne'
  rwa [Real.norm_of_nonneg (windowLevel_nonneg hθ j), Real.norm_of_nonneg (g.logEnd_nonneg j)]
    at this

variable {α : Type*} {S : Finset α} {k : α → ℝ} {C : ℝ}

/-- [INC-P014, Lemma `lem:bench`, last claim] For `j` large, the constraint of rank `j` holds for
every `κ ≥ 0` and every `ℓ` with `t_j ≥ 2 t_ℓ`. The numbers `k_a` are the divergences `𝒦_a`. -/
lemma eventually_sum_max_le (hθ : g.IsWindow θ) (hk : ∀ a ∈ S, 0 < k a)
    (hC : ∀ j, 1 ≤ j → g.windowLevel θ j ≤ C * Real.log (g.t j)) :
    ∀ᶠ j in atTop, ∀ κ : α → ℝ, (∀ a ∈ S, 0 ≤ κ a) → ∀ ℓ, 2 * g.t ℓ ≤ g.t j →
      ∑ a ∈ S, max (g.windowLevel θ j / k a - κ a) 0 ≤ (g.t j : ℝ) - g.t ℓ := by
  set M := ∑ a ∈ S, 1 / k a
  have hM : 0 ≤ M := Finset.sum_nonneg fun a ha ↦ (one_div_pos.2 (hk a ha)).le
  have hlim : Tendsto (fun j ↦ (g.t j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.strictMono.tendsto_atTop
  have h1 := hlim.eventually ((Real.isLittleO_log_id_atTop.const_mul_left (C * M)).def
    (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [h1, eventually_ge_atTop 1] with j h2 h3 κ hκ ℓ hℓ
  have h4 : (2 : ℝ) * g.t ℓ ≤ g.t j := by exact_mod_cast hℓ
  have h5 : C * M * Real.log (g.t j) ≤ 1 / 2 * g.t j := by
    refine (le_abs_self _).trans (h2.trans_eq ?_)
    rw [id_eq, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc _ ≤ ∑ a ∈ S, g.windowLevel θ j * (1 / k a) := Finset.sum_le_sum fun a ha ↦ by
        rw [mul_one_div]
        exact max_le (by linarith [hκ a ha])
          (div_nonneg (windowLevel_nonneg hθ j) (hk a ha).le)
    _ = g.windowLevel θ j * M := by rw [Finset.mul_sum]
    _ ≤ C * Real.log (g.t j) * M := mul_le_mul_of_nonneg_right (hC j h3) hM
    _ ≤ (g.t j : ℝ) - g.t ℓ := by linarith

/-- If the constraints with `t_j > T` hold for every `κ ≥ 0`, the vector `C log T / 𝒦_a` is
admissible. -/
lemma mem_sharingSet_of_forall (hk : ∀ a ∈ S, 0 < k a) (hC0 : 0 ≤ C)
    (hC : ∀ j, 1 ≤ j → g.windowLevel θ j ≤ C * Real.log (g.t j)) {ℓ T : ℕ} (hℓ : 1 ≤ ℓ)
    (hT : ∀ j, ℓ ≤ j → T < g.t j → ∀ κ : α → ℝ, (∀ a ∈ S, 0 ≤ κ a) →
      ∑ a ∈ S, max (g.windowLevel θ j / k a - κ a) 0 ≤ (g.t j : ℝ) - g.t ℓ) :
    (fun a ↦ C * Real.log T / k a) ∈ sharingSet S 0
      (fun (j : Set.Ici ℓ) a ↦ g.windowLevel θ j / k a) fun j ↦ (g.t j : ℝ) - g.t ℓ := by
  have h0 (a : α) (ha : a ∈ S) : 0 ≤ C * Real.log T / k a :=
    div_nonneg (mul_nonneg hC0 (Real.log_natCast_nonneg _)) (hk a ha).le
  refine ⟨h0, fun ⟨j, hj⟩ ↦ ?_⟩
  rcases lt_or_ge T (g.t j) with h | h
  · exact hT j hj h _ h0
  refine (Finset.sum_nonpos fun a ha ↦ max_le (sub_nonpos.2 ?_) le_rfl).trans
    (sub_nonneg.2 (g.t_le_t hj))
  have hj1 : 1 ≤ j := hℓ.trans hj
  refine div_le_div_of_nonneg_right ((hC j hj1).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    (hk a ha).le
  exact Real.log_le_log (g.t_pos (by omega)) (by exact_mod_cast h)

end Window

/-- **Properties of the benchmark** [INC-P014, Lemma `lem:bench`]: the paper's proof. The admissible
set is closed for infinitely many constraints too, so the last claim is only used to find an
admissible vector. -/
@[nolint unusedArguments]
theorem benchmark_properties {α : Type*}
    [Fintype α] [MeasurableSpace α]
    (_hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (_hsub : ∃ a : α, 0 < gap ν a)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) :
    (∃ C : ℝ, ∀ j, 1 ≤ j → g.windowLevel ϑ j ≤ C * Real.log (g.t j)) ∧
    (∀ ℓ, 1 ≤ ℓ →
      IsLeast ((fun κ : α → ℝ ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), gap ν a * κ a) ''
        sharingSet (Finset.univ.filter fun a ↦ 0 < gap ν a) 0
          (fun (j : Set.Ici ℓ) a ↦ g.windowLevel ϑ j /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          fun j ↦ (g.t j : ℝ) - g.t ℓ) (benchmark g ν ϑ ℓ) ∧
      (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
        gap ν a / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t ℓ) ≤ benchmark g ν ϑ ℓ) ∧
    (∃ C : ℝ, ∀ᶠ ℓ in atTop, benchmark g ν ϑ ℓ ≤ C * Real.log (g.t ℓ)) ∧
    ∀ᶠ ℓ in atTop, ∀ κ : α → ℝ, (∀ a, 0 < gap ν a → 0 ≤ κ a) → ∀ j, ℓ ≤ j → 2 * g.t ℓ ≤ g.t j →
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), max (g.windowLevel ϑ j /
        (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal - κ a) 0 ≤
          (g.t j : ℝ) - g.t ℓ := by
  set S := Finset.univ.filter fun a ↦ 0 < gap ν a
  have hS {a : α} (ha : a ∈ S) : 0 < gap ν a := (Finset.mem_filter.1 ha).2
  set k : α → ℝ := fun a ↦
    (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal
  have hk : ∀ a ∈ S, 0 < k a := fun a ha ↦ by
    obtain ⟨h0, h1, -, h2⟩ := Relations.kinf_bounds_of_gap_pos_of_kinf_bounds P006.kinf_bounds hν
      (hS ha)
    exact ENNReal.toReal_pos (h0.trans_le h1).ne' h2
  obtain ⟨C, hC0, hC⟩ := exists_windowLevel_le hratio hϑ
  have hlast := eventually_forall_ge_atTop.2 (eventually_sum_max_le hϑ hk hC)
  have hleast (ℓ : ℕ) (hℓ : 1 ≤ ℓ) := isLeast_sharingValue (w := gap ν) (lo := 0)
    (m := fun (j : Set.Ici ℓ) a ↦ g.windowLevel ϑ j / k a) (D := fun j ↦ (g.t j : ℝ) - g.t ℓ)
    (S := S) (fun a ha ↦ hS ha) (fun _ _ ↦ le_rfl) <| by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hlast
      refine ⟨_, mem_sharingSet_of_forall (T := max (2 * g.t ℓ) (g.t N)) hk hC0.le hC hℓ
        fun j _ hj κ hκ ↦ ?_⟩
      exact hN N le_rfl j (g.strictMono.lt_iff_lt.1 ((le_max_right _ _).trans_lt hj)).le κ hκ ℓ
        ((le_max_left _ _).trans hj.le)
  refine ⟨⟨C, hC⟩, fun ℓ hℓ ↦ ⟨hleast ℓ hℓ, ?_⟩, ⟨∑ a ∈ S, gap ν a * (C * 2 / k a), ?_⟩, ?_⟩
  · -- the constraint `j = ℓ`
    obtain ⟨κ, hκ, hval⟩ := (hleast ℓ hℓ).1
    refine le_of_le_of_eq ?_ hval
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have h1 := (Finset.single_le_sum (f := fun a ↦ max (g.windowLevel ϑ ℓ / k a - κ a) 0)
      (fun _ _ ↦ le_max_right _ _) ha).trans (hκ.2 ⟨ℓ, Set.self_mem_Ici⟩)
    have h2 : g.windowLevel ϑ ℓ / k a ≤ κ a := by
      have := (le_max_left _ _).trans h1
      linarith
    have h3 : Real.log (g.t ℓ) / k a ≤ κ a := (div_le_div_of_nonneg_right
      ((g.logEnd_monotone (by omega : ℓ ≤ ℓ + 2)).trans
        (g.log_t_add_two_le_windowLevel (hϑ.pos _ (by omega)).le)) (hk a ha).le).trans h2
    calc gap ν a / k a * Real.log (g.t ℓ) = gap ν a * (Real.log (g.t ℓ) / k a) := by ring
      _ ≤ gap ν a * κ a := mul_le_mul_of_nonneg_left h3 (hS ha).le
  · filter_upwards [hlast, eventually_ge_atTop 1] with ℓ h1 h2
    have h3 := (hleast ℓ h2).2 ⟨_, mem_sharingSet_of_forall (T := 2 * g.t ℓ) hk hC0.le hC h2
      fun j hj hj' κ hκ ↦ h1 j hj κ hκ ℓ hj'.le, rfl⟩
    refine h3.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have h4 : Real.log ((2 * g.t ℓ : ℕ) : ℝ) ≤ 2 * Real.log (g.t ℓ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero (g.t_pos (by omega)).ne']
      linarith [show Real.log 2 ≤ Real.log (g.t ℓ) from g.log_two_le_logEnd h2]
    calc gap ν a * (C * Real.log ((2 * g.t ℓ : ℕ) : ℝ) / k a)
        ≤ gap ν a * (C * (2 * Real.log (g.t ℓ)) / k a) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h4 hC0.le) (hk a ha).le) (hS ha).le
      _ = gap ν a * (C * 2 / k a) * Real.log (g.t ℓ) := by ring
  · filter_upwards [hlast] with ℓ h κ hκ j hj hj'
    exact h j hj κ (fun a ha ↦ hκ a (hS ha)) ℓ hj'

end Incognita.P014
