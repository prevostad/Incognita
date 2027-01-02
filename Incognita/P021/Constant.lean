/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.KInf
public import Incognita.TransferBandits.RobustConstant

/-! # P021: properties of the robust constant (lem:constant)

Proofs of the four items of [INC-P021, Lemma `lem:constant`] on the constant `D_a(c)`
(`robustConstant`) and its perturbation `Φ_{ε,η}(c)` (`perturbedRobustConstant`).

Write `f_c(s) = 1 - β_a(μ⋆ - s) - ∑_i c_i 𝒦_inf(ν'_{a,i}, s_i)`, so that `𝒦_a D_a(c)` is the
supremum of `f_c` over `[0, μ⋆]^σ`. It is used through two inequalities, `le_mul_robustConstant` and
`mul_robustConstant_le`; in the second one only the `s` with `f_c(s) ≥ 0` matter, since
`f_c(0) ≥ 0`. So no near-optimal point is chosen, unlike in the paper.

## Main statements

* `profile_raise_le`: raising to `x_i` the coordinates `i ∈ I` of `z` that are in `[x_i - h, x_i]`
  changes a function without jump at the `x_i` by at most `ζ` (eq:move, the profile).
* `exists_profile_free_le` (eq:move): a source with many samples may be made free.
* `constant_lipschitz`, `constant_truncated`, `constant_large_sources`, `constant_perturbed`:
  lem:constant (a), (b), (c), (d).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped Topology

namespace Incognita.P021

/-! ### The divergence, read in `ℝ` -/

section KInf

variable {P : Measure ℝ} {s t : ℝ}

/-- `𝒦_inf(P, ·)` is nondecreasing below the level `1`, in `ℝ`. -/
lemma toReal_dInf_mono (hP : P ∈ unitLaws) (hst : s ≤ t) (ht : t < 1) :
    (dInf unitLaws P s).toReal ≤ (dInf unitLaws P t).toReal :=
  ENNReal.toReal_mono (BatchedBandits.dInf_unitLaws_ne_top hP ht) (BatchedBandits.dInf_mono _ _ hst)

/-- `𝒦_inf(P, s) ≤ log(1/(1 - t))` for `0 ≤ s ≤ t < 1`, in `ℝ`. -/
lemma toReal_dInf_le_log (hP : P ∈ unitLaws) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    (dInf unitLaws P s).toReal ≤ Real.log (1 / (1 - t)) := by
  have h0 : 0 ≤ Real.log (1 / (1 - t)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  exact (toReal_dInf_mono hP hst ht).trans
    (ENNReal.toReal_le_of_le_ofReal h0 ((P000.kinf_properties hP).1 t ⟨hs.trans hst, ht⟩))

/-- `𝒦_inf(P, s) = 0` for `0 ≤ s ≤ m(P)`, `s < 1`, in `ℝ`. -/
lemma toReal_dInf_eq_zero (hP : P ∈ unitLaws) (hs : 0 ≤ s) (hs1 : s < 1) (h : s ≤ P[id]) :
    (dInf unitLaws P s).toReal = 0 := by
  rw [(P000.kinf_properties hP).2.2.1 s ⟨hs, hs1⟩ h, ENNReal.toReal_zero]

/-- `(s - m(P))² / 8 ≤ 𝒦_inf(P, s)` for `m(P) < s < 1`, in `ℝ`. -/
lemma sq_le_toReal_dInf (hP : P ∈ unitLaws) (hs : 0 ≤ s) (hs1 : s < 1) (h : P[id] < s) :
    (s - P[id]) ^ 2 / 8 ≤ (dInf unitLaws P s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal (BatchedBandits.dInf_unitLaws_ne_top hP hs1)).1
    ((P000.kinf_properties hP).2.2.2.2.1 s ⟨hs, hs1⟩ _ le_rfl h)

end KInf

/-! ### The constant as a supremum -/

section Sup

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ]
  {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {a : α} {c : σ → ℝ}

/-- `μ⋆ > 0` when an arm is suboptimal. -/
lemma bestMean_pos (hνν' : (ν, ν') ∈ unitSourceInstances α σ) (ha : (ν a)[id] < bestMean ν) :
    0 < bestMean ν :=
  (mean_mem_Icc hνν'.1 a).1.trans_lt ha

/-- The laws of the sources of `a` are laws on `[0, 1]`. -/
lemma source_mem_unitLaws (hνν' : (ν, ν') ∈ unitSourceInstances α σ) (a : α) (i : σ) :
    ν' (a, i) ∈ unitLaws :=
  have := hνν'.2.1.1
  ⟨inferInstance, hνν'.2.1.2 (a, i)⟩

variable [Fintype σ]

/-- `𝒦_a D_a(c)` is the supremum of `f_c`. -/
lemma mul_robustConstant_eq (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (ha : (ν a)[id] < bestMean ν) (c : σ → ℝ) :
    (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c =
      sSup ((fun s : σ → ℝ ↦ 1 - β a (fun i ↦ bestMean ν - s i) -
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal) '' Set.Icc 0 fun _ ↦ bestMean ν) := by
  rw [robustConstant, mul_inv_cancel_left₀ (toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha).ne']

/-- `f_c(s) ≤ 𝒦_a D_a(c)` for `s ∈ [0, μ⋆]^σ`. Only the sign of `β_a` on the box is used. -/
lemma le_mul_robustConstant (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (ha : (ν a)[id] < bestMean ν) (hβ : ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, 0 ≤ β a z) (hc : 0 ≤ c)
    {s : σ → ℝ} (hs : s ∈ Set.Icc 0 fun _ ↦ bestMean ν) :
    1 - β a (fun i ↦ bestMean ν - s i) - ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal ≤
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c := by
  rw [mul_robustConstant_eq hνν' ha]
  refine le_csSup ⟨1, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 := hβ _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le ht)
  have h2 : 0 ≤ ∑ i, c i * (dInf unitLaws (ν' (a, i)) (t i)).toReal :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
  dsimp only
  linarith

/-- `𝒦_a D_a(c) ≤ x` as soon as `x ≥ 0` bounds `f_c(s)` for the `s ∈ [0, μ⋆]^σ` with
`f_c(s) ≥ 0`. -/
lemma mul_robustConstant_le (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (ha : (ν a)[id] < bestMean ν) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ s ∈ Set.Icc (0 : σ → ℝ) fun _ ↦ bestMean ν,
      0 ≤ 1 - β a (fun i ↦ bestMean ν - s i) -
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal →
      1 - β a (fun i ↦ bestMean ν - s i) -
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal ≤ x) :
    (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ≤ x := by
  rw [mul_robustConstant_eq hνν' ha]
  refine csSup_le ⟨_, 0, ⟨le_rfl, fun _ ↦ (bestMean_pos hνν' ha).le⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (le_total 0 _).elim (h s hs) fun h0 ↦ h0.trans hx

/-- `𝒦_a D_a(c) ≥ 0`: the choice `s = 0` [INC-P021, after def:constant]. -/
lemma mul_robustConstant_nonneg (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (ha : (ν a)[id] < bestMean ν) (hβ : IsRobustnessProfile β) (hc : 0 ≤ c) :
    0 ≤ (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c := by
  have h0 : (0 : σ → ℝ) ∈ Set.Icc 0 fun _ : σ ↦ bestMean ν :=
    ⟨le_rfl, fun _ ↦ (bestMean_pos hνν' ha).le⟩
  refine le_trans ?_ (le_mul_robustConstant hνν' ha (fun z hz ↦ (hβ.mem_Icc a z hz).1) hc h0)
  have h1 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le h0)).2
  simp only [Pi.zero_apply, dInf_unitLaws_zero (source_mem_unitLaws hνν' a _), ENNReal.toReal_zero,
    mul_zero, Finset.sum_const_zero, sub_zero] at h1 ⊢
  linarith

/-- The constant is nonincreasing in the sizes [INC-P021, Lemma `lem:constant`(a)]. -/
lemma mul_robustConstant_anti (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (ha : (ν a)[id] < bestMean ν) (hβ : IsRobustnessProfile β) {c' : σ → ℝ} (hc : 0 ≤ c)
    (hcc' : c ≤ c') :
    (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c' ≤
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c := by
  refine mul_robustConstant_le hνν' ha (mul_robustConstant_nonneg hνν' ha hβ hc) fun s hs _ ↦ ?_
  refine le_trans ?_ (le_mul_robustConstant hνν' ha (fun z hz ↦ (hβ.mem_Icc a z hz).1) hc hs)
  exact sub_le_sub_left (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hcc' i) ENNReal.toReal_nonneg) _

end Sup

/-! ### A profile without jump -/

/-- [INC-P021, eq:move, the profile] Let `f` have no jump at `x_i` in the coordinate `i`, for
`i ∈ J`. For every `ζ > 0` there is `h > 0` such that, if the coordinates `i ∈ I ⊆ J` of a point `z`
of the box are at least `x_i - h`, then raising them to `max(z_i, x_i)` raises `f` by at most
`ζ`. -/
lemma profile_raise_le {σ : Type*} [DecidableEq σ] {f : (σ → ℝ) → ℝ} {J : Finset σ} {x : σ → ℝ}
    (hx : ∀ i, x i ≤ 1) (hJ : ∀ i ∈ J, NoJumpAt f i (x i)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ h : ℝ, 0 < h ∧ ∀ I ⊆ J, ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, (∀ i ∈ I, x i - h ≤ z i) →
      f (fun i ↦ if i ∈ I then max (z i) (x i) else z i) ≤ f z + ζ := by
  have hn : (0 : ℝ) < J.card + 1 := by positivity
  set e := ζ / (J.card + 1) with he
  have he0 : 0 < e := div_pos hζ hn
  have hev : ∀ i ∈ J, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ Set.Icc (0 : σ → ℝ) 1,
      ∀ z' ∈ Set.Icc (0 : σ → ℝ) 1, (∀ j, j ≠ i → z' j = z j) → z i = x i → |z' i - z i| ≤ h →
        |f z - f z'| ≤ e := fun i hi ↦ by
    obtain ⟨h, hh, H⟩ := hJ i hi e he0
    filter_upwards [Ioc_mem_nhdsGT hh] with h' hh' z hz z' hz' h1 h2 h3
    exact H z hz z' hz' h1 h2 (h3.trans hh'.2)
  obtain ⟨h, H, hh⟩ := (((eventually_all_finset J).2 hev).and self_mem_nhdsWithin).exists
  refine ⟨h, hh, fun I hI z hz hzI ↦ ?_⟩
  have hbox : ∀ I : Finset σ, (fun i ↦ if i ∈ I then max (z i) (x i) else z i) ∈
      Set.Icc (0 : σ → ℝ) 1 := fun I ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> dsimp only <;> split_ifs
    · exact (hz.1 i).trans (le_max_left _ _)
    · exact hz.1 i
    · exact max_le (hz.2 i) (hx i)
    · exact hz.2 i
  have key : f (fun i ↦ if i ∈ I then max (z i) (x i) else z i) ≤ f z + I.card * e := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      have ih := ih ((Finset.subset_insert i I).trans hI)
        fun j hj ↦ hzI j (Finset.mem_insert_of_mem hj)
      have hstep : f (fun j ↦ if j ∈ insert i I then max (z j) (x j) else z j) ≤
          f (fun j ↦ if j ∈ I then max (z j) (x j) else z j) + e := by
        rcases le_total (x i) (z i) with hxz | hxz
        · have : (fun j ↦ if j ∈ insert i I then max (z j) (x j) else z j) =
              fun j ↦ if j ∈ I then max (z j) (x j) else z j := by
            funext j
            rcases eq_or_ne j i with rfl | hj
            · simp [hi, hxz]
            · simp [hj]
          rw [this]
          linarith
        · have h1 := H i (hI (Finset.mem_insert_self i I)) _ (hbox (insert i I)) _ (hbox I)
            (fun j hj ↦ by simp [hj]) (by simp [hxz]) (by
              have := hzI i (Finset.mem_insert_self i I)
              simp only [hi, ite_false, Finset.mem_insert_self, ite_true, max_eq_right hxz]
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith)
          linarith [(abs_le.1 h1).2]
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      linarith
  have hcard : (I.card : ℝ) * e ≤ ζ := by
    have h1 : (I.card : ℝ) ≤ J.card + 1 := by
      have := Finset.card_le_card hI
      exact_mod_cast this.trans (Nat.le_succ _)
    calc (I.card : ℝ) * e ≤ (J.card + 1) * e := mul_le_mul_of_nonneg_right h1 he0.le
      _ = ζ := by rw [he]; field_simp
  linarith

section Move

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype σ] [DecidableEq σ]
  {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {a : α}

/-- [INC-P021, eq:move] **Large sources are free.** Let `β_a` have no jump at `(μ⋆ - μ'_{a,i})_+`
for `i ∈ J`. For every `ζ > 0` there is `B₀ > 0` such that, for `B ≥ B₀`, `c ≥ 0` and
`s ∈ [0, μ⋆]^σ` with `f_c(s) ≥ 0`, replacing `s_i` by `min(s_i, μ'_{a,i})` for the `i ∈ J` with
`c_i ≥ B` raises `β_a(μ⋆ - s)` by at most `ζ`. -/
lemma exists_profile_free_le (hνν' : (ν, ν') ∈ unitSourceInstances α σ)
    (hβ : IsRobustnessProfile β) {J : Finset σ}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B, B₀ ≤ B → ∀ c : σ → ℝ, 0 ≤ c →
      ∀ s ∈ Set.Icc (0 : σ → ℝ) fun _ ↦ bestMean ν,
      0 ≤ 1 - β a (fun i ↦ bestMean ν - s i) -
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal →
      β a (fun i ↦ bestMean ν - if i ∈ J ∧ B ≤ c i then min (s i) (ν' (a, i))[id] else s i) ≤
        β a (fun i ↦ bestMean ν - s i) + ζ := by
  have hm := fun i ↦ mean_mem_Icc hνν'.2.1 (a, i)
  have hμ1 := hνν'.2.2
  obtain ⟨h, hh, H⟩ := profile_raise_le (f := β a) (J := J)
    (x := fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0)
    (fun i ↦ max_le (by linarith [(hm i).1]) zero_le_one) hJ hζ
  refine ⟨8 / h ^ 2, by positivity, fun B hB c hc s hs hf ↦ ?_⟩
  have hz := sub_mem_Icc_of_mem_Icc hμ1.le hs
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine le_trans (le_of_eq ?_) (H (J.filter fun i ↦ B ≤ c i) (Finset.filter_subset _ _) _ hz
    fun i hi ↦ ?_)
  · congr 1
    funext i
    simp only [Finset.mem_filter]
    split_ifs
    · rw [max_comm _ (0 : ℝ), ← max_assoc, max_eq_left (sub_nonneg.2 (hs.2 i)), max_sub_sub_left]
    · rfl
  · have hci := (Finset.mem_filter.1 hi).2
    have hsi0 : 0 ≤ s i := hs.1 i
    have hsi1 : s i ≤ bestMean ν := hs.2 i
    rcases le_or_gt (s i) (ν' (a, i))[id] with hle | hgt
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)
    · have h1 := sq_le_toReal_dInf (source_mem_unitLaws hνν' a i) hsi0 (hsi1.trans_lt hμ1) hgt
      have h2 : c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal ≤ 1 := by
        refine (Finset.single_le_sum (f := fun i ↦ c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal)
          (fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans ?_
        linarith [(hβ.mem_Icc a _ hz).1]
      have h3 : B * ((s i - (ν' (a, i))[id]) ^ 2 / 8) ≤ 1 :=
        (mul_le_mul hci h1 (by positivity) (hc i)).trans h2
      have h4 : 8 ≤ B * h ^ 2 := (div_le_iff₀ (by positivity)).1 hB
      have h5 : s i - (ν' (a, i))[id] ≤ h := by
        refine le_of_sq_le_sq ?_ hh.le
        refine le_of_mul_le_mul_left ?_ hB0
        linarith
      rw [sub_le_iff_le_add]
      exact max_le (by linarith) (by linarith)

end Move

/-! ### Lemma `lem:constant` -/

/-- [INC-P021, Lemma `lem:constant`(a)] `𝒦_a D_a` has values in `[0, 1]`, is nonincreasing in each
coordinate, and is Lipschitz with the constant `log(1/(1 - μ⋆))` for the `ℓ¹` distance. -/
@[nolint unusedArguments]
theorem constant_lipschitz {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν) :
    (∀ c, 0 ≤ c → (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ∈
      Set.Icc (0 : ℝ) 1) ∧
    AntitoneOn (robustConstant β ν ν' a) (Set.Ici 0) ∧
    ∀ c c', 0 ≤ c → 0 ≤ c' → (dInf unitLaws (ν a) (bestMean ν)).toReal *
      |robustConstant β ν ν' a c - robustConstant β ν ν' a c'| ≤
        Real.log (1 / (1 - bestMean ν)) * ∑ i, |c i - c' i| := by
  have hβ0 : ∀ z ∈ Set.Icc (0 : Fin M → ℝ) 1, 0 ≤ β a z := fun z hz ↦ (hβ.mem_Icc a z hz).1
  have hKa : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal :=
    toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  refine ⟨fun c hc ↦ ⟨mul_robustConstant_nonneg hνν' ha hβ hc, mul_robustConstant_le hνν' ha
    zero_le_one fun s hs _ ↦ ?_⟩, fun c hc c' _ hcc' ↦
      le_of_mul_le_mul_left (mul_robustConstant_anti hνν' ha hβ hc hcc') hKa, ?_⟩
  · have h1 := hβ0 _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs)
    have h2 : 0 ≤ ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
    linarith
  -- one side of the Lipschitz bound
  have key : ∀ c c' : Fin M → ℝ, 0 ≤ c → 0 ≤ c' →
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ≤
        (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c' +
          Real.log (1 / (1 - bestMean ν)) * ∑ i, |c i - c' i| := fun c c' hc hc' ↦ by
    have hL : 0 ≤ Real.log (1 / (1 - bestMean ν)) := ENNReal.toReal_nonneg.trans
      (toReal_dInf_le_log (source_mem_unitLaws hνν' a ⟨0, hM⟩) le_rfl (bestMean_pos hνν' ha).le
        hνν'.2.2)
    refine mul_robustConstant_le hνν' ha (add_nonneg (mul_robustConstant_nonneg hνν' ha hβ hc')
      (mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) fun s hs _ ↦ ?_
    have h1 := le_mul_robustConstant hνν' ha hβ0 hc' hs
    have h2 : ∑ i, c' i * (dInf unitLaws (ν' (a, i)) (s i)).toReal ≤
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal +
          Real.log (1 / (1 - bestMean ν)) * ∑ i, |c i - c' i| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h3 := toReal_dInf_le_log (source_mem_unitLaws hνν' a i) (hs.1 i) (hs.2 i) hνν'.2.2
      have h4 : (c' i - c i) * (dInf unitLaws (ν' (a, i)) (s i)).toReal ≤
          |c i - c' i| * Real.log (1 / (1 - bestMean ν)) :=
        mul_le_mul (by rw [abs_sub_comm]; exact le_abs_self _) h3 ENNReal.toReal_nonneg
          (abs_nonneg _)
      linarith
    linarith
  intro c c' hc hc'
  refine (congrArg (· * _) (abs_of_pos hKa)).symm.trans_le ?_
  rw [← abs_mul, mul_sub, abs_le]
  have h1 := key c c' hc hc'
  have h2 := key c' c hc' hc
  simp only [abs_sub_comm (c' _)] at h2
  exact ⟨by linarith, by linarith⟩

/-- [INC-P021, Lemma `lem:constant`(b)] For the sources where the profile has no jump, the sizes
beyond a large `B` change the constant by at most `ζ`, uniformly in `c`. -/
@[nolint unusedArguments]
theorem constant_truncated {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) {M : ℕ} (_hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B, B₀ ≤ B → ∀ c, 0 ≤ c →
      robustConstant β ν ν' a c ≤
        robustConstant β ν ν' a (fun i ↦ if i ∈ J then min (c i) B else c i) ∧
      robustConstant β ν ν' a (fun i ↦ if i ∈ J then min (c i) B else c i) ≤
        robustConstant β ν ν' a c + ζ := by
  have hKa : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal :=
    toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  obtain ⟨B₀, hB₀, H⟩ := exists_profile_free_le hνν' hβ hJ (mul_pos hKa hζ)
  refine ⟨B₀, hB₀, fun B hB c hc ↦ ?_⟩
  have hB0 : 0 ≤ B := hB₀.le.trans hB
  have hc' : (0 : Fin M → ℝ) ≤ fun i ↦ if i ∈ J then min (c i) B else c i := fun i ↦ by
    dsimp only
    split_ifs
    exacts [le_min (hc i) hB0, hc i]
  refine ⟨le_of_mul_le_mul_left (mul_robustConstant_anti hνν' ha hβ hc' fun i ↦ ?_) hKa,
    le_of_mul_le_mul_left ?_ hKa⟩
  · dsimp only
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  rw [mul_add]
  refine mul_robustConstant_le hνν' ha (add_nonneg (mul_robustConstant_nonneg hνν' ha hβ hc)
    (mul_pos hKa hζ).le) fun s hs hf ↦ ?_
  have h1 := H B hB _ hc' s hs hf
  have hm := fun i ↦ mean_mem_Icc hνν'.2.1 (a, i)
  have hs' : ∀ i (p : Prop) [Decidable p], (if p then min (s i) (ν' (a, i))[id] else s i) ∈
      Set.Icc 0 (bestMean ν) := fun i p _ ↦ by
    split_ifs
    exacts [⟨le_min (hs.1 i) (hm i).1, (min_le_left _ _).trans (hs.2 i)⟩, ⟨hs.1 i, hs.2 i⟩]
  have h2 := le_mul_robustConstant hνν' ha (fun z hz ↦ (hβ.mem_Icc a z hz).1) hc
    (s := fun i ↦ if i ∈ J ∧ B ≤ (if i ∈ J then min (c i) B else c i) then
      min (s i) (ν' (a, i))[id] else s i)
    ⟨fun i ↦ (hs' i _).1, fun i ↦ (hs' i _).2⟩
  have h3 : ∑ i, c i * (dInf unitLaws (ν' (a, i)) (if i ∈ J ∧ B ≤
      (if i ∈ J then min (c i) B else c i) then min (s i) (ν' (a, i))[id] else s i)).toReal ≤
        ∑ i, (if i ∈ J then min (c i) B else c i) *
          (dInf unitLaws (ν' (a, i)) (s i)).toReal := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · simp only [hi, true_and, ite_true, le_min_iff, le_refl, and_true]
      split_ifs with hBc
      · rw [toReal_dInf_eq_zero (source_mem_unitLaws hνν' a i) (le_min (hs.1 i) (hm i).1)
          (((min_le_left _ _).trans (hs.2 i)).trans_lt hνν'.2.2) (min_le_right _ _), mul_zero]
        exact mul_nonneg (le_min (hc i) hB0) ENNReal.toReal_nonneg
      · rw [min_eq_left (not_le.1 hBc).le]
    · simp only [hi, false_and, ite_false, le_refl]
  linarith

/-- [INC-P021, Lemma `lem:constant`(c)] When all the sizes are large and the profile has no jump at
the drifts that the sources reveal, `D_a(c)` tends to `(1 - β_a(δ̄_a))/𝒦_a`. -/
@[nolint unusedArguments]
theorem constant_large_sources {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {M : ℕ} (_hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α}
    (ha : (ν a)[id] < bestMean ν)
    (hJ : ∀ i, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) :
    Tendsto (robustConstant β ν ν' a) atTop
      (𝓝 ((1 - β a (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0)) /
        (dInf unitLaws (ν a) (bestMean ν)).toReal)) := by
  have hKa : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal :=
    toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  have hμ0 := (bestMean_pos hνν' ha).le
  have hm := fun i ↦ mean_mem_Icc hνν'.2.1 (a, i)
  have hxb : (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0) ∈ Set.Icc (0 : Fin M → ℝ) 1 :=
    ⟨fun i ↦ le_max_right _ _, fun i ↦ max_le (by
      simp only [Pi.one_apply]; linarith [(hm i).1, hνν'.2.2]) zero_le_one⟩
  suffices h : Tendsto (fun c ↦ (dInf unitLaws (ν a) (bestMean ν)).toReal *
      robustConstant β ν ν' a c) atTop
      (𝓝 (1 - β a (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0))) by
    refine (h.div_const _).congr fun c ↦ ?_
    rw [mul_div_cancel_left₀ _ hKa.ne']
  refine Metric.tendsto_nhds.2 fun ζ hζ ↦ ?_
  obtain ⟨B₀, hB₀, H⟩ := exists_profile_free_le (J := Finset.univ) hνν' hβ (fun i _ ↦ hJ i)
    (half_pos hζ)
  filter_upwards [eventually_ge_atTop (fun _ ↦ B₀)] with c hcB
  have hc : 0 ≤ c := le_trans (fun _ ↦ hB₀.le) hcB
  have h1 := (hβ.mem_Icc a _ hxb).2
  -- the lower bound: the point `min(μ'_{a,i}, μ⋆)`
  have hlow := le_mul_robustConstant hνν' ha (fun z hz ↦ (hβ.mem_Icc a z hz).1) hc
    (s := fun i ↦ min (bestMean ν) (ν' (a, i))[id])
    ⟨fun i ↦ le_min hμ0 (hm i).1, fun i ↦ min_le_left _ _⟩
  have hfree : ∀ i, (dInf unitLaws (ν' (a, i)) (min (bestMean ν) (ν' (a, i))[id])).toReal = 0 :=
    fun i ↦ toReal_dInf_eq_zero (source_mem_unitLaws hνν' a i) (le_min hμ0 (hm i).1)
      ((min_le_left _ _).trans_lt hνν'.2.2) (min_le_right _ _)
  have hpt : ∀ i, bestMean ν - min (bestMean ν) (ν' (a, i))[id] =
      max (bestMean ν - (ν' (a, i))[id]) 0 := fun i ↦ by
    rw [← max_sub_sub_left, sub_self, max_comm]
  simp only [hfree, mul_zero, Finset.sum_const_zero, sub_zero, hpt] at hlow
  -- the upper bound
  have hup : (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ≤
      1 - β a (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0) + ζ / 2 := by
    refine mul_robustConstant_le hνν' ha (by linarith) fun s hs hf ↦ ?_
    have h2 := H B₀ le_rfl c hc s hs hf
    have h3 : 0 ≤ ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ENNReal.toReal_nonneg
    have h4 : β a (fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0) ≤ β a (fun i ↦ bestMean ν -
        if i ∈ Finset.univ ∧ B₀ ≤ c i then min (s i) (ν' (a, i))[id] else s i) := by
      have hc' : ∀ i, B₀ ≤ c i := hcB
      simp only [Finset.mem_univ, hc', and_self, ite_true]
      refine hβ.monotoneOn a hxb (sub_mem_Icc_of_mem_Icc hνν'.2.2.le
        ⟨fun i ↦ le_min (hs.1 i) (hm i).1, fun i ↦ (min_le_left _ _).trans (hs.2 i)⟩) fun i ↦ ?_
      exact max_le (sub_le_sub_left (min_le_right _ _) _)
        (sub_nonneg.2 ((min_le_left _ _).trans (hs.2 i)))
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- [INC-P021, Lemma `lem:constant`(d)] For small `ε` and `η`, the perturbed constant `Φ_{ε,η}(c)`
exceeds `𝒦_a D_a(c)` by at most `ζ`, uniformly in the `c` whose coordinates are bounded for the
sources where the profile may jump. -/
@[nolint unusedArguments]
theorem constant_perturbed {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ B : ℝ} (hζ : 0 < ζ)
    (_hB : 0 < B) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ ε₀ < bestMean ν / 2 ∧ 0 < η₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ η ∈ Set.Ioc 0 η₀, ∀ c, 0 ≤ c → (∀ i ∉ J, c i ≤ B) →
        perturbedRobustConstant β ν ν' a ε η c ≤
          (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c + ζ := by
  have hKa : 0 < (dInf unitLaws (ν a) (bestMean ν)).toReal :=
    toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  have hμ0 := bestMean_pos hνν' ha
  have hμ1 : 0 < 1 - bestMean ν := sub_pos.2 hνν'.2.2
  obtain ⟨B₀, hB₀, H⟩ := constant_truncated hK hM hβ hνν' ha hJ
    (show 0 < ζ / (2 * (dInf unitLaws (ν a) (bestMean ν)).toReal) by positivity)
  set B₁ := max B₀ B with hB₁
  have hB₁0 : 0 < B₁ := lt_max_of_lt_left hB₀
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  -- `M B₁ η ≤ ζ/4` and `M B₁ 2ε/(1 - μ⋆) ≤ ζ/4`
  refine ⟨min (bestMean ν / 4) (ζ * (1 - bestMean ν) / (8 * (M * B₁))), ζ / (4 * (M * B₁)),
    by positivity, (min_le_left _ _).trans_lt (by linarith), by positivity,
    fun ε hε η hη c hc hcB ↦ ?_⟩
  have hε1 : ε ≤ bestMean ν / 4 := hε.2.trans (min_le_left _ _)
  have hε2 : M * B₁ * (2 * ε / (1 - bestMean ν)) ≤ ζ / 4 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hε.2.trans (min_le_right _ _))
    rw [← mul_div_assoc, div_le_iff₀ hμ1]
    linarith
  have hη2 : M * B₁ * η ≤ ζ / 4 := by
    have h1 := (le_div_iff₀ (by positivity)).1 hη.2
    linarith
  obtain ⟨-, h2⟩ := H B₁ (le_max_left _ _) c hc
  set cB : Fin M → ℝ := fun i ↦ if i ∈ J then min (c i) B₁ else c i with hcB'
  have hcB0 : 0 ≤ cB := fun i ↦ by
    simp only [hcB']
    split_ifs
    exacts [le_min (hc i) hB₁0.le, hc i]
  have hcB1 : ∀ i, cB i ≤ B₁ := fun i ↦ by
    simp only [hcB']
    split_ifs with hi
    exacts [min_le_right _ _, (hcB i hi).trans (le_max_right _ _)]
  have hcBc : ∀ i, cB i ≤ c i := fun i ↦ by
    simp only [hcB']
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  have h3 : (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a cB ≤
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c + ζ / 2 := by
    refine (mul_le_mul_of_nonneg_left h2 hKa.le).trans_eq ?_
    rw [mul_add]
    congr 1
    field_simp
  refine csSup_le ⟨_, 0, ⟨le_rfl, fun _ ↦ sub_nonneg.2 (by linarith)⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hs2 : ∀ i, s i + 2 * ε ≤ bestMean ν := fun i ↦ by
    have : s i ≤ bestMean ν - 2 * ε := hs.2 i
    linarith
  have h4 := le_mul_robustConstant hνν' ha (fun z hz ↦ (hβ.mem_Icc a z hz).1) hcB0
    (s := fun i ↦ s i + 2 * ε)
    ⟨fun i ↦ add_nonneg (hs.1 i) (by linarith [hε.1]), hs2⟩
  have h5 : ∑ i, cB i * (dInf unitLaws (ν' (a, i)) (s i + 2 * ε)).toReal ≤
      ∑ i, c i * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 + ζ / 2 := by
    have h6 : ∀ i, cB i * (dInf unitLaws (ν' (a, i)) (s i + 2 * ε)).toReal ≤
        c i * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 +
          B₁ * (η + 2 * ε / (1 - bestMean ν)) := fun i ↦ by
      have h7 := BatchedBandits.dInf_unitLaws_sub_le_of_le (source_mem_unitLaws hνν' a i)
        (μ := s i + 2 * ε) (ε := 2 * ε) (by linarith [hε.1]) ((hs2 i).trans_lt hνν'.2.2)
      rw [add_sub_cancel_right] at h7
      have h8 : 2 * ε / (1 - (s i + 2 * ε)) ≤ 2 * ε / (1 - bestMean ν) :=
        div_le_div_of_nonneg_left (by linarith [hε.1]) hμ1 (by linarith [hs2 i])
      have h9 := le_max_left ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0
      have h10 : 0 ≤ η + 2 * ε / (1 - bestMean ν) :=
        add_nonneg hη.1.le (div_nonneg (by linarith [hε.1]) hμ1.le)
      calc cB i * (dInf unitLaws (ν' (a, i)) (s i + 2 * ε)).toReal
          ≤ cB i * (max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 +
              (η + 2 * ε / (1 - bestMean ν))) :=
            mul_le_mul_of_nonneg_left (by linarith) (hcB0 i)
        _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (mul_le_mul_of_nonneg_right (hcBc i) (le_max_right _ _))
              (mul_le_mul_of_nonneg_right (hcB1 i) h10)
    refine (Finset.sum_le_sum fun i _ ↦ h6 i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have h11 : (fun i ↦ bestMean ν - (s i + 2 * ε)) = fun i ↦ bestMean ν - 2 * ε - s i := by
    funext i
    ring
  rw [h11] at h4
  dsimp only
  linarith

end Incognita.P021
