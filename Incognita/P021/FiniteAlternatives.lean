/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.SeveralSourcesAlternative
public import Incognita.P021.Constant

/-! # P021, lem:finite: a finite family of alternatives

[INC-P021, Lemma `lem:finite`]: finitely many alternatives give the constant `D_a(c)` up to `ζ`, for
all the sizes `c` that are bounded at the sources where the profile may jump.

The inequality of the paper, `(1 - β_a(δ̃_a) - ∑_i c_i κ'_i)/κ ≥ D_a(c) - ζ`, is written without the
division: `κ D_a(c) + ∑_i c_i κ'_i ≤ 1 - β_a(δ̃_a) + ζ`. The finite net of Step 5 is replaced by the
compactness of `[0, B₁]^M`: the alternative built at `c°` serves every `c` near `c°`, and the
sources `i` with `c°_i = B₁`, whose laws it keeps, may have any size. So the sets `I` of the paper
need not be treated one by one.

## Main statements

* `profile_lower_le`: the mirror image of `profile_raise_le`.
* `exists_alternative_at` (Steps 1 to 4): one alternative for one vector of sizes.
* `exists_finite_alternatives`: lem:finite.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
open Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

/-- [INC-P021, proof of Lemma `lem:finite`, Step 3] Let `f` have no jump at `x_i` in the coordinate
`i`, for `i ∈ J`. For every `ζ > 0` there is `h > 0` such that, if the coordinates `i ∈ I ⊆ J` of a
point `z` of the box are at most `x_i + h`, then lowering them to `min(z_i, x_i)` lowers `f` by at
most `ζ`. This is `profile_raise_le` for the function `z ↦ 1 - f(1 - z)`. -/
lemma profile_lower_le {σ : Type*} [DecidableEq σ] {f : (σ → ℝ) → ℝ} {J : Finset σ} {x : σ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hJ : ∀ i ∈ J, NoJumpAt f i (x i)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ h : ℝ, 0 < h ∧ ∀ I ⊆ J, ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, (∀ i ∈ I, z i ≤ x i + h) →
      f z ≤ f (fun i ↦ if i ∈ I then min (z i) (x i) else z i) + ζ := by
  have hbox : ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, (fun i ↦ 1 - z i) ∈ Set.Icc (0 : σ → ℝ) 1 :=
    fun z hz ↦ ⟨fun i ↦ sub_nonneg.2 (hz.2 i), fun i ↦ sub_le_self _ (hz.1 i)⟩
  obtain ⟨h, hh, H⟩ := profile_raise_le (f := fun z ↦ 1 - f fun i ↦ 1 - z i) (J := J)
    (x := fun i ↦ 1 - x i) (fun i ↦ sub_le_self _ (hx i)) (fun i hi ε hε ↦ by
      obtain ⟨h, hh, H⟩ := hJ i hi ε hε
      refine ⟨h, hh, fun z hz z' hz' h1 h2 h3 ↦ ?_⟩
      have h4 := H _ (hbox z hz) _ (hbox z' hz') (fun j hj ↦ by rw [h1 j hj])
        (by rw [h2, sub_sub_cancel]) (by rwa [sub_sub_sub_cancel_left, abs_sub_comm])
      rwa [sub_sub_sub_cancel_left, abs_sub_comm]) hζ
  refine ⟨h, hh, fun I hI z hz hzI ↦ ?_⟩
  have h1 := H I hI _ (hbox z hz) fun i hi ↦ by linarith [hzI i hi]
  have h2 : (fun i ↦ 1 - if i ∈ I then max (1 - z i) (1 - x i) else 1 - z i) =
      fun i ↦ if i ∈ I then min (z i) (x i) else z i := by
    funext i
    split_ifs
    · rw [max_sub_sub_left, sub_sub_cancel]
    · rw [sub_sub_cancel]
  simp only [h2, sub_sub_cancel] at h1
  linarith

section Alternatives

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
  {β : α → (Fin M → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} {a : α}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Some explanation `s` of value `f_c(s) ≥ 0` is optimal up to `θ` [INC-P021, proof of Lemma
`lem:finite`, Step 1]. -/
lemma exists_near_optimal (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    (ha : (ν a)[id] < bestMean ν) (hβ : IsRobustnessProfile β) (c : Fin M → ℝ) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ s ∈ Set.Icc (0 : Fin M → ℝ) fun _ ↦ bestMean ν,
      0 ≤ 1 - β a (fun i ↦ bestMean ν - s i) -
        ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal ∧
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ≤
        1 - β a (fun i ↦ bestMean ν - s i) -
          ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal + θ := by
  by_contra! H
  have h0 : (0 : Fin M → ℝ) ∈ Set.Icc 0 fun _ : Fin M ↦ bestMean ν :=
    ⟨le_rfl, fun _ ↦ (bestMean_pos hνν' ha).le⟩
  have h1 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc hνν'.2.2.le h0)).2
  have h2 : 0 ≤ 1 - β a (fun i ↦ bestMean ν - (0 : Fin M → ℝ) i) -
      ∑ i, c i * (dInf unitLaws (ν' (a, i)) ((0 : Fin M → ℝ) i)).toReal := by
    simp only [Pi.zero_apply, dInf_unitLaws_zero (source_mem_unitLaws hνν' a _),
      ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero, sub_zero] at h1 ⊢
    linarith
  have h3 := H 0 h0 h2
  have h4 := mul_robustConstant_le (β := β) (c := c) hνν' ha
    (x := (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c - θ)
    (by linarith) fun s hs hf ↦ by linarith [H s hs hf]
  linarith

omit [Fintype α] in
/-- [INC-P021, proof of Lemma `lem:finite`, Steps 1 to 4] **One alternative for one vector of
sizes.** For `ζ, B > 0` there is `B₁ ≥ B` such that, for every `c ∈ [0, B₁]^M`, some alternative
`(ν̃, ν̃')`, which changes the laws of `a` only and makes `a` the best arm, keeps the laws of the
sources `i ∈ J` with `c_i = B₁`, and satisfies `κ D_a(c) + ∑_i c_i κ'_i ≤ 1 - β_a(δ̃_a) + ζ`. -/
lemma exists_alternative_at [Finite α] (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    (ha : (ν a)[id] < bestMean ν) (hβ : IsRobustnessProfile β) {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ : ℝ} (hζ : 0 < ζ)
    (B : ℝ) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ B ≤ B₁ ∧ ∀ c ∈ Set.Icc (0 : Fin M → ℝ) fun _ ↦ B₁,
      ∃ (νt : Kernel α ℝ) (νt' : Kernel (α × Fin M) ℝ), (νt, νt') ∈ unitSourceInstances α (Fin M) ∧
        (∀ k, k ≠ a → νt k = ν k) ∧ (∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i)) ∧
        bestMean ν < (νt a)[id] ∧ klDiv (ν a) (νt a) ≠ ∞ ∧
        (∀ i, klDiv (ν' (a, i)) (νt' (a, i)) ≠ ∞) ∧
        (∀ i ∈ J, c i = B₁ → νt' (a, i) = ν' (a, i)) ∧
        (klDiv (ν a) (νt a)).toReal * robustConstant β ν ν' a c +
          ∑ i, c i * (klDiv (ν' (a, i)) (νt' (a, i))).toReal ≤
            1 - β a (meanDrift νt νt' a) + ζ := by
  classical
  have hm := fun i ↦ mean_mem_Icc hνν'.2.1 (a, i)
  have hμ0 := bestMean_pos hνν' ha
  have hμ1 : 0 < 1 - bestMean ν := sub_pos.2 hνν'.2.2
  have hPa := Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hνν'.1 a
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ, Ka = (dInf unitLaws (ν a) (bestMean ν)).toReal := ⟨_, rfl⟩
  have hKa0 : 0 < Ka := hKa ▸ toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  obtain ⟨h, hh, Hlow⟩ := profile_lower_le (x := fun i ↦ max (bestMean ν - (ν' (a, i))[id]) 0)
    (fun i ↦ le_max_right _ _) hJ (show 0 < ζ / 4 by positivity)
  obtain ⟨B₀, hB₀, Hfree⟩ := exists_profile_free_le hνν' hβ hJ (show 0 < ζ / 4 by positivity)
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = max B₀ B := ⟨_, rfl⟩
  have hB₁0 : 0 < B₁ := hB₁ ▸ lt_max_of_lt_left hB₀
  refine ⟨B₁, hB₁0, hB₁ ▸ le_max_right _ _, fun c hc ↦ ?_⟩
  -- the small parameter `θ`
  obtain ⟨θ, hθ0, hθh, hθμ, hθζ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ h ∧ θ ≤ (1 - bestMean ν) / 2 ∧
      θ + M * (B₁ * (θ + 2 * θ / (1 - bestMean ν))) + θ / Ka ≤ ζ / 2 := by
    have hcont : Tendsto (fun θ : ℝ ↦ θ + M * (B₁ * (θ + 2 * θ / (1 - bestMean ν))) + θ / Ka)
        (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun θ : ℝ ↦
          θ + M * (B₁ * (θ + 2 * θ / (1 - bestMean ν))) + θ / Ka := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioc 0 h := Ioc_mem_nhdsGT hh
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioc 0 ((1 - bestMean ν) / 2) :=
      Ioc_mem_nhdsGT (half_pos hμ1)
    obtain ⟨θ, h3, h4, h5⟩ := ((hcont.eventually_le_const (half_pos hζ)).and (h1.and h2)).exists
    exact ⟨θ, h4.1, h4.2, h5.2, h3⟩
  -- Step 1: a near-optimal explanation, and the laws of the alternative
  obtain ⟨s, hs, hfs, hopt⟩ := exists_near_optimal hνν' ha hβ c hθ0
  have hfree := Hfree B₁ (hB₁ ▸ le_max_left _ _) c hc.1 s hs hfs
  obtain ⟨Q, hQ, hQμ, hQθ, hQKL⟩ := P008.window_alternative hPa ha.le hνν'.2.2 hθ0 hθ0
  have hlev : ∀ i, s i + θ < 1 := fun i ↦ by
    have : s i ≤ bestMean ν := hs.2 i
    linarith
  have hsrc : ∀ i, ∃ Q' ∈ unitLaws, (i ∈ J → c i = B₁ → Q' = ν' (a, i)) ∧
      (¬ (i ∈ J ∧ B₁ ≤ c i) → s i + θ < Q'[id]) ∧
      klDiv (ν' (a, i)) Q' ≤ dInf unitLaws (ν' (a, i)) (s i + θ) + ENNReal.ofReal θ := fun i ↦ by
    have hPi := source_mem_unitLaws hνν' a i
    have := hPi.1
    by_cases hi : (i ∈ J ∧ B₁ ≤ c i) ∨ s i + θ < (ν' (a, i))[id]
    · exact ⟨_, hPi, fun _ _ ↦ rfl, fun h ↦ hi.resolve_left h, by rw [klDiv_self]; exact zero_le⟩
    · push Not at hi
      obtain ⟨Q', hQ', h1, -, h2⟩ := P008.window_alternative hPi hi.2 (hlev i) one_pos hθ0
      exact ⟨Q', hQ', fun hiJ hci ↦ absurd hci.ge (hi.1 hiJ).not_ge, fun _ ↦ h1, h2⟩
  choose Q' hQ' hQ'eq hQ'mean hQ'KL using hsrc
  obtain ⟨νt, hνt, hνta, hνtk⟩ := P008.exists_update hνν'.1 a hQ
  obtain ⟨νt', hνt', hνt'j⟩ := P016.exists_unitBandits_eq
    (f := fun j : α × Fin M ↦ if j.1 = a then Q' j.2 else ν' j)
    (fun j ↦ by
      split_ifs
      exacts [hQ' _, Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hνν'.2.1 j])
  have hνt'a : ∀ i, νt' (a, i) = Q' i := fun i ↦ (hνt'j _).trans (ite_eq_left rfl)
  have hνt'k : ∀ k, k ≠ a → ∀ i, νt' (k, i) = ν' (k, i) := fun k hk i ↦
    (hνt'j _).trans (ite_eq_right hk)
  have hne : Nonempty α := ⟨a⟩
  have hinst : (νt, νt') ∈ unitSourceInstances α (Fin M) := by
    refine ⟨hνt, hνt', (ciSup_le fun k ↦ ?_).trans_lt
      (show bestMean ν + θ < 1 by linarith)⟩
    by_cases hk : k = a
    · rw [hk, hνta]
      exact hQθ.le
    · rw [hνtk k hk]
      linarith [P008.integral_id_le_bestMean ν k]
  -- Step 2: its divergences
  have hreal : ∀ {P R : Measure ℝ} {μ : ℝ}, P ∈ unitLaws → μ < 1 →
      klDiv P R ≤ dInf unitLaws P μ + ENNReal.ofReal θ →
        klDiv P R ≠ ∞ ∧ (klDiv P R).toReal ≤ (dInf unitLaws P μ).toReal + θ :=
    fun {P R μ} hP hμ hle ↦ by
      have h1 := BatchedBandits.dInf_unitLaws_ne_top hP hμ
      have h2 := ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top (r := θ)⟩
      refine ⟨ne_top_of_le_ne_top h2 hle, (ENNReal.toReal_mono h2 hle).trans_eq ?_⟩
      rw [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hθ0.le]
  obtain ⟨hκtop, hκle⟩ := hreal hPa hνν'.2.2 hQKL
  have hκ' := fun i ↦ hreal (source_mem_unitLaws hνν' a i) (hlev i) (hQ'KL i)
  have hκ's : ∀ i, (klDiv (ν' (a, i)) (Q' i)).toReal ≤
      (dInf unitLaws (ν' (a, i)) (s i)).toReal + (θ + 2 * θ / (1 - bestMean ν)) := fun i ↦ by
    have h1 := BatchedBandits.dInf_unitLaws_sub_le_of_le (source_mem_unitLaws hνν' a i) hθ0 (hlev i)
    rw [add_sub_cancel_right] at h1
    have h2 : θ / (1 - (s i + θ)) ≤ 2 * θ / (1 - bestMean ν) := by
      have h3 : s i ≤ bestMean ν := hs.2 i
      rw [div_le_div_iff₀ (by linarith [hlev i]) hμ1]
      nlinarith
    linarith [(hκ' i).2]
  -- Step 3: its drift
  have hdrift : β a (meanDrift νt νt' a) ≤ β a (fun i ↦ bestMean ν - s i) + ζ / 2 := by
    have hbox := meanDrift_mem_Icc hνt hνt' a
    have hval : ∀ i, meanDrift νt νt' a i = max (Q[id] - (Q' i)[id]) 0 := fun i ↦ by
      rw [meanDrift, hνta, hνt'a]
    have h1 := Hlow (J.filter fun i ↦ B₁ ≤ c i) (Finset.filter_subset _ _) _ hbox fun i hi ↦ by
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      rw [hval, hQ'eq i hi1 (le_antisymm (hc.2 i) hi2)]
      refine max_le ?_ (add_nonneg (le_max_right _ _) hh.le)
      linarith [le_max_left (bestMean ν - (ν' (a, i))[id]) 0]
    have hs' : (fun i ↦ if i ∈ J ∧ B₁ ≤ c i then min (s i) (ν' (a, i))[id] else s i) ∈
        Set.Icc (0 : Fin M → ℝ) fun _ ↦ bestMean ν := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> dsimp only <;> split_ifs
      exacts [le_min (hs.1 i) (hm i).1, hs.1 i, (min_le_left _ _).trans (hs.2 i), hs.2 i]
    have h2 : β a (fun i ↦ if i ∈ J.filter (fun i ↦ B₁ ≤ c i) then min (meanDrift νt νt' a i)
        (max (bestMean ν - (ν' (a, i))[id]) 0) else meanDrift νt νt' a i) ≤
        β a (fun i ↦ bestMean ν - if i ∈ J ∧ B₁ ≤ c i then min (s i) (ν' (a, i))[id] else s i) := by
      refine hβ.monotoneOn a ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        (sub_mem_Icc_of_mem_Icc hνν'.2.2.le hs') fun i ↦ ?_
      · dsimp only
        split_ifs
        exacts [le_min (hbox.1 i) (le_max_right _ _), hbox.1 i]
      · dsimp only
        split_ifs
        exacts [(min_le_left _ _).trans (hbox.2 i), hbox.2 i]
      · simp only [Finset.mem_filter]
        have hsi : s i ≤ bestMean ν := hs.2 i
        split_ifs with hi
        · refine (min_le_right _ _).trans (max_le ?_ ?_)
          · linarith [min_le_right (s i) (ν' (a, i))[id]]
          · linarith [min_le_left (s i) (ν' (a, i))[id]]
        · rw [hval]
          exact max_le (by linarith [hQ'mean i hi]) (by linarith)
    linarith
  -- Step 4: its value at `c`
  refine ⟨νt, νt', hinst, hνtk, hνt'k, by rwa [hνta], by rwa [hνta],
    fun i ↦ by rw [hνt'a]; exact (hκ' i).1, fun i hi hci ↦ by rw [hνt'a, hQ'eq i hi hci], ?_⟩
  have hsum : ∑ i, c i * (klDiv (ν' (a, i)) (νt' (a, i))).toReal ≤
      ∑ i, c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal +
        M * (B₁ * (θ + 2 * θ / (1 - bestMean ν))) := by
    have h1 : ∀ i, c i * (klDiv (ν' (a, i)) (νt' (a, i))).toReal ≤
        c i * (dInf unitLaws (ν' (a, i)) (s i)).toReal +
          B₁ * (θ + 2 * θ / (1 - bestMean ν)) := fun i ↦ by
      rw [hνt'a]
      refine (mul_le_mul_of_nonneg_left (hκ's i) (hc.1 i)).trans ?_
      rw [mul_add]
      have : c i * (θ + 2 * θ / (1 - bestMean ν)) ≤ B₁ * (θ + 2 * θ / (1 - bestMean ν)) :=
        mul_le_mul_of_nonneg_right (hc.2 i) (by positivity)
      linarith
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hD0 : 0 ≤ robustConstant β ν ν' a c :=
    nonneg_of_mul_nonneg_right (mul_robustConstant_nonneg hνν' ha hβ hc.1) (hKa ▸ hKa0)
  have hD1 : robustConstant β ν ν' a c ≤ Ka⁻¹ :=
    hKa ▸ robustConstant_le hβ hμ0.le hνν'.2.2.le a hc.1
  have hκD : (klDiv (ν a) (νt a)).toReal * robustConstant β ν ν' a c ≤
      Ka * robustConstant β ν ν' a c + θ / Ka := by
    rw [hνta]
    calc _ ≤ (Ka + θ) * robustConstant β ν ν' a c :=
          mul_le_mul_of_nonneg_right (hKa ▸ hκle) hD0
      _ ≤ _ := by
          rw [add_mul, div_eq_mul_inv]
          gcongr
  rw [← hKa] at hopt
  linarith

/-- The constant is continuous on `[0, ∞)^M`, by lem:constant (a). -/
lemma continuousOn_robustConstant (hK : 2 ≤ Fintype.card α) (hM : 1 ≤ M)
    (hβ : IsRobustnessProfile β) (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M))
    (ha : (ν a)[id] < bestMean ν) : ContinuousOn (robustConstant β ν ν' a) (Set.Ici 0) := by
  have hKa := toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  intro c hc
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
    (g := fun c' ↦ (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
      (Real.log (1 / (1 - bestMean ν)) * ∑ i, |c' i - c i|)) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with c' hc'
    rw [Real.dist_eq, inv_mul_eq_div, le_div_iff₀ hKa, mul_comm]
    exact (constant_lipschitz hK hM hβ hνν' ha).2.2 c' c hc' hc
  · have h : Continuous fun c' : Fin M → ℝ ↦ (dInf unitLaws (ν a) (bestMean ν)).toReal⁻¹ *
        (Real.log (1 / (1 - bestMean ν)) * ∑ i, |c' i - c i|) := by fun_prop
    simpa using (h.tendsto c).mono_left nhdsWithin_le_nhds

/-- [INC-P021, Lemma `lem:finite`] **A finite family of alternatives.** Let `β_a` have no jump at
`(μ⋆ - μ'_{a,i})_+` for `i ∈ J`. For all `ζ, B > 0` there is a finite set `A` of alternatives, which
change the laws of `a` only and make `a` the best arm, at finite divergences, such that every
`c ≥ 0` with `c_i ≤ B` for `i ∉ J` satisfies `κ D_a(c) + ∑_i c_i κ'_i ≤ 1 - β_a(δ̃_a) + ζ` for
one of them. -/
lemma exists_finite_alternatives (hK : 2 ≤ Fintype.card α) (hM : 1 ≤ M)
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) (ha : (ν a)[id] < bestMean ν)
    (hβ : IsRobustnessProfile β) {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ : ℝ} (hζ : 0 < ζ)
    (B : ℝ) :
    ∃ A : Set (Kernel α ℝ × Kernel (α × Fin M) ℝ), A.Finite ∧
      (∀ p ∈ A, p ∈ unitSourceInstances α (Fin M) ∧ (∀ k, k ≠ a → p.1 k = ν k) ∧
        (∀ k, k ≠ a → ∀ i, p.2 (k, i) = ν' (k, i)) ∧ bestMean ν < (p.1 a)[id] ∧
        klDiv (ν a) (p.1 a) ≠ ∞ ∧ ∀ i, klDiv (ν' (a, i)) (p.2 (a, i)) ≠ ∞) ∧
      ∀ c : Fin M → ℝ, 0 ≤ c → (∀ i ∉ J, c i ≤ B) → ∃ p ∈ A,
        (klDiv (ν a) (p.1 a)).toReal * robustConstant β ν ν' a c +
          ∑ i, c i * (klDiv (ν' (a, i)) (p.2 (a, i))).toReal ≤
            1 - β a (meanDrift p.1 p.2 a) + ζ := by
  classical
  have hKa := toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  obtain ⟨B₁, hB₁, hBB₁, H⟩ := exists_alternative_at hνν' ha hβ hJ (half_pos hζ) B
  choose! νt νt' hinst hoff hoff' hat hκ hκ' hkeep hval using H
  -- Step 5: the alternative of `c°` serves every `u ∈ [0, B₁]^M` near `c°`
  have hcpt : IsCompact (Set.Icc (0 : Fin M → ℝ) fun _ ↦ B₁) := isCompact_Icc
  obtain ⟨t, htK, ht⟩ := hcpt.elim_nhdsWithin_subcover
    (fun c ↦ {u | (klDiv (ν a) (νt c a)).toReal * robustConstant β ν ν' a u +
      ∑ i, u i * (klDiv (ν' (a, i)) (νt' c (a, i))).toReal <
        1 - β a (meanDrift (νt c) (νt' c) a) + ζ} ∩ {u | ∀ i, c i < B₁ → u i < B₁}) fun c hc ↦ by
      refine inter_mem ?_ (mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i ↦ ?_))
      · have hcont : ContinuousOn (fun u : Fin M → ℝ ↦ (klDiv (ν a) (νt c a)).toReal *
            robustConstant β ν ν' a u + ∑ i, u i * (klDiv (ν' (a, i)) (νt' c (a, i))).toReal)
            (Set.Icc 0 fun _ ↦ B₁) :=
          (continuousOn_const.mul ((continuousOn_robustConstant hK hM hβ hνν' ha).mono
            Set.Icc_subset_Ici_self)).add (Continuous.continuousOn (by fun_prop))
        exact (hcont c hc).eventually_lt_const (by linarith [hval c hc])
      · by_cases hi : c i < B₁
        · filter_upwards [(continuous_apply i).continuousAt.eventually_lt_const hi] with u hu _
            using hu
        · exact .of_forall fun _ h ↦ absurd h hi
  refine ⟨(fun c ↦ (νt c, νt' c)) '' t, t.finite_toSet.image _, ?_, fun c hc hcB ↦ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have hcK := htK c hc
    exact ⟨hinst c hcK, hoff c hcK, hoff' c hcK, hat c hcK, hκ c hcK, hκ' c hcK⟩
  -- the sizes, truncated at `B₁` for the sources of `J`
  obtain ⟨u, hu⟩ : ∃ u : Fin M → ℝ, u = fun i ↦ min (c i) B₁ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := fun i ↦ by rw [hu]; exact le_min (hc i) hB₁.le
  have huK : u ∈ Set.Icc (0 : Fin M → ℝ) fun _ ↦ B₁ :=
    ⟨hu0, fun i ↦ by rw [hu]; exact min_le_right _ _⟩
  obtain ⟨c₀, hc₀, h1, h2⟩ : ∃ c₀ ∈ t, _ := by
    simpa only [Set.mem_iUnion₂, exists_prop] using ht huK
  refine ⟨_, ⟨c₀, hc₀, rfl⟩, le_trans ?_ (le_of_lt h1)⟩
  have hanti := (constant_lipschitz hK hM hβ hνν' ha).2.1 (Set.mem_Ici.2 hu0) (Set.mem_Ici.2 hc)
    (fun i ↦ by rw [hu]; exact min_le_left _ _)
  refine add_le_add (mul_le_mul_of_nonneg_left hanti ENNReal.toReal_nonneg)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  have := (source_mem_unitLaws hνν' a i).1
  by_cases hi : c i ≤ B₁
  · rw [hu]
    dsimp only
    rw [min_eq_left hi]
  · have hiJ : i ∈ J := by
      by_contra hiJ
      exact hi ((hcB i hiJ).trans hBB₁)
    have h3 : c₀ i = B₁ := by
      by_contra hne
      have h4 := h2 i (((htK c₀ hc₀).2 i).lt_of_ne hne)
      rw [hu] at h4
      dsimp only at h4
      rw [min_eq_right (not_le.1 hi).le] at h4
      exact lt_irrefl _ h4
    rw [hkeep c₀ (htK c₀ hc₀) i hiJ h3, klDiv_self]
    simp

end Alternatives

end Incognita.P021
