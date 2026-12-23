/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.BSP.Allocation

/-! # P012, `lem:affine-regular`: regularity by affine rescaling

`isRegularIn_of_affine_rescaling`: the rescaling `m̃(m')` of a vector of means `m' ∈ (0, 1)^α` gives
the arm `a` the mean `m⋆` and keeps the order of the arms; if the class `Θ` is stable by it, the
instance `θ` is regular in `Θ` [INC-P012, Lemma `lem:affine-regular`].

The paper takes a sequence of `Θ` whose means converge to `v`; here `v` is a fixed point of `m̃`,
which is continuous at `v`, so that the closure is preserved (`mem_closure_image`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

namespace Incognita.P012

/-- [INC-P012, proof of Lemma `lem:affine-regular`, first claim] For `M, u ∈ (0, 1)`, the slope
`γ = min(M / u, (1 - M) / (1 - u))` is in `(0, 1]`, with `γ u ≤ M` and `γ (1 - u) ≤ 1 - M`. -/
private lemma rescaling_slope {M u : ℝ} (hM : M ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    min (M / u) ((1 - M) / (1 - u)) ∈ Set.Ioc (0 : ℝ) 1 ∧
      min (M / u) ((1 - M) / (1 - u)) * u ≤ M ∧
      min (M / u) ((1 - M) / (1 - u)) * (1 - u) ≤ 1 - M := by
  have hu1 : 0 < 1 - u := sub_pos.2 hu.2
  refine ⟨⟨lt_min (div_pos hM.1 hu.1) (div_pos (sub_pos.2 hM.2) hu1), ?_⟩,
    (le_div_iff₀ hu.1).1 (min_le_left _ _), (le_div_iff₀ hu1).1 (min_le_right _ _)⟩
  rcases le_total M u with h | h
  · exact (min_le_left _ _).trans ((div_le_one hu.1).2 h)
  · exact (min_le_right _ _).trans ((div_le_one hu1).2 (by linarith))

/-- [INC-P012, Lemma `lem:affine-regular`] Let `θ ∈ Θ ⊆ Θ_B`, `a = a⋆(θ)` and `m⋆ = m⋆(θ) ∈ (0, 1)`.
For `m' ∈ (0, 1)^α`, `γ(m') = min(m⋆ / m'_a, (1 - m⋆) / (1 - m'_a)) ∈ (0, 1]` and
`m̃_c(m') = m⋆ + γ(m') (m'_c - m'_a)` satisfy `m̃(m') ∈ (0, 1)^α` and `m̃_a(m') = m⋆`, and `m̃(m')`
preserves every strict inequality between coordinates of `m'`, hence its unique maximiser. If
`(Ber(m̃_c(μ(λ))))_c ∈ Θ` for every `λ ∈ Θ` with `a⋆(λ) ≠ a`, then `θ` is regular in `Θ`. -/
theorem isRegularIn_of_affine_rescaling {α : Type*} [Fintype α]
    [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) {a : α} (ha : a = Bandits.bestArm θ)
    {M : ℝ} (hM : M = ⨆ c, Incognita.BatchedBandits.meanVec θ c) {γ : (α → ℝ) → ℝ}
    (hγ : γ = fun m' ↦ min (M / m' a) ((1 - M) / (1 - m' a))) {mt : (α → ℝ) → α → ℝ}
    (hmt : mt = fun m' c ↦ M + γ m' * (m' c - m' a)) :
    M ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ m' : α → ℝ, (∀ c, m' c ∈ Set.Ioo (0 : ℝ) 1) →
      γ m' ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ c, mt m' c ∈ Set.Ioo (0 : ℝ) 1) ∧ mt m' a = M ∧
        (∀ b c, m' b < m' c → mt m' b < mt m' c) ∧
        ∀ c, (∀ b, b ≠ c → m' b < m' c) → ∀ b, b ≠ c → mt m' b < mt m' c) ∧
    ((∀ l ∈ Θ, Bandits.bestArm l ≠ a → ∀ p : α → unitInterval,
        (∀ c, (p c : ℝ) = mt (Incognita.BatchedBandits.meanVec l) c) →
          LMLExplore.Bandits.bernoulliBandit p ∈ Θ) →
      Incognita.BatchedBandits.IsRegularIn Θ θ) := by
  have hMa : M = meanVec θ a := by
    refine hM.trans (le_antisymm (ciSup_le fun c ↦ ?_)
      (le_ciSup (Set.finite_range (meanVec θ)).bddAbove a))
    rcases eq_or_ne c a with rfl | hc
    · exact le_rfl
    · rw [ha] at hc ⊢
      exact (meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hc).le
  have hM01 : M ∈ Set.Ioo (0 : ℝ) 1 := hMa ▸ meanVec_mem_Ioo (hΘ hθ) a
  have key (m' : α → ℝ) (hm : ∀ c, m' c ∈ Set.Ioo (0 : ℝ) 1) :
      γ m' ∈ Set.Ioc (0 : ℝ) 1 ∧ (∀ c, mt m' c ∈ Set.Ioo (0 : ℝ) 1) ∧ mt m' a = M ∧
        ∀ b c, m' b < m' c → mt m' b < mt m' c := by
    obtain ⟨h1, h2, h3⟩ := rescaling_slope hM01 (hm a)
    have hγm : γ m' = min (M / m' a) ((1 - M) / (1 - m' a)) := by rw [hγ]
    rw [← hγm] at h1 h2 h3
    subst hmt
    refine ⟨h1, fun c ↦ ⟨?_, ?_⟩, by simp, fun b c hbc ↦ ?_⟩
    · have := mul_pos h1.1 (hm c).1
      linarith
    · have := mul_pos h1.1 (sub_pos.2 (hm c).2)
      linarith
    · have := mul_lt_mul_of_pos_left hbc h1.1
      linarith
  refine ⟨hM01, fun m' hm ↦ ?_, fun hstab ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := key m' hm
    exact ⟨h1, h2, h3, h4, fun c hc b hb ↦ h4 b c (hc b hb)⟩
  rintro v ⟨hv, hva⟩
  rw [Set.mem_ofPred_eq, ← ha, ← hM] at hva
  -- `v` is a fixed point of the rescaling, which is continuous at `v`
  have hM0 : M ≠ 0 := hM01.1.ne'
  have hM1 : 1 - M ≠ 0 := (sub_pos.2 hM01.2).ne'
  have hfix : mt v = v := by
    funext c
    simp only [hmt, hγ, hva, div_self hM0, div_self hM1, min_self, one_mul]
    ring
  have hcont : ContinuousAt mt v := by
    have hc (c : α) : ContinuousAt (fun m' : α → ℝ ↦ m' c) v := (continuous_apply c).continuousAt
    subst hmt hγ
    refine continuousAt_pi.2 fun c ↦
      continuousAt_const.add (ContinuousAt.mul ?_ ((hc c).sub (hc a)))
    exact (continuousAt_const.div (hc a) (by rwa [hva])).min
      (continuousAt_const.div (continuousAt_const.sub (hc a)) (by rwa [hva]))
  rw [← hfix]
  refine closure_mono ?_ (mem_closure_image hcont hv)
  rintro _ ⟨_, ⟨l, ⟨hl, hla⟩, rfl⟩, rfl⟩
  rw [← ha] at hla
  obtain ⟨-, h01, hta, hlt⟩ := key (meanVec l) (meanVec_mem_Ioo (hΘ hl))
  let p : α → unitInterval := fun c ↦ ⟨mt (meanVec l) c, (h01 c).1.le, (h01 c).2.le⟩
  have hp : LMLExplore.Bandits.bernoulliBandit p ∈ Θ := hstab l hl hla p fun _ ↦ rfl
  have hmp : meanVec (LMLExplore.Bandits.bernoulliBandit p) = mt (meanVec l) :=
    funext fun c ↦ LMLExplore.Bandits.integral_id_bernoulliBandit p c
  refine ⟨_, ?_, hmp⟩
  rw [← localAlternatives_zero_eq_confusing hΘ hθ, ← ha]
  refine ⟨hp, fun hbest ↦ ?_, ?_⟩
  · have h1 := meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hp) (c := bestArm l)
      (by rwa [hbest])
    rw [hbest, hmp] at h1
    exact h1.not_gt (hlt a _ (meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hl) hla.symm))
  · rw [hmp, hta, hMa, sub_self, abs_zero]

end Incognita.P012
