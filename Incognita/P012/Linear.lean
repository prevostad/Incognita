/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.AffineRegular
public import Incognita.P012.BernoulliBoundary
public import Incognita.P012.BSP.Upper
public import Mathlib.Algebra.Module.Submodule.Union

/-! # P012, Corollary `cor:linear`: linear Bernoulli bandits

Proofs of the frozen statements of [INC-P012, Corollary `cor:linear`], each with exactly the type of
`Incognita.Statements.P012.<name>`:

* `linear_constants`: `Θ_lin ⊆ Θ_B` and `C_∂(θ) = C(θ)`;
* `linear_regret_lower` (i), `linear_bsp` (ii), `linear_isRegularIn` (iii).

As in the paper, the parameter of a confusing instance is moved back towards that of `θ` until
`a = a⋆(θ)` first ties with another arm (`exists_boundary_klDiv_le`), and ties are broken inside the
hyperplane `{β : ⟨φ_a, β⟩ = m⋆}` because the features are distinct (`mem_closure_confusing`). Where
the paper uses a finite union of closed sets with empty interior, one direction `w ⟂ φ_a` separates
here all the pairs of arms whose difference of features is not a multiple of `φ_a`
(`exists_separating_direction`), and the parameter moves along `w`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits
open LMLExplore (klBer)
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

section Linear

variable {α : Type*} {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)}

/-- [INC-P012, proof of Corollary `cor:linear`, Step 4] A direction `w` orthogonal to `φ_a` that
separates two arms as soon as the difference of their features is not a multiple of `φ_a`: a vector
space over `ℝ` is not a finite union of proper subspaces. -/
lemma exists_separating_direction [Finite α] (φ : α → EuclideanSpace ℝ (Fin d)) (a : α) :
    ∃ w, inner ℝ (φ a) w = (0 : ℝ) ∧
      ∀ c c', (∃ k : ℝ, k • φ a = φ c - φ c') ∨ inner ℝ (φ c - φ c') w ≠ (0 : ℝ) := by
  obtain ⟨w, hw, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (Submodule.span ℝ {φ a})ᗮ (fun i : {x : α × α // ¬ ∃ k : ℝ, k • φ a = φ x.1 - φ x.2} ↦
      (innerSL ℝ (φ i.val.1 - φ i.val.2)).toLinearMap) fun i ↦ by
    by_contra! h
    refine i.property (Submodule.mem_span_singleton.1 ?_)
    rw [← (Submodule.span ℝ {φ a}).orthogonal_orthogonal, Submodule.mem_orthogonal']
    exact h
  refine ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, fun c c' ↦ ?_⟩
  by_cases hk : ∃ k : ℝ, k • φ a = φ c - φ c'
  exacts [Or.inl hk, Or.inr (h ⟨(c, c'), hk⟩)]

/-- [INC-P012, proof of Corollary `cor:linear`, Step 4] When the features are distinct, moving a
parameter `β` with `⟨φ_a, β⟩ ≠ 0` a little along the direction of `exists_separating_direction`
gives distinct means to two distinct arms. -/
lemma eventually_inner_ne (hφ : Function.Injective φ) {a : α} {w β : EuclideanSpace ℝ (Fin d)}
    (hw : ∀ c c', (∃ k : ℝ, k • φ a = φ c - φ c') ∨ inner ℝ (φ c - φ c') w ≠ (0 : ℝ))
    (hw0 : inner ℝ (φ a) w = (0 : ℝ)) (hβ : inner ℝ (φ a) β ≠ (0 : ℝ)) {c c' : α} (hc : c ≠ c') :
    ∀ᶠ s : ℝ in 𝓝[>] 0, inner ℝ (φ c) (β + s • w) ≠ (inner ℝ (φ c') (β + s • w) : ℝ) := by
  have hdiff (s : ℝ) : (inner ℝ (φ c) (β + s • w) : ℝ) - inner ℝ (φ c') (β + s • w) =
      inner ℝ (φ c - φ c') β + s * inner ℝ (φ c - φ c') w := by
    rw [← inner_sub_left, inner_add_right, real_inner_smul_right]
  rcases hw c c' with ⟨k, hk⟩ | hne
  · have hk0 : k ≠ 0 := by
      rintro rfl
      exact hc (hφ (sub_eq_zero.1 (by rw [← hk, zero_smul])))
    refine Eventually.of_forall fun s ↦ sub_ne_zero.1 ?_
    rw [hdiff, ← hk, real_inner_smul_left, real_inner_smul_left, hw0]
    simpa using ⟨hk0, hβ⟩
  · set r : ℝ := -inner ℝ (φ c - φ c') β / inner ℝ (φ c - φ c') w with hr
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≠ r := by
      rcases eq_or_ne r 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact h0 ▸ (Set.mem_Ioi.1 hs).ne'
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0.symm)
    refine hev.mono fun s hs ↦ sub_ne_zero.1 fun h ↦ hs ?_
    rw [hdiff] at h
    rw [hr, eq_div_iff hne]
    linarith

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {D : Set (EuclideanSpace ℝ (Fin d))}

omit [Fintype α] [Nonempty α] in
/-- `Θ_lin ⊆ Θ_B` [INC-P012, proof of Corollary `cor:linear`, Step 1]. -/
lemma linearClass_subset [Countable α] (φ : α → EuclideanSpace ℝ (Fin d))
    (D : Set (EuclideanSpace ℝ (Fin d))) : linearClass φ D ⊆ bernoulliClass α :=
  fun _ h ↦ h.1

/-- The instance of `Θ_lin` of a parameter `β ∈ D` whose means have the unique maximiser `c`. -/
lemma exists_mem_linearClass (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ D) {c : α}
    (hc : ∀ b ≠ c, (inner ℝ (φ b) β : ℝ) < inner ℝ (φ c) β) :
    ∃ l ∈ linearClass φ D, bestArm l = c ∧ meanVec l = fun b ↦ inner ℝ (φ b) β := by
  let p : α → I := fun b ↦ ⟨inner ℝ (φ b) β, (hD b β hβ).1.le, (hD b β hβ).2.le⟩
  obtain ⟨hmem, hbest⟩ := mem_bernoulliClass_and_bestArm_eq (p := p) (fun b ↦ hD b β hβ) hc
  have hm (b : α) : meanVec (bernoulliBandit p) b = inner ℝ (φ b) β :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  exact ⟨_, ⟨hmem, β, hβ, hm⟩, hbest, funext hm⟩

/-- **Breaking the ties** [INC-P012, proof of Corollary `cor:linear`, Step 4]: let `θ ∈ Θ_lin` and
`β ∈ D` with `⟨φ_a, β⟩ = m⋆`, `a = a⋆(θ)`, and `⟨φ_c, β⟩ > m⋆` for some arm `c`. When the features
are distinct, the means of `β` are a limit of means of confusing instances of `θ`. -/
lemma mem_closure_confusing (hφ : Function.Injective φ) (hDo : IsOpen D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) {θ : Kernel α ℝ}
    (hθ : θ ∈ linearClass φ D) {β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ D)
    (hβa : inner ℝ (φ (bestArm θ)) β = meanVec θ (bestArm θ)) {c : α}
    (hc : meanVec θ (bestArm θ) < inner ℝ (φ c) β) :
    (fun b ↦ (inner ℝ (φ b) β : ℝ)) ∈ closure (meanVec '' confusing (linearClass φ D) θ) := by
  obtain ⟨w, hw0, hw⟩ := exists_separating_direction φ (bestArm θ)
  have hcont : Continuous fun s : ℝ ↦ β + s • w := by fun_prop
  have hlim : Tendsto (fun s : ℝ ↦ β + s • w) (𝓝[>] 0) (𝓝 β) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (f := fun s : ℝ ↦ fun b ↦ (inner ℝ (φ b) (β + s • w) : ℝ))
    (tendsto_pi_nhds.2 fun b ↦ tendsto_const_nhds.inner hlim) ?_
  have hne : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ b b', b ≠ b' →
      inner ℝ (φ b) (β + s • w) ≠ (inner ℝ (φ b') (β + s • w) : ℝ) :=
    eventually_all.2 fun b ↦ eventually_all.2 fun b' ↦ by
      by_cases h : b = b'
      · exact Eventually.of_forall fun _ h' ↦ absurd h h'
      · exact (eventually_inner_ne hφ hw hw0 (hD _ β hβ).1.ne' h).mono fun _ h _ ↦ h
  filter_upwards [hne, hlim.eventually (hDo.mem_nhds hβ),
    (tendsto_const_nhds.inner hlim).eventually (lt_mem_nhds hc)] with s hs hsD hsc
  obtain ⟨c', hc'⟩ := Finite.exists_max fun b ↦ (inner ℝ (φ b) (β + s • w) : ℝ)
  obtain ⟨l, hl, hbest, hm⟩ := exists_mem_linearClass hD hsD (c := c')
    fun b hb ↦ lt_of_le_of_ne (hc' b) (hs b c' hb)
  have hsa : (inner ℝ (φ (bestArm θ)) (β + s • w) : ℝ) = meanVec θ (bestArm θ) := by
    rw [inner_add_right, real_inner_smul_right, hw0, mul_zero, add_zero, hβa]
  refine ⟨l, (mem_confusing_iff_meanVec (linearClass_subset φ D) hθ).2 ⟨hl, ?_, ?_⟩, hm⟩
  · rintro h
    have := hsc.trans_le (hc' c)
    rw [← hbest, h, hsa] at this
    exact this.false
  · exact (congrFun hm _).trans hsa

/-- [INC-P012, proof of Corollary `cor:linear`, Steps 2–4] For a confusing instance `λ` of
`θ ∈ Θ_lin`, the first tie of `a⋆(θ)` with another arm on the segment from the parameter of `θ` to
that of `λ` is an alternative at the boundary, whose divergences are at most those of `λ`. -/
lemma exists_boundary_klDiv_le (hφ : Function.Injective φ) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) {θ : Kernel α ℝ}
    (hθ : θ ∈ linearClass φ D) {l : Kernel α ℝ} (hl : l ∈ confusing (linearClass φ D) θ) :
    ∃ l0 ∈ boundaryAlternatives (linearClass φ D) θ,
      ∀ b, klDiv (θ b) (l0 b) ≤ klDiv (θ b) (l b) := by
  have hsub := linearClass_subset φ D
  obtain ⟨hlΘ, hne, hla⟩ := (mem_confusing_iff_meanVec hsub hθ).1 hl
  obtain ⟨β₀, hβ₀, hm₀⟩ := hθ.2
  obtain ⟨β₁, hβ₁, hm₁⟩ := hlΘ.2
  set a := bestArm θ
  set M := meanVec θ a
  -- Step 2: the means on the segment, and the first tie `t₀`
  let B : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ β₀ + t • (β₁ - β₀)
  have hB {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : B t ∈ D := hDc.add_smul_sub_mem hβ₀ hβ₁ ht
  have hBc : Continuous B := by fun_prop
  have hm (t : ℝ) (b : α) : (inner ℝ (φ b) (B t) : ℝ) =
      meanVec θ b + t * (meanVec l b - meanVec θ b) := by
    rw [hm₀, hm₁, inner_add_right, real_inner_smul_right, inner_sub_right]
  have hma (t : ℝ) : (inner ℝ (φ a) (B t) : ℝ) = M := by rw [hm, hla]; ring
  have hlt {b : α} (hb : b ≠ a) : meanVec θ b < M :=
    meanVec_lt_bestArm_of_mem_bernoulliClass hθ.1 hb
  let T : Set ℝ := Set.Icc 0 1 ∩ ⋃ b ∈ {b | b ≠ a}, {t | M ≤ inner ℝ (φ b) (B t)}
  have hT : IsCompact T := isCompact_Icc.inter_right <| (Set.toFinite _).isClosed_biUnion
    fun b _ ↦ isClosed_le continuous_const (continuous_const.inner hBc)
  have hcM : M < meanVec l (bestArm l) :=
    hla ▸ meanVec_lt_bestArm_of_mem_bernoulliClass hlΘ.1 hne.symm
  have hcθ := hlt hne
  set t₁ := (M - meanVec θ (bestArm l)) / (meanVec l (bestArm l) - meanVec θ (bestArm l)) with ht₁
  have hpos : 0 < meanVec l (bestArm l) - meanVec θ (bestArm l) := by linarith
  have ht₁1 : t₁ < 1 := (div_lt_one hpos).2 (by linarith)
  have ht₁T : t₁ ∈ T := by
    refine ⟨⟨div_nonneg (by linarith) hpos.le, ht₁1.le⟩, Set.mem_biUnion hne ?_⟩
    rw [Set.mem_ofPred_eq, hm, ht₁, div_mul_cancel₀ _ hpos.ne']
    linarith
  obtain ⟨t₀, ⟨ht₀, hb₀⟩, hmin⟩ := hT.exists_isLeast ⟨t₁, ht₁T⟩
  obtain ⟨b₀, hb₀a, hb₀⟩ := Set.mem_iUnion₂.1 hb₀
  rw [Set.mem_ofPred_eq, hm] at hb₀
  have ht₀1 : t₀ < 1 := (hmin ht₁T).trans_lt ht₁1
  have ht₀0 : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀.1 ?_
    rintro rfl
    linarith [hlt hb₀a]
  let p : α → I := fun b ↦ ⟨inner ℝ (φ b) (B t₀), (hD b _ (hB ht₀)).1.le, (hD b _ (hB ht₀)).2.le⟩
  have hlim : Tendsto (fun t b ↦ (inner ℝ (φ b) (B t) : ℝ)) (𝓝 t₀) (𝓝 fun b ↦ (p b : ℝ)) :=
    tendsto_pi_nhds.2 fun b ↦ (continuous_const.inner hBc).tendsto t₀
  refine ⟨bernoulliBandit p, mem_boundaryAlternatives_of_mem_closure hsub hθ
    (fun b ↦ hD b _ (hB ht₀))
    (mem_closure_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio t₀))) ?_)
    (isClosed_closure.mem_of_tendsto
      (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t₀))) ?_), fun b ↦ ?_⟩
  · -- Step 4, the side of `a`
    filter_upwards [Ioo_mem_nhdsLT ht₀0] with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, (ht.2.trans ht₀1).le⟩
    obtain ⟨r, hr, hra, hrm⟩ := exists_mem_linearClass hD (hB ht') (c := a) fun b hb ↦ by
      rw [hma]
      by_contra! h
      exact ht.2.not_ge (hmin ⟨ht', Set.mem_biUnion hb h⟩)
    exact ⟨r, ⟨hr, hra, (congrFun hrm _).trans (hma t)⟩, hrm⟩
  · -- Step 4, the other side
    filter_upwards [Ioo_mem_nhdsGT ht₀1] with t ht
    refine mem_closure_confusing hφ hDo hD hθ (hB ⟨(ht₀0.trans ht.1).le, ht.2.le⟩) (hma t)
      (c := b₀) ?_
    have hslope : 0 < meanVec l b₀ - meanVec θ b₀ :=
      pos_of_mul_pos_right (by linarith [hlt hb₀a]) ht₀0.le
    rw [hm]
    have := mul_lt_mul_of_pos_right ht.1 hslope
    linarith
  · -- Step 3
    rw [klDiv_bernoulliBandit_eq_klBer hθ.1, klDiv_eq_klBer_meanVec hθ.1 hlΘ.1]
    have hpb : (p b : ℝ) = meanVec θ b + t₀ * (meanVec l b - meanVec θ b) := hm t₀ b
    have hp0 : 0 < (p b : ℝ) := (hD b _ (hB ht₀)).1
    rcases le_total (meanVec θ b) (meanVec l b) with h | h
    · have h2 := mul_nonneg ht₀0.le (sub_nonneg.2 h)
      have h3 := mul_le_of_le_one_left (sub_nonneg.2 h) ht₀1.le
      exact LMLExplore.monotoneOn_klBer _ (Set.mem_Ici.2 (by linarith)) h (by linarith)
    · have h2 := mul_nonneg ht₀0.le (sub_nonneg.2 h)
      have h3 := mul_le_of_le_one_left (sub_nonneg.2 h) ht₀1.le
      exact (klBer_continuousOn_monotone (meanVec_mem_Ioo hθ.1 b)).2.1
        ⟨(meanVec_mem_Ioo hlΘ.1 b).1, h⟩ ⟨hp0, by linarith⟩ (by linarith)

/-- [INC-P012, proof of Corollary `cor:linear`, Step 6] The general condition of item (iii) makes
`θ ∈ Θ_lin` regular. For a limit `v` of means with `v_a = m⋆` and an optimal arm `c ≠ a`, a
parameter `β` with means `u` near `v` is moved to `(1 - s) β + s β̃ + k φ_a`, where `k` restores the
mean `m⋆` at `a`; then `u → v` and `s → 0`. -/
lemma isRegularIn_linearClass (hφ : Function.Injective φ) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) {θ : Kernel α ℝ}
    (hθ : θ ∈ linearClass φ D)
    (h : ∀ c, c ≠ bestArm θ →
      (∃ v ∈ closure ((fun β b ↦ inner ℝ (φ b) β) '' D : Set (α → ℝ)),
        v (bestArm θ) = meanVec θ (bestArm θ) ∧ meanVec θ (bestArm θ) ≤ v c) →
      ∃ β ∈ D, inner ℝ (φ (bestArm θ)) β = meanVec θ (bestArm θ) ∧
        meanVec θ (bestArm θ) < inner ℝ (φ c) β) :
    IsRegularIn (linearClass φ D) θ := by
  rintro v ⟨hv, hva⟩
  rw [Set.mem_ofPred_eq, show ⨆ c, meanVec θ c = meanVec θ (bestArm θ) from
    LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ] at hva
  set a := bestArm θ
  set M := meanVec θ a
  let Ψ : EuclideanSpace ℝ (Fin d) → α → ℝ := fun β b ↦ inner ℝ (φ b) β
  -- the optimal arm `c` is constant along the approximation of `v`
  have hcov : meanVec '' {l | l ∈ linearClass φ D ∧ bestArm l ≠ a} ⊆
      ⋃ c, Ψ '' {β | β ∈ D ∧ Ψ β a < Ψ β c} := by
    rintro _ ⟨l, ⟨hl, hla⟩, rfl⟩
    obtain ⟨β, hβ, hm⟩ := hl.2
    refine Set.mem_iUnion.2 ⟨bestArm l, β, ⟨hβ, ?_⟩, (funext hm).symm⟩
    have := meanVec_lt_bestArm_of_mem_bernoulliClass hl.1 (Ne.symm hla)
    rwa [hm, hm] at this
  have hv' := closure_mono hcov hv
  rw [closure_iUnion_of_finite] at hv'
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hv'
  have hca : c ≠ a := by
    rintro rfl
    simp at hc
  have hvc : M ≤ v c := by
    rw [← hva]
    refine closure_minimal (t := {u : α → ℝ | u a ≤ u c}) ?_
      (isClosed_le (continuous_apply a) (continuous_apply c)) hc
    rintro _ ⟨β, hβ, rfl⟩
    exact hβ.2.le
  obtain ⟨β', hβ', hβ'a, hβ'c⟩ :=
    h c hca ⟨v, closure_mono (Set.image_mono fun _ hx ↦ And.left hx) hc, hva, hvc⟩
  have hN : (inner ℝ (φ a) (φ a) : ℝ) ≠ 0 := by
    rw [Ne, inner_self_eq_zero]
    intro h0
    have := (hD a β' hβ').1
    rw [h0, inner_zero_left] at this
    exact this.false
  -- for `s ∈ (0, 1)`, the point `(1 - s) v + s Ψ(β̃)` is a limit of means of confusing instances
  have key {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      (1 - s) • v + s • Ψ β' ∈ closure (meanVec '' confusing (linearClass φ D) θ) := by
    let k : (α → ℝ) → ℝ := fun u ↦ (1 - s) * (M - u a) / inner ℝ (φ a) (φ a)
    have hk : Continuous k := by fun_prop
    have hkv : k v = 0 := by simp [k, hva]
    let F : (α → ℝ) → α → ℝ := fun u ↦ (1 - s) • u + s • Ψ β' + k u • Ψ (φ a)
    have hF : Continuous F := by fun_prop
    have hFv : F v = (1 - s) • v + s • Ψ β' := by simp [F, hkv]
    rw [← hFv]
    refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (hF.tendsto v)
    have h1 : ∀ᶠ u in 𝓝 v, β' + (k u / s) • φ a ∈ D := by
      have hc1 : Continuous fun u ↦ β' + (k u / s) • φ a := by fun_prop
      exact (hc1.tendsto v).eventually (hDo.mem_nhds (by simpa [hkv] using hβ'))
    have h2 : ∀ᶠ u in 𝓝 v, M < F u c := by
      refine (((continuous_apply c).comp hF).tendsto v).eventually (lt_mem_nhds ?_)
      have h3 := mul_le_mul_of_nonneg_left hvc (sub_pos.2 hs.2).le
      have h4 := mul_lt_mul_of_pos_left hβ'c hs.1
      simp only [Function.comp_apply, hFv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Ψ]
      linarith
    refine ((mem_closure_iff_frequently.1 hc).and_eventually (h1.and h2)).mono ?_
    rintro _ ⟨⟨β, ⟨hβ, -⟩, rfl⟩, hu1, hu2⟩
    have hmem := hDc hβ hu1 (sub_pos.2 hs.2).le hs.1.le (by ring)
    have hΨ (b : α) : (inner ℝ (φ b) ((1 - s) • β + s • (β' + (k (Ψ β) / s) • φ a)) : ℝ) =
        F (Ψ β) b := by
      have hs0 := hs.1.ne'
      simp only [F, Ψ, inner_add_right, real_inner_smul_right, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp
      ring
    rw [← funext hΨ]
    refine mem_closure_confusing hφ hDo hD hθ hmem ?_ (c := c) (by rwa [hΨ])
    refine (hΨ a).trans ?_
    simp only [F, k, Ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ'a, div_mul_cancel₀ _ hN]
    ring
  have hlim : Tendsto (fun s : ℝ ↦ (1 - s) • v + s • Ψ β') (𝓝[>] 0) (𝓝 v) := by
    have hc1 : Continuous fun s : ℝ ↦ (1 - s) • v + s • Ψ β' := by fun_prop
    simpa using (hc1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using key hs

/-- [INC-P012, proof of Corollary `cor:linear`, Step 7] With an intercept `u` (`⟨φ_b, u⟩ = 1` for
every arm `b`) and the maximal domain, `Θ_lin` is stable by the rescaling of `lem:affine-regular`,
and every `θ ∈ Θ_lin` is regular. -/
lemma isRegularIn_linearClass_of_intercept [Nontrivial α] {u : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ b, inner ℝ (φ b) u = (1 : ℝ)) (hD : D = {β | ∀ b, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1})
    {θ : Kernel α ℝ} (hθ : θ ∈ linearClass φ D) : IsRegularIn (linearClass φ D) θ := by
  obtain ⟨-, h, hreg⟩ := isRegularIn_of_affine_rescaling (linearClass_subset φ D) hθ rfl rfl rfl rfl
  refine hreg fun l hl _ p hp ↦ ?_
  obtain ⟨-, h01, -, hlt, -⟩ := h (meanVec l) (meanVec_mem_Ioo hl.1)
  simp only [← hp] at h01 hlt
  obtain ⟨hmem, -⟩ := mem_bernoulliClass_and_bestArm_eq h01 (a := bestArm l) fun b hb ↦
    hlt _ _ (meanVec_lt_bestArm_of_mem_bernoulliClass hl.1 hb)
  obtain ⟨β, -, hm⟩ := hl.2
  set M := ⨆ c, meanVec θ c
  set γ := min (M / meanVec l (bestArm θ)) ((1 - M) / (1 - meanVec l (bestArm θ)))
  have hβ (b : α) : (inner ℝ (φ b) (γ • β + (M - γ * meanVec l (bestArm θ)) • u) : ℝ) = p b := by
    rw [hp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, ← hm]
    ring
  refine ⟨hmem, _, ?_, fun b ↦ (LMLExplore.Bandits.integral_id_bernoulliBandit p b).trans
    (hβ b).symm⟩
  rw [hD]
  intro b
  rw [hβ]
  exact h01 b

end Linear

/-- [INC-P012, Corollary `cor:linear`, the class and the constants] When the features are distinct,
`Θ_lin ⊆ Θ_B` satisfies Assumption `ass:class`, and `C_∂(θ) = C(θ)` for every `θ ∈ Θ_lin`:
`lem:path` with the first ties of `exists_boundary_klDiv_le`. The hypothesis that `D` is non-empty
is not used; it is named `_hDn`. -/
theorem linear_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (_hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.boundaryConstant Θ θ =
          Incognita.BatchedBandits.structuredConstant Θ θ := by
  subst hΘ
  have hsub := linearClass_subset φ D
  have hS := isStructuredClass_of_subset_bernoulliClass hsub
  exact ⟨hsub, hS, fun θ hθ ↦ boundary_eq_structured_of_path hS hθ fun l hl ↦
    exists_boundary_klDiv_le hφ hDo hDc hD hθ hl⟩

/-- [INC-P012, Corollary `cor:linear`(i)] On a grid with ratio limit `x > 1`, every learner batched
on it and consistent at its batch ends on `Θ_lin` satisfies `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C(θ)`
for `θ ∈ Θ_lin`, with a `liminf` if its counts are logarithmic: `thm:boundary`, as
`C_∂(θ) = C(θ)`. -/
theorem linear_regret_lower {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ≤
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
          Real.log (g.t ℓ))) Filter.atTop ∧
    ((∀ b, b ≠ Bandits.bestArm θ → Asymptotics.IsBigO Filter.atTop
      (fun ℓ : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)))
      (fun ℓ : ℕ ↦ Real.log (g.t ℓ))) →
      ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ≤
        Filter.liminf (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
            ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) /
            Real.log (g.t ℓ))) Filter.atTop) := by
  obtain ⟨-, hS, hC⟩ := linear_constants hφ hDn hDo hDc hD hΘ
  rw [← hC θ hθ]
  exact ⟨regret_limsup_boundary hS g hx hg alg hb hc θ hθ,
    regret_liminf_boundary hS g hx hg alg hb hc θ hθ⟩

/-- [INC-P012, Corollary `cor:linear`(ii)] For `ε ∈ (0, 1)`, `BSP(ε)` belongs to `𝓜_0`, and on every
grid with ratio limit `x ∈ (1, ∞)` it is consistent at the batch ends on `Θ_lin`, with
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` at every regular `θ ∈ Θ_lin`; hence
`κ(θ) = x² C(θ)` there: `thm:struct-upper`. -/
theorem linear_bsp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.bsp Θ e ε g) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ → Incognita.BatchedBandits.IsRegularIn Θ θ →
            Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
                    (Learning.Environment.bandit θ))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
              ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ∧
            Incognita.BatchedBandits.batchEndConstant Θ g θ =
              ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  obtain ⟨hsub, -, hC⟩ := linear_constants hφ hDn hDo hDc hD hΘ
  exact ⟨(bsp_infoModel_zero hsub e hε).2, fun g x hx hg ↦ ⟨bsp_isConsistent hsub e hε g hx hg,
    fun θ _ hθ hr ↦ ⟨bsp_limsup_regret hsub e hε g hx hg θ hθ hr,
      batchEndConstant_eq_of_regular hsub g hx hg θ hθ hr (hC θ hθ)⟩⟩⟩

/-- [INC-P012, Corollary `cor:linear`(iii)] `θ ∈ Θ_lin` is regular when, for every arm `c ≠ a`: if
some `v` in the closure of the set of mean vectors of `D` has `v_a = m⋆` and `v_c ≥ m⋆`, then some
`β ∈ D` has `⟨φ_a, β⟩ = m⋆` and `⟨φ_c, β⟩ > m⋆`. In particular every `θ ∈ Θ_lin` is regular when the
features have an intercept and `D` is the maximal domain. The hypothesis that `D` is non-empty is
not used; it is named `_hDn`. -/
theorem linear_isRegularIn {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (_hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    (∀ θ ∈ Θ,
      (∀ c, c ≠ Bandits.bestArm θ →
        (∃ v ∈ closure ((fun β b ↦ inner ℝ (φ b) β) '' D : Set (α → ℝ)),
          v (Bandits.bestArm θ) = ⨆ b, Incognita.BatchedBandits.meanVec θ b ∧
            ⨆ b, Incognita.BatchedBandits.meanVec θ b ≤ v c) →
        ∃ β ∈ D, inner ℝ (φ (Bandits.bestArm θ)) β = ⨆ b, Incognita.BatchedBandits.meanVec θ b ∧
          ⨆ b, Incognita.BatchedBandits.meanVec θ b < inner ℝ (φ c) β) →
      Incognita.BatchedBandits.IsRegularIn Θ θ) ∧
    ((∃ u : EuclideanSpace ℝ (Fin d), ∀ b, inner ℝ (φ b) u = (1 : ℝ)) →
      D = {β | ∀ b, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1} →
      ∀ θ ∈ Θ, Incognita.BatchedBandits.IsRegularIn Θ θ) := by
  subst hΘ
  refine ⟨fun θ hθ h ↦ ?_, fun ⟨u, hu⟩ hDmax θ hθ ↦
    isRegularIn_linearClass_of_intercept hu hDmax hθ⟩
  rw [show ⨆ c, meanVec θ c = meanVec θ (bestArm θ) from
    LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ] at h
  exact isRegularIn_linearClass hφ hDo hDc hD hθ h

end Incognita.P012
