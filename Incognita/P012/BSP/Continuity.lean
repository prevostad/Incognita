/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.Bernoulli
public import Incognita.P012.BSP.Allocation
public import LMLExplore.Topology.Semicontinuity.ENNReal
public import Mathlib.Topology.Ultrafilter

/-! # P012, Lemma `lem:bsp-continuity`: the allocation is continuous at a regular instance

Proof of the frozen statement `Incognita.Statements.P012.bsp_allocation_continuity`
[INC-P012, Lemma `lem:bsp-continuity`].

The paper argues by contradiction along subsequences. Here the same compactness is used through
filters: `eventually_forall_localAlternatives` reduces a property of all the localised alternatives
of `(ϑ, ρ)` near `(m, 0)` to the points `u` of the closure of their means with `u_a = m_a`, which
regularity puts in the closure of the means of `Λ(θ)`. Item (ii) then follows from the joint lower
semicontinuity of `kl` (LMLExplore's `lowerSemicontinuous_klBer`), and item (iii) is the convergence
`tendsto_allocation`: every cluster point of the allocations is a minimiser at `(m, 0)`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Finset
open Incognita.BatchedBandits Incognita.BatchedBandits.BSP
open LMLExplore (klBer)

open scoped ENNReal Topology

namespace Incognita.P012

section Lemmas

variable {α : Type*}

/-- A property that holds near `(m, 0)` holds on a box around `(m, 0)`, as small as we want. -/
lemma exists_radius [Finite α] {m : α → ℝ} {R : (α → ℝ) → ℝ → Prop}
    (h : ∀ᶠ z in 𝓝 (m, (0 : ℝ)), R z.1 z.2) {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ, (∀ b, |v b - m b| ≤ δ₀) →
      ∀ ρ ∈ Set.Icc 0 δ₀, R v ρ := by
  have := Fintype.ofFinite α
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hmin : 0 < min r d₀ := lt_min hr hd₀
  refine ⟨min r d₀ / 2, ⟨half_pos hmin, by linarith [min_le_right r d₀]⟩, fun v hv ρ hρ ↦ ?_⟩
  have hlt : min r d₀ / 2 < r := by linarith [min_le_left r d₀]
  refine hball (y := (v, ρ)) (max_lt ((dist_pi_lt_iff hr).2 fun b ↦ ?_) ?_)
  · exact (hv b).trans_lt hlt
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
    exact hρ.2.trans_lt hlt

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Θ : Set (Kernel α ℝ)} {m η : α → ℝ} {a : α} {σ : ℝ}

/-- The closure of the means of a class of Bernoulli instances is in `[0, 1]^α`. -/
lemma closure_meanVec_subset (hΘ : Θ ⊆ bernoulliClass α) :
    closure (meanVec '' {l | l ∈ Θ ∧ bestArm l ≠ a}) ⊆ Set.Icc 0 1 := by
  refine closure_minimal ?_ isClosed_Icc
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨fun b ↦ (meanVec_mem_Ioo (hΘ hl.1) b).1.le, fun b ↦ (meanVec_mem_Ioo (hΘ hl.1) b).2.le⟩

/-- **Localised alternatives near `(m, 0)`** [INC-P012, proof of Lemma `lem:bsp-continuity`]: a
property that holds near `(m, u)`, for every `u` with `u_a = m_a` in the closure of the means of the
instances of `Θ` with another optimal arm than `a`, holds at `(ϑ, μ(λ))` for every
`λ ∈ Λ_ρ(ϑ, a)`, when `(ϑ, ρ)` is near `(m, 0)`. -/
lemma eventually_forall_localAlternatives (hΘ : Θ ⊆ bernoulliClass α)
    {Q : (α → ℝ) → (α → ℝ) → Prop}
    (hQ : ∀ u ∈ closure (meanVec '' {l | l ∈ Θ ∧ bestArm l ≠ a}), u a = m a →
      ∀ᶠ z in 𝓝 (m, u), Q z.1 z.2) :
    ∀ᶠ z in 𝓝 (m, (0 : ℝ)), ∀ l ∈ localAlternatives Θ z.1 a z.2, Q z.1 (meanVec l) := by
  have hS := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_meanVec_subset (a := a) hΘ)
  have key := hS.eventually_forall_of_forall_eventually (x₀ := (m, (0 : ℝ)))
    (P := fun z u ↦ |u a - z.1 a| ≤ z.2 → Q z.1 u) fun u hu ↦ ?_
  · filter_upwards [key] with z hz l hl
    exact hz _ (subset_closure ⟨l, ⟨hl.1, hl.2.1⟩, rfl⟩) hl.2.2
  by_cases hua : u a = m a
  · have ht : Tendsto (fun z : ((α → ℝ) × ℝ) × (α → ℝ) ↦ (z.1.1, z.2)) (𝓝 ((m, 0), u))
        (𝓝 (m, u)) := Continuous.tendsto (by fun_prop) _
    exact (ht.eventually (hQ u hu hua)).mono fun z hz _ ↦ hz
  · have hopen : IsOpen {z : ((α → ℝ) × ℝ) × (α → ℝ) | z.1.2 < |z.2 a - z.1.1 a|} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [hopen.mem_nhds (x := ((m, 0), u)) (abs_pos.2 (sub_ne_zero.2 hua))]
      with z hz hle
    exact absurd hle (not_le.2 hz)

/-- [INC-P012, Lemma `lem:bsp-continuity`(i)] If a regular instance `θ` has no confusing instance,
there is no localised alternative near `(μ(θ), 0)`. -/
lemma eventually_localAlternatives_eq_empty (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ}
    (hr : IsRegularIn Θ θ) (hΛ : confusing Θ θ = ∅) :
    ∀ᶠ z in 𝓝 (meanVec θ, (0 : ℝ)), localAlternatives Θ z.1 (bestArm θ) z.2 = ∅ := by
  have h := eventually_forall_localAlternatives (m := meanVec θ) (a := bestArm θ) hΘ
    (Q := fun _ _ ↦ False) fun u hu hua ↦ by
      have := hr ⟨hu, hua.trans
        (LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ).symm⟩
      simp [hΛ] at this
  exact h.mono fun z hz ↦ Set.eq_empty_of_forall_notMem hz

variable [DecidableEq α]

/-- **The constraints of `Λ(θ)` at its closure** [INC-P012, proof of Lemma `lem:bsp-continuity`,
Step 2]: a feasible allocation at `(μ(θ), 0)` satisfies the constraint of every limit `u` of means
of confusing instances. A term `η_b kl(m_b, u_b)` with `η_b > 0` is infinite or continuous at
`u_b`. -/
lemma one_le_sum_of_mem_closure (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ} (hθ : θ ∈ Θ)
    (hη : η ∈ feasible Θ (meanVec θ) (bestArm θ) 0) {u : α → ℝ} (hu01 : u ∈ Set.Icc 0 1)
    (hu : u ∈ closure (meanVec '' confusing Θ θ)) :
    1 ≤ ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (meanVec θ b) (u b) := by
  by_contra! hlt
  have hcont : ContinuousAt (fun w : α → ℝ ↦
      ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (meanVec θ b) (w b)) u := by
    refine tendsto_finsetSum _ fun b hb ↦ ?_
    have hm := meanVec_mem_Ioo (hΘ hθ) b
    have hne := (ENNReal.sum_ne_top.1 (hlt.trans ENNReal.one_lt_top).ne) b hb
    rcases eq_or_ne (ENNReal.ofReal (η b)) 0 with h0 | h0
    · simp only [h0, zero_mul]
      exact tendsto_const_nhds
    have hkl : klBer (meanVec θ b) (u b) ≠ ∞ := fun h ↦ hne (by rw [h, ENNReal.mul_top h0])
    have hub := (LMLExplore.klBer_ne_top_iff (Set.Ioo_subset_Icc_self hm)
      ⟨hu01.1 b, hu01.2 b⟩).1 hkl
    have hub' : u b ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(hu01.1 b).lt_of_ne fun h ↦ hm.1.ne' (hub.1 h.symm),
        (hu01.2 b).lt_of_ne fun h ↦ hm.2.ne (hub.2 h)⟩
    have hk : ContinuousAt (klBer (meanVec θ b)) (u b) :=
      (klBer_continuousOn_monotone hm).1.continuousAt (Ioo_mem_nhds hub'.1 hub'.2)
    exact ENNReal.Tendsto.const_mul (hk.tendsto.comp (continuous_apply b).continuousAt)
      (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨_, ⟨l, hl, rfl⟩, h⟩ := ((mem_closure_iff_frequently.1 hu).and_eventually
    (hcont.eventually_lt continuousAt_const hlt)).exists
  exact absurd (hη.2.2 l (confusing_subset_localAlternatives Θ θ hl)) (not_le.2 h)

/-- [INC-P012, Lemma `lem:bsp-continuity`(ii)] At a regular instance `θ`, a feasible allocation at
`(μ(θ), 0)` satisfies the constraints of `Λ_ρ(ϑ, a)` up to any factor `c < 1` when `(ϑ, ρ)` is near
`(μ(θ), 0)`. -/
lemma eventually_lt_sum_localAlternatives (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ}
    (hθ : θ ∈ Θ) (hr : IsRegularIn Θ θ) (hη : η ∈ feasible Θ (meanVec θ) (bestArm θ) 0) {c : ℝ}
    (hc : c < 1) :
    ∀ᶠ z in 𝓝 (meanVec θ, (0 : ℝ)), ∀ l ∈ localAlternatives Θ z.1 (bestArm θ) z.2,
      ENNReal.ofReal c <
        ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (z.1 b) (meanVec l b) := by
  refine eventually_forall_localAlternatives hΘ (Q := fun v u ↦ ENNReal.ofReal c <
    ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (v b) (u b)) fun u hu hua ↦ ?_
  have hlsc : LowerSemicontinuous fun z : (α → ℝ) × (α → ℝ) ↦
      ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (z.1 b) (z.2 b) :=
    lowerSemicontinuous_sum fun b _ ↦ LowerSemicontinuous.ennreal_const_mul
      (LMLExplore.lowerSemicontinuous_klBer.comp
        (g := fun z : (α → ℝ) × (α → ℝ) ↦ (z.1 b, z.2 b)) (by fun_prop)) ENNReal.ofReal_ne_top
  refine hlsc (meanVec θ, u) _ ((ENNReal.ofReal_lt_one.2 hc).trans_le ?_)
  exact one_le_sum_of_mem_closure hΘ hθ hη (closure_meanVec_subset hΘ hu)
    (hr ⟨hu, hua.trans (LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ).symm⟩)

/-- [INC-P012, proof of Lemma `lem:bsp-continuity`, Step 3] For `s > 1`, the allocation `s η⋆` is
feasible at `(ϑ, ρ)` near `(μ(θ), 0)`. -/
lemma eventually_smul_mem_feasible (hΘ : Θ ⊆ bernoulliClass α) {θ : Kernel α ℝ} (hθ : θ ∈ Θ)
    (hr : IsRegularIn Θ θ) (hη : η ∈ feasible Θ (meanVec θ) (bestArm θ) 0) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ z in 𝓝 (meanVec θ, (0 : ℝ)), s • η ∈ feasible Θ z.1 (bestArm θ) z.2 := by
  have hs0 : 0 < s := one_pos.trans hs
  filter_upwards [eventually_lt_sum_localAlternatives hΘ hθ hr hη (inv_lt_one_of_one_lt₀ hs)]
    with z hz
  refine (mem_feasible_iff hΘ).2 ⟨fun b ↦ mul_nonneg hs0.le (hη.1 b), by simp [hη.2.1],
    fun l hl ↦ ?_⟩
  have h := hz l hl
  rw [sum_ofReal_mul_klBer hη.1 (hΘ hl.1), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity),
    inv_lt_iff_one_lt_mul₀' hs0, mul_sum] at h
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h.le

/-- [INC-P012, proof of Lemma `lem:bsp-continuity`, Step 3, a feasible limit] A limit of feasible
allocations at `(ϑ, ρ) → (m, 0)` with `|ϑ_a - m_a| ≤ ρ / 2` is feasible at `(m, 0)`. -/
lemma mem_feasible_of_tendsto (hΘ : Θ ⊆ bernoulliClass α) {F : Filter ((α → ℝ) × ℝ)} [F.NeBot]
    (hF : F ≤ 𝓝 (m, 0)) (hFa : ∀ᶠ z in F, |z.1 a - m a| ≤ 1 / 2 * z.2)
    {f : (α → ℝ) × ℝ → α → ℝ} (hf : ∀ᶠ z in F, f z ∈ feasible Θ z.1 a z.2)
    (hη : Tendsto f F (𝓝 η)) : η ∈ feasible Θ m a 0 := by
  have hηb (b : α) : Tendsto (fun z ↦ f z b) F (𝓝 (η b)) := tendsto_pi_nhds.1 hη b
  refine (mem_feasible_iff hΘ).2 ⟨fun b ↦ ge_of_tendsto (hηb b) (hf.mono fun z hz ↦ hz.1 b),
    tendsto_nhds_unique_of_eventuallyEq (hηb a) tendsto_const_nhds (hf.mono fun z hz ↦ hz.2.1),
    fun l hl ↦ ?_⟩
  have hla : meanVec l a = m a := sub_eq_zero.1 (abs_nonpos_iff.1 hl.2.2)
  have hlim : Tendsto (fun z : (α → ℝ) × ℝ ↦
      ∑ b ∈ univ.erase a, f z b * (klBer (z.1 b) (meanVec l b)).toReal) F
      (𝓝 (∑ b ∈ univ.erase a, η b * (klBer (m b) (meanVec l b)).toReal)) := by
    refine tendsto_finsetSum _ fun b _ ↦ (hηb b).mul ?_
    have hlb := meanVec_mem_Ioo (hΘ hl.1) b
    have hv : Tendsto (fun z : (α → ℝ) × ℝ ↦ z.1 b) F (𝓝 (m b)) :=
      (((continuous_apply b).comp continuous_fst).tendsto (m, (0 : ℝ))).mono_left hF
    exact (ENNReal.tendsto_toReal (LMLExplore.klBer_ne_top hlb)).comp
      (((LMLExplore.continuous_klBer_left hlb).tendsto _).comp hv)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hf, hFa] with z hz hza
  refine ((mem_feasible_iff hΘ).1 hz).2.2 l ⟨hl.1, hl.2.1, ?_⟩
  rw [hla, abs_sub_comm]
  linarith [(abs_nonneg _).trans hza]

/-- **The allocation is continuous at a regular instance** [INC-P012, Lemma
`lem:bsp-continuity`(iii)]: `η_σ(ϑ, a, ρ) → η_σ(μ(θ), a, 0)` as `(ϑ, ρ) → (μ(θ), 0)` with
`ϑ ∈ (0, 1)^α` and `|ϑ_a - m_a| ≤ ρ / 2`. -/
lemma tendsto_allocation [Nontrivial α] (hΘ : Θ ⊆ bernoulliClass α) (hσ : 0 < σ) {θ : Kernel α ℝ}
    (hθ : θ ∈ Θ) (hr : IsRegularIn Θ θ) :
    Tendsto (fun z : (α → ℝ) × ℝ ↦ allocation Θ σ z.1 (bestArm θ) z.2)
      (𝓝 (meanVec θ, 0) ⊓ 𝓟 {z | (∀ b, z.1 b ∈ Set.Ioo (0 : ℝ) 1) ∧
        |z.1 (bestArm θ) - meanVec θ (bestArm θ)| ≤ 1 / 2 * z.2})
      (𝓝 (allocation Θ σ (meanVec θ) (bestArm θ) 0)) := by
  set a := bestArm θ
  set m := meanVec θ
  set F := 𝓝 (m, (0 : ℝ)) ⊓ 𝓟 {z | (∀ b, z.1 b ∈ Set.Ioo (0 : ℝ) 1) ∧ |z.1 a - m a| ≤ 1 / 2 * z.2}
  have hF : F ≤ 𝓝 (m, 0) := inf_le_left
  have hFP : ∀ᶠ z in F, (∀ b, z.1 b ∈ Set.Ioo (0 : ℝ) 1) ∧ |z.1 a - m a| ≤ 1 / 2 * z.2 :=
    mem_inf_of_right (mem_principal_self _)
  have hlt (b : α) (hb : b ≠ a) : m b < m a := meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  obtain ⟨hη, hmin, huniq⟩ := allocation_spec hΘ hσ hlt (feasible_meanVec_nonempty hΘ hθ)
  set η := allocation Θ σ m a 0
  -- the gaps stay above `Δ / 2` and the radius below `Δ / 4`
  set Δ := ⨅ b : {b // b ≠ a}, (m a - m b)
  have hΔ : 0 < Δ := iInf_sub_pos hlt
  have hgap : ∀ᶠ z in F, (∀ b, b ≠ a → Δ / 2 ≤ z.1 a - z.1 b) ∧ z.2 < Δ / 2 / 2 := by
    refine hF (Filter.Eventually.and (eventually_all.2 fun b ↦ ?_) ?_)
    · by_cases hb : b = a
      · exact Eventually.of_forall fun z h ↦ absurd hb h
      · have hc : Continuous fun z : (α → ℝ) × ℝ ↦ z.1 a - z.1 b := by fun_prop
        have hb' : Δ / 2 < m a - m b := (half_lt_self hΔ).trans_le (iInf_sub_le hb)
        exact ((hc.tendsto (m, 0)).eventually_const_lt hb').mono fun z hz _ ↦ hz.le
    · exact (continuous_snd.tendsto (m, (0 : ℝ))).eventually_lt_const (half_pos (half_pos hΔ))
  have hspec : ∀ᶠ z in F, allocation Θ σ z.1 a z.2 ∈ feasible Θ z.1 a z.2 ∧
      IsMinOn (objective σ z.1 a) (feasible Θ z.1 a z.2) (allocation Θ σ z.1 a z.2) := by
    filter_upwards [hFP, hgap] with z hz hz'
    have h := allocation_spec hΘ hσ (fun b hb ↦ by linarith [hz'.1 b hb])
      (feasible_nonempty hΘ hz.1 (half_pos hΔ) hz'.1 hz'.2)
    exact ⟨h.1, h.2.1⟩
  -- the objective of the allocation is at most that of `s η⋆`
  have hupper {s : ℝ} (hs : 1 < s) : ∀ᶠ z in F,
      objective σ z.1 a (allocation Θ σ z.1 a z.2) ≤ objective σ z.1 a (s • η) := by
    filter_upwards [hspec, hF (eventually_smul_mem_feasible hΘ hθ hr hη hs)] with z hz hz'
    exact hz.2 hz'
  have hobj (s : ℝ) : Tendsto (fun z : (α → ℝ) × ℝ ↦ objective σ z.1 a (s • η)) F
      (𝓝 (objective σ m a (s • η))) :=
    (((continuous_objective hσ a).comp
      (continuous_fst.prodMk continuous_const)).tendsto (m, (0 : ℝ))).mono_left hF
  -- the allocations stay in a compact set
  set M := objective σ m a ((2 : ℝ) • η) + 1
  have hbox : ∀ᶠ z in F, allocation Θ σ z.1 a z.2 ∈
      Set.Icc (0 : α → ℝ) fun _ ↦ (1 + M) / (Δ / 2) := by
    filter_upwards [hspec, hgap, hupper one_lt_two,
      (hobj 2).eventually_lt_const (lt_add_one _)] with z hz hz' hz2 hz3
    refine ⟨hz.1.1, fun b ↦ ?_⟩
    have hzlt (b : α) (hb : b ≠ a) : z.1 b < z.1 a := by linarith [hz'.1 b hb]
    have hz4 (b : α) (hb : b ≠ a) := mul_sub_le_one_add_objective hσ hz.1.1 hzlt hb
    rw [le_div_iff₀ (half_pos hΔ)]
    rcases eq_or_ne b a with rfl | hb
    · obtain ⟨c, hc⟩ := exists_ne a
      have := hz4 c hc
      have := mul_nonneg (hz.1.1 c) ((half_pos hΔ).le.trans (hz'.1 c hc))
      rw [hz.1.2.1, zero_mul]
      linarith
    · have := mul_le_mul_of_nonneg_left (hz'.1 b hb) (hz.1.1 b)
      linarith [hz4 b hb]
  -- a cluster point is a minimiser at `(m, 0)`
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbox fun x _ hx ↦ ?_
  obtain ⟨U, hU, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hx
  have hxmem : x ∈ feasible Θ m a 0 := mem_feasible_of_tendsto hΘ (hU.trans hF)
    (hU (hFP.mono fun z hz ↦ hz.2)) (hU (hspec.mono fun z hz ↦ hz.1)) hUx
  have hfst : Tendsto (fun z : (α → ℝ) × ℝ ↦ z.1) U (𝓝 m) :=
    (continuous_fst.tendsto (m, (0 : ℝ))).mono_left (hU.trans hF)
  have hxs {s : ℝ} (hs : 1 < s) : objective σ m a x ≤ objective σ m a (s • η) :=
    le_of_tendsto_of_tendsto (((continuous_objective hσ a).tendsto (m, x)).comp
      (hfst.prodMk_nhds hUx)) ((hobj s).mono_left hU) (hU (hupper hs))
  have hx1 : objective σ m a x ≤ objective σ m a η := by
    have hc : Continuous fun s : ℝ ↦ objective σ m a (s • η) :=
      (continuous_objective hσ a).comp (by fun_prop : Continuous fun s : ℝ ↦ (m, s • η))
    have h1 := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rw [one_smul] at h1
    exact ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s hs ↦ hxs hs)
  exact huniq x hxmem fun y hy ↦ hx1.trans (hmin hy)

end Lemmas

/-- [INC-P012, Lemma `lem:bsp-continuity`] Let `θ ∈ Θ ⊆ Θ_B` be regular, `a = a⋆(θ)`, `m = μ(θ)`,
`Δ = min_{b ≠ a} (m_a - m_b)`, `η⋆ = η_σ(m, a, 0)` and
`d_0 = min(Δ/4, min_b m_b/2, min_b (1 - m_b)/2)`. Then `Δ > 0`, `d_0 > 0`, and:
(i) if `Λ(θ) = ∅`, there is `δ_0 ∈ (0, d_0)` such that `Λ_ρ(ϑ, a) = ∅` and `η_σ(ϑ, a, ρ) = 0`
whenever `max_b |ϑ_b - m_b| ≤ δ_0` and `ρ ∈ [0, δ_0]`;
(ii) for every `γ ∈ (0, 1)`, there is `δ_0 ∈ (0, d_0)` such that, for `ϑ ∈ (0, 1)^α` with
`max_b |ϑ_b - m_b| ≤ δ_0` and `ρ ∈ [0, δ_0]`,
`inf_{λ ∈ Λ_ρ(ϑ, a)} ∑_{b ≠ a} η⋆_b kl(ϑ_b, m_b(λ)) ≥ 1 - γ`;
(iii) for every `δ_1 > 0`, there is `δ_0 ∈ (0, d_0)` such that, for such `ϑ` and `ρ` with moreover
`|ϑ_a - m_a| ≤ ρ/2`, `|η_{σ,b}(ϑ, a, ρ) - η⋆_b| ≤ δ_1` for every `b ≠ a`. -/
theorem bsp_allocation_continuity {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ}
    (hσ : σ = Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ) (hr : Incognita.BatchedBandits.IsRegularIn Θ θ)
    {a : α} (ha : a = Bandits.bestArm θ) {m : α → ℝ} (hm : m = Incognita.BatchedBandits.meanVec θ)
    {Δ : ℝ} (hΔ : Δ = ⨅ b : {b // b ≠ a}, (m a - m b)) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ σ m a 0) {d₀ : ℝ}
    (hd₀ : d₀ = min (Δ / 4) (min (⨅ b, m b / 2) (⨅ b, (1 - m b) / 2))) :
    (0 < Δ ∧ 0 < d₀) ∧
      (Incognita.BatchedBandits.confusing Θ θ = ∅ → ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ = ∅ ∧
            Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ = 0) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          ENNReal.ofReal (1 - γ) ≤ ⨅ l ∈ Incognita.BatchedBandits.BSP.localAlternatives Θ v a ρ,
            ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (η b) *
              LMLExplore.klBer (v b) (Incognita.BatchedBandits.meanVec l b)) ∧
      ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ₀ ∈ Set.Ioo 0 d₀, ∀ v : α → ℝ,
        (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) → (∀ b, |v b - m b| ≤ δ₀) → ∀ ρ ∈ Set.Icc 0 δ₀,
          |v a - m a| ≤ 1 / 2 * ρ →
            ∀ b, b ≠ a → |Incognita.BatchedBandits.BSP.allocation Θ σ v a ρ b - η b| ≤ δ₁ := by
  subst ha hm
  have hσ0 : 0 < σ := hσ ▸ exponent_pos hε.1
  have hlt (b : α) (hb : b ≠ bestArm θ) : meanVec θ b < meanVec θ (bestArm θ) :=
    meanVec_lt_bestArm_of_mem_bernoulliClass (hΘ hθ) hb
  have hΔ0 : 0 < Δ := hΔ ▸ iInf_sub_pos hlt
  have hm (b : α) := meanVec_mem_Ioo (hΘ hθ) b
  have hd0 : 0 < d₀ := by
    rw [hd₀]
    exact lt_min (by linarith) (lt_min (Finite.lt_ciInf_iff.2 fun b ↦ half_pos (hm b).1)
      (Finite.lt_ciInf_iff.2 fun b ↦ half_pos (sub_pos.2 (hm b).2)))
  have hmem := (allocation_spec hΘ hσ0 hlt (feasible_meanVec_nonempty hΘ hθ)).1
  rw [← hη] at hmem
  refine ⟨⟨hΔ0, hd0⟩, fun hΛ ↦ ?_, fun γ hγ ↦ ?_, fun δ₁ hδ₁ ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, h⟩ := exists_radius (m := meanVec θ)
      (R := fun v ρ ↦ localAlternatives Θ v (bestArm θ) ρ = ∅)
      (eventually_localAlternatives_eq_empty hΘ hr hΛ) hd0
    refine ⟨δ₀, hδ₀, fun v hv ρ hρ ↦ ⟨h v hv ρ hρ, allocation_eq_zero hΘ hσ0 (fun b hb ↦ ?_)
      (h v hv ρ hρ)⟩⟩
    have h1 : d₀ ≤ Δ / 4 := hd₀ ▸ min_le_left _ _
    have h2 : Δ ≤ meanVec θ (bestArm θ) - meanVec θ b := hΔ ▸ iInf_sub_le hb
    linarith [hδ₀.2, (abs_le.1 (hv b)).2, (abs_le.1 (hv (bestArm θ))).1]
  · have hc : 1 - γ < 1 := by linarith [hγ.1]
    obtain ⟨δ₀, hδ₀, h⟩ := exists_radius (m := meanVec θ)
      (R := fun v ρ ↦ ∀ l ∈ localAlternatives Θ v (bestArm θ) ρ, ENNReal.ofReal (1 - γ) <
        ∑ b ∈ univ.erase (bestArm θ), ENNReal.ofReal (η b) * klBer (v b) (meanVec l b))
      (eventually_lt_sum_localAlternatives hΘ hθ hr hmem hc) hd0
    exact ⟨δ₀, hδ₀, fun v _ hv ρ hρ ↦ le_iInf₂ fun l hl ↦ (h v hv ρ hρ l hl).le⟩
  · have h := (tendsto_pi_nhds.1 (tendsto_allocation hΘ hσ0 hθ hr))
    have h' := eventually_all.2 fun b ↦ (Metric.tendsto_nhds.1 (h b)) δ₁ hδ₁
    obtain ⟨δ₀, hδ₀, h⟩ := exists_radius (R := fun v ρ ↦ ((∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) ∧
      |v (bestArm θ) - meanVec θ (bestArm θ)| ≤ 1 / 2 * ρ) → ∀ b,
        dist (allocation Θ σ v (bestArm θ) ρ b) (allocation Θ σ (meanVec θ) (bestArm θ) 0 b) < δ₁)
      (eventually_inf_principal.1 h') hd0
    exact ⟨δ₀, hδ₀, fun v hv01 hv ρ hρ hva b _ ↦ hη ▸ (h v hv ρ hρ ⟨hv01, hva⟩ b).le⟩

end Incognita.P012
