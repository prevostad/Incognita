/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameChecks

/-! # P001, `prop:four`(c): the value is nondecreasing in the number of arms

The proof of the frozen statement `Incognita.Statements.P001.four_mono`, `V_K ≤ V_{K+1}`, from the
duplication of an arm [INC-P001, Lemma `lem:g-act`(iii)].

The `K + 1` arms are `Option α`, the extra arm being `none`. Fix an arm `k₀ : α`. The duplication
map `J : Ω^{(K+1)} → Ω^{(K)}` adds the coordinates of the arm `none` to those of the arm `k₀`:
`J(x', a')_k = (x'_{some k} + 1{k = k₀} x'_{none}, a'_{some k} + 1{k = k₀} a'_{none})`. It runs a
policy on `K + 1` arms on `K` arms, the arm `none` being a second copy of the arm `k₀`. Since a
proof pull request adds no definition, the lemmas take any map `Φ` with these coordinates
(hypotheses `hΦ₁`, `hΦ₂`), and the final theorem builds one.

## Main statements

* `martingale_map_of_martingale_comp`: a process `f` of the canonical space of `α` is a
  martingale under the image `Q'.map Φ` of a finite measure on the canonical space of `β` as soon
  as `f ∘ Φ` is a martingale under `Q'` and `Φ` reads the coordinates up to time `s` from those up
  to time `s`.
* `isLimitPolicy_map_dup`, `risk_map_dup` [INC-P001, Lemma `lem:g-act`(iii)]: the image of a limit
  policy `Q'` on `K + 1` arms by `J` is a limit policy on `K` arms, and
  `r^{(K)}(J_# Q', h) = r^{(K+1)}(Q', h')` with `h'_{some k} = h_k`, `h'_{none} = h_{k₀}`.
* `Incognita.P001.four_mono` [INC-P001, Proposition `prop:four`(c)]: `V_K ≤ V_{K+1}`.

The paper's proof (Step 3 of the proof of `prop:four`(c)) takes a minimax policy on `K + 1` arms;
the proof here takes any limit policy on `K + 1` arms and an infimum, so it needs no attainment
(Lemma `lem:g-min`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Duplication

variable {α : Type*} [Fintype α]

/-! ### Martingales under an image measure -/

/-- A process `f` of the canonical space of `α` is a martingale under the image `Q'.map Φ` of a
finite measure `Q'` on the canonical space of `β` when `f` is adapted, `f ∘ Φ` is a martingale
under `Q'`, and the coordinates of `Φ ω` at time `r ≤ s` are `𝓕_s`-measurable. -/
lemma martingale_map_of_martingale_comp {β : Type*} [Fintype β] {Q' : Measure (Omega β)}
    [IsFiniteMeasure Q'] {Φ : Omega β → Omega α} (hΦ : Measurable Φ)
    (hΦF : ∀ r s : I, r ≤ s → Measurable[filtration β s] fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r))
    {f : I → Omega α → ℝ} (hf : StronglyAdapted (filtration α) f)
    (hM : Martingale (fun t ω ↦ f t (Φ ω)) (filtration β) Q') :
    Martingale f (filtration α) (Q'.map Φ) :=
  martingale_map hΦ hf (fun t ↦ hM.integrable t) fun s _ hst _ hA ↦
    (hM.setIntegral_eq hst (measurableSet_preimage_of_coord (fun r hr ↦ hΦF r s hr) hA)).symm

/-! ### Duplication of an arm -/

variable [DecidableEq α] {Φ : Omega (Option α) → Omega α} {k₀ : α}

omit [Fintype α] in
/-- The coordinates of the duplication map at a time `r` are a continuous function of the
coordinates of its argument at the time `r`. -/
lemma coord_dup_eq
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0) (r : I) :
    (fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r)) =
      (fun p : (Option α → ℝ) × (Option α → ℝ) ↦
        ((fun k ↦ p.1 (some k) + if k = k₀ then p.1 none else 0),
          fun k ↦ p.2 (some k) + if k = k₀ then p.2 none else 0)) ∘
        fun ω : Omega (Option α) ↦ (ω.1 r, ω.2 r) := by
  funext ω
  ext k
  · exact hΦ₁ ω r k
  · exact hΦ₂ ω r k

omit [Fintype α] in
lemma continuous_dup :
    Continuous fun p : (Option α → ℝ) × (Option α → ℝ) ↦
      ((fun k ↦ p.1 (some k) + if k = k₀ then p.1 none else 0),
        fun k ↦ p.2 (some k) + if k = k₀ then p.2 none else 0) := by
  refine Continuous.prodMk (continuous_pi fun k ↦ ?_) (continuous_pi fun k ↦ ?_) <;>
    split_ifs <;> fun_prop

omit [Fintype α] in
/-- The duplication map is measurable. -/
lemma measurable_dup [Finite α]
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0) :
    Measurable Φ := by
  have h : ∀ r, Measurable fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r) := fun r ↦ by
    rw [coord_dup_eq hΦ₁ hΦ₂ r]
    exact continuous_dup.measurable.comp (measurable_coord (Option α) r)
  exact (ContinuousMap.measurable_iff_eval.2 fun t ↦ (h t).fst).prodMk
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ (h t).snd)

/-- The duplication map reads the coordinates up to time `s` from those up to time `s`. -/
lemma measurable_coord_dup
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0)
    (r s : I) (hrs : r ≤ s) :
    Measurable[filtration (Option α) s] fun ω ↦ ((Φ ω).1 r, (Φ ω).2 r) := by
  rw [coord_dup_eq hΦ₁ hΦ₂ r]
  have hr : Measurable[filtration (Option α) r] fun ω : Omega (Option α) ↦ (ω.1 r, ω.2 r) :=
    (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord (Option α) t).stronglyMeasurable) r).measurable
  exact continuous_dup.measurable.comp (hr.mono ((filtration (Option α)).mono hrs) le_rfl)

/-- The duplication map sends a pair `(X(0) = 0, τ ∈ 𝒜)` on `K + 1` arms to such a pair on `K`
arms. -/
lemma dup_mem_allocations
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0)
    {ω : Omega (Option α)} (hω : ω.1 0 = 0 ∧ ω.2 ∈ allocations (Option α)) :
    (Φ ω).1 0 = 0 ∧ (Φ ω).2 ∈ allocations α := by
  obtain ⟨hx, hmono, h0, hsum⟩ := hω
  refine ⟨funext fun k ↦ by simp [hΦ₁, hx], fun k s t hst ↦ ?_, funext fun k ↦ ?_, fun t ↦ ?_⟩
  · simp only [hΦ₂]
    exact add_le_add (hmono _ hst) (by split_ifs <;> simp [hmono _ hst])
  · simp [hΦ₂, h0]
  · simp only [hΦ₂, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hsum t, Fintype.sum_option]
    ring

/-- The coordinates of `J_# Q'` are martingales: under `Q'`, `X'_{some k} + 1{k = k₀} X'_{none}`
is a sum of martingales. -/
lemma martingale_dup {Q' : Measure (Omega (Option α))} (hQ' : IsLimitPolicy (Option α) Q')
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (k : α) : Martingale (fun t ω ↦ (Φ ω).1 t k) (filtration (Option α)) Q' := by
  simp only [hΦ₁]
  by_cases hk : k = k₀
  · subst k₀
    convert (hQ'.martingale (some k)).add (hQ'.martingale none) using 1
    funext t ω
    simp
  · simpa [hk] using hQ'.martingale (some k)

/-- The brackets of `J_# Q'`: under `Q'`, `X_k X_j - 1{k = j} τ_k` composed with `J` is a sum of
the martingales `X'_o X'_p - 1{o = p} τ'_o` of `Q'`, since `⟨X'_{some k}, X'_{none}⟩ = 0`. -/
lemma martingale_mul_dup {Q' : Measure (Omega (Option α))}
    (hQ' : IsLimitPolicy (Option α) Q')
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0)
    (k j : α) :
    Martingale (fun t ω ↦ (Φ ω).1 t k * (Φ ω).1 t j - if k = j then (Φ ω).2 t k else 0)
      (filtration (Option α)) Q' := by
  have M := hQ'.martingale_mul
  simp only [hΦ₁, hΦ₂]
  by_cases hk : k = k₀ <;> by_cases hj : j = k₀
  · subst k₀ j
    convert (((M (some k) (some k)).add (M (some k) none)).add (M none (some k))).add
      (M none none) using 1
    funext t ω
    simp only [ite_true, Pi.add_apply, reduceCtorEq, ite_false]
    ring
  · subst k₀
    convert (M (some k) (some j)).add (M none (some j)) using 1
    funext t ω
    simp [hj, Ne.symm hj]
    ring
  · subst k₀
    convert (M (some k) (some j)).add (M (some k) none) using 1
    funext t ω
    simp [hk]
    ring
  · simpa [hk, hj] using M (some k) (some j)

/-- [INC-P001, Lemma `lem:g-act`(iii), first claim] The image `J_# Q'` of a limit policy on
`K + 1` arms by the duplication map is a limit policy on `K` arms. -/
lemma isLimitPolicy_map_dup {Q' : Measure (Omega (Option α))}
    (hQ' : IsLimitPolicy (Option α) Q')
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0) :
    IsLimitPolicy α (Q'.map Φ) := by
  have hΦ := measurable_dup hΦ₁ hΦ₂
  have := hQ'.isProbabilityMeasure
  have hF := measurable_coord_dup hΦ₁ hΦ₂
  refine ⟨inferInstance, ?_, fun k ↦ ?_, fun k j ↦ ?_⟩
  · exact (ae_map_iff hΦ.aemeasurable (measurableSet_setOf_mem_allocations α)).2
      (hQ'.ae_mem.mono fun ω hω ↦ dup_mem_allocations hΦ₁ hΦ₂ hω)
  · exact martingale_map_of_martingale_comp hΦ hF
      (fun t ↦ stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) t)
      (martingale_dup hQ' hΦ₁ k)
  · refine martingale_map_of_martingale_comp hΦ hF (fun t ↦ ?_)
      (martingale_mul_dup hQ' hΦ₁ hΦ₂ k j)
    by_cases hkj : k = j
    · simpa [hkj] using
        stronglyMeasurable_comp_coord (g := fun p ↦ p.1 j * p.1 j - p.2 j) (by fun_prop) t
    · simpa [hkj] using
        stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k * p.1 j) (by fun_prop) t

omit [Fintype α] [DecidableEq α] in
/-- The instance `h'` on `K + 1` arms, `h'_{some k} = h_k`, `h'_{none} = h_{k₀}`, has the same best
mean as `h`. -/
lemma iSup_elim (h : α → ℝ) (k₀ : α) : (⨆ o : Option α, o.elim (h k₀) h) = ⨆ i, h i := by
  have : Set.range (fun o : Option α ↦ o.elim (h k₀) h) = Set.range h := by
    ext x
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact ⟨k₀, rfl⟩
      | some a => exact ⟨a, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
  simp only [iSup, this]

/-- [INC-P001, Lemma `lem:g-act`(iii), second claim] The risk of `J_# Q'` in the instance `h` on
`K` arms is the risk of `Q'` in the instance `h'` on `K + 1` arms, `h'_{some k} = h_k`,
`h'_{none} = h_{k₀}`. -/
lemma risk_map_dup (Q' : Measure (Omega (Option α)))
    (hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0)
    (hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0)
    (h : α → ℝ) :
    risk α (Q'.map Φ) h = risk (Option α) Q' (fun o ↦ o.elim (h k₀) h) := by
  rw [risk, lintegral_map (measurable_likelihood_mul_loss h) (measurable_dup hΦ₁ hΦ₂), risk]
  refine lintegral_congr fun ω ↦ ?_
  have hl : likelihood α h (Φ ω) = likelihood (Option α) (fun o ↦ o.elim (h k₀) h) ω := by
    simp only [likelihood, hΦ₁, hΦ₂, Fintype.sum_option, Option.elim]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have hg : loss α h (Φ ω) = loss (Option α) (fun o ↦ o.elim (h k₀) h) ω := by
    rw [loss, loss, iSup_elim]
    simp only [hΦ₂, Fintype.sum_option, Option.elim]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  rw [hl, hg]

end Duplication

/-- [INC-P001, Proposition `prop:four`(c), monotonicity] For every `K ≥ 2`, `V_K ≤ V_{K+1}`: the
`K + 1` arms are `Option α`. Every limit policy `Q'` on `K + 1` arms gives, by duplication of an arm
`k₀` (`isLimitPolicy_map_dup`, `risk_map_dup`), a limit policy on `K` arms whose risk in every
instance `h` is a risk of `Q'`, so `V_K ≤ sup_h r(J_# Q', h) ≤ sup_{h'} r(Q', h')`. -/
theorem four_mono {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.value α ≤
      Incognita.StochasticBandits.LimitGame.value (Option α) := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty α)
  let L : C(Option α → ℝ, α → ℝ) :=
    ⟨fun v k ↦ v (some k) + if k = k₀ then v none else 0, by
      refine continuous_pi fun k ↦ ?_
      split_ifs <;> fun_prop⟩
  let Φ : Omega (Option α) → Omega α := fun ω ↦ (L.comp ω.1, L.comp ω.2)
  have hΦ₁ : ∀ ω t k, (Φ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0 :=
    fun _ _ _ ↦ rfl
  have hΦ₂ : ∀ ω t k, (Φ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0 :=
    fun _ _ _ ↦ rfl
  refine le_iInf₂ fun Q' hQ' ↦ ?_
  refine iInf₂_le_of_le (Q'.map Φ) (isLimitPolicy_map_dup hQ' hΦ₁ hΦ₂) (iSup_le fun h ↦ ?_)
  rw [risk_map_dup Q' hΦ₁ hΦ₂ h]
  exact le_iSup (risk (Option α) Q') _

end Incognita.P001
