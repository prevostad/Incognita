/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P011.Exact

/-! # P011, `lem:diagonal`: the diagonal construction

[INC-P011, Lemma `lem:diagonal`]: let `x > 1`, `γ > 0` and `φ` a profile whose values at the batch
ends have `liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ` on every grid of `𝒢_x`. Then every prefix is
extended by an eventually exact grid of `𝒢_x` on which `liminf_t φ_g(t) / log t > x γ`.

The proof is that of the paper, by contradiction. One stage (`diagonal_stage`, Step 1): from a
prefix `q`, the exact continuation `E_x(q)` has a late low round `u`, which becomes the last end
of a longer prefix `q'`; the ratio of that end is at least `x (1 - η) / (1 + η)` (the paper's
`(1 - δ_k) x² / (x + δ_k)`, with the tolerance written `η`), and the low value at `u` holds for
every grid extending `q'` (property (b) of a profile). Iterating the stages with `η_k = 1/(k+2)`
gives nested prefixes (Step 2), whose union is a grid `Γ` of `𝒢_x` (Step 3) with infinitely many
low batch ends (Step 4), against the hypothesis (Step 5).

## Main statements

* `Incognita.P011.diagonal_stage`: one stage of the construction.
* `Incognita.P011.diagonal`: the frozen statement `Incognita.Statements.P011.diagonal`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Incognita.P011

open Incognita.BatchedBandits

/-- [INC-P011, proof of Lemma `lem:diagonal`, Step 1] One stage. Let `x > 1`, `γ > 0`,
`η ∈ (0, 1)`, `φ` a profile with `liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ` on every grid of `𝒢_x`, and
`q` a prefix such that every eventually exact grid of `𝒢_x` extending `q` has
`liminf_t φ_g(t) / log t ≤ x γ`. Then there is a longer prefix `q'` extending `q` whose new ends
have ratios in `[x (1 - η) / (1 + η), x + log 2 / log t_(j-1)]`, and whose last end `u` has
`φ_g(u) ≤ x γ (1 + η) log u` on every grid `g` extending `q'`. -/
lemma diagonal_stage {K : ℕ} {x γ η : ℝ} (hx : 1 < x) (hγ : 0 < γ) (hη0 : 0 < η) (hη1 : η < 1)
    {φ : Grid K → ℕ → ℝ} (hφ : IsProfile φ)
    (hends : ∀ g : Grid K, Tendsto g.ratio atTop (𝓝 x) →
      ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ))
    (q : GridPrefix K)
    (habs : ∀ g : Grid K, Tendsto g.ratio atTop (𝓝 x) → g.IsEventuallyExact x → g.Extends q →
      ∀ c > x * γ, ∃ᶠ t : ℕ in atTop, φ g t / Real.log t ≤ c) :
    ∃ q' : GridPrefix K, q.len < q'.len ∧ (∀ j, 1 ≤ j → j ≤ q.len → q'.t j = q.t j) ∧
      (∀ j, q.len < j → j ≤ q'.len →
        x * (1 - η) / (1 + η) ≤ Real.log (q'.t j) / Real.log (q'.t (j - 1)) ∧
        Real.log (q'.t j) / Real.log (q'.t (j - 1)) ≤
          x + Real.log 2 / Real.log (q'.t (j - 1))) ∧
      ∀ g : Grid K, g.Extends q' →
        φ g (q'.t q'.len) ≤ x * γ * (1 + η) * Real.log (q'.t q'.len) := by
  obtain ⟨ĝ, -, hĝq, hstep, hĝx, hĝe⟩ := exact_continuation hx q
  have hx0 : 0 < x := one_pos.trans hx
  have hxγ : 0 < x * γ := mul_pos hx0 hγ
  -- the batch ends of `ĝ` are high from `ℓ₁` on, and `ĝ` has low rounds beyond any bound
  obtain ⟨ℓ₁, hℓ₁⟩ := eventually_atTop.1 (hends ĝ hĝx (x ^ 2 * γ * (1 - η))
    (by nlinarith [mul_pos (mul_pos hx0 hx0) hγ]))
  obtain ⟨u, hu, hφu⟩ := frequently_atTop.1
    (habs ĝ hĝx hĝe hĝq (x * γ * (1 + η)) (by nlinarith)) (ĝ.t (q.len + ℓ₁) + 1)
  -- the batch `ℓ + 1` of `u` in `ĝ`: `t_ℓ < u ≤ t_(ℓ+1)`, with `ℓ ≥ q.len + ℓ₁`
  set ℓ := ĝ.batchOf (u - 1) - 1 with hℓdef
  have hb := ĝ.one_le_batchOf (u - 1)
  obtain ⟨h1, h2⟩ := ĝ.batchOf_eq_iff.1 (show ĝ.batchOf (u - 1) = ℓ + 1 by omega)
  have hℓ : q.len + ℓ₁ ≤ ℓ := by
    by_contra hlt
    have := ĝ.strictMono.monotone (show ℓ + 1 ≤ q.len + ℓ₁ by omega)
    omega
  have hℓ1 : 1 ≤ ℓ := q.one_le_len.trans (by omega)
  have hu2 : 2 ≤ u := by have := ĝ.two_le_t hℓ1; omega
  have hlogu : 0 < Real.log u := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have hlogℓ : 0 < Real.log (ĝ.t ℓ) := ĝ.logEnd_pos hℓ1
  have hφu' : φ ĝ u ≤ x * γ * (1 + η) * Real.log u := (div_le_iff₀ hlogu).1 hφu
  -- the new prefix `(t_1, …, t_ℓ, u)`
  let q' : GridPrefix K :=
    { len := ℓ + 1
      t := fun j ↦ if j ≤ ℓ then ĝ.t j else u
      one_le_len := by omega
      le_t_one := by simp only [hℓ1, ite_true]; exact ĝ.le_t_one
      lt_succ := fun j hj hjl ↦ by
        by_cases hj1 : j + 1 ≤ ℓ
        · simp only [show j ≤ ℓ by omega, hj1, ite_true]
          exact ĝ.strictMono (Nat.lt_succ_self j)
        · simp only [show j ≤ ℓ by omega, hj1, ite_true, ite_false]
          rw [show j = ℓ by omega]
          omega }
  have hq't : ∀ j, j ≤ ℓ → q'.t j = ĝ.t j := fun j hj ↦ by simp [q', hj]
  have hq'u : q'.t q'.len = u := by simp [q']
  refine ⟨q', by simp only [q']; omega, fun j hj hjq ↦ (hq't j (by omega)).trans (hĝq j hj hjq),
    fun j hj hjl ↦ ?_, fun g hg ↦ ?_⟩
  · have hlow : x * (1 - η) / (1 + η) ≤ x := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rcases (show j ≤ ℓ ∨ j = ℓ + 1 by simp only [q'] at hjl; omega) with hjℓ | rfl
    · -- an exact step of `ĝ`
      obtain ⟨-, hlo, hhi⟩ := hstep (j - 1) (by omega)
      rw [hq't j hjℓ, hq't (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega] at hlo hhi
      exact ⟨hlow.trans hlo, hhi⟩
    · -- the new end `u`
      obtain ⟨-, -, hhi⟩ := hstep ℓ (by omega)
      rw [show ℓ + 1 - 1 = ℓ by omega, hq't ℓ le_rfl,
        show q'.t (ℓ + 1) = u by simp [q']]
      refine ⟨?_, (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : u ≤ ĝ.t (ℓ + 1)))) hlogℓ.le).trans hhi⟩
      -- `x² γ (1 - η) log t_ℓ < φ(t_ℓ) ≤ φ(u) ≤ x γ (1 + η) log u`
      have hend := (lt_div_iff₀ hlogℓ).1 (hℓ₁ ℓ (by omega))
      have hmono : φ ĝ (ĝ.t ℓ) ≤ φ ĝ u :=
        hφ.monotoneOn ĝ (Set.mem_Ici.2 (by have := ĝ.two_le_t hℓ1; omega))
          (Set.mem_Ici.2 (by omega)) (by omega)
      have key : (x * γ) * (x * (1 - η) * Real.log (ĝ.t ℓ)) <
          (x * γ) * (Real.log u * (1 + η)) := by nlinarith
      rw [div_le_div_iff₀ (by linarith) hlogℓ]
      exact ((mul_lt_mul_iff_right₀ hxγ).1 key).le
  · -- property (b) of a profile: `φ_g(u) = φ_ĝ(u)`
    rw [hq'u]
    have hgu : g.t (ℓ + 1) = u := (hg (ℓ + 1) (by omega) le_rfl).trans (by simp [q'])
    rw [hφ.eq_of_t_eq g ĝ ℓ (fun j hj hjl ↦ (hg j hj (by simp only [q']; omega)).trans
      (hq't j hjl)) u (by omega) (le_min hgu.ge (by omega))]
    exact hφu'

/-- [INC-P011, Lemma `lem:diagonal`] Let `x > 1`, `γ > 0` and `φ` a profile such that, for every
grid `g ∈ 𝒢_x`, `liminf_ℓ φ_g(t_ℓ) / log t_ℓ ≥ x² γ`. Then, for every prefix `p`, there is an
eventually exact grid `g ∈ 𝒢_x` that extends `p` such that
`liminf_(t → ∞) φ_g(t) / log t > x γ`. -/
theorem diagonal {K : ℕ} {x γ : ℝ} (hx : 1 < x) (hγ : 0 < γ)
    {φ : Incognita.BatchedBandits.Grid K → ℕ → ℝ} (hφ : Incognita.BatchedBandits.IsProfile φ)
    (hends : ∀ g : Incognita.BatchedBandits.Grid K,
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∀ c < x ^ 2 * γ, ∀ᶠ ℓ in Filter.atTop, c < φ g (g.t ℓ) / Real.log (g.t ℓ)) :
    ∀ p : Incognita.BatchedBandits.GridPrefix K,
      ∃ g : Incognita.BatchedBandits.Grid K,
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x * γ, ∀ᶠ t : ℕ in Filter.atTop, c < φ g t / Real.log t := by
  classical
  intro p
  by_contra hne
  push Not at hne
  have hx0 : 0 < x := one_pos.trans hx
  -- `R q q'`: the prefix `q'` extends the prefix `q`
  let R : GridPrefix K → GridPrefix K → Prop := fun q q' ↦
    q.len ≤ q'.len ∧ ∀ j, 1 ≤ j → j ≤ q.len → q'.t j = q.t j
  have hRtrans : ∀ q₁ q₂ q₃, R q₁ q₂ → R q₂ q₃ → R q₁ q₃ := fun _ _ _ h₁₂ h₂₃ ↦
    ⟨h₁₂.1.trans h₂₃.1, fun j hj hjl ↦ (h₂₃.2 j hj (hjl.trans h₁₂.1)).trans (h₁₂.2 j hj hjl)⟩
  have hRext : ∀ q q' (g : Grid K), R q q' → g.Extends q' → g.Extends q :=
    fun _ _ _ h hg j hj hjl ↦ (hg j hj (hjl.trans h.1)).trans (h.2 j hj hjl)
  -- the tolerances `η_k = 1 / (k + 2)`
  set η : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) with hηdef
  have hη0 : ∀ k, 0 < η k := fun k ↦ by positivity
  have hη1 : ∀ k, η k < 1 := fun k ↦ by
    rw [hηdef, div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hηanti : Antitone η := fun k k' hkk' ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ k' + 2))
  have hηlim : Tendsto η atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun k ↦ by
      simp only [Function.comp, hηdef, Nat.cast_add, Nat.cast_one]
      ring
  -- Step 2: the stages, from any prefix extending `p`
  have hstage : ∀ q k, R p q → ∃ q' : GridPrefix K, R q q' ∧ q.len < q'.len ∧
      (∀ j, q.len < j → j ≤ q'.len →
        x * (1 - η k) / (1 + η k) ≤ Real.log (q'.t j) / Real.log (q'.t (j - 1)) ∧
        Real.log (q'.t j) / Real.log (q'.t (j - 1)) ≤
          x + Real.log 2 / Real.log (q'.t (j - 1))) ∧
      ∀ g : Grid K, g.Extends q' →
        φ g (q'.t q'.len) ≤ x * γ * (1 + η k) * Real.log (q'.t q'.len) := fun q k hq ↦ by
    obtain ⟨q', h1, h2, h3, h4⟩ := diagonal_stage hx hγ (hη0 k) (hη1 k) hφ hends q
      fun g hg he hgq ↦ hne g hg he (hRext p q g hq hgq)
    exact ⟨q', ⟨h1.le, h2⟩, h1, h3, h4⟩
  choose! next hnextR hnextlen hnextratio hnextlow using hstage
  let P : ℕ → GridPrefix K := fun k ↦ Nat.rec p (fun k q ↦ next q k) k
  have hPs : ∀ k, P (k + 1) = next (P k) k := fun _ ↦ rfl
  have hPR : ∀ k, R p (P k) := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, fun _ _ _ ↦ rfl⟩
    | succ k ih => rw [hPs]; exact hRtrans _ _ _ ih (hnextR _ _ ih)
  have hPlen : ∀ k, p.len + k ≤ (P k).len := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [hPs]; have := hnextlen _ k (hPR k); omega
  have hPmono : ∀ k k', k ≤ k' → R (P k) (P k') := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ _ ↦ rfl⟩
    | succ k' _ ih => rw [hPs]; exact hRtrans _ _ _ ih (hnextR _ _ (hPR k'))
  -- Step 3: the limit grid `Γ`, whose end `j` is that of `P j`
  let T : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (P j).t j
  have hT : ∀ k j, 1 ≤ j → j ≤ (P k).len → T j = (P k).t j := by
    intro k j hj hjk
    simp only [T, show j ≠ 0 by omega, ite_false]
    rcases le_total j k with h | h
    · exact ((hPmono j k h).2 j hj (by have := hPlen j; omega)).symm
    · exact (hPmono k j h).2 j hj hjk
  have hT1 : T 1 = p.t 1 := hT 0 1 le_rfl p.one_le_len
  let Γ : Grid K :=
    { t := T
      t_zero := by simp [T]
      strictMono := strictMono_nat_of_lt_succ fun j ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · change T 0 < T 1
          rw [hT1]
          have := (le_max_left 2 K).trans p.le_t_one
          simp only [T, ite_true]
          omega
        · have hlen := hPlen (j + 1)
          rw [hT (j + 1) j hj (by omega), hT (j + 1) (j + 1) (by omega) (by omega)]
          exact (P (j + 1)).lt_succ j hj (by omega)
      le_t_one := by rw [hT1]; exact p.le_t_one }
  have hΓP : ∀ k, Γ.Extends (P k) := fun k j hj hjl ↦ hT k j hj hjl
  -- the ratios of `Γ`: each end `j > p.len` is a new end of some stage `k`
  have hrat : ∀ j, p.len < j → ∃ k, j ≤ (P (k + 1)).len ∧
      x * (1 - η k) / (1 + η k) ≤ Γ.ratio j ∧
      Γ.ratio j ≤ x + Real.log 2 / Γ.logEnd (j - 1) := by
    intro j hj
    have hex : ∃ k, j ≤ (P k).len := ⟨j, by have := hPlen j; omega⟩
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 :=
      ⟨Nat.find hex - 1, by
        have : Nat.find hex ≠ 0 := fun h0 ↦ by
          have := Nat.find_spec hex
          rw [h0] at this
          have hP0 : (P 0).len = p.len := rfl
          omega
        omega⟩
    have hjk1 : j ≤ (P (k + 1)).len := hk ▸ Nat.find_spec hex
    have hjk : (P k).len < j := not_le.1 (Nat.find_min hex (by omega))
    obtain ⟨hlo, hhi⟩ := hnextratio (P k) k (hPR k) j hjk hjk1
    have h1 := p.one_le_len
    refine ⟨k, hjk1, ?_⟩
    rw [Γ.ratio_of_two_le (by omega)]
    change x * (1 - η k) / (1 + η k) ≤ Real.log (T j) / Real.log (T (j - 1)) ∧
      Real.log (T j) / Real.log (T (j - 1)) ≤ x + Real.log 2 / Real.log (T (j - 1))
    rw [hT (k + 1) j (by omega) hjk1, hT (k + 1) (j - 1) (by omega) (by omega)]
    exact ⟨hlo, hhi⟩
  have hlo_mono : ∀ k k', k ≤ k' → x * (1 - η k) / (1 + η k) ≤ x * (1 - η k') / (1 + η k') := by
    intro k k' hkk'
    have := hηanti hkk'
    have := hη0 k
    have := hη0 k'
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlo_lim : Tendsto (fun k ↦ x * (1 - η k) / (1 + η k)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hx' : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    have := (hx'.mul (h1.sub hηlim)).div (h1.add hηlim) (by norm_num)
    rwa [sub_zero, add_zero, mul_one, div_one] at this
  have hΓx : Tendsto Γ.ratio atTop (𝓝 x) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨K₀, hK₀⟩ := ((tendsto_order.1 hlo_lim).1 a ha).exists
      filter_upwards [eventually_gt_atTop (P K₀).len] with j hj
      obtain ⟨k, hjk1, hlo, -⟩ := hrat j (lt_of_le_of_lt (hPR K₀).1 hj)
      have hkK : K₀ ≤ k := by
        by_contra hlt
        have := (hPmono (k + 1) K₀ (by omega)).1
        omega
      exact hK₀.trans_le ((hlo_mono K₀ k hkK).trans hlo)
    · have hup : Tendsto (fun j ↦ x + Real.log 2 / Γ.logEnd (j - 1)) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (Γ.tendsto_logEnd_atTop.comp (tendsto_sub_atTop_nat 1)))
      filter_upwards [(tendsto_order.1 hup).2 b hb, eventually_gt_atTop p.len] with j hj hjp
      obtain ⟨k, -, -, hhi⟩ := hrat j hjp
      exact hhi.trans_lt hj
  -- Step 4: the last end of each stage is a low batch end of `Γ`
  have hlow : ∀ k, φ Γ (Γ.t (P (k + 1)).len) / Real.log (Γ.t (P (k + 1)).len) ≤
      x * γ * (1 + η k) := by
    intro k
    have hm : 1 ≤ (P (k + 1)).len := (P (k + 1)).one_le_len
    have heq : Γ.t (P (k + 1)).len = (P (k + 1)).t (P (k + 1)).len := hT (k + 1) _ hm le_rfl
    have hlogpos : 0 < Real.log (Γ.t (P (k + 1)).len) := Γ.logEnd_pos hm
    rw [div_le_iff₀ hlogpos, heq]
    exact hnextlow (P k) k (hPR k) Γ (hΓP (k + 1))
  -- Step 5: against the hypothesis on `Γ`
  have hc : Tendsto (fun k ↦ x * γ * (1 + η k)) atTop (𝓝 (x * γ * (1 + 0))) :=
    (tendsto_const_nhds (x := x * γ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hηlim)
  rw [add_zero, mul_one] at hc
  obtain ⟨K₁, hK₁⟩ :=
    (hc.eventually (gt_mem_nhds (show x * γ < x ^ 2 * γ by
      nlinarith [mul_pos (mul_pos hx0 hγ) (sub_pos.2 hx)]))).exists
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hends Γ hΓx _ hK₁)
  have hk := hlow (max K₁ L₀)
  have := hL₀ (P (max K₁ L₀ + 1)).len (by have := hPlen (max K₁ L₀ + 1); omega)
  have hηle : x * γ * (1 + η (max K₁ L₀)) ≤ x * γ * (1 + η K₁) :=
    mul_le_mul_of_nonneg_left (by linarith [hηanti (le_max_left K₁ L₀)])
      (mul_pos hx0 hγ).le
  linarith

end Incognita.P011
