/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.AffineRegular
public import Incognita.P012.BernoulliBoundary
public import Incognita.P012.BSP.Upper

/-! # P012, Corollary `cor:lipschitz`: Lipschitz Bernoulli bandits

Proofs of the frozen statements of [INC-P012, Corollary `cor:lipschitz`], each with exactly the type
of `Incognita.Statements.P012.<name>`:

* `lipschitz_constants`: `Θ_Lip ⊆ Θ_B`, every instance is regular, and `C_∂(θ) = C(θ)` is the value
  of the linear program of the tents;
* `lipschitz_regret_lower` (i), `lipschitz_hy` (ii), `lipschitz_bsp` (iii).

As in the paper, a confusing instance lies above a tent on every arm (`klBer_tent_le_klDiv`), and
the tents are alternatives at the boundary: raising or lowering the peak of a tent keeps it
Lipschitz (`exists_mem_lipschitzClass_max`, `exists_boundary_tent`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits
open LMLExplore (klBer)
open LMLExplore.Bandits (bernoulliBandit)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

section Lipschitz

/-- A function with the axioms of a metric is positive at two distinct points. -/
private lemma dist_pos_of_axioms {α : Type*} {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c)
    (hds : ∀ b c, d b c = d c b) (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {b c : α} (h : b ≠ c) :
    0 < d b c := by
  have h1 := hdt b c b
  rw [(hd0 b b).2 rfl, hds c b] at h1
  exact lt_of_le_of_ne (by linarith) fun h0 ↦ h ((hd0 b c).1 h0.symm)

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {d : α → α → ℝ} {L : ℝ} {θ : Kernel α ℝ}

omit [Fintype α] [Nonempty α] in
/-- `Θ_Lip ⊆ Θ_B` [INC-P012, proof of Corollary `cor:lipschitz`, Step 1]. -/
lemma lipschitzClass_subset [Countable α] (d : α → α → ℝ) (L : ℝ) :
    lipschitzClass d L ⊆ bernoulliClass α :=
  fun _ h ↦ h.1

/-- [INC-P012, proof of Corollary `cor:lipschitz`, Step 2] The instances `λ^±`: for `θ ∈ Θ_Lip`,
`a = a⋆(θ)`, `c ≠ a` and `s ≠ 0` with `|s| < L d(a, c)` and `m⋆ + s < 1`, the vector
`max(m_b, m⋆ + s - L d(b, c))` is the vector of means of an instance of `Θ_Lip`, whose optimal arm
is `a` if `s < 0` and `c` if `s > 0`. -/
lemma exists_mem_lipschitzClass_max (hd0 : ∀ b c, d b c = 0 ↔ b = c)
    (hds : ∀ b c, d b c = d c b) (hdt : ∀ b c c', d b c' ≤ d b c + d c c') (hL : 0 < L)
    (hθ : θ ∈ lipschitzClass d L) {c : α} {s : ℝ} (hs0 : s ≠ 0)
    (hs1 : meanVec θ (bestArm θ) + s < 1) (hsd : |s| < L * d (bestArm θ) c) :
    ∃ l ∈ lipschitzClass d L,
      (meanVec l = fun b ↦ max (meanVec θ b) (meanVec θ (bestArm θ) + s - L * d b c)) ∧
      meanVec l (bestArm θ) = meanVec θ (bestArm θ) ∧
      (s < 0 → bestArm l = bestArm θ) ∧ (0 < s → bestArm l = c) := by
  classical
  have hm := meanVec_mem_Ioo hθ.1
  have hlt {b : α} (hb : b ≠ bestArm θ) := meanVec_lt_bestArm_of_mem_bernoulliClass hθ.1 hb
  set a := bestArm θ
  set M := meanVec θ a
  have hpos {b : α} (hb : b ≠ c) : 0 < L * d b c :=
    mul_pos hL (dist_pos_of_axioms hd0 hds hdt hb)
  have hcc : L * d c c = 0 := by rw [(hd0 c c).2 rfl, mul_zero]
  have hnn (b : α) : 0 ≤ L * d b c := by
    rcases eq_or_ne b c with rfl | hb
    exacts [hcc.ge, (hpos hb).le]
  obtain ⟨hsd1, hsd2⟩ := abs_lt.1 hsd
  have hv (b : α) : 0 < max (meanVec θ b) (M + s - L * d b c) ∧
      max (meanVec θ b) (M + s - L * d b c) < 1 :=
    ⟨(hm b).1.trans_le (le_max_left _ _), max_lt (hm b).2 (by linarith [hnn b])⟩
  let p : α → I := fun b ↦ ⟨max (meanVec θ b) (M + s - L * d b c), (hv b).1.le, (hv b).2.le⟩
  have hmp (b : α) : meanVec (bernoulliBandit p) b = max (meanVec θ b) (M + s - L * d b c) :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  have hpa : max (meanVec θ a) (M + s - L * d a c) = M := max_eq_left (by linarith)
  have hbest : ∀ b ≠ (if s < 0 then a else c), (p b : ℝ) < p (if s < 0 then a else c) := by
    intro b hb
    change max (meanVec θ b) (M + s - L * d b c) < max (meanVec θ _) (M + s - L * d _ c)
    split_ifs at hb ⊢ with h
    · rw [hpa]
      exact max_lt (hlt hb) (by linarith [hnn b])
    · have h0 : 0 < s := lt_of_le_of_ne (not_lt.1 h) hs0.symm
      have hbM : meanVec θ b ≤ M := le_bestArm (ν := θ) b
      exact lt_max_of_lt_right (max_lt (by linarith) (by linarith [hpos hb]))
  obtain ⟨hmem, hb⟩ := mem_bernoulliClass_and_bestArm_eq hv hbest
  refine ⟨bernoulliBandit p, ⟨hmem, fun b b' ↦ ?_⟩, funext hmp, (hmp a).trans hpa,
    fun h ↦ by rw [hb, ite_eq_left h], fun h ↦ by rw [hb, ite_eq_right h.not_gt]⟩
  rw [hmp, hmp]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hθ.2 b b') ?_)
  have h1 := mul_le_mul_of_nonneg_left (hdt b b' c) hL.le
  have h2 := mul_le_mul_of_nonneg_left (hdt b' b c) hL.le
  rw [hds b' b] at h2
  rw [abs_le]
  constructor <;> linarith

/-- [INC-P012, proof of Corollary `cor:lipschitz`, Step 2] For `θ ∈ Θ_Lip` and `c ≠ a⋆(θ)`, the
instance whose means are the tent `τ^c` is in `∂Λ(θ)`; its divergences are `kl(m_b, τ^c_b)`. -/
lemma exists_boundary_tent (hd0 : ∀ b c, d b c = 0 ↔ b = c)
    (hds : ∀ b c, d b c = d c b) (hdt : ∀ b c c', d b c' ≤ d b c + d c c') (hL : 0 < L)
    (hθ : θ ∈ lipschitzClass d L) {c : α} (hc : c ≠ bestArm θ) :
    ∃ l0 ∈ boundaryAlternatives (lipschitzClass d L) θ,
      ∀ b, klDiv (θ b) (l0 b) = klBer (meanVec θ b) (tent d L θ c b) := by
  have hsub := lipschitzClass_subset d L
  have hm := meanVec_mem_Ioo hθ.1
  have hsup : ⨆ b, meanVec θ b = meanVec θ (bestArm θ) :=
    LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ
  have hda : 0 < L * d (bestArm θ) c := mul_pos hL (dist_pos_of_axioms hd0 hds hdt hc.symm)
  have hnn (b : α) : 0 ≤ L * d b c := by
    rcases eq_or_ne b c with rfl | hb
    exacts [by simp [(hd0 b b).2 rfl], (mul_pos hL (dist_pos_of_axioms hd0 hds hdt hb)).le]
  have hτ (b : α) : tent d L θ c b ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [tent, hsup]
    exact ⟨(hm b).1.trans_le (le_max_left _ _),
      max_lt (hm b).2 (by linarith [hnn b, (hm (bestArm θ)).2])⟩
  let p : α → I := fun b ↦ ⟨tent d L θ c b, (hτ b).1.le, (hτ b).2.le⟩
  let f : ℝ → α → ℝ := fun s b ↦ max (meanVec θ b) (meanVec θ (bestArm θ) + s - L * d b c)
  have hf : Tendsto f (𝓝 0) (𝓝 fun b ↦ (p b : ℝ)) := by
    have h : f 0 = fun b ↦ (p b : ℝ) := funext fun b ↦ by simp [f, p, tent, hsup]
    exact h ▸ (show Continuous f by fun_prop).tendsto 0
  refine ⟨bernoulliBandit p, mem_boundaryAlternatives_of_mem_closure hsub hθ hτ
    (mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_)
    (mem_closure_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_),
    klDiv_bernoulliBandit_eq_klBer hθ.1 p⟩
  · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hda)] with s hs
    obtain ⟨l, hl, hlm, hla, hbest, -⟩ := exists_mem_lipschitzClass_max hd0 hds hdt hL hθ
      hs.2.ne (by linarith [hs.2, (hm (bestArm θ)).2]) (abs_lt.2 ⟨hs.1, hs.2.trans hda⟩)
    exact ⟨l, ⟨hl, hbest hs.2, hla⟩, hlm⟩
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hda (sub_pos.2 (hm (bestArm θ)).2))] with s hs
    obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hs.2
    obtain ⟨l, hl, hlm, hla, -, hbest⟩ := exists_mem_lipschitzClass_max hd0 hds hdt hL hθ
      hs.1.ne' (by linarith) (abs_lt.2 ⟨by linarith [hs.1], hs1⟩)
    exact ⟨l, (mem_confusing_iff_meanVec hsub hθ).2 ⟨hl, hbest hs.1 ▸ hc, hla⟩, hlm⟩

/-- [INC-P012, proof of Corollary `cor:lipschitz`, Step 3] A confusing instance `λ` of `θ ∈ Θ_Lip`
lies above the tent at `c = a⋆(λ)`: `kl(m_b, τ^c_b) ≤ KL(θ_b, λ_b)` for every arm `b`. -/
lemma klBer_tent_le_klDiv (hθ : θ ∈ lipschitzClass d L) {l : Kernel α ℝ}
    (hl : l ∈ confusing (lipschitzClass d L) θ) (b : α) :
    klBer (meanVec θ b) (tent d L θ (bestArm l) b) ≤ klDiv (θ b) (l b) := by
  obtain ⟨hlΘ, hne, hla⟩ := (mem_confusing_iff_meanVec (lipschitzClass_subset d L) hθ).1 hl
  have hlt := meanVec_lt_bestArm_of_mem_bernoulliClass hlΘ.1 hne.symm
  have hlip := (abs_le.1 (hlΘ.2 b (bestArm l))).1
  rw [klDiv_eq_klBer_meanVec hθ.1 hlΘ.1, tent,
    show ⨆ c, meanVec θ c = meanVec θ (bestArm θ) from
      LMLExplore.Bandits.iSup_integral_eq_integral_bestArm θ]
  rcases le_total (meanVec θ (bestArm θ) - L * d b (bestArm l)) (meanVec θ b) with h | h
  · rw [max_eq_left h, LMLExplore.klBer_self]
    exact zero_le
  · rw [max_eq_right h]
    have h' : meanVec θ (bestArm θ) - L * d b (bestArm l) ≤ meanVec l b := by linarith
    exact LMLExplore.monotoneOn_klBer _ h (h.trans h') h'

/-- [INC-P012, proof of Corollary `cor:lipschitz`, Step 5] Every `θ ∈ Θ_Lip` is regular in `Θ_Lip`:
the rescaling of `lem:affine-regular` multiplies the differences of the means by `γ ∈ (0, 1]`. -/
lemma isRegularIn_lipschitzClass [Nontrivial α] (hθ : θ ∈ lipschitzClass d L) :
    IsRegularIn (lipschitzClass d L) θ := by
  obtain ⟨-, h, hreg⟩ :=
    isRegularIn_of_affine_rescaling (lipschitzClass_subset d L) hθ rfl rfl rfl rfl
  refine hreg fun l hl _ p hp ↦ ?_
  obtain ⟨hγ, h01, -, hlt, -⟩ := h (meanVec l) (meanVec_mem_Ioo hl.1)
  simp only [← hp] at h01 hlt
  refine ⟨(mem_bernoulliClass_and_bestArm_eq h01 (a := bestArm l) fun b hb ↦
    hlt _ _ (meanVec_lt_bestArm_of_mem_bernoulliClass hl.1 hb)).1, fun b c ↦ ?_⟩
  have hmp (b : α) : meanVec (bernoulliBandit p) b = p b :=
    LMLExplore.Bandits.integral_id_bernoulliBandit p b
  rw [hmp, hmp, hp, hp, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_pos hγ.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hγ.2).trans (hl.2 b c)

end Lipschitz

/-- [INC-P012, Corollary `cor:lipschitz`, the class and the constants] `Θ_Lip ⊆ Θ_B` satisfies
Assumption `ass:class`, every `θ ∈ Θ_Lip` is regular in `Θ_Lip`, and `C_∂(θ) = C(θ)` is the value of
the linear program whose constraints are `∑_b η_b kl(m_b, τ^c_b) ≥ 1` for every `c ≠ a⋆(θ)`. -/
theorem lipschitz_constants {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L) :
    Θ ⊆ Incognita.BatchedBandits.bernoulliClass α ∧
      Incognita.BatchedBandits.IsStructuredClass Θ ∧
      ∀ θ ∈ Θ,
        Incognita.BatchedBandits.IsRegularIn Θ θ ∧
          Incognita.BatchedBandits.boundaryConstant Θ θ =
            Incognita.BatchedBandits.structuredConstant Θ θ ∧
          Incognita.BatchedBandits.structuredConstant Θ θ =
            ⨅ η ∈ {η : α → NNReal | ∀ c, c ≠ Bandits.bestArm θ →
                1 ≤ ∑ b, (η b : ENNReal) *
                  LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                    (Incognita.BatchedBandits.tent d L θ c b)},
              ∑ b, (η b : ENNReal) * ENNReal.ofReal (Bandits.gap θ b) := by
  subst hΘ
  have hsub := lipschitzClass_subset d L
  have hS := isStructuredClass_of_subset_bernoulliClass hsub
  refine ⟨hsub, hS, fun θ hθ ↦ ⟨isRegularIn_lipschitzClass hθ, ?_⟩⟩
  have hmid := boundary_le_structured hS hθ
  set V := ⨅ η ∈ {η : α → NNReal | ∀ c, c ≠ bestArm θ →
    1 ≤ ∑ b, (η b : ENNReal) * klBer (meanVec θ b) (tent d L θ c b)},
      ∑ b, (η b : ENNReal) * ENNReal.ofReal (gap θ b)
  -- Step 2: the tents are alternatives at the boundary
  have hV : V ≤ boundaryConstant (lipschitzClass d L) θ := by
    refine le_iInf₂ fun η hη ↦ iInf₂_le η fun c hc ↦ ?_
    obtain ⟨l0, hl0, hkl⟩ := exists_boundary_tent hd0 hds hdt hL hθ hc
    simpa only [hkl] using hη l0 hl0
  -- Step 3: a confusing instance lies above a tent
  have hC : structuredConstant (lipschitzClass d L) θ ≤ V := by
    refine le_iInf₂ fun η hη ↦ iInf₂_le (fun b ↦ (η b : ℝ≥0∞)) fun l hl ↦ ?_
    refine (hη (bestArm l)
      ((mem_confusing_iff_meanVec hsub hθ).1 hl).2.1).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    gcongr
    exact klBer_tent_le_klDiv hθ hl b
  -- Step 4
  exact ⟨le_antisymm hmid (hC.trans hV), le_antisymm hC (hV.trans hmid)⟩

/-- [INC-P012, Corollary `cor:lipschitz`(i)] On a grid with ratio limit `x > 1`, every learner
batched on it and consistent at its batch ends on `Θ_Lip` satisfies
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≥ x² C(θ)` for `θ ∈ Θ_Lip`, with a `liminf` if its counts are
logarithmic: `thm:boundary`, as `C_∂(θ) = C(θ)`. -/
theorem lipschitz_regret_lower {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L)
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
  obtain ⟨-, hS, hC⟩ := lipschitz_constants hd0 hds hdt hL hΘ
  rw [← (hC θ hθ).2.1]
  exact ⟨regret_limsup_boundary hS g hx hg alg hb hc θ hθ,
    regret_liminf_boundary hS g hx hg alg hb hc θ hθ⟩

/-- [INC-P012, Corollary `cor:lipschitz`(ii)] HY of [INC-P000] with its default parameters belongs
to `𝓜_0`, and on every grid with ratio limit `x > 1` it is consistent at the batch ends on `Θ_Lip`,
with `lim_ℓ R_θ(t_ℓ) / log t_ℓ = x² ∑_{b ≠ a} Δ_b(θ) / kl(m_b(θ), m⋆)` for `θ ∈ Θ_Lip`: the case of
`Θ_B`, `bernoulli_hy`. The hypotheses on `d` and `L` are not used; they are named `_hd0`, `_hds`,
`_hdt` and `_hL`. -/
theorem lipschitz_hy {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (_hd0 : ∀ b c, d b c = 0 ↔ b = c) (_hds : ∀ b c, d b c = d c b)
    (_hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (_hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ)) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.hy 1 2 g : Learning.Algorithm Unit α ℝ) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.Tendsto (fun ℓ : ℕ ↦
                ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                    ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                      ∂(Learning.trajMeasure (Incognita.BatchedBandits.hy 1 2 g)
                        (Learning.Environment.bandit θ))) /
                    Real.log (g.t ℓ)))
              Filter.atTop (nhds (ENNReal.ofReal (x ^ 2) *
                ∑ b ∈ Finset.univ.erase (Bandits.bestArm θ), ENNReal.ofReal (Bandits.gap θ b) /
                  LMLExplore.klBer (Incognita.BatchedBandits.meanVec θ b)
                    (⨆ c, Incognita.BatchedBandits.meanVec θ c))) := by
  subst hΘ
  have hsub := lipschitzClass_subset d L
  obtain ⟨hM, h⟩ := bernoulli_hy (α := α)
  refine ⟨hM, fun g x hx hg ↦ ⟨(h g x hx.le hg).1.mono hsub, fun θ _ hθ ↦ ?_⟩⟩
  rw [← (bernoulli_constants.2 θ (hsub hθ)).2]
  exact (h g x hx.le hg).2 θ (hsub hθ)

/-- [INC-P012, Corollary `cor:lipschitz`(iii)] For `ε ∈ (0, 1)`, `BSP(ε)` belongs to `𝓜_0`, and on
every grid with ratio limit `x ∈ (1, ∞)` it is consistent at the batch ends on `Θ_Lip`, with
`limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` for `θ ∈ Θ_Lip`; hence `κ(θ) = x² C(θ)`:
`thm:struct-upper`, every instance being regular. -/
theorem lipschitz_bsp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.bsp Θ e ε g) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
                    (Learning.Environment.bandit θ))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
              ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ∧
            Incognita.BatchedBandits.batchEndConstant Θ g θ =
              ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  obtain ⟨hsub, -, hC⟩ := lipschitz_constants hd0 hds hdt hL hΘ
  exact ⟨(bsp_infoModel_zero hsub e hε).2, fun g x hx hg ↦ ⟨bsp_isConsistent hsub e hε g hx hg,
    fun θ _ hθ ↦ ⟨bsp_limsup_regret hsub e hε g hx hg θ hθ (hC θ hθ).1,
      batchEndConstant_eq_of_regular hsub g hx hg θ hθ (hC θ hθ).1 (hC θ hθ).2.1⟩⟩⟩

end Incognita.P012
