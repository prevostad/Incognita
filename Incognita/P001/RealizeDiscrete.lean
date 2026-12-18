/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.RealizeCell

/-! # P001, `lem:g-real`: realization of piecewise constant controls

The proof of the frozen statement `Incognita.Statements.P001.realize_discrete` [INC-P001, Lemma
`lem:g-real`]: on a probability space `(Ω', P')` with a filtration `𝒢` on `[0, 1]` and a
`K`-dimensional `𝒢`-Brownian motion `B`, let `p_i` be `𝒢_{t_i}`-measurable proportions on a grid
`(t_i)`, and `(X, τ)` the path and the allocation they produce
(`τ(t) = τ(t_i) + (t - t_i) p_i`, `X(t) = X(t_i) + √p_i ⊙ (B(t) - B(t_i))` on `[t_i, t_{i+1}]`).
There is a discrete policy `π` on the same grid with `Q^π = Law_{P'}(X, τ)`.

The proof follows the paper's three steps.

* **Step 1, cell kernel** (`Incognita.P001.map_cellPath_eq_compProd`, in
  `Incognita/P001/RealizeCell.lean`): given `𝒢_{t_i}`, the cell path of `X` has the law
  `γ_0((t_{i+1} - t_i) p_i, ·)`.
* **Step 2, decision kernels.** The history is `H_i = (X|_{[0, t_i]}, τ|_{[0, t_i]})` (the paper's
  `(X|_{[0, t_i]}, p_0, …, p_{i-1})`: `τ|_{[0, t_i]}` and `(p_0, …, p_{i-1})` determine each
  other), `κ_i` is Mathlib's `condDistrib` of `p_i` given `H_i`, sampled from a uniform variable by
  `Kernel.exists_measurable_map_eq_unitInterval` (Kallenberg's randomization lemma), and projected
  on the simplex outside it. The policy splits `U` into one uniform per cell
  (`Measure.exists_measurable_map_eq`); its rule of cell `i` rebuilds the history of the policy from
  the observed path and the decisions of the cells before `i` (the recursion `Q`), and samples.
* **Step 3, induction**, as for `lem:g-bridge` (`Incognita.P001.bridge_batched`): the law of the
  history of the policy, with the uniforms of the cells not used yet, is the law of `H_i` times
  the law of these uniforms; one step uses `lem:g-disc`(a) through `map_cell_eq_compProd` on the
  side of the policy and Step 1 on the other side, and `map_compProd_comap_fst` to carry the unused
  uniforms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*}

/-- A family of paths in `C([0, 1], ℝ^α)` is measurable, for any σ-algebra, as soon as each value
is. -/
lemma measurable_continuousMap_unitInterval_of_eval {Ω' : Type*} {m : MeasurableSpace Ω'}
    [Finite α] {F : Ω' → C(I, α → ℝ)} (hF : ∀ s, Measurable fun ω ↦ F ω s) : Measurable F := by
  have := Fintype.ofFinite α
  exact ContinuousMap.measurable_iff_eval.2 hF

/-- A map into `ℝ^α` is measurable, for any σ-algebra, as soon as its coordinates are. -/
lemma measurable_pi_of_eval' {Ω' : Type*} {m : MeasurableSpace Ω'} {F : Ω' → α → ℝ}
    (hF : ∀ k, Measurable fun ω ↦ F ω k) : Measurable F :=
  measurable_pi_iff.2 hF

/-- **A path built cell by cell is adapted**: if `Z(0) = 0` and, on each cell `[t_i, t_{i+1}]`,
`Z(t) = Z(t_i) + E_i(t)` with `E_i(t)` measurable for `𝒢_t`, then `Z(r)` is measurable for
`𝒢_{t_n}` for every `r ≤ t_n`. -/
lemma measurable_of_cells {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (G : Filtration I mΩ')
    (g : TimeGrid) {Z : Ω' → C(I, α → ℝ)} (hZ0 : ∀ ω, Z ω 0 = 0)
    (E : Fin g.m → I → Ω' → α → ℝ)
    (hE : ∀ i t, g.t i.castSucc ≤ t → Measurable[G t] (E i t))
    (hZ : ∀ ω (i : Fin g.m) (t : I), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
      Z ω t = Z ω (g.t i.castSucc) + E i t ω) :
    ∀ n (hn : n ≤ g.m) (r : I), r ≤ g.t ⟨n, by omega⟩ →
      Measurable[G (g.t ⟨n, by omega⟩)] fun ω ↦ Z ω r := by
  intro n
  induction n with
  | zero =>
    intro _ r hr
    have hr0 : r = 0 := le_antisymm (hr.trans_eq g.t_zero) unitInterval.nonneg'
    simp only [hr0, hZ0]
    exact measurable_const
  | succ n ih =>
    intro hn r hr
    have hle : g.t ⟨n, by omega⟩ ≤ g.t ⟨n + 1, by omega⟩ :=
      g.strictMono.monotone (Fin.mk_le_mk.2 (Nat.le_succ n))
    rcases le_total r (g.t ⟨n, by omega⟩) with h | h
    · exact (ih (by omega) r h).mono (G.mono hle) le_rfl
    · have hc : ∀ ω, Z ω r = Z ω (g.t (⟨n, by omega⟩ : Fin g.m).castSucc) +
          E ⟨n, by omega⟩ r ω := fun ω ↦ hZ ω ⟨n, by omega⟩ r h hr
      simp only [hc]
      exact ((ih (by omega) _ le_rfl).mono (G.mono hle) le_rfl).add
        ((hE ⟨n, by omega⟩ r h).mono (G.mono hr) le_rfl)

/-- **Carrying an independent component through a compound product**: for `x ∼ μ`, `v ∼ ν`
independent and `c ∼ κ(x)` given them, the law of `(G(x, c), v)` is the law of `G(x, c)` under
`μ ⊗ₘ κ`, times `ν`. -/
lemma map_compProd_comap_fst {X V Z W : Type*} [MeasurableSpace X] [MeasurableSpace V]
    [MeasurableSpace Z] [MeasurableSpace W] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν] (κ : Kernel X Z) [IsMarkovKernel κ]
    {G : X → Z → W} (hG : Measurable (Function.uncurry G)) :
    ((μ.prod ν) ⊗ₘ κ.comap Prod.fst measurable_fst).map (fun p ↦ (G p.1.1 p.2, p.1.2)) =
      ((μ ⊗ₘ κ).map (Function.uncurry G)).prod ν := by
  have hΦ : Measurable fun p : (X × V) × Z ↦ (G p.1.1 p.2, p.1.2) :=
    (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  set κ' : Kernel (X × V) Z := κ.comap Prod.fst measurable_fst with hκ'
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hS := hΦ (hs.prod ht)
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_prod, Measure.map_apply hG hs,
    Measure.compProd_apply hS, Measure.compProd_apply (hG hs),
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]
  have hin : ∀ x : X, ∫⁻ (v : V), κ' (x, v)
      (Prod.mk (x, v) ⁻¹' ((fun p : (X × V) × Z ↦ (G p.1.1 p.2, p.1.2)) ⁻¹' s ×ˢ t)) ∂ν =
        ν t * κ x (Prod.mk x ⁻¹' (Function.uncurry G ⁻¹' s)) := by
    intro x
    have hsec : ∀ v : V, κ' (x, v)
        (Prod.mk (x, v) ⁻¹' ((fun p : (X × V) × Z ↦ (G p.1.1 p.2, p.1.2)) ⁻¹' s ×ˢ t)) =
          t.indicator (fun _ ↦ κ x (Prod.mk x ⁻¹' (Function.uncurry G ⁻¹' s))) v := by
      intro v
      by_cases hv : v ∈ t
      · rw [Set.indicator_of_mem hv, hκ', Kernel.comap_apply]
        congr 1
        ext c
        simp [hv]
      · rw [Set.indicator_of_notMem hv]
        convert measure_empty (μ := κ' (x, v))
        ext c
        simp [hv]
    simp_rw [hsec]
    rw [lintegral_indicator_const ht, mul_comm]
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _), mul_comm]

end Helpers

section Main

/-- [INC-P001, Lemma `lem:g-real`] **Realization of piecewise constant controls.** Let `(Ω', P')`
carry a filtration `(𝒢_t)_{t ∈ [0, 1]}`, a `K`-dimensional `(𝒢_t)`-Brownian motion `B`, a grid
`0 = t_0 < ⋯ < t_m = 1`, and `𝒢_{t_i}`-measurable `p_i` in the simplex. Let `τ(0) := 0`,
`X(0) := 0` and, for `t ∈ [t_i, t_{i+1}]`, `τ(t) := τ(t_i) + (t - t_i) p_i` and
`X_k(t) := X_k(t_i) + √p_{ik} (B_k(t) - B_k(t_i))`. Then there is a discrete policy `π` on the
same grid with `Q^π = Law_P'(X, τ)`. The hypothesis `B(0) = 0` is not used. -/
theorem realize_discrete
    {α : Type*} [Fintype α] [Nontrivial α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} (P' : MeasureTheory.Measure Ω')
    [MeasureTheory.IsProbabilityMeasure P']
    (G : MeasureTheory.Filtration unitInterval mΩ') (B : unitInterval → Ω' → α → ℝ)
    (hBa : MeasureTheory.Adapted G B) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (_hB0 : ∀ ω, B 0 ω = 0)
    (hBi : ∀ s t : unitInterval, s ≤ t →
      ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
        (G s) P')
    (hBl : ∀ s t : unitInterval, s ≤ t →
      ProbabilityTheory.HasLaw (fun ω ↦ B t ω - B s ω)
        (MeasureTheory.Measure.pi fun _ : α ↦
          ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((t : ℝ) - s))) P')
    (g : Incognita.StochasticBandits.LimitGame.TimeGrid) (p : Fin g.m → Ω' → α → ℝ)
    (hpm : ∀ i : Fin g.m, @Measurable Ω' (α → ℝ) (G (g.t i.castSucc)) _ (p i))
    (hp : ∀ i ω, p i ω ∈ LMLExplore.simplex α)
    (X τ : Ω' → C(unitInterval, α → ℝ))
    (hX0 : ∀ ω, X ω 0 = 0) (hτ0 : ∀ ω, τ ω 0 = 0)
    (hτ : ∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
      ∀ k, τ ω t k = τ ω (g.t i.castSucc) k + ((t : ℝ) - g.t i.castSucc) * p i ω k)
    (hX : ∀ ω (i : Fin g.m) (t : unitInterval), g.t i.castSucc ≤ t → t ≤ g.t i.succ →
      ∀ k, X ω t k = X ω (g.t i.castSucc) k +
        √(p i ω k) * (B t ω k - B (g.t i.castSucc) ω k)) :
    ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.grid = g ∧
      π.law P U Y = P'.map fun ω ↦ (X ω, τ ω) := by
  classical
  have hP := hM.isProbabilityMeasure
  have hBm : ∀ t, Measurable (B t) := fun t ↦ (hBa t).mono (G.le t) le_rfl
  have hpm' : ∀ i, Measurable (p i) := fun i ↦ (hpm i).mono (G.le _) le_rfl
  -- times, stopped paths, gluing
  set tt : ℕ → I := fun n ↦ g.t ⟨min n g.m, by omega⟩ with htt
  have htt' : ∀ n (hn : n ≤ g.m), tt n = g.t ⟨n, by omega⟩ := fun n hn ↦
    congrArg g.t (Fin.ext (min_eq_left hn))
  have httm : Monotone tt := fun i j hij ↦
    g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right g.m hij))
  set stp : I → C(I, α → ℝ) → C(I, α → ℝ) := fun r x ↦ ⟨fun s ↦ x (min s r), by fun_prop⟩
    with hstp
  have hstpm : ∀ r, Measurable (stp r) := fun r ↦ measurable_stop_unitInterval r
  have hstp2 : ∀ r r' x, r ≤ r' → stp r (stp r' x) = stp r x := fun r r' x h ↦ by
    ext s k
    simp only [hstp, ContinuousMap.coe_mk, min_assoc, min_eq_left h]
  set Δ : ℕ → ℝ := fun n ↦ g.time (n + 1) - g.time n with hΔ
  set θ : ℕ → I → I := fun j s ↦
    Set.projIcc 0 1 zero_le_one (g.cellTime j s / (g.time (j + 1) - g.time j)) with hθ
  have hθc : ∀ j, Continuous (θ j) := fun j ↦ continuous_projIcc.comp
    (((continuous_cellTime g j).comp continuous_subtypeVal).div_const _)
  set glue : ℕ → C(I, α → ℝ) → C(I, α → ℝ) → C(I, α → ℝ) := fun j x c ↦
    ⟨fun s ↦ x s + c (θ j s), x.continuous.add (c.continuous.comp (hθc j))⟩ with hglue
  set lin : ℕ → (α → ℝ) → C(I, α → ℝ) := fun n q ↦
    ⟨fun s ↦ ((s : ℝ) * Δ n) • q, by fun_prop⟩ with hlin
  set Gl : ℕ → (C(I, α → ℝ) × C(I, α → ℝ)) × (α → ℝ) → C(I, α → ℝ) →
      C(I, α → ℝ) × C(I, α → ℝ) := fun n z c ↦ (glue n z.1.1 c, glue n z.1.2 (lin n z.2))
    with hGl
  have hmGl : ∀ n, Measurable (Function.uncurry (Gl n)) := fun n ↦ by
    refine Measurable.prodMk ?_ ?_
    · refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
      exact ((continuous_eval_const s).measurable.comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst))).add
        ((continuous_eval_const _).measurable.comp measurable_snd)
    · refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
      exact ((continuous_eval_const s).measurable.comp
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).add
        (measurable_const.smul (measurable_snd.comp measurable_fst))
  -- the side of `P'`: histories and decisions
  set H : ℕ → Ω' → C(I, α → ℝ) × C(I, α → ℝ) := fun n ω ↦ (stp (tt n) (X ω), stp (tt n) (τ ω))
    with hH
  set pp : ℕ → Ω' → α → ℝ := fun n ω ↦ if h : n < g.m then p ⟨n, h⟩ ω else 0 with hpp
  have hXm := measurable_of_cells G g hX0
    (fun i t ω k ↦ √(p i ω k) * (B t ω k - B (g.t i.castSucc) ω k))
    (fun i t ht ↦ measurable_pi_of_eval' fun k ↦ ((measurable_pi_apply k).comp
      ((hpm i).mono (G.mono ht) le_rfl)).sqrt.mul ((measurable_pi_apply k).comp
      ((hBa t).sub ((hBa _).mono (G.mono ht) le_rfl))))
    fun ω i t h1 h2 ↦ funext fun k ↦ hX ω i t h1 h2 k
  have hτm := measurable_of_cells G g hτ0 (fun i t ω k ↦ ((t : ℝ) - g.t i.castSucc) * p i ω k)
    (fun i t ht ↦ measurable_pi_of_eval' fun k ↦ measurable_const.mul ((measurable_pi_apply k).comp
      ((hpm i).mono (G.mono ht) le_rfl)))
    fun ω i t h1 h2 ↦ funext fun k ↦ hτ ω i t h1 h2 k
  have hHG : ∀ n (hn : n ≤ g.m), Measurable[G (tt n)] (H n) := fun n hn ↦ by
    rw [htt' n hn]
    refine Measurable.prodMk ?_ ?_
    · exact measurable_continuousMap_unitInterval_of_eval fun s ↦
        hXm n hn _ ((min_le_right _ _).trans_eq (htt' n hn))
    · exact measurable_continuousMap_unitInterval_of_eval fun s ↦
        hτm n hn _ ((min_le_right _ _).trans_eq (htt' n hn))
  have hHm : ∀ n (hn : n ≤ g.m), Measurable (H n) := fun n hn ↦ (hHG n hn).mono (G.le _) le_rfl
  have hppG : ∀ n (hn : n < g.m), Measurable[G (tt n)] (pp n) := fun n hn ↦ by
    simp only [hpp, hn, dite_true]
    rw [htt' n hn.le]
    exact hpm ⟨n, hn⟩
  have hppm : ∀ n, Measurable (pp n) := fun n ↦ by
    simp only [hpp]
    split_ifs
    exacts [hpm' _, measurable_const]
  have hpp_mem : ∀ n (hn : n < g.m) ω, pp n ω ∈ LMLExplore.simplex α := fun n hn ω ↦ by
    simp only [hpp, hn, dite_true]
    exact hp _ ω
  -- the decision kernels and their samplers
  have hS := fun n ↦ Kernel.exists_measurable_map_eq_unitInterval (condDistrib (pp n) (H n) P')
  choose S hSm hSκ using hS
  obtain ⟨γ, hγM, hγ⟩ := exists_gammaKernel (α := α)
  have k0 : α := Classical.arbitrary α
  set u0 : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹ with hu0
  set ρ : (α → ℝ) → α → ℝ := fun x ↦ if x ∈ LMLExplore.simplex α then x else u0 with hρ
  have hρm : Measurable ρ :=
    Measurable.ite (LMLExplore.isClosed_simplex (α := α)).measurableSet measurable_id
      measurable_const
  have hρmem : ∀ x, ρ x ∈ LMLExplore.simplex α := fun x ↦ by
    simp only [hρ]
    split_ifs with h
    exacts [h, LMLExplore.uniform_mem_simplex α]
  have hρid : ∀ x ∈ LMLExplore.simplex α, ρ x = x := fun x hx ↦ by
    simp only [hρ]
    split_ifs
    rfl
  -- one uniform `(α → [0, 1])` per cell, from `U`
  set Lα := Measure.pi fun _ : α ↦ (volume : Measure I) with hLα
  set ρm : Measure (Fin g.m → α → I) := Measure.pi fun _ : Fin g.m ↦ Lα with hρm'
  obtain ⟨f, hf, hfρ⟩ := ρm.exists_measurable_map_eq
  set sp : ℝ → Fin g.m → α → I := fun u ↦ f (Set.projIcc 0 1 zero_le_one u) with hspdef
  have hsp : Measurable sp := hf.comp continuous_projIcc.measurable
  have hsplaw : P.map (fun ω ↦ sp (U ω)) = ρm := by
    have hpU : Measurable fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) :=
      continuous_projIcc.measurable.comp hM.measurable_U
    rw [show (fun ω ↦ sp (U ω)) = f ∘ fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) from rfl,
      ← Measure.map_map hf hpU, map_projIcc_U hM, hfρ]
  set vv : (Fin g.m → α → I) → ℕ → α → I := fun w j ↦ if hj : j < g.m then w ⟨j, hj⟩ else 0
    with hvv
  have hvvm : ∀ j, Measurable fun w : Fin g.m → α → I ↦ vv w j := fun j ↦ by
    simp only [hvv]
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  -- the policy: the allocation of the first `n` decisions, and the decisions by recursion
  set apath : (ℕ → α → ℝ) → ℕ → C(I, α → ℝ) := fun q n ↦
    ⟨fun s ↦ ∑ l ∈ Finset.range n, g.cellTime l s • q l, by
      refine continuous_finsetSum _ fun l _ ↦ ?_
      exact ((continuous_cellTime g l).comp continuous_subtypeVal).smul continuous_const⟩
    with hapath
  have hapm : ∀ n, Measurable fun q : ℕ → α → ℝ ↦ apath q n := fun n ↦ by
    refine ContinuousMap.measurable_iff_eval.2 fun s ↦ ?_
    simp only [hapath, ContinuousMap.coe_mk]
    exact Finset.measurable_sum _ fun l _ ↦ measurable_pi_iff.2 fun k ↦
      measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply l))
  set dec : ℕ → ℝ × C(I, α → ℝ) → (ℕ → α → ℝ) → α → ℝ := fun n z q ↦
    ρ (S n (stp (tt n) z.2, apath q n) (vv (sp z.1) n k0)) with hdec
  have hdecm : ∀ n, Measurable fun w : (ℝ × C(I, α → ℝ)) × (ℕ → α → ℝ) ↦ dec n w.1 w.2 :=
    fun n ↦ hρm.comp ((hSm n).comp ((((hstpm _).comp (measurable_snd.comp measurable_fst)).prodMk
      ((hapm n).comp measurable_snd)).prodMk ((measurable_pi_apply k0).comp
        ((hvvm n).comp (hsp.comp (measurable_fst.comp measurable_fst))))))
  set Q : ℕ → ℝ × C(I, α → ℝ) → ℕ → α → ℝ := fun n z ↦
    Nat.rec (fun _ ↦ 0) (fun n q l ↦ if l = n then dec n z q else q l) n with hQ
  have hQ0 : ∀ z, Q 0 z = fun _ ↦ 0 := fun _ ↦ rfl
  have hQs : ∀ n z, Q (n + 1) z = fun l ↦ if l = n then dec n z (Q n z) else Q n z l :=
    fun _ _ ↦ rfl
  have hQm : ∀ n, Measurable (Q n) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      refine measurable_pi_iff.2 fun l ↦ ?_
      simp only [hQs]
      split_ifs
      · exact (hdecm n).comp (measurable_id.prodMk ih)
      · exact (measurable_pi_apply l).comp ih
  let π : DiscretePolicy α :=
    { grid := g
      rule := fun i z ↦ dec i z (Q i z)
      measurable_rule := fun i ↦ (hdecm i).comp (measurable_id.prodMk (hQm i))
      rule_mem := fun i z ↦ hρmem _ }
  refine ⟨π, rfl, ?_⟩
  -- the decisions of `π` are the recursion `Q` read on its observed path
  have hstop_obs : ∀ u y n N, n ≤ N → N ≤ g.m →
      stp (tt n) (π.obsFrom y (π.props u y) N) = π.obsFrom y (π.props u y) n := by
    intro u y n N hnN hN
    rw [obsFrom_eq_stop π y (π.props u y) hnN hN]
    ext s k
    simp only [hstp, ContinuousMap.coe_mk, htt' n (hnN.trans hN)]
    rfl
  have hloc : ∀ n u (x x' : C(I, α → ℝ)), stp (tt n) x = stp (tt n) x' →
      Q n (u, x) = Q n (u, x') ∧ dec n (u, x) (Q n (u, x)) = dec n (u, x') (Q n (u, x')) := by
    intro n
    induction n with
    | zero =>
      intro u x x' h
      refine ⟨rfl, ?_⟩
      simp only [hdec, h]
      rfl
    | succ n ih =>
      intro u x x' h
      have h' : stp (tt n) x = stp (tt n) x' := by
        rw [← hstp2 (tt n) (tt (n + 1)) x (httm n.le_succ), h,
          hstp2 _ _ _ (httm n.le_succ)]
      obtain ⟨h1, h2⟩ := ih u x x' h'
      have hQ' : Q (n + 1) (u, x) = Q (n + 1) (u, x') := by rw [hQs, hQs, h2, h1]
      refine ⟨hQ', ?_⟩
      simp only [hdec, h, hQ']
  have hrun : ∀ u y n, n ≤ g.m → ∀ l < n,
      π.props u y l = Q n (u, π.obsFrom y (π.props u y) n) l := by
    intro u y n
    induction n with
    | zero => intro _ l hl; omega
    | succ n ih =>
      intro hn l hl
      have hs : stp (tt n) (π.obsFrom y (π.props u y) (n + 1)) =
          stp (tt n) (π.obsFrom y (π.props u y) n) := by
        rw [hstop_obs u y n (n + 1) n.le_succ hn, hstop_obs u y n n le_rfl (by omega)]
      obtain ⟨h1, h2⟩ := hloc n u _ _ hs
      simp only [hQs]
      split_ifs with hln
      · subst hln
        rw [h2, props_of_lt π u y (show l < π.grid.m by exact hn)]
      · rw [h1]
        exact ih (by omega) l (by omega)
  -- the history of `π`: its observed path and its allocation up to `t_n`
  set Hp : ℕ → Ω → C(I, α → ℝ) × C(I, α → ℝ) := fun n ω ↦
    (π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n, apath (π.props (U ω) (Y ω)) n) with hHp
  have hmprops : Measurable fun ω ↦ π.props (U ω) (Y ω) :=
    (π.measurable_propsUpTo _).comp (hM.measurable_U.prodMk hM.measurable_Y)
  have hmHp : ∀ n, Measurable (Hp n) := fun n ↦
    (measurable_snd.comp (measurable_history hM π n)).prodMk ((hapm n).comp hmprops)
  have hapQ : ∀ u y n, n ≤ g.m →
      apath (Q n (u, π.obsFrom y (π.props u y) n)) n = apath (π.props u y) n := by
    intro u y n hn
    ext s : 1
    simp only [hapath, ContinuousMap.coe_mk]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hrun u y n hn l (Finset.mem_range.1 hl)]
  have hpdec : ∀ u y n (hn : n < g.m), π.props u y n =
      ρ (S n (π.obsFrom y (π.props u y) n, apath (π.props u y) n) (vv (sp u) n k0)) := by
    intro u y n hn
    rw [props_of_lt π u y (show n < π.grid.m by exact hn)]
    change dec n _ (Q n _) = _
    simp only [hdec]
    rw [hstop_obs u y n n le_rfl hn.le, hapQ u y n hn.le]
  -- the masks of the unused uniforms
  set mask : ℕ → (Fin g.m → α → I) → Fin g.m → α → I := fun n v j ↦
    if (j : ℕ) < n then 0 else v j with hmask
  set ν : ℕ → Measure (Fin g.m → α → I) := fun n ↦ ρm.map (mask n) with hν
  have hmmask : ∀ n, Measurable (mask n) := fun n ↦ measurable_pi_iff.2 fun j ↦ by
    simp only [hmask]
    split_ifs
    exacts [measurable_const, measurable_pi_apply _]
  have hmsp : Measurable fun ω ↦ sp (U ω) := hsp.comp hM.measurable_U
  have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := by
    have : ∀ᵐ y ∂(P.map Y), ∀ k, y k 0 = 0 := by
      rw [map_Y_eq_pi_wienerMeasure hM]
      exact Filter.eventually_all.2 fun k ↦
        (measurePreserving_eval (fun _ : α ↦ TauCeti.wienerMeasure) k).quasiMeasurePreserving.ae
          TauCeti.ae_eval_zero_wienerMeasure
    exact ae_of_ae_map hM.measurable_Y.aemeasurable this
  have hind : ∀ n ≤ g.m,
      P.map (fun ω ↦ (Hp n ω, mask n (sp (U ω)))) = (P'.map (H n)).prod (ν n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hH0 : ∀ ω, H 0 ω = (0, 0) := fun ω ↦ by
        have h0 : tt 0 = 0 := g.t_zero
        simp only [hH, h0]
        refine Prod.ext ?_ ?_ <;> ext s k <;>
          simp [hstp, hX0, hτ0]
      have hHp0 : (fun ω ↦ (Hp 0 ω, mask 0 (sp (U ω)))) =ᵐ[P]
          (fun w ↦ (((0 : C(I, α → ℝ)), (0 : C(I, α → ℝ))), w)) ∘ fun ω ↦ sp (U ω) := by
        filter_upwards [hY0] with ω hω
        simp only [Function.comp_apply, hHp, hmask, Nat.not_lt_zero, ite_false, Prod.mk.injEq,
          and_true]
        refine ⟨?_, ?_⟩ <;> ext s k
        · simp [DiscretePolicy.obsFrom, DiscretePolicy.allocFrom, hω k]
        · simp [hapath]
      rw [Measure.map_congr hHp0, ← Measure.map_map measurable_prodMk_left hmsp, hsplaw,
        show P'.map (H 0) = Measure.dirac ((0 : C(I, α → ℝ)), (0 : C(I, α → ℝ))) by
          rw [show H 0 = fun _ ↦ ((0 : C(I, α → ℝ)), (0 : C(I, α → ℝ))) from funext hH0,
            Measure.map_const, measure_univ, one_smul],
        Measure.dirac_prod]
      congr 1
      simp only [hν]
      rw [show mask 0 = id from funext fun v ↦ funext fun j ↦ by simp [hmask], Measure.map_id]
    | succ n ih =>
      intro hn
      have hnm : n < g.m := by omega
      have ih := ih hnm.le
      set i : Fin g.m := ⟨n, hnm⟩ with hi
      have hdt : ((g.t i.succ : ℝ) - g.t i.castSucc) = Δ n := by
        rw [grid_time_succ, grid_time_castSucc]
      have hΔ0 : 0 ≤ Δ n := sub_nonneg.2 (time_mono g n.le_succ)
      have httn : (tt n : ℝ) = g.time n := by rw [htt' n hnm.le, time_eq g hnm.le]
      set μ := P'.map (H n) with hμ
      set κn := condDistrib (pp n) (H n) P' with hκn
      set β : (C(I, α → ℝ) × C(I, α → ℝ)) × (α → ℝ) → α → ℝ := fun x k ↦ Δ n * x.2 k with hβ
      have hmβ : Measurable β := measurable_pi_iff.2 fun k ↦
        measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)
      have hμ1 : μ ⊗ₘ κn = P'.map fun ω ↦ (H n ω, pp n ω) :=
        compProd_map_condDistrib (hHm n hnm.le).aemeasurable (hppm n).aemeasurable
      -- the side of `P'`: Step 1
      have hlt : (g.t i.castSucc : ℝ) ≤ g.t i.succ :=
        Subtype.coe_le_coe.2 (g.strictMono.monotone (Fin.castSucc_le_succ i))
      have hPc : ∀ s : I, ((Set.projIcc 0 1 zero_le_one ((g.t i.castSucc : ℝ) +
          s * ((g.t i.succ : ℝ) - g.t i.castSucc)) : I) : ℝ) =
            (g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) - g.t i.castSucc) := fun s ↦ by
        have h1 : (g.t i.castSucc : ℝ) ≤ (g.t i.castSucc : ℝ) +
            s * ((g.t i.succ : ℝ) - g.t i.castSucc) :=
          le_add_of_nonneg_right (mul_nonneg s.property.1 (sub_nonneg.2 hlt))
        have h2 : (g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) - g.t i.castSucc) ≤ g.t i.succ := by
          nlinarith [s.property.2]
        rw [Set.projIcc_of_mem _
          ⟨(g.t i.castSucc).property.1.trans h1, h2.trans (g.t i.succ).property.2⟩]
      have hmem : ∀ s : I, g.t i.castSucc ≤ Set.projIcc 0 1 zero_le_one ((g.t i.castSucc : ℝ) +
          s * ((g.t i.succ : ℝ) - g.t i.castSucc)) ∧ Set.projIcc 0 1 zero_le_one
          ((g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) - g.t i.castSucc)) ≤ g.t i.succ := by
        intro s
        refine ⟨Subtype.coe_le_coe.1 ?_, Subtype.coe_le_coe.1 ?_⟩ <;> rw [hPc s]
        · exact le_add_of_nonneg_right (mul_nonneg s.property.1 (sub_nonneg.2 hlt))
        · nlinarith [s.property.2]
      have hcs : g.t i.castSucc = tt n := by rw [htt' n hnm.le]; rfl
      have hcellX : ∀ ω (s : I) k, g.cellPath i (X ω) s k = √(pp n ω k) *
          (B (Set.projIcc 0 1 zero_le_one (tt n + s * Δ n)) ω k - B (tt n) ω k) := by
        intro ω s k
        have hts : (tt n : ℝ) + s * Δ n = (g.t i.castSucc : ℝ) + s * ((g.t i.succ : ℝ) -
            g.t i.castSucc) := by rw [hdt, htt' n hnm.le]; rfl
        simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, Pi.sub_apply, hts]
        rw [hX ω i _ (hmem s).1 (hmem s).2 k]
        simp only [hcs, hpp, hnm, dite_true]
        ring
      have hcellτ : ∀ ω (s : I) k, g.cellPath i (τ ω) s k = (s * Δ n) * pp n ω k := by
        intro ω s k
        simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, Pi.sub_apply]
        rw [hτ ω i _ (hmem s).1 (hmem s).2 k, hPc s, hdt]
        simp only [hpp, hnm, dite_true]
        ring
      have hP'c := map_cellPath_eq_compProd hM G hBa hBc hBi hBl (tt n) hΔ0
        (by rw [httn]; simp only [hΔ]; linarith [(g.t ⟨min (n + 1) g.m, by omega⟩).property.2,
          show g.time (n + 1) ≤ 1 from (time_eq g hn).symm ▸ (g.t _).property.2]) hγ
        (Z := fun ω ↦ (H n ω, pp n ω)) ((hHG n hnm.le).prodMk (hppG n hnm))
        (q := Prod.snd) measurable_snd (c := fun ω ↦ g.cellPath i (X ω)) hcellX
      rw [← hμ1] at hP'c
      have hHs : H (n + 1) = fun ω ↦ Gl n (H n ω, pp n ω) (g.cellPath i (X ω)) := by
        funext ω
        simp only [hH, hGl]
        refine Prod.ext ?_ ?_ <;> ext s k
        · have h := congrFun (stop_succ_eq_glue g hnm (X ω) s) k
          simp only [hstp, hglue, ContinuousMap.coe_mk, htt' n hnm.le, htt' (n + 1) hn, hθ]
          exact h
        · have h := congrFun (stop_succ_eq_glue g hnm (τ ω) s) k
          simp only [hstp, hglue, hlin, ContinuousMap.coe_mk, htt' n hnm.le, htt' (n + 1) hn,
            hθ] at h ⊢
          rw [h, Pi.add_apply, hcellτ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcellm : Measurable fun ω ↦ g.cellPath i (X ω) := by
        have hc : Continuous (g.cellPath (α := α) i) := by
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          simp only [TimeGrid.cellPath, ContinuousMap.coe_mk, Function.uncurry_def]
          fun_prop
        refine hc.measurable.comp (measurable_continuousMap_unitInterval_of_eval fun s ↦ ?_)
        have hlast : s ≤ g.t ⟨g.m, by omega⟩ := by
          rw [show (⟨g.m, by omega⟩ : Fin (g.m + 1)) = Fin.last g.m from rfl, g.t_last]
          exact unitInterval.le_one'
        exact (hXm g.m le_rfl s hlast).mono (G.le _) le_rfl
      have hFP' : P'.map (H (n + 1)) =
          ((μ ⊗ₘ κn) ⊗ₘ γ.comap β hmβ).map (Function.uncurry (Gl n)) := by
        rw [← hP'c, Measure.map_map (hmGl n) (((hHm n hnm.le).prodMk (hppm n)).prodMk hcellm),
          hHs]
        rfl
      -- the side of `π`: the history, the decision, and the unused uniforms
      set ν' := ν (n + 1) with hν'
      have hpPP : P'.map (fun ω ↦ (H n ω, pp n ω)) = μ ⊗ₘ κn.map ρ := by
        rw [Measure.compProd_map hρm, hμ1, Measure.map_map (measurable_id.prodMap hρm)
          ((hHm n hnm.le).prodMk (hppm n))]
        congr 1
        funext ω
        simp only [Function.comp_apply, Prod.map, id, hρid _ (hpp_mem n hnm ω)]
      have : IsMarkovKernel (κn.map ρ) := Kernel.IsMarkovKernel.map _ hρm
      have hFlaw : (μ.prod Lα).map (fun x ↦ (x.1, ρ (S n x.1 (x.2 k0)))) = μ ⊗ₘ κn.map ρ := by
        refine prod_map_eq_compProd μ Lα (κn.map ρ)
          (f := fun h v ↦ ρ (S n h (v k0))) ?_ fun h ↦ ?_
        · exact hρm.comp ((hSm n).comp (measurable_fst.prodMk
            ((measurable_pi_apply k0).comp measurable_snd)))
        · have hSh : Measurable (S n h) := (hSm n).comp measurable_prodMk_left
          rw [Kernel.map_apply _ hρm, ← hSκ n h, Measure.map_map hρm hSh,
            show (fun v : α → I ↦ ρ (S n h (v k0))) = (ρ ∘ S n h) ∘ fun v ↦ v k0 from rfl,
            ← Measure.map_map (hρm.comp hSh) (measurable_pi_apply k0),
            (measurePreserving_eval (fun _ : α ↦ (volume : Measure I)) k0).map_eq]
      have hE : (ν n).map (fun w ↦ (vv w n, mask (n + 1) w)) = Lα.prod ν' := by
        have hEm : Measurable fun w : Fin g.m → α → I ↦ (vv w n, mask (n + 1) w) :=
          (hvvm n).prodMk (hmmask _)
        rw [hν, Measure.map_map hEm (hmmask n)]
        have e1 : (fun w ↦ (vv w n, mask (n + 1) w)) ∘ mask n = Prod.swap ∘
            fun v : Fin g.m → α → I ↦ ((fun j : Fin g.m ↦ if (j : ℕ) < n + 1 then 0 else v j),
              v ⟨n, hnm⟩) := by
          funext v
          simp only [Function.comp_apply, hvv, hnm, dite_true, hmask, Prod.swap_prod_mk,
            Prod.mk.injEq, lt_irrefl, ite_false, true_and]
          funext j
          split_ifs <;> first | rfl | omega
        have hm2 : Measurable fun v : Fin g.m → α → I ↦
            ((fun j : Fin g.m ↦ if (j : ℕ) < n + 1 then 0 else v j), v ⟨n, hnm⟩) :=
          (hmmask (n + 1)).prodMk (measurable_pi_apply _)
        rw [e1, ← Measure.map_map measurable_swap hm2, map_mask_succ hnm, Measure.prod_swap]
      have hD : P.map (fun ω ↦ ((Hp n ω, π.props (U ω) (Y ω) n), mask (n + 1) (sp (U ω)))) =
          (μ ⊗ₘ κn).prod ν' := by
        have hΦ1 : Measurable fun x : (C(I, α → ℝ) × C(I, α → ℝ)) × (Fin g.m → α → I) ↦
            (x.1, vv x.2 n, mask (n + 1) x.2) :=
          measurable_fst.prodMk (((hvvm n).comp measurable_snd).prodMk
            ((hmmask _).comp measurable_snd))
        have hF : Measurable fun x : (C(I, α → ℝ) × C(I, α → ℝ)) × (α → I) ↦
            (x.1, ρ (S n x.1 (x.2 k0))) :=
          measurable_fst.prodMk (hρm.comp ((hSm n).comp (measurable_fst.prodMk
            ((measurable_pi_apply k0).comp measurable_snd))))
        have e2 : (fun ω ↦ ((Hp n ω, π.props (U ω) (Y ω) n), mask (n + 1) (sp (U ω)))) =
            (Prod.map (fun x : (C(I, α → ℝ) × C(I, α → ℝ)) × (α → I) ↦
              (x.1, ρ (S n x.1 (x.2 k0)))) id ∘ MeasurableEquiv.prodAssoc.symm) ∘
              (fun x ↦ (x.1, vv x.2 n, mask (n + 1) x.2)) ∘
              fun ω ↦ (Hp n ω, mask n (sp (U ω))) := by
          funext ω
          simp only [Function.comp_apply, Prod.map, id, MeasurableEquiv.prodAssoc,
            MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.prodAssoc_symm_apply,
            hpdec (U ω) (Y ω) n hnm, hHp, Prod.mk.injEq, true_and]
          refine ⟨?_, ?_⟩
          · simp only [hvv, hnm, dite_true, hmask, lt_irrefl, ite_false]
          · funext j
            simp only [hmask]
            split_ifs <;> first | rfl | omega
        have hmHV : Measurable fun ω ↦ (Hp n ω, mask n (sp (U ω))) :=
          (hmHp n).prodMk ((hmmask n).comp hmsp)
        rw [e2, ← Measure.map_map ((hF.prodMap measurable_id).comp
            MeasurableEquiv.prodAssoc.symm.measurable) (hΦ1.comp hmHV),
          ← Measure.map_map hΦ1 hmHV, ih]
        have e3 : (fun x : (C(I, α → ℝ) × C(I, α → ℝ)) × (Fin g.m → α → I) ↦
            (x.1, vv x.2 n, mask (n + 1) x.2)) =
            Prod.map id fun w ↦ (vv w n, mask (n + 1) w) := rfl
        rw [e3, ← Measure.map_prod_map _ _ measurable_id ((hvvm n).prodMk (hmmask _)),
          Measure.map_id, hE, ← Measure.map_map (hF.prodMap measurable_id)
            MeasurableEquiv.prodAssoc.symm.measurable,
          ← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map,
          ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, hFlaw, ← hpPP, hμ1]
      -- one step on the side of `π`: `lem:g-disc`(a)
      set A : ℝ × C(I, α → ℝ) → ((C(I, α → ℝ) × C(I, α → ℝ)) × (α → ℝ)) ×
          (Fin g.m → α → I) :=
        fun z ↦ (((stp (tt n) z.2, apath (Q n z) n), dec n z (Q n z)), mask (n + 1) (sp z.1))
        with hA
      have hmA : Measurable A :=
        ((((hstpm _).comp measurable_snd).prodMk ((hapm n).comp (hQm n))).prodMk
          ((hdecm n).comp (measurable_id.prodMk (hQm n)))).prodMk
          ((hmmask _).comp (hsp.comp measurable_fst))
      have hb := map_cell_eq_compProd hM π i hγ hmA (hmβ.comp measurable_fst)
        (fun z ↦ by funext k; simp only [hβ, hA, Function.comp_apply]; rw [← hdt])
        (B := id) measurable_id
      rw [Kernel.map_id] at hb
      have hAeq : ∀ ω, A (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) (i : ℕ)) =
          ((Hp n ω, π.props (U ω) (Y ω) n), mask (n + 1) (sp (U ω))) := by
        intro ω
        have hdn : dec n (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n)
            (Q n (U ω, π.obsFrom (Y ω) (π.props (U ω) (Y ω)) n)) = π.props (U ω) (Y ω) n :=
          (props_of_lt π (U ω) (Y ω) (show n < π.grid.m from hnm)).symm
        simp only [hA, hHp]
        rw [hstop_obs (U ω) (Y ω) n n le_rfl hnm.le, hapQ (U ω) (Y ω) n hnm.le, hdn]
      simp_rw [hAeq] at hb
      have hcθ : ∀ s : I, ((θ n s : I) : ℝ) * Δ n = g.cellTime n s := fun s ↦ by
        have hpos := sub_pos.2 (time_lt_time_succ g hnm)
        simp only [hθ, hΔ]
        rw [Set.projIcc_of_mem _ ⟨div_nonneg (cellTime_nonneg g n s) hpos.le,
          (div_le_one hpos).2 (cellTime_le g n s)⟩]
        field_simp
      have hHp1 : ∀ ω, Hp (n + 1) ω =
          Gl n (Hp n ω, π.props (U ω) (Y ω) n) (g.cellPath i (π.obs (U ω) (Y ω))) := by
        intro ω
        simp only [hHp, hGl]
        refine Prod.ext ?_ ?_
        · ext s k
          have h1 := obsFrom_eq_stop π (Y ω) (π.props (U ω) (Y ω)) (j := n + 1) hn le_rfl
          have h0 := obsFrom_eq_stop π (Y ω) (π.props (U ω) (Y ω)) (j := n) hnm.le le_rfl
          rw [h1, h0]
          simp only [hglue, ContinuousMap.coe_mk]
          exact congrFun (stop_succ_eq_glue g hnm (π.obs (U ω) (Y ω)) s) k
        · ext s k
          simp only [hapath, hglue, hlin, ContinuousMap.coe_mk, Finset.sum_range_succ,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcθ]
      have hmP : Measurable fun ω ↦ (((Hp n ω, π.props (U ω) (Y ω) n), mask (n + 1) (sp (U ω))),
          g.cellPath i (π.obs (U ω) (Y ω))) :=
        (((hmHp n).prodMk ((measurable_pi_apply n).comp hmprops)).prodMk
          ((hmmask _).comp hmsp)).prodMk (measurable_cell hM π i)
      have hmΦ2 : Measurable fun x : (((C(I, α → ℝ) × C(I, α → ℝ)) × (α → ℝ)) ×
          (Fin g.m → α → I)) × C(I, α → ℝ) ↦ (Gl n x.1.1 x.2, x.1.2) :=
        ((hmGl n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)
      have hlhs : (fun ω ↦ (Hp (n + 1) ω, mask (n + 1) (sp (U ω)))) =
          (fun x : (((C(I, α → ℝ) × C(I, α → ℝ)) × (α → ℝ)) × (Fin g.m → α → I)) ×
            C(I, α → ℝ) ↦ (Gl n x.1.1 x.2, x.1.2)) ∘
          fun ω ↦ (((Hp n ω, π.props (U ω) (Y ω) n), mask (n + 1) (sp (U ω))),
            g.cellPath i (π.obs (U ω) (Y ω))) := by
        funext ω
        simp only [Function.comp_apply, hHp1 ω]
      simp only [id] at hb
      have hstep := map_compProd_comap_fst (μ ⊗ₘ κn) ν' (γ.comap β hmβ) (hmGl n)
      rw [hlhs, ← Measure.map_map hmΦ2 hmP, hb, hD, hFP']
      exact hstep
  have hlaw : P.map (Hp g.m) = P'.map (H g.m) := by
    have h1 := congrArg (fun μ ↦ μ.map Prod.fst) (hind g.m le_rfl)
    rw [Measure.map_map measurable_fst (f := fun ω ↦ (Hp g.m ω, mask g.m (sp (U ω))))
        ((hmHp _).prodMk ((hmmask _).comp hmsp)),
      Measure.map_fst_prod, measure_univ, one_smul] at h1
    exact h1
  have hHlast : H g.m = fun ω ↦ (X ω, τ ω) := by
    funext ω
    have h1 : tt g.m = 1 := by
      rw [htt' g.m le_rfl]
      exact g.t_last
    simp only [hH, h1]
    refine Prod.ext ?_ ?_ <;> ext s k <;> simp [hstp, min_eq_left unitInterval.le_one']
  rw [DiscretePolicy.law, show (fun ω ↦ π.run (U ω) (Y ω)) = Hp g.m from rfl, hlaw, hHlast]

end Main

end Incognita.P001
