/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BridgeBatched
public import Incognita.P001.DenseLusin
public import Incognita.P001.TransferContinuous

/-! # P001, `lem:g-dense`, Step 2: refinement

Step 2 of the paper's proof of `lem:g-dense` (the frozen statement
`Incognita.Statements.P001.batched_dense`, proved in `BatchedDense.lean`):
a discrete policy `π̃` with continuous
rules `F_i` on a grid `(t_i)_{i ≤ m}` is the limit of batched policies with continuous rules. The
batched policy `π_N` lives on a grid that cuts every cell `[t_i, t_{i+1}]` into `N` equal parts
(`exists_refine`; the paper takes `{t_i} ∪ {j/N}`, any grid of mesh at most `1/N` containing the
`t_i` does), and on the cells inside `[t_i, t_{i+1}]` it plays `F_i(U, ι^i_N X)`, where `ι^i_N x` is
the linear interpolation of the values of `x` at the points of the refined grid up to `t_i`, read
as `0` at time `0` (`interp_spec`).

## Main statements

* `Incognita.P001.exists_refine`: a refinement of a grid with mesh at most `1/N`.
* `Incognita.P001.interp_spec`: the linear interpolation on a grid is, at each time, a convex
  combination of two consecutive values whose times bracket the time.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Grid

variable (g : TimeGrid)

lemma time_nonneg (j : ℕ) : 0 ≤ g.time j := unitInterval.nonneg _

lemma time_le_one (j : ℕ) : g.time j ≤ 1 := unitInterval.le_one _

/-- **A refinement of a grid**: cutting every cell `[t_i, t_{i+1}]` into `N` equal parts gives a
grid with `mN` cells, whose point of index `iN` is `t_i`, whose point of index `c` lies in the
cell `⌊c/N⌋` of the old grid, and whose mesh is at most `1/N`. -/
lemma exists_refine {N : ℕ} (hN : 0 < N) :
    ∃ g' : TimeGrid, g'.m = g.m * N ∧ (∀ i ≤ g.m, g'.time (i * N) = g.time i) ∧
      (∀ c, g.time (c / N) ≤ g'.time c ∧ g'.time (c + 1) ≤ g.time (c / N + 1)) ∧
      ∀ c, g'.time (c + 1) - g'.time c ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set Δ : ℕ → ℝ := fun i ↦ g.time (i + 1) - g.time i with hΔ
  have hΔ0 : ∀ i, 0 ≤ Δ i := fun i ↦ sub_nonneg.2 (time_mono g (Nat.le_succ i))
  have hΔ1 : ∀ i, Δ i ≤ 1 := fun i ↦ by
    simp only [hΔ]; linarith [time_nonneg g i, time_le_one g (i + 1)]
  set f : ℕ → ℝ := fun c ↦ g.time (c / N) + (c % N : ℕ) / (N : ℝ) * Δ (c / N) with hf
  have hmod : ∀ c, ((c % N : ℕ) : ℝ) / N < 1 := fun c ↦
    (div_lt_one hN').2 (by exact_mod_cast Nat.mod_lt c hN)
  have hlo : ∀ c, g.time (c / N) ≤ f c := fun c ↦
    le_add_of_nonneg_right (mul_nonneg (by positivity) (hΔ0 _))
  -- one step of the refined grid adds `Δ_i / N`
  have hstep : ∀ c, f (c + 1) = f c + Δ (c / N) / N := by
    intro c
    have hc := Nat.div_add_mod c N
    rcases lt_or_ge (c % N + 1) N with h | h
    · have h1 : (c + 1) / N = c / N := Nat.div_eq_of_lt_le
        (by rw [mul_comm]; linarith [hc, Nat.zero_le (c % N)])
        (by rw [add_mul, one_mul, mul_comm]; linarith [hc])
      have h2 : (c + 1) % N = c % N + 1 := by
        have := Nat.div_add_mod (c + 1) N
        rw [h1] at this
        omega
      simp only [hf, h1, h2]
      push_cast
      ring
    · have hl : c % N + 1 = N := le_antisymm (Nat.mod_lt c hN) h
      have h1 : (c + 1) / N = c / N + 1 := Nat.div_eq_of_lt_le
        (by rw [add_mul, one_mul, mul_comm]; linarith [hc])
        (by rw [add_mul, add_mul, one_mul, mul_comm]; linarith [hc])
      have h2 : (c + 1) % N = 0 := by
        have := Nat.div_add_mod (c + 1) N
        rw [h1] at this
        have : N * (c / N + 1) = N * (c / N) + N := by ring
        omega
      have hl' : ((c % N : ℕ) : ℝ) = N - 1 := by
        have : ((c % N + 1 : ℕ) : ℝ) = N := by exact_mod_cast hl
        push_cast at this
        linarith
      simp only [hf, h1, h2, hl', hΔ]
      field_simp
      ring
  have hhi : ∀ c, f (c + 1) ≤ g.time (c / N + 1) := fun c ↦ by
    rw [hstep]
    have hd : Δ (c / N) = g.time (c / N + 1) - g.time (c / N) := rfl
    have h0 := hΔ0 (c / N)
    have h1 : ((c % N : ℕ) : ℝ) / N + 1 / N ≤ 1 := by
      rw [← add_div, div_le_one hN']; exact_mod_cast Nat.mod_lt c hN
    have key := mul_le_mul_of_nonneg_right h1 h0
    have hfc : f c = g.time (c / N) + ((c % N : ℕ) : ℝ) / N * Δ (c / N) := rfl
    rw [hfc]
    have : Δ (c / N) / N = 1 / N * Δ (c / N) := by ring
    linarith
  have hmem : ∀ c, f c ∈ I := fun c ↦
    ⟨(time_nonneg g _).trans (hlo c), by
      rcases c with _ | c
      · simp [hf, time_zero]
      · exact (hhi c).trans (time_le_one g _)⟩
  have hfm : f (g.m * N) = 1 := by
    simp [hf, Nat.mul_mod_left, Nat.mul_div_cancel _ hN, time_m]
  have hlt : ∀ c < g.m * N, f c < f (c + 1) := by
    intro c hc
    rw [hstep]
    have : c / N < g.m := (Nat.div_lt_iff_lt_mul hN).2 hc
    have := time_lt_time_succ g this
    simp only [hΔ]
    have : 0 < (g.time (c / N + 1) - g.time (c / N)) / N := div_pos (by linarith) hN'
    linarith
  refine ⟨⟨g.m * N, fun c ↦ ⟨f c, hmem c⟩, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
  · ext; simp [hf, time_zero]
  · ext; exact hfm
  · refine Fin.strictMono_iff_lt_succ.2 fun c ↦ ?_
    exact hlt c c.isLt
  -- the time of the new grid is `f c` up to `mN`, and `1` after
  all_goals
    have htime : ∀ c, (TimeGrid.time ⟨g.m * N, fun c ↦ ⟨f c, hmem c⟩, by ext; simp [hf, time_zero],
        by ext; exact hfm, Fin.strictMono_iff_lt_succ.2 fun c ↦ hlt c c.isLt⟩ c) =
        f (min c (g.m * N)) := fun c ↦ rfl
  · intro i hi
    rw [htime, min_eq_left (Nat.mul_le_mul_right N hi)]
    simp [hf, Nat.mul_mod_left, Nat.mul_div_cancel _ hN]
  · intro c
    rw [htime, htime]
    rcases le_or_gt (c + 1) (g.m * N) with h | h
    · rw [min_eq_left h, min_eq_left (by omega)]
      exact ⟨hlo c, hhi c⟩
    · rw [min_eq_right h.le, hfm]
      have hcm : g.m ≤ c / N := (Nat.le_div_iff_mul_le hN).2 (by omega)
      rw [min_eq_right (by omega), hfm]
      have h2 : g.time (c / N + 1) = 1 := le_antisymm (time_le_one g _)
        (time_m g ▸ time_mono g (hcm.trans (Nat.le_succ _)))
      exact ⟨time_le_one g _, h2.ge⟩
  · intro c
    rw [htime, htime]
    rcases le_or_gt (c + 1) (g.m * N) with h | h
    · rw [min_eq_left h, min_eq_left (by omega), hstep, add_sub_cancel_left]
      exact div_le_div_of_nonneg_right (hΔ1 _) hN'.le
    · rw [min_eq_right h.le, min_eq_right (by omega), sub_self]
      positivity

/-- Two consecutive clamps add up: `(a ∨ (s ∧ b)) - a + (b ∨ (s ∧ c)) - b = (a ∨ (s ∧ c)) - a` for
`a ≤ b ≤ c`. -/
lemma clamp_add_clamp {a b c s : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (max a (min s b) - a) + (max b (min s c) - b) = max a (min s c) - a := by
  rcases le_total s b with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hbc), max_eq_left h]
    ring
  · rw [min_eq_right h, max_eq_right hab, max_eq_right (le_min h hbc),
      max_eq_right (hab.trans (le_min h hbc))]
    ring

/-- The cells `iN, …, iN + N - 1` of a refinement fill the cell `i` of the grid: their cell times
add up to that of the cell `i`. -/
lemma sum_cellTime_refine {g g' : TimeGrid} {N : ℕ} (ht : ∀ i ≤ g.m, g'.time (i * N) = g.time i)
    {i : ℕ} (hi : i < g.m) (s : ℝ) :
    ∑ l ∈ Finset.range N, g'.cellTime (i * N + l) s = g.cellTime i s := by
  have key : ∀ L, ∑ l ∈ Finset.range L, g'.cellTime (i * N + l) s =
      max (g'.time (i * N)) (min s (g'.time (i * N + L))) - g'.time (i * N) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih, TimeGrid.cellTime, ← add_assoc]
      exact clamp_add_clamp (time_mono g' (by omega)) (time_mono g' (by omega))
  rw [key, show i * N + N = (i + 1) * N by ring, ht i hi.le, ht (i + 1) hi, TimeGrid.cellTime]

end Grid

section Interpolation

variable {α : Type*}

/-- **The linear interpolation on a grid** (the paper's `ι^i_N`): at a time `s ≥ 0`, the path
`V_0 + ∑_{e < K} ((time spent in cell e up to s)/(t_{e+1} - t_e)) (V_{e+1} - V_e)`, which
interpolates the values `V_0, …, V_K` at `t_0, …, t_K` linearly and is constant after `t_K`, is a
convex combination `V_d + θ (V_{d+1} - V_d)` of two consecutive values whose times bracket
`min s t_K`. The index `d` and the weight `θ` do not depend on the values. -/
lemma interp_spec [AddCommGroup α] [Module ℝ α] (g : TimeGrid) {K : ℕ} (hK : K ≤ g.m) {s : ℝ}
    (hs : 0 ≤ s) :
    ∃ d ≤ K, ∃ θ ∈ Set.Icc (0 : ℝ) 1, (d < K ∨ θ = 0) ∧ g.time d ≤ min s (g.time K) ∧
      min s (g.time K) ≤ g.time (d + 1) ∧ ∀ V : ℕ → α,
        V 0 + ∑ e ∈ Finset.range K, (g.cellTime e s / (g.time (e + 1) - g.time e)) •
          (V (e + 1) - V e) = V d + θ • (V (d + 1) - V d) := by
  induction K with
  | zero =>
    refine ⟨0, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, Or.inr rfl, ?_, ?_, fun V ↦ by simp⟩
    · rw [time_zero, min_eq_right hs]
    · rw [time_zero, min_eq_right hs]
      exact time_nonneg g _
  | succ K ih =>
    obtain ⟨d, hd, θ, hθ, hdθ, h1, h2, hV⟩ := ih (Nat.le_of_succ_le hK)
    have hmono : g.time K ≤ g.time (K + 1) := time_mono g (Nat.le_succ K)
    rcases le_total s (g.time K) with h | h
    · refine ⟨d, hd.trans (Nat.le_succ K), θ, hθ, hdθ.imp_left (·.trans (Nat.lt_succ_self K)),
        ?_, ?_, fun V ↦ ?_⟩
      · rwa [min_eq_left (h.trans hmono), ← min_eq_left h]
      · rwa [min_eq_left (h.trans hmono), ← min_eq_left h]
      · rw [Finset.sum_range_succ, cellTime_of_le g h, zero_div, zero_smul, add_zero, hV]
    · have hpos : 0 < g.time (K + 1) - g.time K := sub_pos.2 (time_lt_time_succ g (by omega))
      refine ⟨K, Nat.le_succ K, g.cellTime K s / (g.time (K + 1) - g.time K),
        ⟨div_nonneg (cellTime_nonneg g K s) hpos.le,
          (div_le_one hpos).2 (cellTime_le g K s)⟩, Or.inl (Nat.lt_succ_self K), le_min h hmono,
        min_le_right _ _,
        fun V ↦ ?_⟩
      rw [Finset.sum_range_succ, ← add_assoc]
      congr 1
      have hsum : ∀ e ∈ Finset.range K, (g.cellTime e s / (g.time (e + 1) - g.time e)) •
          (V (e + 1) - V e) = V (e + 1) - V e := by
        intro e he
        have he' : e < K := Finset.mem_range.1 he
        have hpe : 0 < g.time (e + 1) - g.time e := sub_pos.2 (time_lt_time_succ g (by omega))
        rw [cellTime_of_ge g ((time_mono g he').trans h), div_self hpe.ne', one_smul]
      rw [Finset.sum_congr rfl hsum, Finset.sum_range_sub]
      abel

end Interpolation

section Policy

variable {α : Type*} [Fintype α]

/-- **The batched policy of a refinement** [INC-P001, Lemma `lem:g-dense`, Step 2]: for a discrete
policy `π` with continuous rules `F_i` and a grid `g'` with `mN` cells, there is a batched policy
with continuous rules on `g'` whose rule on the cell `c` is `F_{⌊c/N⌋}(u, z)`, where `z` is the
linear interpolation (`interp_spec`) of the values `V_0 = 0, V_e = x(t'_e)`, `1 ≤ e ≤ ⌊c/N⌋N`, of
the observed path `x` at the points of `g'`. -/
lemma exists_batched_refine (π : DiscretePolicy α) (hπ : ∀ i, Continuous (π.rule i)) {N : ℕ}
    (hN : 0 < N) (g' : TimeGrid) (hm : g'.m = π.grid.m * N) :
    ∃ π' : DiscretePolicy α, ∃ hg : π'.grid = g', π'.IsBatchedContinuous ∧
      ∀ (c : Fin π'.grid.m) (u : ℝ) (x : C(I, α → ℝ)), ∃ z : C(I, α → ℝ),
        π'.rule c (u, x) =
          π.rule ⟨c / N, (Nat.div_lt_iff_lt_mul hN).2 (hm ▸ hg ▸ c.isLt)⟩ (u, z) ∧
        ∀ V : ℕ → α → ℝ, V 0 = 0 →
          (∀ e (_he : 0 < e) (he' : e ≤ (c : ℕ)),
            V e = x (π'.grid.t ⟨e, by have := c.isLt; omega⟩)) →
          ∀ s : I, z s = V 0 + ∑ e ∈ Finset.range (c / N * N),
            (π'.grid.cellTime e s / (π'.grid.time (e + 1) - π'.grid.time e)) •
              (V (e + 1) - V e) := by
  classical
  have hdiv : ∀ c : Fin g'.m, (c : ℕ) / N < π.grid.m := fun c ↦
    (Nat.div_lt_iff_lt_mul hN).2 (hm ▸ c.isLt)
  -- the values `V_e` read by the rule of the cell `c`, from the values `x(t'_1), …, x(t'_c)`
  let W : (c : Fin g'.m) → (Fin c → α → ℝ) → ℕ → α → ℝ := fun c v e ↦
    if h : 0 < e ∧ e ≤ c then v ⟨e - 1, by omega⟩ else 0
  have hWc : ∀ c e, Continuous fun v ↦ W c v e := by
    intro c e
    simp only [W]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  let Z : (c : Fin g'.m) → (Fin c → α → ℝ) → C(I, α → ℝ) := fun c v ↦
    ⟨fun s ↦ W c v 0 + ∑ e ∈ Finset.range (c / N * N),
      (g'.cellTime e s / (g'.time (e + 1) - g'.time e)) • (W c v (e + 1) - W c v e), by
      refine continuous_const.add (continuous_finsetSum _ fun e _ ↦ ?_)
      exact ((continuous_cellTime g' e).comp continuous_subtypeVal).div_const _ |>.smul
        continuous_const⟩
  have hZc : ∀ c, Continuous (Z c) := by
    intro c
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine ((hWc c 0).comp continuous_fst).add (continuous_finsetSum _ fun e _ ↦ ?_)
    exact (((continuous_cellTime g' e).comp (continuous_subtypeVal.comp continuous_snd)).div_const
      _).smul (((hWc c (e + 1)).comp continuous_fst).sub ((hWc c e).comp continuous_fst))
  let f : (c : Fin g'.m) → ℝ × (Fin c → α → ℝ) → α → ℝ := fun c p ↦
    π.rule ⟨c / N, hdiv c⟩ (p.1, Z c p.2)
  have hfc : ∀ c, Continuous (f c) := fun c ↦
    (hπ _).comp (continuous_fst.prodMk ((hZc c).comp continuous_snd))
  let ev : (c : Fin g'.m) → C(I, α → ℝ) → Fin c → α → ℝ := fun c x j ↦
    x (g'.t ⟨j + 1, by omega⟩)
  have hev : ∀ c, Continuous (ev c) := fun c ↦ continuous_pi fun j ↦ continuous_eval_const _
  refine ⟨⟨g', fun c z ↦ f c (z.1, ev c z.2), fun c ↦
    ((hfc c).comp (continuous_fst.prodMk ((hev c).comp continuous_snd))).measurable,
    fun c z ↦ π.rule_mem _ _⟩, rfl, fun c ↦ ⟨f c, hfc c, fun u x ↦ rfl⟩,
    fun c u x ↦ ⟨Z c (ev c x), rfl, fun V hV0 hV s ↦ ?_⟩⟩
  have hW : ∀ e ≤ (c : ℕ), W c (ev c x) e = V e := by
    intro e he
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · simp [W, hV0]
    · simp only [W, ev, he0, he, and_self, ↓reduceDIte]
      rw [hV e he0 he]
      congr 2
      ext
      simp only
      omega
  have hcN : (c : ℕ) / N * N ≤ c := Nat.div_mul_le_self _ _
  change W c (ev c x) 0 + _ = _
  rw [hW 0 (Nat.zero_le _)]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := Finset.mem_range.1 he
  rw [hW e (by omega), hW (e + 1) (by omega)]

/-- The observed path of the first `n` cells agrees before `t_j`, `j ≤ n`, with that of the first
`j` cells. -/
lemma obsFrom_apply_of_le (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) {j n : ℕ}
    (hjn : j ≤ n) {t : I} (ht : (t : ℝ) ≤ π.grid.time j) :
    π.obsFrom y q n t = π.obsFrom y q j t := by
  ext k
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk, allocFrom_of_le π q hjn ht]

/-- The observed path of the first `j` cells is stopped at `t_j`. -/
lemma obsFrom_apply_eq (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) (j : ℕ)
    {t t' : I} (h : min (t : ℝ) (π.grid.time j) = min (t' : ℝ) (π.grid.time j)) :
    π.obsFrom y q j t = π.obsFrom y q j t' := by
  have key : ∀ s : ℝ, π.allocFrom q j s = π.allocFrom q j (min s (π.grid.time j)) := by
    intro s
    rcases le_total s (π.grid.time j) with hs | hs
    · rw [min_eq_left hs]
    · rw [min_eq_right hs, allocFrom_of_ge π q hs]
  ext k
  simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
  rw [key t, key t', h]

/-- The observed path starts at `y(0)`. -/
lemma obsFrom_zero (π : DiscretePolicy α) (y : α → C(ℝ≥0, ℝ)) (q : ℕ → α → ℝ) (n : ℕ) :
    π.obsFrom y q n 0 = fun k ↦ y k 0 := by
  ext k
  have : π.allocFrom q n 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [cellTime_of_le π.grid (time_nonneg _ _), zero_smul]
  simp [DiscretePolicy.obsFrom, this]

/-- **The run of the batched policy of a refinement** [INC-P001, Lemma `lem:g-dense`, Step 2]: if
the rule of the cell `c` of `π'` is `F_{⌊c/N⌋}` applied to the interpolation of the values at the
points of the grid of `π'` up to `t_{⌊c/N⌋}` (the conclusion of `exists_batched_refine`), then on
paths with `y(0) = 0` all the cells of `π'` inside `[t_i, t_{i+1}]` play `P_i`, the proportions of
the cell `iN`; the allocation of `π'` is that of the proportions `P_i` on the grid of `π`; and `P_i`
is `F_i` applied to the interpolation of the values of the observed path of the proportions `P`
at the points of the grid of `π'` up to `t_i`. -/
lemma run_refine (π π' : DiscretePolicy α) {N : ℕ} (hN : 0 < N) (hm : π'.grid.m = π.grid.m * N)
    (ht : ∀ i ≤ π.grid.m, π'.grid.time (i * N) = π.grid.time i)
    (hrule : ∀ (c : Fin π'.grid.m) (u : ℝ) (x : C(I, α → ℝ)), ∃ z : C(I, α → ℝ),
      π'.rule c (u, x) = π.rule ⟨c / N, (Nat.div_lt_iff_lt_mul hN).2 (hm ▸ c.isLt)⟩ (u, z) ∧
      ∀ V : ℕ → α → ℝ, V 0 = 0 →
        (∀ e (_he : 0 < e) (he' : e ≤ (c : ℕ)), V e = x (π'.grid.t ⟨e, by have := c.isLt; omega⟩)) →
        ∀ s : I, z s = V 0 + ∑ e ∈ Finset.range (c / N * N),
          (π'.grid.cellTime e s / (π'.grid.time (e + 1) - π'.grid.time e)) • (V (e + 1) - V e))
    (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (hy : ∀ k, y k 0 = 0) :
    (∀ s, π'.allocFrom (π'.props u y) π'.grid.m s =
      π.allocFrom (fun i ↦ π'.props u y (i * N)) π.grid.m s) ∧
    ∀ i (hi : i < π.grid.m), ∃ z : C(I, α → ℝ),
      π'.props u y (i * N) = π.rule ⟨i, hi⟩ (u, z) ∧ ∀ s : I, z s =
        π.obsFrom y (fun i ↦ π'.props u y (i * N)) π.grid.m
          (π'.grid.t ⟨min 0 π'.grid.m, by omega⟩) +
        ∑ e ∈ Finset.range (i * N), (π'.grid.cellTime e s /
          (π'.grid.time (e + 1) - π'.grid.time e)) •
          (π.obsFrom y (fun i ↦ π'.props u y (i * N)) π.grid.m
              (π'.grid.t ⟨min (e + 1) π'.grid.m, by omega⟩) -
            π.obsFrom y (fun i ↦ π'.props u y (i * N)) π.grid.m
              (π'.grid.t ⟨min e π'.grid.m, by omega⟩)) := by
  set P : ℕ → α → ℝ := fun i ↦ π'.props u y (i * N) with hP
  set V : ℕ → α → ℝ := fun e ↦ π'.obs u y (π'.grid.t ⟨min e π'.grid.m, by omega⟩) with hV
  have hV0 : V 0 = 0 := by
    simp only [hV, Nat.zero_min]
    rw [show (⟨0, _⟩ : Fin (π'.grid.m + 1)) = 0 from rfl, π'.grid.t_zero]
    simp only [DiscretePolicy.obs, obsFrom_zero, hy]
    rfl
  -- the rule of the cell `c`, at the observed path of `π'`
  have key : ∀ c (hc : c < π'.grid.m), ∃ z : C(I, α → ℝ), π'.props u y c =
      π.rule ⟨c / N, (Nat.div_lt_iff_lt_mul hN).2 (hm ▸ hc)⟩ (u, z) ∧
      ∀ s : I, z s = V 0 + ∑ e ∈ Finset.range (c / N * N),
        (π'.grid.cellTime e s / (π'.grid.time (e + 1) - π'.grid.time e)) • (V (e + 1) - V e) := by
    intro c hc
    obtain ⟨z, hz, hzV⟩ := hrule ⟨c, hc⟩ u (π'.obsFrom y (π'.props u y) c)
    refine ⟨z, (props_of_lt π' u y hc).trans hz, hzV V hV0 fun e he he' ↦ ?_⟩
    simp only [hV, DiscretePolicy.obs, min_eq_left (he'.trans hc.le)]
    refine obsFrom_apply_of_le π' y _ hc.le ?_
    exact (time_eq π'.grid (he'.trans hc.le)).symm.le.trans (time_mono π'.grid he')
  -- all the cells of `π'` inside `[t_i, t_{i+1}]` play `P_i`
  have hcell : ∀ c < π'.grid.m, π'.props u y c = P (c / N) := by
    intro c hc
    have hc0 : c / N * N < π'.grid.m := (Nat.div_mul_le_self c N).trans_lt hc
    obtain ⟨z, hz, hzs⟩ := key c hc
    obtain ⟨z₀, hz₀, hzs₀⟩ := key _ hc0
    have hdiv : c / N * N / N = c / N := Nat.mul_div_cancel _ hN
    have hzz : z = z₀ := by
      ext1 s
      rw [hzs, hzs₀, hdiv]
    simp only [hP]
    rw [hz, hz₀, hzz]
    simp only [hdiv]
  -- the allocation
  have halloc : ∀ s, π'.allocFrom (π'.props u y) π'.grid.m s = π.allocFrom P π.grid.m s := by
    intro s
    have hsum : ∀ i ≤ π.grid.m, ∑ c ∈ Finset.range (i * N), π'.grid.cellTime c s • π'.props u y c =
        ∑ j ∈ Finset.range i, π.grid.cellTime j s • P j := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hi),
          show (i + 1) * N = i * N + N by ring,
          Finset.sum_range_add, ← sum_cellTime_refine ht hi, Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl' := Finset.mem_range.1 hl
        have hdiv : (i * N + l) / N = i := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
        rw [hcell _ (by rw [hm]; nlinarith), hdiv]
    simp only [DiscretePolicy.allocFrom]
    rw [hm]
    exact hsum _ le_rfl
  have hobs : π'.obs u y = π.obsFrom y P π.grid.m := by
    ext s k
    have := halloc s
    simp only [DiscretePolicy.props] at this
    simp only [DiscretePolicy.obs, DiscretePolicy.obsFrom, ContinuousMap.coe_mk,
      DiscretePolicy.props]
    rw [this]
  refine ⟨halloc, fun i hi ↦ ?_⟩
  have hiN : i * N < π'.grid.m := by rw [hm]; exact Nat.mul_lt_mul_of_pos_right hi hN
  obtain ⟨z, hz, hzs⟩ := key _ hiN
  have hdiv : i * N / N = i := Nat.mul_div_cancel _ hN
  refine ⟨z, hz.trans (by simp only [hdiv]), fun s ↦ ?_⟩
  rw [hzs s, hdiv]
  simp only [hV, hobs]

end Policy

end Incognita.P001
