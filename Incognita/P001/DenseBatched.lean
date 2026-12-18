/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.DenseRefine
public import Incognita.P001.StepConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # P001, `lem:g-dense`: batched policies with continuous rules are dense around discrete ones

Step 2 of the paper's proof of `lem:g-dense` (the frozen statement
`Incognita.Statements.P001.batched_dense`, proved in `BatchedDense.lean`), after the construction of
`Incognita.P001.DenseRefine`, and its combination with Step 1 (`Incognita.P001.DenseLusin`).

* `tendsto_props_refine`: the paper's induction on the cells. If the proportions `P^n_i` are the
  rules `F_i` applied to the interpolations, on grids of mesh tending to `0`, of the observed paths
  of the proportions `P^n` themselves, then `P^n_i → p_i`, the proportions of `π`: by induction on
  `i`, the paths observed up to `t_i` converge uniformly, the interpolation error is at most the
  modulus of continuity of the limit path at the mesh (`interp_spec`), and `F_i` is continuous.
* `exists_seq_batched_of_continuous`: Step 2, a discrete policy with continuous rules is the weak
  limit of batched policies with continuous rules (pathwise convergence of the runs where
  `Y(0) = 0`, then dominated convergence).
* `exists_seq_batched`: Steps 1 and 2: for every discrete policy `π`, `Q^π` is the weak limit of
  laws of batched policies with continuous rules.
* `closure_batched_eq`: hence the weak closures of the laws of the discrete policies and of the
  batched policies with continuous rules are equal. With the first claim of `lem:g-step`
  (`discrete_dense`), this is Step 3 of the paper's proof (its diagonal argument).
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

/-- A convex combination of two points of `ℝ` within `ε` of `w` is within `ε` of `w`. -/
lemma abs_convex_sub_le {a b w θ ε : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ha : |a - w| ≤ ε)
    (hb : |b - w| ≤ ε) : |a + θ * (b - a) - w| ≤ ε := by
  have h : a + θ * (b - a) - w = (1 - θ) * (a - w) + θ * (b - w) := by ring
  rw [h]
  calc |(1 - θ) * (a - w) + θ * (b - w)| ≤ |(1 - θ) * (a - w)| + |θ * (b - w)| := abs_add_le _ _
    _ = (1 - θ) * |a - w| + θ * |b - w| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hθ.2), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * ε + θ * ε := by
        gcongr
        · exact sub_nonneg.2 hθ.2
        · exact hθ.1
    _ = ε := by ring

/-- **`lem:g-dense`, Step 2: the induction on the cells** [INC-P001, Lemma `lem:g-dense`]. Let `π`
have continuous rules, and for each `n` let `g'_n` be a grid of mesh at most `ρ_n → 0` whose point
of index `K_n(i)` is `t_i`. If the proportions `P^n_i` are `F_i` applied to the linear
interpolation of the values, at the points of `g'_n` up to `t_i`, of the path observed with the
proportions `P^n`, then `P^n_i → p_i` for every cell `i`. -/
lemma tendsto_props_refine (π : DiscretePolicy α) (hπ : ∀ i, Continuous (π.rule i)) (u : ℝ)
    (y : α → C(ℝ≥0, ℝ)) (g' : ℕ → TimeGrid) (K : ℕ → ℕ → ℕ)
    (hK : ∀ n, ∀ i ≤ π.grid.m, K n i ≤ (g' n).m)
    (ht : ∀ n, ∀ i ≤ π.grid.m, (g' n).time (K n i) = π.grid.time i)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hmesh : ∀ n c, (g' n).time (c + 1) - (g' n).time c ≤ ρ n) (P : ℕ → ℕ → α → ℝ)
    (hP : ∀ n i (hi : i < π.grid.m), ∃ z : C(I, α → ℝ), P n i = π.rule ⟨i, hi⟩ (u, z) ∧
      ∀ s : I, z s = π.obsFrom y (P n) π.grid.m ((g' n).t ⟨min 0 (g' n).m, by omega⟩) +
        ∑ e ∈ Finset.range (K n i), ((g' n).cellTime e s /
          ((g' n).time (e + 1) - (g' n).time e)) •
          (π.obsFrom y (P n) π.grid.m ((g' n).t ⟨min (e + 1) (g' n).m, by omega⟩) -
            π.obsFrom y (P n) π.grid.m ((g' n).t ⟨min e (g' n).m, by omega⟩))) :
    ∀ i < π.grid.m, Tendsto (fun n ↦ P n i) atTop (𝓝 (π.props u y i)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  -- the paths observed up to `t_i` converge
  set X : ℕ → C(I, α → ℝ) := fun n ↦ π.obsFrom y (P n) i with hXeq
  set x : C(I, α → ℝ) := π.obsFrom y (π.props u y) i with hxeq
  have hX : Tendsto X atTop (𝓝 x) := by
    set q : ℕ → ℕ → α → ℝ := fun n j ↦ if j < i then P n j else 0 with hqeq
    set q₀ : ℕ → α → ℝ := fun j ↦ if j < i then π.props u y j else 0 with hq₀eq
    have hq : Tendsto q atTop (𝓝 q₀) := by
      refine tendsto_pi_nhds.2 fun j ↦ ?_
      by_cases hj : j < i
      · simpa [hqeq, hq₀eq, hj] using ih j hj (hj.trans hi)
      · simp [hqeq, hq₀eq, hj]
    have h1 : ∀ n, X n = π.obsFrom y (q n) i := fun n ↦
      obsFrom_congr π y fun j hj ↦ by simp [hqeq, hj]
    have h2 : x = π.obsFrom y q₀ i := obsFrom_congr π y fun j hj ↦ by simp [hq₀eq, hj]
    rw [show X = fun n ↦ π.obsFrom y (q n) i from funext h1, h2]
    exact ((continuous_obsFrom π i).tendsto (y, q₀)).comp (tendsto_const_nhds.prodMk_nhds hq)
  choose z hzP hz using fun n ↦ hP n i hi
  -- the interpolations converge to the path observed up to `t_i`
  have hzx : Tendsto z atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδx⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 4) (by positivity)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hX (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hρ δ hδ
    refine ⟨max N1 N2, fun n hn ↦ ?_⟩
    have hXn := hN1 n (le_of_max_le_left hn)
    have hρn : ρ n < δ := by
      have := hN2 n (le_of_max_le_right hn)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : (0 : ℝ) ≤ ε / 2)).2
      fun s ↦ ?_) (by linarith)
    set V : ℕ → α → ℝ := fun e ↦
      π.obsFrom y (P n) π.grid.m ((g' n).t ⟨min e (g' n).m, by omega⟩) with hV
    obtain ⟨d, hd, θ, hθ, hdθ, h1, h2, hint⟩ :=
      interp_spec (α := α → ℝ) (g' n) (hK n i hi.le) (unitInterval.nonneg s)
    rw [(hz n s).trans (hint V), ht n i hi.le] at *
    -- the point `r = min s t_i` and the values near it
    have hr0 : 0 ≤ min (s : ℝ) (π.grid.time i) := le_min (unitInterval.nonneg s) (time_nonneg _ _)
    have hr1 : min (s : ℝ) (π.grid.time i) ≤ 1 := (min_le_left _ _).trans (unitInterval.le_one s)
    set r : I := ⟨min (s : ℝ) (π.grid.time i), hr0, hr1⟩ with hreq
    have hxs : x s = x r := obsFrom_apply_eq π y _ i (by
      simp only [hreq]
      rw [min_eq_left (min_le_right _ _)])
    have hVe : ∀ e ≤ K n i, |(g' n).time e - r| < δ → ∀ k, |V e k - x s k| ≤ ε / 2 := by
      intro e he hed k
      have hte : (g' n).time e ≤ π.grid.time i := (ht n i hi.le) ▸ time_mono _ he
      have hVX : V e = X n ((g' n).t ⟨min e (g' n).m, by omega⟩) :=
        obsFrom_apply_of_le π y (P n) hi.le hte
      rw [hVX, hxs]
      have ha : |X n ((g' n).t ⟨min e (g' n).m, by omega⟩) k -
          x ((g' n).t ⟨min e (g' n).m, by omega⟩) k| ≤ ε / 4 := by
        rw [← Real.dist_eq]
        refine ((dist_le_pi_dist _ _ k).trans (ContinuousMap.dist_apply_le_dist _)).trans ?_
        exact hXn.le
      have hb : |x ((g' n).t ⟨min e (g' n).m, by omega⟩) k - x r k| ≤ ε / 4 := by
        rw [← Real.dist_eq]
        refine (dist_le_pi_dist _ _ k).trans (hδx ?_).le
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hed
      calc |X n ((g' n).t ⟨min e (g' n).m, by omega⟩) k - x r k|
          ≤ |X n ((g' n).t ⟨min e (g' n).m, by omega⟩) k -
              x ((g' n).t ⟨min e (g' n).m, by omega⟩) k| +
            |x ((g' n).t ⟨min e (g' n).m, by omega⟩) k - x r k| := abs_sub_le _ _ _
        _ ≤ ε / 2 := by linarith
    have hmn := hmesh n d
    have hd1 : |(g' n).time d - r| < δ := by
      rw [abs_sub_lt_iff]; simp only [hreq]; constructor <;> linarith
    refine (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_
    rw [Real.dist_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rcases hdθ with hdK | rfl
    · have hd2 : |(g' n).time (d + 1) - r| < δ := by
        rw [abs_sub_lt_iff]; simp only [hreq]; constructor <;> linarith
      exact abs_convex_sub_le hθ (hVe d hd hd1 k) (hVe (d + 1) hdK hd2 k)
    · simpa using hVe d hd hd1 k
  rw [props_of_lt π u y hi]
  simp_rw [hzP]
  exact ((hπ ⟨i, hi⟩).tendsto _).comp (tendsto_const_nhds.prodMk_nhds hzx)

/-- **`lem:g-dense`, Step 2** [INC-P001, Lemma `lem:g-dense`]: a discrete policy `π` with
continuous rules is the weak limit of batched policies with continuous rules: the batched policies
`π_N` of the refinements of its grid into `N = n + 1` parts per cell (`exists_refine`,
`exists_batched_refine`), whose runs converge to that of `π` on every path with `Y(0) = 0`
(`run_refine`, `tendsto_props_refine`), hence almost surely; the laws converge by dominated
convergence. -/
theorem exists_seq_batched_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (hπ : ∀ i, Continuous (π.rule i)) :
    ∃ π' : ℕ → DiscretePolicy α, (∀ n, (π' n).IsBatchedContinuous) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π' n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂π.law P U Y)) := by
  have := hM.isProbabilityMeasure
  choose g' hm ht hcell hmesh using fun n : ℕ ↦ exists_refine π.grid (Nat.succ_pos n)
  choose π' hg hbc hrule using fun n : ℕ ↦
    exists_batched_refine π hπ (Nat.succ_pos n) (g' n) (hm n)
  refine ⟨π', hbc, fun φ ↦ ?_⟩
  -- the run as a function of the proportions of the cells of `π`
  set Φ : (ℕ → α → ℝ) → (α → C(ℝ≥0, ℝ)) → Omega α := fun q y ↦
    (π.obsFrom y q π.grid.m, ⟨fun s ↦ π.allocFrom q π.grid.m s,
      (π.continuous_allocFrom _ _).comp continuous_subtypeVal⟩) with hΦ
  have hΦc : ∀ y, Continuous fun q ↦ Φ q y := fun y ↦ by
    refine ((continuous_obsFrom π _).comp (continuous_const.prodMk continuous_id)).prodMk ?_
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_allocFrom_uncurry π _).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hΦcongr : ∀ y {q q' : ℕ → α → ℝ}, (∀ j < π.grid.m, q j = q' j) → Φ q y = Φ q' y := by
    intro y q q' h
    refine Prod.ext (obsFrom_congr π y h) ?_
    ext s k
    simp only [hΦ, ContinuousMap.coe_mk, allocFrom_congr π h]
  -- pathwise convergence of the runs, where `y(0) = 0`
  have hrun : ∀ u y, (∀ k, y k 0 = 0) →
      Tendsto (fun n ↦ (π' n).run u y) atTop (𝓝 (π.run u y)) := by
    intro u y hy
    have hm' : ∀ n, (π' n).grid.m = π.grid.m * (n + 1) := fun n ↦ by rw [hg n]; exact hm n
    have ht' : ∀ n, ∀ i ≤ π.grid.m, (π' n).grid.time (i * (n + 1)) = π.grid.time i :=
      fun n ↦ by rw [hg n]; exact ht n
    have hR := fun n ↦ run_refine π (π' n) (Nat.succ_pos n) (hm' n) (ht' n) (hrule n) u y hy
    set Pn : ℕ → ℕ → α → ℝ := fun n i ↦ (π' n).props u y (i * (n + 1)) with hPn
    have hconv := tendsto_props_refine π hπ u y (fun n ↦ (π' n).grid) (fun n i ↦ i * (n + 1))
      (fun n i hi ↦ by rw [hm' n]; exact Nat.mul_le_mul_right _ hi) ht'
      (ρ := fun n ↦ 1 / ((n : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n c ↦ by
        have := hmesh n c
        rw [← hg n] at this
        simpa using this) Pn fun n i hi ↦ (hR n).2 i hi
    have heq : ∀ n, (π' n).run u y = Φ (Pn n) y := by
      intro n
      refine Prod.ext ?_ ?_
      · ext s k
        simp only [DiscretePolicy.run, DiscretePolicy.obs, DiscretePolicy.obsFrom,
          ContinuousMap.coe_mk, hΦ]
        rw [(hR n).1]
      · ext s k
        simp only [DiscretePolicy.run, DiscretePolicy.alloc, ContinuousMap.coe_mk, hΦ]
        rw [(hR n).1]
    have heq₀ : π.run u y = Φ (π.props u y) y := rfl
    simp_rw [heq, heq₀]
    set q : ℕ → ℕ → α → ℝ := fun n j ↦ if j < π.grid.m then Pn n j else 0 with hq
    set q₀ : ℕ → α → ℝ := fun j ↦ if j < π.grid.m then π.props u y j else 0 with hq₀
    have hqt : Tendsto q atTop (𝓝 q₀) := by
      refine tendsto_pi_nhds.2 fun j ↦ ?_
      by_cases hj : j < π.grid.m
      · simpa [hq, hq₀, hj] using hconv j hj
      · simp [hq, hq₀, hj]
    rw [show (fun n ↦ Φ (Pn n) y) = fun n ↦ Φ (q n) y from
      funext fun n ↦ hΦcongr y fun j hj ↦ by simp [hq, hj],
      hΦcongr y (q' := q₀) fun j hj ↦ by simp [hq₀, hj]]
    exact ((hΦc y).tendsto q₀).comp hqt
  -- dominated convergence
  simp_rw [integral_law_eq hM]
  have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 :=
    ae_all_iff.2 fun k ↦ (hM.brownian k).eval_zero_ae_eq_zero
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖) (fun n ↦ ?_)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ φ.norm_coe_le_norm _) ?_
  · exact (φ.continuous.measurable.comp ((π' n).measurable_run.comp
      (hM.measurable_U.prodMk hM.measurable_Y))).aestronglyMeasurable
  · filter_upwards [hY0] with ω hω
    exact (φ.continuous.tendsto _).comp (hrun (U ω) (Y ω) hω)

/-- **`lem:g-dense`, Steps 1 and 2, as a closure** [INC-P001, Lemma `lem:g-dense`]: the law `Q^π` of
every discrete policy is in the weak closure of the laws of the batched policies with continuous
rules. Step 1 (`exists_seq_continuous_rules`) approximates `Q^π` by laws of policies with
continuous rules, and Step 2 (`exists_seq_batched_of_continuous`) each of them by laws of batched
policies with continuous rules. -/
theorem law_mem_closure_batched {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α)
    (Q : ProbabilityMeasure (Omega α)) (hQ : (Q : Measure (Omega α)) = π.law P U Y) :
    Q ∈ closure {Q' : ProbabilityMeasure (Omega α) | ∃ π' : DiscretePolicy α,
      π'.IsBatchedContinuous ∧ (Q' : Measure (Omega α)) = π'.law P U Y} := by
  have := hM.isProbabilityMeasure
  have hprob : ∀ ρ : DiscretePolicy α, IsProbabilityMeasure (ρ.law P U Y) := fun ρ ↦ by
    unfold DiscretePolicy.law; infer_instance
  -- a sequence of laws in a set, converging weakly, has its limit in the closure of the set
  have hlim : ∀ (S : Set (ProbabilityMeasure (Omega α))) (ρ : ℕ → DiscretePolicy α)
      (R : ProbabilityMeasure (Omega α)),
      (∀ n, (⟨(ρ n).law P U Y, hprob _⟩ : ProbabilityMeasure (Omega α)) ∈ S) →
      (∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(ρ n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂(R : Measure _)))) →
      R ∈ closure S := fun S ρ R hS hρ ↦
    mem_closure_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hρ)
      (Eventually.of_forall hS)
  obtain ⟨π₁, hπ₁, hπ₁t⟩ := exists_seq_continuous_rules hM π
  rw [← closure_closure]
  refine hlim _ π₁ Q (fun n ↦ ?_) (by rw [hQ]; exact hπ₁t)
  obtain ⟨π₂, hπ₂, hπ₂t⟩ := exists_seq_batched_of_continuous hM (π₁ n) (hπ₁ n).2
  exact hlim _ π₂ _ (fun k ↦ ⟨π₂ k, hπ₂ k, rfl⟩) hπ₂t

/-- A point of the weak closure of the laws of the batched policies with continuous rules is the
weak limit of a sequence of them: the weak topology on the probability measures on the separable
metrizable space `Ω` is metrizable (Mathlib's Lévy–Prokhorov metric), so closures are sequential. -/
lemma exists_seq_of_mem_closure_batched {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (Q : ProbabilityMeasure (Omega α))
    (hQ : Q ∈ closure {Q' : ProbabilityMeasure (Omega α) | ∃ π' : DiscretePolicy α,
      π'.IsBatchedContinuous ∧ (Q' : Measure (Omega α)) = π'.law P U Y}) :
    ∃ π' : ℕ → DiscretePolicy α, (∀ n, (π' n).IsBatchedContinuous) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π' n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂(Q : Measure _))) := by
  obtain ⟨R, hR, hRt⟩ := mem_closure_iff_seq_limit.1 hQ
  choose π' hπ' hRπ using hR
  refine ⟨π', hπ', fun φ ↦ ?_⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hRt φ
  simpa [hRπ] using this

/-- **`lem:g-dense`, Steps 1 and 2** [INC-P001, Lemma `lem:g-dense`]: for every discrete policy
`π` there are batched policies with continuous rules `π_n` such that `Q^{π_n} → Q^π` weakly. -/
theorem exists_seq_batched {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y) (π : DiscretePolicy α) :
    ∃ π' : ℕ → DiscretePolicy α, (∀ n, (π' n).IsBatchedContinuous) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π' n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂π.law P U Y)) := by
  have := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (π.law P U Y) := by
    unfold DiscretePolicy.law; infer_instance
  exact exists_seq_of_mem_closure_batched ⟨π.law P U Y, hprob⟩
    (law_mem_closure_batched hM π _ rfl)

/-- **`lem:g-dense` from `lem:g-step`** [INC-P001, Lemma `lem:g-dense`, Step 3]: a probability
measure that is the weak limit of laws of discrete policies (as every limit policy is, by
`lem:g-step`, the frozen statement `discrete_dense`) is the weak limit of laws of batched policies
with continuous rules. The paper's diagonal argument is the sequential closure of the metrizable
weak topology: the weak closure of the laws of the discrete policies is contained in that of the
batched ones (`law_mem_closure_batched`). -/
theorem exists_seq_batched_of_discrete {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)} (hM : IsStrongModel α P U Y)
    (Q : Measure (Omega α)) [IsProbabilityMeasure Q]
    (hQ : ∃ π : ℕ → DiscretePolicy α, ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
      Tendsto (fun n ↦ ∫ ω, φ ω ∂(π n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q))) :
    ∃ π' : ℕ → DiscretePolicy α, (∀ n, (π' n).IsBatchedContinuous) ∧
      ∀ φ : BoundedContinuousFunction (Omega α) ℝ,
        Tendsto (fun n ↦ ∫ ω, φ ω ∂(π' n).law P U Y) atTop (𝓝 (∫ ω, φ ω ∂Q)) := by
  have := hM.isProbabilityMeasure
  obtain ⟨π, hπ⟩ := hQ
  have hprob : ∀ ρ : DiscretePolicy α, IsProbabilityMeasure (ρ.law P U Y) := fun ρ ↦ by
    unfold DiscretePolicy.law; infer_instance
  refine exists_seq_of_mem_closure_batched ⟨Q, inferInstance⟩ ?_
  rw [← closure_closure]
  have ht : Tendsto (β := ProbabilityMeasure (Omega α)) (fun n ↦ ⟨(π n).law P U Y, hprob _⟩)
      atTop (𝓝 ⟨Q, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hπ
  exact mem_closure_of_tendsto ht
    (Eventually.of_forall fun n ↦ law_mem_closure_batched hM (π n) _ rfl)

end Incognita.P001
