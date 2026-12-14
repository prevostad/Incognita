/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BridgeBatched
public import Incognita.P001.DiscreteCellLaw
public import Incognita.P001.DiscreteIsLimitPolicy
public import Incognita.P001.DiscreteLikelihood
public import Incognita.StochasticBandits.Minimax
public import Incognita.TransferBandits.Setting
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P001, `lem:embed`: `T`-round Gaussian policies are batched policies with grid `i/T`

The proof of the frozen statements `Incognita.Statements.P001.embed_gaussian_batched` and
`Incognita.Statements.P001.embed_gaussian` [INC-P001, Lemma `lem:embed`].

The paper's `T`-round policy is a family of Borel maps of `(U, A_1, R_1, …)`; an LML learner is a
family of kernels. LML's **array model** (`Bandits.ArrayModel`) turns the kernels into Borel maps
of a sequence of uniform seeds (`ArrayModel.algFunction`), and its run on an array of independent
rewards has the law of the interaction (`ArrayModel.isAlgEnvSeq_arrayMeasure`). The proof follows
the paper's three steps.

* **Step 1, the batched policy.** The randomization `U` gives a sequence of uniform seeds
  (Mathlib's `Measure.exists_measurable_map_eq`). The rule of the cell `i` rebuilds the history
  of the first `i` rounds from the seeds and the values `X(t_1), …, X(t_i)` (the reward of the
  round `j` is `μ₀ + σ √T (X_a(t_{j+1}) - X_a(t_j))` for its arm `a`) and gives the whole cell to
  the arm that `algFunction` chooses.
* **Step 2, the rewards form a reward array.** `run_eq_arrayModel`: on every path `y` with
  `y(0) = 0`, the run of the batched policy is the run of the array model on the seeds and the
  array `Z_{c,k} = μ₀ + σ √T (y_k((c + 1)/T) - y_k(c/T))`; `T τ(1)` is the vector of pull counts.
  `map_seeds_array`: under the drifted model, the seeds and the array have the law
  `arrayMeasure ν^{T,h}`.
* **Step 3, conclusion**, with `lem:g-disc`(b), (c) (`Incognita.P001.discrete_isLimitPolicy`,
  `Incognita.P001.discrete_likelihood`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Run

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a grid with `t_j = j/T`, the decision time `t_j`, `j ≤ T`, is `j/T`. -/
lemma time_of_uniform (g : TimeGrid) {T : ℕ} (hm : g.m = T)
    (hg : ∀ j : Fin (g.m + 1), (g.t j : ℝ) = j / T) {j : ℕ} (hj : j ≤ T) :
    g.time j = j / T := by
  rw [time_eq g (hm ▸ hj), hg]

omit [DecidableEq α] in
/-- On a grid with `t_j = j/T`, one more cell adds `(1/T) q_n` to the allocation at the decision
times. -/
lemma allocFrom_time_succ_of_uniform (π : DiscretePolicy α) {T : ℕ} (hm : π.grid.m = T)
    (hg : ∀ j : Fin (π.grid.m + 1), (π.grid.t j : ℝ) = j / T) (q : ℕ → α → ℝ) {n : ℕ}
    (hn : n < T) :
    π.allocFrom q (n + 1) (π.grid.time (n + 1)) =
      π.allocFrom q n (π.grid.time n) + (1 / T : ℝ) • q n := by
  rw [allocFrom_succ, allocFrom_of_ge π q (time_mono _ (Nat.le_succ n)),
    cellTime_of_ge _ le_rfl, time_of_uniform _ hm hg hn.le,
    time_of_uniform _ hm hg (Nat.succ_le_of_lt hn)]
  congr 2
  push_cast
  ring

variable [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α]

omit [Fintype α] [DecidableEq α] in
/-- The history `H_n(s, z)` of the first `n` rounds rebuilt by the rules of the batched policy
depends only on `z_0, …, z_n`. -/
lemma hist_congr {alg : Algorithm Unit α ℝ} {T : ℕ} {μ₀ σ : ℝ}
    {H : (n : ℕ) → (ℕ → unitInterval) → (ℕ → α → ℝ) → Hist Unit α ℝ n}
    (hHs : ∀ n s z, H (n + 1) s z = Fin.snoc (H n s z)
      ((), Bandits.ArrayModel.algFunction alg n (H n s z) (s n),
        μ₀ + σ * √T * (z (n + 1) (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)) -
          z n (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)))))
    (n : ℕ) (s : ℕ → unitInterval) {z z' : ℕ → α → ℝ} (hz : ∀ j ≤ n, z j = z' j) :
    H n s z = H n s z' := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [hHs, hHs, ih fun j hj ↦ hz j (by omega), hz (n + 1) le_rfl, hz n (by omega)]

/-- **Step 2 of the proof of `lem:embed`, on every path.** Let `π` be a policy on the grid
`t_j = j/T` whose rule at the cell `i` gives the whole cell to the arm chosen by
`algFunction alg i` from the seed `s_i` and the history `H_i(s, z)` rebuilt from
`z_j = X(t_j)`, `0 < j ≤ i` (and `z_0 = 0`). On a path `y` with `y(0) = 0`, for `n ≤ T`, the
allocation at `t_n` is `N(n)/T` and the rebuilt history is the history of the array model on the
seeds `s` and the array `Z_{c,k} = μ₀ + σ √T (y_k((c + 1)/T) - y_k(c/T))`, where `N(n)` are the
pull counts of the array model. -/
lemma run_eq_arrayModel (alg : Algorithm Unit α ℝ) {T : ℕ} (μ₀ σ : ℝ)
    {H : (n : ℕ) → (ℕ → unitInterval) → (ℕ → α → ℝ) → Hist Unit α ℝ n}
    (hHs : ∀ n s z, H (n + 1) s z = Fin.snoc (H n s z)
      ((), Bandits.ArrayModel.algFunction alg n (H n s z) (s n),
        μ₀ + σ * √T * (z (n + 1) (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)) -
          z n (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)))))
    (π : DiscretePolicy α) (hm : π.grid.m = T)
    (hg : ∀ j : Fin (π.grid.m + 1), (π.grid.t j : ℝ) = j / T) (sd : ℝ → ℕ → unitInterval)
    (hrule : ∀ (i : Fin π.grid.m) u x, π.rule i (u, x) =
      Pi.single (Bandits.ArrayModel.algFunction alg i
        (H i (sd u) fun j ↦ if h : 0 < j ∧ j ≤ (i : ℕ) then x (π.grid.t ⟨j, by omega⟩) else 0)
        (sd u i)) 1)
    (u : ℝ) (y : α → C(ℝ≥0, ℝ)) (hy0 : ∀ k, y k 0 = 0) {n : ℕ} (hn : n ≤ T) :
    (∀ j ≤ n, π.allocFrom (π.props u y) j (π.grid.time j) = fun k ↦
      (pullCount (Bandits.ArrayModel.action alg) k j (sd u, fun c k ↦
        μ₀ + σ * √T * (y k (Real.toNNReal ((c + 1) / T)) - y k (Real.toNNReal (c / T)))) : ℝ) /
          T) ∧
    H n (sd u) (fun j k ↦ y k (Real.toNNReal ((pullCount (Bandits.ArrayModel.action alg) k j
        (sd u, fun c k ↦
          μ₀ + σ * √T * (y k (Real.toNNReal ((c + 1) / T)) - y k (Real.toNNReal (c / T)))) : ℝ) /
            T))) =
      Bandits.ArrayModel.hist alg (sd u, fun c k ↦
        μ₀ + σ * √T * (y k (Real.toNNReal ((c + 1) / T)) - y k (Real.toNNReal (c / T)))) n := by
  set ω' : Bandits.ArrayModel.ProbSpace α ℝ := (sd u, fun c k ↦
    μ₀ + σ * √T * (y k (Real.toNNReal ((c + 1) / T)) - y k (Real.toNNReal (c / T)))) with hω'
  set N : ℕ → α → ℝ := fun j k ↦ (pullCount (Bandits.ArrayModel.action alg) k j ω' : ℝ)
    with hN
  set Zv : ℕ → α → ℝ := fun j k ↦ y k (Real.toNNReal (N j k / T)) with hZv
  -- the values read by the rule of the cell `n` are `Zv`
  have hread : ∀ n (hnm : n < π.grid.m),
      (∀ j ≤ n, π.allocFrom (π.props u y) j (π.grid.time j) = fun k ↦ N j k / T) →
      H n (sd u) (fun j ↦ if h : 0 < j ∧ j ≤ n then
        π.obsFrom y (π.props u y) n (π.grid.t ⟨j, Nat.lt_succ_of_le (h.2.trans hnm.le)⟩)
        else 0) = H n (sd u) Zv := by
    intro n hnm hA
    refine hist_congr hHs n (sd u) fun j hj ↦ ?_
    funext k
    split_ifs with h
    · simp only [DiscretePolicy.obsFrom, ContinuousMap.coe_mk]
      rw [← time_eq _ (by omega), allocFrom_of_le π _ hj le_rfl, hA j hj]
    · have hj0 : j = 0 := by omega
      subst hj0
      simp [hZv, hN, hy0]
  -- the induction
  induction n with
  | zero =>
    refine ⟨fun j hj ↦ ?_, Subsingleton.elim _ _⟩
    obtain rfl : j = 0 := by omega
    funext k
    simp [DiscretePolicy.allocFrom]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih (by omega)
    have hnm : n < π.grid.m := by omega
    -- the proportions of the cell `n`
    have hprops : π.props u y n = Pi.single (Bandits.ArrayModel.action alg n ω') 1 := by
      rw [props_of_lt π u y hnm, hrule]
      simp only
      rw [hread n hnm hA, hB]
      rfl
    have hAn : π.allocFrom (π.props u y) (n + 1) (π.grid.time (n + 1)) =
        fun k ↦ N (n + 1) k / T := by
      rw [allocFrom_time_succ_of_uniform π hm hg _ (by omega), hA n le_rfl, hprops]
      funext k
      simp only [hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pullCount_add_one]
      by_cases h : Bandits.ArrayModel.action alg n ω' = k
      · subst h
        simp only [Pi.single_eq_same, ite_true,Nat.cast_add, Nat.cast_one]
        ring
      · simp [h, Ne.symm h]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact hA j (by omega)
      · obtain rfl : j = n + 1 := by omega
        exact hAn
    · rw [hHs, hB, Bandits.ArrayModel.hist_succ]
      congr 2
      set a := Bandits.ArrayModel.action alg n ω' with ha
      have ha' : Bandits.ArrayModel.algFunction alg n (Bandits.ArrayModel.hist alg ω' n)
          (sd u n) = a := rfl
      rw [ha', Bandits.ArrayModel.reward_eq]
      simp only [hZv, hN, hω']
      rw [pullCount_action_eq_pullCount_add_one]
      push_cast
      rfl

omit [Fintype α] [DecidableEq α] in
/-- The history rebuilt by the rules is a Borel function of the seeds and of the values `z`. -/
lemma measurable_hist [Countable α] [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ}
    {T : ℕ} {μ₀ σ : ℝ} {H : (n : ℕ) → (ℕ → unitInterval) → (ℕ → α → ℝ) → Hist Unit α ℝ n}
    (hHs : ∀ n s z, H (n + 1) s z = Fin.snoc (H n s z)
      ((), Bandits.ArrayModel.algFunction alg n (H n s z) (s n),
        μ₀ + σ * √T * (z (n + 1) (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)) -
          z n (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)))))
    (n : ℕ) :
    Measurable fun p : (ℕ → unitInterval) × (ℕ → α → ℝ) ↦ H n p.1 p.2 := by
  induction n with
  | zero =>
    have : (fun p : (ℕ → unitInterval) × (ℕ → α → ℝ) ↦ H 0 p.1 p.2) =
        fun _ ↦ H 0 (fun _ ↦ 0) fun _ _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [this]
    exact measurable_const
  | succ n ih =>
    have ha : Measurable fun p : (ℕ → unitInterval) × (ℕ → α → ℝ) ↦
        Bandits.ArrayModel.algFunction alg n (H n p.1 p.2) (p.1 n) :=
      (Bandits.ArrayModel.measurable_algFunction alg n).comp
        (ih.prodMk ((measurable_pi_apply n).comp measurable_fst))
    have hev : Measurable fun q : (α → ℝ) × α ↦ q.1 q.2 :=
      measurable_from_prod_countable_left fun k ↦ measurable_pi_apply k
    have hz : ∀ m, Measurable fun p : (ℕ → unitInterval) × (ℕ → α → ℝ) ↦
        p.2 m (Bandits.ArrayModel.algFunction alg n (H n p.1 p.2) (p.1 n)) := fun m ↦
      hev.comp (((measurable_pi_apply m).comp measurable_snd).prodMk ha)
    have heq : (fun p : (ℕ → unitInterval) × (ℕ → α → ℝ) ↦ H (n + 1) p.1 p.2) = fun p ↦
        (MeasurableEquiv.finSuccProd (Round Unit α ℝ) n).symm (H n p.1 p.2,
          ((), Bandits.ArrayModel.algFunction alg n (H n p.1 p.2) (p.1 n),
            μ₀ + σ * √T *
              (p.2 (n + 1) (Bandits.ArrayModel.algFunction alg n (H n p.1 p.2) (p.1 n)) -
                p.2 n (Bandits.ArrayModel.algFunction alg n (H n p.1 p.2) (p.1 n))))) := by
      funext p
      rw [hHs, MeasurableEquiv.finSuccProd_symm_apply]
    rw [heq]
    exact (MeasurableEquiv.measurable _).comp (ih.prodMk (measurable_const.prodMk
      (ha.prodMk (measurable_const.add (measurable_const.mul ((hz _).sub (hz _)))))))

end Run

section Law

/-- **The rewards read on one arm.** If `y` is a standard Brownian motion and `T ≥ 1`, the
variables `μ₀ + σ √T (y_h((c + 1)/T) - y_h(c/T))`, `c ∈ ℕ`, where `y_h(s) = h s + y(s)`, are
independent with law `𝒩(μ₀ + σ h/√T, σ²)`. -/
lemma map_rewards_arm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → C(ℝ≥0, ℝ)} (hy : Measurable y) (hB : IsPreBrownianReal (fun s ω ↦ y ω s) P)
    {T : ℕ} (hT : 0 < T) (μ₀ σ h : ℝ) :
    P.map (fun ω (c : ℕ) ↦ μ₀ + σ * √T *
        ((h * (Real.toNNReal ((c + 1) / T) : ℝ) + y ω (Real.toNNReal ((c + 1) / T))) -
          (h * (Real.toNNReal (c / T) : ℝ) + y ω (Real.toNNReal (c / T))))) =
      Measure.infinitePi fun _ : ℕ ↦ gaussianReal (μ₀ + σ * h / √T) (σ ^ 2).toNNReal := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  set t : ℕ → ℝ≥0 := fun c ↦ Real.toNNReal (c / T) with ht
  have htm : Monotone t := fun a b hab ↦ Real.toNNReal_le_toNNReal
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hTpos.le)
  have ht1 : ∀ c : ℕ, Real.toNNReal ((c + 1) / T) = t (c + 1) := fun c ↦ by
    simp only [ht, Nat.cast_add, Nat.cast_one]
  set X : ℕ → Ω → ℝ := fun c ω ↦ y ω (t (c + 1)) - y ω (t c) with hX
  have hXm : ∀ c, Measurable (X c) := fun c ↦
    ((ContinuousMap.measurable_eval _).comp hy).sub ((ContinuousMap.measurable_eval _).comp hy)
  have hind : iIndepFun X P := hB.hasIndepIncrements.nat htm
  set a : ℝ := σ * √T with ha
  set b : ℝ := μ₀ + σ * h / √T with hb
  have hsq : (√T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hTpos).ne'
  have hfun : (fun ω (c : ℕ) ↦ μ₀ + σ * √T *
        ((h * (Real.toNNReal ((c + 1) / T) : ℝ) + y ω (Real.toNNReal ((c + 1) / T))) -
          (h * (Real.toNNReal (c / T) : ℝ) + y ω (Real.toNNReal (c / T))))) =
      fun ω c ↦ (fun x ↦ a * x + b) (X c ω) := by
    funext ω c
    simp only [hX, ha, hb, ht, Nat.cast_add, Nat.cast_one]
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    have key : √(T : ℝ) * (h * ((c + 1) / T) - h * (c / T)) = h / √T := by
      rw [show h * ((c + 1) / T) - h * (c / T) = h * (1 / T) by field_simp; ring,
        mul_left_comm, ← mul_div_assoc, mul_one, Real.sqrt_div_self', mul_one_div]
    linear_combination σ * key
  have hlaw : ∀ c, P.map (fun ω ↦ (fun x ↦ a * x + b) (X c ω)) =
      gaussianReal b (σ ^ 2).toNNReal := by
    intro c
    have h1 : P.map (X c) = gaussianReal 0 (nndist (t (c + 1) : ℝ) (t c : ℝ)) :=
      (hB.hasLaw_sub (t (c + 1)) (t c)).map_eq
    rw [show (fun ω ↦ (fun x ↦ a * x + b) (X c ω)) = (fun x ↦ a * x + b) ∘ X c from rfl,
      ← Measure.map_map (by fun_prop) (hXm c), h1,
      show (fun x ↦ a * x + b) = (· + b) ∘ (a * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    ext
    have e1 : ((t (c + 1) : ℝ)) = (c + 1) / T := by
      simp only [ht, Nat.cast_add, Nat.cast_one]
      exact Real.coe_toNNReal _ (by positivity)
    have e0 : ((t c : ℝ)) = c / T := Real.coe_toNNReal _ (by positivity)
    simp only [NNReal.coe_mul, NNReal.coe_mk, coe_nndist, e1, e0, Real.dist_eq, ha]
    rw [Real.coe_toNNReal _ (sq_nonneg σ), mul_pow, Real.sq_sqrt hTpos.le,
      show ((c : ℝ) + 1) / T - c / T = 1 / T by field_simp; ring, abs_of_pos (by positivity)]
    field_simp
  have hmap := (hind.comp (fun _ x ↦ a * x + b) fun _ ↦ by fun_prop).map_fun_eq_infinitePi_map
    fun c ↦ (by fun_prop : Measurable fun x ↦ a * x + b).comp (hXm c)
  rw [hfun]
  refine hmap.trans ?_
  congr 1
  funext c
  exact hlaw c

/-- **Step 2 of the proof of `lem:embed`: the law of the seeds and of the reward array.** On a
strong model, let the seeds `sd(U)` have the law of i.i.d. uniform variables. Under the drift `h`
and for `T ≥ 1`, the seeds and the array `Z_{c,k} = μ₀ + σ √T (Y^h_k((c + 1)/T) - Y^h_k(c/T))`
have the law `arrayMeasure ν^{T,h}` of LML's array model, `ν^{T,h} = (𝒩(μ₀ + σ h_k/√T, σ²))_k`. -/
lemma map_seeds_array {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}
    (hM : IsStrongModel α P U Y) {sd : ℝ → ℕ → unitInterval} (hsd : Measurable sd)
    (hsdlaw : P.map (fun ω ↦ sd (U ω)) = Measure.infinitePi fun _ : ℕ ↦ volume)
    {T : ℕ} (hT : 0 < T) (μ₀ σ : ℝ) (h : α → ℝ) :
    P.map (fun ω ↦ (sd (U ω), fun (c : ℕ) k ↦ μ₀ + σ * √T *
        (drift α h (Y ω) k (Real.toNNReal ((c + 1) / T)) -
          drift α h (Y ω) k (Real.toNNReal (c / T))))) =
      Bandits.ArrayModel.arrayMeasure
        (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / √T) (σ ^ 2).toNNReal) := by
  have := Fintype.ofFinite α
  have hP := hM.isProbabilityMeasure
  set ν := LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / √T) (σ ^ 2).toNNReal
    with hν
  set G : α → C(ℝ≥0, ℝ) → ℕ → ℝ := fun k y c ↦ μ₀ + σ * √T *
    ((h k * (Real.toNNReal ((c + 1) / T) : ℝ) + y (Real.toNNReal ((c + 1) / T))) -
      (h k * (Real.toNNReal (c / T) : ℝ) + y (Real.toNNReal (c / T)))) with hG
  have hGm : ∀ k, Measurable (G k) := fun k ↦ measurable_pi_iff.2 fun c ↦ by
    simp only [hG]
    exact measurable_const.add (measurable_const.mul
      ((measurable_const.add (ContinuousMap.measurable_eval _)).sub
        (measurable_const.add (ContinuousMap.measurable_eval _))))
  set st : Ω → α → ℕ → ℝ := fun ω k ↦ G k (Y ω k) with hst
  have hYk : ∀ k, Measurable fun ω ↦ Y ω k := fun k ↦ (measurable_pi_apply k).comp hM.measurable_Y
  have hstm : Measurable st := measurable_pi_iff.2 fun k ↦ (hGm k).comp (hYk k)
  -- the law of the stacks
  have hstlaw : P.map st = Measure.infinitePi fun k : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν k := by
    have hind : iIndepFun (fun k ω ↦ G k (Y ω k)) P := hM.iIndep.comp (fun k ↦ G k) hGm
    refine (hind.map_fun_eq_infinitePi_map fun k ↦ (hGm k).comp (hYk k)).trans ?_
    congr 1
    funext k
    rw [hν, LMLExplore.Bandits.gaussianBandit_apply]
    exact map_rewards_arm (hYk k) (hM.brownian k) hT μ₀ σ (h k)
  -- the seeds are independent of the stacks
  have hpair : P.map (fun ω ↦ (sd (U ω), st ω)) = TransferBandits.sourceMeasure ν := by
    have hψ : Measurable fun (y : α → C(ℝ≥0, ℝ)) (k : α) ↦ G k (y k) :=
      measurable_pi_iff.2 fun k ↦ (hGm k).comp (measurable_pi_apply k)
    have hind : IndepFun (sd ∘ U) ((fun (y : α → C(ℝ≥0, ℝ)) (k : α) ↦ G k (y k)) ∘ Y) P :=
      hM.indep.comp hsd hψ
    rw [show (fun ω ↦ (sd (U ω), st ω)) = fun ω ↦ ((sd ∘ U) ω,
      ((fun (y : α → C(ℝ≥0, ℝ)) (k : α) ↦ G k (y k)) ∘ Y) ω) from rfl,
      (indepFun_iff_map_prod_eq_prod_map_map (hsd.comp hM.measurable_U).aemeasurable
      (hψ.comp hM.measurable_Y).aemeasurable).1 hind]
    change (P.map fun ω ↦ sd (U ω)).prod (P.map st) = _
    rw [hsdlaw, hstlaw]
    rfl
  -- transpose the stacks into the array
  have htr : Measurable fun (w : α → ℕ → ℝ) (c : ℕ) (k : α) ↦ w k c := by fun_prop
  have hfun : (fun ω ↦ (sd (U ω), fun (c : ℕ) k ↦ μ₀ + σ * √T *
        (drift α h (Y ω) k (Real.toNNReal ((c + 1) / T)) -
          drift α h (Y ω) k (Real.toNNReal (c / T))))) =
      Prod.map id (fun (w : α → ℕ → ℝ) (c : ℕ) (k : α) ↦ w k c) ∘
        fun ω ↦ (sd (U ω), st ω) := rfl
  have hpm : Measurable fun ω ↦ (sd (U ω), st ω) := (hsd.comp hM.measurable_U).prodMk hstm
  rw [hfun, ← Measure.map_map (measurable_id.prodMap htr) hpm, hpair,
    TransferBandits.sourceMeasure_eq_map_arrayMeasure,
    Measure.map_map (measurable_id.prodMap htr) (measurable_id.prodMap (by fun_prop))]
  exact Measure.map_id

end Law

section Main

/-- [INC-P001, Lemma `lem:embed`, batched policy `π^♭`] For every `T`-round policy `π` (an LML
learner) there is a batched policy `π^♭` with grid `t_i = i/T` such that `Q_π := Q^{π^♭}` is a limit
policy and, for every `h`: (i) the law of `N(T)/T` under `π` and `ν^{T,h}` is the law of `τ(1)`
under `ℓ_h · Q_π`; (ii) `R_T(π, ν^{T,h}) = σ √T r(Q_π, h)`, where
`ν^{T,h} = (𝒩(μ₀ + σ h_k/√T, σ²))_k`. -/
theorem embed_gaussian_batched
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → α → C(NNReal, ℝ))
    (hM : Incognita.StochasticBandits.LimitGame.IsStrongModel α P U Y)
    (T : ℕ) (hT : 1 ≤ T) (μ₀ σ : ℝ) (hσ : 0 < σ) :
    ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ πb : Incognita.StochasticBandits.LimitGame.DiscretePolicy α,
        πb.IsBatched ∧
        πb.grid = Incognita.StochasticBandits.LimitGame.TimeGrid.uniform T
          (lt_of_lt_of_le Nat.zero_lt_one hT) ∧
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α (πb.law P U Y) ∧
        ∀ h : α → ℝ,
          (Learning.trajMeasure alg (Learning.Environment.bandit
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal))).map
              (fun ω k ↦ (Learning.pullCount Learning.IT.action k T ω : ℝ) / T) =
            ((πb.law P U Y).withDensity fun ω ↦ ENNReal.ofReal
              (Incognita.StochasticBandits.LimitGame.likelihood α h ω)).map (fun ω ↦ ω.2 1) ∧
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) =
            ENNReal.ofReal (σ * Real.sqrt T) *
              Incognita.StochasticBandits.LimitGame.risk α (πb.law P U Y) h := by
  intro alg
  have hP := hM.isProbabilityMeasure
  have hT0 : 0 < T := lt_of_lt_of_le Nat.zero_lt_one hT
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hT0
  set g := TimeGrid.uniform T hT0 with hgdef
  -- Step 1: the seeds and the batched policy
  obtain ⟨f, hf, hfl⟩ :=
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).exists_measurable_map_eq
  obtain ⟨sd, hsdm, hsdlaw⟩ : ∃ sd : ℝ → ℕ → unitInterval, Measurable sd ∧
      P.map (fun ω ↦ sd (U ω)) = Measure.infinitePi fun _ : ℕ ↦ volume := by
    refine ⟨fun u ↦ f (Set.projIcc 0 1 zero_le_one u), hf.comp continuous_projIcc.measurable, ?_⟩
    have hpU : Measurable fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) :=
      continuous_projIcc.measurable.comp hM.measurable_U
    rw [show (fun ω ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one (U ω))) =
      f ∘ fun ω ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (U ω) from rfl,
      ← Measure.map_map hf hpU, map_projIcc_U hM, hfl]
  obtain ⟨H, hHs⟩ : ∃ H : (n : ℕ) → (ℕ → unitInterval) → (ℕ → α → ℝ) →
      Learning.Hist Unit α ℝ n, ∀ n s z, H (n + 1) s z = Fin.snoc (H n s z)
        ((), Bandits.ArrayModel.algFunction alg n (H n s z) (s n),
          μ₀ + σ * √T * (z (n + 1) (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)) -
            z n (Bandits.ArrayModel.algFunction alg n (H n s z) (s n)))) :=
    ⟨fun n s z ↦ Nat.rec (motive := fun n ↦ Learning.Hist Unit α ℝ n) (fun i ↦ Fin.elim0 i)
      (fun n Hn ↦ Fin.snoc Hn ((), Bandits.ArrayModel.algFunction alg n Hn (s n),
        μ₀ + σ * √T * (z (n + 1) (Bandits.ArrayModel.algFunction alg n Hn (s n)) -
          z n (Bandits.ArrayModel.algFunction alg n Hn (s n))))) n, fun _ _ _ ↦ rfl⟩
  have hHm := measurable_hist hHs
  have hsingle : Measurable fun a : α ↦ (Pi.single a (1 : ℝ) : α → ℝ) := measurable_of_finite _
  -- the rule of the cell `i`, from the values `w_j = X(t_{j+1})`, `j < i`
  obtain ⟨F, hF⟩ : ∃ F : (i : ℕ) → ℝ × (Fin i → α → ℝ) → α → ℝ, F = fun i p ↦
      Pi.single (Bandits.ArrayModel.algFunction alg i
        (H i (sd p.1) fun j ↦ if h : 0 < j ∧ j ≤ i then p.2 ⟨j - 1, by omega⟩ else 0)
        (sd p.1 i)) 1 := ⟨_, rfl⟩
  have hFm : ∀ i, Measurable (F i) := by
    intro i
    rw [hF]
    have hw : Measurable fun p : ℝ × (Fin i → α → ℝ) ↦
        (fun j ↦ if h : 0 < j ∧ j ≤ i then p.2 ⟨j - 1, by omega⟩ else 0 : ℕ → α → ℝ) := by
      refine Measurable.of_eval fun j ↦ ?_
      by_cases hj : 0 < j ∧ j ≤ i
      · simp only [hj, and_self, dite_true]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [hj, dite_false]
        exact measurable_const
    exact hsingle.comp ((Bandits.ArrayModel.measurable_algFunction alg i).comp
      ((hHm i).comp ((hsdm.comp measurable_fst).prodMk hw) |>.prodMk
        ((measurable_pi_apply i).comp (hsdm.comp measurable_fst))))
  let πb : DiscretePolicy α :=
    { grid := g
      rule := fun i z ↦ F i (z.1, fun j ↦ z.2 (g.t ⟨j + 1, by omega⟩))
      measurable_rule := fun i ↦ (hFm i).comp (measurable_fst.prodMk
        (Measurable.of_eval fun j ↦ (continuous_eval_const _).measurable.comp measurable_snd))
      rule_mem := fun _ _ ↦ by rw [hF]; exact LMLExplore.single_mem_simplex _ }
  have hm : πb.grid.m = T := rfl
  have hg : ∀ j : Fin (πb.grid.m + 1), (πb.grid.t j : ℝ) = j / T := fun j ↦ rfl
  have hrule : ∀ (i : Fin πb.grid.m) u x, πb.rule i (u, x) =
      Pi.single (Bandits.ArrayModel.algFunction alg i
        (H i (sd u) fun j ↦ if h : 0 < j ∧ j ≤ (i : ℕ) then x (πb.grid.t ⟨j, by omega⟩) else 0)
        (sd u i)) 1 := by
    intro i u x
    rw [show πb.rule i (u, x) = F i (u, fun j ↦ x (g.t ⟨j + 1,
      Nat.succ_lt_succ (j.isLt.trans i.isLt)⟩)) from rfl]
    simp only [hF]
    rw [hist_congr hHs i (sd u) (z' := fun j ↦ if h : 0 < j ∧ j ≤ (i : ℕ) then
      x (πb.grid.t ⟨j, Nat.lt_succ_of_le (h.2.trans i.isLt.le)⟩) else 0)]
    intro j _
    split_ifs with hj
    · exact congrArg (fun l : Fin (g.m + 1) ↦ x (g.t l)) (Fin.ext (by simp only; omega))
    · rfl
  refine ⟨πb, fun i ↦ ⟨F i, hFm i, fun u x ↦ rfl⟩, rfl, discrete_isLimitPolicy P U Y hM πb,
    fun h ↦ ?_⟩
  -- Step 2: the run is the array model, whose law is the law of the interaction
  set ν := LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
    (σ ^ 2).toNNReal with hν
  have hA : Measurable fun (y : α → C(ℝ≥0, ℝ)) (c : ℕ) (k : α) ↦ μ₀ + σ * √T *
      (y k (Real.toNNReal ((c + 1) / T)) - y k (Real.toNNReal (c / T))) :=
    Measurable.of_eval fun c ↦ Measurable.of_eval fun k ↦ measurable_const.add
      (measurable_const.mul (((continuous_eval_const _).measurable.comp (measurable_pi_apply k)).sub
        ((continuous_eval_const _).measurable.comp (measurable_pi_apply k))))
  set Φ : Ω → Bandits.ArrayModel.ProbSpace α ℝ := fun ω ↦ (sd (U ω), fun (c : ℕ) k ↦
    μ₀ + σ * √T * (drift α h (Y ω) k (Real.toNNReal ((c + 1) / T)) -
      drift α h (Y ω) k (Real.toNNReal (c / T)))) with hΦdef
  have hΦm : Measurable Φ :=
    (hsdm.comp hM.measurable_U).prodMk (hA.comp (measurable_drift hM h))
  have hΦ : P.map Φ = Bandits.ArrayModel.arrayMeasure ν := map_seeds_array hM hsdm hsdlaw hT0 μ₀ σ h
  have hseq := Bandits.ArrayModel.isAlgEnvSeq_arrayMeasure alg ν
  set pcA : Bandits.ArrayModel.ProbSpace α ℝ → α → ℝ := fun ω' k ↦
    (Learning.pullCount (Bandits.ArrayModel.action alg) k T ω' : ℝ) / T with hpcA
  have hpcAm : Measurable pcA := Measurable.of_eval fun k ↦
    (measurable_of_countable _).comp
      (Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action alg) k T) |>.div_const _
  set pc : (ℕ → Learning.Round Unit α ℝ) → α → ℝ := fun ω k ↦
    (Learning.pullCount Learning.IT.action k T ω : ℝ) / T with hpc
  have hpcm : Measurable pc := Measurable.of_eval fun k ↦
    (measurable_of_countable _).comp
      (Learning.measurable_pullCount (fun n ↦ Learning.IT.measurable_action n) k T) |>.div_const _
  set al : Ω → α → ℝ := fun ω ↦ πb.alloc (U ω) (drift α h (Y ω)) 1 with hal
  have halm : Measurable al := (continuous_eval_const (1 : unitInterval)).measurable.comp
    (measurable_snd.comp (πb.measurable_run.comp (hM.measurable_U.prodMk (measurable_drift hM h))))
  -- the paths vanish at `0`, almost surely
  have hY0 : ∀ᵐ ω ∂P, ∀ k, Y ω k 0 = 0 := ae_all_iff.2 fun k ↦
    (hM.brownian k).eval_zero_ae_eq_zero
  have hrun : ∀ᵐ ω ∂P, pcA (Φ ω) = al ω := by
    filter_upwards [hY0] with ω hω
    have h0 : ∀ k, drift α h (Y ω) k 0 = 0 := fun k ↦ by
      simp [drift, hω k]
    have := (run_eq_arrayModel alg μ₀ σ hHs πb hm hg sd hrule (U ω) (drift α h (Y ω)) h0
      le_rfl).1 T le_rfl
    rw [time_of_uniform _ hm hg le_rfl, div_self hTpos.ne'] at this
    simp only [hal, hpcA, hΦdef]
    rw [← this]
    rfl
  have hlaw : (Learning.trajMeasure alg (Learning.Environment.bandit ν)).map pc = P.map al := by
    rw [← hseq.map_trajectory, Measure.map_map hpcm hseq.measurable_trajectory]
    rw [show pc ∘ Learning.trajectory (Learning.noObs _) (Bandits.ArrayModel.action alg)
      (Bandits.ArrayModel.reward alg) = pcA from rfl, ← hΦ, Measure.map_map hpcAm hΦm]
    exact Measure.map_congr hrun
  have hlik := discrete_likelihood P U Y hM πb h
  have h21 : Measurable fun ω : Omega α ↦ ω.2 1 :=
    (continuous_eval_const (1 : unitInterval)).measurable.comp measurable_snd
  have hrm : Measurable fun ω ↦ πb.run (U ω) (drift α h (Y ω)) :=
    πb.measurable_run.comp (hM.measurable_U.prodMk (measurable_drift hM h))
  refine ⟨?_, ?_⟩
  · rw [← hlik.2.1, Measure.map_map h21 hrm]
    exact hlaw
  -- Step 3: the regret is `σ √T` times the loss of the run
  have hsqT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  have hσT : 0 ≤ σ * √(T : ℝ) := by positivity
  set M := ⨆ i, h i with hMdef
  have hnnM : ∀ k, 0 ≤ M - h k := fun k ↦ sub_nonneg.2 (le_ciSup (Set.finite_range h).bddAbove k)
  have hgap : ∀ k, Bandits.gap ν k = σ / √T * (M - h k) := by
    intro k
    have hmean : ∀ i, (ν i)[id] = μ₀ + σ * h i / √T := fun i ↦ by
      rw [hν, LMLExplore.Bandits.gaussianBandit_apply]
      exact integral_id_gaussianReal
    have hmono : Monotone fun x : ℝ ↦ μ₀ + σ * x / √T := fun a b hab ↦ by
      dsimp only
      gcongr
    have hsup : (⨆ i, (μ₀ + σ * h i / √T)) = μ₀ + σ * M / √T :=
      (Monotone.map_ciSup_of_continuousAt (f := fun x : ℝ ↦ μ₀ + σ * x / √T) (g := h)
        (continuous_const.add ((continuous_const.mul continuous_id).div_const _)).continuousAt
        hmono (Set.finite_range h).bddAbove).symm
    simp only [Bandits.gap, hmean, hsup]
    ring
  set Fr : (α → ℝ) → ℝ := fun v ↦ σ * √T * ∑ k, (M - h k) * v k with hFr
  have hFrc : Continuous Fr := by
    simp only [hFr]
    fun_prop
  have hreg : ∀ ω, Bandits.regret ν Learning.IT.action T ω = Fr (pc ω) := by
    intro ω
    rw [Bandits.regret_eq_sum_pullCount_mul_gap]
    simp only [hFr, hpc, hgap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show σ * √T * ((M - h k) * ((Learning.pullCount Learning.IT.action k T ω : ℝ) / T)) =
      σ * (M - h k) * (Learning.pullCount Learning.IT.action k T ω : ℝ) * (√T / T) by ring,
      Real.sqrt_div_self']
    ring
  have hint1 : ∫ ω, Bandits.regret ν Learning.IT.action T ω
      ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) = ∫ ω, Fr (al ω) ∂P := by
    simp_rw [hreg]
    rw [← integral_map hpcm.aemeasurable hFrc.aestronglyMeasurable, hlaw,
      integral_map halm.aemeasurable hFrc.aestronglyMeasurable]
  have hloss : ∀ ω, Fr (al ω) = σ * √T * loss α h (πb.run (U ω) (drift α h (Y ω))) :=
    fun ω ↦ rfl
  -- the loss is bounded
  have hbd : ∀ᵐ ω ∂P, ∀ k, 0 ≤ al ω k ∧ al ω k ≤ 1 := by
    filter_upwards [hrun] with ω hω k
    rw [← hω]
    simp only [hpcA]
    exact ⟨by positivity,
      div_le_one_of_le₀ (by exact_mod_cast
        Learning.pullCount_le (A := Bandits.ArrayModel.action alg) k T (Φ ω)) hTpos.le⟩
  have hlm : Measurable fun ω ↦ loss α h (πb.run (U ω) (drift α h (Y ω))) :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
      ((measurable_pi_apply k).comp h21)).comp hrm
  have hnn : ∀ᵐ ω ∂P, 0 ≤ loss α h (πb.run (U ω) (drift α h (Y ω))) := by
    filter_upwards [hbd] with ω hω
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnnM k) (hω k).1
  have hint : Integrable (fun ω ↦ loss α h (πb.run (U ω) (drift α h (Y ω)))) P := by
    refine Integrable.of_bound hlm.aestronglyMeasurable (∑ k, (M - h k)) ?_
    filter_upwards [hbd, hnn] with ω hω hω'
    rw [Real.norm_eq_abs, abs_of_nonneg hω']
    exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hnnM k) (hω k).2
  rw [hint1, ← hlik.2.2]
  simp only [hloss]
  rw [integral_const_mul, ENNReal.ofReal_mul hσT, ofReal_integral_eq_lintegral_ofReal hint hnn]
  rfl

/-- A strong model exists on every finite set of arms: Wiener measure (TauCeti's
`wienerMeasure`) gives a Brownian motion with continuous paths, and
`LimitGame.isStrongModel_of_brownian` makes independent copies of it. -/
lemma exists_isStrongModel (α : Type*) [Finite α] :
    ∃ P : Measure (ℝ × (α → C(ℝ≥0, ℝ))), ∃ U : ℝ × (α → C(ℝ≥0, ℝ)) → ℝ,
      ∃ Y : ℝ × (α → C(ℝ≥0, ℝ)) → α → C(ℝ≥0, ℝ), IsStrongModel α P U Y := by
  have := Fintype.ofFinite α
  let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t - ω 0
  have hcont : ∀ ω, Continuous (W · ω) := fun ω ↦ ω.continuous.sub continuous_const
  have hmeas : ∀ t, Measurable (W t) := fun t ↦
    ((continuous_eval_const t).sub (continuous_eval_const 0)).measurable
  have hB : IsPreBrownianReal W TauCeti.wienerMeasure :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.congr fun _ ↦
      TauCeti.ae_eval_zero_wienerMeasure.mono fun ω h ↦ by simp [W, h]
  exact ⟨_, _, _, isStrongModel_of_brownian TauCeti.wienerMeasure W hmeas hcont hB⟩

/-- [INC-P001, Lemma `lem:embed`] For every `T`-round policy `π` (an LML learner) there is a limit
policy `Q_π` such that, for every `h`: (i) the law of `N(T)/T` under `π` and `ν^{T,h}` is the law
of `τ(1)` under `ℓ_h · Q_π`; (ii) `R_T(π, ν^{T,h}) = σ √T r(Q_π, h)`, where
`ν^{T,h} = (𝒩(μ₀ + σ h_k/√T, σ²))_k`. Consequently
`inf_π sup_{h ∈ H} R_T(π, ν^{T,h}) ≥ σ √T V_K(H)` and
`inf_π ∫ R_T(π, ν^{T,h}) Π(dh) ≥ σ √T B_K(Π)`.

`Q_π` is the law of the batched policy of `embed_gaussian_batched` on a strong model built from
Wiener measure (`exists_isStrongModel`). -/
theorem embed_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (T : ℕ) (hT : 1 ≤ T) (μ₀ σ : ℝ) (hσ : 0 < σ) :
    (∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h : α → ℝ,
          (Learning.trajMeasure alg (Learning.Environment.bandit
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal))).map
              (fun ω k ↦ (Learning.pullCount Learning.IT.action k T ω : ℝ) / T) =
            (Q.withDensity fun ω ↦ ENNReal.ofReal
              (Incognita.StochasticBandits.LimitGame.likelihood α h ω)).map (fun ω ↦ ω.2 1) ∧
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) =
            ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.risk α Q h) ∧
    (∀ H : Set (α → ℝ),
      ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.valueOn α H ≤
        ⨅ alg : Learning.Algorithm Unit α ℝ, ⨆ h ∈ H,
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal))))) ∧
    ∀ prior : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure prior →
      ENNReal.ofReal (σ * Real.sqrt T) * Incognita.StochasticBandits.LimitGame.bayesValue α prior ≤
        ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) ∂prior := by
  obtain ⟨P, U, Y, hM⟩ := exists_isStrongModel α
  have hQ : ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h : α → ℝ,
          (Learning.trajMeasure alg (Learning.Environment.bandit
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal))).map
              (fun ω k ↦ (Learning.pullCount Learning.IT.action k T ω : ℝ) / T) =
            (Q.withDensity fun ω ↦ ENNReal.ofReal
              (Incognita.StochasticBandits.LimitGame.likelihood α h ω)).map (fun ω ↦ ω.2 1) ∧
          ENNReal.ofReal (∫ ω, Bandits.regret
              (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                (σ ^ 2).toNNReal) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (LMLExplore.Bandits.gaussianBandit (fun k ↦ μ₀ + σ * h k / Real.sqrt T)
                  (σ ^ 2).toNNReal)))) =
            ENNReal.ofReal (σ * Real.sqrt T) *
              Incognita.StochasticBandits.LimitGame.risk α Q h := by
    intro alg
    obtain ⟨πb, -, -, hlim, hh⟩ := embed_gaussian_batched P U Y hM T hT μ₀ σ hσ alg
    exact ⟨_, hlim, hh⟩
  refine ⟨hQ, fun H ↦ le_iInf fun alg ↦ ?_, fun prior _ ↦ le_iInf fun alg ↦ ?_⟩
  · obtain ⟨Q, hlim, hh⟩ := hQ alg
    calc ENNReal.ofReal (σ * Real.sqrt T) * valueOn α H
        ≤ ENNReal.ofReal (σ * Real.sqrt T) * ⨆ h ∈ H, risk α Q h :=
          mul_le_mul_right (iInf₂_le Q hlim) _
      _ = _ := by
          simp_rw [ENNReal.mul_iSup, (hh _).2]
  · obtain ⟨Q, hlim, hh⟩ := hQ alg
    calc ENNReal.ofReal (σ * Real.sqrt T) * bayesValue α prior
        ≤ ENNReal.ofReal (σ * Real.sqrt T) * ∫⁻ h, risk α Q h ∂prior :=
          mul_le_mul_right (iInf₂_le Q hlim) _
      _ = _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [(hh _).2]

/-- `inf_π sup_{h ∈ H} R_T(π, ν_h) ≤ R⋆(E)` when every `ν_h`, `h ∈ H`, belongs to `E`: the
supremum over the instances `ν_h` is at most the supremum over `E`. -/
lemma iInf_iSup_le_minimaxRegret {α : Type*} [MeasurableSpace α] (T : ℕ) (H : Set (α → ℝ))
    (ν : (α → ℝ) → ProbabilityTheory.Kernel α ℝ) [∀ h, IsMarkovKernel (ν h)]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} (hE : ∀ h ∈ H, ν h ∈ E) :
    ⨅ alg : Learning.Algorithm Unit α ℝ, ⨆ h ∈ H, ENNReal.ofReal (∫ ω,
        Bandits.regret (ν h) Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν h)))) ≤
      minimaxRegret E T :=
  iInf_mono fun _ ↦ iSup₂_le fun h hh ↦ le_iSup₂_of_le (ν h) (hE h hh)
    (le_iSup_of_le (inferInstance : IsMarkovKernel (ν h)) le_rfl)

/-- [INC-P001, Proposition `prop:u-local`(i)] Let `K ≥ 2` and `H ⊆ ℝ^K` compact. For every
`T ≥ 1`, `R_H^G(T) ≥ √T V_K(H)`, where `R_H^G(T)` is the local Gaussian minimax regret over the
instances `(𝒩(h_k/√T, 1))_k`, `h ∈ H`: `lem:embed` with `μ₀ = 0`, `σ = 1` (`embed_gaussian`).
The compactness of `H` is not used. -/
@[nolint unusedArguments]
theorem local_gaussian_lower
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : Set (α → ℝ)} (_hH : IsCompact H) (T : ℕ) (hT : 1 ≤ T) :
    ENNReal.ofReal (Real.sqrt T) * Incognita.StochasticBandits.LimitGame.valueOn α H ≤
      Incognita.StochasticBandits.minimaxRegret
        ((fun h : α → ℝ ↦ LMLExplore.Bandits.gaussianBandit (fun k ↦ h k / Real.sqrt T) 1) '' H)
        T := by
  have h1 := (embed_gaussian (α := α) T hT 0 1 one_pos).2.1 H
  simp only [one_mul] at h1
  exact h1.trans (iInf_iSup_le_minimaxRegret T H _ fun h hh ↦ ⟨h, hh, by simp⟩)

/-- [INC-P001, Corollary `cor:u-gauss`, subclass `σ = σ̄`] Let `K ≥ 2`, `a < b`, `σ̄ > 0`, and let
`𝒞_G` be the class of the Gaussian laws `𝒩(μ, σ̄²)` with `μ ∈ [a, b]`. Then, for every `M > 0`
and every `T ≥ (2 σ̄ M / (b - a))²`, `R⋆_{K,𝒞_G}(T) ≥ σ̄ √T V_K([-M, M]^K)`: `lem:embed` with
`μ₀ = (a + b)/2` and `σ = σ̄` (`embed_gaussian`), whose instances `ν^{T,h}`, `h ∈ [-M, M]^K`,
have their means in `[a, b]`. -/
theorem gaussian_box_fixed_variance
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) {M : ℝ}
    (hM : 0 < M) (T : ℕ) (hT : (2 * σbar * M / (b - a)) ^ 2 ≤ T) :
    ENNReal.ofReal (σbar * Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          {ν | ∃ μ ∈ Set.Icc a b, ν = ProbabilityTheory.gaussianReal μ (σbar ^ 2).toNNReal}) T := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hc : 0 < 2 * σbar * M / (b - a) := by positivity
  have hTpos : (0 : ℝ) < T := (pow_pos hc 2).trans_le hT
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 fun h ↦ by simp [h] at hTpos
  have hsq : 2 * σbar * M / (b - a) ≤ √(T : ℝ) := Real.le_sqrt_of_sq_le hT
  have hsqT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTpos
  -- the half-width of the means is at most `(b - a)/2`
  have hw : σbar * M / √T ≤ (b - a) / 2 := by
    rw [div_le_iff₀ hsqT]
    rw [div_le_iff₀ hba] at hsq
    linarith
  refine ((embed_gaussian (α := α) T hT1 ((a + b) / 2) σbar hσ).2.1 _).trans
    (iInf_iSup_le_minimaxRegret T _ _ fun h hh k ↦ ⟨(a + b) / 2 + σbar * h k / √T, ?_, ?_⟩)
  · have hk : |h k| ≤ M := abs_le.2 (hh k (Set.mem_univ k))
    have h2 : |σbar * h k / √T| ≤ σbar * M / √T := by
      rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hsqT]
      gcongr
    rw [abs_le] at h2
    constructor <;> linarith [h2.1, h2.2]
  · simp [LMLExplore.Bandits.gaussianBandit_apply]

end Main

end Incognita.P001
