# Blueprint of P011-doubly-anytime-all-rounds

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitBandits, Incognita.BatchedBandits.unitLaws | reused from P006; $\mu^\star$ = `⨆ b, ∫ y, id y ∂(ν b)`, $\Delta_c$ = `Bandits.gap ν c` (LML) |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused (P006): $\mathcal K_{\inf}(\nu_a,\mu^\star)$ = `(dInf unitLaws (ν a) μ⋆).toReal` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML, as in P006); $N_c(t)$ = `pullCount IT.action c t` (no shift); $R_{\nu,\pi}(t)$ written inline as `∑ c, gap ν c * E[pullCount … c t]` |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio | reused from P006; $x_\ell$ = `g.ratio ℓ` |
| def:infomodel | definition | Incognita.BatchedBandits.InfoModel, Incognita.BatchedBandits.IsBatched | reused from P006; $\mathcal M_0$ = `InfoModel 0`, $\mathcal M_k$ = `InfoModel k`; a learner for imposed grids is `π : Grid (Fintype.card α) → Algorithm Unit α ℝ` |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006, with the class `unitBandits α` |
| def:conv | definition | (inline) | $g\in\mathcal G_x$ = `Filter.Tendsto g.ratio Filter.atTop (nhds x)`, as in P000 (`def:ass-x`) |
| def:exact | definition | Incognita.BatchedBandits.GridPrefix, Incognita.BatchedBandits.Grid.Extends, Incognita.BatchedBandits.GridPrefix.exactSeq, Incognita.BatchedBandits.Grid.IsEventuallyExact | new (`Incognita/BatchedBandits/Profile.lean`); decisions 3–4 |
| def:deterministic | definition | Learning.Algorithm.IsDeterministic | reused (LML), decision 6 |
| def:profile | definition | Incognita.BatchedBandits.IsProfile | new (`Incognita/BatchedBandits/Profile.lean`); decision 5 |
| def:thinned | definition | Incognita.BatchedBandits.Grid.thinSeq, Incognita.BatchedBandits.Grid.thin | new (`Incognita/BatchedBandits/Thinned.lean`); decision 12; the window end $T_k$ is written inline |
| def:postponed | definition | Incognita.BatchedBandits.postponement, Incognita.BatchedBandits.fullPostponement, Incognita.BatchedBandits.postponedAlg, Incognita.BatchedBandits.batchActions, Incognita.BatchedBandits.Postponed.virtual, Incognita.BatchedBandits.Postponed.action, Incognita.BatchedBandits.Postponed.arm (with `windowCount`, `scale`, `frequent`, `rareCount`, `order`, `reorder`, `reorderInv`, `dummyHist`) | new (`Incognita/BatchedBandits/Postponed.lean`); decision 14 |
| thm:main | frozen | Incognita.Statements.P011.main_lower | (i); proof: Incognita.P011.main_lower (`Incognita.P000.lower_liminf` at the batch ends, (H2) as `IsBigO` by `Incognita.BatchedBandits.isBigO_log_t_of_eventually_div_lt`, then `eventually_lt_div_log_of_monotoneOn`: only the monotonicity of the counts, not `lem:prefix`) |
| thm:main | frozen | Incognita.Statements.P011.main_exists_grid | (ii); proof: Incognita.P011.main_exists_grid (`Incognita.P011.diagonal` for the profile of the counts, `prefix_profile`, with `γ = 1 / 𝒦_inf(ν_a, m⋆)`, positive by `Incognita.P000.toReal_dInf_pos`; the level `x² γ` at the ends by `Incognita.P000.lower_liminf`) |
| thm:main | frozen | Incognita.Statements.P011.main_regret_lower | (iii), item (i) for the regret; proof: Incognita.P011.main_regret_lower (`Incognita.P000.lower_regret_liminf`, then `eventually_lt_div_log_of_monotoneOn`) |
| thm:main | frozen | Incognita.Statements.P011.main_regret_exists_grid | (iii), item (ii) for the regret; proof: Incognita.P011.main_regret_exists_grid (`Incognita.P011.diagonal` for the profile of the regret with `γ = S(ν) > 0`; the level at the ends by `Incognita.P000.lower_regret_liminf`) |
| cor:answer | frozen | Incognita.Statements.P011.no_learner_both_levels | proof: Incognita.P011.no_learner_both_levels (the instance of `Incognita.P006.exists_mem_unitBandits_gap_pos` in place of the paper's Bernoulli instance `(1/2, 1/4, …)`; (H2) from the `limsup` bound, along `g.t ℓ → ∞`; `main_exists_grid` with the prefix `(max 2 K)`) |
| cor:hy | frozen | Incognita.Statements.P011.hy_levels | membership in $\mathcal M_0$ and the levels on every grid; proof: Incognita.P011.hy_levels (`Incognita.P000.hy_infoModel_zero`, `hy_isConsistent`, `hy_tendsto_count`, `dyadic_upper`, `Incognita.P011.main_lower`, `frequently_lt_of_tendsto_ends`) |
| cor:hy | frozen | Incognita.Statements.P011.hy_exists_grid | the strict inequality on some grid extending any prefix; proof: Incognita.P011.hy_exists_grid (`main_exists_grid`, with (H1)–(H2) from `Incognita.P000.hy_isConsistent` and `hy_tendsto_count`) |
| thm:approach | frozen | Incognita.Statements.P011.approach | counts and regret in one statement, so that one learner serves both (decision 11); proof: Incognita.P011.approach (Step 1: `virtual`, `isDeterministic_hy`; Step 2: `thinned_eventually_eq`; Step 3: `postpone`(a) at the thinned ends, moved to the ends of `g` by `tendsto_ends_of_eq_shift`; Step 4: `limits` with `ρ = y`, `tendsto_log_ceil_rpow_div`; Step 5: `regret_levels`) |
| cor:infimum | frozen | Incognita.Statements.P011.infimum | the suprema and infima in `EReal` (decision 7); proof: Incognita.P011.infimum (the strict inequality: Incognita.P011.lt_lam_of_mem (`main_exists_grid`); the corollary from the frozen type of `thm:approach`: Incognita.P011.infimum_of_approach_type (via `infimum_of_approach`), applied to `Incognita.P011.approach`) |
| thm:m1 | frozen | Incognita.Statements.P011.m1_levels | the learner is chosen before `x` (decision 11); proof: Incognita.P011.m1_levels (Step 1: `virtual_full`; Steps 2–3: `postpone_full`(a), `limits_full` with `ρ = x`, `tendsto_log_t_succ_div`; Step 4: `eventually_lt_div_log_of_monotoneOn`; Step 6: `regret_levels`) |
| lem:prefix | frozen | Incognita.Statements.P011.prefix_profile | counts and regret, one statement; proof: Incognita.P011.prefix_profile (Step 2: `policy_eq_of_t_eq`; Steps 3–4: `integral_pullCount_eq_of_policy_eq`, from LML's `IsAlgEnvSeq.isAlgEnvSeqUntil_of_policy_eq` and `IsAlgEnvSeqUntil.map_history`) |
| lem:exact | frozen | Incognita.Statements.P011.exact_continuation | proof: Incognita.P011.exact_continuation (Step 1: `ceil_rpow_bounds`; `two_le_exactSeq`, `exactSeq_strictMono`) |
| lem:trivial | frozen | Incognita.Statements.P011.trivial_level | proof: Incognita.P011.trivial_level (`eventually_lt_div_log_of_monotoneOn`, for one function: property (a) of a profile on the grid `g`) |
| lem:diagonal | frozen | Incognita.Statements.P011.diagonal | proof: Incognita.P011.diagonal (Step 1: `diagonal_stage`, with the tolerance `η_k = 1/(k+2)` and the lower bound `x (1 - η) / (1 + η)` on the ratio of the low end in place of `(1 - δ_k) x² / (x + δ_k)`) |
| lem:batchfn | frozen | Incognita.Statements.P011.batch_actions | items (i)–(ii), for one deterministic learner batched on a grid (decision 13); proof: Incognita.P011.batch_actions (Step 1: the virtual histories `exists_virtualHist`, `σ n` the action of round `n`; Step 2: `virtualHist_agree`, `action_ae_eq_batch`; Step 3: `hasCondDistrib_batch_rewards`, by induction on the number of rewards with `HasCondDistrib.compProd`, then `HasCondDistrib.condDistrib_ae_eq`) |
| lem:batchfn | frozen | Incognita.Statements.P011.batch_actions_model | last claim: in $\mathcal M_0$ the functions of two grids with the same first $k$ ends coincide (decision 13); proof: Incognita.P011.batch_actions_model (`batch_core` for each grid; Step 4: `policy_eq_of_t_eq`, `nextAction_eq_of_policy_eq`, `virtualHist_congr`) |
| lem:thinned | frozen | Incognita.Statements.P011.thinned_grid | (i); that $\tilde g$ is a grid is part of `Grid.thin`; proof: Incognita.P011.thinned_grid (`Grid.thinSeq_mem_range`, `Grid.rpow_le_thinSeq_succ_succ`) |
| lem:thinned | frozen | Incognita.Statements.P011.thinned_ends_lt | (ii); proof: Incognita.P011.thinned_ends_lt (`t̃ (k + 1)` the least end of `g` above `1` or `t̃ k ^ y`: `isLeast_thinSeq_one`, `isLeast_thinSeq_succ_succ`; the induction of Step 2: `thinSeq_eq_of_inter_Iio`) |
| lem:thinned | frozen | Incognita.Statements.P011.thinned_eventually_eq | (iii); proof: Incognita.P011.thinned_eventually_eq (`eventually_rpow_lt_t_succ`, `thinSeq_succ_eq_of_rpow_lt`; `d ≥ 0` from `exists_thinSeq_eq_t`: `t̃ k = t ℓ` with `ℓ ≥ k`) |
| lem:virtual | frozen | Incognita.Statements.P011.virtual | (i)–(ii) for the postponement `Π^y`; (i) with the measurability of the actions (decision 14); proof: Incognita.P011.virtual (Step 1: `measurable_action`, `isDeterministic_postponedAlg`; Step 1b: `isBatched_postponement`; Steps 1c–1d: `infoModel_postponement`, from `action_congr` (the action reads the grid through its first `k` ends, the windows and the policies before `κ.t (k + 1)`) and `thinSeq_eq_of_inter_Iio`; Step 2: `map_hist_postponedAlg_one`; Step 3: `map_virtual_succ` (the rewards of the batch given `H_(t̃_k)` by `hasCondDistrib_batch_rewards` for both learners, read in the order `ρ_V⁻¹` by `map_pi_arm`, then `Measure.map_compProd_of_map_fiber`), `map_virtual_eq`; Step 4: `pullCount'_virtual_of_action`, from `windowCount_arm_of_le`) |
| lem:virtual | frozen | Incognita.Statements.P011.virtual_full | (i)–(ii) for the full postponement `Π^(∞)`; proof: Incognita.P011.virtual_full (as for `virtual`; Step 1e: `infoModel_fullPostponement`, the window end `t (ℓ + 1)` read from `𝓜_1`) |
| lem:window | frozen | Incognita.Statements.P011.window | (i)–(iv) for `Π^y` (decision 14); proof: Incognita.P011.window (`window_core` for any `σ`, window `s < T` and `L ≥ 1`; `s < T` by `thinned_grid`; Steps 1–3: `windowCount_arm` (`n'_c(t)` counts the first `t - s` rounds of `Postponed.order`), `windowCount_arm_of_le`, `windowCount_arm_le` (a prefix of lists, `take_filter_prefix_filter_take`, in place of the case split `i ≤ M` / `i > M`), `windowCount_arm_eq_zero`; Step 4: `scale_mem` (the pigeonhole of `def:postponed`), `rareCount_lt`) |
| lem:window | frozen | Incognita.Statements.P011.window_full | (i)–(iv) for `Π^(∞)`; proof: Incognita.P011.window_full (`window_core` with `s = t k < T = t (k + 1)`) |
| prop:postpone | frozen | Incognita.Statements.P011.postpone | (a)–(c) for `Π^y`; proof: Incognita.P011.postpone (`postpone_core` for any window ends `κ.t k < T k ≤ κ.t (k + 1)`, by `thinned_grid`; Step 1: `ae_pullCount_postponedAlg` (`N_c(t) = N_c(V) + n'_c(t)(V)`), `integral_comp_virtual` (from `map_virtual_eq`), `ae_pullCount_batch`; Steps 2–4: `integral_pullCount_postponedAlg_le` with the pointwise bounds `windowCount_arm_le_add`, `windowCount_arm_floor_le` (from `window_core`); `E'[m_c(V)] ≤ e_c(t̃_(k+1))` through the pointwise `m_c(v) ≤ N_c(v) + n_c(t̃_(k+1))(v)`) |
| prop:postpone | frozen | Incognita.Statements.P011.postpone_full | (a)–(c) for `Π^(∞)` (the last sentence); proof: Incognita.P011.postpone_full (`postpone_core` with `T k = t (k + 1)`) |
| lem:limits | frozen | Incognita.Statements.P011.limits | (i)–(ii) for `Π^y`; `k₁` before `ν`, `c` (decision 14); proof: Incognita.P011.limits (`k₁` and `log t*_k / log t̃_k → ρ` by `limits_windows`, from the grid and the windows only: Step 3, with the squeeze `log T_k - log 4 - (2K+4) log L_k ≤ log t*_k ≤ log T_k`; the limits by `limits_of_bounds` from the bounds of `postpone_core`: Step 1 `tendsto_excess`, Step 2 with `exists_t_lt_le`, Step 4) |
| lem:limits | frozen | Incognita.Statements.P011.limits_full | (i)–(ii) for `Π^(∞)`; proof: Incognita.P011.limits_full (as `limits`, with `T_k = t (k + 1)`) |
| cite:INC-P000-thm:lower | cited | Incognita.Statements.P000.lower_liminf, Incognita.Statements.P000.lower_regret_liminf | (i) and (ii) of the cited node; proved in the library (`Incognita.P000.lower_liminf`, `Incognita.P000.lower_regret_liminf`); (H2) gives their `IsBigO` hypothesis since `log t_ℓ > 0` |
| cite:INC-P000-thm:upper | cited | Incognita.Statements.P000.hy_infoModel_zero, Incognita.Statements.P000.hy_isConsistent, Incognita.Statements.P000.hy_tendsto_count | proved in the library; HY is deterministic by construction (`hyAlg` is an `Algorithm.deterministic`) |
| cite:INC-P000-prop:dyA | cited | Incognita.Statements.P000.dyadic_upper | proved in the library; stated for `hyAlg w₀ β g.hyOmega θ γ g` with any `θ, γ → 0` in the ranges of `def:hy`, which contains `hy 1 2 g` (`Grid.hyTheta_mem`, `Grid.hyGamma_mem`, `Grid.tendsto_hyTheta`, `Grid.tendsto_hyGamma`) |
| cite:INC-P006-prop:kinf | cited | Incognita.Statements.P006.kinf_bounds, Incognita.Statements.P006.kinf_bernoulli, Incognita.Statements.P006.kinf_bounds_of_gap_pos | proved in the library |

## Modelling decisions

1. **Common setting, reused.** Arms, instances, $\mathcal K_{\inf}$, learners, counts, grids,
   batched learners, information models and consistency at the batch ends are those of P006 and
   P000, with their conventions (P006 blueprint, decisions 1–9; P000 blueprint): `α` a finite type
   with measurable singletons and `K = Fintype.card α ≥ 2` (`hK`); an instance is a Markov kernel
   `ν ∈ unitBandits α`; $\mathcal K_{\inf}(\nu_a,\mu^\star)$ is the `toReal` of LMLExplore's `dInf`
   (in $(0,\infty)$ for a sub-optimal arm, P006 `prop:kinf`(v)); `Grid (Fintype.card α)`;
   `InfoModel k π` for a family `π` indexed by the grids. No object of the setting is redefined.
2. **Rounds.** P011 works with rounds $t=1,2,\dots$ and $N_a(t)$, the pulls in the rounds
   $1,\dots,t$: this is LML's `pullCount IT.action a t` (pulls in the 0-based rounds
   $0,\dots,t-1$) with no shift, so every quantity of the paper is evaluated at the paper's `t`;
   $\log t$ is `Real.log t` for `t : ℕ` (junk values at `t = 0, 1`, irrelevant for limits).
3. **Prefixes.** A prefix $p=(t_1,\dots,t_m)$ is a structure `GridPrefix K` with `len = m ≥ 1`,
   `t : ℕ → ℕ`, `max 2 K ≤ t 1` and `t j < t (j + 1)` for `1 ≤ j < len`. The values of `t` outside
   `1..len` are not part of the prefix and are never read; this avoids a dependent type `Fin m → ℕ`
   with a shifted index. `Grid.Extends g p` is `g.t j = p.t j` for `1 ≤ j ≤ p.len`. Every prefix is
   the beginning of a grid (Lemma `lem:exact`), and every grid gives prefixes
   (`Grid.extends_self`).
4. **Exact continuation, eventually exact.** $\mathcal E_x(p)$ is the sequence
   `GridPrefix.exactSeq p x : ℕ → ℕ`, defined by recursion (`t 0 = 0`; the prefix; then
   `⌈t ℓ ^ x⌉₊`, real power and `Nat.ceil`). It is a sequence, not a `Grid`, because that it is a
   grid is the content of Lemma `lem:exact` (frozen as `exact_continuation`: there is a grid whose
   `t` is this sequence). `Grid.IsEventuallyExact g x` is
   `∃ ℓ₀, ∀ ℓ ≥ ℓ₀, g.t (ℓ + 1) = ⌈(g.t ℓ) ^ x⌉₊`. Witness: the doubly exponential grid is
   eventually exact for `x = 2`; exclusion: the sequential grid is not.
5. **Profiles.** `IsProfile φ` for `φ : Grid K → ℕ → ℝ`, a structure with three fields: (a)
   `φ g t ≥ 0` for `t ≥ 1`, (a) `MonotoneOn (φ g) (Set.Ici 1)`, (b) if `g.t j = g'.t j` for
   `1 ≤ j ≤ ℓ`, then `φ g t = φ g' t` for `1 ≤ t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1))`. The argument is
   the paper's round (decision 2), whose domain $\{1,2,\dots\}$ is kept by restricting (a) and (b)
   to `t ≥ 1`; `φ g 0` is free. Witness: a grid-independent family (`isProfile_const`, e.g.
   `c log t`); exclusion: `φ g t = t 1` (it reads the end of the current batch).
6. **Deterministic learners.** Definition `def:deterministic` (every $\pi_t(\cdot\mid h)$ a Dirac
   mass) is LML's `Learning.Algorithm.IsDeterministic` (every policy is `Kernel.deterministic f`
   for a measurable `f`); on a finite discrete set of arms the two agree (the measurability of `f`
   is Step 1 of the paper's proof of `lem:batchfn`). A deterministic learner for imposed grids is
   `∀ g, (π g).IsDeterministic`. Used by `approach`, `m1_levels`, `batch_actions` and
   `batch_actions_model`.
7. **Lower and upper limits.** As in P000 (its decision 7), no `Filter.liminf`/`limsup` in `ℝ` (junk
   values for unbounded sequences): `liminf u ≥ L` is `∀ c < L, ∀ᶠ t in atTop, c < u t`;
   `liminf u > L` is `∃ c > L, ∀ᶠ t in atTop, c < u t`; `liminf u ≤ L` is
   `∀ c > L, ∃ᶠ t in atTop, u t < c`; `limsup u ≤ L` is `∀ c > L, ∀ᶠ t in atTop, u t < c`;
   `limsup u ≥ L` is `∀ c < L, ∃ᶠ t in atTop, c < u t`; (H2) `limsup_ℓ u_ℓ < ∞` (a non-negative
   sequence) is `∃ C, ∀ᶠ ℓ in atTop, u_ℓ ≤ C`. The supremum over the grids of lower limits in
   `cor:infimum` (`infimum`) is computed in `EReal`, where `Filter.liminf` has no junk value.
8. **(H1)–(H2) on every grid.** The hypotheses of `thm:main` are kept as in the paper: for every
   grid `g` with `Tendsto g.ratio atTop (nhds x)`, consistency (`hcons`) and (H2) (`hlog`). In
   (iii), (H2) is assumed for every sub-optimal arm `c`, which contains (H2) for `a`; the
   sub-optimal arm `a` is kept (`ha`): without it the strict inequality of (iii) would fail
   ($S(\nu)=0$, regret $0$).
9. **Splitting.** `thm:main` gives four statements: (i), (ii), and (iii) split into its two claims.
   `cor:hy` gives two: membership and the levels on every grid (`hy_levels`; the middle inequality
   `liminf ≤ limsup`, true for every real sequence, is not written), and the strict inequality
   (`hy_exists_grid`). `lem:prefix` is one statement (a conjunction for the counts and the regret).
   HY with its default parameters is `hy 1 2 g` (P000: `w₀ = 1`, `β = 2`, default `ω^dy`, `ϑ`, `γ`).
10. **Number of arms in the grid lemmas.** `lem:exact`, `lem:trivial` and `lem:diagonal` do not
    involve arms; they are stated for grids `Grid K` with any `K : ℕ`, as P006 and P000 state
    their grid lemmas (`grid_logEnd`, `sums_grid`).
11. **Section 4.1 and the order of the statements pull requests.** The first statements pull
    request froze the results of Section 4 that rest on Theorem `thm:main` and the lemmas of its
    proof (Appendix B). The second freezes Theorem `thm:approach`, Corollary `cor:infimum`, Theorem
    `thm:m1` (from the drafts of the first, now removed from `Exploration/`), `lem:batchfn` and,
    with the thinned grid, `lem:thinned`. Their encodings: in `thm:m1`, the learner is quantified
    before `x` ("which does not depend on `x`"); in `thm:approach` and `thm:m1` one statement holds
    the counts and the regret, so that the same learner serves both; "`lim_ℓ = limsup_t = L`" is
    `Tendsto` at the ends together with `limsup ≤ L` and `limsup ≥ L`; `cor:infimum` is written with
    `let` and `EReal`. These three statements are existential in the learner: they use neither the
    thinned grid nor the postponed learner. The postponed learner (`def:postponed`) and the results
    stated with it (`lem:virtual`, `lem:window`, `prop:postpone`, `lem:limits`) are left to a third
    statements pull request (size, AGENTS.md 6.1).
12. **Thinned grids.** $\tilde g$ is `g.thin hy : Grid K` for `hy : 1 < y`, whose ends are the
    sequence `g.thinSeq y` (defined for every `y`, by recursion and `Nat.find`: `t̃ (k + 1) = t ℓ`
    for the least `ℓ ≥ 1` with `t̃ k ^ y ≤ t ℓ`, which is the least end of `g` that is at least
    `t̃ k ^ y` since the ends increase). Unlike the exact continuation (decision 4), the thinned grid
    is a `Grid` by definition, because the postponed learner runs `π^{g̃}` on it: the definition
    carries the proof that its ends increase strictly (`t̃ k ≥ 2` and `y > 1` give
    `t̃ k < t̃ k ^ y ≤ t̃ (k + 1)`), so Lemma `lem:thinned`(i) keeps its two other claims. The window
    end `T_k = ⌈t̃_k ^ y⌉` is written inline (`Nat.ceil` of the real power). Known case: for
    `1 < y ≤ 2` the doubly exponential grid is its own thinned grid (`Grid.thin_doublyExp`);
    exclusion: for `y = 2` the thinned grid of `𝖲_2` skips its end `3` (`Grid.thin_sequential_two`).
    "The ends of `g` smaller than `t`" (`lem:thinned`(ii)) is the set `Set.range g.t ∩ Set.Iio t`.
13. **Lemma `lem:batchfn`.** Rounds from `0`: the paper's rounds `s_k < t ≤ s_(k+1)` are the `n`
    with `κ.t k ≤ n < κ.t (k + 1)`, `A_t` is `IT.action n`, `Y_t` is `IT.feedback n`, and `H_(s_k)`
    is `IT.hist (κ.t k) : Hist Unit α ℝ (κ.t k)` (LML's history of the rounds `0, …, κ.t k - 1`).
    The functions `σ_t` are one function `σ : ℕ → Hist Unit α ℝ (κ.t k) → α` (index `n`), chosen
    before the instance; each `σ n` is measurable (the proof builds them from measurable action
    functions, and the postponed learner needs it). Item (ii) is
    `condDistrib (i ↦ IT.feedback (κ.t k + i)) (IT.hist (κ.t k)) P h = Measure.pi (i ↦ ν (σ (κ.t k + i) h))`
    for `P.map (IT.hist (κ.t k))`-almost every `h`, `i : Fin (κ.t (k + 1) - κ.t k)`. The last claim
    is a second statement, about a family `σ κ m n` (grid, length of the history, round) that
    satisfies (i)–(ii) for every `π^κ` at every batch and the coincidence: the length is an argument
    so that the functions of two grids have the same type.
14. **The postponed learner (third statements pull request).** `Incognita/BatchedBandits/Postponed.lean`.
    * *The functions `σ_t`.* Definition `def:postponed` uses "the functions of Lemma `lem:batchfn`",
      which the lemma only asserts to exist; a definition cannot use the frozen (unproved) lemma, so
      `batchActions alg hdet v n` is the construction of its proof (Step 1):
      `σ n v = f_n(v, (σ i v, 0)_(m ≤ i < n))`, `f_n` LML's `Algorithm.nextAction` (canonical: a Dirac
      kernel determines its point on a space with measurable singletons), by well-founded recursion
      on `n`. That these are the functions of the lemma for a batched learner is the proof of
      `batch_actions`; the frozen statements of Appendix C need no more than this definition.
    * *One construction, two variants.* `postponedAlg alg hdet κ T` takes the original learner, the grid
      `κ` and the window ends `T k`; `postponement π hdet hy g` is it with `π g̃`, `κ = g̃ = g.thin hy`,
      `T_k = ⌈t̃_k ^ y⌉₊`, and `fullPostponement π hdet g` with `π g`, `κ = g`, `T_k = t (k + 1)`.
      Every result of Appendix C after the definition is stated "for both variants", so each gets two
      frozen statements (`<name>` and `<name>_full`), both citing the node.
    * *Window data.* `windowCount σ s T c` (`m_c(v)` for `T = T_k`, and `n_c(t)`, `n'_c(t)` of
      `lem:window` for `T = t`; `windowCount_eq_pullCount_sub` relates it to LML's `pullCount`), `scale` (`r(v)`, the `sInf` of `{r | 1 ≤ r ≤ K + 1, no arm in the
      interval}`, non-empty by the paper's pigeonhole argument), `frequent` (`F(v)`), `rareCount`
      (`m̄(v)`), `order` (the window, frequent rounds first, each group increasing), `reorder` (`ρ_v`)
      and `reorderInv` (`ρ_v⁻¹`), `arm` (`a'_t(v) = σ (ρ_v n)`), for any `σ : ℕ → α`, `s`, `T`, `L`;
      the learner uses `σ = batchActions alg hdet v`, `s = κ.t k`, `T = T k`, `L = 1 + log (κ.t k)`.
      Rounds from `0`: the paper's window `t̃_k < t ≤ T_k` is `κ.t k ≤ n < T k`, its `ρ_v(t̃_k + i)`
      (the `i`-th round of the list, `i ≥ 1`) is `(order).getD (n - s)` for `n = t̃_k + i - 1`.
    * *Virtual histories.* `Postponed.virtual alg hdet κ T k : Hist (κ.t k) → Hist (κ.t k)`, by
      recursion on `k` (`Φ_0 = Φ_1 = id`); the first rounds of a history are Mathlib's `Fin.take`, and
      the reward at `ρ_v⁻¹ i` is read with LMLExplore's `histReward` (total, `0` outside the
      history, never read there).
    * *Measurability.* An LML algorithm needs measurable kernels. Proving the measurability of the
      action function is Step 1 of the paper's proof of `lem:virtual`, so `postponedAlg` plays the
      Dirac mass at `Postponed.action … n` when this function is measurable, and `alg.policy n`
      otherwise; the frozen statements `virtual` and `virtual_full` state, as part of "`Π^y` is a
      deterministic learner", that every `Postponed.action … n` is measurable, so the second branch
      is never taken in a proved library.
    * *Quantifiers of `lem:limits`.* "`k₁` depends only on `g̃` and on the windows (not on `ν` nor `c`)"
      is the order `x, ρ, hg, hT, ∃ k₁, ∀ ν c γ`; "`t*_k` is defined for `k ≥ k₁`" is the two
      hypotheses of `prop:postpone`(c) for every `k ≥ k₁`.
    * *Witnesses.* `virtual`, `window`, `postpone` and their `_full`: the family
      `κ ↦ firstRewardAlg true false κ` (deterministic, in `𝓜_0`); for `postpone` the hypotheses of
      (c) also hold at `k = 1` (`y = 10`, `𝖲_2`: `t̃_1 = 2`, `Δ_1 = 1022 ≥ (1 + log 2)⁸`), and for
      `postpone_full` on `𝖲_2` thinned with exponent `10`. `limits` and `limits_full`: HY with its
      default parameters on the doubly exponential grid `2 ^ 2 ^ (ℓ - 1)` (its own thinned grid for
      `y = 2`), `x = ρ = 2`, the example instance and `γ = 1 / 𝒦_inf`, the hypotheses on `e_c` coming
      from the proved `Incognita.P000.hy_tendsto_count` and `Incognita.P011.hy_levels`.

## Back-translations

Each reading is from the Lean alone, unfolding the definitions; then the differences with the node.
Common to all: `α` is a finite type with measurable singletons and at least two elements; a grid is
a strictly increasing `t : ℕ → ℕ` with `t 0 = 0` and `max 2 |α| ≤ t 1`; a learner for imposed grids
is a function `π` from the grids to LML algorithms (Markov kernels `policy n` from the histories of
`n` rounds to `α`); `InfoModel 0 π` says that each `π g` is batched on `g` (during batch `ℓ + 1` the
policy depends on the rewards of the rounds `< t ℓ` only) and that, if two grids have the same ends
`t 1, …, t ℓ` and the round `n` is in batch `ℓ + 1` of both, their policies at `n` are equal;
`E[N_a(t)]` is the expected number of pulls of `a` in the first `t` rounds under the law of the
interaction of `π g` with the bandit `ν`; `K_a` is `(dInf unitLaws (ν a) m⋆).toReal`; "`g` converges
to `x`" is `g.ratio → x`, where `g.ratio ℓ = log t ℓ / log t (ℓ - 1)` for `ℓ ≥ 2`.

### Incognita.Statements.P011.main_lower (thm:main (i))
From the Lean: let `x > 1`, `π` with `InfoModel 0 π`, `ν ∈ unitBandits α` and `a` with
`gap ν a > 0`. Assume that, for every grid converging to `x`, `π g` is consistent at the batch ends
on `unitBandits α`, and `E[N_a(t ℓ)] / log t ℓ` is eventually bounded above. Then, for every grid
`g` converging to `x` and every `c < x / K_a`, eventually in `t`, `c < E[N_a(t)] / log t`; that is,
`liminf_t E[N_a(t)] / log t ≥ x / K_a`.
Differences with the node: none of substance; the liminf and limsup are encoded as in decision 7.

### Incognita.Statements.P011.main_exists_grid (thm:main (ii))
From the Lean: same hypotheses. For every prefix `p` there is a grid `g` converging to `x`, with
`g.t (ℓ + 1) = ⌈g.t ℓ ^ x⌉₊` from some `ℓ₀` on, whose first `p.len` ends are those of `p`, and a
`c > x / K_a` such that eventually `c < E[N_a(t)] / log t` under `π g`: `liminf > x / K_a`.
Differences with the node: none (prefix as a structure, decision 3).

### Incognita.Statements.P011.main_regret_lower (thm:main (iii), first claim)
From the Lean: as `main_lower`, with the eventual bound of `E[N_c(t ℓ)] / log t ℓ` for every arm `c`
with `gap ν c > 0`. Then for every grid `g` converging to `x` and every
`c' < x ∑_{c : Δ_c > 0} Δ_c / K_c`, eventually `c' < (∑_c Δ_c E[N_c(t)]) / log t`.
Differences with the node: (H2) for `a` is not repeated, being contained in (H2) for every
sub-optimal arm (decision 8).

### Incognita.Statements.P011.main_regret_exists_grid (thm:main (iii), second claim)
From the Lean: the hypotheses of `main_regret_lower`; for every prefix `p` there is an eventually
exact grid converging to `x` extending `p` on which `liminf_t R(t) / log t > x S(ν)`.
Differences with the node: as for `main_regret_lower`.

### Incognita.Statements.P011.no_learner_both_levels (cor:answer)
From the Lean: for `x > 1`, there is no `π` with `InfoModel 0 π` such that, for every grid `g`
converging to `x`, `π g` is consistent at the batch ends on `unitBandits α` and, for every
`ν ∈ unitBandits α` and every arm `a` with `gap ν a > 0`, both `limsup_t E[N_a(t)] / log t ≤ x² / K_a`
and `liminf_t E[N_a(t)] / log t ≤ x / K_a`.
Differences with the node: none.

### Incognita.Statements.P011.hy_levels (cor:hy, membership and levels)
From the Lean: for `x > 1`, `ν ∈ unitBandits α`, `a` sub-optimal, the family `g ↦ hy 1 2 g` is in
`InfoModel 0`, and, for every grid converging to `x`, under `hy 1 2 g`:
`liminf_t E[N_a(t)] / log t ≥ x / K_a`, `limsup_t ≤ x² / K_a` and `limsup_t ≥ x² / K_a`.
Differences with the node: the middle inequality `liminf ≤ limsup` is omitted (always true); HY
with its default parameters is `hy 1 2` (decision 9).

### Incognita.Statements.P011.hy_exists_grid (cor:hy, strict inequality)
From the Lean: same setting; for every prefix `p`, some eventually exact grid converging to `x` and
extending `p` has, under `hy 1 2 g`, `liminf_t E[N_a(t)] / log t > x / K_a`.
Differences with the node: none.

### Incognita.Statements.P011.prefix_profile (lem:prefix)
From the Lean: for `π` in `InfoModel 0`, `ν ∈ unitBandits α` and any arm `a`, the families
`(g, t) ↦ E_{π g}[N_a(t)]` and `(g, t) ↦ ∑_c Δ_c E_{π g}[N_c(t)]` are profiles: non-negative and
non-decreasing in `t ≥ 1`, and equal for two grids sharing `t 1, …, t ℓ` at every round
`1 ≤ t ≤ min (t (ℓ + 1)) (t' (ℓ + 1))`.
Differences with the node: none (decision 5).

### Incognita.Statements.P011.exact_continuation (lem:exact)
From the Lean: for `x > 1` and a prefix `p` (for any number of arms), there is a grid `g` with
`g.t = p.exactSeq x`; it extends `p`; for every `ℓ ≥ p.len`, `t ℓ < t (ℓ + 1)` and
`x ≤ log t (ℓ + 1) / log t ℓ ≤ x + log 2 / log t ℓ`; `g.ratio → x`; `g` is eventually exact for `x`.
Differences with the node: any `K` (decision 10).

### Incognita.Statements.P011.trivial_level (lem:trivial)
From the Lean: for `x ≥ 1`, `γ > 0`, a profile `φ`, a grid `g` converging to `x`, if
`liminf_ℓ φ g (t ℓ) / log t ℓ ≥ x² γ`, then `liminf_t φ g t / log t ≥ x γ`.
Differences with the node: any `K` (decision 10).

### Incognita.Statements.P011.diagonal (lem:diagonal)
From the Lean: for `x > 1`, `γ > 0`, a profile `φ` with `liminf_ℓ φ g (t ℓ) / log t ℓ ≥ x² γ` on
every grid converging to `x`: for every prefix `p` there is a grid converging to `x`, eventually
exact for `x`, extending `p`, with `liminf_t φ g t / log t > x γ`.
Differences with the node: any `K` (decision 10).

### Incognita.Statements.P011.approach (thm:approach)
From the Lean: for `x > 1` and `η > 0` there is a family `π` of learners, one per grid, each
deterministic (every policy a Dirac kernel of a measurable function), in `InfoModel 0`, such that for
every grid `g` converging to `x`: `π g` is consistent at the batch ends on `unitBandits α`, and for
every `ν ∈ unitBandits α`: for every arm `a` with `gap ν a > 0`, `E[N_a(t ℓ)] / log t ℓ → x² / K_a`,
`limsup_t E[N_a(t)] / log t ≤ x² / K_a` and `≥ x² / K_a`, and `liminf_t ≤ (x + η) / K_a`; and the
regret `∑_c Δ_c E[N_c(t)]` has the same four properties with `x² S(ν)` and `(x + η) S(ν)`,
`S(ν) = ∑_{c : Δ_c > 0} Δ_c / K_c`.
Differences with the node: none of substance (decisions 7 and 11); the regret claims hold for every
`ν`, including those without a sub-optimal arm, where they are trivial, as in the paper.

### Incognita.Statements.P011.m1_levels (thm:m1)
From the Lean: there is one family `π` of deterministic learners in `InfoModel 1` (during batch
`ℓ + 1` the policy depends on the grid only through `t 1, …, t (ℓ + 1)`) such that for every `x > 1`
and every grid `g` converging to `x`: `π g` is consistent at the batch ends on `unitBandits α`, and,
for every `ν ∈ unitBandits α` and sub-optimal `a`, the limit at the ends and the `limsup` over all
rounds are `x² / K_a` and the `liminf` over all rounds is `x / K_a` (`≥` and `≤`); the regret has the
same properties with `x² S(ν)` and `x S(ν)`.
Differences with the node: the learner is quantified before `x`, which is the paper's "which does
not depend on `x`" (decision 11).

### Incognita.Statements.P011.infimum (cor:infimum)
From the Lean: for `x > 1`, `ν ∈ unitBandits α`, `a` sub-optimal, let `C` be the families `π` in
`InfoModel 0` that, on every grid converging to `x`, are consistent at the batch ends and have
`E[N_a(t ℓ)] / log t ℓ` eventually bounded; `λ(π) ∈ EReal` the supremum, over the grids converging to
`x`, of `liminf_t E[N_a(t)] / log t` (in `EReal`); `C'` the members of `C` with, on every grid
converging to `x`, the limit `x² / K_a` at the ends and the `limsup` `x² / K_a` over all rounds.
Then `x / K_a < λ(π)` for every `π ∈ C`, and `⨅_{π ∈ C} λ(π) = ⨅_{π ∈ C'} λ(π) = x / K_a`.
Differences with the node: none (`EReal`, decision 7).

### Incognita.Statements.P011.batch_actions (lem:batchfn, (i)–(ii))
From the Lean: for a grid `κ`, a deterministic learner `π` batched on `κ` and `k`, there is
`σ : ℕ → Hist Unit α ℝ (κ.t k) → α` with every `σ n` measurable such that, for every Markov kernel
`ν`, under `trajMeasure π (bandit ν)`: for every round `n` (from `0`) with `κ.t k ≤ n < κ.t (k + 1)`,
the action at `n` is almost surely `σ n` of the history of the first `κ.t k` rounds; and, for almost
every value `h` of that history, the conditional law of the rewards of the rounds
`κ.t k, …, κ.t (k + 1) - 1` given it is the product of the laws `ν (σ n h)`.
Differences with the node: rounds from `0`; the measurability of `σ` is added to the conclusion
(decision 13); `hK` (`K ≥ 2`) is the setting and is not used.

### Incognita.Statements.P011.batch_actions_model (lem:batchfn, last claim)
From the Lean: for a family `π` of deterministic learners in `InfoModel 0`, there is
`σ κ m n : Hist Unit α ℝ m → α`, all measurable, such that for every grid `κ`, every `k` and every
`ν`, `σ κ (κ.t k)` satisfies the two properties of `batch_actions` for `π κ` at batch `k + 1`, and,
whenever `κ, κ'` have the same ends `t 1, …, t k` and `κ.t k ≤ n < min (κ.t (k + 1)) (κ'.t (k + 1))`,
`σ κ (κ.t k) n = σ κ' (κ.t k) n`.
Differences with the node: "the functions of Lemma `lem:batchfn` coincide" is the existence of one
choice of these functions for all grids that coincide (decision 13).

### Incognita.Statements.P011.thinned_grid (lem:thinned (i))
From the Lean: for `y > 1` and a grid `g`, every end of the grid `g.thin hy` is an end of `g`, and,
for `k ≥ 1`, `t̃ k < ⌈t̃ k ^ y⌉₊ ≤ t̃ (k + 1)`.
Differences with the node: "`g̃` is a grid" is the type of `g.thin hy` (decision 12).

### Incognita.Statements.P011.thinned_ends_lt (lem:thinned (ii))
From the Lean: for `y > 1`, grids `g, g'` and `t : ℕ`, if the ends of `g` and of `g'` smaller than
`t` form the same set, so do the ends of `g.thin hy` and `g'.thin hy` smaller than `t`.
Differences with the node: "depend only through" as this implication (decision 12).

### Incognita.Statements.P011.thinned_eventually_eq (lem:thinned (iii))
From the Lean: for `1 < y < x` and a grid `g` converging to `x`, there are `k₀ ≥ 1` and `d` with
`t̃ k = t (k + d)` for every `k ≥ k₀`, and the thinned grid converges to `x`.
Differences with the node: none.

### Common reading of the postponed learner (Appendix C)
From the Lean (`Incognita/BatchedBandits/Postponed.lean`): for a deterministic learner `alg`,
`batchActions alg hdet v n` is the action of `alg` at round `n` (from `0`) after the history `v` of
`m` rounds followed by the rounds `m, …, n - 1` with the actions `batchActions … i` and reward `0`.
Given a window `s ≤ n < T` and `L`: `windowCount σ s T c` counts the `n ∈ [s, T)` with `σ n = c`;
`scale` is the least `r ∈ [1, K + 1]` with no arm count in `[Δ / L^(2r+2), Δ / L^(2r))`
(`Δ = T - s`); `frequent` the arms with count `≥ Δ / L^(2r)`; `rareCount` the total count of the
other arms; `order` the window's rounds with a frequent arm, increasing, then the others, increasing;
`arm σ s T L n = σ (order[n - s])` in the window and `σ n` outside. `virtual … k` maps a history of
`κ.t k` rounds to the history that keeps the virtual history of its first `κ.t (k - 1)` rounds and
then, in batch `k`, the actions `σ i v` and the rewards of the original history permuted back. The
postponed learner plays `alg` in the first batch of `κ`, and in batch `k + 1 ≥ 2` the action
`arm (batchActions alg (virtual k h₀)) (κ.t k) (T k) (1 + log κ.t k) n` (as a Dirac mass, if this
action is measurable in the history). `postponement π hdet hy g` runs this with `π g̃`, `κ = g̃`,
`T_k = ⌈t̃_k ^ y⌉₊`; `fullPostponement π hdet g` with `π g`, `κ = g`, `T_k = t (k + 1)`.
Differences with `def:postponed`: the functions `σ_t` are the construction of the proof of
`lem:batchfn` (decision 14), not "the functions of the lemma"; the fallback branch of the policy
(decision 14).

### Incognita.Statements.P011.virtual (lem:virtual (i)–(ii), `Π^y`)
From the Lean: for `y > 1` and `π` deterministic in `InfoModel 0`: (i) every action function of the
postponement is measurable, each learner `postponement π hdet hy g` is deterministic, and the family is
in `InfoModel 0`; (ii) for every grid `g`, Markov kernel `ν` and `k ≥ 1`, the image of the law of the
interaction of the postponed learner with `ν` under `ω ↦ Φ_k(history of the first t̃_k rounds)` is the
law of the history of the first `t̃_k` rounds under `π g̃`, and almost surely each arm is pulled as
often in that history as in its image by `Φ_k`.
Differences with the node: "deterministic learner" includes the measurability of the actions,
written out (decision 14); the variant `Π^(∞)` is `virtual_full`.

### Incognita.Statements.P011.virtual_full (lem:virtual (i)–(ii), `Π^(∞)`)
From the Lean: as `virtual`, for `fullPostponement π hdet` (`g̃ = g`, `T_k = t (k + 1)`), with
`InfoModel 1` in (i) and `π g`, `g.t k` in (ii).
Differences with the node: as for `virtual`.

### Incognita.Statements.P011.window (lem:window, `Π^y`)
From the Lean: for `y > 1`, `π` deterministic in `InfoModel 0`, a grid `g`, `k ≥ 1`, a history `v`
of `t̃_k` rounds and an arm `c`, with `σ = batchActions (π g̃) v`, `s = t̃_k`, `T = ⌈t̃_k ^ y⌉₊`,
`L = 1 + log t̃_k`, `a' = arm σ s T L`, `F`, `m̄`: (i) for `T ≤ t ≤ t̃_(k+1)` the counts of `c` in
`[s, t)` under `a'` and `σ` agree; (ii) for `s < t ≤ T`, the count under `a'` is at most the count under
`σ` plus `m̄` if `c ∈ F`; (iii) if `c ∉ F`, the count under `a'` is `0` for `s < t` with `t + m̄ ≤ T`;
(iv) `m̄ 1(c ∈ F) ≤ K m_c / L²` and `m̄ < K (T - s) / L⁴`.
Differences with the node: rounds from `0` (the paper's rounds `t̃_k < s ≤ t` are `[t̃_k, t)`);
`t ≤ T_k - m̄` written `t + m̄ ≤ T_k`.

### Incognita.Statements.P011.window_full (lem:window, `Π^(∞)`)
From the Lean: as `window` with `π g`, `s = t_k`, `T = t_(k+1)`, `L = 1 + log t_k`.
Differences with the node: as for `window`.

### Incognita.Statements.P011.postpone (prop:postpone, `Π^y`)
From the Lean: for `y > 1`, `π` deterministic in `InfoModel 0`, a grid `g`, a Markov kernel `ν` and
an arm `c`, with `e t` and `e' t` the expected pulls of `c` in the first `t` rounds under `π g̃` and
under the postponement: for every `k ≥ 1`, (a) `e' t̃_k = e t̃_k`; (b) for `t̃_k < t ≤ t̃_(k+1)`,
`e' t ≤ e t + K e(t̃_(k+1)) / L_k²`; (c) if `K + 1 ≤ L_k⁴` and `L_k^(2K+4) ≤ T_k - t̃_k`, then
`t* = t̃_k + ⌊(T_k - t̃_k) / L_k^(2K+4)⌋₊` satisfies `t̃_k < t* ≤ T_k` and
`e' t* ≤ e t̃_k + e(t̃_(k+1)) / L_k²`.
Differences with the node: none of substance (`N_c(t)` is LML's `pullCount`, no shift, decision 2).

### Incognita.Statements.P011.postpone_full (prop:postpone, `Π^(∞)`)
From the Lean: as `postpone` with `π g`, the full postponement, `t_k`, `T_k = t_(k+1)`.
Differences with the node: none.

### Incognita.Statements.P011.limits (lem:limits, `Π^y`)
From the Lean: for `y > 1`, `π` deterministic in `InfoModel 0`, a grid `g`, `x, ρ > 1`, if the
thinned grid's ratios tend to `x` and `log ⌈t̃_k ^ y⌉₊ / log t̃_k → ρ`, there is `k₁ ≥ 1` such that
`K + 1 ≤ L_k⁴` and `L_k^(2K+4) ≤ T_k - t̃_k` for every `k ≥ k₁`, and, for every Markov kernel `ν`,
arm `c` and `γ > 0` with `e(t̃_k) / log t̃_k → x² γ` and `limsup_t e t / log t ≤ x² γ`:
`e'(t̃_k) / log t̃_k → x² γ`, `limsup_t e' t / log t ≤ x² γ` and `≥ x² γ`,
`limsup_k e'(t*_k) / log t*_k ≤ x² γ / ρ`, and `liminf_t e' t / log t ≤ x² γ / ρ`.
Differences with the node: `k₁` is chosen before `ν`, `c` and `γ` (the paper's "not on `ν` nor `c`");
`k₁ ≥ 1` is stated; limits encoded as in decision 7.

### Incognita.Statements.P011.limits_full (lem:limits, `Π^(∞)`)
From the Lean: as `limits` with `g` (ratios tending to `x`), `T_k = t_(k+1)`
(`log t_(k+1) / log t_k → ρ`), `π g` and the full postponement.
Differences with the node: as for `limits`.

## Open problems

None for the nodes frozen here.
