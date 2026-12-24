# Blueprint of P001-minimax-constant

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

Phase 1 is split in several pull requests (AGENTS.md §6.1, at most about 800 lines of Lean each).
The first one adds the definitions of the model and of the limit game with their checks and catalogue
entries; the second one adds the constants of `def:kappa`, the translations and relabellings of
`lem:g-act`, the frozen statements of `thm:main`, `prop:four` and `thm:bounds`, their witnesses and
their back-translations. A third statements pull request froze `cor:examples` and the
lemmas `lem:g-V`, `lem:g-like`, `lem:g-compact`, `lem:g-cont`, `lem:g-min` of the limit game. A
fourth one froze the symmetries of the limit game (`lem:g-act`, `lem:g-avg`, with the map $J$ of
`lem:g-act`(iii), `LimitGame.dupMap`) and the Gaussian results of the limit game and of
Appendix `sec:app-upper` that need no policy of the paper (`lem:embed`, `prop:u-local`,
`cor:four-c`, the subclass $\sigma=\bar\sigma$ of `cor:u-gauss`).
A fifth one resolved erratum E1 (no frozen statement changes: the two-armed bounds resting on
(H$_{\mathrm{fp}}$) became remarks) and froze the transfer statements `thm:lowEF` and `prop:lowtilt`,
the Skorokhod embedding `lem:skor`, `lem:timechange` and the staircase paths `lem:staircase` (with
the definition `LimitGame.staircase`).
A sixth one froze the parts of Appendix `sec:app-K2` that need no batched policy: the minorant
scheme of the lower bound (`lem:K2-upper`, `lem:K2-semi`, `lem:K2-step`, `prop:K2-Lexact`, with the
definitions of `def:K2-W`, `def:K2-step`, `def:K2-inf`) and the analysis of the risk of
test-then-commit (`lem:K2-series`, `lem:K2-tail`, `lem:K2-cell`, the first claim of `lem:K2-lip`,
with the quantities of the formula `(eq:K2-rho)`).
A seventh one defined the strong model of `def:g-pol` (`LimitGame.IsStrongModel`, discrete and
batched policies `LimitGame.DiscretePolicy`, their run, law $Q^\pi$ and risk $r(\pi,h)$) and the
batched value $V^\flat(H)$ of `def:batched` (`LimitGame.batchedValueOn`), and froze
`lem:g-disc`(b), (c), `lem:g-step`, `lem:g-dense`, `lem:g-bridge` and `cor:g-cont`.
An eighth one completed the strong-model and Appendix `sec:app-game` / `sec:app-lower` statements:
it promoted `LimitGame.restartPath`, `LimitGame.TimeGrid.cellPath` and `LimitGame.scaledDriftPath`
to `Incognita/StochasticBandits/LimitGameStrong.lean`, defined the simulated allocation and policy
of `def:lowsim` (`LimitGame.armFiltration`, `simReward`, `simArms`, `simLengths`, `simAlloc`,
`simObs`, `simRun`, `simLaw` in `Incognita/StochasticBandits/LimitGameSim.lean`), and froze
`lem:g-disc`(a) (`discrete_cell_law`), `lem:g-real` (`realize_discrete`), the batched-value parts
of `prop:four`(b) (`four_batched`), `prop:u-local`(i) (`local_gaussian_lower_batched`) and
`lem:embed` (`embed_gaussian_batched`), the usual augmentation `lem:g-UA` (`usual_augmentation`,
reusing Mathlib's `Filtration.rightCont`, `NullMeasurableSpace`, `Measure.completion` and Tau
Ceti's `Filtration.nullAugment`), and `lem:simW` (`simulated_isLimitPolicy`).
A ninth one defined Stage 1 of Screen-Core on a realization of the reward table (`def:sc`: the
radii, the active sets, the pulls, and the excess $D_k$ of Appendix `sec:app-u-screen`) and the
continuous batched policies of `def:u-batched` with their risk with variances, and froze the
screening lemmas `lem:u-dev`, `lem:u-survive`, `lem:u-cost`, `lem:u-var` and `thm:u-transfer`(i).
A tenth one defined the data of the two-armed limit game on a strong model (Appendix `sec:K2-red`:
$\ell_h(o)$, $\pi_\lambda$, $U^\lambda(o)$, $N(o)$, $\mathcal K_o$, $\mathbb P_v$, in
`Incognita/StochasticBandits/TwoArmData.lean`) and the proper prior $\Pi_{\lambda,d}$ of
`def:K2-prior`, and froze `lem:K2-gauss` (i)–(iii), `lem:K2-cost`, `lem:K2-box` and
`prop:K2-relax`.
An eleventh one defined the policies of Appendix `sec:app-K2` that are evaluated exactly (in
`Incognita/StochasticBandits/TwoArmPolicies.lean`: the Bayes recursion $R_{ij}$, $B_\varepsilon(d)$
and the class $\Pi_\varepsilon$ of `def:K2-rec`; the policy $\mathrm{TC}(b,S)$ and its risk; the
batched policy $\mathrm{TC}_\delta(b,S)$ of `def:K2-tc`), and froze `lem:K2-dp`, `lem:K2-rho`,
`lem:K2-conv` and the second claim of `lem:K2-lip`. Every result of Appendix `sec:app-K2` is now
frozen; `thm:u-upper`, `thm:u-transfer`(ii) and the Screen-Core claim of `thm:main`(ii) remain
(Open problems).
A twelfth one resolved erratum E2 (version 4 of the paper: the grid of $\mathrm{TC}_\delta(b,S)$
contains the time $4S$, and every $\delta$ with $1/\delta\in\mathbb N$ is admissible): it defined
the policy of version 4 (`TwoArm.tcBatchedEnd`, on the grid `TwoArm.tcGrid`, in
`Incognita/StochasticBandits/TwoArmGridTest.lean`) and froze `lem:K2-conv` again
(`twoArm_tc_batched_v2`) and the second claim of `lem:K2-lip` for the new policy
(`twoArm_tc_lipschitz_batched_v2`). The statements of version 3 (`twoArm_tc_batched`,
`twoArm_tc_lipschitz_batched`) stay and still count: they are the special case $4SN\in\mathbb N$,
true (E2 is a proof gap), and erratum E2 has no `- Frozen statement:` line (`certify.py check` lets
a later pull request add only `Revised in` and `Resolved by` lines under an entry).
A thirteenth one defined Screen-Core (`def:sc`) and the discretization of its core (`def:u-disc`)
as learners (in `Incognita/StochasticBandits/ScreenCorePolicy.lean`: for each value of the
randomization, a deterministic LML learner with measurable action maps; the regret of a learner
with an external randomization, `randomizedRegret`, is the average over the randomization) and
froze `thm:u-upper` (`screenCore_upper`).
A fourteenth one resolved the statement corrections SC1–SC3 (claims without a frozen statement): it
defined the discretization of `def:u-disc` as a learner of its own (`ScreenCore.coreAlgorithm`,
`ScreenCore.coreRegret`, in `Incognita/StochasticBandits/ScreenCoreDiscretization.lean`) and froze
the Screen-Core claim of `thm:main`(ii) (`upper_bound_screenCore`), `thm:u-transfer`(ii)
(`transfer_uniform`) and the limit of `prop:four`(b) (`four_batched_tendsto`).
Rows marked *planned* name what a later statements pull request freezes; they are not on `main`
yet. Since the owner's rule of 2026-12-01 (AGENTS.md §6.1, §9), every result
of the paper is frozen, the appendix results included: the rows *not frozen yet* wait for later
statements pull requests (or for definitions, Open problems).

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:regret | definition | Incognita.StochasticBandits.minimaxRegret | new; learners are LML's `Algorithm Unit α ℝ`, the regret is LML's `regret`; $R_T(\pi,\nu)$ inline as `∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))`; $\mathcal C^K$ = `productClass fun _ ↦ C` (P007) |
| def:class | definition | Incognita.StochasticBandits.subGaussClass | new |
| def:regular | definition | Incognita.StochasticBandits.RegularR1, Incognita.StochasticBandits.RegularR2, Incognita.StochasticBandits.IsRegular | new; (R1), (R2), and both |
| def:lowR2 | definition | Incognita.StochasticBandits.ContainsExpFamily, Incognita.StochasticBandits.ContainsPerturbations | new; the two cases of (R2); the family is LMLExplore's `Measure.expFamily ν₀ id θ` |
| def:alloc | definition | Incognita.StochasticBandits.LimitGame.Omega, Incognita.StochasticBandits.LimitGame.allocations, Incognita.StochasticBandits.LimitGame.filtration | new |
| def:limit | definition | Incognita.StochasticBandits.LimitGame.IsLimitPolicy | new; brackets written by martingales (Modelling decisions) |
| def:risk | definition | Incognita.StochasticBandits.LimitGame.likelihood, Incognita.StochasticBandits.LimitGame.loss, Incognita.StochasticBandits.LimitGame.risk, Incognita.StochasticBandits.LimitGame.value, Incognita.StochasticBandits.LimitGame.bayesValue | new; in `ℝ≥0∞` |
| def:batched | definition | Incognita.StochasticBandits.LimitGame.valueOn, Incognita.StochasticBandits.LimitGame.localValue | new; $V_K(H)$ and $V_K^{\mathrm{loc}}$ |
| def:batched | definition | Incognita.StochasticBandits.LimitGame.batchedValueOn | new (seventh statements pull request); the batched value $V^\flat(H)$, on a strong model |
| def:g-pol | definition | Incognita.StochasticBandits.LimitGame.IsStrongModel, Incognita.StochasticBandits.LimitGame.drift | new; the strong model $(\mathbb P_0,\mathbb P_h)$ on any probability space (Modelling decisions, The strong model) |
| def:g-pol | definition | Incognita.StochasticBandits.LimitGame.TimeGrid, Incognita.StochasticBandits.LimitGame.DiscretePolicy, Incognita.StochasticBandits.LimitGame.DiscretePolicy.run, Incognita.StochasticBandits.LimitGame.DiscretePolicy.law, Incognita.StochasticBandits.LimitGame.DiscretePolicy.risk | new; (a): grids, discrete policies, $(X,\tau)$, $Q^\pi$, $r(\pi,h)$, in `Incognita/StochasticBandits/LimitGameStrong.lean` (with the helpers `TimeGrid.time`, `TimeGrid.cellTime`, `DiscretePolicy.allocFrom`, `obsFrom`, `propsUpTo`, `props`, `alloc`, `obs`) |
| def:g-pol | definition | Incognita.StochasticBandits.LimitGame.DiscretePolicy.IsBatched, Incognita.StochasticBandits.LimitGame.DiscretePolicy.IsBatchedContinuous | new; (b), and (c) for batched policies; (c) for discrete policies is used by no statement, not defined |
| lem:g-disc | definition | Incognita.StochasticBandits.LimitGame.restartPath, Incognita.StochasticBandits.LimitGame.TimeGrid.cellPath, Incognita.StochasticBandits.LimitGame.scaledDriftPath | new (eighth statements pull request); $Y^{(i)}_k$, $c_i$, and the paths whose law is $\gamma_h(b,\cdot)$, in `Incognita/StochasticBandits/LimitGameStrong.lean` |
| def:lowsim | definition | Incognita.StochasticBandits.LimitGame.armFiltration, Incognita.StochasticBandits.LimitGame.simReward, Incognita.StochasticBandits.LimitGame.simArms, Incognita.StochasticBandits.LimitGame.simLengths, Incognita.StochasticBandits.LimitGame.simAlloc, Incognita.StochasticBandits.LimitGame.simObs, Incognita.StochasticBandits.LimitGame.simRun, Incognita.StochasticBandits.LimitGame.simLaw | new (eighth statements pull request); arm filtrations $\mathcal G^k$, simulated reward array, arms, round lengths, allocation $\tau$, observations $X$, run $(X,\tau)$ and law $Q$, in `Incognita/StochasticBandits/LimitGameSim.lean` |
| def:kappa | definition | Incognita.StochasticBandits.uStar, Incognita.StochasticBandits.aStar, Incognita.StochasticBandits.kappa, Incognita.StochasticBandits.lambdaK | new; `h` is Mathlib's `Real.binEntropy` |
| def:sc | definition | Incognita.StochasticBandits.ScreenCore.radius, Incognita.StochasticBandits.ScreenCore.active, Incognita.StochasticBandits.ScreenCore.pulls | new (ninth statements pull request); Stage 1 (the screening) only, as deterministic functions of a realization of the reward table: $\rho_n$, $S_n$, $n_k$, in `Incognita/StochasticBandits/ScreenCore.lean`; the policy itself (Stage 2 and the learner) is defined by the thirteenth statements pull request (the next rows) |
| lem:u-dev | definition | Incognita.StochasticBandits.ScreenCore.excess | new (ninth statements pull request); $D'$ of `lem:u-dev`, and $D_k$ of Appendix `sec:app-u-screen` for the row of arm $k$ |
| def:u-batched | definition | Incognita.StochasticBandits.LimitGame.DiscretePolicy.IsPathContinuous, Incognita.StochasticBandits.LimitGame.varDrift, Incognita.StochasticBandits.LimitGame.DiscretePolicy.riskVar | new (ninth statements pull request); a batched policy of `def:u-batched` is a `DiscretePolicy` of `def:g-pol`(a); continuity in the observed path, the paths $h_ks+\sqrt{v_k}W_k(s)$, the risk with variances $r(\pi,h;v)$, in `Incognita/StochasticBandits/LimitGameVariance.lean` |
| def:sc | definition | Incognita.StochasticBandits.ScreenCore.firstIn, Incognita.StochasticBandits.ScreenCore.nthIn, Incognita.StochasticBandits.ScreenCore.tableOf, Incognita.StochasticBandits.ScreenCore.cycleStart, Incognita.StochasticBandits.ScreenCore.cycleOf, Incognita.StochasticBandits.ScreenCore.stageOneArm, Incognita.StochasticBandits.ScreenCore.meanHat, Incognita.StochasticBandits.ScreenCore.varHat, Incognita.StochasticBandits.ScreenCore.garble, Incognita.StochasticBandits.ScreenCore.refArm, Incognita.StochasticBandits.ScreenCore.virtualArm, Incognita.StochasticBandits.ScreenCore.stageTwoArm, Incognita.StochasticBandits.ScreenCore.nextArm, Incognita.StochasticBandits.ScreenCore.extendArms, Incognita.StochasticBandits.ScreenCore.histArms, Incognita.StochasticBandits.ScreenCore.algorithm, Incognita.StochasticBandits.ScreenCore.randomization, Incognita.StochasticBandits.ScreenCore.expectedRegret | new (thirteenth statements pull request); the policy $\mathrm{SC}(\delta,A,\pi^\circ)$ as learners, in `Incognita/StochasticBandits/ScreenCorePolicy.lean`: the tie rules (an enumeration `e : α ≃ Fin K`), the table read from the history, the cycles and arms of Stage 1, $\hat\mu_k(N)$, $\hat\sigma_k^2$, $w_k$, $i_0$, $c$, the arms of Stage 2 and of the policy, the learner for each value $(u,g)$ of the randomization, the law of the randomization and the regret $R_T(\mathrm{SC},\nu)$ (Modelling decisions, Screen-Core as a learner) |
| def:regret | definition | Incognita.StochasticBandits.randomizedRegret | new (thirteenth statements pull request); $R_T$ of a policy with an external randomization drawn once: the average over the randomization of LML's regrets of the learners it selects |
| def:u-disc | definition | Incognita.StochasticBandits.ScreenCore.batchStart, Incognita.StochasticBandits.ScreenCore.batchIndex, Incognita.StochasticBandits.ScreenCore.batchArm, Incognita.StochasticBandits.ScreenCore.coreArmOf, Incognita.StochasticBandits.ScreenCore.clockOf, Incognita.StochasticBandits.ScreenCore.obsPathOf, Incognita.StochasticBandits.ScreenCore.coreProps, Incognita.StochasticBandits.ScreenCore.coreArm | new (thirteenth statements pull request); the discretization $\pi_T[m_0,\sigma]$ run on a stream of rewards (the core of Screen-Core): batches, the arms of a batch, the clocks $\hat\tau$ (the counts $N^{(i)}_k$ are LML's `pullCount` of the sequence of virtual arms), the observed path $\hat X$, the proportions $\hat\alpha^{(j)}$ and the arm of each round. The discretization as a learner of its own is the next row |
| def:u-disc | definition | Incognita.StochasticBandits.ScreenCore.coreAlgorithm, Incognita.StochasticBandits.ScreenCore.coreRegret | new (fourteenth statements pull request); $\pi_T[m_0,\sigma]$ as a learner of its own (for each value $u$ of $U$, the deterministic LML learner that plays `coreArm` on the rewards of the history), and its regret, the average over $u$ uniform on $[0,1]$; in `Incognita/StochasticBandits/ScreenCoreDiscretization.lean` |
| def:opt2 | definition | (not defined) | Opt₂ has no proved guarantee in the paper; nothing to freeze |
| lem:g-act | definition | Incognita.StochasticBandits.LimitGame.shiftMap, Incognita.StochasticBandits.LimitGame.translate, Incognita.StochasticBandits.LimitGame.relabelPath, Incognita.StochasticBandits.LimitGame.relabelMap, Incognita.StochasticBandits.LimitGame.relabel | new; the maps $\Phi_c$, $R_\sigma$ and the actions $\mathcal T_c$, $\mathcal P_\sigma$ of the lemma's setting, used by `four_invariant` and the statements of the lemma |
| lem:g-act | definition | Incognita.StochasticBandits.LimitGame.dupPath, Incognita.StochasticBandits.LimitGame.dupMap | new; the map $J$ of (iii), duplicating an arm `k₀ : α` into the extra arm `none` of `Option α` |
| lem:g-act | frozen | Incognita.Statements.P001.act_translate | (i) |
| lem:g-act | frozen | Incognita.Statements.P001.act_relabel | (ii) |
| lem:g-act | frozen | Incognita.Statements.P001.act_dup | (iii); the lemmas `Incognita.P001.isLimitPolicy_map_dup`, `Incognita.P001.risk_map_dup` (used by the proof of `four_mono`) prove it with `Φ := dupMap α k₀` |
| lem:g-act | frozen | Incognita.Statements.P001.act_mixture | (iv) |
| lem:g-act | proved | Incognita.P001.act_translate | (i), in `Incognita/P001/ActTranslate.lean`, following the paper's Step 2: `Incognita.P001.isLimitPolicy_translate` (in `Incognita/P001/Translate.lean`: `likelihood_girsanov` with $h=-c\mathbf 1$ read through $\Phi_c$ by `martingale_map_of_martingale_comp`), the check `LimitGame.risk_translate` and `LimitGame.translate_zero`, `Incognita.P001.translate_translate` (the densities multiply, `likelihood_mul_likelihood_shiftMap`), `Incognita.P001.translate_bind`, `Incognita.P001.measurable_translate_apply` (Tonelli), `Incognita.P001.tendsto_integral_translate` (`vitali_weak` with the bound $\E_Q[\ell_{-c\mathbf 1}^2]\le e^{Kc^2}$ of `likelihood_moment`) |
| lem:g-act | proved | Incognita.P001.act_relabel | (ii), in `Incognita/P001/Actions.lean`: `Incognita.P001.isLimitPolicy_relabel` (the martingales of `relabel` by `Incognita.P001.martingale_map_of_martingale_comp`, as for the duplication), `risk_relabel` (the check of `def:risk`), `Incognita.P001.relabelMap_comp`, `Incognita.P001.relabel_translate` (with LML's `MeasureTheory.map_withDensity_comp`, a density moved through an image measure) |
| lem:g-act | proved | Incognita.P001.act_dup | (iii), in `Incognita/P001/Actions.lean`: the lemmas `isLimitPolicy_map_dup`, `risk_map_dup` of `four_mono` applied to `dupMap` |
| lem:g-act | proved | Incognita.P001.act_mixture | (iv), in `Incognita/P001/Actions.lean`: the paper's Step 1 (`martingale_iff_forall_integral` and Fubini, Tau Ceti's `MeasureTheory.Measure.integral_bind`, `Incognita.P001.martingale_bind`), with the uniform bound $\E_Q[1+\sum_kX_k(t)^2]\le1+K$ from Wald's identity `IsLimitPolicy.integral_sq_eq` (`Incognita.P001.lintegral_bound_le`) instead of `lem:g-compact`(ii) and Cauchy–Schwarz |
| lem:g-avg | frozen | Incognita.Statements.P001.huntStein_average | |
| lem:g-avg | proved | Incognita.P001.huntStein_average | in `Incognita/P001/HuntStein.lean`, as in the paper. Step 1: $\bar Q_C$ is the mixture of the $\mathcal T_cQ$ under the probability $(2C)^{-1}\mathrm{Leb}|_{[-C,C]}$ (`Incognita.P001.average_eq_bind`, Mathlib's `Measure.bind_smul`), so `act_mixture` and `risk_translate` apply. Step 2 (`Incognita.P001.abs_integral_translate_average_sub_le`): $\lvert\E_{\mathcal T_a\bar Q_C}\varphi-\E_{\bar Q_C}\varphi\rvert\le\|\varphi\|\,\lvert a\rvert/C$ for bounded continuous $\varphi$ only, from the interval integrals of $g(c)=\E_{\mathcal T_cQ}\varphi$ (`Incognita.P001.integral_average_translate`), instead of a bound in total variation. Step 3: limit points by `limitPolicies_convex_compact` (sequential compactness), in $\mathcal W$ by `isClosed_setOf_isLimitPolicy`; invariance by `tendsto_integral_translate` and Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`; the risk bound by `continuousOn_risk_left` |
| lem:embed | frozen | Incognita.Statements.P001.embed_gaussian, Incognita.Statements.P001.embed_gaussian_batched | `embed_gaussian` gives the limit policy $Q_\pi$ and the two lower bounds; `embed_gaussian_batched` adds that $Q_\pi=Q^{\pi^\flat}$ for a batched policy $\pi^\flat$ with grid $i/T$ |
| lem:embed | proved | Incognita.P001.embed_gaussian_batched | in `Incognita/P001/EmbedGaussian.lean`, along the paper's three steps, through LML's array model (`Bandits.ArrayModel`), which turns the kernels of an LML learner into Borel maps of uniform seeds (`ArrayModel.algFunction`). Step 1: $U$ gives a sequence of uniform seeds (Mathlib's `Measure.exists_measurable_map_eq`); the rule of cell $i$ rebuilds the history of the first $i$ rounds from the seeds and $X(t_1),\dots,X(t_i)$ (reward $\mu_0+\sigma\sqrt T(X_a(t_{j+1})-X_a(t_j))$, with $X(t_0)$ read as $0$) and gives the cell to the arm of `algFunction`. Step 2: on every path with $y(0)=0$ the run is the array model on the seeds and the array $Z_{c,k}=\mu_0+\sigma\sqrt T(y_k((c+1)/T)-y_k(c/T))$ (`Incognita.P001.run_eq_arrayModel`, rows indexed by the pull counts as in the paper's reward table), and under $\mathbb P_h$ the seeds and the array have the law `arrayMeasure` $\nu^{T,h}$ (`Incognita.P001.map_seeds_array`, from Mathlib's independent increments of a pre-Brownian motion), whose run has the law `trajMeasure` (LML's `isAlgEnvSeq_arrayMeasure`). Step 3 as in the paper, with `discrete_isLimitPolicy` and `discrete_likelihood` |
| lem:embed | proved | Incognita.P001.embed_gaussian | from `embed_gaussian_batched` on a strong model built from Wiener measure (`Incognita.P001.exists_isStrongModel`, TauCeti's `wienerMeasure`); the two lower bounds from $Q_\pi\in\mathcal W$ |
| thm:main | frozen | Incognita.Statements.P001.tendsto_minimaxRegret | the limit, for a regular class, in eventual form |
| thm:main | frozen | Incognita.Statements.P001.lower_bound | part (i): the lower bound under (R2) alone |
| thm:main | proved | Incognita.P001.lower_bound | part (i), in `Incognita/P001/LowerBound.lean`, as in the paper (Appendix `sec:app-low-main`). Step 1, one law and one box: Cases 1 and 2 (`Incognita.P001.eventually_le_minimaxRegret_expFamily`) apply `transfer_expFamily`(ii) with $\varrho=\nu_0$, $\theta_0=0$ (the family of `ContainsExpFamily`), $\sigma^2=\psi''(0)=\mathrm{Var}(\nu_0)$ (Mathlib's `variance_tilted_mul` at $0$), on $S=[-M,M]^K$ or, on one side, on its image by $h\mapsto h\mp M\mathbf 1$, whose value is that of the box by `four_translate`; the instances are in $\mathcal C^K$ once $2M/(\sigma\sqrt T)<\beta_0$. Case 3 (`Incognita.P001.eventually_le_minimaxRegret_perturbations`) applies `transfer_perturbation` to the truncated $g_L$ of the paper (`Incognita.P001.exists_perturbation`: $\dot m_L\uparrow\mathrm{Var}(\nu_0)$ by monotone convergence, in $[0,\infty]$ since the variance may be infinite), with the instances Markov and in $\mathcal C^K$ once $M/\sqrt{I_LT}\le\min(t_{g_L},1/G)$. The constants $H$, $C_3$, $T_1$ are only used through $H>0$ and $\eta_T,\varepsilon_T\to0$ (`Incognita.P001.eventually_mul_sqrt_le`). Step 2 by `four_local` |
| thm:main | frozen | Incognita.Statements.P001.upper_bound | part (ii): the upper bound under (R1) alone, as a bound on $R^\star$; the claim on Screen-Core is `upper_bound_screenCore` |
| thm:main | frozen | Incognita.Statements.P001.upper_bound_screenCore | part (ii), the claim on Screen-Core (SC1): for every $\varepsilon>0$, parameters of Screen-Core with worst-case regret at most $(\bar\sigma V_K+\varepsilon)\sqrt T$ for $T$ large; it follows from `screenCore_upper` applied with $\min(1,\varepsilon/(3\bar\sigma+4))$ |
| thm:main | proved | Incognita.P001.upper_bound_screenCore | part (ii), the claim on Screen-Core, in `Incognita/P001/MainTheorem.lean`, Step 7 of the proof of `thm:u-upper`: `screenCore_upper` with $\min(1,\varepsilon/(3\bar\sigma+4))$, and $\mathcal C\subseteq\mathcal C(a,b,\bar\sigma,\sigma_{\mathrm p})$ |
| thm:main | proved | Incognita.P001.upper_bound | part (ii), in `Incognita/P001/MainTheorem.lean`, Step 7 of the proof of `thm:u-upper`: $\mathcal C\subseteq\mathcal C(a,b,\bar\sigma,\sigma_{\mathrm p})$ and `screenCore_upper`. The randomization of Screen-Core is removed by Kuhn's theorem (`minimaxRegret_le_iSup_randomizedRegret`), whose hypothesis, the joint measurability of the learners in the randomization and the history, is `Incognita.P001.measurable_algorithm_policy` |
| thm:main | proved | Incognita.P001.tendsto_minimaxRegret | in `Incognita/P001/MainTheorem.lean`: `lower_bound` and `upper_bound` |
| cor:examples | frozen | Incognita.Statements.P001.examples_unitLaws | rewards in $[0,1]$, limit $\frac12\VK_K$ |
| cor:examples | frozen | Incognita.Statements.P001.examples_bernoulli | Bernoulli rewards, limit $\frac12\VK_K$ |
| cor:examples | frozen | Incognita.Statements.P001.examples_bernoulli_half | Bernoulli rewards of mean at most $\frac12$, limit $\frac12\VK_K$ |
| cor:examples | frozen | Incognita.Statements.P001.examples_interval | rewards in $[a,b]$, limit $\frac{b-a}2\VK_K$ |
| cor:examples | frozen | Incognita.Statements.P001.examples_gaussian | Gaussian rewards, limit $\bar\sigma\VK_K$ |
| cor:examples | frozen | Incognita.Statements.P001.examples_gaussian_box | the non-asymptotic Gaussian bound on boxes |
| cor:examples | proved | Incognita.P001.examples_interval, Incognita.P001.examples_unitLaws, Incognita.P001.examples_bernoulli, Incognita.P001.examples_bernoulli_half | in `Incognita/P001/Examples.lean`, from `tendsto_minimaxRegret`. `Incognita.P001.isRegular_of_bernoulli`: a class of laws on $[a,b]$ that contains $p\delta_b+(1-p)\delta_a$ for $p\le\frac12$ is regular with variance $\frac{b-a}2$; (R1) as in the paper (`Incognita.P001.intervalLaws_subset_subGaussClass`), (R2) with $\nu_0=\frac12(\delta_a+\delta_b)$ and its exponential family on the side $\theta\le0$ (`Incognita.P001.exists_expFamily_eq_bernoulliMeasure`), the paper's argument for the Bernoulli laws of mean at most $\frac12$, used for all the bounded classes. `examples_unitLaws` uses `isRegular_unitLaws` |
| cor:examples | proved | Incognita.P001.examples_gaussian | in `Incognita/P001/Examples.lean`: `tendsto_minimaxRegret` and `isRegular_gaussian` |
| cor:u-gauss | frozen | Incognita.Statements.P001.examples_gaussian_box | class $\sigma\le\bar\sigma$ (the same statement as the last claim of cor:examples); $M$ any real ($M\le0$ is trivial) |
| prop:four | frozen | Incognita.Statements.P001.four_minimax | (a) |
| prop:four | frozen | Incognita.Statements.P001.four_local, Incognita.Statements.P001.four_batched | (b): `four_local` is $V_K=V_K^{\mathrm{loc}}$, `four_batched` is $V^\flat(H)=V_K(H)$ for compact $H$ and $V_K=\lim_M V^\flat([-M,M]^K)$ |
| prop:four | frozen | Incognita.Statements.P001.four_batched_tendsto | (b), the limit $V_K=\lim_{M\to\infty}V^\flat([-M,M]^K)$ (SC3); it follows from `four_batched` and the monotonicity of $M\mapsto V^\flat([-M,M]^K)$ |
| prop:four | proved | Incognita.P001.four_batched_tendsto | (b), the limit, in `Incognita/P001/FourBatched.lean`: $M\mapsto V^\flat([-M,M]^K)$ is nondecreasing (`Incognita.P001.batchedValueOn_mono`), so it tends to its supremum, which is $V_K$ (`four_batched`) |
| prop:four | frozen | Incognita.Statements.P001.four_translate, Incognita.Statements.P001.four_invariant, Incognita.Statements.P001.four_mono | (c): translated sets, the invariant minimax policy, $V_K\le V_{K+1}$ |
| prop:four | proved | Incognita.P001.four_minimax | (a), in `Incognita/P001/FourMinimax.lean`, as in the paper, by Sion's minimax theorem (Mathlib's `Sion.minimax'`, values in $[0,\infty]$) with other spaces, since a proof pull request adds no type: $E=(\Omega\to^b\R)\to\R$ (product topology), into which $\mathcal W$ goes by $Q\mapsto(\varphi\mapsto\E_Q\varphi)$ (continuous, injective by Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`, affine; image convex and compact by `limitPolicies_convex_compact`; lower semicontinuity of $Q\mapsto\int r(Q,h)\Pi(dh)$ from `bayesRisk_semicontinuous`, the sublevel sets of the image being images of compact sets), and $F=\mathcal P(\Omega)\to\R$ (product topology), into which a finitely supported prior goes by $\Pi\mapsto(Q\mapsto\int r(Q,h)\Pi(dh))$ ($0$ outside $\mathcal W$; finite by `Incognita.P001.lintegral_risk_ne_top`); the payoff is the evaluation at $Q$, continuous and linear. $\sup_\Pi\int r(Q,h)\Pi(dh)=\sup_hr(Q,h)$ is `Incognita.P001.iSup_lintegral_risk_eq`. When $\mathcal W$ is empty both sides are $\infty$ (the paper does not need this case) |
| prop:four | proved | Incognita.P001.four_local | (b), $V_K=V_K^{\mathrm{loc}}$, in `Incognita/P001/FourLocal.lean`, by Step 3 of the paper's proof: $V_K^{\mathrm{loc}}\le V_K$ by `LimitGame.valueOn_mono`; conversely minimizers $Q_M$ on the boxes $[-(M+1),M+1]^K$ (`Incognita.P001.exists_supRisk_eq_valueOn`: `lem:g-min`(iii) for $V_K(H)$, given some limit policy, from `supRisk_semicontinuous`, `limitPolicies_convex_compact` and Mathlib's `LowerSemicontinuousOn.exists_isMinOn`), a limit point by sequential compactness, and `continuousOn_risk_left`. When $\mathcal W$ is empty both sides are $\infty$ (the paper does not need this case) |
| prop:four | proved | Incognita.P001.four_batched | (b), the batched value, in `Incognita/P001/FourBatched.lean`. Step 1 ($V_K(H)\le V^\flat(H)$) as in the paper (`Incognita.P001.valueOn_le_iInf_iSup_risk`, with `discrete_isLimitPolicy` and `discrete_likelihood`, through `Incognita.P001.risk_eq_risk_law`). Step 2 ($V^\flat(H)\le V_K(H)$, `Incognita.P001.iInf_iSup_risk_le_valueOn`): a minimizer $Q_H$ (`values_attained`) is the weak limit of laws of batched policies with continuous rules by `lem:g-dense` (`batched_dense`) instead of `lem:g-step` followed by `lem:g-bridge` (a shortcut: `lem:g-dense` already gives batched policies), and $Q\mapsto\sup_{h\in H}r(Q,h)$ is continuous on $\mathcal W$ (`supRisk_semicontinuous`); $H=\emptyset$ separately (the constant policy, `DiscretePolicy.isBatchedContinuous_constant`). Step 3: `four_local` |
| prop:four | proved | Incognita.P001.four_translate | (c), translated sets, in `Incognita/P001/Translate.lean`: $\mathcal T_c$ maps $\mathcal W$ to $\mathcal W$ (`Incognita.P001.isLimitPolicy_translate`) and $r(\mathcal T_cQ,h+c\mathbf 1)=r(Q,h)$ (`LimitGame.risk_translate`); the converse inequality with $-c$. The compactness of $H$ is not used |
| prop:four | proved | Incognita.P001.four_invariant | (c), the invariant minimax policy, in `Incognita/P001/FourInvariant.lean`, by Step 2 of the paper's proof: a minimax $Q^\star$ (`values_attained`); a weak limit point $\bar Q$ of its Hunt–Stein averages, in $\mathcal W$ since $\mathcal W$ is closed, invariant by translation with $\sup_hr(\bar Q,h)\le V_K$ (`Incognita.P001.exists_translate_invariant_le_value`, from `huntStein_average`); then $\hat Q$ is the mixture $\lambda.\mathrm{bind}(\sigma\mapsto\mathcal P_\sigma\bar Q)$ for the uniform probability $\lambda$ on the permutations (`act_mixture`, `act_relabel`, `translate_bind`) |
| thm:bounds | frozen | Incognita.Statements.P001.bounds | the two-sided bound |
| thm:bounds | frozen | Incognita.Statements.P001.bounds_gaussian | the non-asymptotic Gaussian bound |
| thm:bounds | proved | Incognita.P001.bounds_gaussian | the Gaussian bound (Steps 1–5 of the proof of the lower bound), in `Incognita/P001/BoundsGaussian.lean`; steps that are not lemmas of the paper: `Incognita.P001.klDiv_map_history_action_le` (Step 1), `Incognita.P001.klBer_le_search` (Steps 1–2), `Incognita.P001.lambdaK_mul_exp_le_one_sub` (Step 3), `Incognita.P001.integral_regret_eq_of_gap` and `Incognita.P001.one_sub_exp_div_le_sum_exp` (Step 4). Step 2 averages over the position by the chain rule on the joint law of the position and the run (one data processing inequality), instead of the joint convexity of `kl` |
| thm:bounds | proved | Incognita.P001.bounds | the two-sided bound, in `Incognita/P001/BoundsValue.lean`, with two departures from the paper's proof (no error met). *Lower bound* (`Incognita.P001.le_iSup_risk`, `Incognita/P001/BoundsValueLower.lean`): Steps 1–5 run in the limit game itself, for any limit policy, so that Step 6 and the upper half of `cor:examples` are not needed; one good arm at a uniform position, of height $\sqrt{2\us(K-1)}$, on the grid $i/n$, then $n\to\infty$. The change of measure on $\mathcal F_t$ and the tangent inequality $e^y\ge e^c(1+y-c)$, used twice, replace the data-processing inequality for $\mathrm{kl}$ and its inversion (`Incognita.P001.search_le_limitPolicy`). *Upper bound* (`Incognita.P001.sqrt_mul_value_le`): an explicit learner instead of `cite:LS19-Thm6.1`, LMLExplore's mirror descent with the $\frac12$-Tsallis potential (`tsallisMD`). On the laws on $[0,1]$ with $\int(1-x)^2\le1-p$ its regret is at most $2\sqrt{2(1-p)KT}$ (`Incognita.StochasticBandits.minimaxRegret_le_of_sq_loss`, `Incognita/StochasticBandits/SmallLossRegret.lean`), and this class satisfies (R2) with $\bar\sigma^2=p(1-p)$ (`Incognita.P001.regularR2_sq_loss`), so `lower_bound` gives $\sqrt p\,V_K\le2\sqrt2\sqrt K$; then $p\to1$. It uses neither `upper_bound` nor `cor:examples` |
| cor:four-c | frozen | Incognita.Statements.P001.local_gaussian | the local Gaussian minimax regret on boxes, in eventual form |
| cor:four-c | proved | Incognita.P001.local_gaussian | in `Incognita/P001/LocalGaussianTendsto.lean`: `local_gaussian_tendsto` on the compact box; $M>0$ is not used |
| prop:u-local | frozen | Incognita.Statements.P001.local_gaussian_lower, Incognita.Statements.P001.local_gaussian_lower_batched | (i): `local_gaussian_lower` is the bound by $\sqrt T\,V_K(H)$; `local_gaussian_lower_batched` adds the bound by $\sqrt T\,V^\flat(H)$ and $\sqrt T\,V^\flat(H)=\sqrt T\,V_K(H)$ |
| prop:u-local | frozen | Incognita.Statements.P001.local_gaussian_tendsto | (ii), in eventual form |
| prop:u-local | proved | Incognita.P001.local_gaussian_lower_batched | (i), the bound by $\sqrt T\,V^\flat(H)$ and $\sqrt T\,V^\flat(H)=\sqrt T\,V_K(H)$, in `Incognita/P001/LocalGaussianBatched.lean`: `four_batched` and `local_gaussian_lower` |
| cor:u-gauss | frozen | Incognita.Statements.P001.gaussian_box_fixed_variance | the subclass $\sigma=\bar\sigma$, $M>0$ |
| prop:u-local | proved | Incognita.P001.local_gaussian_lower | (i), the bound by $\sqrt T\,V_K(H)$, in `Incognita/P001/EmbedGaussian.lean`: `embed_gaussian` with $\mu_0=0$, $\sigma=1$; the compactness of $H$ is not used |
| prop:u-local | proved | Incognita.P001.local_gaussian_tendsto | (ii), in `Incognita/P001/LocalGaussianTendsto.lean`. Lower bound: `local_gaussian_lower`. Upper bound: a batched policy with continuous rules, its discretization $\pi_T[0,1]$ (`def:u-disc`), and `Incognita.P001.exists_randomized_tendsto` ($R_T/\sqrt T\to r(\pi,h_0)$ as $T\to\infty$, $h\to h_0$: `thm:u-transfer`(ii) for Gaussian rewards of variance $1$), uniformly on the compact $H$. The rewards are the increments of the paths of a strong model (`regret_gaussian_stack`), so no invariance principle is needed; the randomization is removed by Kuhn's theorem (`minimaxRegret_le_iSup_randomizedRegret`, `Incognita/StochasticBandits/RandomizedMinimax.lean`) |
| cor:u-gauss | proved | Incognita.P001.gaussian_box_fixed_variance | in `Incognita/P001/EmbedGaussian.lean`: `embed_gaussian` with $\mu_0=(a+b)/2$, $\sigma=\bar\sigma$, $H=[-M,M]^K$; for $T\ge(2\bar\sigma M/(b-a))^2$ the means $\mu_0+\bar\sigma h_k/\sqrt T$ lie in $[a,b]$ |
| cor:examples, cor:u-gauss | proved | Incognita.P001.examples_gaussian_box | in `Incognita/P001/ExamplesGaussianBox.lean`: for $M>0$, `gaussian_box_fixed_variance` and the monotonicity of the minimax regret in the class (`Incognita.P001.minimaxRegret_mono`; the class $\sigma=\bar\sigma$ is contained in the class $\sigma\le\bar\sigma$); for $M\le0$ the box is empty or $\{0\}$ and its value is $0$ (`Incognita.P001.valueOn_box_eq_zero`, with `exists_isLimitPolicy` and `risk_zero`) |
| prop:K2 | remark | | not a result since the version of 2026-12-04 (erratum E1): numerical evidence under (H$_{\mathrm{fp}}$), about two computer runs; nothing to freeze (Open problems) |
| thm:u-upper | frozen | Incognita.Statements.P001.screenCore_upper | the bound on Screen-Core; the last sentence ("in particular `thm:main`(ii) holds") is `upper_bound` |
| thm:u-upper | lemma | Incognita.P001.expectedRegret_eq_lintegral | Step 1 of the proof, an exact form of `(eq:u-decomp)`, in `Incognita/P001/ScreenLaw.lean`: for $N\ge1$ and a Stage 1 of at most $T$ rounds, the regret of Screen-Core is the mean over the reward table of $\sum_k\Delta_kn_k+T'(\mu^\ast-\max_{k\in S}\mu_k)$ plus the regret of $\pi^\circ_{T'}[\hat\mu_{\mathrm{ref}},\bar\sigma]$ on the virtual instance. Pathwise part: `Incognita.P001.screenCore_run` (`Incognita/P001/ScreenRun.lean`), the run of the policy on a reward table, and `Incognita.P001.screenCore_loss_splice`. The unread entries of the table are independent of Stage 1 because the table is spliced at the index $N$ of each row from two independent tables (`Incognita.P001.measurePreserving_splice_stack`), instead of a conditioning on Stage 1; the joint measurability in the randomization and the table is `Incognita.P001.measurable_screenCore_arms` |
| thm:u-upper | lemma | Incognita.P001.lintegral_core_eq_randomizedRegret | Step 1, "the frozen core", in `Incognita/P001/CoreLaw.lean`: the core on virtual arms that may share the stack of one real arm has the regret of the discretization on the instance of the laws of $X+\sqrt{w_{c(k)}}G$; by induction on the rounds, given the history the unread entries and noises have their initial law (`Incognita.P001.lintegral_hist_shared`) |
| thm:u-upper | lemma | Incognita.P001.exists_core_policy | the ingredients of Step 4 (the core on the good event), with the choices of the core, of $\eta$ and of $T_0$ of Step 0 for given $M$ and $C_4$, in `Incognita/P001/CoreBound.lean`: for each box $[-M,M]^K$ and $C_4$, a continuous batched policy, $\eta\in(0,\frac12]$ and $T_0$ such that, for $T\ge T_0$, the regret of the discretization is at most $\bar\sigma\sqrt T(V_K+2\varepsilon)$ on the instances with local means in the box, $\lvert v_k-1\rvert\le\eta$ and fourth moments at most $C_4\bar\sigma^4$; from `transfer_discretization`, `iInf_iSup_risk_le_valueOn` and the continuity of the risk (tube lemma). For the virtual instance: `Incognita.P001.virtual_law` (mean, variance $\sigma_k^2+w$, fourth moment at most $16(\sigma_p^2+\bar\sigma^2)^2$), `Incognita.P001.abs_variance_add_garble_sub_one_le`, `Incognita.P001.abs_mean_virtualArm_sub_le` (means within $5\rho_N+3D$ of $\hat\mu_{\mathrm{ref}}$) and `Incognita.P001.iSup_sub_iSup_virtualArm_le` ($\mu^\ast-\max_S\mu\le2D$) |
| thm:u-upper | lemma | Incognita.P001.expectedRegret_screenCore_le | Steps 2 to 6 for given parameters, in `Incognita/P001/ScreenCoreUpper.lean`: the regret of Screen-Core is at most $K(b-a)+16K\sigma_{\mathrm p}\sqrt{AN}$, plus $(8KN+8T+10T\rho_N\sqrt T/\bar\sigma)\,\E D$, plus $10T\rho_N$ times the probability that a variance estimate fails, plus $\bar\sigma\sqrt T(V_K+2\varepsilon)$. $\E D$ and the probability: `Incognita.P001.lintegral_sum_excess_le`, `Incognita.P001.measure_exists_varHat_le` (`lem:u-dev`, `lem:u-var` for each row). Good event: `Incognita.P001.core_le_of_good`. Off it: `Incognita.P001.randomizedRegret_le_of_gap_le`, `Incognita.P001.gap_virtual_le` (gaps at most $10\rho_N+6D$; the paper has $4\rho_N+2D$). For convenience, the event $D>\bar\sigma/\sqrt T$ is handled for each table by $\1\le D\sqrt T/\bar\sigma$ instead of Markov's inequality |
| thm:u-upper | proved | Incognita.P001.screenCore_upper | in `Incognita/P001/ScreenCoreUpper.lean`. Step 0 (`Incognita.P001.exists_screen_parameters`) with $A=t$, $\delta=1/t^2$, $t$ large, instead of $A=6\log(1/\delta)$; the core and $\eta$ by `exists_core_policy`, on the box $M=10(\sigma_{\mathrm p}/\bar\sigma)\sqrt{Kt^3}+3=10(\sigma_{\mathrm p}/\bar\sigma)\sqrt{KA/\delta}+3$ of the paper. The proof gives $2\bar\sigma+4$ for $3\bar\sigma+4$; $\varepsilon\le1$ is not used |
| thm:lowEF | frozen | Incognita.Statements.P001.transfer_expFamily | (i), (ii), (iii), and the claim that the instances are defined; the family is LMLExplore's `ρ.expFamily id θ`, $\psi$ is Mathlib's `cgf id ρ` |
| thm:lowEF | lemma | Incognita.P001.transfer_expFamily_of_coupling, Incognita.P001.transfer_expFamily_setting, Incognita.P001.abs_deriv_cgf_sub_le, Incognita.P001.gap_expFamily_eq, Incognita.P001.mul_abs_cgf_taylor_le, Incognita.P001.mul_cgf_second_diff_le, Incognita.P001.integral_exp_sq_expFamily, Incognita.P001.transfer_bounds_of_gap, Incognita.P001.transfer_value_bounds | not proved yet; in `Incognita/P001/TransferExpFamily.lean`, the steps that do not need Skorokhod's embedding. `transfer_expFamily_of_coupling` is the frozen statement under one more hypothesis, the coupling: for every integer $T\ge T_1$ and every learner, a limit policy $\tilde Q$ and, for $h\in S$, weights $N_k\ge0$ (the paper's $\E_0[L_hN_k(T)]$) with the regret formula `(eq:low-regret)` $R_T(\pi,\nu^{T,h})=\sum_k\Delta_kN_k$ (Step 3), $\lvert\sum_k(\max_ih_i-h_k)N_k/T-r(\tilde Q,h)\rvert\le\varepsilon_T$ (the bound $\lvert\mathcal E_h\rvert\le\varepsilon_T$ of Step 7, from Steps 5 and 6) and $r(\tilde Q,h)\le2H$. Proved: the Setting and the first claim (the instances are defined, $\eta_T\le\frac12$, $\lvert\delta_k\rvert\le\beta/2$: `transfer_expFamily_setting`); Step 4 (the gaps of $\nu^{T,h}$ are $\psi'(\theta_\star)-\psi'(\theta_k)$, `gap_expFamily_eq`, within $\eta_T$ of $\sigma(\max_ih_i-h_k)/\sqrt T$, `abs_deriv_cgf_sub_le`, by the mean value theorem and $\lvert\psi''-\sigma^2\rvert\le C_3\lvert\theta-\theta_0\rvert$ on $J$); the analytic bounds of Step 6 ($T\lvert q(\delta_k)\rvert\le C_3H^3/(6\sigma^3\sqrt T)$, `mul_abs_cgf_taylor_le`; $T[\psi(\theta_0+2\delta_k)-2\psi(\theta_0+\delta_k)+\psi(\theta_0)]\le h_k^2(1+2\eta_T)$, `mul_cgf_second_diff_le`; the Laplace transform $\int(d\nu_{\theta_0+\delta}/d\nu_{\theta_0})^2d\nu_{\theta_0}=e^{\psi(\theta_0+2\delta)-2\psi(\theta_0+\delta)+\psi(\theta_0)}$, `integral_exp_sq_expFamily`), from Taylor's formula for a function analytic on $J$ (`Incognita.P001.exists_taylor_of_analyticOnNhd`); the end of Step 7 (`transfer_bounds_of_gap`) and (ii), (iii) (`transfer_value_bounds`). Steps 1–3, 5 and the probabilistic part of Step 6 (embedding, simulated policy, change of measure on the reward stack, allocations, likelihood ratios) remain: they are the coupling |
| thm:lowEF | lemma | Incognita.P001.integral_regret_eq_sum_gap_mul_lintegral, Incognita.P001.lintegral_rows_arrayMeasure_eq, Incognita.P001.integral_prod_rows_arrayMeasure, Incognita.P001.ae_rnDeriv_expFamily_eq, Incognita.P001.integral_sq_likelihood_arrayMeasure_le, Incognita.P001.lintegral_sq_sum_mul_sub_le, Incognita.P001.abs_toReal_lintegral_sub_le, Incognita.P001.sum_abs_staircase_one_sub_le, Incognita.P001.sum_abs_simAlloc_one_sub_le | not proved yet; the probabilistic steps of the coupling that do not need the law of the embedded stack. In `Incognita/P001/TransferRegret.lean`, Step 3 in LML's array model: $R_T(\pi,\nu')=\sum_k\Delta_k\,\E_\nu[L\,N_k(T)]$ with $L=\prod_k\prod_{j<T}(d\nu'_k/d\nu_k)(Z_{j,k})$ for any reference instance $\nu$ with $\nu'_k\ll\nu_k$ (`integral_regret_eq_sum_gap_mul_lintegral`: the pull counts before round $T$ read only the seeds and the first $T$ rows, `pullCount_eq_extendRows`, whose law under $\nu'$ has the density $L$, `lintegral_rows_arrayMeasure_eq`, from `TransferBandits.pi_pi_eq_withDensity`), which gives the weights $N_k\ge0$ of `transfer_expFamily_of_coupling`. In `Incognita/P001/TransferLikelihood.lean`: $L_h$ in explicit form ($d\nu_\theta/d\nu_{\theta_0}(x)=e^{(\theta-\theta_0)x-(\psi(\theta)-\psi(\theta_0))}$ $\nu_{\theta_0}$-a.e., `ae_rnDeriv_expFamily_eq`); Step 6, $\E_0L_h^2\le e^{2KH^2}$ (`integral_sq_likelihood_arrayMeasure_le`, the rows being independent, `integral_prod_rows_arrayMeasure`) and $\lVert\log L_h-\log M_h\rVert_{L^2}\le\lambda_T$ from the bounds on its $K$ terms (`lintegral_sq_sum_mul_sub_le`, Minkowski); Step 7, $\lvert\E_0[L_h\varphi]-\E_0[M_h\psi]\rvert\le2H(2\sqrt C\lambda)+2H\sqrt{C'}d$ from these bounds (`abs_toReal_lintegral_sub_le`; $C=e^{2KH^2}$, $C'=e^{KH^2}$, $d=2K\sqrt{\bar v/T}$ give $\varepsilon_T$). In `Incognita/P001/TransferAlloc.lean`, Step 5, first claim of `(eq:low-alloc)`: $\lVert\Gamma(A,\ell)(1)-x\rVert_1\le2\lVert\sigma^{(T)}-x\rVert_1$ when $\sum_kx_k=1$ (`sum_abs_staircase_one_sub_le`), and for the simulated allocation, on the event that the marks are finite, $\lVert\tau(1)-N(T)/T\rVert_1\le2\sum_k\max_{n\le T}\lvert\varrho^k_n-n/T\rvert$ (`sum_abs_simAlloc_one_sub_le`, with $\sigma^{(T)}_k=\varrho^k_{N_k(T)}$ by telescoping). What remains of the coupling: Steps 1–2, the strong model with the marks of `lem:skor` for each arm and the law `(eq:low-law)` of the seeds and of the embedded stack (the arms independent, each stack i.i.d. $\nu_{\theta_0}$), which transfers the array-model quantities above to the Brownian space; the $L^2$ bounds of Steps 5 and 6 from `lem:timechange` (`timechange_errors`) at the marks; and the assembly |
| thm:lowEF | lemma | Incognita.P001.exists_embedded_stack, Incognita.P001.exists_canonical_marks, Incognita.P001.canonical_setting, Incognita.P001.exists_split_law, Incognita.P001.isStoppingTime_armMark, Incognita.P001.lintegral_stack_eq_arrayMeasure, Incognita.P001.integral_regret_eq_sum_gap_mul_lintegral_stack | not proved yet; Steps 1, 3, 5 and 6 of the coupling on a strong model, in `Incognita/P001/TransferStack.lean`. Step 1 (`exists_embedded_stack`): Skorokhod's embedding `lem:skor` (`skorokhod_embedding`) is done once on the canonical space $C([0,\infty))\times\R^{\Nat}$ with $\mathbb W\otimes\mathrm{Unif}^{\otimes\Nat}$ (`exists_canonical_marks`, with the bounds of `lem:timechange`, `timechange_errors`), and read on each arm through $e_k=(B_k,V^k)$, $B_k(u)=\sqrt T\,Y_k(u/T)$, $V^k$ uniforms drawn from $U$ (`exists_split_law`: the seeds and the $e_k$ have the law $\mathrm{Unif}^{\otimes\Nat}\otimes\bigotimes_k(\mathbb W\otimes\mathrm{Unif}^{\otimes\Nat})$, Tau Ceti's `map_scale_wienerMeasure` and Mathlib's `measurePreserving_arrowProdEquivProdArrow`); the marks $\varrho^k_j=\rho_j(e_k)/T$ are $\mathcal G^k$-stopping times (`isStoppingTime_armMark`), and the seeds and the first $T$ rows of `simReward` (reward map $z(y,u)=z_0(y)$) have the law `(eq:low-law)` $\mathrm{Unif}^{\otimes\Nat}\otimes\bigotimes_k((z_0)_*\bar\nu)^{\otimes T}$; Steps 5 and 6 at the marks: $\E[(\max_{n\le T}\lvert\varrho^k_n-n/T\rvert)^2]\le4\bar v/T$ and $\E[(Y_k(\varrho^k_T)-Y_k(1))^2]\le\sqrt{\bar v/T}$, in the forms that `lintegral_sq_sum_mul_sub_le` and `abs_toReal_lintegral_sub_le` take. Step 3 on the stack: expectations of functions of the seeds and of the first $T$ rows are those of the array model (`lintegral_stack_eq_arrayMeasure`), hence $R_T(\pi,\nu')=\sum_k\Delta_k\E_P[L\,N_k(T)]$ (`integral_regret_eq_sum_gap_mul_lintegral_stack`). What remains of the coupling: the assembly (Step 7 on the strong model, with $z_0(y)=\mu_0+\sigma y$, $\bar\nu$ the law of $(X-\mu_0)/\sigma$, $(z_0)_*\bar\nu=\nu_{\theta_0}$, $\tilde Q$ the `simLaw` of these marks, `simulated_isLimitPolicy`, $\E_P M_h^2\le e^{KH^2}$) |
| thm:lowEF | proved | Incognita.P001.transfer_expFamily | in `Incognita/P001/TransferCoupling.lean`: `transfer_expFamily_of_coupling` with the coupling built on a strong model (`exists_isStrongModel`). Step 1: the standardized law $\bar\nu$ has mean $0$, variance $1$, a finite fourth moment, and $(z_0)_*\bar\nu=\nu_{\theta_0}$ for $z_0(y)=\mu_0+\sigma y$ (`Incognita.P001.expFamily_standardized`, from LMLExplore's `integral_expFamily`, `variance_expFamily`, `memLp_expFamily`), then `exists_embedded_stack`; `(eq:low-sum)` is `Incognita.P001.sum_simReward_eq` (with $Y_k(0)=0$ a.s.). Step 3: on the stack, $L_h$ is $\exp(\sum_k\sum_{j<T}(\delta_kZ_{j,k}-(\psi(\theta_0+\delta_k)-\psi(\theta_0))))$ almost surely (`Incognita.P001.ae_prod_rnDeriv_stack_eq`, through `Incognita.P001.ae_forall_stack`), and the weights are $N_k=\E_P[L_hN_k(T)]$ (`integral_regret_eq_sum_gap_mul_lintegral_stack`; `Incognita.P001.sum_toReal_lintegral_div_eq` for $\sum_k(\max_ih_i-h_k)N_k/T=\E_P[L_h\varphi_h(N(T)/T)]$). Step 5 on $\varphi_h$: `Incognita.P001.abs_sum_pullCount_sub_loss_le` (from `sum_abs_simAlloc_one_sub_le` and $\lvert\sum_kc_k(x_k-y_k)\rvert\le H\lVert x-y\rVert_1$ for $0\le c_k\le2H$, $\sum x=\sum y$, `Incognita.P001.abs_sum_mul_sub_sum_mul_le`). Step 6: $\log L_h-\log M_h=\sum_k[h_k(Y_k(\varrho^k_T)-Y_k(1))-Tq(\delta_k)]$ (`Incognita.P001.sum_log_likelihood_sub_eq`), $\E_PL_h^2\le e^{2KH^2}$ on the stack (`Incognita.P001.lintegral_sq_exp_stack_le`), $\E_PM_h^2=e^{\lvert h\rvert^2}$ (`Incognita.P001.lintegral_sq_exp_gaussian_eq`, Cameron–Martin). Step 7 on the strong model: `Incognita.P001.abs_sum_lintegral_sub_risk_le` (`abs_toReal_lintegral_sub_le` with these bounds and the risk formula of `simulated_isLimitPolicy`); the simulated run is measurable as the almost sure limit of runs of discrete policies (`exists_discrete_tendsto_simRun`); $r(\tilde Q,h)\le2H$ from `risk_le_spread`. The instance `[SigmaFinite ρ]` is not used |
| prop:lowtilt | frozen | Incognita.Statements.P001.transfer_perturbation | the transfer bound, the claim that $(1+tg)\nu_0$ is a probability for $|t|\le1/G$, and $c_g\le(\int(x-\mu_0)^2d\nu_0)^{1/2}$ |
| prop:lowtilt | lemma | Incognita.P001.isProbabilityMeasure_withDensity_one_add, Incognita.P001.ofReal_div_sqrt_le, Incognita.P001.gap_perturbation, Incognita.P001.prod_integral_one_add_sq_pow_le, Incognita.P001.sum_abs_log_one_add_sub_le, Incognita.P001.integral_sq_mean_sub_one_le, Incognita.P001.lintegral_abs_exp_sub_exp_le | not proved yet; in `Incognita/P001/TransferPerturbation.lean`, the steps that do not need the embedding of `thm:lowEF`: the first claim ($(1+tg)\nu_0$ is a probability for $\lvert t\rvert\le1/G$) and the last one ($c_g\le(\int(x-\mu_0)^2d\nu_0)^{1/2}$, Cauchy–Schwarz in $[0,\infty]$); the Setting ($\lvert\delta_kg\rvert\le\frac12$ for $T\ge4H^2\bar G^2$, `Incognita.P001.abs_div_sqrt_mul_le_half`); Step 4 (the gaps $c_g(\max_jh_j-h_k)/\sqrt T$, from the mean $\mu_0+t\dot m$, `Incognita.P001.integral_id_withDensity_one_add`); Step 6 ($\E_0L_h^2\le e^{KH^2}$; the three bullets but the first, which is `lem:timechange`(ii); $\E\lvert e^a-e^b\rvert\le2\sqrt C\,\lVert a-b\rVert_{L^2}$ from Tau Ceti's `Real.abs_exp_sub_exp_le`). Steps 1–3 and 7 (embedding, regret under the law without drift, conclusion) remain; they need the objects of the proof of `thm:lowEF` (`transfer_expFamily`, open) |
| prop:lowtilt | proved | Incognita.P001.transfer_perturbation | in `Incognita/P001/TransferPerturbationStack.lean` and `Incognita/P001/TransferPerturbationCoupling.lean`: the first and last claims are `isProbabilityMeasure_withDensity_one_add` and `ofReal_div_sqrt_le`. For the transfer bound, on a strong model (`exists_isStrongModel`), Step 1 embeds the standardized score $\bar g=g/\sqrt I$ by `exists_embedded_stack` on a split uniform (`Incognita.P001.exists_isStrongModel_split`) and draws each reward conditionally given its score using Tau Ceti's `exists_measurable_map_map_prod_volume_eq_map_prodMk` (`Incognita.P001.measurePreserving_stack_code`, `Incognita.P001.exists_embedded_stack_score`), preserving the $\mathcal G^k$-stopping times (`Incognita.P001.armFiltration_comp_le`, `Incognita.P001.armFiltration_le_comap`); Step 2 gives $\tilde Q=\mathrm{simLaw}\dots$ (`simulated_isLimitPolicy`); Step 3 (`integral_regret_eq_sum_gap_mul_lintegral_stack`, with $d\nu^g_t/d\nu_0=1+tg$ a.s. via Mathlib's `Measure.rnDeriv_withDensity`) and Step 4 (`gap_perturbation`) write $R_T/(c_g\sqrt T)=\sum_k(\max_ih_i-h_k)\E_P[L_hN_k(T)]/T$; Step 6 bounds $\E_P[L_h^2]\le e^{KH^2}$ (`Incognita.P001.lintegral_sq_prod_stack_le`) and $\lVert\log L_h-\log M_h\rVert_{L^2}\le\lambda'_T$ (`Incognita.P001.sum_log_one_add_sub_eq`, `Incognita.P001.lintegral_sq_sum_add_add_le`, `Incognita.P001.integral_sq_mean_sub_one_le_pi`, `Incognita.P001.lintegral_sq_mean_stack_le`, `sum_abs_log_one_add_sub_le`); Step 7 (`Incognita.P001.abs_sum_lintegral_sub_risk_le_of`, with $r(\tilde Q,h)\le2H$ from `risk_le_spread`) concludes |
| cor:g-cont | frozen | Incognita.Statements.P001.batched_continuous_values | $V^\flat(H)=V_K(H)=$ the infimum over the batched policies with continuous rules, and the same for $B_K(\Pi)$ |
| cor:g-cont | proved | Incognita.P001.batched_continuous_values | in `Incognita/P001/FourBatched.lean`, as in the paper: $V^\flat(H)=V_K(H)$ is `Incognita.P001.batchedValueOn_eq_valueOn` (`four_batched`); the infima over the batched policies with continuous rules are at least $V_K(H)$ and $B_K(\Pi)$ (`Incognita.P001.valueOn_le_iInf_iSup_risk`, `Incognita.P001.bayesValue_le_iInf_lintegral_risk`, for any class of discrete policies) and at most (`Incognita.P001.iInf_iSup_risk_le_valueOn`, `Incognita.P001.iInf_lintegral_risk_le_bayesValue`: minimizers by `values_attained`, approximated by `batched_dense`, continuity by `supRisk_semicontinuous` and `bayesRisk_semicontinuous`) |
| prop:K2-relax | frozen | Incognita.Statements.P001.twoArm_relaxation | the bound for every batched policy, on $B^\flat(\Pi_{\lambda,d})$ and on $V_2$; $L_\varepsilon(d,\lambda)$ is `TwoArm.revealValue` |
| prop:K2-Lexact | frozen | Incognita.Statements.P001.twoArm_minorant_exact | the former `prop:K2-Lnum`(i), a proposition of its own since the version of 2026-12-04 (erratum E1) |
| prop:K2-Lexact | proved | Incognita.P001.twoArm_minorant_exact | in `Incognita/P001/TwoArmCertificate.lean`, as in the paper: the vectors of the scheme with margin $\delta\ge0$ are at most the images of the next ones by the step map, so `Incognita.P001.twoArm_certificate` applies |
| prop:K2-Lnum, prop:K2-Unum | remark | | not results since the version of 2026-12-04 (erratum E1): numerical evidence under the two halves of (H$_{\mathrm{fp}}$); nothing to freeze (Open problems) |
| lem:g-UA | frozen | Incognita.Statements.P001.usual_augmentation | usual augmentation via Mathlib's `Filtration.rightCont`, `NullMeasurableSpace`, `Measure.completion` and Tau Ceti's `Filtration.nullAugment` |
| lem:g-UA | proved | Incognita.P001.usual_augmentation | in `Incognita/P001/UsualAugmentation.lean`, from Tau Ceti: `Martingale.rightCont` (Lévy's downward theorem, continuous paths) and `Martingale.nullAugment` for the direct implication; `StronglyAdapted.martingale_nullAugment_iff` and the tower property `𝓕_t ≤ 𝓕_{t+}` (`Incognita.P001.martingale_of_rightCont`) for the converse, instead of the paper's argument. The integrability of $M$ and $K\ge2$ are not used |
| lem:g-V | frozen | Incognita.Statements.P001.vitali_weak | |
| lem:g-V | proved | Incognita.P001.vitali_weak | in `Incognita/P001/VitaliWeak.lean`; not by Skorokhod's representation (not in Mathlib) but by the products $\delta_{\theta_n}\otimes Q_n\to\delta_\theta\otimes Q$ on $S\times\Omega$, $S=\{\theta\}\cup\{\theta_n\}$ compact, and two general lemmas: `Incognita.ProbabilityMeasure.lintegral_sq_le_of_tendsto` (portmanteau, Fatou's step) and `Incognita.ProbabilityMeasure.tendsto_integral_of_lintegral_sq_bdd` (truncation at level $M$, error at most $\sup_n\E[F^2]/M$: Vitali's step) |
| lem:g-like | frozen | Incognita.Statements.P001.likelihood_martingale | (a) |
| lem:g-like | proved | Incognita.P001.likelihood_martingale | (a), in `Incognita/P001/Likelihood.lean`: instead of Itô's formula and Novikov's criterion (not in Mathlib), proved directly from the defining martingales of `IsLimitPolicy` via continuous-time optional sampling on $[0,1]$ (`Incognita.P001.integrable_and_setIntegral_stoppedValue_eq`, `Incognita.P001.integral_stoppedValue_sub_mul_eq_zero`), iterated $\delta$-hitting times (`Incognita.P001.exists_hittingTime_seq`) and pointwise Taylor bounds (`Incognita.P001.lintegral_exp_increment_eq_measure`) |
| lem:g-like | frozen | Incognita.Statements.P001.likelihood_moment | (b) |
| lem:g-like | proved | Incognita.P001.likelihood_moment | (b), in `Incognita/P001/Likelihood.lean`: follows the paper's proof from `Incognita.P001.likelihood_martingale` applied to $ph$ |
| lem:g-like | frozen | Incognita.Statements.P001.likelihood_girsanov | (c) |
| lem:g-like | proved | Incognita.P001.likelihood_girsanov | (c), in `Incognita/P001/Girsanov.lean`: instead of Girsanov's theorem (not in Mathlib), the derivatives in $\varepsilon$ at $0$ of the martingale identities of $L^{h+\varepsilon e_k}$ (`likelihood_martingale`) give $\int_A Y_k(t)L^h_t\,dQ=\int_A Y_k(s)L^h_s\,dQ$ (`Incognita.P001.setIntegral_lin_mul_likelihood_eq`), and those of this identity for $h+\varepsilon e_j$ give the same for $Y_kY_j-\mathbf 1\{k=j\}\tau_k$ (`Incognita.P001.setIntegral_quad_mul_likelihood_eq`), $Y=X-h\tau$; the derivatives pass under the integral, dominated by $\exp(\langle h,X_t\rangle+2|X_k(t)|+2|X_j(t)|)$ (`Incognita.P001.integrable_exp_bound`, from $\E_Q e^{\langle v,X_t\rangle}\le e^{|v|^2/2}$); then $\ell_h\cdot Q=L^h_t\cdot Q$ on $\mathcal F_t$ (`Incognita.P001.trim_withDensity_likelihood`) turns them into martingales under $\ell_h\cdot Q$ (`Incognita.P001.martingale_withDensity_likelihood`) |
| lem:g-compact | frozen | Incognita.Statements.P001.isLimitPolicy_iff | (i) |
| lem:g-compact | proved | Incognita.P001.isLimitPolicy_iff | (i), in `Incognita/P001/IsLimitPolicyIff.lean`: since `IsLimitPolicy` writes the brackets by martingales (Modelling decisions), (i) is the characterization of an adapted martingale by its integrals against bounded measurable variables, `Incognita.P001.martingale_iff_forall_integral` (from `Incognita.Martingale.integral_sub_mul_eq_zero` and `Incognita.StochasticBandits.LimitGame.martingale_map` with the identity map) |
| lem:g-compact | frozen | Incognita.Statements.P001.limitPolicy_fourth_moment | (ii) |
| lem:g-compact | proved | Incognita.P001.limitPolicy_fourth_moment | (ii), in `Incognita/P001/Likelihood.lean`: instead of Burkholder–Davis–Gundy (not in Mathlib), proved with $C_4=48e^{1/2}$ from `Incognita.P001.lintegral_exp_increment_eq_measure` with $h=\pm(t-u)^{-1/2}e_k$ and $x^4/24\le e^{|x|}\le e^x+e^{-x}$ |
| lem:g-compact | frozen | Incognita.Statements.P001.limitPolicies_convex_compact | (iii) |
| lem:g-compact | proved | Incognita.P001.limitPolicies_convex_compact | (iii), in `Incognita/P001/LimitPoliciesClosed.lean` and `Incognita/P001/LimitPoliciesCompact.lean`. Step 3 (convexity) by `act_mixture` with the law $\lambda\delta_1+(1-\lambda)\delta_0$ on `Bool` (`Incognita.P001.isLimitPolicy_convexComb`). Step 5 (closedness, `Incognita.P001.isClosed_setOf_isLimitPolicy`) as in the paper with `vitali_weak` and the moments of `limitPolicy_fourth_moment` (`Incognita.P001.martingale_of_tendsto`, `Incognita.P001.isLimitPolicy_of_tendsto`), but instead of the monotone class theorem: the identity $\E_Q[(M_t-M_u)\zeta(\omega(\cdot\wedge u))]=0$ for all bounded continuous $\zeta$ makes the images of $(M_t-M_u)^\pm\cdot Q$ by $\omega\mapsto\omega(\cdot\wedge u)$ equal (Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`), and every set of $\mathcal F_u$ is a preimage by that map (`Incognita.P001.exists_preimage_stop`). Step 4 (tightness, `Incognita.P001.exists_isCompact_measure_compl_le`) not by Kolmogorov–Chentsov but by an exponential maximal inequality: $\exp(\theta(X_k(s_i)-X_k(s_0))-\theta^2(\tau_k(s_i)-\tau_k(s_0))/2)$ is a nonnegative martingale along nondecreasing times, so Ville's inequality (LMLExplore's `MeasureTheory.Supermartingale.measure_exists_le_le`) gives $Q(\exists i,\ c\le\theta(X_k(s_i)-X_k(s_0)))\le e^{-c+\theta^2(b-s_0)/2}$ (`Incognita.P001.measure_exists_le_mul_coord_sub_le`), then $Q(\sup_{[a,b]}\lvert X_k-X_k(a)\rvert>\eta)\le2e^{-\eta^2/(2(b-a))}$ along dyadic grids (`Incognita.P001.measure_exists_lt_abs_coord_sub_le`); the compact set is a product of two Arzelà–Ascoli sets (`Incognita.P001.isCompact_of_modulus`) defined by windows $[j/N_m,(j+2)/N_m]$ (`Incognita.P001.abs_sub_le_of_windows`). Then Prokhorov's theorem (Mathlib's `isCompact_closure_of_isTightMeasureSet`) |
| lem:g-cont | frozen | Incognita.Statements.P001.risk_continuous_affine | bound, continuity, affinity |
| lem:g-cont | proved | Incognita.P001.risk_continuous_affine | in `Incognita/P001/RiskContinuous.lean`, as in the paper: on the allocations $0\le\sum_k(\max h-h_k)\tau_k(1)\le\max h-\min h$ (`Incognita.P001.loss_nonneg`, `Incognita.P001.loss_le`) and $\E_Q[\ell_h]=1$ give the bound (`Incognita.P001.risk_le_spread`, with `Incognita.P001.risk_eq_ofReal_integral`: the risk is the real integral); continuity along sequences by `vitali_weak` with $\Theta=\R^K$ and the second moments $(\max h-\min h)^2e^{\lvert h\rvert^2}$ (`Incognita.P001.lintegral_sq_likelihood_mul_loss_le`, `Incognita.P001.tendsto_risk`), then on $\mathcal W\times\R^K$ since $\mathcal P(\Omega)$ is metrizable (`Incognita.P001.continuousOn_risk`); affinity for any measures (`Incognita.P001.risk_add_smul`) |
| lem:g-min | frozen | Incognita.Statements.P001.supRisk_semicontinuous | (i) |
| lem:g-min | proved | Incognita.P001.supRisk_semicontinuous | (i), in `Incognita/P001/RiskSemicontinuous.lean`: a supremum of the continuous maps $Q\mapsto r(Q,h)$ (`Incognita.P001.continuousOn_risk_left`); for a compact $H$, the uniform convergence from the joint continuity by Mathlib's `IsCompact.mem_uniformity_of_prod` instead of the paper's argument by contradiction, the continuity of the supremum by Mathlib's `IsCompact.continuous_sSup`, finiteness from $r(Q,h)\le\max h-\min h$. The hypothesis $H\ne\emptyset$ is not used |
| lem:g-min | frozen | Incognita.Statements.P001.bayesRisk_semicontinuous | (ii) |
| lem:g-min | proved | Incognita.P001.bayesRisk_semicontinuous | (ii), in `Incognita/P001/RiskSemicontinuous.lean`: affinity from that of the risk ($h\mapsto r(Q,h)$ is measurable, `Incognita.P001.measurable_risk`); lower semicontinuity as the supremum over $M\in\mathbb N$ of the continuous maps $Q\mapsto\int\min(r(Q,h),M)\,\Pi(dh)$ (`Incognita.P001.lintegral_risk_eq_iSup`) instead of Fatou's lemma; continuity by dominated convergence with the bound $\max h-\min h$, as in the paper (both by `Incognita.P001.continuousOn_lintegral_comp_risk`) |
| lem:g-min | frozen | Incognita.Statements.P001.values_attained | (iii) |
| lem:g-min | proved | Incognita.P001.values_attained | (iii), in `Incognita/P001/ValuesAttained.lean`: $\mathcal W$ is nonempty (`Incognita.P001.exists_isLimitPolicy`: the policy that observes on one arm the Brownian motion $\omega\mapsto\omega(t)-\omega(0)$ of TauCeti's Wiener measure, `LimitGame.isLimitPolicy_singleArmPolicy`); then, as in the paper, a lower semicontinuous function on the compact $\mathcal W$ attains its infimum: `Incognita.P001.exists_supRisk_eq_valueOn` for $V_K(H)$ and $V_K$, `Incognita.P001.exists_bayesRisk_eq_bayesValue` for $B_K(\Pi)$ |
| lem:g-disc | frozen | Incognita.Statements.P001.discrete_cell_law | (a) |
| lem:g-disc | proved | Incognita.P001.discrete_cell_law | (a), in `Incognita/P001/DiscreteCellLaw.lean`, as in the paper's Step 1. At a fixed time $a\in\mathbb R_{\ge0}^K$, the arms with drifts $h$ restarted at $a_k$ are independent of the arms stopped at $a_k$ (`Incognita.P001.indepFun_stop_restart`: the paths form a Gaussian process, `Incognita.P001.isGaussianProcess_paths`, and the two families are uncorrelated) and have the law of the arms (`Incognita.P001.map_restart_drift`, Mathlib's `IsPreBrownianReal.shift`); by induction on $i$, the time $b_i$ of the cell $i$ is a Borel function of $(U,X\vert_{[0,t_i]})$, so the freezing lemma `ProbabilityTheory.indepFun_freeze` gives the claim at $\tau(t_{i+1})=\tau(t_i)+b_i$ (`Incognita.P001.indepFun_restart_alloc`); the cell path is $c_{ik}(s)=Y^{(i)}_k(sb_{ik})$ (`Incognita.P001.cellPath_obs_eq`), of law $\gamma_h(b_i,\cdot)$ by Brownian scaling (`Incognita.P001.map_scaledPath_drift`, Tau Ceti's `map_scale_wienerMeasure`), and the conditional law is the identity of the statement by `ProbabilityTheory.integral_comp_of_indepFun`. The hypothesis `[Nontrivial α]` is not used |
| lem:g-disc | frozen | Incognita.Statements.P001.discrete_isLimitPolicy | (b) |
| lem:g-disc | proved | Incognita.P001.discrete_isLimitPolicy | (b), in `Incognita/P001/DiscreteIsLimitPolicy.lean`, as in the paper's Step 2: `π.alloc` always belongs to `allocations α` (`Incognita.P001.alloc_mem_allocations`), and `X(0) = 0` a.s.; inside each cell $t_i\le u\le t\le t_{i+1}$, freezing the restarted arms $Y^{(i)}$ at $(u-t_i)p_i$ (`Incognita.P001.cell_freeze`, using `indepFun_restart_alloc` and `ProbabilityTheory.indepFun_freeze`) makes the increment $X_k(t)-X_k(u)=R_u(k)((t-u)p_{ik})$ independent of the past summary $V_u$ through which $(X(r),\tau(r))$ ($r\le u$) factors measurably (`Incognita.P001.exists_measurable_allocFrom`), giving $X_k(t)\in L^2$ (`Incognita.P001.memLp_obs_sub_cell`, `Incognita.P001.memLp_obs`) and the set-integral martingale identities inside each cell (`Incognita.P001.setIntegral_cell_eq_zero`, `Incognita.P001.setIntegral_cell_quad`), chained across cells (`Incognita.P001.setIntegral_chain_cells`) and assembled via `LimitGame.martingale_map`. The hypothesis `[Nontrivial α]` is not used |
| lem:g-disc | frozen | Incognita.Statements.P001.discrete_likelihood | (c) |
| lem:g-disc | proved | Incognita.P001.discrete_likelihood | (c), in `Incognita/P001/DiscreteLikelihood.lean`, as in the paper's Step 3: Cameron–Martin for $\alpha$ independent Brownian motions stopped at $o$ (`Incognita.P001.map_add_mul_min_Y`, from `TauCeti.map_add_mul_min_wienerMeasure` and `TauCeti.pi_withDensity`), induction on $n\le m$ using `indepFun_restart_alloc` under $\mathbb P_h$ and $\mathbb P_0$ (`Incognita.P001.integral_obsFrom_drift`, using `Incognita.P001.exists_measurable_allocFrom` and `Incognita.P001.lintegral_exp_cell_eq_one` for Fubini integrability); at $n=m$, testing indicators via `Incognita.P001.exists_measurable_alloc` yields the image law $\ell_h\cdot Q^\pi$ and $r(\pi,h)=r(Q^\pi,h)$. The hypothesis `[Nontrivial α]` is not used |
| lem:g-real | frozen | Incognita.Statements.P001.realize_discrete | |
| lem:g-real | lemma | Incognita.P001.map_restrict_cellIncrement, Incognita.P001.map_cellPath_eq_compProd, Incognita.P001.measure_inter_iInter_increments, Incognita.P001.map_restrict_increments, Incognita.P001.measure_ext_of_forall_grid_unitInterval | Step 1 (the cell kernel), in `Incognita/P001/RealizeCell.lean`: for a `𝒢`-Brownian motion `B` on `[0,1]` (adapted, continuous, the increment after `s` independent of `𝒢_s` with law $\mathcal N(0,(t-s)I_K)$), the path $W(s)=B(a+s\Delta)-B(a)$ has on every $A\in\mathcal G_a$ the law $\P'(A)$ times the law of $s\mapsto Y(\Delta s)$ on a strong model (`map_restrict_cellIncrement`), instead of the paper's "$B(t_i+\cdot)-B(t_i)$ is a Brownian motion independent of $\mathcal G_{t_i}$": the increments on a grid satisfy the same product formula on both sides (`measure_inter_iInter_increments`, `map_restrict_increments`; on the side of $Y$, Tau Ceti's `IsPreBrownianVector.indepFun_sub_past` and `hasLaw_sub_pi`), and a finite law on $C([0,1],\R^K)$ is determined by its grids (`measure_ext_of_forall_grid_unitInterval`, from Tau Ceti's `continuousMap_measure_ext_of_forall_finset_map_restrict_eq`); Brownian scaling is `map_scaledPath_drift`. Hence, for $\mathcal G_a$-measurable $Z$, $\mathrm{law}(Z,\sqrt{q(Z)}\odot W)=\mathrm{law}(Z)\otimes_m\gamma_0(\Delta q(\cdot),\cdot)$ (`map_cellPath_eq_compProd`) |
| lem:g-real | proved | Incognita.P001.realize_discrete | in `Incognita/P001/RealizeDiscrete.lean`, Steps 2 and 3 as in the paper, with the history $H_i=(X\vert_{[0,t_i]},\tau\vert_{[0,t_i]})$ (equivalent to the paper's $(X\vert_{[0,t_i]},p_0,\dots,p_{i-1})$); the decision kernel $\kappa_i$ is Mathlib's `condDistrib` of $p_i$ given $H_i$, sampled by `Kernel.exists_measurable_map_eq_unitInterval` and projected on the simplex outside it (a null set); the uniforms of the cells come from `Measure.exists_measurable_map_eq`, one $[0,1]^\alpha$-uniform per cell as in `lem:g-bridge`; the rule of cell $i$ rebuilds the allocation of the policy from its observed path by a recursion on the earlier cells. Step 3 by induction on the cells, carrying the unused uniforms (`map_mask_succ`, `Incognita.P001.map_compProd_comap_fst`), with `lem:g-disc`(a) on the side of the policy (`map_cell_eq_compProd`) and Step 1 on the other side. The hypothesis `B(0) = 0` is not used |
| lem:g-time | frozen | Incognita.Statements.P001.clock_brownian | |
| lem:g-restart | frozen | Incognita.Statements.P001.restart_level | (a) |
| lem:g-restart | frozen | Incognita.Statements.P001.restart_scaling | (b) |
| lem:g-step | frozen | Incognita.Statements.P001.discrete_dense | the sequence and the closure |
| lem:g-time | lemma | Incognita.P001.lintegral_mul_exp_clock_increments, Incognita.P001.lintegral_mul_prod_exp_weight_eq, Incognita.P001.lintegral_sq_prod_exp_weight_le, Incognita.P001.tendsto_grid_exponent | Steps 2–4 (a node of `lem:g-step`, not frozen; Step 1 is the next row), in `Incognita/P001/ClockGrid.lean`, Steps 2–4 of the paper's proof, giving `(eq:g-laplace)` (`lintegral_mul_exp_clock_increments`): time $t\in\mathbb R$, a filtration $\mathcal H$, adapted $Z,C$ with continuous paths, slopes of the clocks in $[c_-,c_+]$ and the exponential identity on $[s,\infty)$, the latter in the set-integral form `∫⁻_A exp(…) dP = P(A)`, $A\in\mathcal H_u$, of `Incognita.P001.lintegral_exp_increment_eq_measure` instead of the martingale property; the times $v_{kj}$ with $C_k(v_{kj})=C_k(s)+r_j$ are given, so $\hat Y$ is not defined, and $G\le1$. Step 2 (`(eq:g-exact)`, `lintegral_mul_prod_exp_weight_eq`) for weights with finitely many values, by induction on the cells; Step 3 (`lintegral_sq_prod_exp_weight_le`, with `sum_sq_weight_mul_le`) as in the paper; Step 4: the grid sums telescope (`sum_ite_grid_eq`) and converge pathwise (`tendsto_grid_exponent`), with $L=r_J/c_-+1$, and Vitali's theorem is `MeasureTheory.tendsto_lintegral_of_lintegral_sq_le` (`Incognita/ForMathlib/MeasureTheory/Integral/LintegralSq.lean`). Step 1 (from `(eq:g-laplace)` to the law and the independence of $\hat Y^s$): next row |
| lem:g-time | lemma | Incognita.P001.restart_clock_brownian, Incognita.P001.lintegral_exp_normalizedIncrements_restart, Incognita.P001.map_normalizedIncrements_pi_wienerMeasure, Incognita.P001.measure_ext_of_forall_grid, Incognita.P001.grid_eq_sum_normalizedIncrements, Incognita.P001.exists_clock_level, TauCeti.Measure.ext_of_lintegral_exp_sum, TauCeti.integral_exp_mul_dotProduct_pi_gaussianReal | proved (a node of `lem:g-step`, not frozen), in `Incognita/P001/ClockRestart.lean`, Step 1 of the paper's proof from Steps 2–4 (previous row): `restart_clock_brownian` is the lemma at a time $s$, with the hypotheses of the previous row on $[s,\infty)$ and the restarted process $\hat Y^s$ given, measurable, by $\hat Y^s_k(C_k(t)-C_k(s))=Z_k(t)-Z_k(s)$ for $t\ge s$ (it is the only such process); conclusion: $\hat Y^s$ has the law $\mathbb W^{\otimes K}$ and is independent of $\mathcal H_s$ (the case $s=0$, with $Z(0)=C(0)=0$, is the last sentence). Proof: the levels of a grid are reached at times $v_{kj}$ (`exists_clock_level`, the intermediate value theorem); `(eq:g-laplace)` with $G=\mathbf 1_A$, $A\in\mathcal H_s$, is the Laplace transform of the normalized increments of $\hat Y^s$ on $A$ (`lintegral_exp_normalizedIncrements_restart`); the Laplace transform determines a finite measure on $\mathbb R^n$ (`TauCeti.Measure.ext_of_lintegral_exp_sum`, `Incognita/ForTauCeti/Probability/Moments/DeterminacyPi.lean`: Cramér–Wold on Tau Ceti's one-dimensional `TauCeti.Measure.ext_of_mgf`, instead of the paper's analytic continuation in each variable); the normalized increments under $\mathbb W^{\otimes K}$ have the same law (Tau Ceti's `hasLaw_normalizedBrownianIncrements`); a finite measure on $C([0,\infty),\mathbb R)^K$ is determined by its values on the grids starting at $0$ (`measure_ext_of_forall_grid`, from Tau Ceti's `continuousMap_measure_ext_of_forall_finset_map_restrict_eq`), and these values are partial sums of the increments (`grid_eq_sum_normalizedIncrements`). So the law of $\hat Y^s$ under $\P$ restricted to $A$ is $\P(A)\,\mathbb W^{\otimes K}$ |
| lem:g-time | proved | Incognita.P001.clock_brownian | in `Incognita/P001/ClockFrozen.lean`: `restart_clock_brownian` (previous row) with the filtration, $Z$ and $C$ read on $t\in\mathbb R$ through `Real.toNNReal`; the set-integral identity from the martingale by `Incognita.P001.setLIntegral_div_eq_measure_of_martingale` ($\int_A M_t/M_u\,d\P=\P(A)$ for a positive martingale, $A\in\mathcal H_u$: $M_t\cdot\P$ and $M_u\cdot\P$ agree on $\mathcal H_u$); the restarted process is $\hat Y^s_k(r)=Z_k(v_k(r))-Z_k(s)$ with $v_k(r)\ge s$ the time at which $C_k$ reaches $C_k(s)+r$, which is $1/c_-$-Lipschitz in $r$ (`Incognita.P001.abs_clock_level_sub_le`) and measurable in $\omega$ ($\{v_k(r)\le x\}=\{C_k(s)+r\le C_k(x)\}$ for $x\ge s$, `Incognita.P001.clock_level_le_iff`), so $\hat Y^s$ has continuous paths and is measurable; then `Incognita.P001.brownian_of_map_eq_pi` and `Incognita.P001.comap_coe_pathVector` as for `lem:g-restart`. The hypotheses $Z(0)=C(0)=0$ and $c_-\le c_+$ are not used |
| lem:g-restart | lemma | Incognita.P001.restart_at_level, Incognita.P001.scale_at_level, Incognita.P001.wiener_stop_restart, Incognita.P001.measurable_scalePaths | proved (a node of `lem:g-step`, not frozen), in `Incognita/P001/RestartLevel.lean`: $Y$ with $\P\circ Y^{-1}=\mathbb W^{\otimes K}$, independent of a $\sigma$-algebra $\mathcal G$; (a) `restart_at_level` for a $\mathcal G$-measurable level $b\in[0,\infty)^K$ (`restartPath`), (b) `scale_at_level` for a $\mathcal G$-measurable $c\in(0,\infty)^K$. The paper's freezing step `(eq:g-freeze)` is the freezing lemma `ProbabilityTheory.indepFun_freeze` (with $V$ the identity of $(\Omega,\mathcal G)$); at a fixed level, (a) is `Incognita.P001.fixedTime_markov` on the canonical strong model of $\mathbb W^{\otimes K}$ (`wiener_stop_restart`) and (b) is Tau Ceti's `TauCeti.map_scale_wienerMeasure` |
| lem:g-restart | proved | Incognita.P001.restart_level | (a), in `Incognita/P001/RestartFrozen.lean`: `restart_at_level` (previous row) on the vector of arm paths $\Omega\to C([0,\infty),\mathbb R)^K$, translated to and from the frozen description of a $K$-dimensional standard Brownian motion (every arm `IsPreBrownianReal`, independent arm paths in $\mathbb R^{[0,\infty)}$): the paths have the law $\mathbb W^{\otimes K}$ and conversely (`Incognita.P001.map_paths_eq_pi_wienerMeasure`, `Incognita.P001.brownian_of_map_eq_pi`, Tau Ceti's `TauCeti.hasLaw_wienerMeasure_iff`), and continuous paths generate the σ-algebra of their values (`Incognita.P001.comap_coe_path`, `Incognita.P001.comap_coe_pathVector`, from Mathlib's `ContinuousMap.measurable_iff_eval`) |
| lem:g-restart | proved | Incognita.P001.restart_scaling | (b), in `Incognita/P001/RestartFrozen.lean`: `scale_at_level` with the same translation as (a); $Y_k(c_kr)/\sqrt{c_k}=(\sqrt{c_k})^{-1}Y_k(c_kr)$ |
| lem:g-step | lemma | Incognita.P001.martingale_exp_enlarged, MeasureTheory.Martingale.mul_prod, MeasureTheory.Martingale.fintype_prod_pi, TauCeti.Probability.martingale_exp_sum_pi, Incognita.Martingale.comp_monotone | Step 1, the bullet "exponential martingales" and "the product is an $(\mathcal H_t)$-martingale" (a node of `lem:g-step`, not frozen), in `Incognita/P001/StepExponential.lean`: on the enlarged space $\Omega\times\Omega'^\alpha$ with $Q\otimes\mu^{\otimes\alpha}$ ($B$ a Brownian motion for a filtration of $(\Omega',\mu)$, $\beta_k(t)(\omega)=B_t(\omega'_k)$), $\exp(\sum_kh_kZ_k(t)-\frac12\sum_kh_k^2C_k(t))$ is a martingale for $\mathcal H_t=\mathcal F_{t\wedge1}\otimes\sigma(\prod_k\mathcal F'_t)$, the form of the hypothesis of `clock_brownian`. As in the paper, a product of the likelihood $\ell_h(t\wedge1)$ (`likelihood_martingale`, for the raw filtration, so the usual augmentation is not needed; read through $t\mapsto t\wedge1$ by `Incognita.Martingale.comp_monotone`) and of the exponential martingale of $\sqrt\delta\beta$ (`TauCeti.Probability.martingale_exp_sum_pi`, Tau Ceti's one-dimensional one on each factor); a product of martingales on the factors of a product space is a martingale for the joined filtration (`MeasureTheory.Martingale.mul_prod`, `MeasureTheory.Martingale.fintype_prod_pi`: the set integrals factorize on rectangles, then Dynkin's π-λ theorem). The rest of Step 1 is in the row of `discrete_dense` below |
| lem:g-step | lemma | Incognita.P001.copy_cell_props, Incognita.P001.succ_mul_delay_le_one, Incognita.P001.abs_clock_sub_le | Step 2 (i), (iii) on the copy cells and the bound `(eq:g-delay)` of Step 5 (nodes of `lem:g-step`, not frozen), in `Incognita/P001/StepCells.lean`, deterministic: for clocks $C_k$ with slopes at least $\delta$ and $\sum_kC_k(t)=(1+K\delta)t$ on $[0,1]$, the proportions $p_{jk}=(C_k((i+1)\delta')-C_k(i\delta'))/\delta$ of the copy cell $j=K+i<n$ satisfy $p_{jk}\ge\delta'$, $\sum_kp_{jk}=1$, $p_{jk}\le1$ and $C_k(S_j)\le q_{jk}$ (`copy_cell_props`; $q_{j+1}=q_j+\delta p_j$ is the definition of $p_j$); and a clock $u=\tau^n_k$ in $[0,\delta]$ during the lead and in $[q_{jk},q_{jk}+\delta]$ on the copy cell $j$ is within $4(K+1)/n$ of $C_k$ on $[0,1]$ (`abs_clock_sub_le`). Steps 3 and 4: the next two rows |
| lem:g-step | lemma | Incognita.P001.measurable_yhat_min_clock, Incognita.P001.restart_at_clock_level, Incognita.P001.restart_clock_at_level | Step 3, second claim (a node of `lem:g-step`, not frozen), in `Incognita/P001/StepRestart.lean`, as in the paper: in the setting of `lem:g-time`, for a time $S$ and an $\mathcal H_S$-measurable level $q\ge C(S)$, $\hat Y^{(q)}_k(r)=\hat Y_k(q_k+r)-\hat Y_k(q_k)$ is a $K$-dimensional standard Brownian motion independent of $\mathcal H_S\vee\sigma(\hat Y_k(r\wedge q_k):r\ge0,k)$ (`restart_clock_at_level`). Before $C_k(S)$, $\hat Y_k(\ell\wedge C_k(S))=Z_k(\sigma)$ with $C_k(\sigma)=\ell\wedge C_k(S)$, $\sigma\le S$ (intermediate value theorem), and $\{\sigma\le v\}=\{\ell\wedge C_k(S)\le C_k(v\wedge S)\}\in\mathcal H_S$ (`measurable_yhat_min_clock`, for any $\mathcal H_S$-measurable $\ell\ge0$); the cut of the stopped path at $C_k(S)$ and `restart_level` at the level $b=q-C(S)$ (`restart_at_clock_level`, from the conclusions of `clock_brownian` at $s=S$, used as hypotheses). The values of $\hat Y^{C(S)}$ are measurable as limits of $\hat Y_k((C_k(S)+r)\wedge C_k(S+N))$, eventually constant. The first claim of Step 3 and $\mathcal I_j\subset\mathcal I_{j+1}$: the row of `exists_discretePolicy_of_clocks` below |
| lem:g-step | lemma | Incognita.P001.exists_filtration_brownian_of_cells, Incognita.P001.exists_discretePolicy_of_cells, Incognita.P001.map_restrict_eq_smul_map_of_indep, Incognita.P001.map_restrict_add_eq_conv, Incognita.P001.pi_gaussianReal_conv_pi_gaussianReal, Incognita.P001.hasLaw_eval_pi_gaussianReal | Step 4 (a node of `lem:g-step`, not frozen), in `Incognita/P001/StepBrownian.lean` and `Incognita/P001/StepRealize.lean`: given increasing σ-algebras $\mathcal I_j$, Brownian motions $\hat Y^{(j)}$ independent of $\mathcal I_j$, $\mathcal I_j$-measurable $p_j$ with positive coordinates and paths with $X(t)=X(t_j)+\hat Y^{(j)}((t-t_j)p_j)$ on the cell $j$, $X$ on $[0,t_j]$ $\mathcal I_j$-measurable, the law of $(X,\tau)$ is that of a discrete policy on the grid (`exists_discretePolicy_of_cells`). As in the paper, $B(t)-B(t_j)=(X(t)-X(t_j))/\sqrt{p_j}$ (in closed form, a sum over the cells), `restart_scaling` on each cell, then `realize_discrete`. That $B$ is a Brownian motion for a filtration (`exists_filtration_brownian_of_cells`, with $\tilde{\mathcal G}_s=\bigvee_{t_j\le s}\mathcal I_j\vee\sigma(B(r):r\le s)$ instead of the paper's $\mathcal I_j\vee\sigma(X^n(r):j\delta\le r\le s)$): inside a cell by `restart_level` at a constant level; across a grid point, the law of $B(t)-B(s)$ on an event of $\tilde{\mathcal G}_s$ is a convolution of products of Gaussian laws (`map_restrict_add_eq_conv`, `pi_gaussianReal_conv_pi_gaussianReal`), instead of the paper's tower property for the characteristic function |
| lem:g-step | lemma | Incognita.P001.tendstoInMeasure_of_clock_delay, Incognita.P001.tendsto_integral_map_of_clock_delay, Incognita.P001.tendsto_measure_modulus_ge, Incognita.P001.isClosed_modulus_ge, Incognita.P001.eventually_notMem_modulus_ge, Incognita.P001.setOf_isLimitPolicy_eq_closure | Step 5 after `(eq:g-delay)`, and the last sentence of the proof (nodes of `lem:g-step` and of `lem:g-dense`, not frozen), in `Incognita/P001/StepConvergence.lean`: from bounds $|X^n_k(t)-X_k(t)|\le|\hat Y^n_k(r)-\hat Y^n_k(r')|+\varepsilon_nB$ ($r,r'\in[0,2]$, $|r-r'|\le\rho_n$) and $|\tau^n_k(t)-\tau_k(t)|\le\rho_n$, with $\hat Y^n$ of a fixed law and $\rho_n,\varepsilon_n\to0$, $(X^n,\tau^n)\to(X,\tau)$ in probability in $\Omega$ (`tendstoInMeasure_of_clock_delay`; the modulus of continuity on $[0,2]$ at the scale $\rho_n$ tends to $0$ in measure, `tendsto_measure_modulus_ge`), hence the laws converge weakly (`tendsto_integral_map_of_clock_delay`, Mathlib's `TendstoInMeasure.tendstoInDistribution`). The closure claim from the sequences, for any class of discrete policies (`setOf_isLimitPolicy_eq_closure`, with `discrete_isLimitPolicy` and `isClosed_setOf_isLimitPolicy`): it gives the second claim of `discrete_dense` and of `batched_dense` from their first |
| lem:g-step | lemma | Incognita.P001.cell_props, Incognita.P001.allocFrom_time_eq_of_uniform, Incognita.P001.allocFrom_mono, Incognita.P001.allocFrom_eq_of_mem_cell, Incognita.P001.allocFrom_clock_delay | Step 2 (i), (iii) on all the cells and `(eq:g-delay)` for them (nodes of `lem:g-step`, not frozen), in `Incognita/P001/StepCopy.lean`, deterministic, for one path $c$ of the clocks: the levels $q_j=(j\delta/K)_k$ ($j<K$), $q_{K+i}=c(i\delta')+\delta$ and the proportions $p_j=(q_{j+1}-q_j)/\delta$ (the lead is not a separate case: $p_j=\1/K$ there, and $q_K=c(0)+\delta=\delta\1$); $S_j=(j+1-K)^+\delta'$. `cell_props`: $p_j$ in the simplex with positive coordinates, $c(S_j)\le q_j$ (from `copy_cell_props` on the copy cells); the allocation $\tau^n$ of the $p_j$ on the uniform grid has $\tau^n(j\delta)=q_j$ (`allocFrom_time_eq_of_uniform`) and slope $p_j$ on the cell $j$ (`allocFrom_eq_of_mem_cell`), values in $[0,1]$, and is within $4(K+1)/n$ of $c$ (`allocFrom_clock_delay`, with `abs_clock_sub_le`) |
| lem:g-step | lemma | Incognita.P001.exists_discretePolicy_of_clocks | Steps 2–4 assembled (a node of `lem:g-step`, not frozen), in `Incognita/P001/StepCopyLaw.lean`, in the setting of `lem:g-time` with clocks of slopes in $[\delta,1+\delta]$, $\delta=1/N$, $N>K$, $\sum_kC_k(t)=(1+K\delta)t$ on $[0,1]$, and $\hat Y_k(C_k(t))=Z_k(t)$: there is a discrete policy on the grid $(j/N)_{j\le N}$ with $Q^\pi=\mathrm{Law}(X^N,\tau^N)$, $X^N_k=\hat Y_k\circ\tau^N_k$, $\tau^N\in[0,1]^K$ and $|\tau^N_k(t)-C_k(t)|\le4(K+1)/N$. As in the paper: $\mathcal I_j=\mathcal H_{S_j}\vee\sigma(\hat Y_k(r\wedge q_{jk}):r\ge0,k)$; the first claim of Step 3 ($X^N$ on $[0,t_j]$ is the path of $\hat Y$ stopped at $q_j$ read at the $\mathcal H_{S_j}$-measurable times $\tau^N(t)$; evaluation at a measurable time by `measurable_uncurry_of_continuous_of_measurable`); $\mathcal I_j\subset\mathcal I_{j+1}$ since $q_j\le q_{j+1}$; the second claim of Step 3 is `restart_clock_at_level`, Step 4 is `exists_discretePolicy_of_cells`. The values of $\hat Y$ at $\mathcal H_S$-measurable levels are measurable as limits of $\hat Y_k(\ell\wedge C_k(S+n))$ (`measurable_yhat_min_clock`), eventually constant |
| lem:g-step | lemma | Incognita.P001.exists_seq_discretePolicy, Incognita.Martingale.comp_subtype_val, Incognita.map_comap_subtype_val_of_measure_compl, Incognita.P001.coe_projIcc_nnreal | Step 1 and Step 5 assembled (nodes of `lem:g-step`, not frozen), in `Incognita/P001/DiscreteDense.lean` and `Incognita/ForMathlib/Probability/Martingale/Basic.lean`. Step 1: $\beta_k(t)=y_k(t)-y_k(0)$ under Tau Ceti's Wiener measure, a Brownian motion for its natural filtration (`isFilteredPreBrownianReal_natural`); $Z,C,\mathcal H$ as in the paper. A limit policy charges the paths with $X(0)=0$ and $\tau\in\mathcal A$ only almost surely, while `lem:g-time` and Step 2 use the slopes and $\sum_kC_k=(1+K\delta)t$ on every path: the enlarged space is the subtype of the pairs whose first coordinate is such a path (a set of full measure, the measure $\mu$ restricted by `Measure.comap`), on which the exponential martingales of `martingale_exp_enlarged` stay martingales (`Incognita.Martingale.comp_subtype_val`); $\hat Y_k=Z_k\circ C_k^{-1}$ with `Function.invFun`; $\hat Y$ has the law $\mathbb W^{\otimes K}$ by `clock_brownian` at $s=0$ and `map_paths_eq_pi_wienerMeasure`. Step 5: `tendsto_integral_map_of_clock_delay` along $N=m+K+1$, with $\rho_N=4(K+1)/N+1/N$, $\varepsilon_N=\sqrt{1/N}$ and $B=\sum_k2\|y_k|_{[0,1]}\|$ ($|\beta_k(t)|\le2\|y_k|_{[0,1]}\|$); for $n+1\le K$ any policy on the grid (the paper's "take any $\pi_n$") |
| lem:g-step | proved | Incognita.P001.discrete_dense | in `Incognita/P001/DiscreteDense.lean`: the sequence is `exists_seq_discretePolicy` (Steps 1–5 of the paper's proof, rows above), the closure `setOf_isLimitPolicy_eq_closure` |
| lem:g-dense | frozen | Incognita.Statements.P001.batched_dense | the sequence and the closure |
| lem:g-dense | lemma | Incognita.P001.exists_continuous_rules_run_eq, Incognita.P001.exists_seq_continuous_rules, Incognita.P001.exists_retraction_simplex, Incognita.P001.propsUpTo_mk_eq | Step 1 (a node of `lem:g-dense`, not frozen), in `Incognita/P001/DenseLusin.lean`, as in the paper: Lusin's theorem (Tau Ceti's `Measurable.exists_isClosed_measure_sdiff_lt_continuousOn`) for the law of each input $(U,X$ stopped at $t_i)$ under $\mathbb P_0$, Tietze's extension theorem (Mathlib's `ContinuousMap.exists_restrict_eq`), then a continuous retraction of $\mathbb R^K$ onto the simplex (`exists_retraction_simplex`, $r(p)_k=(p_k^++c)/(\sum_jp_j^++Kc)$, $c=(1-\sum_jp_j^+)^+$) instead of the Euclidean projection; the two runs coincide while the inputs stay in the closed sets (`propsUpTo_mk_eq`), so they differ on an event of probability at most $\eta$ (`exists_continuous_rules_run_eq`) and the laws converge weakly as $\eta=1/(n+1)\to0$ (`exists_seq_continuous_rules`) |
| lem:g-dense | lemma | Incognita.P001.exists_refine, Incognita.P001.sum_cellTime_refine, Incognita.P001.interp_spec, Incognita.P001.exists_batched_refine, Incognita.P001.run_refine, Incognita.P001.tendsto_props_refine, Incognita.P001.exists_seq_batched_of_continuous | Step 2 (a node of `lem:g-dense`, not frozen), in `Incognita/P001/DenseRefine.lean` and `Incognita/P001/DenseBatched.lean`. The grid $G_N$ cuts every cell $[t_i,t_{i+1}]$ into $N$ equal parts (`exists_refine`, mesh at most $1/N$) instead of $\{t_i\}\cup\{j/N\}$; the interpolation $\iota^i_N$ is $V_0+\sum_{e<iN}(\text{cell time}_e(s)/(t'_{e+1}-t'_e))(V_{e+1}-V_e)$, a convex combination of two consecutive values whose times bracket $s\wedge t_i$ (`interp_spec`), with $V_0=0$ and $V_e=x(t'_e)$ (erratum E3: the batched rules cannot read $x(0)$); `exists_batched_refine` builds $\pi_N$; on paths with $Y(0)=0$ all its cells inside $[t_i,t_{i+1}]$ play the same proportions $P_i$, its allocation is that of the $P_i$ on the grid of $\tilde\pi$ (`run_refine`, with `sum_cellTime_refine`), and $P_i\to\tilde p_i$ by the paper's induction on $i$ (`tendsto_props_refine`); the runs converge where $Y(0)=0$, almost surely (Mathlib's `IsPreBrownianReal.eval_zero_ae_eq_zero`), and the laws by dominated convergence (`exists_seq_batched_of_continuous`) |
| lem:g-dense | lemma | Incognita.P001.law_mem_closure_batched, Incognita.P001.exists_seq_of_mem_closure_batched, Incognita.P001.exists_seq_batched, Incognita.P001.exists_seq_batched_of_discrete | Steps 1 and 2 combined, and Step 3, in `Incognita/P001/DenseBatched.lean`: every $Q^\pi$, $\pi\in\mathcal D$, is in the weak closure of the laws of the batched policies with continuous rules (`law_mem_closure_batched`), so is every weak limit of laws of discrete policies, and points of this closure are limits of sequences (Mathlib's Lévy–Prokhorov metrization of the weak topology, instead of the bounded-Lipschitz metric and the diagonal argument): `exists_seq_batched_of_discrete`. With the first claim of `discrete_dense` (`lem:g-step`) it gives the first claim of `batched_dense`, and `setOf_isLimitPolicy_eq_closure` the second |
| lem:g-dense | proved | Incognita.P001.batched_dense | in `Incognita/P001/BatchedDense.lean`, the paper's Step 3: `exists_seq_batched_of_discrete` applied to the sequence of `exists_seq_discretePolicy` (`lem:g-step`), and `setOf_isLimitPolicy_eq_closure` |
| lem:g-bridge | frozen | Incognita.Statements.P001.bridge_batched | |
| lem:g-bridge | proved | Incognita.P001.bridge_batched | in `Incognita/P001/BridgeBatched.lean`, along the paper's three steps. Step 1: $U$ is split into $U'$ and one uniform $V_i\in[0,1]^K$ per cell by Mathlib's `Measure.exists_measurable_map_eq` (Kallenberg's randomization lemma); the bridge of cell $i$ is the bridge $z(s)-z(0)-s(z(1)-z(0))$ of a path $z$ sampled from the conditional law under Wiener measure of a path given its value at time $1$ (Mathlib's `condDistrib`, sampled by `Kernel.exists_measurable_map_eq_unitInterval`), at the rescaled endpoint $\Delta_{i,k}/\sqrt{b_{i,k}}$, instead of a Brownian bridge independent of the endpoint; `Incognita.P001.map_resample` is `(eq:g-bridge)`. Step 2: the conditional laws are laws of pairs $\mathrm{law}(H_i)\otimes\gamma_0(b(H_i),\cdot)$ (`Incognita.P001.map_cell_eq_compProd`, from `discrete_cell_law`), the induction carries the uniforms of the cells not used yet (`Incognita.P001.map_mask_succ`), one step is `Incognita.P001.map_compProd_resample`; the path identity $X|_{[0,t_{i+1}]}=X|_{[0,t_i]}+c_i\circ\theta_i$ is `Incognita.P001.stop_succ_eq_glue`. Step 3 as in the paper, with `discrete_likelihood` |
| lem:skor | frozen | Incognita.Statements.P001.skorokhod_embedding | (i) and (ii); the stopping times in `WithTop ℝ≥0` (Mathlib's `IsStoppingTime`) of the raw filtration $\mathfrak B$ |
| lem:skor | lemma | Incognita.P001.exists_exit_embedding, Incognita.P001.exists_embeddingMap, Incognita.P001.integral_comp_exit, Incognita.P001.lintegral_exit, Incognita.P001.ae_exit_ne_top, Incognita.P001.isStoppingTime_exit | in `Incognita/P001/Skorokhod.lean`, the first stopping time $\rho_1$, the construction the paper cites [Bil95, Section 37], proved directly: for a Borel map $G$ from $\mathbb R$ to the pairs $a\le0\le b$ (independent of the probability space), every Brownian motion $W$ relative to a filtration $\mathcal F$ with continuous paths and every $\mathcal F_0$-measurable $V$ uniform on $[0,1]$, the exit time $\rho$ of $W$ from $(a,b)=G(V)$ (Mathlib's `hittingAfter` of $[0,\infty)$ by $\max(a-W_t,W_t-b)$) is an a.s. finite stopping time with $W_\rho\sim\bar\nu$ and $\E\rho=1$ (`exists_exit_embedding`). The exit is analysed with $\mathcal F_0$-measurable endpoints, instead of conditioning on $V$: optional sampling of $W$ and $W^2-t$ at $\rho\wedge n$ against bounded $\mathcal F_0$-measurable variables (`integral_mul_stoppedValue_brownian`), $\rho<\infty$ a.s. (`ae_exit_ne_top`), $\E[hW_\rho]=0$ for such $h$ vanishing off $\{\lvert a\rvert,\lvert b\rvert\le C\}$ (`integral_mul_exit_eq_zero`), hence $\E\varphi(W_\rho)=\E[(\varphi(a)b-\varphi(b)a)/(b-a)]$ (`integral_comp_exit`) and $\E\rho=\E[-ab]$ (`lintegral_exit`). $G(V)$ has the law $\mu(da,db)=((b-a)/c)\,\bar\nu(da)\bar\nu(db)$ on $\{a\le0\}\times\{b>0\}$, $c=\int_{y>0}y\,\bar\nu(dy)$ (`integral_embeddingLaw`, `lintegral_embeddingLaw`, Mathlib's `Measure.exists_measurable_map_eq`). The bound $\E\rho_1^2\le\bar v$, the step of the iteration and the i.i.d. pairs are the next rows |
| lem:skor | lemma | Incognita.P001.exists_exit_embedding_moment, Incognita.P001.lintegral_exit_sq_le, Incognita.P001.integral_indicator_mul_min_sq_le, Incognita.P001.sq_le_quartic, Incognita.P001.pow_four_le_chord, TauCeti.Probability.IsFilteredPreBrownianReal.martingale_quartic | (ii), the second moment of the first stopping time, in `Incognita/P001/SkorokhodMoment.lean`: for the exit time $\rho$ of the previous row (any $\mathcal F_0$-measurable endpoints $a\le0\le b$), $\E\rho^2\le(\frac53+2\sqrt{2/3})\,\E[W_\rho^4]$ (`lintegral_exit_sq_le`), hence $\E\rho_1^2\le\bar v$ when $W_\rho\sim\bar\nu$ (`exists_exit_embedding_moment`). As in the paper, optional sampling of the martingale $W^4-6tW^2+3t^2$ (`martingale_quartic`, in `Incognita/ForTauCeti/Probability/BrownianMotion/Quartic.lean`, from the Gaussian moments of the increments) at $\rho\wedge n$, on $G_n=\{\lvert a\rvert,\lvert b\rvert\le n\}$; but instead of Cauchy–Schwarz and the quadratic inequality, the pointwise bound $r^2\le\frac{1+s}{3s}(w^4-6rw^2+3r^2)+(1+s)^2w^4$, $s=\sqrt{2/3}$ (`sq_le_quartic`: the difference is $(r-(1+s)w^2)^2/s$), and instead of Jensen's inequality for the closed martingale $W_{\cdot\wedge\rho}$, the chord bound $w^4\le a^4+(w-a)(a+b)(a^2+b^2)$ on $[a,b]$ (`pow_four_le_chord`), affine in $w$ with $\mathcal F_0$-measurable coefficients and exact at $w\in\{a,b\}$, whose mean is the same at $\rho\wedge n$ and at $\rho$ by optional sampling of $W$ (`integral_indicator_mul_min_sq_le`); then monotone convergence in $n$ |
| lem:skor | lemma | Incognita.P001.isStoppingTime_add_exit, Incognita.P001.add_exit_le_iff | the step $\rho_j=\rho_{j-1}+\rho(\theta_{\rho_{j-1}}B,V_j)$ of the iteration, in `Incognita/P001/SkorokhodIteration.lean`: for a continuous adapted $W$, a stopping time $\rho$ and $\mathcal F_0$-measurable endpoints, $\rho+\sigma$ is a stopping time, $\sigma$ the exit time from $(a,b)$ of Tau Ceti's restarted increment process $u\mapsto W_{\rho+u}-W_\rho$ (`isStoppingTime_add_exit`; the paper calls it a hitting time after $\rho_{j-1}$, and Mathlib's hitting times start at a fixed time): $\{\rho+\sigma\le t\}$ is $\{\rho\le t\}$ and $\max_{u\in[\rho,t]}g_u\ge0$ for the continuous adapted $g_u=\max(a-Y_u,Y_u-b)$, $Y_u=W_u-W_{u\wedge\rho}$ (`add_exit_le_iff`), read on the times $\min(q,t)$, $q$ rational |
| lem:skor | proved | Incognita.P001.skorokhod_embedding | in `Incognita/P001/SkorokhodIid.lean`: $\rho_0=0$, $\rho_{j+1}=\rho_j+\sigma_j$ with $\sigma_j$ the exit time from $G(V_j)$ of the path $W^{(j)}_u=B_{\rho_j+u}-B_{\rho_j}$, $G$ the map of `exists_exit_embedding_moment`, defined by recursion on $j$; stopping times of $\mathfrak B$ by `isStoppingTime_add_exit` (`Incognita.P001.isStoppingTime_iterate`). Then (i) and (ii) as in the paper (`Incognita.P001.iterate_embedding`), with the paper's "same function" made a Borel function on the continuous paths and $\rho_j<\infty$ a.s. from each step instead of from the law of $\rho_j-\rho_{j-1}$. (a) One step (`Incognita.P001.exit_after_embedding`): at an a.s. finite stopping time $\rho$, $W$ is a Brownian motion relative to $\sigma(V)\vee\sigma(W_v:v\le u)$ (Tau Ceti's `isPreBrownianReal_stoppedValue_shift`, `indepFun_stoppedValue_shift`, and `isFilteredPreBrownianReal_skorokhod`), so $\sigma$ has the properties of $\rho_1$; hence every $\rho_j$ is a.s. finite, and (ii) and $B(\rho_1)\sim\bar\nu$ for $j=0$. (b) Identical laws: a.s., the pair $j$ is $F(V_j,W^{(j)})$ for a fixed Borel $F$ on $\mathbb R\times C(\mathbb R_{\ge0},\mathbb R)$ (`Incognita.P001.ae_pair_eq_exitPair`, `Incognita.P001.measurable_exitPair`, the exit time of the canonical process), and $(V_j,W^{(j)})\sim\mathrm{law}(V_0)\otimes$ Wiener's measure (`Incognita.P001.restartPath_indepFun_hasLaw`, at $\rho_j$ for the filtration $\sigma(V_{i\wedge j}:i)\vee\sigma(B_v:v\le u)$ of `Incognita.P001.exists_brownian_iterate`). (c) Independence: the pair $n+1$ is independent of the pairs $\le n$ ($Z$), since $W^{(n+1)}$ is independent of $(V_{n+1},Z)$, measurable at $\rho_{n+1}$ (`Incognita.P001.measurable_pairs_iterate`), and $V_{n+1}$ is independent of $Z$, measurable for $\sigma(V_0,\dots,V_n)\vee\sigma(B)$ (`Incognita.P001.indepFun_uniform_pairs`); Tau Ceti's `ProbabilityTheory.Indep.sup_left` groups the three, and LML's `iIndepFun_nat_iff_forall_indepFun` concludes |
| lem:timechange | frozen | Incognita.Statements.P001.timechange_errors | (i) and (ii), for every family of stopping times with the properties that `lem:skor` asserts |
| lem:timechange | proved | Incognita.P001.timechange_errors | in `Incognita/P001/TimeChange.lean`, as in the paper. (i): the walk $\rho_n-n=\sum_{j<n}(D_j-1)$ of the i.i.d. increments $D_j=\rho_{j+1}-\rho_j$ (mean $1$, variance $v$) is a martingale for its natural filtration (`Incognita.P001.martingale_sum_sub_one`, Mathlib's `condExp_indep_eq`), and Tau Ceti's Doob $L^2$ inequality `Martingale.integral_sq_partialSups_norm_le` gives `Incognita.P001.lintegral_iSup_sq_le`, with $\E[(\rho_T-T)^2]=Tv$ (`Incognita.P001.integral_sq_sum_sub`, Mathlib's `IndepFun.variance_sum`). (ii): $B$ is a Brownian motion for $\mathfrak B$ (`Incognita.P001.isFilteredPreBrownianReal_skorokhod`, Tau Ceti's `Indep.sup_left`); Wald's identity $\E[(B_\tau-B_\sigma)^2]=\E\tau-\E\sigma$ for $\sigma\le\tau\le T$ (`Incognita.P001.integral_sq_stoppedValue_sub`, Tau Ceti's bounded optional sampling for $B$ and $B^2-t$), extended to $\tau$ integrable and a.s. finite by Fatou along $\tau\wedge n$ (`Incognita.P001.integral_sq_stoppedValue_sub_of_integrable`) instead of the paper's $L^2$-bounded stopped martingale and conditional optional stopping, applied to $\sigma=\rho_T\wedge T\le\tau=\rho_T\vee T$; then Cauchy–Schwarz as $\mathrm{Var}|\rho_T-T|\ge0$. The hypotheses on $\bar\nu$, on the law of $B(\rho_1)$, on the law and the independence of the $V_j$, and $\rho_j\le\rho_{j+1}$ are not used |
| lem:staircase | definition | Incognita.StochasticBandits.LimitGame.staircase | new; the staircase path $\Gamma(\alpha,\ell)$, 0-based indices |
| lem:staircase | frozen | Incognita.Statements.P001.staircase_properties | continuity, monotonicity, $\sum_k\Gamma_k(t)=t$, the restriction to $[0,1]$ in $\mathcal A$, the bound $2\|\ell-\ell'\|_1$ |
| lem:staircase | proved | Incognita.P001.staircase_properties | in `Incognita/P001/Staircase.lean`: the path written as $\Gamma(t)=\sum_{r<T}(G_r(t)-G_{r+1}(t))e_{\alpha_{r+1}}+G_T(t)e_{\alpha_{T+1}}$ with $G_n(t)=\max(t-s_n,0)$ (`Incognita.P001.staircase_eq_formula`); the bound $2\|\ell-\ell'\|_1$ from `Incognita.P001.abs_coeff_sub_le`, by induction on $T$ removing the first round (the path restarts at $\max(t-\ell_0,0)$), instead of the paper's one-round-length-at-a-time argument |
| lem:simW | frozen | Incognita.Statements.P001.simulated_isLimitPolicy | uses `def:lowsim` (`LimitGameSim.lean`) |
| lem:simW | proved | Incognita.P001.simulated_isLimitPolicy | in `Incognita/P001/SimulatedPolicy.lean` and `Incognita/P001/SimulatedDecisions.lean`, as in the paper. Step 1: the marks rounded up to $2^{-m}\mathbb N$ (`Incognita.P001.tendsto_ceil_div_pow`, from Mathlib's `tendsto_nat_ceil_mul_div_atTop`), the rounds starting and ending on the grid (`Incognita.P001.sum_range_lengths_eq`). Step 2 (`Incognita.P001.exists_discrete_round`): the arm that $\Gamma(A,\ell^m)$ runs at $t_i$ is the arm of the first incomplete round, a Borel function of $U$ and of the path observed up to $t_i$ (`Incognita.P001.exists_decisions_round`, Doob–Dynkin through the arm paths stopped at the own times, `Incognita.P001.exists_measurable_arm_first_incomplete`, `Incognita.P001.exists_measurable_stop_of_obsFrom`); Borel decisions are the rules of a discrete policy (`Incognita.P001.exists_policy_of_decisions`), whose allocation is then the staircase path (`Incognita.P001.allocFrom_eq_staircase`). Step 3 (`Incognita.P001.tendsto_run_of_alloc_eq_staircase`): `staircase_properties` and the continuity of the observed path in the allocation. Step 4, for any almost sure limit of runs of discrete policies (`Incognita.P001.isLimitPolicy_map_of_tendsto_run`): `discrete_isLimitPolicy`, the closedness of $\mathcal W$ (`isLimitPolicy_of_tendsto`), `discrete_likelihood` with the risk of a discrete policy read under $\mathbb P_0$ by Cameron–Martin on $[0,1]$ with the randomization (`Incognita.P001.risk_eq_lintegral_mul_loss`, `Incognita.P001.lintegral_drift_stop_one`; the run reads the arms on $[0,1]$ only, `Incognita.P001.run_stop_one`), `continuousOn_risk_left` and dominated convergence with the bound `loss_le` |
| lem:u-dev | frozen | Incognita.Statements.P001.screen_deviation | the tail bound, $\P(D'>0)\le4e^{-A/2}$, $\E[D']\le C_D\sigma_pe^{-A/2}/\sqrt N$ and $C_D<17.2$ |
| lem:u-dev | proved | Incognita.P001.screen_deviation | in `Incognita/P001/ScreenDeviation.lean`, as in the paper. Step 1 (peeling): the block $\ell=\lfloor\log_2\lfloor N/n\rfloor\rfloor$ of $n$, $2^\ell n\le N<2^{\ell+1}n$, and $y_\ell\le n\rho_n+nx$ (`Incognita.P001.blockLevel_le`, `Incognita.P001.excess_gt_subset`), with the horizon $\lfloor N/2^\ell\rfloor$ instead of $N_\ell$. Step 2: Doob's inequality is Ville's, through the maximal inequality for independent sub-Gaussian sums, LMLExplore's `LMLExplore.measure_exists_le_sum_le_of_iIndepFun`, and its two-sided form `Incognita.measure_exists_le_abs_sum_le_of_iIndepFun` (in `Incognita/ForLML/Probability/SubGaussianMaximal.lean`); the blocks (`Incognita.P001.measure_block_le`) and the tail (`Incognita.P001.measure_excess_gt_le`). The expectation by the layer-cake formula (Mathlib's `lintegral_eq_lintegral_meas_lt`) and the Gaussian integral (`Incognita.P001.lintegral_term_eq`, `Incognita.P001.lintegral_excess_le`); $C_D<17.2$ from $\pi<3.1416$ and $\sqrt2>1.4142$ (`Incognita.P001.constD_lt`). The hypothesis on the mean is not used (the sub-Gaussian bound centres $X_1$ at $\mu$) |
| lem:u-survive | frozen | Incognita.Statements.P001.screen_survivors | (i)–(iv) |
| lem:u-survive | proved | Incognita.P001.screen_survivors | in `Incognita/P001/ScreenSurvivors.lean`, as in the paper, from `(eq:u-basic)` (`Incognita.P001.abs_mean_sub_le_radius_add_excess`): (i) by `Incognita.P001.eliminated_lt`; (ii) from the invariant `Incognita.P001.exists_mem_active_ge` of `lem:u-cost` (the paper's chain of eliminators); (iii) is `Incognita.P001.gap_le_of_mem_active`; (iv) from the test of cycle $N$ (`Incognita.P001.mean_sub_le_of_mem_active`). The hypotheses $a<b$, on the laws, on the means, $A>0$ and the tie-breaking by the smallest index are not used |
| lem:u-cost | frozen | Incognita.Statements.P001.screen_cost | |
| lem:u-cost | proved | Incognita.P001.screen_cost | in `Incognita/P001/ScreenCost.lean`, as in the paper, with `lem:u-survive`(iii) proved on the way (`Incognita.P001.gap_le_of_mem_active`, from `(eq:u-basic)`, `Incognita.P001.abs_mean_sub_le_radius_add_excess`). The paper's chain of eliminators (Step 2 of `lem:u-survive`) is the invariant $\exists b\in S_n,\ \mu_b+D_b\ge\mu^\ast-2\sum_{j\notin S_n}D_j$, by induction on $n$ (`Incognita.P001.exists_mem_active_ge`). Steps 2–3 (`Incognita.P001.mul_le_of_lt_radius`) bound $\Delta n$ for each cycle $n$ that the arm survives, not only for $\bar n(\Delta/8)$, so the monotonicity of $\rho$ is not used; the fact $\min(x,(A+4\log_+x)/x)\le\sqrt{2A}$ is proved squared, $(A+2\log t)^2\le2At$ for $t\ge2A$ (`Incognita.P001.add_two_mul_log_sq_le`), from $\log x\le\log4+x/4-1$ instead of the derivative of $\varphi$ |
| lem:u-var | frozen | Incognita.Statements.P001.variance_estimate | |
| lem:u-var | proved | Incognita.P001.variance_estimate | in `Incognita/P001/VarianceEstimate.lean`, as in the paper: Chebyshev's inequality for the means of $(X_i-\mu)^2$ and of $X_i$ (`Incognita.P001.measure_le_abs_mean_sub_le`, from Mathlib's `meas_ge_le_variance_div_sq` and `IndepFun.variance_sum`) and a union bound. The bound $\E(X-\mu)^4\le16\sigma_p^4$ of `(eq:u-moments)` is `Incognita.P001.integral_pow_four_le_of_hasSubgaussianMGF`, from $x^4/24\le\cosh x-1$ (`Incognita.P001.pow_four_div_le_cosh_sub_one`) and the moment generating function at $t=2/\sigma_p$ (it gives $\frac32(e^2-1)\sigma_p^4$). The hypotheses $a<b$, $\mu\in[a,b]$ and $\eta\le1$ are not used |
| thm:u-transfer | frozen | Incognita.Statements.P001.transfer_continuous | (i); (ii) is `transfer_uniform` |
| thm:u-transfer | frozen | Incognita.Statements.P001.transfer_uniform | (ii) (SC2), with the hypotheses of the paper: third moments, a compact $\Theta\subset\R^K\times[0,\infty)^K$ (variances may be $0$) |
| thm:u-transfer | proved | Incognita.P001.transfer_uniform | (ii), in `Incognita/P001/TransferUniform.lean`, from `Incognita.P001.transfer_discretization_of_third` (`Incognita/P001/TransferDiscretization.lean`): by sequences (Step 1) with $T_n\ge2^n$. Step 2 by another coupling: the standardized rewards are truncated at $q$ and a noise $\pm1/q$ is added (`Incognita.P001.exists_truncated_pair`), so that Skorokhod's embedding applies (positive variance, fourth moment); the rewards are drawn from their conditional law given the truncated ones (`Incognita.P001.exists_pair_marks`), and the partial sums of the differences are at most $4(C_3+1)/q$ in $L^2$, uniformly, by Doob's inequality (`Incognita.P001.exists_truncated_marks`, in `Incognita/P001/RewardMarks.lean`); with $q_n=1.01^n$ all the errors tend to $0$ a.s. (`Incognita.P001.ae_eventually_sq_le_of_lintegral_le`). Step 3 is `Incognita.P001.tendsto_loss_marks_add`, Step 4 is `Incognita.P001.tendsto_randomizedRegret_coreArm_of_third` |
| thm:u-transfer | proved | Incognita.P001.transfer_continuous | (i), in `Incognita/P001/TransferContinuous.lean`, as in Step 5 of the paper's proof: all $(h,v)$ on the same $W$ and $U$. The induction of Step 3 on the cells is `Incognita.P001.continuous_propsUpTo` (for each $u\in[0,1]$ the proportions are continuous in the arm paths, the rule reading the observed path stopped at $t_i$, `obsFrom_eq_stop`), hence `Incognita.P001.continuous_run`; the paths are continuous in $(h,v)$ (`Incognita.P001.continuous_varDrift`) and the regret in $(h,\tau)$ (`Incognita.P001.continuous_loss`); dominated convergence with the bound $\max h_0-\min h_0+1$ near $(h_0,v_0)$ (`loss_le`) and $U\in[0,1]$ a.s. gives `Incognita.P001.continuous_riskVar`, continuity on all of $\R^K\times\R^K$ ($\sqrt{\cdot}$ is continuous on $\R$) |
| thm:u-transfer | lemma | Incognita.P001.tendsto_pullCount_coreArm | (ii), the deterministic part (Step 3), in `Incognita/P001/CoreRun.lean`, for arbitrary reward arrays: if the interpolated partial sums of the rewards converge uniformly on compact sets, the proportions of the pulls of $\pi_T[m_0,\sigma]$ converge to the allocation of $\pi$; by induction on the batches |
| thm:u-transfer | lemma | Incognita.P001.transfer_discretization | (ii), for $(h,v)$ in a box $[-M,M]^K\times[v_{\min},v_{\max}]^K$ and fourth moments $\E_{\nu_k}(X-\mu_k)^4\le C_4\sigma^4$, the case used by `thm:u-upper` ($v_k\in[1-\eta,1+\eta]$, sub-Gaussian rewards), in `Incognita/P001/TransferDiscretization.lean`; since 2026-12-24 a corollary of `Incognita.P001.transfer_discretization_of_third` (a fourth moment bounds the third, `Incognita.P001.lintegral_abs_pow_three_le`). Its tools, used by the general case: Skorokhod's embedding (`lem:skor`) at the scale $1/T$ (`Incognita.P001.exists_scaled_marks`, `Incognita.P001.exists_reward_marks`, in `Incognita/P001/RewardEmbedding.lean`), whose marks are at distance $O(1/\sqrt T)$ of the grid in $L^2$ (`lem:timechange`(i)), the interpolated sums (`Incognita.P001.exists_forall_abs_interp_sub_le`), Step 3 (`Incognita.P001.tendsto_pullCount_coreArm`) and the regret read on the stacks of any instance (`Incognita.P001.regret_eq_lintegral_stack`, in `Incognita/P001/LocalGaussianTendsto.lean`) |
| def:K2-W | definition | Incognita.StochasticBandits.TwoArm.infoClock, Incognita.StochasticBandits.TwoArm.costRate1, Incognita.StochasticBandits.TwoArm.costRate2, Incognita.StochasticBandits.TwoArm.latticeClock, Incognita.StochasticBandits.TwoArm.timeLeft, Incognita.StochasticBandits.TwoArm.revealRec, Incognita.StochasticBandits.TwoArm.revealValue | new; $I^\lambda$, $g_1$, $g_2$ of `sec:K2-red`, $I_{ab}$, $T^{\mathrm{rem}}_{ab}$, $\Psi_{ab}$, $L_\varepsilon(d,\lambda)$, in `Incognita/StochasticBandits/TwoArmScheme.lean` |
| def:K2-step | definition | Incognita.StochasticBandits.TwoArm.node, Incognita.StochasticBandits.TwoArm.hat, Incognita.StochasticBandits.TwoArm.hatKernel, Incognita.StochasticBandits.TwoArm.nodeError, Incognita.StochasticBandits.TwoArm.nodeMin, Incognita.StochasticBandits.TwoArm.stepMap | new; the nodes $u_j$, $\chi$, $\Gamma_s$ (by its variance $s^2$) of the paragraph before the definition, $e^{ab}_i$, $y_i$, $\mathcal S_{ab}$ |
| def:K2-inf | definition | Incognita.StochasticBandits.TwoArm.minorantVec, Incognita.StochasticBandits.TwoArm.minorantOutput | new; the vectors and the output of the scheme in exact arithmetic |
| def:K2-tc | definition | Incognita.StochasticBandits.TwoArm.tcClock, Incognita.StochasticBandits.TwoArm.tcWrongExit, Incognita.StochasticBandits.TwoArm.tcWrongEnd, Incognita.StochasticBandits.TwoArm.tcRisk | new; not the policies $\mathrm{TC}(b,S)$, $\mathrm{TC}_\delta(b,S)$ (they need the batched policies), but $H\wedge S$, $E_-$, $P_0$ and the formula `(eq:K2-rho)` for $r_{\mathrm{TC}}$, in `Incognita/StochasticBandits/TwoArmTest.lean` |
| lem:K2-series, lem:K2-cell | definition | Incognita.StochasticBandits.TwoArm.tcFreq, Incognita.StochasticBandits.TwoArm.tcRho, Incognita.StochasticBandits.TwoArm.tcClockTerm, Incognita.StochasticBandits.TwoArm.tcExitTerm, Incognita.StochasticBandits.TwoArm.tcEndTerm, Incognita.StochasticBandits.TwoArm.tcRemC, Incognita.StochasticBandits.TwoArm.tcRemG, Incognita.StochasticBandits.TwoArm.tcRiskTrunc, Incognita.StochasticBandits.TwoArm.tcRiskErr | new; $\omega_j$, $\varrho$, the terms of the three series, $c_J$, $g_J$, $r_{\mathrm{TC},J}$, $\varepsilon_J$ |
| lem:K2-upper | frozen | Incognita.Statements.P001.twoArm_majorant | |
| lem:K2-upper | proved | Incognita.P001.twoArm_majorant | in `Incognita/P001/TwoArmScheme.lean`, as in the paper: induction on the number of diagonals left (`Incognita.P001.revealAux_le`), with $\E[g_l(u+sZ,I+s^2)]=g_l(u,I)$ (`Incognita.P001.integral_costRate1_gaussianReal`, `integral_costRate2_gaussianReal`, from Mathlib's `mgf_id_gaussianReal`) and $I_{ab}\le I_{a+1,b}$, $I_{ab}\le I_{a,b+1}$ (`Incognita.P001.infoClock_mono_left`: the cross difference is $(o_1'-o_1)(o_2+\lambda/2)^2$), which the paper uses implicitly for $s^2\ge0$ |
| lem:K2-semi | frozen | Incognita.Statements.P001.twoArm_semiconcave | continuity, the second-difference bound, the chord bound |
| lem:K2-semi | proved | Incognita.P001.twoArm_semiconcave | in `Incognita/P001/TwoArmSemiconcave.lean`, not by the paper's route (smooth supersolutions, distributions, Schwarz's theorem): by backward induction, $\Psi_{ab}$ lies above the solution of $y''=4d^2y$ with its boundary values on every interval, $\Psi(x_0)\sinh(2d(x_1-x))+\Psi(x_1)\sinh(2d(x-x_0))\le\Psi(x)\sinh(2d(x_1-x_0))$ (`Incognita.P001.revealAux_harm`): an equality for $e^{\pm2du}$, preserved by Gaussian convolution and by the minimum (`Incognita.P001.harm_min`, `Incognita.P001.harm_integral_gaussianReal`); the chord bound from the convexity of $\sinh$ on $[0,\infty)$ and $\cosh z\le e^{z^2/2}$ (`Incognita.P001.chord_le`), the second difference from $\Psi(u+\eta)+\Psi(u-\eta)\le2\Psi(u)\cosh(2d\eta)$ (`Incognita.P001.second_diff_le`, without the continuity of $\Psi$); continuity by dominated convergence (`Incognita.P001.continuous_revealAux`) |
| lem:K2-step | frozen | Incognita.Statements.P001.twoArm_step_monotone | (a) |
| lem:K2-step | proved | Incognita.P001.twoArm_step_monotone | (a), in `Incognita/P001/TwoArmScheme.lean`, as in the paper's Step 1: $\Gamma_s\ge0$ (`Incognita.P001.hatKernel_nonneg`) and $\sum_j\Gamma_s(u_i-u_j)\le1$ (`Incognita.P001.sum_hatKernel_le_one`, from $\sum_j\chi_j\le1$, `Incognita.P001.sum_hat_le_one`) |
| lem:K2-step | frozen | Incognita.Statements.P001.twoArm_certificate | (b) |
| lem:K2-step | proved | Incognita.P001.twoArm_certificate | (b), in `Incognita/P001/TwoArmCertificate.lean`, as in the paper: Step 2 `Incognita.P001.nodeMin_le_revealRec`, Step 3 `Incognita.P001.chord_sub_nodeError_le` (Lemmas `lem:K2-upper`, `lem:K2-semi`) with the hat functions on a cell (`Incognita.P001.sum_hat_eq_of_mem_cell`) and outside the grid, backward induction `Incognita.P001.sum_hat_le_revealRec_aux`; Step 4 with $\Gamma_s$ even (`Incognita.P001.hatKernel_neg`). The hypotheses $u_{\max}>0$, $N=2u_{\max}/h$ are not used |
| lem:K2-series | frozen | Incognita.Statements.P001.twoArm_tc_series | the three series and their remainders |
| lem:K2-series | proved | Incognita.P001.twoArm_tc_series | in `Incognita/P001/TwoArmSeriesSum.lean`, from the sums of the three series (`Incognita.P001.hasSum_tcClockTerm`, `Incognita.P001.hasSum_tcExitTerm`, `Incognita.P001.hasSum_tcEndTerm`) and Step 4 (`Incognita.P001.twoArm_tc_series_remainders`). Step 1 without the killed density (`Incognita/P001/TwoArmKilled.lean`): the martingale $e^{\omega_j^2s/2}\cos(\omega_jB_s)$ vanishes at $\pm b$, so by optional sampling $\E[\cos(\omega_jB_t)\mathbf 1\{H>t\}]=e^{-\omega_j^2t/2}$ (`Incognita.P001.integral_indicator_cos`), the coefficients on $\sin(\omega_jx)$ vanish by symmetry (`Incognita.P001.integral_tc_neg`), and Parseval's identity on $(-b,b)$ for the functions $e^{i\pi x/(2b)}e^{2\pi inx/(2b)}$ (`Incognita.P001.hasSum_cos_mul_cos_measure`, `Incognita/P001/TwoArmFourier.lean`) gives $\E[f(U_t)\mathbf 1\{H>t\}]$ as a series, after Girsanov's theorem at the clock $H\wedge t$ (`Incognita.P001.integral_tc_drift`, `Incognita.P001.hasSum_indicator_drift`). Step 2 as in the paper ($f=\mathbf 1\{x<0\}$, $f=1$, and $\E[H\wedge S]=\int_0^S\P(H>t)\,dt$ term by term). Step 3 without the exit flux, the Abel argument and the partial fractions of $\mathrm{sech}$: given an exit, its side is independent of its clock, so $(1+e^{2\mu b})E_-=1-4\E[H\wedge S]-(1-4S)\P(H>S)$ (`Incognita.P001.tcWrongExit_eq`), a combination of the two other series |
| lem:K2-tail | frozen | Incognita.Statements.P001.twoArm_tc_tail | |
| lem:K2-tail | proved | Incognita.P001.twoArm_tc_tail | in `Incognita/P001/TwoArmTail.lean`, relative to the natural filtration of $B$: $H\wedge S$ is a stopping time (`Incognita.P001.isStoppingTime_tcClock`, Tau Ceti's closed-set entrance times) and Tau Ceti's bounded optional sampling applies at it (`Incognita.P001.integral_tcClock_eq`). $\E[H\wedge S]\le b/\mu$ from $\E[B_{H\wedge S}]=0$ and $U_{H\wedge S}\le b$ (`Incognita.P001.integral_tcClock_le`); $E_-\le e^{-2\mu b}$ from the exponential martingale $e^{-2\mu U_s}$, of mean $1$ at $H\wedge S$ and equal to $e^{2\mu b}$ on a wrong exit (`Incognita.P001.tcWrongExit_le`), instead of the paper's comparisons with the hitting clocks of $\pm b$ (same bounds); $P_0\le\Phi(-\mu\sqrt S)$ (`Incognita.P001.tcWrongEnd_le`); the monotonicity by derivatives and Mills' ratio (`Incognita.P001.antitoneOn_tcTailBound`, LMLExplore's `measureReal_Ici_gaussianReal_zero_one_le_div`) |
| lem:K2-cell | frozen | Incognita.Statements.P001.twoArm_tc_cell | |
| lem:K2-cell | proved | Incognita.P001.twoArm_tc_cell | in `Incognita/P001/TwoArmSeriesSum.lean`: `Incognita.P001.twoArm_tc_cell_of_series` (`Incognita/P001/TwoArmCell.lean`) with the sums of `lem:K2-series` |
| lem:K2-lip | frozen | Incognita.Statements.P001.twoArm_tc_lipschitz | first claim, on $r_{\mathrm{TC}}$ |
| lem:K2-lip | proved | Incognita.P001.twoArm_tc_lipschitz | first claim, in `Incognita/P001/TwoArmLipschitz.lean`. The change of measure is at the fixed clock $S$, not at the commitment clock $\kH\wedge S$ as in the paper: by Tau Ceti's Girsanov theorem for a constant drift (`TauCeti.Probability.IsFilteredPreBrownianReal.sub_mul_min_tilted_mul_eval`, for the natural filtration), under $P$ tilted by $\mu B_S$ the process $B_s-\mu(s\wedge S)$ is a Brownian motion, so $r_{\mathrm{TC}}(v)=2v\,G(2v)$ with $G(\mu)$ the mean under the tilted measure of the time $F\in[0,1]$ on the worse arm of the test without drift (`Incognita.P001.tcRisk_eq_tilted`, from `tcRisk_eq_of_isPreBrownianReal` and `Incognita.P001.tcTerms_congr`: the three terms of `(eq:K2-rho)` read the path on $[0,S]$ only). Differentiation under the integral, dominated by $C(1+(\lvert\mu\rvert+1)S)(e^{(\lvert\mu\rvert+2)B_S}+e^{-(\lvert\mu\rvert+2)B_S})$, gives $G'(\mu)=\E_\mu[F(B_S-\mu S)]$ (`Incognita.P001.hasDerivAt_integral_tilted`), and $B_S-\mu S\sim\mathcal N(0,S)$ under the tilted measure gives $\lvert G'(\mu)\rvert\le\E_\mu\lvert B_S-\mu S\rvert\le\sqrt S$ (`Incognita.P001.abs_integral_mul_sub_le`), instead of Cauchy–Schwarz and optional stopping. The hypothesis $b>0$ is not used |
| lem:K2-lip | frozen | Incognita.Statements.P001.twoArm_tc_lipschitz_batched | second claim, on $\mathrm{TC}_\delta(b,S)$ (`TwoArm.tcBatched`), for every admissible $\delta=1/N$ and every common mean $m$ (eleventh statements pull request); version 3 of `def:K2-tc` ($4SN\in\mathbb N$), a special case of `twoArm_tc_lipschitz_batched_v2` |
| lem:K2-lip | frozen | Incognita.Statements.P001.twoArm_tc_lipschitz_batched_v2 | second claim, on $\mathrm{TC}_\delta(b,S)$ of version 4 (`TwoArm.tcBatchedEnd`, grid containing $4S$), for every $\delta=1/N$, $N\ge1$, and every common mean $m$ (erratum E2, twelfth statements pull request) |
| lem:K2-lip | proved | Incognita.P001.twoArm_tc_lipschitz_batched_v2 | second claim, in `Incognita/P001/TwoArmLipschitzBatched.lean`. The run of the test on a grid (`TwoArm.tcOnGrid b g L`, $1\le L\le m$): while the test goes on both arms receive $t_k/2$ by the batch end $t_k$ (`Incognita.P001.allocFrom_time_of_balanced`), so the proportions are those of the test run on $z_k=\Ud(t_{k\wedge L}/4)$ (`Incognita.P001.propsUpTo_tcOnGrid`; the state reads $z_{k+1}$ only before a commitment, `Incognita.P001.tcState_congr_of_zero`, and it has committed by $L$, `Incognita.P001.tcState_ne_zero`), and the risk at $(m+v,m-v)$ is $2v\,\E[\Phi(2vc+B_c)]$ with $\Phi\in[0,1]$ the time on the worse arm and the clocks $c_k=t_{k\wedge L}/4\le S$ (`Incognita.P001.risk_tcOnGrid_eq`). Then, as for the first claim, the change of measure is at the fixed clock $S$, not at the commitment clock: $\E[\Phi(\mu c+B_c)]$ is the mean of $\Phi(B_c)$ under $P$ tilted by $\mu B_S$ (`Incognita.P001.integral_drift_eq_tilted`, Tau Ceti's Girsanov theorem and Wiener measure), and `Incognita.P001.hasDerivAt_two_mul_integral_drift` bounds the derivative by `hasDerivAt_integral_tilted` and `abs_integral_mul_sub_le`, instead of the paper's Cauchy–Schwarz and the Gaussian tails of $\sup_{s\le S}|B_s|$. The hypothesis $b>0$ is not used |
| lem:K2-lip | proved | Incognita.P001.twoArm_tc_lipschitz_batched | second claim, version 3 ($4SN\in\mathbb N$): `twoArm_tc_lipschitz_batched_v2` through `TwoArm.tcBatchedEnd_eq_tcBatched` |
| lem:K2-gauss | definition | Incognita.StochasticBandits.TwoArm.obsLikelihood, Incognita.StochasticBandits.TwoArm.meanPrior, Incognita.StochasticBandits.TwoArm.statU, Incognita.StochasticBandits.TwoArm.noiseStat, Incognita.StochasticBandits.TwoArm.obsSigma, Incognita.StochasticBandits.TwoArm.priorLaw | new (tenth statements pull request); $\ell_h(o)$, $\pi_\lambda$, $U^\lambda(o)$, $N(o)$, $\mathcal K_o$ and $\mathbb P_v$ ($\mathbb Q=\mathbb P_0$), on a strong model with two arms `Fin 2`, in `Incognita/StochasticBandits/TwoArmData.lean`; $I^\lambda$ is `TwoArm.infoClock` |
| def:K2-prior | definition | Incognita.StochasticBandits.TwoArm.twoPointPrior | new (tenth statements pull request); $\Pi_{\lambda,d}$; $B^\flat(\Pi)$ is written inline as `⨅ π (_ : π.IsBatched), ∫⁻ h, π.risk P U Y h ∂Π` |
| lem:K2-gauss | frozen | Incognita.Statements.P001.twoArm_reduction_integral | (i), with the posterior claim |
| lem:K2-gauss | proved | Incognita.P001.twoArm_reduction_integral | (i), in `Incognita/P001/TwoArmReduction.lean`, as in the paper's Step 1: $\int e^{-am^2+bm+c}\,dm=\sqrt{\pi/a}\,e^{b^2/(4a)+c}$ (`Incognita.P001.lintegral_ofReal_exp_quadratic`), the density of $\mathcal N(0,1/\lambda)$ adding $\lambda m^2/2$ to $a$ (`Incognita.P001.exists_lintegral_obsLikelihood`). The paper's "Bayes' formula" is the Cameron–Martin formula on $\kF_o$ (`Incognita.P001.map_drift_apply_of_obsSigma`): the law of the data is $\mathrm{Unif}\otimes\mathbb W\otimes\mathbb W$ (`Incognita.P001.map_data_eq`); on each arm $y+h_k(\cdot\wedge o_k)$ has the law $e^{h_ky(o_k)-h_k^2o_k/2}\cdot\mathbb W$ (`TauCeti.map_add_mul_min_wienerMeasure`, from Tau Ceti's Girsanov theorem for a constant drift), and it agrees on $[0,o_k]$ with the drifted path, which is all an event of $\kF_o$ sees (`Incognita.P001.mem_iff_of_obsSigma`); then Tonelli's theorem (`Incognita.P001.lintegral_map_drift_meanPrior`) |
| lem:K2-gauss | frozen | Incognita.Statements.P001.twoArm_reduction_prior | (ii) |
| lem:K2-gauss | proved | Incognita.P001.twoArm_reduction_prior | (ii), in `Incognita/P001/TwoArmReductionPrior.lean`. The density is `Incognita.P001.priorLaw_eq_setLIntegral` (Step 2, first claim). For the increment, not by the paper's route (conditional law of $\kU(o')$ given $\kF_o$ identified through the martingale of likelihood ratios) but by covariances, as in Step 3: $\kQ$ is the image of $\mathcal N(0,1/\lambda)\otimes P$, under which the paths $X_k(s)=ms+W_k(s)$ form a Gaussian process (`Incognita.P001.isGaussianProcess_meanPaths`, Tau Ceti's `IndepFun.isGaussianProcess`) with $\mathrm{Cov}(X_k(s),X_l(t))=st/\lambda+\1\{k=l\}\,s\wedge t$ (`Incognita.P001.covariance_meanPaths`); $\kU(p)$ is linear in $X_1(p_1),X_2(p_2)$ and $\mathrm{Cov}(\kU(p),X_k(s))=\pm s/2$ for $s\le p_k$, whatever $p$ (`Incognita.P001.covariance_statU_meanPaths_of_le`), so the increment is uncorrelated with, hence independent of, the observed values, with variance $\kI(o')-\kI(o)$ (`Incognita.P001.covariance_statU_statU`); $\zeta$ is independent of $(m,W)$ (LML's `ProbabilityTheory.IndepFun.snd_prod`) and joins the past (Tau Ceti's `ProbabilityTheory.Indep.sup_left`) |
| lem:K2-gauss | frozen | Incognita.Statements.P001.twoArm_reduction_fixed | (iii) |
| lem:K2-gauss | proved | Incognita.P001.twoArm_reduction_fixed | (iii), in `Incognita/P001/TwoArmReductionFixed.lean`, as in the paper's Step 3: the identity is algebra on the paths (`Incognita.P001.statU_drift_eq`); the paths of the two arms form a Gaussian process (`Incognita.P001.isGaussianProcess_paths`, Tau Ceti's `iIndepFun.isGaussianProcess_prod`), hence so do the noises (`Incognita.P001.isGaussianProcess_noiseStat`); $\mathrm{Cov}(N(a),N(p))=\Id(p)$ for $p\le a$, $t(p)>0$ (`Incognita.P001.covariance_noiseStat_of_le`); uncorrelated jointly Gaussian variables are independent (Mathlib's `IsGaussianProcess.indepFun_of_covariance_eq_zero`, `Incognita.P001.indepFun_noiseStat_sub`); the law of the increment by `HasGaussianLaw.map_eq_gaussianReal`, mean $0$ (`Incognita.P001.integral_noiseStat`) and variance $\Id(o')-2\Id(o)+\Id(o)$ |
| lem:K2-cost | frozen | Incognita.Statements.P001.twoArm_cost | both identities |
| lem:K2-cost | proved | Incognita.P001.twoArm_cost | in `Incognita/P001/TwoArmReduction.lean`, as in the paper, from the density of $\kP{v}$ with respect to $\kQ$ on $\kF_o$, the first claim of `lem:K2-gauss`(ii) (`Incognita.P001.priorLaw_eq_setLIntegral`: by Step 1, $\kP{v}=C_\lambda(o)e^{2v\kU(o)-2v^2\kI(o)}\cdot\mathbb Q^0$ on $\kF_o$ (`Incognita.P001.priorLaw_apply_of_obsSigma`), and $\kQ=C_\lambda(o)\cdot\mathbb Q^0$ there, `Incognita.P001.lintegral_priorLaw_zero`). The hypothesis $d>0$ is not used |
| lem:K2-box | frozen | Incognita.Statements.P001.twoArm_box_prior | |
| lem:K2-box | proved | Incognita.P001.twoArm_box_prior | in `Incognita/P001/TwoArmBoxPrior.lean` (the former Exploration draft), as in the paper: $\int r(\pi,h)\Pi_{\lambda,d}(dh)\le\sup_{h\in H_M}r(\pi,h)+2d\,\mathcal N(0,1/\lambda)(\lvert m\rvert>M-d)$ for every discrete policy (`Incognita.P001.lintegral_risk_twoPointPrior_le`: the gap is $2d$ on the support, `Incognita.P001.risk_le_ofReal_spread`), hence $B^\flat(\Pi_{\lambda,d})\le\sup_MV^\flat([-M,M]^2)$ with $M=n+d$ (`Incognita.P001.bayes_twoPointPrior_le_iSup_batchedValueOn`); the last line, $\sup_MV^\flat([-M,M]^2)=V_2$, is `four_batched`. The hypothesis $\lambda>0$ is not used |
| prop:K2-relax | proved | Incognita.P001.twoArm_relaxation | in `Incognita/P001/TwoArmRelaxation.lean`, as in the paper, for every discrete policy (the proof does not use that $\pi$ is batched): `Incognita.P001.revealValue_le_lintegral_risk`, then `twoArm_box_prior`. Step 3, first line: $\int r(\pi,h)\Pi_{\lambda,d}(dh)=\frac12\E_{\kP{-d}}[2d\tau_1(1)]+\frac12\E_{\kP{+d}}[2d\tau_2(1)]$ (`Incognita.P001.lintegral_risk_twoPointPrior_eq`). Step 1: the steps of the lattice path are written with the event $H_{ba}=\{\exists s,\ b\varepsilon\le\tau_2(s),\ \tau_1(s)<a\varepsilon\}$ (block $b$ of arm 2 completed before block $a$ of arm 1, ties to arm 1): right step from $(a,b)$ (the paper's $(a-1,b-1)$) on $\{a\varepsilon\le\tau_1(1)\}\setminus H_{ba}$ and ($b=1$ or $H_{b-1,a}$), up step on $H_{ba}$ and ($a=1$ or not $H_{b,a-1}$); a visited state below the diagonal $n+1$ is left by one step, and a state is reached from one side only (`Incognita.P001.step_of_visit`, `Incognita.P001.not_right_and_up`; erratum E4). Step 2, in `Incognita/P001/TwoArmRelaxPath.lean`: while the allocation of a discrete policy is in the box $B_o$ it has read the arms only on $[0,o_k]$ (`Incognita.P001.alloc_congr_of_le`), so the first passages are invariant under stopping the paths at $o$ and lie in $\kF_o$ (`Incognita.P001.measurableSet_obsSigma_hit`, `Incognita.P001.measurableSet_obsSigma_reach`). Step 3: each completed block is one step (`Incognita.P001.right_unique`, `Incognita.P001.up_unique`, `Incognita.P001.sum_sum_ite_le`) and the cost identity is the density of `lem:K2-gauss`(ii). Step 4, in `Incognita/P001/TwoArmRelaxLattice.lean`: the backward induction on the diagonals, written as sums over a diagonal (`Incognita.P001.revealValue_le_cost`), the conditional expectation being the freezing of the independent Gaussian increment (`Incognita.P001.setLIntegral_comp_add_indep`) |
| def:K2-rec | definition | Incognita.StochasticBandits.TwoArm.bayesRec, Incognita.StochasticBandits.TwoArm.bayesStep1, Incognita.StochasticBandits.TwoArm.bayesStep2, Incognita.StochasticBandits.TwoArm.bayesRiskEps | new (eleventh statements pull request); $R_{ij}$ (the recursion `revealAux` with $\lambda=0$, stopped on the diagonal $i+j=n$), the two terms of its minimum, $B_\varepsilon(d)$, in `Incognita/StochasticBandits/TwoArmPolicies.lean` |
| def:K2-rec | definition | Incognita.StochasticBandits.TwoArm.decisionStat, Incognita.StochasticBandits.TwoArm.IsLatticePolicy | new (eleventh statements pull request); $\bar U$ at a decision time of a discrete policy, and the class $\Pi_\varepsilon$ as a property of a `DiscretePolicy (Fin 2)` |
| lem:K2-dp | definition | Incognita.StochasticBandits.TwoArm.IsBayesLatticePolicy | new (eleventh statements pull request); the decisions of the Bayes policy of the lemma |
| def:K2-tc | definition | Incognita.StochasticBandits.TwoArm.balancedStat, Incognita.StochasticBandits.TwoArm.tcStop, Incognita.StochasticBandits.TwoArm.tcArm, Incognita.StochasticBandits.TwoArm.tcAlloc, Incognita.StochasticBandits.TwoArm.tcRun, Incognita.StochasticBandits.TwoArm.tcPolicyRisk | new (eleventh statements pull request); the policy $\mathrm{TC}(b,S)$: $\bar U_s$ under balanced sampling (`statU 0` at $(2s,2s)$, `balancedStat_eq_statU`), $H\wedge S$ (by `tcClock`), the committed arm, $\tau$, the run $(X,\tau)$, and its risk $r(\mathrm{TC}(b,S),h)$ on a strong model |
| def:K2-tc | definition | Incognita.StochasticBandits.TwoArm.tcState, Incognita.StochasticBandits.TwoArm.tcVec, Incognita.StochasticBandits.TwoArm.tcBatchStat, Incognita.StochasticBandits.TwoArm.tcBatched | new (eleventh statements pull request); the batched policy $\mathrm{TC}_\delta(b,S)$, $\delta=1/N$, a `DiscretePolicy (Fin 2)` on the uniform grid, with its state, proportions and the statistic read at the batch ends; version 3 of the paper ($4S/\delta\in\mathbb N$) |
| def:K2-tc | definition | Incognita.StochasticBandits.LimitGame.TimeGrid.ofFinset, Incognita.StochasticBandits.TwoArm.tcGridStat, Incognita.StochasticBandits.TwoArm.tcOnGrid, Incognita.StochasticBandits.TwoArm.tcEndTime, Incognita.StochasticBandits.TwoArm.tcGridSet, Incognita.StochasticBandits.TwoArm.tcGrid, Incognita.StochasticBandits.TwoArm.tcEndIndex, Incognita.StochasticBandits.TwoArm.tcBatchedEnd | new (twelfth statements pull request, erratum E2); the batched policy $\mathrm{TC}_\delta(b,S)$ of version 4, $\delta=1/N$: decision times $j/N$, $j\le N$, and $4S$, test until the batch end $4S$ |
| lem:K2-dp | frozen | Incognita.Statements.P001.twoArm_bayes_recursion | the value of the minimum, the existence of the Bayes policy in $\Pi_\varepsilon$, and its Bayes risk $B_\varepsilon(d)$ |
| lem:K2-dp | lemma | Incognita.P001.bayesRec_le_cost, Incognita.P001.bayesRec_eq_cost, Incognita.P001.setLIntegral_exp_diff_eq, Incognita.P001.map_noiseStat | Steps 2 and 3 of the paper's proof, before the policies. Step 3 (`Incognita/P001/TwoArmBayesLattice.lean`): on an abstract probability space, a lattice path from $(1,1)$ whose steps from the states $a+b<n$ are measurable for σ-algebras $F_{ab}$ along which a statistic $S_{ab}$ has independent increments of laws $\mathcal N(0,\bar I_{a+1,b}-\bar I_{ab})$, $\mathcal N(0,\bar I_{a,b+1}-\bar I_{ab})$ pays $\sum\varepsilon(\int_{R_{ab}}g_1+\int_{A_{ab}}g_2)\ge\E[R_{11}(S_{11})]$ (`bayesRec_le_cost`), with equality when the steps follow the minimizing option (`bayesRec_eq_cost`); as `revealValue_le_cost` of `prop:K2-relax`, the conditional expectation being the freezing of the Gaussian increment, with $R_{ij}$ continuous and bounded by $d$ for $\lambda=0$ (`continuous_bayesRec`, `bayesRec_le`). Step 2 (`Incognita/P001/TwoArmBayesChange.lean`), at $m=0$: on the events of $\sigma(N(p):p\le o,\ t(p)>0)$ the Cameron–Martin density $e^{vD(o)-v^2t(o)/2}$, $D(o)=W_1(o_1)-W_2(o_2)$, of `map_drift_apply_of_obsSigma` integrates as $e^{2vN(o)-2v^2\bar I(o)}$ (`setLIntegral_exp_diff_eq`), since $D(o)-2N(o)$ is independent of these noises (`indep_diff_noiseStat`: $\mathrm{Cov}(D(o),N(p))=2\bar I(p)$ for $p\le o$) with law $\mathcal N(0,t(o)-4\bar I(o))$ (`map_diff_noiseStat`) |
| lem:K2-dp | proved | Incognita.P001.twoArm_bayes_recursion | in `Incognita/P001/TwoArmBayesPolicy.lean`, as in the paper. Step 1 (`Incognita/P001/TwoArmLatticePath.lean`): at $t_i$, $i\ge1$, the allocation of $\pi\in\Pi_\varepsilon$ is a lattice point $(a\varepsilon,b\varepsilon)$, $a+b=i+1$ (`Incognita.P001.exists_latticePoint`), and the run up to a visit of $o=(a\varepsilon,b\varepsilon)$, the decision there included, reads the paths only through the values of $\Ud$ at the lattice points $\le o$ (`Incognita.P001.latticeRun_congr`), which do not depend on $m$. So the visit of $o$ followed by a block on $l$ is in $\kF_o$ (`Incognita.P001.measurableSet_obsSigma_latticeStep`) and in $\sigma(N(p):p\le o,\ t(p)>0)$ (`Incognita.P001.measurableSet_noise_of_congr`: the paths up to $o$ with the common drift $y_2(o_2)/o_2$ removed have the same $\Ud$ and are functions of these noises). Steps 2 and 3 (`Incognita/P001/TwoArmLatticeRisk.lean`), for a fixed value of $\zeta$: the law of a step under $(m+v,m-v)$ (`Incognita.P001.measure_latticeStep_eq`), the Bayes risk as the cost of the lattice path (`Incognita.P001.half_lintegral_loss_eq`), the backward induction (`Incognita.P001.bayesRiskEps_le_latticeCost`); $\zeta$ is then averaged (`Incognita.P001.bayesRiskEps_le_risk`, with `Incognita.P001.risk_eq_lintegral_lintegral`). The Bayes policy exists in $\Pi_\varepsilon$ (`Incognita.P001.exists_isLatticePolicy`): it recomputes its lattice point from its earlier decisions (`Incognita.P001.exists_latticeState`) |
| lem:K2-rho | frozen | Incognita.Statements.P001.twoArm_tc_risk | formula `(eq:K2-rho)` for $r(\mathrm{TC}(b,S),h)$ and $r_{\mathrm{TC}}(-v)=r_{\mathrm{TC}}(v)$ |
| lem:K2-rho | proved | Incognita.P001.twoArm_tc_risk | in `Incognita/P001/TwoArmRisk.lean`, as in the paper: on the model, $\Ud_s=2vs+B_s$ with $B_s=(W_1(2s)-W_2(2s))/2$ (`Incognita.P001.balancedStat_drift`, `Incognita.P001.tcStop_drift`), a pre-Brownian motion (`Incognita.P001.isPreBrownianReal_balanced`, from the joint Gaussianity of the paths and $\mathrm{Cov}(B_s,B_t)=s\wedge t$); the loss of the run is $2v[2c+\1\{\Ud_c<0\}(1-4c)]$, $c=\kH\wedge S$ (`Incognita.P001.loss_tcRun`), and pathwise a wrong commitment is a wrong exit or a wrong end (`Incognita.P001.tcCommit_eq`), whence the formula (`Incognita.P001.integral_tcLoss`, with the measurability of the clock and of $\Ud_c$ for continuous paths, `Incognita.P001.measurable_tcClock`, `Incognita.P001.measurable_tcValue`). The paper's "whatever $B$" is a step of its own: the formula depends only on the law of $B$ (`Incognita.P001.tcRisk_eq_of_isPreBrownianReal`: the law in $C(\mathbb R_{\ge0},\mathbb R)$ of a pre-Brownian motion with continuous paths is Tau Ceti's `wienerMeasure`, `IsPreBrownianReal.map_eq_wienerMeasure`). Symmetry: under $(m-v,m+v)$ the statistic is $-(2vs+(-B)_s)$ and the commitment differs from the formula's only on $\{\Ud_S=0\}$, a null event (`Incognita.P001.tcPolicyRisk_swap_eq`, `Incognita.P001.ae_tcValue_ne_zero`) |
| lem:K2-conv | frozen | Incognita.Statements.P001.twoArm_tc_batched | the uniform convergence, $V^\flat([-M,M]^2)\le\sup_vr_{\mathrm{TC}}(v)$ and $V_2\le\sup_vr_{\mathrm{TC}}(v)$; for every $S\in(0,\frac14]$, see erratum E2; version 3 of `def:K2-tc`, a special case of `twoArm_tc_batched_v2` (not superseded: still to prove) |
| lem:K2-conv | frozen | Incognita.Statements.P001.twoArm_tc_batched_v2 | version 4 (erratum E2): the same three claims for $\mathrm{TC}_\delta(b,S)$ of version 4 (`TwoArm.tcBatchedEnd`), the limit along every $\delta=1/N$, $N\ge1$ (twelfth statements pull request) |
| lem:K2-conv | proved | Incognita.P001.twoArm_tc_batched_v2 | in `Incognita/P001/TwoArmBatched.lean`, as in the paper. Step 1: the batched worse-arm time telescopes at its first stopping index $k\in\{1,\dots,L\}$ to $t_k/2+\1\{z_k<0\}(1-t_k)$ (`Incognita.P001.tcWorseTime_eq_of_first_stop`); immediate crossing of $\pm b$ (`Incognita.P001.ae_immediate_crossing`) is proved directly by ruling out one-sided local maxima equal to $b$ on rational intervals $[q_0,q_1]$ via independent increments (`IsPreBrownianReal.indepFun_shift`, `Incognita.P001.ae_iSup_interval_ne`, `Incognita.P001.ae_no_oneSided_touch`), yielding pathwise convergence (`Incognita.P001.tendsto_tcWorseTime_path`) and pointwise risk convergence by dominated convergence (`Incognita.P001.tendsto_risk_tcBatchedEnd`). Step 2: symmetry and $m$-independence (`Incognita.P001.risk_tcOnGrid_swap_eq`, `Incognita.P001.tcPolicyRisk_eq_abs`, `Incognita.P001.risk_tcBatchedEnd_eq_abs`) reduce to $[0,M]$, where `twoArm_tc_lipschitz` and `twoArm_tc_lipschitz_batched_v2` give uniform Lipschitzness (`Incognita.P001.abs_sub_le_of_hasDerivWithinAt`) and uniform convergence via a finite grid (`Incognita.P001.tendstoUniform_tcBatchedEnd`). Step 3: $V^\flat([-M,M]^2)\le\sup_v r_{\mathrm{TC}}(v)$ (`Incognita.P001.batchedValueOn_box_le_tcPolicyRisk`), and $V_2\le\sup_v r_{\mathrm{TC}}(v)$ from $V_K(H)\le V^\flat(H)$ (`Incognita.P001.valueOn_le_batchedValueOn`, via `discrete_isLimitPolicy` and `discrete_likelihood`) and `four_local`, without needing `four_batched` |
| lem:K2-conv | proved | Incognita.P001.twoArm_tc_batched | version 3 ($4SN\in\mathbb N$): `twoArm_tc_batched_v2` through `TwoArm.tcBatchedEnd_eq_tcBatched` |
| cite:GMS19-Lemma1, cite:LS19-Thm6.1 | cited | (added by prove) | |

Checks of the definitions (AGENTS.md §6.4), proved in this pull request:

- `Incognita/StochasticBandits/Minimax.lean`: `minimaxRegret_singleton`,
  `ofReal_le_minimaxRegret_gaussian` (the lower bound $\frac1{16}\sqrt{(K-1)T}$ of [LS, Theorem
  15.2] from LMLExplore), `minimaxRegret_gaussian_ne_zero`; `gaussianReal_mem_subGaussClass`,
  `unitLaws_subset_subGaussClass`, `dirac_not_mem_subGaussClass`; `regularR1_subGaussClass`,
  `not_regularR1_dirac`, `containsPerturbations_univ`, `not_regularR2_dirac`, `isRegular_gaussian`
  (the Gaussian laws with means in $[a,b]$ and variance at most $\bar\sigma^2$),
  `isRegular_unitLaws` (the laws on $[0,1]$, with $\bar\sigma=\frac12$).
- `Incognita/StochasticBandits/LimitGameChecks.lean`: `singleArm_mem_allocations`,
  `uniform_mem_allocations`, `zero_not_mem_allocations`; `isLimitPolicy_singleArmPolicy`,
  `IsLimitPolicy.integral_sq_eq`, `not_isLimitPolicy_dirac`; `risk_zero`, `risk_singleArmPolicy`;
  `value_eq_valueOn_univ`, `valueOn_mono`, `bayesValue_dirac`, `localValue_le_value`,
  `valueOn_singleton_zero`; for `lem:g-act`, `measurable_shiftMap`, `measurable_relabelMap`
  (`translate` and `relabel` are images by measurable maps, not junk values), `translate_zero`,
  `relabel_one` (the identities), `risk_translate`, `risk_relabel` (known cases, `lem:g-act`(i),
  (ii): $r(\mathcal T_c Q,h)=r(Q,h-c\mathbf 1)$, which pins the signs of `translate`, and
  $r(\mathcal P_e Q,h)=r(Q,h\circ e^{-1})$).
- `Incognita/StochasticBandits/MinimaxConstants.lean` (`def:kappa`): `uStar_pos`, `exp_uStar`,
  `eq_uStar_of_exp_eq` ($u^\star$ is the unique positive root of $e^u=1+2u$, so the infimum that
  defines it is not a junk value), `one_lt_uStar`, `uStar_lt_two`; `kappa_pos`, `kappa_lt_one`,
  `kappa_eq` (the paper's second formula $\kappa=\sqrt2(1-e^{-u^\star})/\sqrt{u^\star}$);
  `lambdaK_two` ($\lambda_2=\frac14$, as in the paper), `lambdaK_pos`.
- `Incognita/P001/Witnesses.lean`: the joint satisfiability `Incognita.P001.<name>_satisfiable`
  of each frozen statement (two arms, `Bool`; the laws on $[0,1]$, regular with variance
  $\frac12$; a nonempty compact box; $T=4\ge2u^\star$; for `cor:examples`, $[a,b]=[0,1]$,
  $\bar\sigma=1$, $M=1$, $T=4$; for `lem:g-V`, $f=0$ and constant sequences; for
  `lem:g-compact`(i), the Dirac mass at $(0,t e_1)$; $H=\{0\}$ and $\Pi=\delta_0$ for
  `lem:g-min`). The three statements of `lem:g-like` assume a limit policy: their witness
  `limitPolicy_of_brownian` is conditional on a Brownian motion, as `isLimitPolicy_singleArmPolicy`
  (Modelling decisions, Witnesses of the limit game).
- `Incognita/StochasticBandits/LimitGameDuplication.lean` (the map $J$ of `lem:g-act`(iii)):
  `dupMap_fst_apply`, `dupMap_snd_apply` (known case: the coordinates of $J$ are the paper's),
  `continuous_dupPath`, `measurable_dupMap` (`Q'.map (dupMap α k₀)` is the image measure $J_\#Q'$,
  not a junk value).
- `Incognita/P001/Witnesses.lean`, for the fourth statements pull request: `act_relabel`, `act_dup`
  (a limit policy on the three arms `Option Bool`), `act_mixture` (`Θ = Unit`, a constant family,
  `λ = δ_()`) and `huntStein_average` assume a limit policy: their witnesses are conditional on a
  Brownian motion, as above; `act_translate`: two arms; `embed_gaussian`: $T=1$, $\mu_0=0$,
  $\sigma=1$; `local_gaussian_lower`, `local_gaussian_tendsto`: $H=\{0\}$ (compact), $T=1$;
  `local_gaussian`: $M=1$; `gaussian_box_fixed_variance`: $[a,b]=[0,1]$, $\bar\sigma=1$, $M=1$,
  $T=4$.
- `Incognita/P001/Witnesses.lean`, for the fifth statements pull request: `transfer_expFamily`:
  two arms, $\varrho=\mathcal N(0,1)$ (natural parameter space $\mathbb R$, not a.e. constant),
  $\theta_0=0$, $\beta=1$, $S=\{\mathbf 1\}$ ($H=1$); `transfer_perturbation`: two arms,
  $\nu_0=\frac12(\delta_0+\delta_1)$, $g=\pm1$ ($g(1)=1$, $g(x)=-1$ otherwise; $\int g\,d\nu_0=0$,
  $I=1$, $\dot m=\frac12$), $S=\{\mathbf 1\}$. The other hypotheses of both are defining equations.
  `staircase_properties`: two arms, $T=1$, $\ell_0=1$. `skorokhod_embedding` and `timechange_errors`
  are satisfiable given a Brownian motion with continuous paths and measurable coordinates on some
  $(\Omega_1,P_1)$ (Mathlib does not construct one, as for `limitPolicy_of_brownian`): on
  $\Omega_1\times\mathbb R^{\mathbb N}$ with $P_1\otimes U^{\otimes\mathbb N}$ ($U$ uniform on $[0,1]$) the
  coordinates give the independent uniform variables (`skorokhod_setting_of_brownian`), $\bar\nu=\mathcal N(0,1)$
  (`gaussianReal_moments`), and for `timechange_errors` the deterministic times $\rho_j=j$ have every
  property that `lem:skor` asserts (independent increments of $B$, `B(1) ∼ 𝒩(0, 1)`,
  $\E\rho_1^2=1\le\bar v$).
- `Incognita/StochasticBandits/LimitGameStaircase.lean`: `staircase_of_forall_eq_zero` (known case:
  all rounds of length $0$ give $\Gamma(t)=t\,e_{\alpha_{T+1}}$), `staircase_of_lt` (known case:
  during the first round $\Gamma(t)=t\,e_{\alpha_1}$), `staircase_eq_singleArm` and
  `staircase_const_eq_singleArm` (known cases: when every round has length $0$, or when the arm
  sequence is constant, the restriction to $[0,1]$ agrees with `LimitGame.singleArm`).
- `Incognita/StochasticBandits/TwoArmScheme.lean` (Appendix `sec:K2-scheme`): `infoClock_zero`
  (known case: $I^0(o)=o_1o_2/t(o)$, the statistic $\bar I$ of Section `sec:two`),
  `revealRec_of_add_eq` (known case: $\Psi_{ab}=0$ on the diagonal $a+b=n+1$), `hat_zero`,
  `hat_self` ($\chi(0)=1$, $\chi(h)=0$), `minorantVec_of_add_eq` and
  `minorantVec_zero_eq_stepMap` (known case: with margin $0$ the vectors of Definition `def:K2-inf`
  are the images of the next ones by $\mathcal S_{ab}$, so they form a certificate of
  `lem:K2-step`(b); the witness of `twoArm_certificate`).
- `Incognita/StochasticBandits/TwoArmTest.lean` (Appendix `sec:K2-upper`): `tcRisk_zero`
  ($r_{\mathrm{TC}}(0)=0$), `tcClock_le` ($H\wedge S\le S$), `tcClock_eq_zero` (the test stops at
  once when $|U_0|\ge b$).
- `Incognita/P001/Witnesses.lean`, for the sixth statements pull request: the hypotheses of
  `twoArm_majorant`, `twoArm_semiconcave`, `twoArm_step_monotone`, `twoArm_certificate`,
  `twoArm_minorant_exact` are numerical ($d=\lambda=1$, $n=2$, $(a,b)=(1,1)$, $h=u_{\max}=1$, $N=2$,
  $\delta=0$; the certificate is the output of the scheme with margin $0$); `twoArm_tc_series`,
  `twoArm_tc_tail`, `twoArm_tc_cell`, `twoArm_tc_lipschitz` are satisfiable given a Brownian motion
  with measurable coordinates and continuous paths (as `skorokhod_embedding`), with the paper's
  $(b,S)=(0.30,0.21)$, $v=0$, $J=1$.
- `Incognita/StochasticBandits/LimitGameStrongChecks.lean` (`def:g-pol`, seventh statements pull
  request): `DiscretePolicy.measurable_run` and `DiscretePolicy.law_apply` ($(X,\tau)$ is a Borel
  function of $(u,y)$, so $Q^\pi$ is the image measure, not the junk value of `Measure.map`);
  `DiscretePolicy.constant` (witness: one cell, the time split equally),
  `isBatchedContinuous_constant`, `alloc_constant` (known case: $\tau(t)=t\,(1/K,\dots,1/K)$);
  `isStrongModel_of_brownian` (witness: a strong model on $\mathbb R\times\Omega_1^\alpha$ with
  $\mathrm{Leb}|_{[0,1]}\otimes P_1^{\otimes\alpha}$, given one Brownian motion with continuous paths and
  measurable coordinates on some $(\Omega_1,P_1)$).
- `Incognita/P001/Witnesses.lean`, for the seventh statements pull request: two arms, the strong
  model of `isStrongModel_of_brownian` (given a Brownian motion), the constant policy;
  `discrete_dense`, `batched_dense`: also a limit policy, from the same Brownian motion relative to
  a filtration (`limitPolicy_of_brownian`); `batched_continuous_values`: $H=\{0\}$, $\Pi=\delta_0$.
  For the planned `realize_discrete`, a witness was checked in this session: given also a
  two-dimensional Brownian motion relative to a filtration on $[0,1]$ (the statement's hypotheses
  on $B$; Mathlib does not construct one), the grid $\{0,1\}$, $p=(\frac12,\frac12)$,
  $\tau(t)=t/2$, $X=\sqrt{1/2}\,B$.
- `Incognita/StochasticBandits/LimitGameStrongChecks.lean` (eighth statements pull request):
  known cases `restartPath_zero`, `TimeGrid.cellPath_zero`, `TimeGrid.cellPath_one`,
  `scaledDriftPath_zero`.
- `Incognita/StochasticBandits/LimitGameSim.lean` (`def:lowsim`, eighth statements pull request):
  known cases `armFiltration_eq` ($\mathcal G^k_u=\sigma(U)\vee\bigvee_{v\le u}\sigma(Y_k(v))$),
  `simAlloc_of_marks_zero` and `simAlloc_of_not_finite` (both give `singleArm α k₀`).
- `Incognita/P001/Witnesses.lean`, for the eighth statements pull request: two arms (`Bool`),
  strong model from `isStrongModel_of_brownian` (given a Brownian motion): `discrete_cell_law`
  (constant policy, cell `0`), `four_batched`, `local_gaussian_lower_batched` ($H=\{0\}$, $T=1$),
  `embed_gaussian_batched` ($T=1$, $\mu_0=0$, $\sigma=1$), `simulated_isLimitPolicy` ($T=1$,
  constant learner, zero marks, zero reward/randomization maps); `usual_augmentation` (Dirac
  probability on `Omega Bool`, zero process: no Brownian motion needed); `realize_discrete`
  (two-dimensional filtered Brownian motion on $\Omega_1\times\Omega_1$ built from one filtered
  Brownian motion `W` on $\Omega_1$, grid $\{0,1\}$, $p=(\frac12,\frac12)$, $\tau(t)=t/2$,
  $X=\sqrt{1/2}\,B$).
- `Incognita/ForTauCeti/Probability/BrownianMotion/Martingale.lean`: the martingales $W$ and
  $W_t^2-t$ of a filtered Brownian motion (Tau Ceti's `IsFilteredPreBrownianReal`), used by the
  witness of `IsLimitPolicy`.
- `Incognita/StochasticBandits/ScreenCore.lean` (`def:sc`, Stage 1, ninth statements pull
  request): known cases `active_zero` ($S_0=[K]$), `active_of_const` and `pulls_of_const` (equal
  rewards eliminate no arm, so $n_k=N$), `excess_const` (a constant sequence equal to its mean has
  excess $0$); exclusions `excess_pos_of_lt` (a first deviation larger than $\rho_1$ gives a
  positive excess) and `not_mem_active_one` (an arm worse than another by more than $2\rho_1$ after
  one pull is eliminated in the first cycle).
- `Incognita/StochasticBandits/LimitGameVariance.lean` (`def:u-batched`, ninth statements pull
  request): witness `DiscretePolicy.isPathContinuous_constant`; known cases `varDrift_one`,
  `DiscretePolicy.riskVar_one` ($r(\pi,h;\mathbf 1)=r(\pi,h)$, the paper's definition of
  $r(\pi,h)$) and `DiscretePolicy.riskVar_zero` ($r(\pi,0;v)=0$); relations
  `DiscretePolicy.IsBatchedContinuous.isPathContinuous` (a batched policy with rules continuous in
  the grid values is continuous in the path) and `scaledDriftPath_eq_varDrift` (the paths of
  `lem:g-disc` are `varDrift` with drifts $b_kh_k$ and variances $b_k$).
- `Incognita/P001/Witnesses.lean`, for the ninth statements pull request: `screen_deviation` (the
  constant sequence $0$ on the one-point space, $\mu=0$, $\sigma_p=1$, $A=1$, $N=1$; independence
  of constants, `iIndepFun_zero_dirac_unit`), `variance_estimate` ($[a,b]=[0,1]$,
  $\bar\sigma=\sigma_p=1$, $\nu=\mathcal N(0,0)=\delta_0$, $N=1$, $\eta=1$), `screen_survivors`
  and `screen_cost` (two arms `Bool` with their order, $\nu_k=\delta_0$, means $0$, $A=1$ or $A=8$,
  $N=1$; the table is arbitrary), `transfer_continuous` (the strong model of
  `isStrongModel_of_brownian`, given a Brownian motion, and the constant policy).
- `Incognita/StochasticBandits/ScreenCorePolicy.lean` (`def:sc`, `def:u-disc`, `def:regret`,
  thirteenth statements pull request): known cases `randomizedRegret_const` (a family of learners
  that ignores the randomization has the regret of its learner) and `ScreenCore.nextArm_of_eq_zero`
  (for $N=0$ the policy pulls arm $1$ at every round); `ScreenCore.measurable_nextArm_hist` (the
  action maps are measurable, so that `ScreenCore.algorithm` is an LML learner). Non-vacuity:
  `Incognita.P001.screenCore_upper_satisfiable` (two arms `Bool` enumerated by
  `Fintype.equivFin`, $[a,b]=[0,1]$, $\bar\sigma=\sigma_p=1$, $\varepsilon=1$).
- `Incognita/P001/Witnesses.lean`, for the fourteenth statements pull request:
  `four_batched_tendsto` (two arms and the strong model `isStrongModel_wienerMeasure`, on Tau Ceti's
  Wiener measure, so without a conditional hypothesis), `upper_bound_screenCore` (the class
  $\{\mathcal N(0,1),\mathcal N(1,1)\}\subset\mathcal C(0,1,1,1)$, $\varepsilon=1$) and
  `transfer_uniform` (the constant policy, $\Theta=\{((0,1),\mathbf 1)\}$, $C_3$ the third absolute
  moment of $\mathcal N(0,1)$, and for every $T\ge1$ the instance $\nu_k=\mathcal N(h_k/\sqrt T,1)$,
  $m_0=0$, $\sigma=1$: the set $\mathcal I_T$ is not empty, with two different means).
- `Incognita/StochasticBandits/TwoArmData.lean` (Appendix `sec:K2-red`, tenth statements pull
  request): `statU_zero` (known case: $U^0(o)=(Y_1(o_1)o_2-Y_2(o_2)o_1)/t(o)$, the statistic $\bar U$
  of Section `sec:two`), `obsLikelihood_zero` ($\ell_0(o)=1$), `meanPrior_of_pos`
  ($\pi_\lambda=\mathcal N(0,1/\lambda)$ for $\lambda>0$); the relations with the library
  `likelihood_eq_obsLikelihood` (at $o=\tau(1)$, $\ell_h(o)$ is `LimitGame.likelihood`),
  `noiseStat_eq_statU_zero` ($N(o)=U^0(o)$ of the same paths, $t(o)>0$) and, in
  `TwoArmDataChecks.lean`, `comap_obsSigma` ($\mathcal K_o$ pulled back to a model is
  $\mathcal G^1_{o_1}\vee\mathcal G^2_{o_2}$, the arm filtrations `LimitGame.armFiltration`).
- `Incognita/P001/Witnesses.lean`, for the tenth statements pull request: `twoArm_reduction_integral`,
  `twoArm_reduction_prior`, `twoArm_reduction_fixed`, `twoArm_cost`,
  `twoArm_box_prior`, `twoArm_relaxation`: the strong model of `isStrongModel_of_brownian` with the
  two arms `Fin 2` (given a Brownian motion), with $\lambda=d=1$, $o=o'=0$ (resp. $(1,1)$ for
  (iii), where $t(o)>0$), $E$ the whole space (in every $\mathcal K_o$), $n=2$.
- `Incognita/StochasticBandits/TwoArmPolicies.lean` (`def:K2-rec`, `def:K2-tc`, eleventh statements
  pull request): known cases `bayesRec_of_le` ($R_{ij}=0$ on the diagonal $i+j=n$),
  `bayesRec_eq_min` (below it, $R_{ij}$ is the minimum of the two terms of `def:K2-rec`),
  `latticeClock_succ_sub` ($(s^{(1)}_{ij})^2=I_{i+1,j}-I_{ij}=\varepsilon j^2/((i+j)(i+j+1))$, the
  paper's formula), `balancedStat_eq_statU` ($\bar U_s$ of balanced sampling is $\bar U=$
  `statU 0` at $o=(2s,2s)$, as `def:K2-tc` says), `tcPolicyRisk_const` (no gap, no risk), `tcAlloc_sum`
  ($\tau_1(t)+\tau_2(t)=t$), `isBatched_tcBatched` ($\mathrm{TC}_\delta(b,S)$ is a batched policy, as
  the paper says after `def:K2-tc`: its rules read only the batch-end values); `tcVec_mem_simplex`
  and the measurability lemmas `measurable_tcState`, `measurable_tcVec`, `measurable_tcBatchStat`
  (the rules of `tcBatched` are Borel, as `DiscretePolicy` requires).
- `Incognita/P001/Witnesses.lean`, for the eleventh statements pull request:
  `twoArm_bayes_recursion` ($d=1$, $n=3$), `twoArm_tc_risk` (the same Brownian motion for the
  formula, $(b,S)=(0.30,0.21)$, $v=0$), `twoArm_tc_batched` ($M=1$), `twoArm_tc_lipschitz_batched`
  ($S=\frac14$, $N=1$, $4SN=1$): the strong model of `isStrongModel_of_brownian` with arms `Fin 2`
  (given a Brownian motion).
- `Incognita/StochasticBandits/TwoArmGridTest.lean` (`def:K2-tc` of version 4, twelfth statements
  pull request): known cases `range_ofFinset_t` (the decision times of `TimeGrid.ofFinset s` are the
  points of `s`), `ofFinset_t_card_filter_lt` (a point $x\in s$ is the time of index
  $\#\{y\in s:y<x\}$), `coe_tcEndTime` ($4S$ for $S\le\frac14$), `zero_mem_tcGridSet`,
  `one_mem_tcGridSet`, `tcEndTime_mem_range_tcGrid` ($4S$ is a decision time of
  $\mathrm{TC}_\delta(b,S)$ for every $N\ge1$), `tcGrid_t_tcEndIndex` (the test ends at the batch end
  of index `tcEndIndex S N`, which is the time $4S$), `isBatched_tcOnGrid` and
  `isBatched_tcBatchedEnd` (the policy is batched, as the paper says after `def:K2-tc`), and
  `tcBatched_eq_tcOnGrid` (the policy `tcBatched` of version 3 is `tcOnGrid` on the uniform grid,
  by `rfl`). The case $4SN=L\in\mathbb N$ ($S\le\frac14$), where the paper says the two versions
  coincide: `TimeGrid.ofFinset_eq_of_range` (the grid of the set of decision times of a grid $g$ is
  $g$, by `Finset.orderEmbOfFin_unique`), `tcGrid_eq_uniform` (`tcGrid S N` is the uniform grid),
  `tcEndIndex_eq` and `tcEndIndex_eq_floor` (the index of $4S$ is $L=\lfloor4SN\rfloor$),
  `tcBatchedEnd_eq_tcBatched` (`tcBatchedEnd b S N = tcBatched b S N`) and
  `risk_tcBatchedEnd_eq_risk_tcBatched` (the same risks).
- `Incognita/P001/Witnesses.lean`, for the twelfth statements pull request: `twoArm_tc_batched_v2`
  ($b=0.3$, $S=0.21$, $M=1$), `twoArm_tc_lipschitz_batched_v2` ($b=0.3$, $S=0.21$, $N=1$, so
  $4SN=0.84\notin\mathbb N$: the grid is $0,0.84,1$): the strong model of
  `isStrongModel_of_brownian` with arms `Fin 2` (given a Brownian motion).

## Modelling decisions

- **Arms.** A finite type `α` with `[Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]`, and `[Nontrivial α]` for $K\ge2$, as the roadmap pins. The paper
  enumerates the arms because its policies break ties by the smallest index; no frozen statement
  involves a policy of the paper, and the values do not depend on the enumeration
  ([INC-P001, Proposition `prop:four`(c)]). $\mathbb R^K$ is `α → ℝ`. The planned monotonicity
  $V_K\le V_{K+1}$ is `value α ≤ value (Option α)`.
- **Rounds.** LML's rounds `0, …, T - 1`; the paper's $N_k(T)$ counts the pulls in rounds
  $1,\dots,T$: the same quantity.
- **Learners and the minimax regret.** A horizon-dependent policy $(\pi_T)_T$ is evaluated at
  horizon $T$ by $\pi_T$ only, so $R^\star(T)=\inf_\pi\sup_\nu R_T(\pi,\nu)$ at a fixed $T$ is an
  infimum over single LML learners `Algorithm Unit α ℝ`. An LML learner draws each action from a
  kernel of the history (past actions and rewards): by Kuhn's theorem (the history recalls the
  learner's own actions), these behavioural policies give the same laws of the interaction as the
  policies with an external randomization $U$ of the paper, so the infimum is the same.
  `minimaxRegret E T` is in `ℝ≥0∞`, `⨅ alg, ⨆ ν ∈ E, ⨆ (_ : IsMarkovKernel ν), ofReal R_T`; the
  regret is bounded (finitely many arms), so its Bochner integral is the expectation. $R_T$ is
  LML's `regret`, $\sum_{s<T}\Delta_{A_s}$, whose expectation is $\sum_k\Delta_k\mathbb E N_k(T)$.
- **Classes.** A class of laws is a `Set (Measure ℝ)`; $\mathcal C^K$ is P007's
  `productClass fun _ ↦ C`. Means are Bochner integrals `∫ x, x ∂ν`; variances are `evariance id ν`
  in `[0, ∞]` (so that "variance at least $\sigma_0^2$" also holds for an infinite variance, which
  Case 3 of the proof of `thm:main`(i) allows); the sub-Gaussian condition of `def:class` is
  Mathlib's `HasSubgaussianMGF (fun x ↦ x - mean) (σ_p²).toNNReal ν`, which contains the
  integrability of $e^{\lambda(X-\mu)}$ that the inequality presupposes.
- **(R1).** `RegularR1 C σ̄ := 0 < σ̄ ∧ ∃ a b σ_p, a < b ∧ σ̄ ≤ σ_p ∧ C ⊆ subGaussClass a b σ̄ σ_p`;
  `0 < σ̄` is part of `def:class`.
- **(R2)** is read as the paper's own precise form, Definition `def:lowR2`: for every
  $\sigma_0\in(0,\bar\sigma)$ a probability $\nu_0\in\mathcal C$ with a finite mean and
  `ofReal σ₀² ≤ evariance id ν₀`, and (a) `ContainsExpFamily C ν₀` or (b)
  `ContainsPerturbations C ν₀`. The range $(0,\bar\sigma)$ of $\sigma_0$: a standard deviation is
  nonnegative, and $\sigma_0\le0$ asks nothing more (a negative $\sigma_0$ with $\sigma_0^2>\bar\sigma^2$
  would make (R2) contradict (R1), which the paper does not mean).
  - (a) The family is the tilt $\nu_\theta\propto e^{\theta x}\nu_0(dx)$ of $\nu_0$ itself, LMLExplore's
    `ν₀.expFamily id θ` (Mathlib's `Measure.tilted`); `def:lowR2`(a) writes it from any base measure
    with $\nu_{\theta_0}=\nu_0$, which is the same family reparametrized by $\theta-\theta_0$. "Natural
    parameter space contains a neighbourhood of $0$" is `0 ∈ interior (integrableExpSet id ν₀)`. The
    three intervals $(-\beta_0,\beta_0)$, $(-\beta_0,0]$, $[0,\beta_0)$ are the two sides and the one
    side. For $\theta$ outside the natural parameter space `expFamily` is a junk measure, but
    $\beta_0$ can always be shrunk into the neighbourhood, so the existential is the paper's.
  - (b) $(1+tg)\nu_0$ is `ν₀.withDensity (fun x ↦ ENNReal.ofReal (1 + t * g x))`; "bounded Borel
    $g$" is `Measurable g ∧ ∃ G, ∀ x, |g x| ≤ G`; the paper's "is a probability measure in
    $\mathcal C$ for every $|t|\le t_g$" is "is in $\mathcal C$": for $|t|\le t_g\le1/\sup|g|$ the
    density is nonnegative with integral $1$, and $t_g$ can always be shrunk.
- **The canonical space.** `Omega α := C(I, α → ℝ) × C(I, α → ℝ)` (time `I = unitInterval`), with
  Mathlib's Borel σ-algebra of the compact-open topology on each factor
  (`ContinuousMap.measurableSpace`; it is also the σ-algebra of the evaluations). The paper's
  $\Omega=C_0([0,1],\mathbb R^K)\times\mathcal A$ is the closed (`measurableSet_setOf_mem_allocations`)
  subset where $X(0)=0$ and $\tau\in\mathcal A$; a probability on $\Omega$ is a probability on
  `Omega α` carried by it (`IsLimitPolicy.ae_mem`), and the coordinate filtration restricts to the
  paper's.
- **Allocations.** `allocations α`: `∀ k, Monotone (τ · k)`, `τ 0 = 0`, `∀ t, ∑ k, τ t k = t`; the
  values in $[0,1]^K$ follow (`mem_Icc_of_mem_allocations`).
- **Filtration.** `filtration α` is Mathlib's `Filtration.natural` of the coordinates
  $(X(t),\tau(t))$: the raw filtration $\sigma((X(s),\tau(s)),s\le t)$ of `def:alloc`. The usual
  augmentation is not needed (the paper's Lemma `lem:g-UA`).
- **Limit policies.** "X is a continuous $(\mathcal F_t)$-martingale with
  $\langle X_k,X_j\rangle=\mathbf 1\{k=j\}\tau_k$" is written by the martingales that define the
  brackets: each `X_k` and each `X_k X_j - 1{k = j} τ_k` is a Mathlib `Martingale` for `filtration α`
  under `Q` (`IsLimitPolicy.martingale`, `IsLimitPolicy.martingale_mul`). This is the paper's own
  characterization, Lemma `lem:g-compact`(i) (processes $X_k$, $X_k^2-\tau_k$, $X_kX_j$ for
  $k\ne j$): the bracket of continuous local martingales is the unique continuous adapted process of
  finite variation $A$ with $MN-A$ a local martingale, $\tau$ is such a process, and the local
  martingales are true martingales because $\tau\le1$ (Burkholder–Davis–Gundy). Mathlib has no
  quadratic variation of continuous-time martingales, so this form is also the only one available.
  Paths are continuous by definition of `Omega`.
- **Risk and values.** `likelihood α h ω = exp(∑ h_k X_k(1) - (∑ h_k² τ_k(1)) / 2)`,
  `loss α h ω = ∑ (⨆ i, h i - h k) τ_k(1)`, `risk α Q h = ∫⁻ ofReal (likelihood * loss) ∂Q` in
  `ℝ≥0∞` (the integrand is nonnegative on the allocations, so this is the paper's expectation, finite
  or not). `value`, `valueOn H`, `bayesValue prior` are `⨅ Q (_ : IsLimitPolicy α Q)` of
  `⨆ h`, `⨆ h ∈ H`, `∫⁻ h, risk α Q h ∂prior`, all in `ℝ≥0∞`: the paper's infima, attained by its
  Lemma `lem:g-min` but not assumed attained here. `localValue α = ⨆ M > 0, valueOn α [-M, M]^α`
  (`Set.univ.pi fun _ ↦ Set.Icc (-M) M`).
- **Limits** are in eventual form, as the roadmap pins and the paper allows
  (Section `sec:setting`): $\lim_T R^\star(T)/\sqrt T=L$ in $[0,\infty]$ is
  `(∀ c < L, ∀ᶠ T in atTop, c * ofReal √T ≤ R⋆ T) ∧ (∀ c > L, ∀ᶠ T in atTop, R⋆ T ≤ c * ofReal √T)`
  with `c : ℝ≥0∞`, and $L=\bar\sigma V_K$ is `ENNReal.ofReal σ̄ * value α`.
- **Witnesses of the limit game.** Mathlib defines Brownian motion (`IsPreBrownianReal`,
  `IsBrownianReal`) but does not construct one, and a limit policy contains a Brownian motion
  ($\sum_k\tau_k(t)=t$). The witness `isLimitPolicy_singleArmPolicy` is therefore stated for any
  Brownian motion relative to a filtration (Tau Ceti's `IsFilteredPreBrownianReal`) with continuous
  paths starting at $0$: the policy that gives all the time to one arm. The same holds for
  `valueOn_singleton_zero` and `risk_singleArmPolicy`. The non-vacuity witnesses of the planned
  frozen statements do not need a limit policy: their hypotheses are about the classes of laws.

- **The constants of `def:kappa`.** `uStar := sInf {u | 0 < u ∧ exp u = 1 + 2u}`: the set is the
  single point of $(1,2)$ (`exists_roots_eq_singleton`), so the infimum is the paper's "positive
  root" and no junk value. `aStar := √(2 uStar)`, `kappa := 2 aStar / (1 + aStar²)`,
  `lambdaK K := exp (-(K · binEntropy (1/K)) / (K - 1))` with Mathlib's `Real.binEntropy` (natural
  logarithm, as the paper's $\mathrm h$); for $K=1$ the division by $0$ gives $\lambda_1=1$, and
  the statements use $K\ge2$ only.
- **Translations and relabellings** (`lem:g-act`). `shiftMap α c ω = (ω.1 + c • ω.2, ω.2)` is
  $\Phi_c(x,a)=(x+ca,a)$; `translate α c Q` is the image by $\Phi_c$ of
  `Q.withDensity (ofReal ∘ likelihood α (fun _ ↦ -c))`, the paper's $\ell_{-c\mathbf 1}\cdot Q$.
  `relabelMap α e ω = ((x_{e(k)})_k, (a_{e(k)})_k)` is $R_\sigma$ with $\sigma=e$, and
  `relabel α e Q = Q.map (relabelMap α e)` is $\mathcal P_\sigma Q$. They are defined for every
  measure `Q`; the paper applies them to limit policies, and the frozen statement `four_invariant`
  applies them to a limit policy only.
- **Classes of the non-asymptotic Gaussian bound.** "Unit-variance Gaussian rewards with means in
  $[0,1]$" is the class `{Q | ∃ m ∈ [0, 1], Q = gaussianReal m 1}`, the horizon `T : ℕ` is
  compared with $2u^\star(K-1)$ as a real number.
- **Finitely supported priors** (`prop:four`(a)): a probability measure on `α → ℝ` that gives mass
  $0$ to the complement of a finite set (`∃ s : Finset (α → ℝ), prior (↑s)ᶜ = 0`), the set
  $\mathcal P_f$ of the paper's proof.
- **$K+1$ arms** (`prop:four`(c)): `Option α`, the arms of `α` and one more.
- **The classes of `cor:examples`** are written inline in the statements: the laws on $[0,1]$ are
  `BatchedBandits.unitLaws` (P006); the laws on $[a,b]$ are
  `{Q | IsProbabilityMeasure Q ∧ ∀ᵐ x ∂Q, x ∈ Set.Icc a b}`, the same form; the Bernoulli laws are
  Mathlib's `bernoulliMeasure 1 0 p` (mean `p`), `p ∈ unitInterval`, and `p ≤ 1/2` for those of
  mean at most $\frac12$; the Gaussian laws $\mathcal N(\mu,\sigma^2)$, $\mu\in[a,b]$,
  $\sigma\le\bar\sigma$, are the class of the check `isRegular_gaussian`,
  `gaussianReal μ v` with `v : ℝ≥0`, `v ≤ σ̄²` (`v = 0` gives the Dirac mass, Mathlib's convention
  for $\mathcal N(\mu,0)$). The conventions $a<b$ and $\bar\sigma>0$ of `def:class` are hypotheses.
  No new definition: each class is used by one or two statements.
- **The topology of $\mathcal P(\Omega)$** (`lem:g-V`, `lem:g-compact`(iii), `lem:g-cont`,
  `lem:g-min`): Mathlib's `ProbabilityMeasure (Omega α)`, whose topology is the weak convergence
  (convergence of the integrals of bounded continuous functions), the paper's. A set or map "on
  $\mathcal W$" is a set of `ProbabilityMeasure (Omega α)`, or a `ContinuousOn` /
  `LowerSemicontinuousOn` on the set of the limit policies; the other statements use
  `Measure (Omega α)`, as `IsLimitPolicy` does.
- **Filtrations** (`lem:g-like`(a), (c)): the martingales are for the raw coordinate filtration
  `filtration α`, as in `IsLimitPolicy`; the paper works in the augmented filtration
  $(\mathcal F^Q_t)$, which gives the same martingales for the adapted continuous processes involved
  (its Lemma `lem:g-UA`). The brackets of `lem:g-like`(c) are written by martingales, as in
  `IsLimitPolicy`.
- **Moments and finiteness.** An expectation $\E_Q[\cdot]$ of a nonnegative variable with a finite
  bound is a Bochner integral together with an `Integrable` conjunct (`likelihood_moment`,
  `limitPolicy_fourth_moment`), so that the bound is not the junk value `0` of a non-integrable
  function; the second moments of `lem:g-V` are lower Lebesgue integrals in $[0,\infty]$. Risks are
  in $[0,\infty]$: "finite" is `≠ ⊤`, the uniform convergence of `lem:g-min`(i) is that of the
  real numbers `toReal` of the risks (finite on a compact `H`).
- **Mixtures** $\lambda Q+(1-\lambda)Q'$: `ENNReal.ofReal λ • Q + ENNReal.ofReal (1 - λ) • Q'`,
  $\lambda\in[0,1]$.

- **The duplication map** (`lem:g-act`(iii)): the $K+1$ arms are `Option α`, the extra arm is
  `none`, and any arm `k₀ : α` is duplicated (the paper's arm $1$; an enumeration of `α` starting
  at `k₀` gives the paper's $J$). `dupMap α k₀ ω = (dupPath α k₀ ω.1, dupPath α k₀ ω.2)` with
  `dupPath α k₀ x t k = x t (some k) + if k = k₀ then x t none else 0`; $J_\#Q'$ is
  `Q'.map (dupMap α k₀)` and $(h_1,\dots,h_K,h_1)$ is `fun o ↦ o.elim (h k₀) h`.
- **Mixtures over a family** (`lem:g-act`(iv), `lem:g-avg`): $\int Q_\theta\,\lambda(d\theta)$ is
  Mathlib's `Measure.bind λ Q` (`(bind λ Q) A = ∫⁻ Q_θ(A) dλ` for a Borel `A` when `θ ↦ Q_θ` is
  measurable, which the hypothesis "`θ ↦ Q_θ(A)` measurable for every Borel `A`" gives). The average
  $\bar Q_C=\frac1{2C}\int_{-C}^C\mathcal T_cQ\,dc$ of `lem:g-avg` is
  `ofReal (1 / (2C)) • (volume.restrict [-C, C]).bind (c ↦ translate α c Q)`, passed to the
  statement as any family `Qb` satisfying this equation for every `C` (no definition for one use).
- **Weak convergence of measures that are not yet known to be probabilities** (`lem:g-act`(i),
  `lem:g-avg`): `translate α c Q` and $\bar Q_C$ are `Measure`s; their weak convergence is the
  convergence of the integrals of every bounded continuous function, along sequences (the paper's
  $\mathcal P(\Omega)$ is metrizable). A weak limit point of $(\bar Q_C)_{C>0}$ as $C\to\infty$ is a
  `ProbabilityMeasure` limit of $\bar Q_{C_n}$ for some $C_n\to\infty$.
- **`T`-round policies and the local Gaussian instances** (`lem:embed`, `prop:u-local`,
  `cor:four-c`): a $T$-round policy is an LML learner `Algorithm Unit α ℝ`, as in `minimaxRegret`
  (only its first $T$ rounds matter); the instance $(\mathcal N(\mu_0+\sigma h_k/\sqrt T,\sigma^2))_k$
  is LMLExplore's `gaussianBandit (fun k ↦ μ₀ + σ * h k / √T) (σ ^ 2).toNNReal`. The local Gaussian
  minimax regret $R^G_H(T)$ is `minimaxRegret E T` with `E` the image of `H` by
  `h ↦ gaussianBandit (fun k ↦ h k / √T) 1`: no new definition. $N(T)/T$ is the vector of LML's
  `pullCount IT.action k T / T`, and the law of $\tau(1)$ under $\ell_h\cdot Q$ is the image of
  `Q.withDensity (ofReal ∘ likelihood α h)` by `ω ↦ ω.2 1`.

- **The transfer statements** (`thm:lowEF`, `prop:lowtilt`). The paper's base measure $\varrho$ is
  any σ-finite `ρ : Measure ℝ`, "not concentrated on one point" is `∀ c, ¬ ∀ᵐ x ∂ρ, x = c` (it also
  excludes `ρ = 0`), $\Theta$ is `integrableExpSet id ρ`, $\psi$ is `cgf id ρ` and $\nu_\theta$ is
  `ρ.expFamily id θ` (LMLExplore), the same family as `ContainsExpFamily` (which is its case
  `ρ = ν₀`, `θ₀ = 0`); $\psi',\psi'',\psi'''$ are `deriv`, `iteratedDeriv 2`, `iteratedDeriv 3` of
  `cgf id ρ`, which are the derivatives on `int Θ`. The many constants of the setting ($\mu_0$,
  $\sigma$, $C_3$, $m_4$, $\bar v$, $H$, $T_1$, $\eta_T$, $\varepsilon_T$; $I$, $G$, $\dot m$, $c_g$,
  $\bar G$, $\lambda'_T$, $\varepsilon'_T$) are arguments with their defining equations, as the
  family `Qb` of `huntStein_average`; the maxima $C_3$ and $H$ are `sSup` of images of compact sets
  by continuous maps (attained). The instances $\nu^{T,h}$ are a family `ν T h` given by
  `Kernel.ofFunOfCountable`; LML's `Environment.bandit` needs an `IsMarkovKernel` instance, so the
  claims on `ν T h` are stated under a binder `∀ _ : IsMarkovKernel (ν T h)`, and the statements
  also assert what makes it inhabited (`thm:lowEF`: the parameters lie in `int Θ`, the paper's "the
  instances are defined"; `prop:lowtilt`: $(1+tg)\nu_0$ is a probability for $|t|\le1/G$, the
  paper's parenthetical claim). The two-sided bounds $|a-r|\le e$ with $r=r(\tilde Q,h)\in[0,\infty]$
  are `a ≤ r + e ∧ r ≤ a + e` in `ℝ≥0∞`; the lower bounds $x(r-\varepsilon)$ use the truncated
  subtraction (when $r<\varepsilon$ the paper's bound is trivial). `thm:lowEF`(ii) is multiplied by
  $\sigma\sqrt T$ and written with `minimaxRegret (ν T '' S) T`.

- **Brownian motion and the Skorokhod embedding** (`lem:skor`, `lem:timechange`). The standard
  Brownian motion $B$ is a process `B : ℝ≥0 → Ω → ℝ` with Mathlib's `IsPreBrownianReal B P`,
  measurable coordinates and continuous paths (every path, the textbook definition; with paths
  continuous only a.s., the exit times of `lem:skor` need not be stopping times of the raw
  filtration). The uniform variables are `V : ℕ → Ω → ℝ` (0-based), `pdf.IsUniform (V j) [0, 1] P`,
  `iIndepFun V P`, and independent of $B$ as random elements of `ℕ → ℝ` and `ℝ≥0 → ℝ`.
  $\mathfrak B$ is a Mathlib `Filtration ℝ≥0` given by its defining equation. Stopping times take
  values in `WithTop ℝ≥0` (Mathlib's `IsStoppingTime`), are a.s. finite, $B(\rho)$ is
  `stoppedValue B ρ` and the real value of $\rho$ is `ρ.untopA`; "i.i.d." is `iIndepFun` with every
  pair `IdentDistrib` to the first; expectations of nonnegative variables are lower Lebesgue
  integrals. `lem:timechange` ("Setting as in Lemma `lem:skor`") is stated for every family of
  stopping times with all the properties that `lem:skor` asserts (the proof uses no other).
- **Staircase paths** (`lem:staircase`). `LimitGame.staircase a ℓ : ℝ → (α → ℝ)` with
  `a : Fin (T + 1) → α` (`a n` the paper's $\alpha_{n+1}$) and `ℓ : Fin T → ℝ`; the segment index
  is the largest $n\le T$ with $s_n\le t$, which for $\ell\ge0$, $t\ge0$ is the paper's
  $t\in[s_n,s_{n+1})$. The claims are on `Set.Ici 0`; "$\Gamma|_{[0,1]}\in\mathcal A$" is: some
  allocation agrees with $\Gamma$ on $[0,1]$.

- **The minorant scheme of the lower bound on $V_2$** (`def:K2-W`, `def:K2-step`, `def:K2-inf`,
  Appendix `sec:K2-scheme`). These objects are deterministic functions of real parameters
  (`TwoArm.*`, `Incognita/StochasticBandits/TwoArmScheme.lean`): $\varepsilon=1/n$ with `n : ℕ`, the
  lattice indices `a b : ℕ` (the statements assume $a,b\ge1$). The recursion $\Psi_{ab}$ is defined
  by recursion on the number $n+1-(a+b)$ of diagonals left (`revealAux`), so $\Psi_{ab}=0$ on the
  diagonal $a+b=n+1$ (and beyond it, a junk value no statement uses). A Gaussian expectation
  $\E[f(u+sZ)]$ is `∫ y, f y ∂gaussianReal u s²`: only the variance enters, `(I_{a+1,b} - I_{ab})`
  made nonnegative by `toNNReal` (it lies in $(0,\varepsilon]$ for $\lambda>0$); the integrands are
  bounded and continuous, so the Bochner integrals are the expectations. $\Gamma_s$ (`hatKernel`)
  is the integral of $\chi$ against $\mathcal N(x,s^2)$, its definition $\E[\chi(x+sZ)]$, not its
  closed form. The grid is given by $h$, $u_{\max}$ and $N$ with the hypothesis
  $N=2u_{\max}/h$; the statements assume $u_{\max}>0$ (a half-width; then $N\ge1$, so that each
  node lies in a cell and the maximum of $e^{ab}_i$, a real `iSup` over the cells `j : Fin N`
  containing $u_i$, is over a nonempty set). Vectors of $\mathbb R^{N+1}$ are `Fin (N + 1) → ℝ`
  with the componentwise order; $\mathrm{dist}(0,C)$ is Mathlib's `Metric.infDist`. The output
  "in exact real arithmetic" of Definition `def:K2-inf` is `minorantOutput`: real numbers, no
  rounding.
- **Test-then-commit** (`def:K2-tc`, Appendix `sec:K2-upper`). The policies $\mathrm{TC}(b,S)$ and
  $\mathrm{TC}_\delta(b,S)$ are not defined (batched policies, Open problems); what is defined is the
  right side of `(eq:K2-rho)`, `tcRisk P B b S v`, for a standard Brownian motion `B : ℝ≥0 → Ω → ℝ`
  on any `(Ω, P)` (`IsPreBrownianReal`, measurable coordinates, continuous paths, as in
  `skorokhod_embedding`), with `S : ℝ≥0`. $H\wedge S$ is Mathlib's
  `hittingBtwn U {x | b ≤ |x|} 0 S` for $U_s=\mu s+B_s$; the event $\{H\le S\}$ is
  "$|U_s|\ge b$ for some $s\le S$"; $E_-$ is a Bochner integral, $P_0$ a `Measure.real`. The
  statements quantify over every such $B$: the quantities depend only on the law of $B$. The terms
  of the three series of `lem:K2-series` are definitions with their prefactors (`tcClockTerm`,
  `tcExitTerm`, `tcEndTerm`), so that the series are `HasSum` statements and the truncations of
  `lem:K2-cell` (`tcRiskTrunc`) are finite sums of the same terms.

- **The strong model** (`def:g-pol`, seventh statements pull request). Mathlib has no Wiener
  measure, so the paper's $[0,1]\times C([0,\infty),\mathbb R)^K$ with $\mathbb P_h=\mathrm{Leb}\otimes
  \bigotimes_k\mathbb W_{h_k}$ is replaced by any probability space `(Ω, P)` with `U : Ω → ℝ` and
  `Y : Ω → α → C(ℝ≥0, ℝ)` such that `IsStrongModel α P U Y`: `U` uniform on $[0,1]$
  (`pdf.IsUniform`), each `Y_k` a standard Brownian motion (`IsPreBrownianReal`; its paths are
  continuous since `Y ω k` is a continuous map), `iIndepFun` of the `Y_k`, and `U` independent of
  `Y`. Then the law of `(U, Y)` is $\mathbb P_0$, and $\mathbb P_h$ is the law of
  `(U, drift α h Y)`, the paths $h_ks+Y_k(s)$: "under $\mathbb P_h$" is "run on `drift α h Y`".
  Every object of the paper is a function of these laws, so the frozen statements quantify over
  every strong model (for an existential conclusion, "for every strong model there is a policy";
  policies are deterministic objects, and their laws depend only on the law of `(U, Y)`).
- **Discrete policies.** `DiscretePolicy α` bundles a `TimeGrid` (`m`, `t : Fin (m + 1) → [0, 1]`,
  `t 0 = 0`, `t m = 1`, strictly increasing) and rules `rule i : ℝ × C([0,1], ℝ^α) → ℝ^α`,
  measurable, with values in the simplex (LMLExplore's `simplex`). The paper's $F_i$ reads $(U,X|_{[0,t_i]})$ on $[0,1]\times C([0,t_i],\mathbb R^K)$; here
  the rule is fed the observed path stopped at $t_i$. The two give the same policies (restricting to
  $[0,t_i]$ and extending by the constant $x(t_i)$ are continuous, so Borel and continuous rules
  correspond), and values of $u\notin[0,1]$ are never used. The recursion is
  `propsUpTo` (primitive recursion on the number of cells: $p_i=F_i(u,X$ stopped at $t_i)$, where
  $X$ stopped at $t_i$ is the observed path of $p_0,\dots,p_{i-1}$, `obsFrom`), the allocation is
  `allocFrom` ($\sum_{j<m}\mathrm{cellTime}_j(t)\,p_j$, the paper's
  $\tau(t)=\tau(t_i)+(t-t_i)p_i$ on $[t_i,t_{i+1}]$), and $X_k(t)=Y_k(\tau_k(t))$ (`Real.toNNReal`
  only makes the composition typecheck: $\tau_k\ge0$). `law` is $Q^\pi$ (`P.map` of
  `ω ↦ run (U ω) (Y ω)`, measurable: `measurable_run`), `risk` is $r(\pi,h)$ in $[0,\infty]$.
- **Batched policies.** `IsBatched`: each rule is $(u,x)\mapsto f_i(u,x(t_1),\dots,x(t_i))$ for a
  Borel $f_i:\mathbb R\times(\mathbb R^\alpha)^i\to\mathbb R^\alpha$ (`Fin i → α → ℝ`);
  `IsBatchedContinuous`: the same with $f_i$ continuous. $V^\flat(H)$ is `batchedValueOn`, the
  infimum over `π.IsBatched` of $\sup_{h\in H}r(\pi,h)$, defined for every $H$.
- **The setting of `lem:g-disc`(a)** (eighth statements pull request, moved to
  `Incognita/StochasticBandits/LimitGameStrong.lean`).
  $\mathcal G_i=\sigma(U,X|_{[0,t_i]})$ is generated by
  `(U, X stopped at t_i)`; $Y^{(i)}_k$ is `restartPath` at $\tau_k(t_i)$; the cell path $c_i$ is
  `TimeGrid.cellPath`; $\gamma_h(b,\cdot)$ is the law under `P` of `scaledDriftPath h b Y`
  (the model's own Brownian motions). "Conditionally on $\mathcal G_i$, independent with laws
  $\mathbb W_{h_k}$" is independence of $\mathcal G_i$ plus the law $\bigotimes_k\mathbb W_{h_k}$ (a
  constant conditional law); the conditional law of $c_i$ is stated by its defining identity on
  bounded measurable test functions.
- **Usual augmentation** (`lem:g-UA`, eighth statements pull request). Reuses Mathlib's
  `Filtration.rightCont` (which equals $\bigcap_{s>t}\mathcal F_s$ for $t<1$ and $\mathcal F_1$ at
  $t=1$, since `unitInterval` is densely ordered with maximum $1$), Tau Ceti's
  `Filtration.nullAugment Q` (the $Q$-completion at every time, living on Mathlib's
  `NullMeasurableSpace (Omega α) Q`), and Mathlib's `Q.completion`. No new definition is added.
- **Simulated allocations and policies** (`def:lowsim`, `lem:simW`, eighth statements pull request,
  `Incognita/StochasticBandits/LimitGameSim.lean`). On a strong model `(P, U, Y)`:
  `armFiltration` is $\mathcal G^k_u=\sigma(U)\vee\sigma(Y_k(v):v\le u)$, defined via
  `Filtration.natural` (`armFiltration_eq`). A $T$-round policy is an LML learner
  `alg : Learning.Algorithm Unit α ℝ`, run in LML's array model `Bandits.ArrayModel` on the
  0-based simulated reward array `simReward` (`Z_{k,j+1}` on $\{\varrho^k_{j+1}<\infty\}$, $0$
  otherwise) and a Borel randomization map `u₀ : ℝ → ℕ → I` (and `u' : α → ℕ → ℝ → ℝ` for
  $U'_{k,j+1}$): the paper fixes a Borel map of $U$ giving i.i.d.\ uniform variables, while
  `lem:simW` only uses that they are Borel functions of $U$. The fallback arm $1$ is any `k₀ : α`.
  `simAlloc` is the staircase path `LimitGame.staircase` on $[0,1]$ on the event $F$ that all marks
  up to $T$ are finite (and the staircase path is continuous, which holds automatically for
  nondecreasing marks by `lem:staircase`), and `singleArm α k₀` off $F$. `simObs` is
  $X_k(t)=Y_k(\tau_k(t))$, `simRun` is $(X,\tau)$, `simLaw` is `P.map (simRun ...)`. The risk
  identity $\mathbb E_0[M_h\varphi_h(\tau(1))]$ is written in $[0,\infty]$ as a lower Lebesgue
  integral of `ENNReal.ofReal`.
- **Weak convergence and closures** (`lem:g-step`, `lem:g-dense`): as for `huntStein_average`, the
  convergence of $\int\varphi\,dQ^{\pi_n}$ for every bounded continuous $\varphi$, and the closure in
  `ProbabilityMeasure (Omega α)`.

- **The screening of Screen-Core** (`def:sc`, Stage 1; Appendix `sec:app-u-screen`; ninth
  statements pull request). `lem:u-survive` and `lem:u-cost` are about "any realization of the
  reward table", so Stage 1 is defined as deterministic functions of a table `x : α → ℕ → ℝ`
  (`x k i` the paper's $X_{k,i+1}$), in `Incognita/StochasticBandits/ScreenCore.lean`: `radius`
  ($\rho_n$), `active` ($S_n$, by recursion on the cycle; the survival condition
  $\hat\mu_k(n)+\rho_n\ge\max_{i\in S_{n-1}}\hat\mu_i(n)-\rho_n$ is written for every
  $i\in S_{n-1}$, which avoids the maximum of a possibly empty set), `pulls` ($n_k$, the cycles
  $n\in[N]$ with $k\in S_{n-1}$), and `excess` ($D'$ of `lem:u-dev` for a sequence, $D_k$ for the
  row of arm $k$: a real `iSup` over `Fin N` of positive parts). The empirical mean
  $\hat\mu_k(n)=(\sum_{i<n}x_{k,i})/n$ is written inline. $N=\lfloor\delta T/K\rfloor$ is any
  natural number $N\ge1$: the lemmas use no other property of $N$, $\delta$, $T$. The paper's
  setting "$\nu\in\Cab^K$" is kept as hypotheses (`subGaussClass a b σbar σp` for every arm, with
  `a < b` and `0 < σ̄ ≤ σ_p`, the means $\mu_k=\int y\,d\nu_k$ by their defining equations), although
  only `lem:u-cost` uses it ($\Delta_k\le b-a$). "The smallest index" ($i_n$, $i_0$) refers to the
  order of $[K]$: the arms carry a `[LinearOrder α]` in `lem:u-survive`, and $i_n$, $i_0$ are given
  by their defining properties (in the set, a maximizer, the smallest maximizer).
- **The probabilistic lemmas of the screening** (`lem:u-dev`, `lem:u-var`). The i.i.d. variables
  are a sequence `X : ℕ → Ω → ℝ` (resp. a sample `X : Fin N → Ω → ℝ`) on a probability space, with
  `iIndepFun` and `IdentDistrib` to `X 0` (resp. `HasLaw (X i) ν`); the sub-Gaussian bound of
  `lem:u-dev` is Mathlib's `HasSubgaussianMGF` with parameter $\sigma_p^2$, as in
  `subGaussClass`, and $\sigma_p>0$ is the convention of `def:class`; the variance $\sigma^2$ of
  `lem:u-var` is `variance id ν` (finite on the class). Probabilities and the series of `lem:u-dev`
  are in $[0,\infty]$, $\E[D']$ is a lower Lebesgue integral.
- **Batched policies of Appendix `sec:app-upper`** (`def:u-batched`). The paper's batched policy
  $(m,(t_j),(F_j))$ with Borel rules on $[0,1]\times C([0,t_{j-1}],\mathbb R^K)$ is a
  `DiscretePolicy` of `def:g-pol`(a) (the same object, 0-based). "Continuous" is
  `DiscretePolicy.IsPathContinuous`: for every cell $i$ and every $u\in[0,1]$,
  $x\mapsto$ `π.rule i (u, x ∘ min(·, t_i))` is continuous on $C([0,1],\mathbb R^\alpha)$ (compact-open
  topology, that of the uniform norm), which is the paper's continuity of $F_i(u,\cdot)$ on
  $C([0,t_i],\mathbb R^\alpha)$ (restriction and extension by a constant are continuous). It is not
  `IsBatchedContinuous` (rules that read only the values at the grid times, continuous jointly in
  $(u,x)$), which implies it (`IsBatchedContinuous.isPathContinuous`), as (G2) of the paper says. The paths
  $Y_k(s)=h_ks+\sqrt{v_k}W_k(s)$ are `varDrift α h v W` on a strong model, and $r(\pi,h;v)$ is
  `DiscretePolicy.riskVar`, the policy run on them, in $[0,\infty]$; $r(\pi,h;\mathbf 1)$ is the
  risk `DiscretePolicy.risk` of `def:g-pol` (`riskVar_one`).

- **Screen-Core as a learner** (`def:sc`, `def:u-disc`; thirteenth statements pull request,
  `Incognita/StochasticBandits/ScreenCorePolicy.lean`). The paper's policies draw an external
  randomization once (Appendix `sec:app-u-setting`, Conventions: $\varphi_t(U,x_1,\dots,x_{t-1})$),
  which LML's behavioural `Algorithm` (a kernel of the history at each round) cannot carry: the
  law of the next action given the history would be a posterior of the randomization. So a policy
  with an external randomization is a family `alg : R → Algorithm Unit α ℝ` with a law `P` on `R`,
  and its regret `randomizedRegret P alg ν T` is the average over `r ~ P` of LML's regrets
  $\E[\sum_{s<T}\Delta_{A_s}]$ of the learners `alg r`: the randomization is independent of the
  rewards, so this is the paper's $R_T$ (Fubini). It is a lower Lebesgue integral in $[0,\infty]$;
  the integrand is a measurable function of the randomization (the paper's Step 1 of the proof of
  `thm:u-upper`, by Tonelli), where `∫⁻` is the integral. The randomization of Screen-Core is
  $(U,(G_t)_{t\ge0})$ with law `ScreenCore.randomization` = Lebesgue on $[0,1]$ ⊗ Mathlib's
  `infinitePi` of `gaussianReal 0 1`: $U$ is the randomization of the core, and the noise added at
  the round $t$ of Stage 2 to a pull of virtual arm $k$ is $\sqrt{w_{c(k)}}\,G_t$, as in Step 1 of the
  proof of `thm:u-upper` ($\mathcal N(0,w_{c(k)})$, fresh at each round).
  For a value $(u,g)$, `ScreenCore.algorithm` is LML's `Algorithm.deterministic` of the action map
  `ScreenCore.nextArm`, a function of the arms `p` and rewards `r` of the rounds $<t$
  (`histArms`, and LMLExplore's `histReward`). The learner recomputes everything from the history:
  the table `tableOf t p r` ($X_{k,i+1}$ = the reward of the $(i+1)$-th pull of $k$ so far, LML's
  `rewardByCount` on the pulls already made: `tableOf_eq_rewardByCount`), the active sets `active`
  of the ninth pull request on it, the length $\sum_kn_k$ of Stage 1 (`cycleStart … N`, equal to
  `∑ k, pulls … k`: `cycleStart_eq_sum_pulls`), the estimates $\hat\mu_k(N)$ and $\hat\sigma_k^2$
  (`meanHat`, `varHat`: the mean and the variance of LMLExplore's `empiricalKernel` of the first
  $N$ entries of row $k$, `meanHat_eq_integral_empiricalKernel`,
  `varHat_eq_variance_empiricalKernel`),
  then either the arm of Stage 1 (`stageOneArm`: in cycle $n$ the arms of $S_n$ once each) or that
  of Stage 2 (`stageTwoArm`). Unobserved entries of the table read as $0$, but no decision reads
  them: the cycle containing $t$ and the sets $S_j$ it needs only use rewards of earlier rounds (the
  sets of later cycles, computed with zeros, only enter sums that already exceed $t$), and in
  Stage 2 all of Stage 1 is observed. The core is `coreArm`, the discretization
  $\pi^\circ_{T'}[\hat\mu_{\mathrm{ref}},\bar\sigma]$ of `def:u-disc` run on the stream of rewards
  of Stage 2, where the round $s$ of Stage 2 returns `r (L + s) + √(w (c k)) * g s` when it asks
  for virtual arm $k$ ($L=\sum_kn_k$), and the arm played is $c$ of the virtual arm
  (`virtualArm`). The discretization (`coreProps`) decides the proportions batch by batch, as
  `DiscretePolicy.propsUpTo`: $\hat\alpha^{(n)}$ = `π.rule n (u, obsPathOf …)`, the observed path
  built from the batches $<n$, which is constant after $t_n$ (the path stopped at $t_n$, which is
  what `DiscretePolicy` rules read). In `obsPathOf`, $\hat z_k(v)$ is written
  $(\sigma\sqrt T)^{-1}\sum_i(x_{k,i}-m_0)\min(\max(vT-(i-1),0),1)$ over the pulls $i$ of $k$ so
  far, which is the paper's interpolation for $v\le N_k/T$, the only values read
  ($\hat\tau_k(t)\le N^{(n)}_k/T$). Tie rules: the paper's arms $1,\dots,K$ are ordered (ties of
  $i_0$ broken by the smallest index, fallback arm $1$, pulls of a batch in increasing index); here an
  enumeration `e : α ≃ Fin K` is a parameter of the policy (`firstIn`, `nthIn` = Mathlib's
  `Finset.orderEmbOfFin` on the indices, `batchArm`), as the
  roadmap asks ("tie rules are stated"); the order of the pulls inside a cycle of Stage 1, which the
  paper does not fix, is the increasing index. The `[LinearOrder α]` of `screen_survivors` is the
  order `LinearOrder.lift' e`. The action maps are proved measurable
  (`measurable_nextArm_hist`): for each of the finitely many patterns of arms of the history, a
  composition of Borel maps of the rewards, through finitely many discrete branchings (the active
  sets, the length of Stage 1, $i_0$, $c$, the floors of the batch counts), with the observed path
  continuous in the rewards for fixed arms and the rules `π.rule` Borel. This is a learner that
  reads only the past: the noise $G_t$ of a round is used at that round only.

- **The discretization as a learner** (`def:u-disc`; fourteenth statements pull request,
  `Incognita/StochasticBandits/ScreenCoreDiscretization.lean`). Same model of the external
  randomization as Screen-Core: `ScreenCore.coreAlgorithm e π T m₀ sc u` is the deterministic LML
  learner that plays `coreArm` (already used for Stage 2) on the rewards of its own history, for the
  value `u` of $U$, and `ScreenCore.coreRegret` averages LML's regrets over `u` uniform on $[0,1]$. It
  is by definition the regret in `transfer_discretization`, where the learner is written inline.
- **The uniform convergence of `thm:u-transfer`(ii).** "$\sup_{\mathcal I_T}|R_T/(\sigma\sqrt T)-r|\to0$"
  is written: for every $\varepsilon>0$, for $T$ large, the two inequalities
  $R_T/(\sigma\sqrt T)\le r+\varepsilon$ and $r\le R_T/(\sigma\sqrt T)+\varepsilon$ in $[0,\infty]$ for
  every triple of $\mathcal I_T$, which avoids `toReal`. The third moment is a lower Lebesgue
  integral: with a Bochner integral, a law without third moment would have the junk value $0$ and
  satisfy the bound. "Finite variances" is kept (`MemLp id 2`) although the third moment implies it.
- **(R1) in `upper_bound_screenCore`.** Screen-Core has $\sigma_{\mathrm p}$ as an input, so (R1) is
  unfolded: the statement is for every $(a,b,\sigma_{\mathrm p})$ that (R1) provides, which gives the
  claim under `RegularR1 C σbar`.

- **The data of the two-armed limit game** (Appendix `sec:K2-red`, tenth statements pull request,
  `Incognita/StochasticBandits/TwoArmData.lean`). The paper's independent Brownian motions
  $W_1,W_2$ and the randomization $\zeta$ are those of a strong model
  `LimitGame.IsStrongModel (Fin 2) P U Y` (`ζ = U`, `W_k = Y · k`): two arms `Fin 2`, arm $1$ of the
  paper is `0`, arm $2$ is `1`. This reuses the model of `def:g-pol` instead of a second one, so that
  the batched policies of `lem:K2-box` and `prop:K2-relax` and the data of `lem:K2-gauss` live on the
  same space, and the witnesses of `isStrongModel_of_brownian` apply. An observation point is
  `o : Fin 2 → ℝ≥0`. The observed paths under $h$ are `LimitGame.drift (Fin 2) h (Y ω)`
  ($Y_k(s)=h_ks+W_k(s)$). The data space is `ℝ × (Fin 2 → C(ℝ≥0, ℝ))`, a point $(\zeta,Y)$;
  $\mathcal K_o$ (the paper's $\sigma$-field of the data at $o$, written $\mathcal F_o$ in
  `lem:K2-gauss`) is `obsSigma o`, generated by $\zeta$ and $Y_k(s)$, $s\le o_k$. $\mathbb P_v$ is
  `priorLaw P U Y lam v`, the image of $\pi_\lambda\otimes P$ by
  $(m,\omega)\mapsto(U(\omega),\mathrm{drift}(m+v,m-v)(Y(\omega)))$: the common mean is an
  independent coordinate, so the law is a product image (no measurability of a kernel in $m$ is
  needed). $U^\lambda(o)$ is `statU lam o` applied to the paths; $N(o)$ is `noiseStat o` applied to
  the Brownian paths. `lem:K2-gauss`(i) is pathwise (for all paths $y$), with $C_\lambda(o)$ a
  measurable positive function of the paths. Its posterior claim is written on the data of a strong
  model, as the density of the joint law of $(v,\text{data})$ on $\sigma(v)\otimes\mathcal K_o$
  with respect to $\rho\otimes\mathbb Q^0$, where $\mathbb Q^0$ is the law of the data under
  $h=0$: $\int_A\int\mathbb P_{(m+v,m-v)}(E)\,\pi_\lambda(dm)\,\rho(dv)=\int_E C\int_A
  e^{2vU^\lambda(o)-2v^2I^\lambda(o)}\,\rho(dv)\,d\mathbb Q^0$ for every s-finite $\rho$,
  Borel $A$ and $E\in\mathcal K_o$. This carries the Cameron–Martin fact that $\ell_h(o)$ is the
  density on $\mathcal K_o$, which an identity between the paths alone would not (review of the
  head `a0bff53`); it covers the flat prior $\lambda=0$, where $\mathbb P_v$ is not a probability
  and (ii) does not apply. Densities on
  $\mathcal K_o$ are written $\mathbb P_v(E)=\int_E\dots\,d\mathbb Q$ for every $E\in\mathcal K_o$;
  Gaussian laws are Mathlib's `gaussianReal 0 s²` with `toNNReal`.
- **The proper prior and $B^\flat$** (`def:K2-prior`). $\Pi_{\lambda,d}$ is `twoPointPrior lam d`,
  the image of $\mathcal N(0,1/\lambda)\otimes\frac12(\delta_d+\delta_{-d})$ by
  $(m,v)\mapsto(m+v,m-v)$. $B^\flat(\Pi)=\inf_{\pi\text{ batched}}\int r(\pi,h)\,\Pi(dh)$ is written
  inline (as in `batched_continuous_values`), over the batched policies `π.IsBatched` of a strong
  model, with the lower Lebesgue integral in $[0,\infty]$; $V_2$ is `LimitGame.value (Fin 2)`.

- **The Bayes recursion and the class $\Pi_\varepsilon$** (`def:K2-rec`, `lem:K2-dp`, eleventh
  statements pull request, `Incognita/StochasticBandits/TwoArmPolicies.lean`). $R_{ij}$ is
  `bayesRec d n i j = revealAux d 0 n (n - (i + j)) i j`: the block-revealing recursion of `def:K2-W`
  with the flat prior $\lambda=0$ (then `latticeClock 0 n i j` $=\varepsilon ij/(i+j)=I_{ij}$, and the
  costs $\varepsilon g_l$ are the same) and one diagonal fewer ($R_{ij}=0$ on $i+j=n$, where
  $\Psi_{ab}=0$ on $a+b=n+1$), so no recursion is written twice. The variances $(s^{(l)}_{ij})^2$ are
  written as the increments of $\bar I$, equal to the paper's $\varepsilon j^2/((i+j)(i+j+1))$ and
  $\varepsilon i^2/((i+j)(i+j+1))$ by `(eq:K2-clock)` (check `latticeClock_succ_sub`).
  $B_\varepsilon(d)$ is `bayesRiskEps`, with $\sqrt{\varepsilon/2}\,Z\sim$ `gaussianReal 0 (1/(2n))`.
  The policies of $\Pi_\varepsilon$ are discrete policies of the strong model
  (`DiscretePolicy (Fin 2)`, as in `twoArm_box_prior`), and $\Pi_\varepsilon$ is the property
  `IsLatticePolicy n`: `IsBatched`, the grid $t_0=0$, $t_i=(i+1)/n$ ($n-1$ cells), and, for every
  randomization $u$ and all paths $y$, proportions $(\frac12,\frac12)$ on the first cell and, on
  the cell $i\ge1$ (the paper's $[k\varepsilon,(k+1)\varepsilon]$, $k=i+1$), the vertex
  `Pi.single (f i (u, …)) 1` of the arm $f_i(u,\bar U(\tau(t_1)),\dots,\bar U(\tau(t_i)))$ for Borel
  maps $f_i$ into `Fin 2`, where $\bar U(\tau(t_j))$ is `decisionStat` ($U^0$ of the paths at the
  allocation reached at $t_j$). The condition is on the proportions the policy produces (`props`),
  not on the form of its rules: this is what "pull one arm chosen as a Borel function of $\zeta$
  and of the values of $\bar U$ at the previous decision times" says (the values of $\bar U$ are
  themselves functions of the observed path, which the rules read). Asking it for every
  $u\in\mathbb R$ (not only $u\in[0,1]$) changes no risk. The Bayes policy of the lemma is
  described by its decisions (`IsBayesLatticePolicy d n`): at $t_i$, $i\ge1$, where the allocation
  is $(a/n,b/n)$, the proportions are those of arm $1$ (`Pi.single 0 1`) iff
  `bayesStep1 d n a b u ≤ bayesStep2 d n a b u`, $u=\bar U(\tau(t_i))$. The statement asserts that a
  policy of $\Pi_\varepsilon$ with these decisions exists and that each of them has the Bayes risk
  $B_\varepsilon(d)$; with the value of the infimum, this is "the minimum is attained by the policy
  that…".
- **Test-then-commit** (`def:K2-tc`, `lem:K2-rho`, `lem:K2-conv`, `lem:K2-lip`, eleventh
  statements pull request). $\mathrm{TC}(b,S)$ is not a discrete policy (it stops at a continuous
  clock), so it is defined by its run on the paths of a strong model: `tcRun b S y` is $(X,\tau)$
  with $\tau_k(t)=\min(t,4c)/2+\mathbf 1\{k=\text{committed arm}\}\max(t-4c,0)$, $c=H\wedge S$ the
  clock `tcStop` of $\bar U_s=(y_1(2s)-y_2(2s))/2$ (`balancedStat`, equal to $\bar U=$ `statU 0` at $o=(2s,2s)$ by
  `balancedStat_eq_statU`; `tcClock` with no added drift,
  Mathlib's `hittingBtwn`), the committed arm `tcArm` (arm `0` iff $\bar U_c\ge0$), and
  $X_k(t)=y_k(\tau_k(t))$. Its risk $r(\mathrm{TC}(b,S),h)$ is `tcPolicyRisk P Y b S h`, the expected
  loss of the run on `drift (Fin 2) h (Y ω)`, as `DiscretePolicy.risk` does for discrete policies
  (the definition of $r(\pi,h)$ in `def:g-pol`; it is $r(Q,h)=\E_Q[\ell_h\,\cdot]$ for the law $Q$ of
  the run under $\mathbb P_0$, by Girsanov). $\mathrm{TC}_\delta(b,S)$ with $\delta=1/N$ is the
  discrete policy `tcBatched b S N hN` on the uniform grid $(j/N)_j$: its rule on the cell $i$ is
  `tcVec (tcState b L z i)`, where $z_j=(x_1(t_j)-x_2(t_j))/2$ (`tcBatchStat`, the value of $\bar U$
  at the clock $t_j/4$ while both arms are pulled at equal rates) and `tcState` is $0$ during the
  test and $\pm1$ after the commitment, which happens at the first batch end $j\le L$ with
  $|z_j|\ge b$, or at $j=L$, to the sign of $z_j$. $L=\lfloor4SN\rfloor$, which is $4S/\delta$ for
  the paper's batch lengths; the statements quantify over the $N$ with $4SN\in\mathbb N$
  (`∃ L : ℕ, (L : ℝ) = 4 * S * N`). `isBatched_tcBatched` checks that it is batched. The common
  mean $m$ is quantified in the statements (the risks do not depend on it), and
  $\sup_vr_{\mathrm{TC}}(v)$ is `⨆ v, tcPolicyRisk P Y b S ![v, -v]`, the risk itself (the formula
  `(eq:K2-rho)`, `tcRisk`, is meant for $v\ge0$ only; `lem:K2-rho` links the two).
- **Test-then-commit of version 4** (`def:K2-tc`, `lem:K2-conv`, `lem:K2-lip`, erratum E2, twelfth
  statements pull request). In version 4 the decision times of $\mathrm{TC}_\delta(b,S)$ are
  $\delta\mathbb N\cap[0,1]$ together with $4S$, for every $\delta=1/N$. `tcBatched` is not changed
  (frozen statements use it, and a definition on `main` keeps its meaning); a new policy is added.
  A `TimeGrid` with a point inserted is built generically: `TimeGrid.ofFinset s` enumerates a finite
  set $s\subseteq[0,1]$ containing $0$ and $1$ in increasing order (Mathlib's
  `Finset.orderEmbOfFin`; no grid built from a set exists in the library, LMLExplore or Mathlib for
  `LimitGame.TimeGrid`). `tcGridSet S N` is $\{j/N:j\le N\}\cup\{4S\}$ in $[0,1]$, `tcGrid S N` its
  grid ($N$ cells when $4SN\in\mathbb N$, $N+1$ otherwise), and $4S$ is `tcEndTime S` (through
  `Set.projIcc`, $4S$ itself for $S\le\frac14$, `coe_tcEndTime`). The rules are those of
  `tcBatched` on a general grid: `tcOnGrid b g L` reads $z_j=(x_1(t_j)-x_2(t_j))/2$ at the batch ends
  (`tcGridStat`) and has the rule `tcVec (tcState b L z i)` on the cell $i$, with `tcState` and
  `tcVec` of version 3 (`tcBatched_eq_tcOnGrid`: version 3 is `tcOnGrid` on the uniform grid with
  $L=\lfloor4SN\rfloor$). The policy of version 4 is
  `tcBatchedEnd b S N = tcOnGrid b (tcGrid S N) (tcEndIndex S N)`, where `tcEndIndex S N` is the
  number of decision times $<4S$, the index of $4S$ (`tcGrid_t_tcEndIndex`): the test stops at the
  first batch end $t_j\le4S$ (clock $\le S$) with $|z_j|\ge b$, or at $4S$ (the clock $S$, always a
  batch end), and commits to the sign of $z_j$, as the paper's $H=\inf$ over the batch ends
  $s\in\frac\delta4\mathbb N\cup\{S\}$, $s\le S$ (the batch end $0$, where $\bar U=0$, never stops
  the test since $b>0$). The statements quantify over every $N\ge1$.
- **`lem:g-time` and `lem:g-restart`** (version 5): the time domain is `ℝ≥0` (the paper's
  `t ≥ 0`), processes `ℝ≥0 → Ω → α → ℝ`, a `K`-dimensional standard Brownian motion encoded as in
  `IsStrongModel` (per-arm `IsPreBrownianReal`, arm paths `iIndepFun`, continuous paths), and
  "independent of `𝒢`" as `Indep` of the σ-algebra generated by the whole process. No new
  definition. `Ŷ = Z ∘ C⁻¹` is a process `Yhat` given by its defining equation
  `Yhat (C_k t) k = Z_k t` (no inverse function is defined). The three witnesses have one arm and
  live on Wiener measure (`TauCeti.wienerMeasure` on `C(ℝ≥0, ℝ)`): for `clock_brownian`, the
  Brownian motion `W t ω = ω t - ω 0` with its natural filtration, `Z = W`, the clock `C t = t`,
  `c₋ = c₊ = 1` and `Ŷ x = W x⁺`, where `(eq:g-expmart)` is Tau Ceti's
  `IsFilteredPreBrownianReal.martingale_exponentialMartingale`; for `restart_level` and
  `restart_scaling`, the coordinate process `Y t ω = ω t`, `𝒢 = ⊥`, `b = 0`, `c = 1`.

## Back-translations

Each frozen statement read from the Lean alone, then its differences with the paper's node. In all
of them that have arms (all but `skorokhod_embedding`, `timechange_errors` and the `twoArm_*`
statements of Appendix `sec:app-K2`, which are about real functions and a Brownian motion, and
`screen_deviation`, `variance_estimate`, which are about one sequence of real variables), the arms are a finite type `α` with at least two elements (`[Fintype α] [Nontrivial α]`,
$K=|α|$), `V_K` is `LimitGame.value α ∈ [0, ∞]` and `R⋆` is `minimaxRegret (productClass fun _ ↦ C) T
∈ [0, ∞]`, the infimum over LML learners of the supremum over the instances with every arm in `C`
of the expected regret after `T` rounds.

- **`tendsto_minimaxRegret`** (`thm:main`). *Lean*: if `C` is regular with variance `σ̄`
  (`IsRegular C σbar`: (R1) and (R2)), then for every `c < ofReal σ̄ · V_K` eventually
  `c √T ≤ R⋆(T)`, and for every `c > ofReal σ̄ · V_K` eventually `R⋆(T) ≤ c √T`; that is,
  $R^\star(T)/\sqrt T\to\bar\sigma V_K$ in $[0,\infty]$. *Differences*: the limit in eventual form
  (the paper allows it, Section `sec:setting`); learners are LML's, rounds from $0$; the precise
  claims (i) and (ii) are the next three statements.
- **`lower_bound`** (`thm:main`(i)). *Lean*: if `C` satisfies (R2) with the constant `σ̄`
  (`RegularR2 C σbar`), then for every `c < ofReal σ̄ · V_K`, eventually `c √T ≤ R⋆(T)`: the
  $\liminf$ of $R^\star(T)/\sqrt T$ is at least $\bar\sigma V_K$. *Differences*: (R2) in the precise
  form of `def:lowR2`; no (R1), as the paper says; the quantitative form with error $O(T^{-1/4})$
  (`thm:lowEF`, `prop:lowtilt`) is not part of it.
- **`upper_bound`** (`thm:main`(ii)). *Lean*: if `C` satisfies (R1) with variance `σ̄`
  (`RegularR1 C σbar`), then for every `c > ofReal σ̄ · V_K`, eventually `R⋆(T) ≤ c √T`: the
  $\limsup$ is at most $\bar\sigma V_K$. *Differences*: no (R2), as the paper says; the claim that
  Screen-Core attains the bound is the next statement: this one is its consequence for $R^\star$.
- **`upper_bound_screenCore`** (`thm:main`(ii), Screen-Core). *Lean*: for finite arms `α` ($K\ge2$)
  with an enumeration `e`, `a < b`, `0 < σ̄ ≤ σ_p`, a set `C` of laws contained in
  `subGaussClass a b σ̄ σ_p`, and `ε > 0`, there are `δ ∈ (0, 1/2]`, `A ≥ 8` and a discrete policy
  `π` continuous in the observed path such that, for all `T` large enough, every bandit `ν` whose
  arms are in `C` has `ScreenCore.expectedRegret e σ̄ σ_p δ A π ν T ≤ (σ̄ V_K + ε) √T` in
  $[0,\infty]$; the threshold on `T` does not depend on `ν`. *Differences*: (R1) unfolded, since
  $\sigma_{\mathrm p}$ is an input of the policy; the arm order `e`, chosen first; the supremum as a
  bound for each instance; rounds from $0$.
- **`four_minimax`** (`prop:four`(a)). *Lean*: `V_K` equals the supremum, over the probability
  measures `prior` on `α → ℝ` carried by a finite set, of `bayesValue α prior`, the infimum over
  limit policies of `∫⁻ h, risk α Q h ∂prior`. *Differences*: none beyond the encoding of "finitely
  supported" and the values in $[0,\infty]$.
- **`four_batched_tendsto`** (`prop:four`(b), the limit). *Lean*: on a strong model, the function
  `M ↦ batchedValueOn α P U Y ([-M, M]^α)` of the real `M` tends to `value α` as `M → ∞`, in
  $[0,\infty]$. *Differences*: none beyond the encodings (the box is empty for `M < 0`, with value
  $0$, which does not matter for the limit).
- **`four_local`** (`prop:four`(b)). *Lean*: `value α = localValue α`, where `localValue α` is the
  supremum over `M > 0` of `valueOn α ([-M, M]^α)`. *Differences*: the supremum is the paper's
  $\lim_M$ ($V_K([-M,M]^K)$ is nondecreasing in $M$); the identities with $V^\flat$ are not frozen
  (batched policies were not defined then; they are now, and the identities are listed in Open
  problems).
- **`four_translate`** (`prop:four`(c), first claim). *Lean*: for every compact `H ⊆ α → ℝ` and
  every real `c`, `valueOn α` of the image of `H` by `h ↦ h + c𝟙` equals `valueOn α H`.
  *Differences*: none (the paper defines $V_K(H)$ for compact $H$).
- **`four_invariant`** (`prop:four`(c), second claim). *Lean*: there is a measure `Q` on
  `Omega α` that is a limit policy, whose worst-case risk `⨆ h, risk α Q h` equals `V_K`, with
  `relabel α e Q = Q` for every permutation `e` of the arms and `translate α c Q = Q` for every
  real `c`. *Differences*: "symmetric in the arms" and "invariant by translation" are read as the
  invariances $\mathcal P_\sigma Q=Q$ and $\mathcal T_cQ=Q$ under the actions of `lem:g-act`, as in
  Step 2 of the paper's proof of (c).
- **`four_mono`** (`prop:four`(c), third claim). *Lean*: `value α ≤ value (Option α)`.
  *Differences*: $K+1$ arms are `Option α`.
- **`bounds`** (`thm:bounds`, first claim). *Lean*: `ofReal (κ λ_K √(K - 1)) ≤ V_K` and
  `V_K ≤ ofReal (2 √2 √K)`, with `K = Fintype.card α`, `κ = kappa`, `λ_K = lambdaK K`.
  *Differences*: the real bounds embedded in $[0,\infty]$; nothing else. With `kappa_pos` and
  `lambdaK_pos` it also gives $V_K>0$, the exclusion of `value` (Open problems).
- **`bounds_gaussian`** (`thm:bounds`, second claim). *Lean*: for every natural `T` with
  `2 u⋆ (K - 1) ≤ T`, `ofReal (κ λ_K √((K - 1) T)) ≤ R⋆(T)` for the class of the Gaussian laws
  `gaussianReal m 1`, `m ∈ [0, 1]`. *Differences*: none beyond the encoding of the class and the
  learners; it needs no `[DecidableEq α]` (no limit game in its type).

- **`examples_unitLaws`, `examples_bernoulli`, `examples_bernoulli_half`, `examples_interval`,
  `examples_gaussian`** (`cor:examples`). *Lean*: for the class `C` of the statement (the laws on
  `[0, 1]`; the Bernoulli laws `Ber(1, 0, p)`; those with `p ≤ 1/2`; the probability measures
  carried by `[a, b]`, `a < b`; the Gaussian laws `gaussianReal μ v`, `μ ∈ [a, b]`, `v ≤ σ̄²`,
  `a < b`, `0 < σ̄`) and the constant `L` (`ofReal (1/2) · V_K` for the first three,
  `ofReal ((b - a)/2) · V_K`, `ofReal σ̄ · V_K`): for every `c < L` eventually `c √T ≤ R⋆(T)`, and
  for every `c > L` eventually `R⋆(T) ≤ c √T`; that is, $R^\star(T)/\sqrt T\to L$ in
  $[0,\infty]$. *Differences*: the limit in eventual form, as for `tendsto_minimaxRegret`; the
  Gaussian class includes $\sigma=0$ (Dirac masses), which the paper's "$\sigma\le\bar\sigma$"
  allows.
- **`examples_gaussian_box`** (`cor:examples`, last claim; `cor:u-gauss`, class
  $\sigma\le\bar\sigma$). *Lean*: for `a < b`, `0 < σ̄`, every real `M` and every natural
  `T ≥ (2 σ̄ M / (b - a))²`, `ofReal (σ̄ √T) · valueOn α ([-M, M]^α) ≤ R⋆(T)` for the same
  Gaussian class. *Differences*: `cor:u-gauss` asks for `M > 0`; for `M ≤ 0` the box is `∅` or
  `{0}`, its value is `0` and the bound is trivial. The subclass $\sigma=\bar\sigma$ of
  `cor:u-gauss` is not covered.
- **`vitali_weak`** (`lem:g-V`). *Lean*: for a metric space `Θ`, a continuous
  `f : Θ × Omega α → ℝ`, `θ_n → θ`, `Q_n → Q` in `ProbabilityMeasure (Omega α)`, and
  `sup_n ∫⁻ ofReal (f(θ_n, ·)²) dQ_n < ∞`: `∫⁻ ofReal (f(θ, ·)²) dQ < ∞` and
  `∫ f(θ_n, ·) dQ_n → ∫ f(θ, ·) dQ`. *Differences*: `Ω` is the canonical space `Omega α` (the
  paper's lemma is about it); sequences, as in the paper.
- **`likelihood_martingale`** (`lem:g-like`(a)). *Lean*: for a limit policy `Q` and `h`,
  `t ↦ exp(∑ h_k X_k(t) - ½ ∑ h_k² τ_k(t))` is a martingale of `filtration α` under `Q`, and
  `∫ likelihood α h dQ = 1`. *Differences*: the raw filtration (Modelling decisions); continuity of
  the paths is automatic.
- **`likelihood_moment`** (`lem:g-like`(b)). *Lean*: for a limit policy `Q`, `h` and real `p ≥ 1`,
  `ℓ_h^p` is integrable and `∫ ℓ_h^p dQ ≤ exp(p(p - 1) ∑ h_k² / 2)`. *Differences*: the
  integrability conjunct; the case $p=2$ is not repeated.
- **`likelihood_girsanov`** (`lem:g-like`(c)). *Lean*: for a limit policy `Q` and `h`, under
  `Q.withDensity (ofReal ∘ ℓ_h)` every `X_k - h_k τ_k` and every
  `(X_k - h_k τ_k)(X_j - h_j τ_j) - 1{k = j} τ_k` is a martingale of `filtration α`.
  *Differences*: the brackets written by martingales, the raw filtration (Modelling decisions).
- **`isLimitPolicy_iff`** (`lem:g-compact`(i)). *Lean*: for a probability `Q` on `Omega α`
  carried by `{X(0) = 0, τ ∈ 𝒜}`, `IsLimitPolicy α Q` holds iff for every `k` (resp. `k, j`),
  every `u ≤ t` and every bounded `filtration α u`-measurable `Z`, `X_k(t)` (resp.
  `X_k(t) X_j(t) - 1{k = j} τ_k(t)`) is integrable and `∫ (M_t - M_u) Z dQ = 0`. *Differences*:
  `𝓜` written as the two families of `IsLimitPolicy`, which are the same processes.
- **`limitPolicy_fourth_moment`** (`lem:g-compact`(ii)). *Lean*: there is a real `C₄` such that,
  for every type of arms (in a fixed universe), every limit policy `Q`, arm `k` and `u ≤ t`,
  `(X_k(t) - X_k(u))⁴` is integrable with `∫ ≤ C₄ (t - u)²`. *Differences*: "universal" read as
  independent of the arms and of `Q`; the integrability conjunct.
- **`limitPolicies_convex_compact`** (`lem:g-compact`(iii)). *Lean*: a mixture with weights
  `λ, 1 - λ` (`λ ∈ [0, 1]`) of two limit policies is a limit policy, and the set of the limit
  policies is compact in `ProbabilityMeasure (Omega α)`. *Differences*: none beyond the encodings.
- **`risk_continuous_affine`** (`lem:g-cont`). *Lean*: for a limit policy `Q`,
  `risk α Q h ≤ ofReal (max h - min h)`; `(Q, h) ↦ risk α Q h` is continuous on the pairs with
  `Q` a limit policy (weak topology times the topology of `α → ℝ`, values in `[0, ∞]`); and the
  risk of a mixture of two limit policies is the mixture of the risks. *Differences*: `0 ≤ r` is
  automatic in `[0, ∞]`.
- **`supRisk_semicontinuous`** (`lem:g-min`(i)). *Lean*: for a nonempty `H`,
  `Q ↦ ⨆ h ∈ H, risk α Q h` is lower semicontinuous on the limit policies; if `H` is compact, then
  for limit policies `Q_n → Q` the real risks converge uniformly on `H`, the map is continuous on
  the limit policies, and it is finite at each of them. *Differences*: the uniform convergence of
  the `toReal` of the risks (Modelling decisions).
- **`bayesRisk_semicontinuous`** (`lem:g-min`(ii)). *Lean*: for a probability `Π` on `α → ℝ`,
  `Q ↦ ∫⁻ risk α Q h dΠ` is affine on mixtures of two limit policies and lower semicontinuous on
  the limit policies; if `∫⁻ ofReal (max h - min h) dΠ < ∞`, it is finite at every limit policy
  and continuous on them. *Differences*: none beyond the encodings.
- **`values_attained`** (`lem:g-min`(iii)). *Lean*: for a nonempty `H` and a probability `Π`,
  there are limit policies `Q` with `⨆ h ∈ H, risk α Q h = valueOn α H`, with
  `∫⁻ risk α Q h dΠ = bayesValue α Π`, and with `⨆ h, risk α Q h = value α`. *Differences*: the
  case of `V_K` is a separate conjunct.

- **`act_translate`** (`lem:g-act`(i)). *Lean*: for every real `c`: for every limit policy `Q`,
  `translate α c Q` is a limit policy, `risk α (translate α c Q) h = risk α Q (h - c𝟙)` for every
  `h`, `translate α a (translate α c Q) = translate α (a + c) Q` for every `a`,
  `translate α 0 Q = Q`, and `c' ↦ translate α c' Q A` is measurable for every measurable `A`;
  `translate α c` maps the set of limit policies bijectively onto itself; it commutes with the
  mixtures `λ Q + (1 - λ) Q'` of two limit policies and with the mixtures `bind λ Q_θ` of a
  measurable family of limit policies; and if limit policies `Q_n → Q` weakly, then
  `∫ φ d(translate α c Q_n) → ∫ φ d(translate α c Q)` for every bounded continuous `φ`.
  *Differences*: weak continuity along sequences and by test functions (Modelling decisions);
  the bijection as `Set.BijOn`.
- **`act_relabel`** (`lem:g-act`(ii)). *Lean*: for a limit policy `Q` and permutations `σ, ρ`,
  `relabel α σ Q` is a limit policy, `risk α (relabel α σ Q) h = risk α Q (h ∘ σ⁻¹)`,
  `relabel α ρ (relabel α σ Q) = relabel α (σ * ρ) Q` (`σ * ρ = σ ∘ ρ`), and
  `relabel α σ (translate α c Q) = translate α c (relabel α σ Q)` for every `c`. *Differences*:
  none beyond the encodings.
- **`act_dup`** (`lem:g-act`(iii)). *Lean*: for an arm `k₀` and a limit policy `Q'` on the arms
  `Option α`, `Q'.map (dupMap α k₀)` is a limit policy on `α` and its risk at `h` is the risk of
  `Q'` at `h'`, `h'(some k) = h k`, `h'(none) = h k₀`, for any finite `α` (the paper exempts (iii)
  from $K\ge2$, l.782; the arm `k₀` gives $K\ge1$). *Differences*: the duplicated arm is any
  `k₀` (the paper's arm $1$), the extra arm is `none` (the paper's $K+1$).
- **`act_mixture`** (`lem:g-act`(iv)). *Lean*: for a family `Q_θ` of limit policies with
  `θ ↦ Q_θ(A)` measurable for every measurable `A` and a probability `λ` on a measurable space
  `Θ`, `bind λ Q` is a limit policy and `risk α (bind λ Q) h = ∫⁻ risk α Q_θ h dλ`.
  *Differences*: none beyond the encodings.
- **`huntStein_average`** (`lem:g-avg`). *Lean*: for a limit policy `Q` and the family
  `Qb C = (2C)⁻¹ • bind (Lebesgue on [-C, C]) (c ↦ translate α c Q)`: for `C > 0`, `Qb C` is a
  limit policy and `risk α (Qb C) h = (2C)⁻¹ ∫⁻_{[-C, C]} risk α Q (h - c𝟙) dc ≤ ⨆ h', risk α Q h'`;
  there are `C_n → ∞` and a probability `Q̄` with `Qb (C_n) → Q̄` weakly; and every such `Q̄` is
  invariant by every `translate α a` and has `⨆ h, risk α Q̄ h ≤ ⨆ h, risk α Q h`. *Differences*:
  limit points along sequences (Modelling decisions).
- **`embed_gaussian`** (`lem:embed`). *Lean*: for `T ≥ 1`, `μ₀`, `σ > 0`: every LML learner has a
  limit policy `Q` such that, for every `h`, the law of `(N_k(T)/T)_k` in the Gaussian bandit
  `(𝒩(μ₀ + σ h_k/√T, σ²))_k` is the image of `ℓ_h · Q` by `τ(1)`, and its expected regret at `T`
  is `σ √T risk α Q h`; and for every `H`, `σ √T valueOn α H ≤ inf_alg sup_{h ∈ H} R_T`, for every
  probability `Π`, `σ √T bayesValue α Π ≤ inf_alg ∫⁻ R_T dΠ`. *Differences*: the paper's `Q_π` is
  the law of a batched policy with grid `i/T` (Definition `def:g-pol`, not defined then; that part is in Open problems): the
  statement only asserts a limit policy with (i) and (ii), which is what the consequences use.
- **`local_gaussian_lower`** (`prop:u-local`(i)). *Lean*: for a compact `H` and `T ≥ 1`,
  `√T valueOn α H ≤ minimaxRegret E_T T`, `E_T` the Gaussian bandits `(𝒩(h_k/√T, 1))_k`,
  `h ∈ H`. *Differences*: the bound by $\sqrt T\,V^\flat(H)$ is not stated ($V^\flat$ was not
  defined then; $V^\flat(H)=V_K(H)$ is `prop:four`(b); that part is in Open problems).
- **`local_gaussian_tendsto`** (`prop:u-local`(ii)). *Lean*: for a compact `H`, for every
  `c < valueOn α H` eventually `c √T ≤ minimaxRegret E_T T`, and for every `c > valueOn α H`
  eventually `minimaxRegret E_T T ≤ c √T`. *Differences*: the limit in eventual form.
- **`local_gaussian`** (`cor:four-c`). *Lean*: the same limit for the box `[-M, M]^α`, `M > 0`.
  *Differences*: the limit in eventual form.
- **`gaussian_box_fixed_variance`** (`cor:u-gauss`, subclass $\sigma=\bar\sigma$). *Lean*: for
  `a < b`, `σ̄ > 0`, `M > 0` and natural `T ≥ (2σ̄M/(b - a))²`,
  `σ̄ √T valueOn α [-M, M]^α ≤ minimaxRegret` of the class `{gaussianReal μ σ̄² | μ ∈ [a, b]}`.
  *Differences*: none beyond the encodings.

- **`transfer_expFamily`** (`thm:lowEF`). *Lean*: for a σ-finite `ρ` on `ℝ` not a.e. constant,
  `θ₀ ∈ int Θ` (`Θ = integrableExpSet id ρ`, `ψ = cgf id ρ`), `μ₀ = ψ'(θ₀)`, `σ = √ψ''(θ₀)`,
  `β > 0` with `[θ₀ - β, θ₀ + β] ⊆ int Θ`, `C₃ = sup |ψ'''|` on that interval, `m₄` the fourth
  moment of the law of `(X - μ₀)/σ` under `ν_{θ₀} = ρ.expFamily id θ₀`, `v̄ = (5/3 + 2√(2/3)) m₄`,
  a compact `S ⊆ α → ℝ` with `H = sup_{h ∈ S} ‖h‖ > 0`, `T₁`, `η_T`, `ε_T` the paper's formulas
  (`K = card α`), and `ν T h` the bandit `k ↦ ν_{θ₀ + h_k/(σ√T)}`: for every natural `T ≥ T₁`,
  (0) `θ₀ + h_k/(σ√T) ∈ int Θ` for `h ∈ S` and every `k`; (i) for every learner there is a limit
  policy `Q` such that for every `h ∈ S` (with `ν T h` Markov) `R/(σ√T) ≤ r(Q, h) + e`,
  `r(Q, h) ≤ R/(σ√T) + e` with `e = 2Hη_T + (3/2)ε_T`, and `σ√T(1 - η_T)(r(Q, h) - ε_T)₊ ≤ R`,
  `R` the expected regret of the learner on `ν T h` at `T`; (ii)
  `σ√T(1 - η_T)(V_K(S) - ε_T)₊ ≤ minimaxRegret (ν T '' S) T`; (iii) for every probability `Π`
  on `α → ℝ` with `Π(Sᶜ) = 0`, `(1 - η_T)(B_K(Π) - ε_T)₊ ≤ inf_alg ∫⁻ R_h/(σ√T) dΠ`.
  *Differences*: the paper's `|·|` as two inequalities in `[0, ∞]`, the truncated subtraction
  (the bounds are trivial when it truncates), (ii) multiplied by `σ√T`; constants given by their
  defining equations; learners and rounds as in `minimaxRegret`. The paper's remark after the
  theorem (`η_T ≤ 1/2`, `ε_T = O(T^{-1/4})`, `Q̃` is the simulation policy of `def:lowsim`) is not
  part of the statement.
- **`transfer_perturbation`** (`prop:lowtilt`). *Lean*: for a probability `ν₀` on `ℝ` with an
  integrable identity and mean `μ₀`, a measurable bounded `g` with `∫ g dν₀ = 0`,
  `I = ∫ g² dν₀ > 0`, `G = sup_x |g x|`, `ṁ = ∫ (x - μ₀) g dν₀ > 0`, `c_g = ṁ/√I`, a compact `S`
  with `H > 0` as above, `Ḡ = G/√I`, `m₄` the fourth moment of the law of `g(X)/√I`, `v̄`,
  `λ'_T`, `ε'_T` the paper's formulas, and `ν T h` the bandit
  `k ↦ ν₀.withDensity (1 + (h_k/√(IT)) g)`: (0) for `|t| ≤ 1/G`, `ν₀.withDensity (1 + t g)` is a
  probability; (1) for every natural `T ≥ 4H²Ḡ²` and every learner there is a limit policy `Q`
  with `R/(c_g√T) ≤ r(Q, h) + ε'_T` and `r(Q, h) ≤ R/(c_g√T) + ε'_T` for every `h ∈ S` (with
  `ν T h` Markov); (2) `c_g ≤ (∫⁻ (x - μ₀)² dν₀)^{1/2}` in `[0, ∞]`. *Differences*: the `|·|` as two
  inequalities in `[0, ∞]`; the last claim in `[0, ∞]` (the second moment may be infinite);
  constants given by their defining equations.
- **`staircase_properties`** (`lem:staircase`). *Lean*: for `T ≥ 1`, `a : Fin (T + 1) → α` and
  `ℓ ≥ 0`, `staircase a ℓ` is continuous on `[0, ∞)`, each coordinate is monotone on `[0, ∞)`,
  `∑_k Γ_k(t) = t` for `t ≥ 0`, some `τ ∈ allocations α` equals `Γ` on `[0, 1]`, and for every
  `ℓ' ≥ 0` and `t ≥ 0`, `∑_k |Γ_k(a, ℓ)(t) - Γ_k(a, ℓ')(t)| ≤ 2 ∑_r |ℓ_r - ℓ'_r|`.
  *Differences*: 0-based indices; the supremum bound for every `t`.
- **`skorokhod_embedding`** (`lem:skor`). *Lean*: on a probability space with a pre-Brownian `B`
  with measurable coordinates and continuous paths, i.i.d. uniform `V_j` on `[0, 1]` independent
  of `B`, the filtration `𝔅_u = σ(V_j, j) ⊔ σ(B_v, v ≤ u)`, and a probability `ν̄` with
  `∫ y = 0`, `∫ y² = 1`, `y⁴` integrable, `m₄ = ∫ y⁴`, `v̄ = (5/3 + 2√(2/3)) m₄`: there are
  `ρ : ℕ → Ω → WithTop ℝ≥0` with `ρ 0 = 0`, nondecreasing, `𝔅`-stopping times, a.s. finite, the
  pairs `(ρ_{j+1} - ρ_j, B(ρ_{j+1}) - B(ρ_j))` independent and identically distributed,
  `B(ρ_1) ∼ ν̄`, `∫⁻ ρ_1 = 1`, `∫⁻ ρ_1² ≤ v̄`. *Differences*: everywhere-continuous paths; the
  encodings above.
- **`timechange_errors`** (`lem:timechange`). *Lean*: in the same setting, for every `ρ` with the
  properties that `skorokhod_embedding` asserts and `v = Var ρ_1`, for every `T ≥ 1`:
  `∫⁻ sup_{n ≤ T} (ρ_n - n)² ≤ 4 T v`, `∫⁻ (B(ρ_T) - B(T))² = ∫⁻ |ρ_T - T|`, and
  `∫⁻ |ρ_T - T| ≤ √(T v)`. *Differences*: "the stopping times of `lem:skor`" read as any family
  with its conclusions; the remark `v ≤ E ρ_1² ≤ v̄` is not stated.

- **`twoArm_majorant`** (`lem:K2-upper`). *Lean*: for `d, λ > 0`, `n ≥ 2`, `a, b ≥ 1` with
  `a + b ≤ n + 1` and every real `u`, `Ψ_{ab}(u) ≤ T^rem_{ab} min(g_1(u, I_{ab}), g_2(u, I_{ab}))`,
  and this bound equals `T^rem_{ab} d exp(-2d|u| - 2d² I_{ab})`, where `Ψ_{ab}` is the recursion
  `revealRec` (0 on the last diagonal, otherwise the minimum over the two arms of
  `(1/n) g_l(u, I_{ab})` plus the expectation of the next function at `u` plus a centred Gaussian of
  variance the increment of `I`), `I_{ab} = I^λ(a/n, b/n)` and `T^rem_{ab} = (n + 1 - a - b)/n`.
  *Differences*: the chain `≤ … = …` as two conjuncts.
- **`twoArm_semiconcave`** (`lem:K2-semi`). *Lean*: in the same setting, `Ψ_{ab}` is continuous; for
  every `u` and every `c > 4d² Ψ_{ab}(u)`, `(Ψ(u + η) + Ψ(u - η) - 2Ψ(u))/η² ≤ c` for all `η ≠ 0`
  near `0`; and for `x₀ < x₁` and `x ∈ [x₀, x₁]`,
  `Ψ(x) ≥ Ψ(x₀) + (x - x₀)/(x₁ - x₀) (Ψ(x₁) - Ψ(x₀)) - (d²(x₁ - x₀)²/2) sup_{[x₀, x₁]} Ψ`.
  *Differences*: the `limsup` in eventual form (it may be $-\infty$ in $\mathbb R$); `h` is
  `x₁ - x₀`; the supremum as `sSup` of the image (a maximum by continuity).
- **`twoArm_step_monotone`** (`lem:K2-step`(a)). *Lean*: for `d, λ > 0`, `n ≥ 2`, `h, u_max > 0` with
  `N = 2u_max/h`, and `a, b ≥ 1` with `a + b ≤ n`: `𝒮_{ab}` (`stepMap`) is monotone in both vectors
  for the componentwise order, and `𝒮_{ab}(c' - D𝟙, c'' - D𝟙) ≥ 𝒮_{ab}(c', c'') - D𝟙` for `D ≥ 0`;
  `𝒮_{ab}(c', c'')_i` is `y_i - e^{ab}_i` at the interior nodes and `min(0, y_i - e^{ab}_i)` at the
  nodes `0` and `N`, with `y_i` the minimum over the arms of
  `(1/n) g_l(u_i, I_{ab}) + ∑_j c_j Γ(u_i - u_j)` (`Γ` the Gaussian smoothing of the hat function
  with the variance of the arm's increment of `I`) and `e^{ab}_i` the interpolation error.
  *Differences*: `u_max > 0` (Modelling decisions).
- **`twoArm_certificate`** (`lem:K2-step`(b)). *Lean*: in the same setting, for a family
  `c : ℕ → ℕ → ℝ^{N+1}` with `c a b = 0` when `a + b = n + 1` and `c a b ≤ 𝒮_{ab}(c (a+1) b, c a (b+1))`
  when `a + b ≤ n` (`a, b ≥ 1`): for every `a, b ≥ 1` with `a + b ≤ n + 1` and every real `x`,
  `∑_j c a b j χ(x - u_j) ≤ Ψ_{ab}(x)`, and `∑_j c 1 1 j Γ_{I_{11}}(u_j) ≤ L_ε(d, λ)`, where
  `L_ε(d, λ) = ∫ Ψ_{11} d𝒩(0, I_{11})` (`revealValue`). *Differences*: `u_max > 0`; the family is a
  function on all of `ℕ × ℕ`, of which only the paper's indices enter.
- **`twoArm_minorant_exact`** (`prop:K2-Lexact`). *Lean*: for `d, λ > 0`, `n ≥ 2`, `h, u_max > 0`
  with `N = 2u_max/h` and every `δ ≥ 0`, `minorantOutput d λ n u_max h N δ ≤ L_ε(d, λ)`, where
  `minorantOutput` is `∑_j c^{(11)}_j Γ_{I_{11}}(u_j) - δ` for the vectors computed backward from
  `0` on the last diagonal by `y_i = y_i(c^{(a+1,b)}, c^{(a,b+1)}) - δ`, `c_i = y_i - e^{ab}_i`
  (interior), `min(0, y_i - e^{ab}_i)` (nodes `0`, `N`). *Differences*: `u_max > 0`; the computation
  is in real numbers, the paper's "exact real arithmetic".
- **`twoArm_tc_series`** (`lem:K2-series`). *Lean*: for a standard Brownian motion `B` on `(Ω, P)`,
  `b > 0`, `0 < S ≤ 1/4`, `v ≥ 0` and `μ = 2v`: the terms `tcClockTerm` sum to
  `∫ H ∧ S dP` (`H ∧ S` the first clock in `[0, S]` at which `|μs + B_s| ≥ b`, else `S`), the terms
  `tcExitTerm` sum to `E_- - 1/(1 + e^{2μb})` (`E_- = ∫ (1 - 4H) 1{|U| reaches b by S and U_H = -b}`),
  the terms `tcEndTerm` sum to `P_0 = P(|U| < b on [0, S] and U_S < 0)`, each with the paper's
  formula; and for `J ≥ 1` the three distances between these quantities and their partial sums of
  `J` terms are at most `(4 cosh(μb)/b) c_J`, `(1/(2b))(16 c_J + 2g_J/ω_J)`,
  `g_J(μ + ω_J)/(b ω_J²)`. *Differences*: the series as `HasSum` (absolute convergence); the
  Brownian motion as in `skorokhod_embedding`.
- **`twoArm_tc_tail`** (`lem:K2-tail`). *Lean*: in the same setting, for `v ≥ 0`,
  `r_TC(v) ≤ 2b + 2v e^{-4vb} + 2v(1 - 4S) Φ(-2v√S)` with `r_TC(v) = 2v [2E[H ∧ S] + E_- + (1 - 4S)P_0]`
  (`tcRisk`, drift `2v`) and `Φ` the standard Gaussian distribution function; and if `4bV₁ ≥ 1` and
  `2V₁√S ≥ 1`, the right side is antitone on `[V₁, ∞)`. *Differences*: `r_TC` is the formula
  `(eq:K2-rho)`, not the risk of a policy (that is `lem:K2-rho`, `twoArm_tc_risk`).
- **`twoArm_tc_cell`** (`lem:K2-cell`). *Lean*: in the same setting, for `J ≥ 1`,
  `r_TC(v) ≤ r_{TC,J}(v) + ε_J(v)` for `v ≥ 0`, and for `0 ≤ v < w ≤ 4` and `x ∈ [v, w]`,
  `r_TC(x) ≤ max(r_{TC,J}(v) + ε_J(v), r_{TC,J}(w) + ε_J(w)) + (2 + 16√S)(w - v)/2`, where
  `r_{TC,J}` is the formula with the three series truncated after `J` terms and `ε_J` the paper's
  error. *Differences*: the supremum bound at every point of the cell.
- **`twoArm_tc_lipschitz`** (`lem:K2-lip`, first claim). *Lean*: in the same setting, for every
  `v ≥ 0`, `r_TC` has a derivative `r'` within `[0, ∞)` at `v` with `|r'| ≤ 2 + 4v√S`.
  *Differences*: the derivative within `[0, ∞)` (right derivative at `0`), whose existence is
  asserted; the claim on `TC_δ` is `twoArm_tc_lipschitz_batched`.

- **`discrete_isLimitPolicy`** (`lem:g-disc`(b)). *Lean*: on a strong model, for every discrete
  policy `π`, `π.law P U Y` is a limit policy. *Differences*: none.
- **`discrete_likelihood`** (`lem:g-disc`(c)). *Lean*: on a strong model, for every discrete policy
  `π` and `h`: for every bounded measurable `Ψ` on `ℝ × C([0,1], ℝ^α)`,
  $\int\Psi(U,X^h)\,dP=\int\ell_h(X,\tau)\Psi(U,X)\,dP$ (the policy run on `drift α h Y` and on
  `Y`); the image of `P` by the run on `drift α h Y` is `Q^π.withDensity ℓ_h`; and
  `π.risk P U Y h = risk α Q^π h`. *Differences*: $\Psi$ is defined for all $u\in\mathbb R$.
- **`discrete_dense`** (`lem:g-step`). *Lean*: on a strong model, for every limit policy `Q` there
  are discrete policies `π n` with the uniform grids of `n + 1` cells such that
  $\int\varphi\,dQ^{\pi_n}\to\int\varphi\,dQ$ for every bounded continuous $\varphi$; and the set of
  limit policies in `ProbabilityMeasure (Omega α)` is the closure of the set of the laws $Q^\pi$.
  *Differences*: the sequence starts at $n+1=1$ cell (the paper's index $n\ge1$).
- **`batched_dense`** (`lem:g-dense`). *Lean*: the same with batched policies with continuous rules
  (`IsBatchedContinuous`), any grids. *Differences*: none.
- **`bridge_batched`** (`lem:g-bridge`). *Lean*: on a strong model, for every discrete policy `π`
  there is `πb` with `πb.IsBatched` and `πb.grid = π.grid` such that, for every `h`, the
  allocations of `πb` and `π` run on `drift α h Y` have the same law, and
  `πb.risk P U Y h = π.risk P U Y h`. *Differences*: none.
- **`batched_continuous_values`** (`cor:g-cont`). *Lean*: on a strong model, for a compact `H` and a
  probability `prior` with $\int^-\mathrm{spr}\,d\Pi<\infty$: `batchedValueOn α P U Y H = valueOn α H`,
  `valueOn α H` is the infimum over `π.IsBatchedContinuous` of $\sup_{h\in H}r(\pi,h)$, and
  `bayesValue α prior` the infimum over the same policies of $\int^-r(\pi,h)\,\Pi(dh)$.
  *Differences*: values in $[0,\infty]$; none in substance. Its first identity is also the first
  part of `prop:four`(b) on $V^\flat$, which `four_local` did not freeze; it is cited as `cor:g-cont`
  only, so `prop:four`(b) has its own statement `four_batched` below.

- **`discrete_cell_law`** (`lem:g-disc`(a)). *Lean*: on a strong model, for a discrete policy
  `π`, `h : α → ℝ` and cell `i : Fin π.grid.m`, under `Yh = drift α h Y`: the restarted paths
  `restartPath (toNNReal (τ_k(t_i))) Yh_k` are independent of `(U, X stopped at t_i)` and have the
  same law as `Yh`; and for bounded measurable `φ, ψ`,
  $\int\varphi(U,X|_{[0,t_i]})\psi(\mathrm{cellPath}\,i\,X)\,dP=\int\varphi(U,X|_{[0,t_i]})\int\psi(\mathrm{scaledDriftPath}\,h\,b_i\,Y)\,dP\,dP$
  with $b_{ik}=(t_{i+1}-t_i)p_{ik}$. *Differences*: conditional laws stated by independence plus
  marginal law (for $Y^{(i)}$) and by test functions (for $c_i$).
- **`realize_discrete`** (`lem:g-real`). *Lean*: on a strong model `(P, U, Y)`, given any
  probability space `(Ω', P')` with a filtration `G` on `[0, 1]`, a `K`-dimensional `G`-Brownian
  motion `B` (adapted, continuous paths, `B 0 = 0`, increments `B t - B s` independent of `G s`
  with law $\mathcal N(0,(t-s)I_K)$), a grid `g`, `G (t_i)`-measurable simplex-valued proportions
  `p i`, and random continuous paths `X, τ` starting at `0` satisfying the cell recursions
  `τ(t) = τ(t_i) + (t - t_i) p_i` and `X_k(t) = X_k(t_i) + √(p_{ik})(B_k(t) - B_k(t_i))`, there
  exists a discrete policy `π` with `π.grid = g` and `π.law P U Y = P'.map (X, τ)`. *Differences*:
  standard increment characterization of a filtered Brownian motion; strong model arbitrary.
- **`four_batched`** (`prop:four`(b), batched value $V^\flat$). *Lean*: on a strong model, for
  every compact `H ⊆ α → ℝ`, `batchedValueOn α P U Y H = valueOn α H`, and
  `value α = ⨆ M > 0, batchedValueOn α P U Y [-M, M]^α`. *Differences*: `lim_{M → ∞}` as `⨆ M > 0`
  (monotone in $M$), matching `four_local`.
- **`local_gaussian_lower_batched`** (`prop:u-local`(i), batched value $V^\flat$). *Lean*: on a
  strong model, for compact `H` and `T ≥ 1`, `√T batchedValueOn α P U Y H ≤ minimaxRegret E_T T`
  and `√T batchedValueOn α P U Y H = √T valueOn α H`. *Differences*: completes `local_gaussian_lower`.
- **`embed_gaussian_batched`** (`lem:embed`, batched policy $\pi^\flat$). *Lean*: on a strong
  model, for `T ≥ 1`, `μ₀`, `σ > 0` and every LML learner `alg`, there is a batched policy `πb`
  with grid `TimeGrid.uniform T` whose law `πb.law P U Y` is a limit policy satisfying (i) and (ii)
  of `embed_gaussian`. *Differences*: completes `embed_gaussian`.
- **`usual_augmentation`** (`lem:g-UA`). *Lean*: for a probability `Q` on `Omega α` and an
  `(filtration α)`-adapted integrable continuous-path process `M : [0, 1] → Omega α → ℝ`,
  `Martingale M (filtration α) Q` iff `Martingale M ((filtration α).rightCont.nullAugment Q) Q.completion`
  on `NullMeasurableSpace (Omega α) Q`. *Differences*: holds for every probability `Q` on `Omega α`;
  uses Mathlib's `Filtration.rightCont`, `NullMeasurableSpace`, `Q.completion` and Tau Ceti's
  `Filtration.nullAugment`.
- **`simulated_isLimitPolicy`** (`lem:simW`). *Lean*: on a strong model `(P, U, Y)`, for `T ≥ 1`,
  an LML learner `alg`, a fallback arm `k₀`, `armFiltration`-stopping times `ϱ k j` (`j ≤ T`) with
  `ϱ k 0 = 0`, nondecreasing up to `T` and a.s. finite, a measurable `z : ℝ × ℝ → ℝ`, and
  measurable randomization maps `u₀ : ℝ → ℕ → [0, 1]` and `u' : α → ℕ → ℝ → ℝ`: `simLaw` is a
  limit policy, and for every `h`, `risk α (simLaw ...) h = ∫⁻ ofReal ((∏ k, exp (h k * Y_k(1) - h_k² / 2)) * loss α h (simRun ...)) ∂P`.
  *Differences*: LML's `Algorithm` and `Bandits.ArrayModel`; arbitrary measurable `u₀, u'` of `U`
  (the paper fixes i.i.d. uniform maps of `U`, not used by `lem:simW`); fallback arm `k₀` instead
  of arm `1`; integral in `ℝ≥0∞`.

- **`screen_deviation`** (`lem:u-dev`). *Lean*: on a probability space, for i.i.d. real variables
  `X i` (`iIndepFun`, each identically distributed to `X 0`) with `∫ X 0 = μ` and
  `X 0 - μ` sub-Gaussian with parameter `σ_p²` (`σ_p > 0`), `N ≥ 1`, `A > 0`, and
  `D'(ω) = excess σp A N μ (X · ω) = max_{n ∈ [N]} (|(X_0 + ⋯ + X_{n-1})/n - μ| - ρ_n)_+`: for every
  `x ≥ 0`, `P(D' > x) ≤ 2e^{-A/2} ∑_{ℓ ≥ 0} 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8σ_p²))` (in `[0, ∞]`);
  `P(D' > 0) ≤ 4e^{-A/2}`; `∫⁻ D' ≤ C_D σ_p e^{-A/2}/√N` with `C_D = 2√(2π)/(1 - 1/√2)`; and
  `C_D < 17.2`. *Differences*: 0-based indices; the sub-Gaussian bound as `HasSubgaussianMGF`
  (with the integrability of the exponential moments that the paper's inequality presupposes);
  `σ_p > 0` from `def:class`; values in `[0, ∞]`.
- **`screen_survivors`** (`lem:u-survive`). *Lean*: for ordered finite arms (`K ≥ 2`), laws
  `ν_k ∈ 𝒞(a, b, σ̄, σ_p)` (`a < b`, `0 < σ̄ ≤ σ_p`) with means `μ_k`, `A > 0`, `N ≥ 1` and any table
  `x`, writing `S_n` for `active`, `ρ_n` for `radius`, `D_k` for `excess σp A N μ_k (x k)` and
  `D = ∑ D_k`: (i) for every cycle `n + 1 ≤ N` and every `i ∈ S_n` that maximizes
  `μ̂_·(n+1)` over `S_n` and is the smallest such, `i ∈ S_{n+1}`, and every `k ∈ S_n ∖ S_{n+1}` has
  `μ_k - D_k - D_i < μ_i`; (ii) for every `n ≤ N` some `i ∈ S_n` has `μ_i ≥ max μ - 2D`; (iii) for
  `1 ≤ n ≤ N` and `k ∈ S_n`, `max μ - μ_k ≤ 4ρ_n + 4D`; (iv) for `i, j ∈ S_N`,
  `μ_i - μ_j ≤ 4ρ_N + 2D`, and the smallest maximizer `i₀` of `μ̂_·(N)` over `S_N` has
  `|μ̂_{i₀}(N) - μ_{i₀}| ≤ ρ_N + D`. *Differences*: the cycle `n ∈ [N]` written `n + 1`; `i_n`, `i_0`
  by their defining properties; "`max_{S_n} μ ≥ μ⋆ - 2D`" as an existential; the "in particular"
  of (ii) is its case `n = N`; `N` any natural number `≥ 1`.
- **`screen_cost`** (`lem:u-cost`). *Lean*: in the same setting with `A ≥ 8`, for every arm `k`,
  `(max μ - μ_k) · pulls σp A N x k ≤ (b - a) + 16σ_p√(AN) + 8N ∑_j D_j`, where `pulls` counts the
  cycles `n ∈ [N]` with `k ∈ S_{n-1}`. *Differences*: none beyond the encodings.
- **`variance_estimate`** (`lem:u-var`). *Lean*: for `ν ∈ 𝒞(a, b, σ̄, σ_p)` (`a < b`,
  `0 < σ̄ ≤ σ_p`), `N ≥ 1`, independent `X_0, …, X_{N-1}` of law `ν` and `η ∈ (0, 1]`, the
  probability that `|(1/N) ∑_i (X_i - X̄)² - Var(ν)| > η σ̄²` is at most
  `64σ_p⁴/(Nη²σ̄⁴) + 2/(Nη)`. *Differences*: 0-based sample; the probability in `[0, ∞]`.
- **`transfer_continuous`** (`thm:u-transfer`(i)). *Lean*: on a strong model, for a discrete policy
  `π` with `π.IsPathContinuous`, `(h, v) ↦ π.riskVar P U Y h v` is continuous (values in `[0, ∞]`)
  on `ℝ^α × [0, ∞)^α`. *Differences*: the risk in `[0, ∞]` (finite, at most `max h - min h`);
  part (ii) of the theorem is the next statement.
- **`transfer_uniform`** (`thm:u-transfer`(ii)). *Lean*: on a strong model, for a discrete policy `π`
  with `π.IsPathContinuous`, a compact `Θ ⊆ ℝ^α × [0, ∞)^α`, `C₃ : ℝ≥0` and an enumeration `e` of
  the arms: for every `ε > 0`, for all `T` large enough, for every bandit `ν` whose arms have finite
  second moments, every `m₀` and every `sc > 0`, if `h_k = (μ_k - m₀) √T / sc` and
  `v_k = Var(ν_k) / sc²` form a point of `Θ` and `∫⁻ |x - μ_k|³ dν_k ≤ C₃ sc³` for every `k`, then
  `coreRegret e π T m₀ sc ν / (sc √T)` and `π.riskVar P U Y h v` differ by at most `ε` (two
  inequalities in $[0,\infty]$). *Differences*: the supremum in the eventual form; `sc` for
  $\sigma$; the arm order `e`; the third moment in $[0,\infty]$; rounds from $0$.
- **`screenCore_upper`** (`thm:u-upper`). *Lean*: for finite arms `α` (`K ≥ 2`) with an
  enumeration `e`, `a < b`, `0 < σ̄ ≤ σ_p` and `ε ∈ (0, 1]`, there are `δ ∈ (0, 1/2]`, `A ≥ 8`, a
  discrete policy `π` continuous in the observed path, and `T₁`, such that for every `T ≥ T₁` and
  every bandit `ν` whose arms are in `subGaussClass a b σ̄ σ_p`, the regret of
  `SC(δ, A, π)` at horizon `T` — the average over `U` uniform on `[0, 1]` and i.i.d. standard
  Gaussian `G_t` of LML's regret of the deterministic learner `ScreenCore.algorithm e σ̄ σ_p δ A π T
  (U, G)` — is at most `(σ̄ V_K + (3σ̄ + 4) ε) √T` in `[0, ∞]`. *Differences*: the arm order of the
  paper is the enumeration `e`, chosen first (any one); the randomized policy is the family of its
  deterministic learners, and its regret the average of theirs (Modelling decisions, Screen-Core as
  a learner); rounds from `0`; values in `[0, ∞]`; the supremum over the class as a bound for each
  instance. The last sentence of the theorem is `upper_bound`.

- **`twoArm_reduction_integral`** (`lem:K2-gauss`(i)). *Lean*: for `λ ≥ 0` and `o` with
  `t(o) + λ > 0`, there is a measurable `C > 0` on the pairs of paths such that for every `v` and
  paths `y`, $\int^-\ell_{(m+v,m-v)}(o)(y)\,\pi_\lambda(dm)=C(y)\exp(2vU^\lambda(o)(y)-2v^2I^\lambda(o))$,
  with $\pi_\lambda=\mathcal N(0,1/\lambda)$ for $\lambda\ne0$ and Lebesgue for $\lambda=0$; and,
  on a strong model with arms `Fin 2`, for every s-finite $\rho$, Borel $A$ and $E\in\mathcal K_o$,
  $\int^-_A\int^-\mathbb P_{(m+v,m-v)}(E)\,\pi_\lambda(dm)\,\rho(dv)=\int^-_E C(y)\int^-_A
  \exp(2vU^\lambda(o)(y)-2v^2I^\lambda(o))\,\rho(dv)\,\mathbb Q^0(d\zeta,dy)$, where
  $\mathbb P_h$ is the law of the data $(\zeta,\mathrm{drift}\,h\,(Y))$ and $\mathbb Q^0=\mathbb P_0$.
  *Differences*: the first claim is pathwise; the posterior claim as the density of the joint law of
  $(v,\text{data})$ on $\sigma(v)\otimes\mathcal K_o$ with respect to $\rho\otimes\mathbb Q^0$;
  $\rho$ s-finite; integrals in $[0,\infty]$.
- **`twoArm_reduction_prior`** (`lem:K2-gauss`(ii)). *Lean*: on a strong model with arms `Fin 2`,
  for `λ > 0` and `o ≤ o'`: for every `v` and `E ∈ 𝒦_o`, $\mathbb P_v(E)=\int^-_E
  \exp(2vU^\lambda(o)-2v^2I^\lambda(o))\,d\mathbb Q$; under $\mathbb Q$ the increment
  $U^\lambda(o')-U^\lambda(o)$ generates a $\sigma$-field independent of $\mathcal K_o$ and has law
  $\mathcal N(0,I^\lambda(o')-I^\lambda(o))$; $U^\lambda(0)=0$ $\mathbb Q$-a.s. and $I^\lambda(0)=0$.
  *Differences*: the model is a strong model; $U^\lambda(0)=0$ almost surely.
- **`twoArm_reduction_fixed`** (`lem:K2-gauss`(iii)). *Lean*: on a strong model with arms `Fin 2`,
  for `o ≤ o'` with `t(o) > 0`: for all `m, v, ω`, $U^0(o)$ of the paths drifted by $(m+v,m-v)$
  equals $2vI^0(o)+N(o)(Y(\omega))$; $N(o')-N(o)$ is independent of
  $\bigvee_{p\le o,\,t(p)>0}\sigma(N(p))$ under `P`, with law $\mathcal N(0,I^0(o')-I^0(o))$.
  *Differences*: pathwise identity; $N$ a function of the Brownian paths only.
- **`twoArm_cost`** (`lem:K2-cost`). *Lean*: on a strong model with arms `Fin 2`, for `λ, d > 0`,
  every `o` and `E ∈ 𝒦_o`: $2d\cdot\frac12\,\mathbb P_{-d}(E)=\int_Eg_1(U^\lambda(o),I^\lambda(o))\,d\mathbb Q$
  and $2d\cdot\frac12\,\mathbb P_{d}(E)=\int_Eg_2(U^\lambda(o),I^\lambda(o))\,d\mathbb Q$.
  *Differences*: probabilities as real numbers; Bochner integrals.
- **`twoArm_box_prior`** (`lem:K2-box`). *Lean*: on a strong model with arms `Fin 2`, for
  `λ, d > 0`, $\inf_{\pi\text{ batched}}\int^-r(\pi,h)\,\Pi_{\lambda,d}(dh)\le V_2$.
  *Differences*: values in $[0,\infty]$; none in substance.
- **`twoArm_relaxation`** (`prop:K2-relax`). *Lean*: on a strong model with arms `Fin 2`, for
  `λ, d > 0` and `n ≥ 2`: every batched `π` has $L_\varepsilon(d,\lambda)\le\int^-r(\pi,h)\,
  \Pi_{\lambda,d}(dh)$; hence $L_\varepsilon(d,\lambda)\le B^\flat(\Pi_{\lambda,d})$ and
  $L_\varepsilon(d,\lambda)\le V_2$ (`revealValue d lam n` through `ENNReal.ofReal`).
  *Differences*: values in $[0,\infty]$; none in substance.

- **`twoArm_bayes_recursion`** (`lem:K2-dp`). *Lean*: on a strong model with arms `Fin 2`, for
  `d > 0` and `n ≥ 3`: (1) for every `m`, the infimum over the discrete policies `π` with
  `IsLatticePolicy n π` of $\frac12[r(\pi,(m+d,m-d))+r(\pi,(m-d,m+d))]$ is
  `ENNReal.ofReal (bayesRiskEps d n)`, $B_\varepsilon(d)=2d/n+\E[R_{11}(\sqrt{1/(2n)}Z)]$;
  (2) some `π` with `IsLatticePolicy n π` follows the Bayes decisions (`IsBayesLatticePolicy d n π`:
  at the decision time $t_i$, $i\ge1$, where the allocation is $(a/n,b/n)$, arm `0` iff
  $\varepsilon g_1(u,I_{ab})+\E[R_{a+1,b}(u+s^{(1)}_{ab}Z)]\le\varepsilon g_2(u,I_{ab})+
  \E[R_{a,b+1}(u+s^{(2)}_{ab}Z)]$ at the current value $u$ of $\bar U$); (3) every such policy has
  the average risk $B_\varepsilon(d)$ for every `m`. *Differences*: the minimum as an infimum plus a
  policy attaining it; values in $[0,\infty]$; $\Pi_\varepsilon$ and the Bayes policy as properties
  of the proportions of the run (Modelling decisions); arm $1$ is `0`.
- **`twoArm_tc_risk`** (`lem:K2-rho`). *Lean*: on a strong model with arms `Fin 2`, and for any
  standard Brownian motion `B` (measurable coordinates, continuous paths) on any probability space
  `(Ω', P')`, for `b > 0`, `0 < S ≤ 1/4`, `v ≥ 0` and every `m`: the risk of $\mathrm{TC}(b,S)$ at
  $(m+v,m-v)$ is `ofReal` of `tcRisk P' B b S v` $=2v[2\E[H\wedge S]+E_-+(1-4S)P_0]$, computed for
  $\mu s+B_s$, $\mu=2v$; and its risk at $(m-v,m+v)$ is the same. *Differences*: the Brownian motion
  of the formula is any one (only its law matters); $r_{\mathrm{TC}}(-v)=r_{\mathrm{TC}}(v)$ as the
  equality of the risks at $(m-v,m+v)$ and $(m+v,m-v)$; values in $[0,\infty]$.
- **`twoArm_tc_batched`** (`lem:K2-conv`). *Lean*: on a strong model with arms `Fin 2`, for `b > 0`,
  `0 < S ≤ 1/4` and `M > 0`: (1) for every `ε > 0` there is `N₀` such that for every `N ≥ N₀` with
  `4SN ∈ ℕ`, every `m` and every `|v| ≤ M`, the risks of `tcBatched b S N` and of $\mathrm{TC}(b,S)$
  at $(m+v,m-v)$ differ by at most `ε`; (2) $V^\flat([-M,M]^2)\le\sup_v r(\mathrm{TC}(b,S),(v,-v))$;
  (3) $V_2\le\sup_v r(\mathrm{TC}(b,S),(v,-v))$. *Differences*: the limit as $\delta=1/N\to0$ written
  with $\varepsilon$ and $N_0$, uniform in $m$ as well; $|a-r|\le\varepsilon$ as two inequalities in
  $[0,\infty]$; $r_{\mathrm{TC}}(v)$ as the risk of the policy at $(v,-v)$. Every
  $S\in(0,\frac14]$ is kept, as in the paper; for an irrational $S$ no $\delta$ is admissible, so
  (1) says nothing and (2), (3) do not follow from the paper's proof (erratum E2: a proof gap,
  the claims still hold).
- **`twoArm_tc_lipschitz_batched`** (`lem:K2-lip`, second claim). *Lean*: on a strong model with
  arms `Fin 2`, for `b > 0`, `0 < S ≤ 1/4`, `N > 0` with `4SN ∈ ℕ` and every `m`: for every `v ≥ 0`,
  $v\mapsto r(\mathrm{TC}_{1/N}(b,S),(m+v,m-v))$ (`toReal` of the risk of `tcBatched b S N`) has a
  derivative `r'` within `[0, ∞)` at `v` with `|r'| ≤ 2 + 4v√S`. *Differences*: the derivative
  within `[0, ∞)`, as in `twoArm_tc_lipschitz`; the real value of the risk (finite: at most $2v$).
  Since version 4 (erratum E2), the paper's admissible $\delta$ are all $\delta=1/N$, for the
  policy whose grid contains $4S$: this statement is the case $4SN\in\mathbb N$, where the two
  grids coincide; `twoArm_tc_lipschitz_batched_v2` states the claim of version 4.
- **`twoArm_tc_batched_v2`** (`lem:K2-conv`, version 4, erratum E2). *Lean*: on a strong model with
  arms `Fin 2`, for `b > 0`, `0 < S ≤ 1/4` and `M > 0`: (1) for every `ε > 0` there is `N₀` such
  that for every `N ≥ N₀`, every `m` and every `|v| ≤ M`, the risks at $(m+v,m-v)$ of
  `tcBatchedEnd b S N` (the test-then-commit policy on the grid $\{j/N:j\le N\}\cup\{4S\}$,
  testing until the batch end $4S$) and of $\mathrm{TC}(b,S)$ differ by at most `ε`;
  (2) $V^\flat([-M,M]^2)\le\sup_v r(\mathrm{TC}(b,S),(v,-v))$;
  (3) $V_2\le\sup_v r(\mathrm{TC}(b,S),(v,-v))$. *Differences*: the limit as $\delta=1/N\to0$
  written with $\varepsilon$ and $N_0$, along every $N\ge1$ (the paper's batch lengths with
  $1/\delta\in\mathbb N$), uniform in $m$ as well; $|a-r|\le\varepsilon$ as two inequalities in
  $[0,\infty]$; $r_{\mathrm{TC}}(v)$ as the risk of the policy at $(v,-v)$. It is the statement of
  `twoArm_tc_batched` with the policy of version 4 and without the condition $4SN\in\mathbb N$; the
  claims (2) and (3) are the same.
- **`twoArm_tc_lipschitz_batched_v2`** (`lem:K2-lip`, second claim, version 4). *Lean*: on a strong
  model with arms `Fin 2`, for `b > 0`, `0 < S ≤ 1/4`, every `N > 0` and every `m`: for every
  `v ≥ 0`, $v\mapsto r(\mathrm{TC}_{1/N}(b,S),(m+v,m-v))$ (`toReal` of the risk of
  `tcBatchedEnd b S N`) has a derivative `r'` within `[0, ∞)` at `v` with `|r'| ≤ 2 + 4v√S`.
  *Differences*: as `twoArm_tc_lipschitz_batched`: the derivative within `[0, ∞)`, the real value
  of the risk (finite: at most $2v$); every $\delta=1/N$ is admissible (version 4).
- **`clock_brownian`** (`lem:g-time`). *Lean*: on a probability space with a filtration `H` on
  `ℝ≥0`, let `Z, C : ℝ≥0 → Ω → α → ℝ` be adapted with continuous paths, `Z 0 = C 0 = 0`, with
  `c₋ (t - u) ≤ C_k(t) - C_k(u) ≤ c₊ (t - u)` for `u ≤ t` (`0 < c₋ ≤ c₊`, every `ω`), and
  `exp(∑ h_k Z_k - ½ ∑ h_k² C_k)` a martingale for every `h`; let `Yhat : ℝ → Ω → α → ℝ` satisfy
  `Yhat (C_k(t)) k = Z_k(t)`. Then for every `s`, the processes
  `r ↦ Yhat(C_k(s) + r) k - Yhat(C_k(s)) k` are, for each `k`, pre-Brownian (Mathlib's
  `IsPreBrownianReal`), independent across `k`, continuous, and the whole process is independent
  of `H s`. *Differences*: `Ŷ = Z ∘ C⁻¹` by its defining equation (it fixes `Yhat` on `[0, ∞)`,
  the only values read); `K` independent standard Brownian motions as per-arm `IsPreBrownianReal`
  + `iIndepFun` + continuous paths (the convention of `IsStrongModel`); the case `s = 0` of the
  paper is the instance `s = 0`. Witness: one arm on Wiener measure (see Modelling decisions,
  `lem:g-time`).
- **`restart_level`** (`lem:g-restart`(a)). *Lean*: given a sub-σ-algebra `G`, a `K`-dimensional
  standard Brownian motion `Y` (coordinates measurable for the σ-algebra `mΩ` of the space, not
  for `G`; continuous paths, per-arm
  `IsPreBrownianReal`, independent arms) independent of `G`, and a `G`-measurable
  `b : Ω → α → ℝ≥0`, the process `r ↦ Y(b_k + r) k - Y(b_k) k` is a `K`-dimensional standard
  Brownian motion (same description, without measurability), independent of
  `G ⊔ σ(Y(r ∧ b_k) k : r, k)`. *Differences*: none beyond the encoding of Brownian motion.
- **`restart_scaling`** (`lem:g-restart`(b)). *Lean*: same setting with `G`-measurable
  `c : Ω → α → ℝ≥0`, `c > 0`; the process `r ↦ Y(c_k r) k / √c_k` is a `K`-dimensional standard
  Brownian motion independent of `G`. *Differences*: none beyond the encoding of Brownian motion.

## Open problems

- **Screen-Core** (`def:sc`), the discretization (`def:u-disc`), `thm:u-upper` and
  `thm:u-transfer`(ii). The thirteenth statements pull request defined Screen-Core as learners
  with the modelling planned here (Modelling decisions, Screen-Core as a learner) and froze
  `thm:u-upper` (`screenCore_upper`). The two parts that remained are frozen by the fourteenth one
  (SC1, SC2): `thm:u-transfer`(ii) (`transfer_uniform`), on the discretization as a learner
  (`ScreenCore.coreAlgorithm`), and the Screen-Core claim of `thm:main`(ii)
  (`upper_bound_screenCore`), which is Step 7 of the proof of `thm:u-upper` applied to
  `screenCore_upper`. Both are proved (2026-12-24): `transfer_uniform` by Skorokhod's embedding of
  the truncated rewards, not by the paper's martingale functional central limit theorem and
  representation theorem (row `thm:u-transfer`). `upper_bound` (already frozen) is the consequence
  for $R^\star$: its proof needs, besides `screenCore_upper`, that the minimax regret over LML's
  behavioural learners is at most the worst-case regret of a policy with an external randomization;
  this is proved (Kuhn's theorem, `Learning.exists_algorithm_lintegral_hist_eq`, and
  `minimaxRegret_le_iSup_randomizedRegret` in `Incognita/StochasticBandits/RandomizedMinimax.lean`).
  For the proof of `screenCore_upper`, the deterministic part of `thm:u-transfer`(ii) is proved for
  arbitrary reward arrays (`tendsto_pullCount_coreArm`, `coreArm_congr`,
  `Incognita/P001/CoreRun.lean`), and (ii) itself for the instances with fourth moments at most
  $C_4\sigma^4$ and local variances in $[v_{\min},v_{\max}]$, $v_{\min}>0$
  (`transfer_discretization`, `Incognita/P001/TransferDiscretization.lean`), which contain the
  virtual instances of Step 4 of the proof of `thm:u-upper` on the good event (sub-Gaussian rewards
  plus Gaussian noise, $v_k\in[1-\eta,1+\eta]$). The decomposition
  `(eq:u-decomp)` (Step 1) is proved as an equality (`expectedRegret_eq_lintegral`), and so are the
  ingredients of Step 4, for given $M$ and $C_4$ (`exists_core_policy`). `screenCore_upper`,
  `upper_bound`, `tendsto_minimaxRegret` and the five limits of `cor:examples` are proved
  (2026-12-22, `Incognita/P001/ScreenCoreUpper.lean`, `MainTheorem.lean`, `Examples.lean`): every
  frozen statement of the paper before the fourteenth statements pull request is proved.
- **Appendix `sec:app-K2`** is frozen (eleventh statements pull request): `lem:K2-dp`,
  `lem:K2-rho`, `lem:K2-conv` and the second claim of `lem:K2-lip`, with the definitions of
  `def:K2-rec` and `def:K2-tc` (`TwoArmPolicies.lean`). Erratum E2 (`lem:K2-conv` for an irrational
  $S$) is a proof gap: the frozen statement keeps every $S\in(0,\frac14]$. Version 4 of the paper
  fixes it (the grid of $\mathrm{TC}_\delta(b,S)$ contains $4S$); the twelfth statements pull
  request froze `twoArm_tc_batched_v2` and `twoArm_tc_lipschitz_batched_v2`. The statements of
  version 3 stay (the case $4SN\in\mathbb N$; not superseded). Their proofs follow from those of
  version 4 by `tcBatchedEnd_eq_tcBatched` (`TwoArmGridTest.lean`): when $4SN\in\mathbb N$,
  `tcBatchedEnd b S N = tcBatched b S N`.
- **The appendix results not frozen yet** (owner, 2026-12-01: every result is frozen). All of
  Appendix `sec:app-game` (`lem:g-UA`, `lem:g-V`, `lem:g-like`, `lem:g-compact`, `lem:g-cont`,
  `lem:g-min`, `lem:g-disc`, `lem:embed`, `lem:g-real`, `lem:g-step`, `lem:g-dense`, `lem:g-bridge`,
  `cor:g-cont`, `lem:g-act`, `lem:g-avg`, `prop:four`) and all of Appendix `sec:app-lower`
  (`thm:lowEF`, `prop:lowtilt`, `lem:skor`, `lem:timechange`, `lem:staircase`, `lem:simW`) are now
  frozen, and so is all of Appendix `sec:app-K2` (above). `lem:u-dev`, `lem:u-survive`,
  `lem:u-cost`, `lem:u-var` and `thm:u-transfer`(i) are frozen (ninth statements pull request) and
  `thm:u-upper` (thirteenth). The parts of results that were left, `thm:u-transfer`(ii), the
  Screen-Core claim of `thm:main`(ii) and the limit of `prop:four`(b), are frozen (fourteenth).
- **(H$_{\mathrm{fp}}$)**: resolved by the version of 2026-12-04 (erratum E1, owner's decision: a
  result of the library is proved in exact arithmetic). `prop:K2`, `prop:K2-Lnum` and
  `prop:K2-Unum`, whose hypothesis (H$_{\mathrm{fp}}$) is about the vectors computed by two
  double-precision runs (not data of the paper), are now remarks: numerical evidence, nothing to
  freeze. The proved bounds on $V_2$ are those of `thm:bounds` (`bounds`, frozen). The part in exact
  arithmetic, the former `prop:K2-Lnum`(i), is the new proposition `prop:K2-Lexact`; it and the
  lemmas of Appendix `sec:app-K2` are frozen once the definitions of that appendix exist. No frozen
  statement changed.
- **Exclusion of `value`** (settled): that $V_K$ is not $0$ is the lower bound of `thm:bounds`, proved
  (`Incognita.P001.bounds`), with `kappa_pos` and `lambdaK_pos`.
