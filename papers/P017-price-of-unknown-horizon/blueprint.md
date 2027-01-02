# Blueprint of P017-price-of-unknown-horizon

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 31 results to freeze (theorems, propositions and lemmas, cited results excepted), the
lemmas of its appendices included. They do not fit in one statements pull request (AGENTS.md §6.1, at
most about 800 lines of Lean each). The first one adds the definitions of the anytime game and of the
posterior states, with their checks, and freezes nothing. The second one freezes 8 results (18
statements): the theorems `thm:main`, `thm:lower`, `thm:attain` and `thm:strict`, the three propositions,
and `lem:scaling`. The third one freezes 7 results (10 statements): the lemmas `lem:local` and `lem:transfer`,
corrected by version 2 of the paper (erratum E1), `lem:flat`, `lem:escape`, `lem:prior`, `lem:gauss` and
`lem:informative`. The fourth one freezes 2 results (3 statements), `lem:spider` and `lem:optspider`, with the
definitions of the local game. The fifth one freezes 10 results (12 statements): `lem:pulled`, `lem:invariant`,
`lem:affine` and the seven lemmas on a policy that is good at all times, with the definitions of the vectors at a
state and of the windows near a tie. The sixth one freezes the 4 last results (5 statements), `thm:upper`,
`lem:fresh`, `lem:virtual` and `lem:run`, with the definitions of the policies that follow the game. Every result
of the paper has then its frozen statements. The seventh one freezes two claims of the text that follows a theorem
(2 statements), the entries SC1 and SC2 of `statement-corrections.md`: the paragraph "Known horizon" after `thm:upper`
and the paragraph "A fixed ratio of times is enough" after `thm:lower`.

All the names without a namespace are in `Incognita.StochasticBandits.LimitGame`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:regret | definition | Learning.Algorithm, Learning.trajMeasure, Bandits.regret, Incognita.StochasticBandits.worstCaseRegret, Incognita.StochasticBandits.minimaxRegret | the first three are reused (LML), as in P001; `worstCaseRegret` is new (`Incognita/StochasticBandits/WorstCaseRegret.lean`), `minimaxRegret` is P001's; modelling decisions 1 and 11 |
| def:regular | definition | Incognita.StochasticBandits.RegularR1, Incognita.StochasticBandits.RegularR2, Incognita.StochasticBandits.IsRegular | reused from P001: "rich" is `RegularR2`, "regular" is `IsRegular` |
| def:limit | definition | Incognita.StochasticBandits.LimitGame.IsLimitPolicy, Incognita.StochasticBandits.LimitGame.OmegaHalfLine, Incognita.StochasticBandits.LimitGame.halfLineAllocations, Incognita.StochasticBandits.LimitGame.halfLineFiltration, Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy | $\mathcal W$ is reused from P001; $\mathcal W_\infty$ is new (`Incognita/StochasticBandits/AnytimeGame.lean`); modelling decision 2 |
| def:risk | definition | Incognita.StochasticBandits.LimitGame.likelihoodAt, Incognita.StochasticBandits.LimitGame.lossAt, Incognita.StochasticBandits.LimitGame.riskAt, Incognita.StochasticBandits.LimitGame.value | the first three are new (`AnytimeGame.lean`); $V_K$ is reused from P001; modelling decision 3 |
| def:anytime | definition | Incognita.StochasticBandits.LimitGame.anytimeValue, Incognita.StochasticBandits.LimitGame.windowValue | new (`AnytimeGame.lean`); modelling decision 4 |
| prop:known-average | definition | Incognita.StochasticBandits.LimitGame.anytimeValueOn, Incognita.StochasticBandits.LimitGame.valueOn | the two values restricted to a set of instances; the first one is new (`AnytimeGame.lean`), the second one is reused from P001 |
| def:rescaled | definition | Incognita.StochasticBandits.LimitGame.rescaleMap, Incognita.StochasticBandits.LimitGame.unitToHalfLine, Incognita.StochasticBandits.LimitGame.unitDilation, Incognita.StochasticBandits.LimitGame.rescaleHalfLine, Incognita.StochasticBandits.LimitGame.rescaleUnit | new (`AnytimeGame.lean`); modelling decision 5 |
| prop:selfsimilar | definition | Incognita.StochasticBandits.LimitGame.halfLineDilation, Incognita.StochasticBandits.LimitGame.selfScale | new (`AnytimeGame.lean`): the law in (i); modelling decision 6 |
| def:translation | definition | Incognita.StochasticBandits.LimitGame.shiftMap, Incognita.StochasticBandits.LimitGame.translate | reused from P001 |
| def:spread | definition | - | one difference, written out in the statement that uses it, as in P001 |
| def:invariant | definition | Incognita.StochasticBandits.LimitGame.IsInvariantPolicy, Incognita.StochasticBandits.LimitGame.invariantFiltration, Incognita.StochasticBandits.LimitGame.empiricalMean, Incognita.StochasticBandits.LimitGame.invariantLikelihood | new (`Incognita/StochasticBandits/PosteriorStates.lean`); modelling decision 7 |
| def:bayes | definition | Incognita.StochasticBandits.LimitGame.IsExchangeablePrior, Incognita.StochasticBandits.LimitGame.invariantBayesValue, Incognita.StochasticBandits.LimitGame.scaledPrior | new (`PosteriorStates.lean`); modelling decision 8 |
| lem:local | definition | Incognita.StochasticBandits.localLaw, Incognita.StochasticBandits.localInstance, Incognita.StochasticBandits.IsLocalFamily | new (`Incognita/StochasticBandits/LocalFamily.lean`): the laws $\nu^{(T,y)}$, the instances $\nu^{(T,h)}$, and the conclusion of the lemma; modelling decision 14 |
| ass:good | assumption | Incognita.StochasticBandits.LimitGame.IsGoodPolicy | new (`Incognita/StochasticBandits/TieWindows.lean`); used by the seven lemmas of modelling decision 18; `prior_limit`, `gauss_bound`, `gauss_smooth`, `informative` and `affine` assume only what their proofs use (modelling decision 15) |
| lem:prior | definition | Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit | new (`TieWindows.lean`): the measure $\varrho$ that the paper fixes after the lemma; modelling decision 18 |
| def:state | definition | Incognita.StochasticBandits.LimitGame.stateSpace, Incognita.StochasticBandits.LimitGame.pathState, Incognita.StochasticBandits.LimitGame.clockMean, Incognita.StochasticBandits.LimitGame.stateLikelihood, Incognita.StochasticBandits.LimitGame.postMean, Incognita.StochasticBandits.LimitGame.postDispersion | new (`PosteriorStates.lean`); modelling decision 9 |
| def:leaders | definition | Incognita.StochasticBandits.LimitGame.leaders | new (`PosteriorStates.lean`); a tie is `(leaders ρ s).Nontrivial`; modelling decision 9 |
| def:excursion | definition | Incognita.StochasticBandits.LimitGame.oneLeaderTimes, Incognita.StochasticBandits.LimitGame.excursionEnd | the set $\mathcal O$ (`PosteriorStates.lean`), and the end of an excursion, new (`TieWindows.lean`); modelling decision 10 |
| def:local | definition | Incognita.StochasticBandits.LimitGame.clockMeasure, Incognita.StochasticBandits.LimitGame.localPayoff, Incognita.StochasticBandits.LimitGame.IsLocalWeights | new (`Incognita/StochasticBandits/LocalGame.lean`): the measure $d\omega_j$ of a clock, the payoff $\Gamma_r(R)$, the weights; modelling decision 16 |
| def:spider | definition | Incognita.StochasticBandits.LimitGame.spiderLeg, Incognita.StochasticBandits.LimitGame.IsSpider | new (`LocalGame.lean`): the points of (S1) for one arm, and the spiders; modelling decision 17 |
| def:vectors | definition | Incognita.StochasticBandits.LimitGame.stateMeasure, Incognita.StochasticBandits.LimitGame.stateVector | new (`TieWindows.lean`); modelling decision 19 |
| def:windows | definition | Incognita.StochasticBandits.LimitGame.windowTime, Incognita.StochasticBandits.LimitGame.windowMap, Incognita.StochasticBandits.LimitGame.windowLaw, Incognita.StochasticBandits.LimitGame.IsTieWindows, Incognita.StochasticBandits.LimitGame.IsWindowLimit | new (`TieWindows.lean`): the pair $(\chi^i,\omega^i)$, its law $R_i$, the sequences, the limit points; modelling decision 20 |
| lem:window | definition | Incognita.StochasticBandits.LimitGame.stateDist, Incognita.StochasticBandits.LimitGame.closeStates | new (`TieWindows.lean`): the distance of two states, and the set $\mathcal K'$; modelling decision 21 |
| lem:blowup | definition | Incognita.StochasticBandits.LimitGame.restrictArms | new (`TieWindows.lean`): a policy that pulls only the arms of $J$, seen in $\mathcal W_J$ |
| def:extended | definition | Incognita.StochasticBandits.LimitGame.gameLaw, Incognita.StochasticBandits.LimitGame.extendedArm | new (`Incognita/StochasticBandits/FollowTheGame.lean`); the usual augmentation is `(halfLineFiltration α).rightCont.nullAugment Q` (Mathlib, Tau Ceti), as in P001; modelling decision 22 |
| def:policy | definition | Incognita.StochasticBandits.LimitGame.requestTime, Incognita.StochasticBandits.LimitGame.requestedArms, Incognita.StochasticBandits.LimitGame.nextArm, Incognita.StochasticBandits.LimitGame.requestCounts, Incognita.StochasticBandits.LimitGame.requestArm, Incognita.StochasticBandits.LimitGame.requestReward, Incognita.StochasticBandits.LimitGame.requestHist, Incognita.StochasticBandits.LimitGame.requestKernel, Incognita.StochasticBandits.LimitGame.followTheGame | new (`FollowTheGame.lean`); modelling decision 23 |
| ass:blocks | assumption | Incognita.StochasticBandits.subGaussClass | reused from P001: the conditions on the laws; $\delta\in(0,1)$ and $m\ge2/\delta^2$ are hypotheses of the statements |
| def:virtual | definition | Incognita.StochasticBandits.LimitGame.blockLength, Incognita.StochasticBandits.LimitGame.pairVariance, Incognita.StochasticBandits.LimitGame.virtualReward, Incognita.StochasticBandits.LimitGame.IsOutlier, Incognita.StochasticBandits.LimitGame.blockLaw, Incognita.StochasticBandits.LimitGame.virtualLaw | new (`FollowTheGame.lean`); modelling decision 24 |
| def:blockpolicy | definition | Incognita.StochasticBandits.LimitGame.blockLevel, Incognita.StochasticBandits.LimitGame.blockSize, Incognita.StochasticBandits.LimitGame.blockRank, Incognita.StochasticBandits.LimitGame.runSize, Incognita.StochasticBandits.LimitGame.runVirtual, Incognita.StochasticBandits.LimitGame.blockKernel, Incognita.StochasticBandits.LimitGame.blockFollowTheGame | new (`FollowTheGame.lean`): one run, without test rounds and without tests, the only part that a statement uses; modelling decision 25 |
| lem:run | definition | Incognita.StochasticBandits.LimitGame.runStart, Incognita.StochasticBandits.LimitGame.earlyPulls | new (`FollowTheGame.lean`): the number $N'_k(T)$; modelling decision 25 |
| thm:main | frozen | Incognita.Statements.P017.main_lower, Incognita.Statements.P017.main_upper, Incognita.Statements.P017.main_price, Incognita.Statements.P017.strict | (i), (ii), the display and the ratio of (iii), the first claim of (iii) |
| thm:lower | frozen | Incognita.Statements.P017.lower_window, Incognita.Statements.P017.fixed_ratio | the theorem; the paragraph "A fixed ratio of times is enough" after it (SC2), modelling decision 26 |
| thm:upper | frozen | Incognita.Statements.P017.upper_gaussian, Incognita.Statements.P017.known_horizon | the theorem, modelling decision 23; the paragraph "Known horizon" after it (SC1), modelling decision 27 |
| lem:fresh | frozen | Incognita.Statements.P017.fresh_arms | modelling decision 22 |
| lem:virtual | frozen | Incognita.Statements.P017.virtual_domination, Incognita.Statements.P017.virtual_tail | (i), (ii); modelling decision 24 |
| lem:run | frozen | Incognita.Statements.P017.one_run | modelling decision 25 |
| thm:attain | frozen | Incognita.Statements.P017.attain_upper, Incognita.Statements.P017.attain_exact | `eq:attain`, `eq:exact` |
| thm:strict | frozen | Incognita.Statements.P017.strict |  |
| prop:value | frozen | Incognita.Statements.P017.value_attained, Incognita.Statements.P017.value_window, Incognita.Statements.P017.value_bounds, Incognita.Statements.P017.value_mono | (i), (ii), (iii), (iv) |
| prop:selfsimilar | frozen | Incognita.Statements.P017.selfsimilar_policy, Incognita.Statements.P017.selfsimilar_value | (i)-(iii), "Moreover"; modelling decision 6 |
| prop:known-average | frozen | Incognita.Statements.P017.known_average | modelling decision 13 |
| lem:local | frozen | Incognita.Statements.P017.local_family | version 2 of the paper (E1); modelling decision 14 |
| lem:transfer | frozen | Incognita.Statements.P017.transfer_regret | version 2 of the paper (E1); modelling decision 14 |
| lem:flat | frozen | Incognita.Statements.P017.flat_likelihood, Incognita.Statements.P017.flat_martingale, Incognita.Statements.P017.flat_mean | (i) first claim, (i) "Consequently" and "Moreover", (ii) |
| lem:escape | frozen | Incognita.Statements.P017.escape | modelling decision 15 |
| lem:prior | frozen | Incognita.Statements.P017.prior_limit | modelling decision 15 |
| lem:gauss | frozen | Incognita.Statements.P017.gauss_bound, Incognita.Statements.P017.gauss_smooth | `eq:gauss`, the second claim; modelling decision 15 |
| lem:informative | frozen | Incognita.Statements.P017.informative | (i) and (ii); modelling decision 15 |
| lem:spider | frozen | Incognita.Statements.P017.spider_law, Incognita.Statements.P017.spider_payoff | (i)-(iii), (iv); modelling decisions 16 and 17 |
| lem:optspider | frozen | Incognita.Statements.P017.optspider | (i)-(iii); modelling decisions 16 and 17 |
| lem:pulled | frozen | Incognita.Statements.P017.pulled |  |
| lem:invariant | frozen | Incognita.Statements.P017.invariant_policy, Incognita.Statements.P017.invariant_minimax, Incognita.Statements.P017.invariant_scaled | (i), (ii), (iii) |
| lem:affine | frozen | Incognita.Statements.P017.affine | modelling decisions 15 and 19 |
| lem:window | frozen | Incognita.Statements.P017.window | `eq:window`, `eq:exit`, `eq:move`; modelling decisions 18 and 21 |
| lem:follow | frozen | Incognita.Statements.P017.follow | modelling decision 18 |
| lem:blowup | frozen | Incognita.Statements.P017.blowup | (i) and (ii); modelling decisions 18 and 20 |
| lem:oneleader | frozen | Incognita.Statements.P017.one_leader | modelling decision 18 |
| lem:excursions | frozen | Incognita.Statements.P017.excursions | (i)-(iii); modelling decisions 10 and 18 |
| lem:ends | frozen | Incognita.Statements.P017.ends | (i) and (ii); modelling decisions 10 and 18 |
| lem:minimal | frozen | Incognita.Statements.P017.minimal | modelling decisions 18 and 20 |
| lem:scaling | frozen | Incognita.Statements.P017.scaling_rescale, Incognita.Statements.P017.scaling_extend, Incognita.Statements.P017.scaling_translate, Incognita.Statements.P017.scaling_compact | (i), (ii), (iii), (iv) |
| lem:scaling | proved | Incognita.P017.scaling_rescale | (i), in `Incognita/P017/ScalingRescale.lean`, as in the paper: `Incognita.P017.isLimitPolicy_map_rescaleMap` (the martingale conditions through a monotone change of time), then `isLimitPolicy_rescaleHalfLine`, `isLimitPolicy_rescaleUnit` and the risks `riskAt_eq_mul_risk_rescaleHalfLine`, `riskAt_eq_mul_risk_rescaleUnit`. The same file proves the converse used by (iv) and by `prop:value`(iv), `Incognita.P017.isHalfLinePolicy_of_rescaleHalfLine`: a law on $[0,\infty)$ whose rescaled restrictions to all the $[0,n]$ are in $\mathcal W$ is in $\mathcal W_\infty$ |
| lem:scaling | proved | Incognita.P017.scaling_translate | (iii), in `Incognita/P017/ScalingTranslate.lean`, as in the paper: $\ell_{-c\mathbf 1}(1)$ is replaced by $\ell_{-c\mathbf 1}(t)$ against the $\mathcal F_t$-measurable functions (`Incognita.P017.lintegral_likelihood_mul`), then `rescaleMap_shiftMap`, `likelihood_rescaleMap` and the identity $\ell_{-c\mathbf 1}(t)\cdot(\ell_{g+c\mathbf 1}(t)\circ\Phi_c)=\ell_g(t)$ (`likelihoodAt_mul_likelihoodAt_shiftMap`), which holds arm by arm |
| lem:scaling | proved | Incognita.P017.scaling_compact | (iv), in `Incognita/P017/ScalingCompact.lean`. Prokhorov's theorem is applied once, on the paths on $[0,\infty)$, in place of the paper's diagonal extraction and Kolmogorov extension (for convenience). A set of paths whose restrictions to every $[0,n]$ are in compact sets is compact (`Incognita.P017.isCompact_iInter_preimage_rescaleMap`), so $\mathcal W_\infty$ is tight because $\mathcal W$ is (`Incognita.P017.exists_isCompact_measure_compl_le_halfLine`); the limit is in $\mathcal W_\infty$ by `isHalfLinePolicy_of_rescaleHalfLine` and the closedness of $\mathcal W$ |
| prop:value | proved | Incognita.P017.value_attained | (i), in `Incognita/P017/ValueAttained.lean`, as in the paper; one lemma (`Incognita.P017.exists_iSup_eq_iInf`, a minimising sequence) serves $W_K$, by `scaling_compact`, and $W_K^\eta$, by `Incognita.P017.exists_tendsto_riskAt_unit` |
| prop:value | proved | Incognita.P017.value_mono | (iv), in `Incognita/P017/ValueMono.lean`: P001's duplication of an arm at each time $t$, which commutes with the change of unit (`Incognita.P017.rescaleHalfLine_map_dup`); any policy on $K+1$ arms and an infimum, so no minimiser is needed |
| lem:scaling | proved | Incognita.P017.scaling_extend | (ii), in `Incognita/P017/ScalingExtend.lean`, as in the paper, with any policy of $\mathcal W_\infty$ after time $L$ in place of one arm. The main lemma `Incognita.P017.isHalfLinePolicy_map_add` runs two independent policies on two clocks $a$, $b$ with $La(t)+b(t)=t$, and is also the restart of `prop:value`(iii); `Incognita.P017.exists_clocks` gives $a(t)=\min(t/L,1)$ and $b(t)=(t-L)^+$ |
| prop:value | proved | Incognita.P017.value_window | (ii), in `Incognita/P017/ValueWindow.lean`, as in the paper, along $\eta=(n+1)^{-2}$: `Incognita.P017.windowValue_le_anytimeValue` and `Incognita.P017.anytimeValue_le_of_windowValue_le` |
| prop:value | proved | Incognita.P017.value_bounds | (iii), in `Incognita/P017/ValueBounds.lean`. The bounds on $V_K$ are `Incognita.P001.bounds`. The restarts at geometric times are those of the paper, but the blocks are added one at a time in front of a policy (`Incognita.P017.exists_restart`), and time is counted from the start of the first block, of length $s(x^2-1)$, so there is no initial block with one arm (for convenience). With $D^2(x-1)=x+1$, the induction `Incognita.P017.exists_geometric_restarts` carries $r_t(R,h)+D\sqrt s\,V_K\le xD\sqrt{s+t}\,V_K$; then $s\to0$ by `scaling_compact` (`Incognita.P017.anytimeValue_le_mul_value`), and $x=\varphi$. The risk of a restart is `Incognita.P017.riskAt_map_add_le` |
| lem:flat | proved | Incognita.P017.flat_mean | (ii), in `Incognita/P017/Flat.lean`. It is proved before (i), for convenience: on an event $A\in\mathcal J_u$ the moment generating function of $\bar X(u)$ is $Q(A)e^{x^2/(2u)}$ (`Incognita.P017.setLIntegral_exp_empiricalMean`, from `scaling_translate` with a constant instance), and a finite measure is determined by its moment generating function (Tau Ceti), so $\bar X(u)$ has the law $Q(A)\,\mathcal N(0,1/u)$ on $A$ (`Incognita.P017.map_restrict_empiricalMean`) |
| lem:flat | proved | Incognita.P017.flat_likelihood | (i), first claim, in `Incognita/P017/Flat.lean`: $\ell_g(u)$ is $\Lambda_g(u)$ times a function of $\bar X(u)$ (`Incognita.P017.likelihoodAt_eq_invariantLikelihood_mul`) whose mean under $\mathcal N(0,1/u)$ is $1$, so (ii) gives the claim. The integral over $c$ of the paper is not needed (for convenience) |
| lem:flat | proved | Incognita.P017.flat_martingale | (i), "Consequently" and "Moreover", in `Incognita/P017/Flat.lean`, as in the paper: `Incognita.P017.setLIntegral_invariantLikelihood`, `Incognita.P017.invariantLikelihood_sq_le`; the invariance `Incognita.P017.invariantLikelihood_add_const` is a computation on the exponent |
| lem:local | proved | Incognita.P017.local_family | in `Incognita/P017/LocalFamily.lean`, as in the paper. Case (a) of `def:regular` is `Incognita.P017.isLocalFamily_expFamily`, with the expansions of P001's `thm:lowEF`; case (b) is `Incognita.P017.isLocalFamily_perturbation`, with P001's truncated perturbation (`Incognita.P001.exists_perturbation`). The maximum of the centred sums of the $s(\zeta_i)^2$ is bounded by a maximal inequality for bounded variables (`Incognita.P017.tendsto_measure_exists_le_abs_sum`) in place of Kolmogorov's inequality, for convenience |
| lem:gauss | proved | Incognita.P017.gauss_bound | `eq:gauss`, in `Incognita/P017/Informative.lean`, as in the paper; `Incognita.P017.stateLikelihood_le` is the bound for every $y$ and all positive clocks |
| lem:gauss | proved | Incognita.P017.gauss_smooth | second claim, in `Incognita/P017/GaussSmooth.lean`, as in the paper: a uniform bound near each point (`Incognita.P017.exists_monomials_mul_stateLikelihood_le`), then differentiation under the integral. The integrands are $W(x)(q)\,e^{P(x)(q)}$, with $q$ the vector of the monomials $g_k$, $g_ig_j$ and $W(x)$, $P(x)$ linear forms smooth in $x=(t,y,a)$; the general lemma is `contDiffAt_integral_clm_mul_exp` (`Incognita/ForMathlib/Analysis/ParametricExpIntegral.lean`) |
| lem:informative | proved | Incognita.P017.informative | (i) and (ii), in `Incognita/P017/Informative.lean`. Shorter than the paper's proof, for convenience: no curve of ties and no derivative. With $\sigma$ the exchange of the arms $i$ and $k$, $\Lambda_g(s)=e^{2v(g)}\Lambda_{\sigma g}(s)$ and $v(\sigma g)=-v(g)$ (`Incognita.P017.stateLikelihood_eq_exp_mul_swap`), so $2\int v\Lambda=\int v\,(\Lambda_g-\Lambda_{\sigma g})\ge0$, which at a tie is the claim (`Incognita.P017.integral_swap_of_tie`) |
| prop:selfsimilar | proved | Incognita.P017.selfsimilar_policy | (i)-(iii), in `Incognita/P017/SelfSimilar.lean`. As in the paper, a common fixed point given by the Markov–Kakutani theorem (`IsCompact.exists_forall_eq_of_commute`, in `Incognita/ForMathlib/Analysis/MarkovKakutani.lean`, and its version for probability measures, `MeasureTheory.ProbabilityMeasure.exists_forall_map_eq_of_commute`). For convenience it is applied on $[0,1]$, to the policies with $r_t(Q,h)\le W_K\sqrt t$ for all $t\in(0,1]$ and $h$, where the translations are already defined: first the average over the relabellings (`Incognita.P017.exists_relabel_invariant`), then the translations (`exists_translate_invariant`), then the changes of unit $t\in(0,1]$ (`exists_rescaleUnit_invariant`). The fixed point $R$ is then extended to $[0,\infty)$ by `scaling_extend` and compactness, with $Q^{[t]}=R$ for every $t>0$ (`exists_forall_rescaleHalfLine_eq`), and $Q$ is self-similar because the $Q^{[t]}$ determine it (`ext_of_rescaleHalfLine`) |
| prop:selfsimilar | proved | Incognita.P017.selfsimilar_value | "Moreover", in `Incognita/P017/SelfSimilar.lean`, as in the paper: for a self-similar policy the ratio $r_t(Q,h)/\sqrt t$ is $r_1(Q,\sqrt t\,h)$ |
| lem:transfer | proved | Incognita.P017.transfer_regret | in `Incognita/P017/TransferCoupling.lean` and `TransferRegret.lean`. Another construction than the paper's, for convenience: one strong model carries the simulated policy of every learner (INC-P001, `def:lowsim`), with all its estimates in `Incognita.P017.exists_simulated_coupling`, in place of Steps 1 and 2 (tightness, martingale limits). The subsequence comes from the compactness of $\mathcal W$ (`exists_tendsto_riskAt_unit`). Step 3 reads the likelihood ratio of the first $T$ rewards of each arm, not of the $n$ rounds, and compares it with $\exp(\sum_kh_kY_k(1)-\frac12\sum_kh_k^2)$ by Scheffé's argument (`Incognita.P017.tendsto_integral_mul_sub`), in place of the uniform integrability given by `lem:local`(b), which is not used. Step 4 is `Incognita.P017.tendsto_sqrt_mul_gap` |
| thm:lower | proved | Incognita.P017.lower_window | in `Incognita/P017/LowerWindow.lean`, as in the paper, with one parameter $x$ for $\varepsilon'$ and for the window $[x,1]$. The passage from $D^K$ to $\mathbb R^K$ is `Incognita.P017.exists_forall_riskAt_le_of_directions`; the limit of the contradiction hypothesis is `Incognita.P017.mul_windowValue_add_le` |
| thm:main | proved | Incognita.P017.main_lower | (i), in `Incognita/P017/LowerWindow.lean`, as in the paper, from `lower_window` |
| lem:invariant | proved | Incognita.P017.invariant_policy | (i), in `Incognita/P017/Invariant.lean`. A common fixed point of the translations (`Incognita.P017.exists_translate_invariant`, the Markov–Kakutani step of `prop:selfsimilar`) in place of the averages of the paper, for convenience |
| lem:invariant | proved | Incognita.P017.invariant_minimax | (ii), in `Incognita/P017/Invariant.lean`. The minimax theorem is `Incognita.P001.four_minimax`, over all the policies and the finitely supported priors on $\mathbb R^K$; the prior is then centred and averaged over the permutations of the arms (`Incognita.P017.exists_bayesValue_le_invariantBayesValue`), for convenience |
| lem:invariant | proved | Incognita.P017.invariant_scaled | (iii), in `Incognita/P017/Invariant.lean`, as in the paper, by the change of unit of `lem:scaling`; the hypotheses on $\rho$ are not used |
| lem:pulled | proved | Incognita.P017.pulled | in `Incognita/P017/Pulled.lean`, as in the paper. The paper's "on $\{\tau_k(u)=0\}$ we have $X_k(u)=0$" is `Incognita.P017.ae_eq_zero_of_clock_eq_zero`, from the martingale $X_k^2-\tau_k$ on a grid of $[0,u]$ whose mesh tends to $0$ |
| lem:affine | proved | Incognita.P017.affine | in `Incognita/P017/Affine.lean`, as in the paper |
| prop:known-average | proved | Incognita.P017.known_average | in `Incognita/P017/KnownAverage.lean`. The lower bound is that of the paper (Steps 2 and 3): `Incognita.P017.risk_add_risk_eq` writes the sum of the two risks with the integrals of the likelihoods against the clocks, and `Incognita.P017.exists_le_risk_add_risk` compares it with $2\Psi_1(d)$. The identity $\mathbb E_Q[\ell_h(1)\tau_k(1)]=\mathbb E_Q[\int\ell_hd\tau_k]$, for every number of arms, is `Incognita.P017.lintegral_likelihood_mul_clock` (`Incognita/P017/LikelihoodClock.lean`): Fatou's lemma on a grid gives one inequality for each arm, and the sums over the arms are both $1$. The myopic policy is built another way, for convenience: no stochastic integral, but a fixed point (Markov–Kakutani) among the policies on $[0,1]$ that follow the leader, invariant by the exchange of the arms and by the changes of unit (`Incognita.P017.exists_leader_invariant`), then `exists_forall_rescaleHalfLine_eq`. The finiteness is that of $V_2$; the numerical value of $\Psi^\star$ is not in the statement |
| lem:virtual | proved | Incognita.P017.virtual_domination | (i), in `Incognita/P017/VirtualReward.lean`. As in the paper, the density of $S+\sqrt{Bv}\,g$ ($S$ the centred sum of the rewards, $v=\delta+(\bar\sigma^2-\hat s^2)^+$) is compared with the Gaussian density at each point, with $\hat s^2$ fixed, by a change of the exponential tilt; small $B$ is absorbed in $C$. Two steps are done another way, for convenience. (a) In place of the tilted laws and the Lindeberg replacement, the Gaussian density is an integral on the line $\mathrm{Re}\,\zeta=l$ (`Incognita.P017.gaussianPDFReal_eq_integral`), so only the complex moment generating function of one reward is expanded near $0$ (`Incognita.P017.exists_norm_complexMGF_le`); the result is `Incognita.P017.exists_integral_gaussianPDFReal_sub_le` (`Incognita/P017/SmoothedSum.lean`). (b) In place of Bernstein's inequality and an event on which $\hat s^2$ is close to $s^2$, the factor $e^{CB^{1/8}\vert\hat s^2-s^2\vert}$ is averaged with an exponential moment of $\hat s^2-s^2$ at the scale $\sqrt B$ |
| lem:virtual | proved | Incognita.P017.virtual_tail | (ii), in `Incognita/P017/VirtualReward.lean`, as in the paper: $Z-B\mu$ is sub-Gaussian with proxy $B(\sigma_p^2+\bar\sigma^2+\delta)$ (`Incognita.P017.hasSubgaussianMGF_virtualReward_sub`, the noise is integrated first). The statement gives some $c>0$, uniform over the class; the proof takes $c=1/(2(\sigma_p^2+\bar\sigma^2+\delta))$ |
| lem:fresh | proved | Incognita.P017.fresh_arms | in `Incognita/P017/FreshArms.lean`. Another proof than the paper's exponential martingales with step functions, for convenience: no stochastic integral is needed. The perturbed clocks $\tau_k(t)+\varepsilon t$ are strictly increasing, so the arms $X_k(t)+\beta_k(\varepsilon t)$ read at these clocks are independent Brownian motions restarted at every deterministic time, independent of its past (`Incognita.P017.exists_perturbed_arms`, in `Incognita/P017/PerturbedArms.lean`, from INC-P001's `lem:g-time`). By tightness $X_k$ is almost surely a continuous function of its clock (`Incognita.P017.ae_exists_eq_comp_clock`), so these arms tend to the extended arms as $\varepsilon\to0$ (`Incognita.P017.exists_tendsto_extendedArm`, in `Incognita/P017/ExtendedArmsPath.lean`). The stopping time is approached from above by the times of a grid (`Incognita.P017.map_restrict_grid_restart`), in the same limit (`Incognita.P017.exists_restarted_extendedArm`) |
| thm:upper | proved | Incognita.P017.upper_gaussian | in `Incognita/P017/UpperGaussian.lean`, with the paper's argument. Step 1 is in `Incognita/P017/RequestPath.lean` (along one clock) and `Incognita/P017/RequestStopping.lean` (`Incognita.P017.isStoppingTime_requestTime`, for the usual augmentation): the induction is on the events $\{c^n=c,\ T(c)<t\}$, with $T(c)$ the time of the next request for the fixed numbers $c$ of requests. Step 2 and the conditional likelihood of Step 3 are in `Incognita/P017/RequestLaw.lean`, from the restarted arms of `lem:fresh`: `Incognita.P017.hasCondDistrib_requestReward` and `Incognita.P017.lintegral_exp_extendedArm`. These three files take any nondecreasing levels $M_i$, not only $M_i=i$, because the policy of `lem:run` reads its requests at the levels of its blocks. For convenience $\sigma$ is not reduced to $1$: the rewards of the run are $\sigma Z_n$ (`Incognita.P017.exists_isAlgEnvSeq_request`). The optional sampling of Step 4 is `Incognita.P017.lintegral_likelihoodAt_stopped`, on the completed space |
| lem:run | proved | Incognita.P017.one_run | in `Incognita/P017/OneRun.lean`, with the paper's argument. Step 1 is in `Incognita/P017/RunLaw.lean`: the domination by Gaussian virtual rewards and the change of measure to $h=0$ are done together, for convenience, by one induction on the number of blocks (`Incognita.P017.lintegral_run_le`), directly against the requests of $Q$, so the law $\mathbb P^{\mathcal G}$ does not appear; each block brings the factor $e^{CB^{-1/8}}$ and its likelihood ratio. The sizes of the blocks, (`eq:blockpulls`) and (`eq:blocklevels`) are in `Incognita/P017/BlockLevels.lean` (`earlyPulls_le`, `sum_level_sub_le`). In Step 3 the sum over $n$ is that of the increments $c^{n+1}_k-c^n_k$ over the blocks that begin before the round $T$, and it telescopes along each path under $Q$, after the optional sampling of each term (`Incognita.P017.lintegral_request_eq`). The constant is $K$ times the one of `lem:virtual`(i) times that of the geometric sum of the $B_i^{-1/8}$ |
| lem:spider | proved | Incognita.P017.spider_law | (i)-(iii), in `Incognita/P017/SpiderLaw.lean`; (iv) is in the next row. Another proof than the paper's, for convenience: no local time, no Tanaka formula and no time change. Dynkin's formula for a linear combination $\sum_lc_l\chi_l$ of the rewards comes from a second-order Taylor expansion on a grid (`Incognita.P017.integral_dynkin`, in `Incognita/P017/LinearReward.lean`), and it gives that no clock with $c_l\ne0$ runs while this combination is at a level (`Incognita.P017.ae_clockMeasure_level_eq_zero`). A martingale started at $0$ that stays nonnegative is $0$ (`Incognita.P017.ae_eq_zero_of_nonneg`), so the legs have a common sign: with $y_l=\theta\chi_l/w_l$, at each time at most one $y_l$ differs from the others, and it is above them (`Incognita.P017.exists_spider_form`). The clock of $j$ is the Lebesgue measure on $\{y_j>y_k\}$, for any other arm $k$ with $w_k\ne0$ (`Incognita.P017.ae_clockMeasure_eq_restrict`): this gives (i), and (ii) with the same martingale argument. For (iii), the sine transforms of $(y_j-y_k)^+\lvert w_j\rvert$ and $(y_k-y_j)^+\lvert w_k\rvert$, divided by $\lvert w_j\rvert$ and $\lvert w_k\rvert$, solve the same linear equation in time, so $P(y_j(s)>y_k(s))/\lvert w_j\rvert$ does not depend on the arm, for every $s$ |
| lem:spider | proved | Incognita.P017.spider_payoff | (iv), in `Incognita/P017/SpiderPayoff.lean`. The last computation (Step 6) is that of the paper: on every leg the integrand $\langle Y,v_j\rangle$ is one linear function of $\vert p\vert$ and of the rewards (`Incognita.P017.inner_eq_of_leg`), and the rewards are centred. The law of $\vert p(s)\vert$, the absolute value of a Gaussian variable of variance $s$, is obtained another way, for convenience: no local time and no lemma of Skorokhod. Dynkin's formula of (i)-(iii), extended to second derivatives with a jump (`Incognita.P017.integral_dynkin_of_tendsto`, in `Incognita/P017/JumpDynkin.lean`), is applied to $1-\cos(t\vert p_j\vert)$ on each leg and summed over the arms. The clocks add up to the time, so $\mathbb E\cos(t\vert p(r)\vert)=1-\frac{t^2}2\int_0^r\mathbb E\cos(t\vert p(s)\vert)ds$ and this is $e^{-t^2r/2}$ (`Incognita.P017.exists_spider_dist`). The sign is $\theta=\varepsilon_j\,\mathrm{sgn}(w_j)$, as in the paper |
| lem:optspider | proved | Incognita.P017.optspider | (i)-(iii), in `Incognita/P017/OptSpider.lean`. Steps 1, 3 and 4 are those of the paper; the competitors of Steps 1 and 2 are others, for convenience: no restart at a random time and no strong Markov property. For every finite set of at least two arms there is a limit policy that follows the leader (`Incognita.P017.exists_isLimitPolicy_leader_form`, in `Incognita/P017/LeaderPolicy.lean`, a limit of discrete policies, as for two arms). It is applied to $n=\sum_an_a$ copies of the arms, $n_a$ of the arm $a$, whose rewards are added with a sign $\varepsilon_a$ (`Incognita.P017.exists_isLimitPolicy_merge`, in `Incognita/P017/MergeArms.lean`). The payoff is bilinear in the rewards and the clocks, so its mean over the cyclic shifts of the copies is explicit, and with $g(1)=\int_0^1\sqrt{2s/\pi}\,ds$ and $c_a=\varepsilon_an_a$ the optimality of $R$ gives $n\sum_ac_a\lvert v_a\rvert^2-\langle\sum_ac_av_a,\sum_a\lvert c_a\rvert v_a\rangle\le n^2\,\Gamma_1(R)/g(1)$ (`Incognita.P017.slope_le_of_forall_localPayoff_le`), then the same for all real $c$ with $n=\sum_a\lvert c_a\rvert$ (`Incognita.P017.slope_le_of_nonneg`). There is equality at $c=\theta w$, and the first-order condition there is `(eq:test)` for the sign of $\theta w_l$, and for both signs when $w_l=0$ (`Incognita.P017.weight_test`), which is all that Steps 3 and 4 use (`Incognita.P017.nonneg_of_weight_test`). Only the horizon $r=1$ of the hypothesis is used |
| lem:escape | proved | Incognita.P017.escape | in `Incognita/P017/Escape.lean`. The policy and the plan are those of the paper: uniform exploration until the range of the rewards reaches $\delta$, elimination of the arm with the smallest reward, then an almost optimal policy on $K-1$ arms. Three points are different, for convenience. (1) The range is observed at the times $j/N$ only, so the policy is built by finitely many switches at deterministic times, each on an event of the past (`Incognita.P017.exists_switch`, in `Incognita/P017/SwitchPolicy.lean`; `Incognita.P017.exists_elimination_policy`, in `Incognita/P017/Elimination.lean`), and $N\to\infty$ by compactness. (2) No optional stopping and no maximal inequality: under the uniform exploration the likelihood ratio of two instances that differ on two arms is explicit in the difference of their rewards (`Incognita.P017.setLIntegral_likelihood_le`). This bounds the time of exploration (`Incognita.P017.mul_sum_exploration_le`) and the probability that the best arm is eliminated (`Incognita.P017.mul_sum_wrong_elimination_le`); the elimination events are disjoint, so the bound does not depend on $N$. (3) The constant of Step 3 is not needed: between the two spreads the risk is at most the spread, so $C=\beta$. The invariant policy is a fixed point (Markov–Kakutani) among the policies with the same bound in the spread (`Incognita.P017.exists_isInvariantPolicy_of_spread_bound`), instead of a limit of averages |
| lem:prior | proved | Incognita.P017.prior_limit | in `Incognita/P017/PriorLimit.lean`, as in the paper. Helly's theorem is replaced, for convenience, by the compactness of the probabilities on $[-\infty,\infty]^K$: a subsequence of the $\rho^n$ converges weakly there, and $\varrho$ is the restriction of the limit to $\mathbb R^K$ (`Incognita.P017.exists_subseq_tendsto_integral_zeroAtInfty`) |
| thm:attain | proved | Incognita.P017.attain_upper | `eq:attain`, in `Incognita/P017/Attain.lean`. The policy is close to that of `def:blockpolicy`, with two differences, for convenience (the theorem only asks for some policy). (1) The test rounds are not spread in time: after its block $n$ (from $n=0$) a run takes $D_n=(b(n+1)^2)^8$ fresh samples of each arm, with $b$ the size of the first blocks, and compares with their means all its past blocks of size at most $D_n$ (`Incognita.P017.exists_test`). (2) After a failed test the same run starts again, with the same $b$ instead of a doubled first size. The cost $v$ over $T$ rounds is then at most the cost along one run without tests, where the block $n$ has the probability that the tests before it are passed as weight, plus $v$ times the probability that a test fails (`Incognita.P017.exists_algorithm_restart`, in `Incognita/P017/RestartedRuns.lean`). With `lem:run` before the first outlier, `lem:virtual`(ii) and $b$ large, $v\le(\text{bound of }$`lem:run`$)+\delta\sqrt T+C+\delta v$ (`Incognita.P017.exists_algorithm_le`), and $v$ is finite, so no sum over the runs is needed. That a learner with a hidden state, or that plays in blocks, is one `Algorithm` is `Learning.exists_algorithm_hiddenState` and `Learning.exists_algorithm_blocks`, in `Incognita/ForLML/SequentialLearning/BlockLearner.lean` |
| thm:main | proved | Incognita.P017.main_upper | (ii), in `Incognita/P017/Attain.lean`, as in the paper, from `attain_upper` |
| thm:attain | proved | Incognita.P017.attain_exact | `eq:exact`, in `Incognita/P017/Attain.lean`, as in the paper, from `main_upper` and `main_lower` |
| lem:window | proved | Incognita.P017.window | `eq:window`, `eq:exit`, `eq:move`, in `Incognita/P017/WindowPath.lean` (Step 1 and the laws up to $\kappa$) and `Incognita/P017/Window.lean` (Steps 2-4). The steps are those of the paper; three differences, for convenience. (1) The time integral of the likelihood up to $\kappa$ is a measure on the pairs (path, time) (`Incognita.P017.exists_window_measure`: the clocks have an adapted density, and the martingale property is used at fixed times), and the event $\{\kappa<t\}$ is treated by optional stopping (`Incognita.P017.setLIntegral_invariantLikelihood_lt_le`). (2) The regret at $t$ is a function of the clocks, so the risk is a mean under the law $\Lambda_g(t)\,dR$ and the part of the past is the same for $Q$ and $Q'$ (`Incognita.P017.exists_abs_riskAt_toReal_sub_le`). (3) The limit $n\to\infty$ is taken for one function of $g$, the difference of the two payoffs, cut at $\pm B/(1+\lvert g\rvert^2)$ (`Incognita.P017.integral_scaledPrior_le`); Fubini's theorem then gives the posterior means (`Incognita.P017.integral_sum_mul_integral_invariantLikelihood`) |
| lem:follow | proved | Incognita.P017.follow | in `Incognita/P017/Follow.lean`, with the plan of the paper: the comparison with the policy that pulls only the leader $l$ after $u=t-\zeta$, then Fatou's lemma, compact sets of states (`Incognita.P017.exists_compact_states`) and gaps $\delta\to0$. The competitor is `Incognita.P017.exists_invariant_switch_singleArm`, a case of `Incognita.P017.exists_invariant_switch` (`Incognita/P017/InvariantSwitch.lean`): for $Q\in\mathcal W^{\mathrm{inv}}$, $F\in\mathcal J_u$ and any $R\in\mathcal W$, the policy that applies $R$ on $F$ after $u$ to the rewards minus $\bar X(u)$ is in $\mathcal W^{\mathrm{inv}}$; it is also the competitor of Step 2 of `lem:blowup`, up to the change of unit. One difference, for convenience: the martingale property of $m_l(t,\mathrm{st}(v\wedge\kappa))$ is not used. All the $m_i(t,\cdot)$ are Lipschitz near $\mathcal K$ (`Incognita.P017.exists_abs_postMean_sub_le`), so under $Q$ and under $Q'$ the payoff of the window is that of the posterior means at $u$ up to $C\zeta\sup_v\lvert\mathrm{st}(v)-\mathrm{st}(u)\rvert$ (`Incognita.P017.ofReal_abs_window_sub_le`), whose mean is $O(\zeta^{3/2})$ by `eq:move`: the final bound of the paper (`Incognita.P017.exists_setLIntegral_clock_le`) |
| lem:blowup | proved | Incognita.P017.blowup | (i) and (ii), in `Incognita/P017/BlowupWindow.lean` (the tools) and `Incognita/P017/Blowup.lean`, with the plan of the paper: (i) from the exit probability (`Incognita.P017.tendsto_exit`) and `(eq:taylor)` (`Incognita.P017.tendsto_postMean_sub`), (ii) by comparing $Q$ on the window, in `lem:window`, with the competitor of Step 2 (`Incognita.P017.exists_competitor`, a case of `Incognita.P017.exists_invariant_switch`). Four points are different, for convenience. (1) That no arm outside $J$ is pulled in the limit comes from the same comparison, where the time outside $J$ has a penalty $A$ for every $A\ge0$ (`Incognita.P017.exists_eventually_payoff_le`), and not from `lem:follow`. (2) The states on the window are compared with the state at its start, without the representation of the rewards by $X-\bar X(u)\tau$ (`Incognita/P017/TieLinear.lean`). (3) The limit in the local payoff, whose integrand is not continuous, uses Vitali's and Tietze's theorems (`Incognita/P017/LocalPayoff.lean`). (4) A policy on the arms of $J$ is seen as a policy on all the arms by `Incognita.P017.exists_isLimitPolicy_merge`. The hypothesis $\lvert a^0\rvert<1$ is not used |
| lem:oneleader | proved | Incognita.P017.one_leader | in `Incognita/P017/TieDuration.lean` (the tools) and `Incognita/P017/OneLeader.lean`, with the plan of the paper: near a tie with a positive duration, a limit point of the windows is an optimal policy of the local game that stays in $\mathbb R w$, and `lem:optspider`(i) excludes it (`Incognita.P017.measure_leaders_eq_zero`). One difference, for convenience: `(eq:density)` is Lebesgue's density theorem for the times of each path (`Incognita.P017.ae_tendsto_volume_windowTime`), and Fubini's theorem gives it at almost every $u$, almost surely |
| lem:excursions | proved | Incognita.P017.excursions | (i), (ii) and (iii), in `Incognita/P017/Excursions.lean`, with the plan of the paper. One difference, for convenience: that the rewards of an arm are constant when its clock is does not come from the bracket, but from `lem:scaling`(ii) and the representation of the rewards of a policy on $[0,\infty)$ as a continuous path read at the clock (`Incognita.P017.ae_reward_eq_of_clock_eq`) |
| lem:ends | proved | Incognita.P017.ends | (i) and (ii), in `Incognita/P017/Ends.lean`, as in the paper, from `excursions`, `informative` and the fresh Brownian motions of `lem:fresh` (`Incognita.P017.ae_reward_ne_of_clock_lt`): at a time $q$ of a countable dense set, the rewards of an arm when its clock reaches a larger level known at $q$ are not a number known at $q$ |
| lem:minimal | proved | Incognita.P017.minimal | in `Incognita/P017/SpiderLimit.lean` (the paths close to a spider) and `Incognita/P017/Minimal.lean`. The choice of the windows and Step 1 are those of the paper, with $\zeta_i=(1-|a^0|)/(2i)$ in place of $1/i$, so that $u_i<1-\zeta_i$ for every $i\ge1$ and not only for $i$ large. One difference, for convenience: no representation theorem of Skorokhod. For every $\varepsilon>0$ the paths that, on every interval of times, have a tie up to $\varepsilon$ or one leader up to $\varepsilon$ and constant rewards of the other arms form a closed set (`Incognita.P017.isClosed_almostSpider`); the windows are in it with a probability that tends to $1$ (`Incognita.P017.almostSpider_windowMap`), so a limit point is in it almost surely, by the portmanteau theorem, and a path that is in it for every $\varepsilon$ has the properties (S1) and (S2) (`Incognita.P017.isSpider_path`) |
| thm:strict | proved | Incognita.P017.strict | also the first claim of `thm:main`(iii); in `Incognita/P017/Strict.lean`, with the plan of the paper: no policy satisfies `ass:good` (`Incognita.P017.not_isGoodPolicy`), then the induction on $K$ (`Incognita.P017.value_lt_anytimeValue_of_lt`, `value_fin_lt_anytimeValue`). `(eq:support)` is `Incognita.P017.ae_excursionEnd_mem_goodTies`. One difference, for convenience: the continuity of the weights of the local game is not used. Let $A(s)$ be the set of the arms of $J$ with the smallest clock at $s$. The argument for `(eq:equalclocks)` gives $J_+(s_0)\subseteq A(s_0)$ for $s_0\in\mathcal S$ (`Incognita.P017.exists_windows_pull_two`), and $s_0$ is chosen in $\mathcal S$ with $A(s_0)$ of minimal cardinal. Near $s_0$ we have $A(s)\subseteq A(s_0)$, hence $A(s)=A(s_0)$ for $s\in\mathcal S$, and two arms of $J_+(s_0)$ have the same clock at $\mathrm{st}(\beta)$. The monotonicity of $V_K$ and $W_K$ between two types of arms is `Incognita.P017.value_le_of_surjective` and `anytimeValue_le_of_surjective` |
| thm:main | proved | Incognita.P017.main_price | (iii), the display and the ratio, in `Incognita/P017/MainPrice.lean`, as in the paper, from `main_lower`, `strict` and INC-P001's `thm:main` in the form of a limit (`Incognita.P017.tendsto_minimaxRegret_div_sqrt`) |
| thm:lower | proved | Incognita.P017.fixed_ratio | the paragraph "A fixed ratio of times is enough" after it, in `Incognita/P017/FixedRatio.lean`, with the argument of `thm:lower` and the order of the choices of modelling decision 26: $c$ and $x=2\eta$ from `strict` and `value_window` before the class, then `local_family` and `Incognita.P017.mul_windowValue_add_le` |
| thm:upper | proved | Incognita.P017.known_horizon | the paragraph "Known horizon" after it, in `Incognita/P017/KnownHorizon.lean`, as in the paper, from `Incognita.StochasticBandits.Relations.exists_forall_ofReal_integral_regret_le_value` |

### Checks of the definitions

They are in `Incognita/StochasticBandits/AnytimeGameChecks.lean`,
`Incognita/StochasticBandits/PosteriorStatesChecks.lean`,
`Incognita/StochasticBandits/LocalGameChecks.lean` and
`Incognita/StochasticBandits/TieWindowsChecks.lean`; the spider with two arms is in
`Incognita/P017/TwoArmLeader.lean` and `Incognita/P017/TwoArmSpider.lean`; those of `worstCaseRegret` and `IsLocalFamily` are in their own files;
those of the policies that follow the game are in `Incognita/StochasticBandits/FollowTheGameChecks.lean` and,
for the sizes of the blocks and the measurability of the virtual rewards, in `FollowTheGame.lean`.

| Definition | Checks |
|---|---|
| `halfLineAllocations` | witness `halfLineArm_mem_halfLineAllocations`; exclusion `zero_not_mem_halfLineAllocations`; `measurableSet_setOf_mem_halfLineAllocations` |
| `IsHalfLinePolicy` | witnesses `isHalfLinePolicy_halfLineArmPolicy` (one arm is always pulled, for any Brownian motion) and `exists_isHalfLinePolicy` (from Wiener measure, so $\mathcal W_\infty$ is not empty); exclusion `not_isHalfLinePolicy_dirac` |
| `likelihoodAt`, `lossAt`, `riskAt` | `riskAt_one` (at $t=1$ on $[0,1]$ it is P001's `risk`, by definition), `riskAt_zero`, `riskAt_halfLineArmPolicy` (the regret $t(\max_ih_i-h_{k_0})$ of always pulling $k_0$) |
| `windowValue` | `windowValue_one` ($W_K^1=V_K$), `windowValue_anti` |
| `anytimeValueOn` | `anytimeValueOn_univ` (it is $W_K$ for all the instances), `anytimeValueOn_mono`, `anytimeValueOn_singleton_zero` |
| `rescaleMap` and the laws made from it | `measurable_rescaleMap` (none of them is a junk value), `riskAt_map_rescaleMap` and `riskAt_rescaleHalfLine` (the change of unit in the risk), `selfScale_one`, `rescaleUnit_one` |
| `IsInvariantPolicy` | witness `exists_isInvariantPolicy`, from P001's `prop:four`(c) |
| `invariantFiltration` | `measurable_clock_invariantFiltration`, `measurable_pathState_invariantFiltration`, `measurable_invariantLikelihood_invariantFiltration` (the clocks, $\mathrm{st}(u)$ and $\Lambda_g(u)$ are $\mathcal J$-adapted); `inf_iInf_invariants_le_invariantFiltration` (relation to Mathlib's `MeasurableSpace.invariants`); exclusion `not_measurableSet_invariantFiltration` |
| `empiricalMean`, `invariantLikelihood` | `empiricalMean_shiftMap`, `invariantLikelihood_shiftMap` (what $\Phi_c$ does to them) |
| `pathState`, `stateSpace`, `stateLikelihood`, `clockMean` | `pathState_shiftMap`, `pathState_mem_stateSpace`, `stateLikelihood_pathState` (the sentence after Definition `def:state`: $\Lambda_g(\mathrm{st}(u))$ is $\Lambda_g(u)$), `stateLikelihood_perm`, `clockMean_perm` |
| `IsExchangeablePrior`, `scaledPrior` | witness `isExchangeablePrior_dirac_zero`; exclusion `not_isExchangeablePrior_dirac`; `scaledPrior_one`, `IsExchangeablePrior.scaledPrior` |
| `invariantBayesValue` | `bayesValue_le_invariantBayesValue` |
| `postMean`, `postDispersion`, `leaders` | `postMean_perm`, `postDispersion_perm` (relabelling), `leaders_nonempty`, `leaders_eq_univ` (arms with the same data are all leaders), `coe_leaders_neg_postMean` (they are LMLExplore's `leaders` for the losses $-m_k$) |
| `oneLeaderTimes` | exclusion `oneLeaderTimes_eq_empty` (the zero prior) |
| `clockMeasure` | `clockMeasure_Ioc`, `clockMeasure_Icc` (the mass of an interval is the increment of the clock), `sum_clockMeasure` (the measures of the clocks add up to the Lebesgue measure) |
| `IsLocalWeights` | witness `exists_isLocalWeights` (for every family of vectors); `IsLocalWeights.unique` (for affinely independent vectors), `IsLocalWeights.inner_eq` ($\langle\hat v,v_j\rangle=\vert\hat v\vert^2$, the last sentence of `def:local`) |
| `spiderLeg` | `smul_mem_spiderLeg` (it contains $\mathbb Rw$); known case and exclusion `Incognita.P017.mem_spiderLeg_iff` (for $v=(1,-1)$, the leg of an arm is where it is not behind) |
| `IsSpider`, `localPayoff` | witness `Incognita.P017.isSpider_leader` (two arms, $v=(1,-1)$: the policy that follows the leader, from `Incognita.P017.exists_isLimitPolicy_leader`); `Incognita.P017.localPayoff_leader` (its payoff is $\mathbb E\int_0^r\vert\chi_0-\chi_1\vert ds$) and `Incognita.P017.localPayoff_le_integral_abs` (no policy does better) |
| `stateVector`, `stateMeasure` | `memLp_sub_clockMean_stateMeasure` (the function $g_l-\bar g$ is in $L^2$ for a finite exchangeable prior on $\mathsf S$ and a state, so the convention $v_l=0$ is never used); known case `norm_stateVector_sq` ($\vert v_l\vert^2=q_l(\vert a\vert,s)$, the sentence after `def:vectors`) |
| `closeStates` | witness `subset_closeStates` ($\mathcal K\subseteq\mathcal K'$); known case `closeStates_eq_cthickening` (for a compact $\mathcal K$, the states in Mathlib's `Metric.cthickening` of $\mathcal K$) |
| `windowMap`, `windowLaw`, `restrictArms` | `measurable_windowMap`, `measurable_restrictArms` (the image laws are not junk values); known cases `windowMap_zero_one` (the window $[0,1]$ gives back the path) and `windowMap_eq_cellPath` (on a cell of a grid, P001's `TimeGrid.cellPath` in the units of the window) |
| `excursionEnd` | `le_excursionEnd` (an excursion ends after each of its times) |
| `IsLocalFamily` | witness `isLocalFamily_gaussian` (the laws $\mathcal N(y/\sqrt T,1)$ around $\mathcal N(0,1)$); exclusion `not_isLocalFamily_dirac` |
| `worstCaseRegret` | `iInf_worstCaseRegret` (its infimum over the policies is P001's `minimaxRegret`, by definition), `worstCaseRegret_le_iff` (a bound on it is a bound for every instance); exclusion `worstCaseRegret_gaussian_ne_zero` |
| `extendedArm` | known case `extendedArm_eq_of_clock_eq` ($Y_k(r)$ is the value of $X_k$ at every time at which its clock is $r$, when $X_k$ does not move while its clock does not); `exists_measurable_extendedArm` (it is measurable on the clocks) |
| `requestTime`, `requestedArms`, `nextArm` | `exists_level_lt`, `requestedArms_nonempty` (on a clock some arm is always requested, so the arbitrary arm of `nextArm` is never used); `mem_requestedArms_iff`; known case `requestTime_eq_hittingAfter` (the time of the request is Mathlib's `hittingAfter` of $\{x:x_k>M_{c_k}\text{ for some }k\}$, with $\infty$ sent to $0$) |
| `requestCounts` | known cases `sum_requestCounts` (there are $n$ requests before the request $n$) and `requestCounts_eq_pullCount` (they are LML's `pullCount` of the arms `requestArm`) |
| `blockRank` | by definition LML's `pullCount'` of the arm of the block, in the history before it; `measurable_blockRank` |
| `requestArm`, `requestReward`, `requestHist`, `requestKernel` | `aemeasurable_requestArm`, `aemeasurable_requestHist` (under a policy of $\mathcal W_\infty$ they are random variables, so `requestKernel` is the conditional law and not the junk value of `condDistrib`) |
| `blockLevel`, `blockSize` | known cases `blockSize_zero`, `blockSize_succ`, `sum_blockSize` ($B_0=b$, $B_i=\lceil\delta M_i\rceil$, $M_i=B_0+\dots+B_{i-1}$) |
| `virtualReward`, `virtualLaw`, `runVirtual` | `measurable_virtualReward`, `measurable_runVirtual` (the image law and the kernel of the policy are not junk values) |

The witnesses of the frozen statements, `Incognita.P017.<name>_satisfiable`, are in
`Incognita/P017/Witnesses.lean`, except for the seven statements under Assumption `ass:good` (open problem 1).
`non_vacuity` is empty in the catalogue entries of the definitions that only these seven statements use (`pathState`,
`leaders`, `oneLeaderTimes`, `IsGoodPolicy`, `IsLeastFavourableLimit`, the windows, `excursionEnd`…).

## Modelling decisions

1. **Policies.** A policy is a learner `Algorithm Unit α ℝ` of LML, defined for all rounds: it draws each
   arm from a kernel, which contains the external randomization, as in P001. An anytime policy is one
   learner; a policy that depends on $T$ is a family of learners. The arms are a finite type `α` with
   $K$ elements, and "for every $K\ge2$" is `[Nontrivial α]`.
2. **Limit policies on $[0,\infty)$.** The paper says "in the same way", so `IsHalfLinePolicy` has the four
   fields of P001's `IsLimitPolicy`, with `ℝ≥0` in place of $[0,1]$: the brackets are written by the
   martingales $X_k$ and $X_kX_j-\mathbf 1(k=j)\tau_k$. They are true martingales since
   $\tau_k(t)\le t$. The filtration is the natural one, without completion. The two structures are kept
   apart, because P001's frozen statements are about `IsLimitPolicy`.
3. **Risk at time $t$.** `likelihoodAt`, `lossAt` and `riskAt` are stated for paths indexed by any
   topological space `T`, so that one definition serves $\mathcal W$ and $\mathcal W_\infty$. The risk is in
   `ℝ≥0∞`, as P001's. On a law that is not carried by the clocks the integrand may be negative, and its
   negative part is then lost; the statements only use limit policies.
4. **Values.** They are infima in `ℝ≥0∞`; that the minima are attained is Proposition `prop:value`(i), to
   freeze. The ratio $r_t/\sqrt t$ is `riskAt Q h t / ENNReal.ofReal √t`, used for $t>0$ only. In
   `windowValue α η`, `η` is a real number; for $\eta>1$ the supremum is over no time and the value
   is 0, so the statements must say $\eta\in(0,1]$.
5. **Change of unit.** One map `rescaleMap r f` covers the three changes of unit of the paper. `rescaleHalfLine`
   and `rescaleUnit` are the two cases of Definition `def:rescaled`, which writes $Q^{[t]}$ for both. At $t=0$
   they are not rescalings; the statements must say $t>0$.
6. **Self-similarity.** Property (i) of Proposition `prop:selfsimilar` is `selfScale α t Q = Q` for every
   `t > 0`. Properties (ii) and (iii) are in words in the paper. They will be written on the restrictions,
   with P001's `translate` and `relabel`: `translate α c (rescaleHalfLine α t Q) = rescaleHalfLine α t Q`
   for all $t>0$ and $c$, and the same with `relabel α e`. This is the meaning given by the proof (the
   translation needs a likelihood at a finite time), and it determines the law on $[0,\infty)$.
7. **Invariant events.** `invariantFiltration α` is a `Filtration` indexed by $[0,1]$. The paper defines
   $\mathcal J_u$ for $u>0$ only; at $u=0$ the Lean σ-algebra exists and no statement uses it. The
   paper's events are subsets of $\Omega=C_0([0,1],\mathbb R^K)\times\mathcal A$, a part of the Lean type
   `Omega α`, so the condition $\Phi_c^{-1}(F)=F$ is asked at the points of $\Omega$ only ($X(0)=0$ and
   $\tau$ a clock). Asked on the whole type, it would give a smaller σ-algebra, for which $\Lambda_g(u)$ and
   $\mathrm{st}(u)$ are not measurable: they are not invariant where $\sum_k\tau_k(u)\ne u$. Mathlib's
   `MeasurableSpace.invariants` is that smaller σ-algebra for one map; its events that are in $\mathcal F_u$ and
   invariant by every $\Phi_c$ are in $\mathcal J_u$.
   $\bar X(u)$ and $\Lambda_g(u)$ contain $1/u$ and are used for $u>0$.
8. **Priors.** A measure on $\mathsf S=\{\sum_kg_k=0\}$ is a measure on `α → ℝ` carried by $\mathsf S$, so that
   it can be used in P001's `risk`. `IsExchangeablePrior` does not say that the mass is 1 or finite, because the limit
   prior of Lemma `lem:prior` may have a smaller mass; the statements say what they need.
   The invariance by the permutations is membership in LMLExplore's `ProbabilityTheory.exchangeableLaws`; the
   only new condition is that the measure is carried by $\mathsf S$. Tau Ceti's `ExchangeableFamily` is about a
   family of random variables, not a measure.
9. **States.** A state is a pair of vectors, and `stateSpace α` is the set of the states. The functions
   $\Lambda_g$, $m_k$, $q_k$ and $\mathcal L$ are defined for all pairs, and the statements
   assume `s ∈ stateSpace α`. The paper fixes the prior $\rho$ after Lemma `lem:prior`; here it is an
   argument. $m_k$ and $q_k$ are Bochner integrals, equal to 0 if the integral does not converge:
   Lemma `lem:gauss` excludes this for a finite prior on $\mathsf S$ and a state. The leaders are the set of
   LMLExplore's `LMLExplore.OnlineLearning.leaders` (a `Finset` of minimisers) for the losses $-m_k(|a|,s)$.
10. **Excursions.** The paper defines them when $\mathcal O$ is open, as its connected components. No
    definition is needed beyond $\mathcal O$: the component of `u ∈ oneLeaderTimes ρ ω` is Mathlib's
    `connectedComponentIn (oneLeaderTimes ρ ω) u`. Its end is `excursionEnd ρ ω u`, the supremum of this component in
    $[0,1]$, and "some excursion", "each excursion" are quantifiers on `u ∈ oneLeaderTimes ρ ω`. The leader of the
    excursion is the only leader at `u`; that it is constant is `lem:excursions`(ii).
11. **Regret of a class.** $\sup_{\nu\in\mathcal C^K}\mathrm R_T(\pi,\nu)$ is
    `worstCaseRegret alg (productClass fun _ ↦ C) T`, with the conventions of P001's `minimaxRegret`,
    which is its infimum over `alg`. An anytime policy is an `alg` chosen before $T$. The infimum over the
    policies that know $T$ is `minimaxRegret`.
12. **Upper limits.** They are Mathlib's `Filter.limsup` of sequences in `ℝ≥0∞`. This is a complete
    lattice, so the value is the usual upper limit and never a junk value (the roadmap forbids `limsup`
    for real sequences only; P012's frozen statements use it in the same way). The strict inequality and
    the ratio of `thm:main`(iii) and the infimum of `eq:exact` are then written as in the paper. A bound
    $x\ge L-\varepsilon$ is written `L ≤ x + ε`.
13. **The myopic policy.** "Pulls arm $1$ when $X_1>X_2$" is said on the clocks: almost surely, on every
    open interval of times where $X_1>X_2$ the clock $\tau_2$ is constant. The statement is one existence
    claim with this property and the two others (the policy beats every policy, it attains both values).
    For the known horizon, the policy on $[0,1]$ is `rescaleHalfLine (Fin 2) 1 Qm`, the restriction of
    $Q^{\mathrm m}$.
14. **Local instances.** `IsLocalFamily C ν₀ D s c p` is the conclusion of Lemma `lem:local`, except the bound
    $c\ge\bar\sigma-\varepsilon'$, and the hypothesis of Lemma `lem:transfer`. The data are the densities
    `p T y`; the laws and the instances are made from them (`localLaw`, `localInstance`). "$T$ large" depends on
    $y$, as in the paper, so $\nu^{(T,h)}$ is an instance for $T$ large only, and its regret is written
    `worstCaseRegret π {ν} n`, the supremum over one instance, which needs no proof that `ν` is a Markov kernel.
    In (c) the logarithm of a density equal to $0$ is $-\infty$ in the paper and $0$ in Lean: the event of the
    deviations contains the sequences that meet a zero of the density.
15. **Lemmas under Assumption `ass:good`.** The assumption cannot hold (Theorem `thm:strict`), so a statement that
    has it as a hypothesis has no witness. Lemmas `lem:prior`, `lem:gauss` and `lem:informative` do not speak of the
    policy $Q$ of the assumption, and are frozen with the hypotheses that their proofs use: $V_K>V_{K-1}$ for
    `prior_limit`, a finite exchangeable measure on $\mathsf S$ for `gauss_smooth`, the same with (`eq:nondeg`) for
    `informative` (the paper says so in the lemma), none for `gauss_bound`. `affine` (`lem:affine`) is in the same case,
    with the hypotheses of `informative` on the prior. They imply the printed ones.
    $V_{K-1}$ is `value (Fin (Fintype.card α - 1))`; for $K=2$ it is the value for one arm, which is $0$
    (`Incognita.P017.value_eq_zero_of_subsingleton`), the paper's convention $V_1:=0$.
16. **The local game.** The set $J$ is the type of the arms, and $\mathcal W_J$ is `IsLimitPolicy α`. The vectors are
    a family in any real inner product space, because `lem:blowup` uses vectors of an $L^2$ space; the paper says
    "Euclidean", and only the span of the vectors matters. $\int_0^r\cdot\,d\omega_j$ is the integral over $(0,r]$ for
    `clockMeasure ω j`, Mathlib's Stieltjes measure of $t\mapsto\omega_j(t)$ on $[0,1]$; it has no atom, so the ends of
    the interval do not matter. $\Gamma_r$ is a Bochner integral, which is $0$ if the integrand is not integrable; for a
    limit policy it is integrable, since the integrand is at most
    $\max_{j,l}\vert\langle v_l,v_j\rangle\vert\sum_l\sup_s\vert\chi_l(s)\vert$ and $\chi$ is a martingale with
    bounded second moments (Doob). The affine independence and the at least two arms are hypotheses of the statements,
    not of the definitions. The maximum of `lem:optspider` is said by its meaning, as an inequality with every policy
    of $\mathcal W_J$.
17. **Spiders.** The points of (S1) for the arm $j$ are the set `spiderLeg v w j`. In (S2) an interval of $[0,1]$ is a
    set `A` with `A.OrdConnected`, open or not, empty or not. One null set serves all the times and all the intervals,
    as in the paper's "$R$-almost surely".

18. **The seven lemmas under Assumption `ass:good`.** `lem:window`, `lem:follow`, `lem:blowup`, `lem:oneleader`,
    `lem:excursions`, `lem:ends` and `lem:minimal` are frozen as printed: they assume `IsGoodPolicy α Q`
    (`ass:good`) and `IsLeastFavourableLimit α ρ`. The paper fixes $(\varrho^n)$ and $\varrho$ after
    `lem:prior`; the statements hold for every $\varrho$ that has the properties of that lemma, and
    `prior_limit` gives one. No statement speaks of the $\varrho^n$, so their existence is a field. No witness: open
    problem 1. The argument of the paper is to be followed in the proofs, without `strict`.
19. **Vectors at a state.** `stateVector ρ s l` is an element of Mathlib's `Lp ℝ 2` for the measure
    `stateMeasure ρ s`, so that the frozen statements of the local game (`spider_law`, `optspider`), which take vectors
    of any real inner product space, apply to it.
20. **Windows.** $\zeta_i>0$ is implicit in the paper ($u_i\in(0,1-\zeta_i)$ and $\zeta_i^{-1/2}$). The index
    $i\ge1$ of the paper is $i+1$ with $i\ge0$, so $\frac1i$ is `1 / (i + 1)`. The conditional law is Mathlib's
    `ProbabilityTheory.cond`. A limit point is the weak limit of a subsequence; on the Polish space of the paths it is
    the same as a cluster point. The weak convergence is Mathlib's `TendstoInDistribution` for the maps `windowMap`
    (`isWindowLimit_iff_tendstoInDistribution`). "Uniformly in $r$ and in probability" is: for every $\varepsilon>0$, the conditional
    probability that the quantity is at least $\varepsilon$ for some $r$ tends to $0$. In the proof of `lem:minimal`,
    $\zeta_i=1/i$ and $u_i<1-\zeta_i$ are for $i$ large only ($u_i\to\vert a^0\vert<1$): the first terms are to
    be dropped, which keeps (`eq:start`) since its bounds decrease with $i$.
21. **Distance of two states.** The paper writes $\vert\mathrm{st}(v)-\mathrm{st}(u)\vert$ and "at distance at most
    $\eta$" without naming the norm on the pairs. As $\vert\cdot\vert$ is Euclidean everywhere else in the paper,
    `stateDist` is the Euclidean distance of $\mathbb R^K\times\mathbb R^K$, that is, Mathlib's `dist` on
    `WithLp 2 (EuclideanSpace ℝ α × EuclideanSpace ℝ α)` (`stateDist_eq_dist`), not its `dist` on the plain product
    (the maximum norm). The time $\kappa$ of `lem:window` is Mathlib's `hittingBtwn`.
22. **Extended arms.** The extension of the probability space is the product of the space of the paths and of $K$
    Wiener measures (`gameLaw Q`). For $r<\tau_k(\infty)$, $Y_k(r)$ is the value of $X_k$ at the first time with
    $\tau_k\ge r$: the paper's value at any time with $\tau_k(t)=r$ is almost surely the same. $X_k(\infty)$ is a
    `limUnder`, read only when the clock of the arm is bounded. "Conditionally on $\mathcal F^Q_\theta$, independent
    standard Brownian motions" is written as: the σ-algebra of all the $\hat Y_k(r)$ is independent of
    $\mathcal F^Q_\theta$, the $\hat Y_k$ are independent, and each is a Brownian motion. The two are equivalent, since
    the conditional law is not random.
23. **`Follow-the-game`.** The requests are defined for any sequence of levels $M_0,M_1,\dots$: the level of an arm
    requested $i$ times is $M_i$. With $M_i=i$ it is `def:policy`, and with the sums of the sizes of the blocks it is the
    choice of the arms in `def:blockpolicy`. The "smallest $k$" is for a linear order on the type of the arms, so the
    statements that speak of these policies assume `[LinearOrder α]`; they hold for every order. "Immediately
    after $\theta_n$" is "at all the times $t>\theta_n$". The conditional law is Mathlib's `condDistrib`, one version,
    fixed; the paper says that the version does not matter.
24. **Virtual rewards.** The data of a block are an infinite sequence of independent rewards, of which the block reads
    the first $B+2\lceil\delta B\rceil$, and the noise $G$. This avoids data whose type depends on the size of the block.
    The constants $C$ and $c$ of `lem:virtual` are chosen before the law $\nu$ and the size $B$. The class $\mathcal C$ of
    `ass:blocks` is replaced by the largest one, `subGaussClass a b σbar σp`.
25. **One run.** Lemma `lem:run` considers a run alone, without test rounds and without tests. The arm is chosen at the
    beginning of each block, from the completed blocks, so the run is a learner that plays whole blocks: its actions are
    the arms of the blocks, and its feedback is the data of a block. $N'_k(T)$ is computed from the first $T$
    blocks, which contain the first $T$ rounds since every block has at least one round; a block cut by the round $T$
    counts for its rounds before $T$. The rest of `def:blockpolicy` (test rounds, tests, restarts) is in no frozen
    statement: `attain_upper` says that some policy exists, and the policy is built in its proof. So it has no Lean
    definition.
26. **A fixed ratio of times.** The paper says "for every $K$ there are $\eta\in(0,1)$, $c>V_K$ and $T_0$", about the class
    of `thm:lower`, which is fixed before. In `fixed_ratio`, $\eta$ and $c$ depend on $K$ only, as printed, and $T_0$ may
    depend on the class. No $T_0$ serves all the classes: for the laws $\mathcal N(m,\bar\sigma^2)$ with $|m|\le r$ the
    regret in $n$ rounds is at most $2rn$, which is less than $c\bar\sigma\sqrt n$ for all $1\le n\le T_0$ if $r$ is small.
    The entry SC2 writes a weaker form, with $\eta$ chosen after the class; it follows from this one, and the lemma
    `Incognita.StochasticBandits.Relations.exists_fixed_ratio_lower` proves only that weaker form. The proof to follow is the
    one of `thm:lower`: take $c\in(V_K,W_K)$ (`strict`) and $x\in(0,1)$ with $W_K^x>c$ (`value_window`), so that
    $\eta=x/2$ depends on $K$ only; for a class, take $\varepsilon'$ with $(\bar\sigma-\varepsilon')W_K^x>c\,\bar\sigma$ in
    `local_family`; then `Incognita.P017.mul_windowValue_add_le` with $e=0$ and $B=c\,\bar\sigma$ gives the contradiction.
27. **Known horizon.** `known_horizon` says that the policy exists, with $\sqrt T$ as printed. It follows from
    `Incognita.StochasticBandits.Relations.exists_forall_ofReal_integral_regret_le_value`, which has $\sqrt{T-1}$ and a
    linear order on the arms (any order, as in the proof of `attain_upper`).

## Back-translations

The frozen statements, read from Lean alone. In all of them but `known_average`, the arms are a finite set
of $K\ge2$ elements. $\mathcal W$ and $\mathcal W_\infty$ are the limit policies on $[0,1]$ and $[0,\infty)$;
$V$, $W$ and $W^\eta$ are `value`, `anytimeValue` and `windowValue`; all the values, risks and regrets are in
$[0,\infty]$. $S_T(\pi)$ is the supremum, over the Markov kernels $\nu$ with all their laws in $\mathcal C$, of
the expected regret of the learner $\pi$ in the first $T$ rounds. "None" means no difference but those of
form, listed in the docstrings.

- `main_lower`: if $\mathcal C$ satisfies (R2) with $\bar\sigma$, every learner $\pi$ has
  $\limsup_TS_T(\pi)/\sqrt T\ge\bar\sigma^+W$. Differences with `thm:main`(i): $\bar\sigma>0$ is not assumed.
- `main_upper`: if $\mathcal C$ is regular with $\bar\sigma$ and $\varepsilon>0$, there are a learner $\pi$ and a
  real $B$ with $S_T(\pi)\le(\bar\sigma W+\varepsilon)\sqrt T+B^+$ for every $T\ge1$. Differences with
  `thm:main`(ii): none.
- `main_price`: if $\mathcal C$ is regular and $\pi$ is a learner, the minimax regret divided by $\sqrt T$
  converges to some $L\in[0,\infty]$, $L<\limsup_TS_T(\pi)/\sqrt T$, and
  $W/V\le(\limsup_TS_T(\pi)/\sqrt T)/L$. Differences with `thm:main`(iii): none; the first claim $W>V$ is
  `strict`.
- `strict`: $V<W$. This is `thm:strict`. Differences: none.
- `lower_window`: if $\mathcal C$ satisfies (R2) with $\bar\sigma$ and $\varepsilon>0$, there are $\eta\in(0,1)$ and
  $T_0$ such that, for every $T\ge T_0$ and every learner $\pi$, some integer $n\in[\eta T,T]$ has
  $\bar\sigma^+W\le S_n(\pi)/\sqrt n+\varepsilon$. Differences with `thm:lower`: $\bar\sigma>0$ is not assumed.
- `fixed_ratio`: there are $\eta\in(0,1)$ and $c\in[0,\infty]$ with $c>V$ such that, for every $\mathcal C$ and
  $\bar\sigma>0$ for which $\mathcal C$ satisfies (R2), there is $T_0$ such that, for every $T\ge T_0$ and every learner
  $\pi$, some integer $n\in[\eta T,T]$ has $c\,\bar\sigma\sqrt n\le S_n(\pi)$. This is the paragraph "A fixed ratio of times
  is enough" after `thm:lower`. Differences: the order of the quantifiers is written out (modelling decision 26).
- `known_horizon`: for $\sigma>0$ and $T\ge1$ there is a learner whose expected regret in $T$ rounds is at most
  $\sigma V\sqrt T+\sum_k\Delta_k$ for every $\mu\in\mathbb R^K$, when the arm $k$ has the law $\mathcal N(\mu_k,\sigma^2)$.
  This is the paragraph "Known horizon" after `thm:upper`. Differences: the way the policy is obtained is not in the
  statement.
- `attain_upper`: let $\bar\sigma>0$ and let $\mathcal C$ be a set of probabilities with means in $[a,b]$,
  variances at most $\bar\sigma^2$ and centred moment generating functions at most
  $e^{\lambda^2\sigma_{\mathrm p}^2/2}$. For every $\varepsilon>0$ there are $\pi$ and $B$ as in `main_upper`. This is the
  first claim of `thm:attain`. Differences: none ($\bar\sigma>0$ is the convention of `def:regular`).
- `attain_exact`: if $\mathcal C$ is regular with $\bar\sigma$, the infimum over the learners $\pi$ of
  $\limsup_TS_T(\pi)/\sqrt T$ is $\bar\sigma W$. This is the second claim of `thm:attain`. Differences: none.
- `value_attained`: some $Q\in\mathcal W_\infty$ has $\sup_{t>0}\sup_hr_t(Q,h)/\sqrt t=W$, and for every
  $\eta\in(0,1]$ some $Q\in\mathcal W$ has $\sup_{t\in[\eta,1]}\sup_hr_t(Q,h)/\sqrt t=W^\eta$. This is
  `prop:value`(i). Differences: none.
- `value_window`: $W^1=V$, $\eta\mapsto W^\eta$ is nonincreasing on $(0,1]$, and it tends to $W$ as
  $\eta\to0^+$. This is `prop:value`(ii). Differences: none.
- `value_bounds`: $0<V\le W\le\varphi^{5/2}V<\infty$ and $\varphi^{5/2}<3.34$, with $\varphi$ the golden ratio.
  This is `prop:value`(iii). Differences: none.
- `value_mono`: $W$ for the arms `α` is at most $W$ for `α` and one more arm. This is `prop:value`(iv).
  Differences: none.
- `selfsimilar_policy`: some $Q\in\mathcal W_\infty$ has $\sup_{t>0}\sup_hr_t(Q,h)/\sqrt t=W$, is equal to its
  image by the change of the unit of time by $t$ for every $t>0$, and, for every $t>0$, its restriction to
  $[0,t]$ brought to $[0,1]$ is unchanged by every translation and every relabelling of the arms.
  Differences with `prop:selfsimilar`(i)-(iii): (ii) and (iii), in words in the paper, are said on these
  restrictions.
- `selfsimilar_value`: $W$ is the least element of the set of the numbers $\sup_hr_1(Q,h)$, for the
  $Q\in\mathcal W_\infty$ that are equal to their image by every change of the unit of time. This is the last
  sentence of `prop:selfsimilar`. Differences: none.
- `known_average`: with two arms, some $Q^{\mathrm m}\in\mathcal W_\infty$ has all these properties. Almost surely
  the clock of an arm does not move on an open interval where its reward path is below that of the other
  arm. For every $t>0$, $d\in\mathbb R$ and $Q\in\mathcal W_\infty$, $r_t(Q^{\mathrm m},(d,-d))$ is at most the
  larger of $r_t(Q,(d,-d))$ and $r_t(Q,(-d,d))$. Restricted to the instances $(d,-d)$, the known-horizon value
  is finite and equal to the anytime value; $Q^{\mathrm m}$ attains the second one, and its restriction to
  $[0,1]$ is in $\mathcal W$ and attains the first one. Differences with `prop:known-average`: none.
- `scaling_rescale`: for $Q\in\mathcal W_\infty$ and $t>0$, and for $Q\in\mathcal W$ and $t\in(0,1]$,
  $Q^{[t]}\in\mathcal W$ and $r_t(Q,h)=\sqrt t\,r_1(Q^{[t]},\sqrt t\,h)$ for every $h$. This is `lem:scaling`(i).
  Differences: none.
- `scaling_extend`: for $Q\in\mathcal W$ and $L>0$, some $Q'\in\mathcal W_\infty$ has $Q'^{[L]}=Q$. This is
  `lem:scaling`(ii). Differences: none.
- `scaling_translate`: let $t\in(0,1]$. The map $Q\mapsto Q^{[t]}$ is a map of probabilities, continuous on
  $\mathcal W$ for the weak topology. For $Q\in\mathcal W$ and $c\in\mathbb R$,
  $(\mathsf T_cQ)^{[t]}=\mathsf T_{c\sqrt t}Q^{[t]}$; and if $\mathsf T_cQ=Q$, then
  $\int\ell_{g+c\mathbf 1}(t)\,\psi\,dQ=\int\ell_g(t)\,(\psi\circ\Phi_c)\,dQ$ for every $g$ and every
  $\mathcal F_t$-measurable $\psi$ with values in $[0,\infty]$. This is `lem:scaling`(iii). Differences: none.
- `scaling_compact`: a sequence in $\mathcal W_\infty$ has a subsequence, and there is $Q\in\mathcal W_\infty$, with
  $r_t(Q_n,h)\to r_t(Q,h)$ along it for all $t>0$ and $h$. This is `lem:scaling`(iv). Differences: none.
- `local_family`: if $\bar\sigma>0$, $\mathcal C$ satisfies (R2) with $\bar\sigma$ and $\varepsilon'>0$, there are a
  probability $\nu_0\in\mathcal C$ with a finite mean, $D\in\{\mathbb R,[0,\infty),(-\infty,0]\}$, a measurable $s$
  with $\int s\,d\nu_0=0$, $\int s^2d\nu_0=1$ and $s^4$ integrable, $c>0$ with $c\ge\bar\sigma-\varepsilon'$, and
  functions $p_{T,y}$ with, for each $y\in D$: for $T$ large, $p_{T,y}$ is measurable and nonnegative and
  $p_{T,y}\cdot\nu_0$ is a probability of $\mathcal C$ with a finite mean; $\sqrt T$ times the difference of the means of
  $p_{T,y}\cdot\nu_0$ and $\nu_0$ tends to $cy$; for some $B$ and $T$ large, $\int p_{T,y}^2d\nu_0\le1+B/T$; and for
  every $\delta>0$, the probability that, for some $m\le T$, one of the first $m$ observations is a zero of
  $p_{T,y}$ or the difference in (c) is at least $\delta$, tends to $0$. This is `lem:local` of version 2.
  Differences: none.
- `transfer_regret`: for $(\nu_0,D,s,c,p)$ with all these properties but $c\ge\bar\sigma-\varepsilon'$ (so $c>0$),
  integers $T_j\to\infty$ and learners $\pi_j$, there are one $Q\in\mathcal W$ and one subsequence along which, for
  all $u\in(0,1]$ and $h\in D^K$, the regret of $\pi_j$ in $\lfloor uT_j\rfloor$ rounds in the instance
  $(p_{T_j,h_k}\cdot\nu_0)_k$, divided by $\sqrt{T_j}$, tends to $c\,r_u(Q,h)$. Differences with `lem:transfer` of
  version 2: that $\mathcal C$ is rich is not assumed.
- `flat_likelihood`: for $Q\in\mathcal W^{\mathrm{inv}}$, $u\in(0,1]$, $g\in\mathbb R^K$ and a $\mathcal J_u$-measurable
  $\phi$ with values in $[0,\infty]$, $\int\ell_g(u)\,\phi\,dQ=\int\Lambda_g(u)\,\phi\,dQ$. This is the first claim of
  `lem:flat`(i). Differences: none.
- `flat_martingale`: for $Q\in\mathcal W^{\mathrm{inv}}$ and $g\in\mathbb R^K$: for $0<u\le v\le1$, $\Lambda_g(u)$ is
  $\mathcal J_u$-measurable, integrable, of mean $1$, and is the conditional expectation of $\Lambda_g(v)$ given
  $\mathcal J_u$; $u\mapsto\Lambda_g(u)$ is continuous on $(0,1]$ for every path;
  $\int\Lambda_g(u)^2dQ\le e^{\sum_kg_k^2}$; and $\Lambda_{g+c\mathbf 1}(u)=\Lambda_g(u)$ at every path whose second
  component is a clock. These are the other claims of `lem:flat`(i). Differences: none.
- `flat_mean`: for $Q\in\mathcal W^{\mathrm{inv}}$ and $u\in(0,1]$, the σ-algebra generated by $\bar X(u)$ is independent of
  $\mathcal J_u$ under $Q$, and the image of $Q$ by $\bar X(u)$ is $\mathcal N(0,1/u)$. This is `lem:flat`(ii).
  Differences: none.
- `escape`: if the value for $K-1$ arms is less than $V_K$, there are reals $0<a<b$ and $c>0$ such that every
  probability $\rho$ carried by a finite set and by $\mathsf S$, invariant by the permutations, with
  $V_K\le b(\rho)+(V_K-V_{K-1})/4$, gives a mass at least $c$ to the $g$ with
  $a\le\max_kg_k-\min_kg_k\le b$. This is `lem:escape`. Differences: none.
- `prior_limit`: if the value for $K-1$ arms is less than $V_K$, there are probabilities $\rho_n$, $n\ge0$, each carried
  by a finite set and by $\mathsf S$ and invariant by the permutations, with $V_K\le b(\rho_n)+1/(n+1)$, and a measure
  $\rho$ carried by $\mathsf S$, invariant by the permutations, of mass at most $1$, which gives a positive mass to
  $\{g_i\ne g_k\}$ for all $i\ne k$, such that $\int f\,d\rho_n\to\int f\,d\rho$ for every continuous $f$ on
  $\mathbb R^K$ that tends to $0$ at infinity. Differences with `lem:prior`: the policy of `ass:good` is not assumed.
- `gauss_bound`: for a pair $s=(y,a)$ with $\sum_ky_k=0$, $a_k>0$, $\sum_ka_k\le1$, and $g$ with $\sum_kg_k=0$,
  $\Lambda_g(s)\le\exp(|g||y|-\frac12|g|^2\min_ka_k)$, with Euclidean norms. This is `eq:gauss` of `lem:gauss`.
  Differences: `ass:good` is not assumed.
- `gauss_smooth`: let $\rho$ be a finite measure carried by $\mathsf S$ and invariant by the permutations,
  $t\in(0,1]$, $s$ a state and $k$ an arm. At $(t,s)$, the functions $m_k$ and $q_k$ of
  $(t,y,a)\in\mathbb R\times\mathbb R^K\times\mathbb R^K$ are $C^\infty$, and for every $n\ge0$ the $n$-th derivative of
  the integrand, written at $g/\sqrt t$, is $\rho$-integrable with integral the $n$-th derivative of the function.
  This is the second claim of `lem:gauss`. Differences: $\rho$ is not only the measure of `lem:prior`.
- `informative`: let $\rho$ be as in `gauss_smooth`, with $\rho(g_j\ne g_l)>0$ for all $j\ne l$, $t\in(0,1]$, $s=(y,a)$
  a state, and $i\ne k$ with $m_i(t,s)=m_k(t,s)$. If $a_i=a_k$ then $y_i=y_k$; if $a_k<a_i$ then
  $q_i(t,s)<q_k(t,s)$. This is `lem:informative`. Differences: $\rho$ is not only the measure of `lem:prior`.

In the next three, $(v_j)$ is an affinely independent family of vectors of a real inner product space, indexed by
the arms; $w$ has $\sum_jw_j=1$ and makes $\vert\sum_jw_jv_j\vert$ minimal among such vectors, and
$\hat v=\sum_jw_jv_j$; $R$ is a limit policy on $[0,1]$, with rewards and clocks $(\chi,\omega)$, such that almost
surely every $\chi(s)$ is some $-Lw+pe_j$ with $p\langle v_j-v_k,v_j\rangle\ge0$ for all $k$, and, on every interval
where $\chi\notin\mathbb Rw$, one $j$ serves all the times and the $\chi_k$, $k\ne j$, are constant.

- `spider_law`: if $w$ is none of the $e_j$, then almost surely $\{s:\chi(s)\in\mathbb Rw\}$ is Lebesgue-null; almost
  surely, for all $r>0$ and $j$, $\omega_j(r)>0$ if $w_j\ne0$ and $\omega_j(r)=0$ if $w_j=0$; and
  $\mathbb E_R[\omega_j(r)]=\vert w_j\vert r/\sum_l\vert w_l\vert$ for all $j$ and $r\in[0,1]$. This is
  `lem:spider`(i)-(iii). Differences: the space may have infinite dimension.
- `spider_payoff`: if $w$ is none of the $e_j$, there is $\theta\in\{-1,1\}$ with, for all $r\in[0,1]$,
  $\mathbb E_R[\sum_j\int_{(0,r]}\langle\sum_l\chi_lv_l,v_j\rangle d\omega_j]
  =\frac\theta{\sum_l\vert w_l\vert}\sum_jw_j\vert v_j-\hat v\vert^2\int_0^r\sqrt{2s/\pi}\,ds$. This is
  `lem:spider`(iv). Differences: the space may have infinite dimension.
- `optspider`: if, for every $r\in(0,1]$, no limit policy has a larger payoff at $r$ than $R$, then almost surely
  $\{s:\chi(s)\in\mathbb Rw\}$ is Lebesgue-null; all the $w_j$ are nonnegative and two of them, for different arms,
  are positive; and if $w_j>0$, then $\vert v_k\vert\le\vert v_j\vert$ for all $k$, and almost surely $\omega_j(r)>0$
  for all $r>0$. This is `lem:optspider`. Differences: the space may have infinite dimension.

In the next five, $K\ge2$, and $\mathcal W$, $\mathcal W^{\mathrm{inv}}$ and $r_u(Q,h)\in[0,\infty]$ are as above.

- `pulled`: if $V\in[0,\infty)$ and $Q\in\mathcal W$ has $r_u(Q,h)\le V\sqrt u$ for all $u\in(0,1]$ and
  $h\in\mathbb R^K$, then $Q(\tau_k(u)=0)=0$ for every arm $k$ and $u\in(0,1]$. This is `lem:pulled`. Differences:
  none.
- `invariant_policy`: under the same hypotheses, some $Q'\in\mathcal W^{\mathrm{inv}}$ has $r_u(Q',h)\le V\sqrt u$
  for all $u\in(0,1]$ and $h$. This is `lem:invariant`(i). Differences: none.
- `invariant_minimax`: $V_K$ is the supremum of $b(\rho)$ over the probabilities $\rho$ carried by a finite set and by
  $\mathsf S$ and invariant by the permutations. This is `lem:invariant`(ii). Differences: none.
- `invariant_scaled`: for such a $\rho$, $t\in(0,1]$ and $Q\in\mathcal W^{\mathrm{inv}}$,
  $\sqrt t\,b(\rho)\le\int r_t(Q,g)\,\rho_t(dg)$. This is `lem:invariant`(iii). Differences: none.
- `affine`: let $\rho$ be a finite measure carried by $\mathsf S$, invariant by the permutations, with
  $\rho(g_j\ne g_l)>0$ for all $j\ne l$, and let $s_0=(y,a)$ be a state. The classes of the functions $g_l-\bar g$,
  $l$ an arm, in $L^2$ of the measure $\Lambda_g(s_0)\rho_{\vert a\vert}(dg)$ are affinely independent. This is
  `lem:affine`. Differences: $\rho$ is not only the measure of `lem:prior`.

In the last seven, $V_{K-1}<V_K$, $Q\in\mathcal W^{\mathrm{inv}}$ has $r_t(Q,h)\le V_K\sqrt t$ for all $t\in(0,1]$
and $h$, and $\varrho$ is a measure carried by $\mathsf S$, invariant by the permutations, of mass at most $1$, with
$\varrho(g_i\ne g_k)>0$ for all $i\ne k$, which is the limit, against the continuous functions that tend to $0$ at
infinity, of a sequence of finitely supported exchangeable probabilities $\rho_n$ on $\mathsf S$ with
$V_K\le b(\rho_n)+1/(n+1)$. $L(s)$ is the set of the arms that maximise $m_k(\vert a\vert,s)$, and $\mathcal O$ is the
set of the times of $(0,1)$ at which $L(\mathrm{st}(u))$ has one element.

- `window`: let $\mathcal K$ be a compact set of states and let $\eta>0$ with $\eta\le a_k/4$ for every
  $(y,a)\in\mathcal K$ and $k$. There is a real $C$ such that, for all $0<u<t\le1$, $F\in\mathcal J_u$ contained in
  $\{\mathrm{st}(u)\in\mathcal K\}$, and $Q'\in\mathcal W^{\mathrm{inv}}$ equal to $Q$ on $\mathcal F_u$ and on the
  events contained in $F^c$, with $\kappa$ the first time of $[u,t]$ at which $\mathrm{st}$ is not a state at Euclidean
  distance at most $\eta$ from $\mathcal K$, and $t$ if there is none: for every measurable $c$ bounded by
  $\sup\vert m_k(r,s)\vert$ over $k$, $r\in(0,1]$ and $s\in\mathcal K$, the integral over $F$ of
  $\sum_k\int_{(u,\kappa]}(m_k(t,\mathrm{st}(v))-c(\mathrm{st}(u)))\,d\tau_k(v)$ is at most as large under $Q'$ as
  under $Q$, up to $C(t-u)^3Q(F)$; and under $Q$ and under $Q'$, $F\cap\{\kappa<t\}$ has a probability at most
  $C(t-u)^2Q(F)$ and the integral over $F$ of $\sup_{v\in[u,\kappa]}\vert\mathrm{st}(v)-\mathrm{st}(u)\vert$ is at
  most $C\sqrt{t-u}\,Q(F)$. This is `lem:window`. Differences: none.
- `follow`: for almost every $t\in[0,1]$, $Q$-almost surely all the clocks are differentiable at $t$, with derivative
  $0$ for the arms outside $L(\mathrm{st}(t))$. This is `lem:follow`. Differences: none.
- `blowup`: let $s_0=(y^0,a^0)$ be a state with $\vert a^0\vert<1$ and at least two leaders, whose set is $J$, and let
  $(\zeta_i,u_i,F_i)$ be windows near $s_0$ in the sense of `def:windows`. Under $Q(\cdot\mid F_i)$, the supremum over
  $r\in[0,1]$ of $\vert\mathrm{st}(u_i+\zeta_ir)-s_0\vert$, and for $j,k\in J$ that of
  $\vert\zeta_i^{-1/2}(m_j-m_k)(u_i+\zeta_ir,\mathrm{st}(u_i+\zeta_ir))-\langle v_j-v_k,\sum_l\chi^i_l(r)v_l\rangle\vert$,
  tend to $0$ in probability. If a probability $R$ is the weak limit of a subsequence of the laws of
  $(\chi^i,\omega^i)$ under $Q(\cdot\mid F_i)$, then $R$-almost surely the clocks of the arms outside $J$ are $0$, the
  image $R_J$ of $R$ by the restriction to the arms of $J$ is a limit policy, and $\Gamma_r(R')\le\Gamma_r(R_J)$ for
  every limit policy $R'$ for the arms $J$ and $r\in(0,1]$. This is `lem:blowup`. Differences: none.
- `one_leader`: for almost every $u\in[0,1]$, $Q$-almost surely $L(\mathrm{st}(u))$ has exactly one element. This is
  `lem:oneleader`. Differences: none.
- `excursions`: $Q$-almost surely, $\mathcal O$ is open and of measure $1$, and for every $u\in\mathcal O$ there is an
  arm $j$ which is the only leader at all the times of the component of $u$ in $\mathcal O$; on this component the clocks
  and the rewards of the other arms are constant; and if its supremum $\beta$ is less than $1$, then
  $\mathrm{st}(\beta)$ is a state with at least two leaders, and $j$ is one of them. This is `lem:excursions`.
  Differences: none.
- `ends`: $Q$-almost surely, some component of $\mathcal O$ has a supremum less than $1$; and if a component with the only
  leader $j$ has a supremum $\beta<1$, then $\tau_j(\beta)\ne\tau_k(\beta)$ for every other leader $k$ at
  $\mathrm{st}(\beta)$. This is `lem:ends`. Differences: none.
- `minimal`: let $E_J$ be the set of the paths for which some component of $\mathcal O$ has a supremum $\beta<1$ with
  $L(\mathrm{st}(\beta))=J$. Let $J$ have $Q(E_J)>0$ and a cardinal at most that of every $J'$ with $Q(E_{J'})>0$. Let
  $s_0$ be a state with $\vert a^0\vert<1$ and $L(s_0)=J$ such that, for every $\delta>0$, the same event with moreover
  $\vert\mathrm{st}(\beta)-s_0\vert<\delta$ has a positive probability. Then there are windows $(\zeta_i,u_i,F_i)$ near
  $s_0$ such that every limit point $R$ of the laws $R_i$ almost surely does not pull the arms outside $J$, and its
  restriction to the arms of $J$ is a spider for the vectors $(v_j)_{j\in J}$ and their weights. This is `lem:minimal`.
  Differences: none.

In the next five, $Q\in\mathcal W_\infty$, $\beta$ is a vector of $K$ independent Wiener processes independent of
$(X,\tau)$, and $Y_k(r)$ is $X_k$ at the first time with $\tau_k\ge r$ if $\tau_k$ exceeds $r$ at some time, and
$\lim X_k+\beta_k(r-\sup\tau_k)$ otherwise. The arms are linearly ordered, except in `fresh_arms`. For a sequence of
levels $M$, the requests are made one after the other: the next one is made at the infimum $\theta$ of the times at which
$\tau_k>M_{c_k}$ for some $k$, where $c_k$ is the number of requests of $k$ so far; its arm $a$ is the smallest $k$ with
$\tau_k(t)>M_{c_k}$ for all $t>\theta$; its reward is $Y_a(M_{c_a+1})-Y_a(M_{c_a})$.

- `fresh_arms`: let $\theta$ be a stopping time with values in $[0,\infty]$, finite $Q$-almost surely, of the
  right-continuous modification of the filtration of $(X,\tau)$ completed by the $Q$-null sets, and let
  $\hat Y_k(r)=Y_k(\tau_k(\theta)+r)-Y_k(\tau_k(\theta))$. Under the law of $((X,\tau),\beta)$, the σ-algebra of all the
  $\hat Y_k(r)$ is independent of the events of $\mathcal F_\theta$, the processes $\hat Y_k$ are independent, and each is
  a Brownian motion with almost surely continuous paths. This is `lem:fresh`. Differences: none.
- `upper_gaussian`: let $Q$ be such that $\sup_{t>0}\sup_hr_t(Q,h)/\sqrt t=W$, let $\sigma>0$, $\mu\in\mathbb R^K$ and
  $n\ge1$, and let the arm $k$ have the law $\mathcal N(\mu_k,\sigma^2)$. Consider the learner which, after $n'$ rounds, draws
  its arm from the conditional law under $Q$ of the arm of the request $n'$ given the first $n'$ arms and rewards, for the
  levels $0,1,2,\dots$, at the past arms and the past rewards divided by $\sigma$. Its expected regret in $n$ rounds is at
  most $\sigma W\sqrt{n-1}+\sum_k\Delta_k$. This is `thm:upper`. Differences: none.
- `virtual_domination`: let $\bar\sigma>0$ and $\delta\in(0,1)$. There is $C>0$ such that, for every probability $\nu$ with
  a mean $\mu\in[a,b]$, a variance at most $\bar\sigma^2$ and a centred moment generating function at most
  $e^{\lambda^2\sigma_{\mathrm p}^2/2}$, every integer $B\ge1$ and every Borel set $A$ on which
  $\vert z-B\mu\vert\le3B^{1/2+1/16}$, the law of
  $\sum_{i<B}x_i+\sqrt{B(\delta+(\bar\sigma^2-\hat s^2)^+)}\,g$ gives $A$ a mass at most $1+CB^{-1/8}$ times that of
  $\mathcal N(B\mu,B(\bar\sigma^2+\delta))$; here the $x_i$ are independent of law $\nu$, $g$ is an independent standard
  Gaussian variable, and $\hat s^2$ is half the mean of the $\lceil\delta B\rceil$ squares
  $(x_{B+2j}-x_{B+2j+1})^2$. This is `lem:virtual`(i). Differences: $C$ does not depend on $K$, which is not in the
  statement.
- `virtual_tail`: with the same objects, there is $c>0$ such that the same law gives a mass at most
  $2\exp(-cB^{1/8})$ to $\{\vert z-B\mu\vert>B^{1/2+1/16}\}$. This is `lem:virtual`(ii). Differences: as for (i).
- `one_run`: let $\bar\sigma>0$ and $\delta\in(0,1)$. There is $C>0$ such that the following holds for all integers
  $m\ge2/\delta^2$ and $r\ge0$, every $Q$ as in `upper_gaussian`, every bandit $\nu$ whose laws satisfy the conditions of
  `virtual_domination`, and $T\ge1$. A learner plays blocks. The block of rank $i$ of an arm has the size $B_i$, with
  $B_0=2^rm$ and $B_i=\lceil\delta(B_0+\dots+B_{i-1})\rceil$, and it lasts $B_i+2\lceil\delta B_i\rceil$ rounds. The arm of
  the next block is drawn from the conditional law under $Q$ of the arm of the next request, for the levels
  $M_i=B_0+\dots+B_{i-1}$, given the arms of the past blocks and their virtual rewards divided by
  $\sqrt{\bar\sigma^2+\delta}$. Let $N_k$ be the number of the first $T$ rounds that are in a block of the arm $k$ before
  which no block has a virtual reward at a distance more than $3B^{1/2+1/16}$ from $B$ times the mean of its arm. Then
  $\sum_k\Delta_k\mathbb E[N_k]\le(1+3\delta)e^{C(2^rm)^{-1/8}}((1+\delta)\sqrt{\bar\sigma^2+\delta}\,W\sqrt T
  +2^rm\sum_k\Delta_k)$. This is `lem:run`. Differences: none.

## Open problems

1. **The hypothesis of seven lemmas cannot hold.** Assumption `ass:good` asks for an invariant policy $Q$ with
   $r_t(Q,h)\le V_K\sqrt t$ for all $t\in(0,1]$ and all $h$. Such a policy gives $W_K^\eta\le V_K$ for every
   $\eta$, hence $W_K\le V_K$ (Proposition `prop:value`(ii)), against Theorem `thm:strict`. This is not an
   error: the proof of Theorem `thm:strict` is by contradiction, and the paper announces that the assumption is
   contradictory. But the lemmas `lem:window`, `lem:follow`, `lem:blowup`, `lem:oneleader`,
   `lem:excursions`, `lem:ends` and `lem:minimal`, stated under it, are then true for a reason that has nothing
   to do with their content, and no witness `_satisfiable` can exist. **The owner's answer (2026-12-27)**: they are frozen as
   printed, without a satisfiability witness (said in `Incognita/P017/Witnesses.lean`), and each is proved by
   its own argument, as in the paper, without `thm:strict` nor any proof that the assumption is contradictory.
2. **The witness of `lem:pulled` and `lem:invariant`(i)** (solved: `Incognita.P017.exists_forall_riskAt_le`). Both
   assume a policy $Q\in\mathcal W$ with $r_u(Q,h)\le V\sqrt u$ for all $u\in(0,1]$ and $h$. The witness is the
   restriction to $[0,1]$ of a policy that attains $W_2$ (`Incognita.P017.value_attained`), with $V=W_2$, which is
   finite (`Incognita.P017.value_bounds`).
3. **A way to prove `lem:escape`** (solved: `Incognita.P017.escape`). The paper's policy restarts at a random time
   $\theta$, which the library does not provide. The elimination is decided at the times $j/N$ only, by switches at
   deterministic times. The number $N$ does not depend on the prior: the risk is at most $2\,\mathrm{sp}(h)/N$ plus a
   bound that does not depend on $N$, and a limit policy as $N\to\infty$ has the bound without this term.
4. **The proof of `lem:window`** (solved: `Incognita.P017.window`, see its row). The files `Window*.lean` of
   `Exploration/P017/` are the first draft of this proof: nothing uses them, and `Incognita/P017/WindowPath.lean` and
   `Incognita/P017/Window.lean` replace them. The one statement of these drafts that `lem:blowup` needs, that the
   rewards and the clocks on a window, in its units, have the law of a limit policy, is now
   `Incognita.P017.isLimitPolicy_windowLaw`, in `Incognita/P017/WindowLaw.lean`.
5. **The proof of `thm:attain` and `thm:main`(ii)** (solved: `Incognita.P017.attain_upper`, `main_upper` and
   `attain_exact`, see their rows). The files `Attain*.lean` of `Exploration/P017/` are the first draft of this proof:
   nothing uses them, and `Incognita/P017/Attain.lean` replaces them.
6. **The proof of `lem:blowup`** (solved: `Incognita.P017.blowup`, see its row). Its draft was in `Exploration/P017/`; the
   two files are now `Incognita/P017/BlowupWindow.lean` and `Incognita/P017/Blowup.lean`.
