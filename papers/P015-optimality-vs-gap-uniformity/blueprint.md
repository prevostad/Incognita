# Blueprint of P015-optimality-vs-gap-uniformity

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here: in the table, the name
after "proof:" is the name of the proof.

The paper has 29 results to freeze (theorems, corollaries, propositions and lemmas, cited results excepted),
the lemmas of its appendices included. They do not fit in one statements pull request (AGENTS.md §6.1, at
most about 800 lines of Lean each). The first one adds all the definitions, with their checks, and
freezes nothing. The second one freezes the results of the lower bound that need a uniform learner, and
builds this learner. The third one freezes the lemmas of the lower bound, the guarantees of NAP, the
two lemmas on the limiting recursion and Theorem `thm:main`. The fourth one freezes the 13 lemmas of the
upper bound. The fifth one freezes Theorem `thm:price`, the last result, and builds the learner of its witness.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:family | definition | MeasureTheory.Measure.expFamily, MeasureTheory.Measure.natParam, MeasureTheory.Measure.expFamilyMeans, MeasureTheory.Measure.expFamilyDiv | reused (LMLExplore), with the statistic `id`; modelling decision 1 |
| def:instance | definition | Incognita.BatchedBandits.meanBandit, Incognita.BatchedBandits.meanClass, Bandits.gap | new (`Incognita/BatchedBandits/MeanBandit.lean`), over P009's `expFamilyBandit`; `gap` is reused (LML); modelling decision 2 |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount, Bandits.regret | reused (LML), as in P006 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006; "a grid of $\mathcal G_x$" is `Tendsto g.ratio atTop (𝓝 x)` |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006; $\mathcal M_0$ is `InfoModel 0` |
| def:uniform | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds, Incognita.BatchedBandits.IsGapUniform | (a) reused from P006; (b) new (`Incognita/BatchedBandits/GapUniform.lean`); modelling decision 3 |
| def:costs | definition | Incognita.BatchedBandits.tiltCost, Incognita.BatchedBandits.pathCost | new (`Incognita/BatchedBandits/MeanBandit.lean`); modelling decision 4 |
| def:tilt | definition | Incognita.BatchedBandits.batchTiltedMeans, Learning.Environment.banditSeq | new (`Incognita/BatchedBandits/MeanBandit.lean`), used with LML's `Environment.banditSeq`; modelling decision 5 |
| ass:key | assumption | - | hypotheses of the statements that use it; no definition |
| def:nap | definition | Incognita.BatchedBandits.nap, Incognita.BatchedBandits.NAP.next, Incognita.BatchedBandits.NAP.IsBelowTarget, Incognita.BatchedBandits.NAP.target, Incognita.BatchedBandits.NAP.net, Incognita.BatchedBandits.NAP.plan, Incognita.BatchedBandits.NAP.planNum, Incognita.BatchedBandits.NAP.planDen, Incognita.BatchedBandits.NAP.planCap, Incognita.BatchedBandits.NAP.budget, Incognita.BatchedBandits.NAP.separation, Incognita.BatchedBandits.NAP.evidence, Incognita.BatchedBandits.NAP.effSize, Incognita.BatchedBandits.NAP.dispersion, Incognita.BatchedBandits.NAP.leader, Incognita.BatchedBandits.NAP.batchMean, Incognita.BatchedBandits.NAP.batchCount, Incognita.BatchedBandits.NAP.batchInd, Incognita.BatchedBandits.NAP.roundPow | new (`Incognita/BatchedBandits/NAP.lean`); modelling decisions 6 to 9 |
| def:schedule | definition | Incognita.BatchedBandits.nap | the same learner, with sequences of parameters; modelling decision 6 |
| ass:schedule | assumption | Incognita.BatchedBandits.NAP.IsSchedule | new (`Incognita/BatchedBandits/NAPSchedule.lean`): the conditions on the sequences; the other ones are hypotheses of the statements |
| def:rank-constants | definition | Incognita.BatchedBandits.NAP.driftRate, Incognita.BatchedBandits.NAP.ceiling, Incognita.BatchedBandits.NAP.net, Incognita.BatchedBandits.NAP.plan | $\gamma$ and $R_\ell$ are new (`Incognita/BatchedBandits/NAPSchedule.lean`); $\kappa=1+\omega/4$ is written out; the two nets and the two plans are `net` and `plan` at the parameters of `target` |
| def:noise | definition | Incognita.BatchedBandits.NAP.information | new (`Incognita/BatchedBandits/NAP.lean`); $D_\ell(u)$; the noise $Z_\ell$ is its value at the means of the instance |
| def:capped | definition | Incognita.BatchedBandits.NAP.IsPlanCapped | new (`Incognita/BatchedBandits/NAPSchedule.lean`); modelling decision 10 |
| def:poor | definition | - | one inequality, written out in the two statements that use it |
| ass:gap | assumption | - | hypotheses of the statements that use it; no definition |
| def:recursion | definition | Incognita.BatchedBandits.NAP.recMap, Incognita.BatchedBandits.NAP.recPoint | new (`Incognita/BatchedBandits/NAPSchedule.lean`); modelling decision 11 |
| def:calm | definition | - | $z_\ell$ and "$\eta$-calm" are one expression and one inequality, written out in `lem:path`, their only use |
| thm:lower | frozen | Incognita.Statements.P015.path_cost_lower | (i); modelling decisions 12 and 13; proof: Incognita.P015.path_cost_lower |
| thm:lower | frozen | Incognita.Statements.P015.lower_limsup | (ii), the two inequalities; modelling decision 14; proof: Incognita.P015.lower_limsup |
| thm:lower | frozen | Incognita.Statements.P015.lower_sup_gaussian | (iii); modelling decision 14; proof: Incognita.P015.lower_sup_gaussian |
| cor:incompatible | frozen | Incognita.Statements.P015.incompatible | modelling decision 15; proof: Incognita.P015.incompatible |
| cor:hy | frozen | Incognita.Statements.P015.hy_remainder | modelling decisions 15 and 16; proof: Incognita.P015.hy_remainder |
| thm:price | frozen | Incognita.Statements.P015.price_of_optimality | the whole theorem; modelling decision 34; proof: Incognita.P015.price_of_optimality |
| prop:threshold | frozen | Incognita.Statements.P015.uniform_degree | (i); proof: Incognita.P015.uniform_degree |
| prop:threshold | frozen | Incognita.Statements.P015.worst_regret_lower | (ii); modelling decision 17; proof: Incognita.P015.worst_regret_lower |
| thm:main | frozen | Incognita.Statements.P015.main_lower | (i); proof: Incognita.P015.main_lower |
| thm:main | frozen | Incognita.Statements.P015.upper_finite_time | (ii), uniformity; the same statement as `thm:upper`(i); proof: Incognita.P015.upper_finite_time |
| thm:main | frozen | Incognita.Statements.P015.upper_limit | (ii), the limit; the same statement as `thm:upper`(ii); proof: Incognita.P015.upper_limit |
| thm:main | frozen | Incognita.Statements.P015.boundary_uniform | (iii); the same statement as `thm:boundary`(i); proof: Incognita.P015.boundary_uniform |
| thm:main | frozen | Incognita.Statements.P015.main_degree | (iv); proof: Incognita.P015.main_degree |
| thm:upper | frozen | Incognita.Statements.P015.upper_finite_time | (i); modelling decisions 18 and 19; proof: Incognita.P015.upper_finite_time |
| thm:upper | frozen | Incognita.Statements.P015.upper_limit | (ii); proof: Incognita.P015.upper_limit |
| thm:upper | frozen | Incognita.Statements.P015.upper_regret | (iii); modelling decision 19; proof: Incognita.P015.upper_regret |
| cor:minimax | frozen | Incognita.Statements.P015.minimax_constant | modelling decision 20; proof: Incognita.P015.minimax_constant |
| thm:boundary | frozen | Incognita.Statements.P015.boundary_uniform | (i) and the last sentence; modelling decision 21; proof: Incognita.P015.boundary_uniform |
| thm:boundary | frozen | Incognita.Statements.P015.boundary_superpolynomial | (ii) and the last sentence; modelling decisions 21 and 22; proof: Incognita.P015.boundary_superpolynomial |
| lem:family | frozen | Incognita.Statements.P015.family_regularity | (i)-(iv); modelling decision 23; proof: Incognita.P015.family_regularity |
| lem:llr | frozen | Incognita.Statements.P015.llr_deviation | (i); modelling decision 24; proof: Incognita.P015.llr_deviation |
| lem:llr | frozen | Incognita.Statements.P015.llr_change_measure | (ii); modelling decision 25; proof: Incognita.P015.llr_change_measure |
| lem:gaussmin | frozen | Incognita.Statements.P015.gaussian_min | modelling decision 26; proof: Incognita.P015.gaussian_min |
| lem:middle | frozen | Incognita.Statements.P015.middle_batch | modelling decision 25; proof: Incognita.P015.middle_batch |
| prop:key | frozen | Incognita.Statements.P015.cheap_path | proof: Incognita.P015.cheap_path |
| lem:fixed-point | frozen | Incognita.Statements.P015.rec_fixed_point | modelling decision 11; proof: Incognita.P015.rec_fixed_point |
| lem:recursion | frozen | Incognita.Statements.P015.rec_converges | modelling decision 11; proof: Incognita.P015.rec_converges |
| lem:constants | frozen | Incognita.Statements.P015.rank_constants | modelling decision 30; proof: Incognita.P015.rank_constants |
| lem:dispersion | frozen | Incognita.Statements.P015.dispersion_least | modelling decision 29; proof: Incognita.P015.dispersion_least |
| lem:noise | frozen | Incognita.Statements.P015.noise_evidence | (i)-(iii); modelling decision 29; proof: Incognita.P015.noise_evidence |
| lem:noise | frozen | Incognita.Statements.P015.noise_exp_moment | (iv); modelling decision 31; proof: Incognita.P015.noise_exp_moment |
| lem:noise | frozen | Incognita.Statements.P015.noise_ceiling_moment | (v); proof: Incognita.P015.noise_ceiling_moment |
| lem:service | frozen | Incognita.Statements.P015.targets_served | modelling decisions 27 and 28; its docstring lists the conventions of the lemmas of the upper bound; proof: Incognita.P015.targets_served |
| lem:spring | frozen | Incognita.Statements.P015.plan_springs | (i), (ii); modelling decision 10; proof: Incognita.P015.plan_springs |
| lem:poor | frozen | Incognita.Statements.P015.poorly_sampled | (i), (ii); proof: Incognita.P015.poorly_sampled |
| lem:alt | frozen | Incognita.Statements.P015.two_alternatives | proof: Incognita.P015.two_alternatives |
| lem:leader | frozen | Incognita.Statements.P015.suboptimal_leader | proof: Incognita.P015.suboptimal_leader |
| lem:net | frozen | Incognita.Statements.P015.suboptimal_net | (i), (ii); proof: Incognita.P015.suboptimal_net |
| lem:onestep | frozen | Incognita.Statements.P015.one_batch | the two claims; proof: Incognita.P015.one_batch |
| lem:unroll | frozen | Incognita.Statements.P015.unroll_batches | (i)-(iv); modelling decision 32; proof: Incognita.P015.unroll_batches |
| lem:path | frozen | Incognita.Statements.P015.calm_batch | (i)-(iii); modelling decision 33; proof: Incognita.P015.calm_batch |
| lem:noisy | frozen | Incognita.Statements.P015.noisy_paths | modelling decisions 32 and 33; proof: Incognita.P015.noisy_paths |
| lem:family | lemma | Incognita.P015.exists_natParam_regularity, Incognita.P015.expFamilyDiv_sub_le | the parts that the proofs of the theorems use: $\theta$ is Lipschitz on $\mathcal J$, $\psi$ is below its tangent plus a quadratic term, $\mathrm{kl}$ is Lipschitz in its second argument |
| lem:gaussmin | lemma | Incognita.P015.le_tiltCost_add_gaussianReal | the lower bound on the cost for $n'=1$ and $n=x$, for all real $\rho$ and $\xi$; the minimiser is in the proof of `lower_sup_gaussian` |
| thm:lower | lemma | Incognita.P015.frequently_lt_of_recursion, Incognita.P015.exists_tiltCost_add_lt | Steps 2 and 3 of the proof |
| lem:llr | lemma | Incognita.P015.exists_measureReal_le_exp_add, Incognita.P015.measureReal_le_exp_add_exp_mul | one inequality, $P(E)\le e^{-sz}+e^{G+z}P'(E)$, in place of the bound on the log-likelihood ratio; see "Proofs of the lower bounds" |
| prop:threshold | lemma | Incognita.P015.exists_blind_instance | Steps 1 and 2 of the proof |
| lem:middle | lemma | Incognita.P015.exists_slice_bound | for one slice of the cost against $\xi$, with `prop:key` in one inequality; see "Proofs of the lower bounds" |
| prop:key | lemma | Incognita.P015.exists_slice_bound | same lemma |
| prop:key | lemma | Incognita.P015.measureReal_cheap_le_sum | the slices cover the event that the path is cheap (Step 1 of the proof of `lem:middle`) |
| lem:family | lemma | Incognita.P015.exists_iteratedDeriv_two_cgf_le, Incognita.P015.expFamilyDiv_eq_add, Incognita.P015.llr_expFamily_natParam | $\psi''$ is bounded above on $\theta(\mathcal J)$, the three-point identity, and (iii) with the exact variance; see "Proofs of the elementary lemmas" |
| lem:gaussmin | lemma | Incognita.P015.tiltCost_add_eq_gaussianReal | the cost is its minimum plus two squares, for all real $\rho$ and $\xi$ |
| lem:recursion | lemma | Incognita.P015.le_of_growth, Incognita.P015.le_of_contraction | Steps 1 and 2 of the proof |
| lem:constants | lemma | Incognita.P015.tendsto_log_mul_t_succ_div_log_t, Incognita.P015.tendsto_ceiling_div_log_t | (`eq:ceiling`) as limits of quotients by $\log t_\ell$ |
| lem:dispersion | lemma | Incognita.P015.information_eq, Incognita.P015.dispersion_le_information, Incognita.P015.information_mono, Incognita.P015.dispersion_mono | the identity and the minimum for every history, the monotonicity along every run |
| lem:noise | lemma | Incognita.P015.dispersion_add_le_information, Incognita.P015.evidence_le_information, Incognita.P015.evidence_leader_le_dispersion, Incognita.P015.evidence_le_mul_information_add | (i)-(iii) for every history; the third one is $I_\ell(b_m)\le W_m$ for $\ell\le m$ |
| lem:service | lemma | Incognita.P015.target_mono, Incognita.P015.target_le, Incognita.P015.eventually_mul_add_lt | Step 1 of the proof |
| lem:service | lemma | Incognita.P015.exists_served | the lemma along every sequence that follows the rule of NAP, with a rank that depends on the pair used at $t_\ell$ only; see "Proofs of the lemmas of the upper bound" |
| lem:spring | lemma | Incognita.P015.two_mul_sub_le_merge, Incognita.P015.dispersion_add_le_succ | Step 2 of the proof, in a dual form; see "Proofs of the lemmas of the upper bound" |
| lem:spring | lemma | Incognita.P015.spring_energy, Incognita.P015.budget_le_energy, Incognita.P015.spring_of_not_capped | Steps 3, 4 and 5 of the proof |
| lem:poor | lemma | Incognita.P015.log_lt_of_poor | the logarithm of the count; in (ii) the count is compared with the nets by Incognita.BatchedBandits.NAP.natCast_lt_net_iff |
| lem:alt | lemma | Incognita.P015.le_information_of_well_sampled, Incognita.P015.le_evidence_of_well_sampled | Step 2 of the proof, for every history |
| lem:alt | lemma | Incognita.P015.mul_sq_le_one_of_isPlanCapped, Incognita.P015.le_add_of_evidence_le | Step 5 of the proof: the count at $t_{\ell-1}$, and the division by $\kappa$ |
| lem:alt | lemma | Incognita.P015.alternatives_of_run | the five steps along one run |
| lem:leader | lemma | Incognita.P015.exists_poor_of_leader | Step 2 of the proof, with the bound on the evidence of Step 3 |
| lem:net | lemma | Incognita.P015.log_net_le, Incognita.P015.log_gap_mul_net_le | Steps 1 to 3 and Steps 4 and 5 of the proof, as inequalities between real numbers |
| lem:net | lemma | Incognita.P015.eventually_net_constants | the relations of `lem:constants` that these steps use, with the error of `lem:alt` |
| lem:onestep | lemma | Incognita.P015.count_le_or_net_open | the count of an arm that does not lead |
| thm:upper | lemma | Incognita.P015.exists_rpow_le_rpow_succ | (iii): a power $t_i^{a+o(1)}$ is at most $t_{i+1}^s$ when $a<sx$ |
| lem:path | lemma | Incognita.P015.sq_le_count_of_net_le_one, Incognita.P015.exp_le_count_leader | Steps 2 and 3 of the proof |
| lem:path | lemma | Incognita.P015.abs_pseudoMean_sub_le, Incognita.P015.abs_sq_div_sub_one_le, Incognita.P015.abs_div_budget_sub_le, Incognita.P015.calm_accuracy | Step 4 of the proof |
| lem:path | lemma | Incognita.P015.abs_inv_plan_sub_le, Incognita.P015.exists_plan_eq, Incognita.P015.calm_plans | Step 5 of the proof; `exists_plan_eq` serves the two degrees |
| lem:path | lemma | Incognita.P015.calm_step, Incognita.P015.calm_of_history | Step 6 of the proof, and the lemma for one history |
| lem:path | lemma | Incognita.P015.eventually_calm_constants | what "$\ell$ large" guarantees |
| lem:noisy | lemma | Incognita.P015.measureReal_noisy_le | Step 1 of the proof |
| lem:noisy | lemma | Incognita.P015.indicator_exp_le, Incognita.P015.exists_summable_le, Incognita.P015.noisy_arith | Step 2 of the proof, with a pointwise bound in place of Hölder's inequality; see "Proofs of the lemmas of the upper bound" |
| thm:price | lemma | Incognita.P015.eventually_cost_le | the upper limit of the expected cost of the path |
| lem:recursion | lemma | Incognita.P015.exists_rec_abs_sub_le | the lemma with one more step, whose value is not known to be at most $1/x^2$ |
| thm:upper | lemma | Incognita.P015.calm_or_last_noisy, Incognita.P015.tendsto_integral_div_of_noisy | (ii), Steps 3 to 5 of the proof, for arbitrary noisy events; also used for `thm:boundary` |
| thm:boundary | lemma | Incognita.P015.exists_phase, Incognita.P015.exists_calm_level | Step 1 (the phases) and Step 2 (the levels of noise) of the proof |
| thm:boundary | lemma | Incognita.P015.exists_phase_limit | Steps 5 and 6 of the proof, for any pairs whose maps $F$ converge; a constant pair gives `thm:upper`(ii) |
| thm:boundary | lemma | Incognita.P015.exists_integral_count_le | Step 3 of the proof, before the choice of the pairs |
| thm:boundary | lemma | Incognita.P015.exists_rpow_le_of_one_lt | the part of Step 1 on $\Psi$ in (ii) |
| thm:boundary | lemma | Incognita.P015.exists_regret_le, Incognita.P015.exists_tendsto_exponent | Step 4 of the proof: the regret for every exponent above the limit one, then one bound with an error $\delta_\ell\to0$ |
| lem:llr | lemma | Incognita.P015.measureReal_le_abs_sum_le, Incognita.P015.sum_pull_lt_le | (i), Chebyshev's inequality for a sum over the first $n$ pulls of an arm, for any centred functions of the rewards |
| lem:llr | lemma | Incognita.P015.measureReal_inter_sum_le_le_exp_mul | (ii), for any two sequences of kernels |
| lem:middle | lemma | Incognita.P015.counts_of_cheap | the first two bounds of the lemma, for the counts of one path |
| lem:middle | lemma | Incognita.P015.exists_middle_bound | Step 2 of the proof, for one slice, uniformly in $\varepsilon$ |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `meanBandit` | `integral_id_meanBandit` (the mean of $c$ is $\mu_c$), `gap_meanBandit` ($\Delta_c=\mu_\star-\mu_c$), `meanBandit_gaussianReal` (the Gaussian case is LMLExplore's `gaussianBandit μ 1`), `isMarkovKernel_meanBandit` |
| `meanClass` | `meanClass_eq_expFamilyClass` (P009's class, at the natural parameters of the means); witness `meanBandit_mem_meanClass` |
| `tiltCost`, `pathCost` | `tiltCost_pos` (the remark after Definition `def:costs`), `tiltCost_gaussianReal` |
| `batchTiltedMeans` | the three lines of Definition `def:tilt`: `batchTiltedMeans_of_lt`, `batchTiltedMeans_of_batchOf_eq`, `batchTiltedMeans_of_le`; the law $\mathbb Q_\ell$: `trajMeasure_batchTiltedMeans_iSup` (for $\rho=\mu_\star$ it is P012's `tiltedMeasure` at the index $\ell+1$) |
| `IsGapUniform` | `IsGapUniform.isConsistentAtBatchEnds` (the remark after Definition `def:uniform`); witness `isGapUniform_const`; exclusion `not_isGapUniform_const`; `IsGapUniform.mono_degree` |
| `NAP.batchCount`, `NAP.batchMean` | `NAP.batchCount_eq_sub` (difference of the counts at the two ends), `NAP.batchMean_one` |
| `NAP.dispersion` | `NAP.dispersion_one` (no dispersion after one batch) |
| `NAP.leader` | `NAP.leader_eq_bestSampled` (P014's `bestSampled` for the net size 0, hence also `TwoAhead.leader` with the nets 0) |
| `NAP.net` | `NAP.natCast_lt_net_iff` (the paper's comparison with the index of IMED) |
| `NAP.plan` | `NAP.plan_equation` (the equation after (`eq:plan`)), `NAP.plan_of_budget_nonpos` ($0/0=0$), `NAP.plan_of_separation_le` ($c/0=\infty$) |
| `NAP.roundPow` | `NAP.roundPow_le_iff` (it is the smallest power of 2 that is at least $t$) |
| `NAP.next` | the three cases of Algorithm `alg:nap`: `NAP.next_of_lt`, `NAP.next_of_exists`, `NAP.next_of_forall_not` |
| `nap` | `isBatched_nap`, `infoModel_nap` (the two sentences of Definitions `def:nap` and `def:schedule` on the information model), `nap_policy` |
| `NAP.IsSchedule` | witness `NAP.isSchedule_const` (the hypotheses of Theorem `thm:upper`); exclusion `NAP.not_isSchedule_const`; `NAP.IsSchedule.mul_le` |
| `NAP.ceiling` | `NAP.net_two_mul_t_succ` (the first formula of the proof of Lemma `lem:net`) |
| `NAP.IsPlanCapped` | `NAP.IsPlanCapped.plan_eq`, `NAP.plan_eq_of_not_isPlanCapped` |
| `NAP.recMap`, `NAP.recPoint` | `NAP.recMap_recPoint` ($z^\star$ is a fixed point of $F$) |

`non_vacuity` is filled in the catalogue entries of all these definitions: a frozen statement uses each of
them.

### The learner of the witnesses

The hypotheses of the lower bounds hold together only if a `β`-uniform learner exists on a grid whose
ratios tend to some $x>1$. NAP is one for $\beta>x$, by Theorem `thm:upper`, which was not proved in Lean when the witnesses were written.
So `Incognita/P015/ConfirmLearner.lean` builds a simpler learner, `confirmAlg`, for two Gaussian arms on
the grid $t_\ell=16^{2^{\ell-1}}$ ($x=2$), and proves
$E_\mu[N_c(t_\ell)]\le3072^2(\log t_\ell)^4\Delta_c^{-4}$ for all $\mu\in[0,1]^2$ and $\ell\ge1$
(`integral_pullCount_meanBandit_le`). Hence it is `2`-uniform (`isGapUniform_confirmAlg`), and it satisfies
the hypothesis of Corollary `cor:incompatible` with $q=2$.

* *Rule.* At $t_\ell$ an arm is confirmed as the worse one if its empirical mean is below the other one by
  more than three times the sum of the two radii $\sqrt{12\log t_\ell/N(t_\ell)}$. The next batch multiplies the
  count of a confirmed arm by 8, and pulls the other arm the rest of the time. If no arm is confirmed,
  each arm gets half of the pulls.
* *Proof.* An arm confirmed at $t_{\ell-1}$ stays confirmed at $t_\ell$, since its count is multiplied by 8 and
  $\log t$ by 2. So if no arm is confirmed at $t_\ell$, none was at $t_{\ell-1}$, each arm has $t_\ell/2$ pulls and
  $\Delta^2t_\ell\le1536\log t_\ell$; then $t_{\ell+1}=t_\ell^2\le(1536\log t_\ell)^2\Delta^{-4}$. This holds when the
  empirical means are within their radii at $t_{\ell-1}$ and $t_\ell$, and the other case costs at most 8 pulls in
  expectation.

*Remark on the degree $\beta=x$.* By Proposition `prop:threshold`(i) this degree is the smallest possible one.
The paper has uniform learners for every $\beta>x$ and leaves $\beta=x$ open. `confirmAlg` is an example of
$\beta=x$, for one grid ($x=2$), two arms and the Gaussian family. It does not contradict the paper, whose
statements exclude no $\beta\ge x$, and it says nothing on the other grids of $\mathcal G_2$.

### The learner of the witness of `thm:price`

Theorem `thm:price` needs a consistent learner with $\limsup_\ell E_\mu[N_a(t_\ell)]/\log t_\ell\le2x^2/\Delta_a^2$ at
one instance. `confirmAlg` does not have this constant. `Incognita/P015/PriceLearner.lean` builds `priceAlg`, on the same
grid ($x=2$), for the instance $\mu=(0,\frac12)$ and its sub-optimal arm $a$ = `false`, where $2x^2/\Delta_a^2=32$. Write
$L=\log t_\ell$, $L'=\log t_{\ell+1}=2L$ and $\varepsilon=L^{-1/4}$.

* *Rule.* At $t_\ell$ the data look like $\mu$ if $\hat\mu_a\le\varepsilon$ and $\hat\mu_b\ge\frac12-\varepsilon$. If they do, the
  next batch raises the count of $a$ to $32L'$. If not, it raises to $L'^2$ the count of $a$ when this count is below $L^2$,
  and otherwise the count of the arm with the smaller empirical mean. The other arm is pulled the rest of the time.
* *Counts.* For $\ell$ large, $N_a(t_\ell)\ge32L$ and $N_b(t_\ell)\ge L^2$ on almost every run (`ae_goodRank`).
* *Deviations.* $P(N_c(t)\ge n,\ \hat\mu_c-\mu_c\ge y)\le e^{-ny^2/2}$, by Ville's inequality on the stack of rewards, without a
  union bound over the count (`measureReal_deviation_le`). A factor $t$ would be too large in the last item below.
* *Constant* (`eventually_integral_div_log_lt`). Under $\mu$ the data do not look like $\mu$ with a probability of at most
  $2e^{-16\sqrt L}$, and this costs $L'^2+1$ pulls. A wrong order of two means with $L^2$ pulls each costs $t_{\ell+1}$ pulls,
  with a probability of at most $2e^{-L^2\Delta^2/8}$. So the expected excess of $N_a(t_\ell)$ over $32L+1$ grows by $O(1)$ at
  each rank, and it is $O(\ell)=o(L)$.
* *Consistency* (`isConsistentAtBatchEnds_priceAlg`). If $a$ is optimal for the instance $\nu$, the arm $b$ gets a whole batch
  only after a wrong order, or when the data look like $\mu$ at $t_\ell$ or $t_{\ell-1}$. Either $\nu_a>\frac12$, and
  $\hat\mu_a$ is below $\nu_a$ by at least $\frac12$ for $\ell$ large, with a probability of at most
  $e^{-4L}=1/t_{\ell+2}$; or $\nu_b<\nu_a\le\frac12$, and $\hat\mu_b$ is above $\nu_b$ by a constant, with a probability of
  $e^{-cL^2}$. So the expected count of the sub-optimal arm is $O(L^2)$ in all cases.

## Modelling decisions

1. **The family.** The paper's $\nu_\circ$ is a measure `ρ` on `ℝ`, the law of mean $m$ is
   `ρ.expFamily id (ρ.natParam id m)`, $\psi'(\Theta)$ is `ρ.expFamilyMeans id` and
   $\mathrm{kl}(m,m')$ is the real `ρ.expFamilyDiv id m m'`, equal to `klDiv` of the two laws
   (LMLExplore's `Measure.klDiv_expFamily_natParam`). LMLExplore takes for $\Theta$ the interior of all
   the natural parameters, where the paper takes any open interval on which $\psi''>0$: this loses nothing,
   since the paper's interval is contained in that interior and the laws are the same. The
   condition $\psi''>0$ is not a hypothesis: it follows from the existence of two distinct means
   (`Measure.not_ae_eq_const_of_mem_expFamilyMeans`). The set $\mathcal J$ is `Set.Icc j₀ j₁` with
   `j₀ < j₁` and `Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id`. The Gaussian case is `ρ = gaussianReal 0 1`
   and $\mathcal J=$ `Set.Icc 0 1`.
2. **Instances by their means.** The paper indexes the instances by the vector of means, P009 by the
   natural parameters. `meanBandit ρ μ` is P009's `expFamilyBandit` at `ρ.natParam id (μ c)`, so that the
   statements read as in the paper and P009's results apply. $\mu^{(m)}$ is `Function.update μ a m`.
   In the Gaussian statements the instance can be written `gaussianBandit μ 1` (`meanBandit_gaussianReal`).
3. **Uniformity.** `IsGapUniform alg g E β` is stated for a class `E` of kernels, as
   `IsConsistentAtBatchEnds`; the paper's class is `meanClass ρ J`. The constant is chosen after the exponent
   and before the instance, the arm and the batch. `gap ν c ^ (-2 * β)` is a real power, used for a positive
   gap only. The learner is not asked to be batched: this is a hypothesis of the statements.
4. **Costs of a path.** $\mathsf A(\xi)$ is $\mathsf B(\mu_a,\xi)$, so there is one function
   `tiltCost ρ β M r ξ`, with $M=\mu_\star$. `pathCost` takes the actions of a run as an argument
   (`IT.action` for the canonical process).
5. **Laws with a mean that changes with the round.** P012's `tiltedMeasure` has two stages and laws given as
   arms of a kernel; $\mathbb Q_\ell$ has three stages, and Lemma `lem:llr` compares two arbitrary sequences
   of means. Both are laws `trajMeasure alg (Environment.banditSeq ν)` of LML, with
   `ν n = meanBandit ρ (Function.update μ a (r n))`. `batchTiltedMeans` gives the means for
   $\mathbb Q_\ell$; no new measure is defined. When the mean of the tilted batch is $\mu_\star$ the last two
   stages are the same, and the law is `tiltedMeasure` (`trajMeasure_batchTiltedMeans_iSup`).
6. **One learner for NAP and scheduled NAP.** `nap e g β ω` takes two sequences, and the pair
   `(β ℓ, ω ℓ)` is used at $t_\ell$. `NAP(b, w)` is the case of constant sequences. For
   sequences that do not depend on the grid, the family is in $\mathcal M_0$ (`infoModel_nap`); a sequence chosen
   from the grid gives a batched learner (`isBatched_nap`). `β 0` and `ω 0` are not used. The conditions
   $\beta>1$ and $\omega\in(0,1]$ are hypotheses of the statements.
7. **Orders and rounds.** The fixed order of the arms is an equivalence `e : Fin K ≃ α`, so $K$ is the
   number of arms; it is used for the first batch, for the ties of the leader and for "the first such arm".
   The paper's round $t$ is the round $n=t-1$ of LML: `roundPow n` is the smallest power of 2 that is
   at least $n+1$, and $N_a(t-1)$ is `pullCount' n h a`.
8. **Statistics at a batch end.** They are functions of the history `h` of the rounds `< n`, with a cutoff at
   $t_\ell$, as for HY and TwoAhead: $N_c(t_\ell)$ is `HY.count h (g.t ℓ) c` and $\hat\mu_c(t_\ell)$ is
   `HY.pseudoMean 0 h (g.t ℓ) c`, with value 0 for an arm without pull. On a run they are read on
   `IT.hist (g.t ℓ) ω`. The dispersion is defined as the information against the empirical
   means, which is the paper's formula. The maximum over the arms in the evidence is a supremum in `ℝ`
   over a finite type. The index $j$ of the batches runs over `Finset.Icc 1 ℓ`.
9. **Nets and plans.** The round $s$ is a real number, since the paper uses $s=t_{\ell+1}/2$. The
   conventions $0/0=0$ and $c/0=\infty$ of (`eq:plan`) are written out, because $c/0=0$ in Lean: the plan
   is 0 when the numerator is 0, the second term when only the denominator is 0, and the minimum
   otherwise. As in the paper, the level $(1+\omega)x_\ell$ of the first plan is multiplied by
   $x_\ell$ again in the budget, which gives the factor $x^2$.
10. **Capped plans.** `IsPlanCapped e g ℓ h a r lam` is about the plan computed at $t_\ell$, and so is the
    paper's definition at the rank $\ell+1$. "Its second term and not the first one" means that the second
    term is smaller than the first one, which is $+\infty$ when only the denominator is 0. In case of equality the plan
    is not capped: it is then also its first term, which is what Lemma `lem:spring` needs.
11. **The recursion.** The degree $\beta\in(x,\infty]$ is an element of `ℝ≥0∞`, and the case $\beta=\infty$ is
    written out as in the paper. The number $f=1/(4x^3)$ is written out in the statements.

12. **Lower and upper limits.** $\liminf u\ge L$ is `∀ c < L, ∀ᶠ ℓ in atTop, c < u ℓ`, $\limsup u\ge L$ is
    `∀ c < L, ∃ᶠ ℓ in atTop, c < u ℓ`, and $\limsup u>L$ is `∃ c > L, ∃ᶠ ℓ in atTop, c < u ℓ`. The real
    `Filter.liminf` and `Filter.limsup` have junk values on unbounded sequences. An infinite
    upper limit satisfies the last two forms, as in the paper.
13. **Hypotheses on the instance.** The vector of means `μ : α → ℝ` has its values in `Set.Icc j₀ j₁`, and
    $\mu_\star$ is `⨆ c, μ c`, the maximum over a finite set. `[IsMarkovKernel (meanBandit ρ μ)]` follows from the
    other hypotheses (`isMarkovKernel_meanBandit`); it is there because `Environment.bandit` needs it. The paper's
    mean $\rho$ is `r` in Lean, where `ρ` is the measure of the family.
14. **The supremum of `thm:lower`(ii)** is a real `⨆` over the product of `Set.Icc (μ a) μ⋆` and
    `Set.Ico (μ a) μ⋆`. The product is not empty and the values are bounded by $x^3/\mathrm{kl}(\mu_a,\mu_\star)$, so
    it is the true supremum. (iii) is about this number only, so it has no grid and no learner.
15. **The function $\varphi$** is `φ : ℝ → ℝ` with its three properties on $[2,\infty)$; its values below 2 are not
    used, since $t_\ell\ge2$ for $\ell\ge1$. The bound on the counts in `cor:incompatible` is a hypothesis on every
    vector of means of $\mathcal J^{\mathcal A}$.
16. **Corollary `cor:hy`.** HY with its default parameters is `hy 1 2 g`, as in P000's `hy_tendsto_count`. The
    Bernoulli instances are LMLExplore's `bernoulliBandit p` with `p : α → [0, 1]`. A supremum equal to
    $\infty$ is "every real number is exceeded".
17. **The worst-case regret of `prop:threshold`(ii)** is stated at one instance for each $\ell$, which gives the bound
    on the supremum. The two forms are equivalent, since $\alpha>0$ is arbitrary: a supremum at least
    $t_\ell^{1-1/(2x)-\alpha/2}$ is above $t_\ell^{1-1/(2x)-\alpha}$, so some instance is.
18. **One statement for two results.** Items (ii) and (iii) of `thm:main` are `thm:upper`(i)-(ii) and
    `thm:boundary`(i), word for word, so the docstrings of these statements cite both results and there is no
    second copy. Items (i) and (iv) have statements of their own: they combine or specialise frozen statements
    that cite `thm:lower` and `prop:threshold` only.
19. **Dependence of the constants of NAP.** A constant that "depends only on the grid, $K$, $\beta$ and
    $\omega$" is chosen after these data and before the order `e` of the arms, the instance, the arm and the
    batch. The regret is $\sum_c\Delta_cE_\mu[N_c(t_\ell)]$, and a bound on its supremum is a bound for every instance.
20. **Corollary `cor:minimax`.** A learner of $\mathcal M_0$ is a family `π` with `InfoModel 0 π`, chosen before
    the grid. The limit exists: it is a number `L` with a bound.
21. **Scheduled NAP in `thm:boundary`.** The last sentence of the theorem is part of both statements: they give
    sequences `b` and `w`, chosen after the grid and $\beta$ or $\Psi$, and claim the properties of
    `nap e g b w`. The conditions $b_\ell>1$ and $w_\ell\in(0,1]$ of Definition `def:schedule` are in the conclusion.
22. **The exponent $1-\frac1{2x}+o(1)$** is a sequence `δ` with limit 0, chosen before the instance. The bound
    is for all $\ell\ge1$: the regret is at most $t_\ell$, so `δ` can be large at the first ranks.
23. **Lemma `lem:family`.** The logarithm of the density is Mathlib's `llr`. Item (iii) contains the square
    integrability of this variable, since the integral and the variance are 0 in Lean without it.
24. **The constant of `lem:llr`(i)** is any `C ≥ 1` that satisfies the bound on the variance in
    `lem:family`(iii), the only property that the proof uses. This is a little more general than the paper, whose
    constant satisfies the four items. No grid appears in (i), as in the paper.
25. **Events of the next decision.** "Determined by the rewards up to $t_j$ and the actions up to $t_{j+1}$" is
    measurability for the σ-algebra of P012's `batchObs`.
26. **"The minimiser" of `lem:gaussmin`** is unique, and the statement says it.
27. **Ranks and $o(\log t_\ell)$ in the lemmas of the upper bound.** Definition `def:rank-constants` lets $\ell_0$ and
    $(\delta_\ell)$ depend only on the grid, $K$ and the pairs $(\beta,\omega)$ at $\ell$ and $(\beta',\omega')$ at $\ell-1$. In Lean four
    reals `b w b' w'` are fixed first, then `δ` with limit 0 and `ℓ₀` are chosen, and the property is claimed for
    every `ℓ ≥ ℓ₀`, every order of the arms, every schedule that has these pairs at `ℓ` and `ℓ - 1`, every instance
    and every arm. Pairs that no schedule has are harmless: nothing is claimed for them. One `δ` serves all the
    bounds of a lemma (the largest one). At $\ell=1$ the index `ℓ - 1 = 0` is not a rank, but `ℓ₀` can be
    increased.
28. **"For every outcome"** is "for almost every run" under `trajMeasure`: the canonical space also contains runs
    that do not follow the rule of NAP, and they have probability 0.
29. **Deterministic lemmas.** `lem:dispersion` and `lem:noise`(i)-(iii) are inequalities between quadratic forms,
    true for every sequence of actions and rewards. They are stated for every element of the canonical space,
    without the learner, the law of the rewards, the limit of the ratios and the bounds on the means.
30. **`lem:constants`** is about two real numbers with $0<\omega\le1$ and $(1+\omega)x\le\beta$, the conditions that
    `NAP.IsSchedule` gives at every rank (`NAP.IsSchedule.mul_le`). The relations with $o(\log t_\ell)$ are
    two-sided bounds at every $\ell\ge1$.
31. **Integrability.** The first bound of `lem:noise`(iv) contains the integrability of $e^{\theta Z_\ell}$, since the integral
    is 0 in Lean without it. The other expectations are those of bounded variables.
32. **Lemmas that assume `lem:onestep`.** `lem:unroll` and `lem:noisy` assume that its first claim holds from the
    rank $\ell_0$ on. This is a hypothesis on the run, written out with the pair `(β i, ω i)` at each rank `i`, for
    the instance and the arm of the conclusion only. In `lem:unroll`(iv) the second claim is assumed for some
    sequence $\delta$, whose limit plays no role. The convention $\omega_0:=\omega_1$ is the index `max (i - 1) 1`.
33. **Assumption `ass:gap` and calm ranks.** The paper's lower bound $g$ on the positive gaps is `g₀`, since `g` is the
    grid. The sequence $z_\ell$ of Definition `def:calm` is a variable `z` with its defining equation. In
    `lem:noisy` the pair at $t_\ell$ is fixed before the summable sequence $q$, which is the paper's "for a fixed pair".
34. **Theorem `thm:price`.** $\limsup u\le L$ is `∀ b > L, ∀ᶠ ℓ in atTop, u ℓ < b`, for the reason of decision 12. The
    two conditions $\sigma\in(0,1-\mu_\star]$ and $\sigma\le\mu_\star$ keep the means $\mu_\star\pm\sigma$ in $[0,1]$. The
    remark after the theorem (which arm is optimal in the two instances) is not a claim of the theorem.

## Back-translations

The frozen statements, read from Lean alone. In all of them the arms are a finite set of $K\ge2$ elements and
$t_\ell$ are the ends of the grid `g`. In all but `lower_sup_gaussian` and `hy_remainder`, `ρ` is a measure on $\mathbb R$
and $[j_0,j_1]$, $j_0<j_1$, is an interval of means of the exponential family of `ρ`. In all but
`lower_sup_gaussian`, $\log t_{\ell+1}/\log t_\ell\to x$ with $x>1$. The number $N_c(t)$ counts the pulls of $c$ in the first
$t$ rounds, $M$ is the maximum of the means $\mu$, and
$\Phi(r,\xi)=\mathrm{kl}(r,M)+\beta\,\mathrm{kl}(r,\xi)$.

- `path_cost_lower`: let `alg` be batched on `g` and `β`-uniform on the instances with means in $[j_0,j_1]$, for
  some $\beta>0$. Let $\mu$ have its values in $[j_0,j_1]$, $M<j_1$ and $\mu_a<M$. For $r\in[\mu_a,M]$,
  $\xi\in[\mu_a,M)$ and every $c<1$, the expectation of
  $\Phi(\mu_a,\xi)N_a(t_\ell)+\Phi(r,\xi)(N_a(t_{\ell+1})-N_a(t_\ell))$ divided by $\log t_{\ell+3}$ is above $c$ for all large
  $\ell$. Differences with `thm:lower`(i): none but the form.
- `lower_limsup`: same hypotheses, without $r$ and $\xi$. Let $S$ be the supremum of
  $x^3/(\Phi(\mu_a,\xi)+(x-1)\Phi(r,\xi))$ over $r\in[\mu_a,M]$ and $\xi\in[\mu_a,M)$. For every $c<S$,
  $E_\mu[N_a(t_\ell)]/\log t_\ell>c$ for infinitely many $\ell$; and $S>x^2/\mathrm{kl}(\mu_a,M)$. Differences with
  `thm:lower`(ii): none but the form.
- `lower_sup_gaussian`: for the family of $\mathcal N(0,1)$, $x>1$, $\beta>0$, means in $[0,1]$, $M<1$ and $\mu_a<M$, the
  number $S$ is $\frac2{(M-\mu_a)^2}x^2\frac{x+\beta}{1+\beta}$. This is `thm:lower`(iii).
- `incompatible`: let $q>0$, $\varphi\ge1$ on $[2,\infty)$, $\varphi(t)/t^p\to0$ for every $p>0$, $\varphi$ bounded above on
  every $[2,T]$. Let `alg` be batched on `g` with $E_m[N_c(t_\ell)]\le\varphi(t_\ell)(\max m-m_c)^{-2q}$ for every vector $m$ of
  means in $[j_0,j_1]$, every $c$ with $m_c<\max m$ and every $\ell\ge1$. Then, for $\mu$ in $[j_0,j_1]$ with $M<j_1$ and
  $\mu_a<M$, there is $c>x^2/\mathrm{kl}(\mu_a,M)$ with $E_\mu[N_a(t_\ell)]/\log t_\ell>c$ for infinitely many $\ell$. Differences
  with `cor:incompatible`: none but the form.
- `hy_remainder`: for $q$ and $\varphi$ as in `incompatible` and every real $B$, there are Bernoulli arms with means
  $p_b\in[1/4,3/4]$, an arm $c$ with $p_c<\max p$ and $\ell\ge1$ such that
  $(\max p-p_c)^{2q}E_p[N_c(t_\ell)]/\varphi(t_\ell)>B$ for HY with the parameters $w_0=1$ and $\beta=2$ on `g`. Differences
  with `cor:hy`: none but the form.
- `price_of_optimality`: for the family of $\mathcal N(0,1)$ and means in $[0,1]$, let `alg` be batched on `g` and
  consistent: $E_m[N_c(t_\ell)]/t_\ell^p\to0$ for every $m$ in $[0,1]$, every $c$ with $m_c<\max m$ and every $p>0$. Let
  $\mu$ have its values in $[0,1]$, $M<1$ and $\mu_a<M$, and assume that for every $b>\frac{2x^2}{(M-\mu_a)^2}$ the quotient
  $E_\mu[N_a(t_\ell)]/\log t_\ell$ is below $b$ for all large $\ell$. Let $\beta,\eta>0$. There is $\ell_0$ such that, for
  every $\ell\ge\ell_0$, some $\sigma$ with $0<\sigma\le1-M$ and $\sigma\le M$ has
  $\sigma^{-2\beta}t_\ell^{\frac{x-1}{x+\beta}-\eta}$ at most the larger of $E[N_a(t_\ell)]$ when $a$ has mean $M-\sigma$ and
  $\sum_{c\ne a}E[N_c(t_\ell)]$ when $a$ has mean $M+\sigma$, the other means being those of $\mu$. Differences with
  `thm:price`: none but the form.
- `uniform_degree`: if `alg` is batched on `g` and `β`-uniform on the instances with means in $[j_0,j_1]$, for some
  $\beta>0$, then $x\le\beta$. This is `prop:threshold`(i).
- `worst_regret_lower`: for every learner batched on `g` and every $p>0$ there is $\ell_0$ such that, for every
  $\ell\ge\ell_0$, some instance $\mu$ with means in $[j_0,j_1]$ has
  $\sum_c(M-\mu_c)E_\mu[N_c(t_\ell)]\ge t_\ell^{1-1/(2x)-p}$. Difference with `prop:threshold`(ii): one instance instead of the
  supremum over the instances, an equivalent form (modelling decision 17).

- `main_lower`: for the family of $\mathcal N(0,1)$ and means in $[0,1]$, let `alg` be batched on `g` and
  `β`-uniform, $\beta>0$. If $M<1$ and $\mu_a<M$, then for every $c<\frac2{(M-\mu_a)^2}x^2\frac{x+\beta}{1+\beta}$,
  $E_\mu[N_a(t_\ell)]/\log t_\ell>c$ for infinitely many $\ell$. Differences with `thm:main`(i): none but the form.
- `main_degree`: for the same family, if $0<\beta<x$, a learner batched on `g` is not `β`-uniform. This is
  `thm:main`(iv).
- `upper_finite_time`: same family; $x<\beta$, $0<\omega\le1$, $(1+\omega)x\le\beta$. There is one $C$ such that, for
  every order of the arms, every $\mu$ with values in $[0,1]$, every $c$ with $\mu_c<M$ and every $\ell\ge1$, NAP
  with constant parameters has $E_\mu[N_c(t_\ell)]\le(M-\mu_c)^{-2\beta}\exp(C(\log\log(16t_\ell))^2)$. Moreover it
  is `β`-uniform, for every order. Differences with `thm:upper`(i) and the first half of `thm:main`(ii): none but the
  form; that NAP is in $\mathcal M_0$ is the lemma `infoModel_nap`.
- `upper_limit`: same hypotheses, an order, $\mu$ and $c$. Then $E_\mu[N_c(t_\ell)]/\log t_\ell$ tends to
  $(1+\omega)\frac2{(M-\mu_c)^2}x^2\frac{x+\beta}{1+\beta}$. This is `thm:upper`(ii) and the second half of
  `thm:main`(ii).
- `upper_regret`: same hypotheses and $(1+\omega)x^2/(x-\frac12)\le\beta$. There is one $C$ such that, for every order,
  every $\mu$ and every $\ell\ge1$, $\sum_c(M-\mu_c)E_\mu[N_c(t_\ell)]\le C\,t_\ell^{1-1/(2x)+\omega/8}$. This is
  `thm:upper`(iii).
- `minimax_constant`: for $x>1$ and $0<\varepsilon<1$ there is a family of learners in $\mathcal M_0$ such that, on
  every grid with ratios tending to $x$: for all $\mu$ and $c$ the quotient $E_\mu[N_c(t_\ell)]/\log t_\ell$ has a limit, at
  most $(1+\varepsilon)\frac{2x^2}{(M-\mu_c)^2}$; and some $C$ bounds the regret of all $\mu$ and $\ell\ge1$ by
  $C\,t_\ell^{1-1/(2x)+\varepsilon}$. This is `cor:minimax`.
- `boundary_uniform`: for a grid and $\beta>x$ there are sequences $b_\ell>1$, $w_\ell\in(0,1]$ such that, for every order,
  NAP with these sequences is batched, `β`-uniform, and $E_\mu[N_c(t_\ell)]/\log t_\ell$ tends to
  $\frac2{(M-\mu_c)^2}x^2\frac{x+\beta}{1+\beta}$ for all $\mu$ and $c$. This is `thm:boundary`(i) and `thm:main`(iii).
- `boundary_superpolynomial`: for a grid and $\Psi\ge1$ on $[1,\infty)$ with $\log\Psi(u)/\log u\to\infty$ there are such
  sequences, a number $C$ and $\delta_\ell\to0$ such that, for every order and $\mu$: for every $c$ with $\mu_c<M$ the quotient
  tends to $\frac{2x^2}{(M-\mu_c)^2}$ and
  $E_\mu[N_c(t_\ell)]\le\exp(C(\log\log(16t_\ell))^2)\Psi(\frac1{M-\mu_c})$ for $\ell\ge1$; and the regret is at most
  $t_\ell^{1-1/(2x)+\delta_\ell}$ for $\ell\ge1$. This is `thm:boundary`(ii).
- `family_regularity`: there is $C\ge1$ such that for $r,m,m'$ in $[j_0,j_1]$: $\mathrm{kl}(m,m')$ is between
  $C^{-1}(m-m')^2$ and $C(m-m')^2$; $|\mathrm{kl}(r,m)-\mathrm{kl}(r,m')|\le C|m-m'|$; the log-likelihood ratio of the
  laws of means $m$ and $m'$ is in $L^2$ of the law of mean $r$, with integral $\mathrm{kl}(r,m')-\mathrm{kl}(r,m)$ and
  variance at most $C(m-m')^2$; if $m<m'$, some $\delta>0$ has
  $\mathrm{kl}(m+h,m')\le\mathrm{kl}(m,m')-\delta h+Ch^2$ on $[0,m'-m]$. Difference with `lem:family`: the word
  "$L^2$" is added (modelling decision 23).
- `llr_deviation`: let $C\ge1$ bound the variances as above. For any learner, run when the arm $a$ has mean $r_s$ at
  the round $s$ and the others the means $\mu$, for $u<v$, $n\ge1$, $y>0$: the probability that the sum over the pulls of
  $a$ in the rounds $u,\dots,v-1$ of the log-likelihood ratios of the means $r_s$ against $m_s$ differs from the sum of
  $\mathrm{kl}(r_s,m_s)$ by at least $y$ while $N_a(v)\le N_a(u)+n$ is at most $Cn\max_s(r_s-m_s)^2/y^2$. Difference
  with `lem:llr`(i): the constant (modelling decision 24).
- `llr_change_measure`: for a learner batched on `g`, $j\ge1$ and an event $E$ that depends on the actions and rewards
  before $t_j$ and on the actions before $t_{j+1}$: the probability, for the means $r$, that $E$ holds and the same sum over
  the rounds before $t_j$ is at most $y$, is at most $e^y$ times the probability of $E$ for the means $m$. This is
  `lem:llr`(ii).
- `gaussian_min`: in the Gaussian family, for $\beta>0$, $0<n'<n$ and $\mu_a<M$, the function
  $n'\Phi(\mu_a,\xi)+(n-n')\Phi(r,\xi)$ has a minimiser on $[\mu_a,M]\times[\mu_a,M)$, with the value
  $\frac{(M-\mu_a)^2}2\cdot\frac{(1+\beta)nn'}{n+\beta n'}$ and $0<\Phi(r,\xi)<\Phi(\mu_a,\xi)$, and no other minimiser.
  Difference with `lem:gaussmin`: uniqueness, which the paper's "the minimiser" says.
- `middle_batch`: let `alg` be batched on `g` and consistent on the instances with means in $[j_0,j_1]$, $M<j_1$,
  $\mu_a<M$, $\beta>0$, $r\in[\mu_a,M]$, $\xi\in[\mu_a,M)$ and $p,\eta\in(0,1)$. There are $p_1>0$ and $\ell_0$ such that, for all
  $\varepsilon\in(0,1)$ and $\ell\ge\ell_0$, if the cost of the path is at most $(1-\varepsilon)\log t_{\ell+3}$ with probability at least
  $p$ under $\mu$, there are $\zeta\in[0,1/\beta]$ and an event $E$ that depends on the actions and rewards before
  $t_{\ell+1}$ and the actions before $t_{\ell+2}$, of probability at least $p_1$ when $a$ has mean $\mu_a$ before $t_\ell$, $r$ in the
  next batch and $M$ afterwards, on which the three bounds of the lemma hold. This is `lem:middle`.
- `cheap_path`: same hypotheses. There is $\ell_0$ such that, for the same $\varepsilon$ and $\ell$, some $\sigma\in(0,1)$ with
  $M\pm\sigma\in[j_0,j_1]$ has $\sigma^{-2\beta}t_{\ell+3}^{\varepsilon-\eta}$ at most the larger of $E[N_a(t_{\ell+3})]$ when $a$ has mean
  $M-\sigma$ and $\sum_{c\ne a}E[N_c(t_{\ell+3})]$ when $a$ has mean $M+\sigma$. This is `prop:key`.
- `rec_fixed_point`: for $x>1$, $\beta\in(x,\infty]$, $w\in[0,1]$, $(1+w)x\le\beta$ and every real $z$,
  $F(z)-z^\star=-\frac x\beta(z-z^\star)$, with $\frac x\infty=0$, and $F(z)\ge\frac1{4x^3}$ if $z\le1/x^2$. This is
  `lem:fixed-point`.
- `rec_converges`: for the same $x,\beta,w$ there are $\varrho_0>0$ and $C\ge1$ such that for $0<\varrho\le\varrho_0$ and $b>0$ there
  is $k_0$ such that, for $k_1\ge k_0$, every sequence with values in $(0,1/x^2]$ up to $k_1$, $z_0\ge b$ and the two
  inequalities of the lemma for $k<k_1$ is within $C\varrho$ of $z^\star$ from $k_0$ to $k_1$. This is `lem:recursion`.

For the lemmas of the upper bound, write $L_\ell=\log t_\ell$, $\Delta_c=M-\mu_c$, $\kappa=1+\frac w4$, $\gamma=\frac{wx^2}{8b}$,
$R_\ell=\kappa x_\ell\log(2t_{\ell+1})$ and $Z_\ell=D_\ell(\mu)$, where $D_\ell$, $W_\ell$, $I_\ell$, $b_\ell$ are the statistics of the
history before $t_\ell$. "Uniformly for the pairs $(b,w)$, $(b',w')$" means: there are $\delta_\ell\to0$ and $\ell_0$ such that, for
$\ell\ge\ell_0$, every order of the arms, every schedule with the pair $(b,w)$ at $\ell$ and $(b',w')$ at $\ell-1$, and every $\mu$ in
$[0,1]$, almost every run of NAP with Gaussian rewards has the property. $c$ is any arm with $\mu_c<M$.

- `rank_constants`: for $0<w\le1$ and $(1+w)x\le b$: $\frac{wx}8\le\kappa x-\gamma-x$; $\gamma<\kappa(1-\frac1b)x^2$;
  $(1+w)\kappa x^2\le b\kappa x$; $\kappa x^2+b\gamma=(1+\frac{3w}8)x^2<(1+w)x^2$; for some $\delta_\ell\to0$ and all $\ell\ge1$,
  $|R_\ell-\kappa x^2L_\ell|\le\delta_\ell L_\ell$ and $|L_{\ell+1}-xL_\ell|\le\delta_\ell L_\ell$; and $L_{\ell+1}\le R_\ell-\gamma L_\ell$ for $\ell$ large.
  This is `lem:constants`.
- `dispersion_least`: on every sequence of actions and rewards, for $\ell\ge1$,
  $D_\ell(u)=W_\ell+\frac12\sum_cN_c(t_\ell)(\hat\mu_c(t_\ell)-u_c)^2$, $W_\ell$ is the least value of $D_\ell$, and $D_\ell(u)$ and $W_\ell$ do not decrease
  with $\ell$. This is `lem:dispersion`; $W_\ell\le Z_\ell$ is a special case of the second claim.
- `noise_evidence`: on every such sequence, for $\ell\ge1$ and every $\mu$: $D_\ell(u)$ is at least
  $W_\ell+\frac12H_\ell(b,c)(\hat\mu_b-\hat\mu_c-(u_b-u_c))^2$ for $b\ne c$; $I_\ell(c)\le D_\ell(u)$ when $u_c$ is the largest coordinate, so
  $I_\ell(c)\le Z_\ell$ when $c$ is optimal; $I_{\ell-1}(b_\ell)\le Z_\ell$ for $\ell\ge2$; and
  $I_\ell(c)\le(1+\tau)Z_\ell+\frac12(1+\frac1\tau)N_c(t_\ell)\Delta_c^2$ for $\tau>0$. This is `lem:noise`(i)-(iii).
- `noise_exp_moment`: for a schedule, $\mu$ in $[0,1]$ and $\ell\ge1$: $e^{\theta Z_\ell}$ is integrable with integral at most
  $(1-\theta)^{-K\ell/2}$ for $\theta\in(0,1)$, and the integral of $e^{\min(Z_\ell,r)}$ is at most $1+er(r+1)^{K\ell/2}$ for $r\ge0$. This is
  `lem:noise`(iv), with the integrability added.
- `noise_ceiling_moment`: there is one $C$ for the grid such that, for all orders, schedules, $\mu$ and $\ell\ge1$, the
  integral of $e^{\min(Z_\ell,R_\ell)}$ is at most $\exp(C(\log\log(16t_\ell))^2)$. This is `lem:noise`(v).
- `targets_served`: uniformly for the pairs, $T_\ell(a,\frac{t_{\ell+1}}2)\le N_a(t_{\ell+1})\le\max(N_a(t_\ell),T_\ell(a,2t_{\ell+1}))+1$ for
  every $a\ne b_\ell$, and $N_{b_\ell}(t_{\ell+1})\ge\frac{t_{\ell+1}}2$. This is `lem:service`.
- `plan_springs`: uniformly for the pairs, for every $c\ne b_{\ell-1}$: if the plan of degree $b'$ and level $(1+w')x_{\ell-1}$
  computed at $t_{\ell-1}$ is not capped, $I_\ell(c)+bW_\ell\ge(1+w)x^2L_\ell-\delta_\ell L_\ell$; if the plan of degree and level $\frac12$ is
  not capped, $I_\ell(c)+\frac12W_\ell\ge\frac x2L_\ell-\delta_\ell L_\ell$. This is `lem:spring`.
- `poorly_sampled`: uniformly for the pairs, for every arm $i$ with $N_i(t_\ell)<L_\ell^{3/2}/\Delta_c^2$: if $i=b_{\ell-1}$,
  $\log\Delta_c^{-2}\ge L_\ell-\delta_\ell L_\ell$; and always $I_{\ell-1}(i)+b\log\Delta_c^{-2}\ge\kappa xL_\ell-\delta_\ell L_\ell$ and
  $I_{\ell-1}(i)+\frac12\log\Delta_c^{-2}\ge(\frac12-\frac{w'}8)L_\ell-\delta_\ell L_\ell$. This is `lem:poor`.
- `two_alternatives`: uniformly for the pairs, if $Z_\ell<R_\ell$, then either $Z_\ell+b\log\Delta_c^{-2}\ge xL_\ell-\delta_\ell L_\ell$ and
  $Z_\ell+\frac12\log\Delta_c^{-2}\ge(\frac12-\frac{w'}4)L_\ell-\delta_\ell L_\ell$, or $I_\ell(c)+bZ_\ell\ge(1+w)x^2L_\ell-\delta_\ell L_\ell$ and
  $2I_\ell(c)+Z_\ell\ge xL_\ell-\delta_\ell L_\ell$. This is `lem:alt`.
- `suboptimal_leader`: uniformly for the pairs, if $b_\ell=c$, then
  $t_{\ell+1}\le\Delta_c^{-2b}e^{\min(Z_\ell,R_\ell)}t_\ell^{-\gamma}$ and
  $\log\Delta_c\le\min(Z_\ell,R_\ell)-(\frac12-\frac{w'}8)L_\ell+\delta_\ell L_\ell$. This is `lem:leader`.
- `suboptimal_net`: uniformly for the pairs, let $v$ be the larger of the two nets of $c$ at $2t_{\ell+1}$. If $v>1$, then
  $v\le\Delta_c^{-2b}e^{\min(Z_\ell,R_\ell)}t_\ell^{-\gamma}$ and, when $b\ge\frac{(1+w)x^2}{x-1/2}$,
  $\log(\Delta_cv)\le\min(Z_\ell,R_\ell)+(x-\frac12+\frac{w'-w}4)L_\ell+\delta_\ell L_\ell$. This is `lem:net`.
- `one_batch`: uniformly for the pairs, $N_c(t_{\ell+1})$ is at most
  $3(\log2t_{\ell+1})^2N_c(t_\ell)+\Delta_c^{-2b}e^{\min(Z_\ell,R_\ell)}t_\ell^{-\gamma}$ and, when $b\ge\frac{(1+w)x^2}{x-1/2}$, $\Delta_cN_c(t_{\ell+1})$ is at most
  $3(\log2t_{\ell+1})^2\Delta_cN_c(t_\ell)+e^{\min(Z_\ell,R_\ell)}t_\ell^{x-\frac12+\frac{w'}8+\frac{w'-w}4+\delta_\ell}$. This is `lem:onestep`.
- `unroll_batches`: for a grid and $\ell_0\ge1$ there is $C$ such that, for all orders, schedules, $\mu$ and $c$ for which the
  first bound of `one_batch` holds almost surely at every rank $i\ge\ell_0$ with the pair of the rank $i$: for $\ell>\ell_0$ the
  three bounds (i), (ii), (iii) of `lem:unroll` hold, with the pair of the rank $\ell-1$ in $\Delta_c^{-2\beta}$ and $\gamma$ and the
  margin $\omega_i$ in $R_i$; and for every sequence $\delta$ for which the second bound holds at every rank $i\ge\ell_0$, the bound
  (iv) holds with this $\delta$. Differences with `lem:unroll`: the claims are assumed for one instance and one arm, and
  $\delta_\ell\to0$ is not assumed.
- `calm_batch`: for the two pairs and $g_0\in(0,1]$ there are $\eta_0>0$ and $C\ge1$, and for each $\eta\in(0,\eta_0]$ a rank $\ell_1$, such
  that for $\ell\ge\ell_1$, all orders, schedules with these pairs, $\mu$ whose positive gaps are at least $g_0$, and $c$, almost
  every run with $Z_\ell\le\eta L_\ell$ has: $b_\ell$ is optimal and $z_\ell\le\frac1{x^2}$; with $\varrho=C\sqrt\eta$,
  $\min((1-\varrho)xz_\ell,F(z_\ell)-\varrho)\le z_{\ell+1}\le F(z_\ell)+\varrho$; and
  $N_c(t_{\ell+1})\le\max(N_c(t_\ell),\frac{16x^3}{\Delta_c^2}L_{\ell+1})+1$. This is `lem:path`.
- `noisy_paths`: for a grid, $\ell_0\ge1$, $g_0\in(0,1]$, $\eta>0$ and a pair there is a summable $q$ such that, for all orders,
  schedules, $\mu$ whose positive gaps are at least $g_0$, and $c$ for which the first bound of `one_batch` holds at every
  rank $i\ge\ell_0$: at every $\ell\ge\ell_0$ whose pair is the given one,
  $P(Z_\ell>\eta L_\ell)+E[N_c(t_{\ell+1})\mathbf 1(Z_\ell>\eta L_\ell)]\le q_\ell$. Difference with `lem:noisy`: only the first claim of
  `lem:onestep` is assumed.

The hypotheses of each statement hold together: `Incognita.P015.<name>_satisfiable` in
`Incognita/P015/Witnesses.lean`. For the lemmas of the upper bound the witness is NAP with the constant pair
$(4,\frac12)$ on the grid of `confirmAlg`. `lem:unroll` and `lem:noisy` assume the conclusion of `lem:onestep` from the
rank $\ell_0$ on, which was not proved in Lean when the witnesses were written. Their witness is the schedule $\beta_\ell=t_{\ell+1}$, $\omega_\ell=\frac12$, for which
this conclusion holds at every rank: the term $\Delta_c^{-2\beta_\ell}t_\ell^{-\gamma}$ alone is larger than $t_{\ell+1}$.

## Proofs of the lower bounds

The proofs of `prop:threshold` and `thm:lower` compare two laws of the run, $P$ and $P'$, in which the arm $a$
has the means $r_n$, respectively $m_n$, at the round $n$. The paper bounds the log-likelihood ratio on both
sides by Chebyshev's inequality for a martingale stopped after $n$ pulls (Lemma `lem:llr`). The proofs only use the
upper side: if the pulls of $a$ cost at most $G$ on an event $E$, then $P(E)$ is small when $P'(E)$ is. So the Lean
proof takes Chernoff's inequality along the run, with a small parameter $s>0$, and needs no stopping. The
cost of a pull is then $\mathrm{kl}(r_n,m_n)+Cs(r_n-m_n)^2$, where $C$ depends on the family and on $\mathcal J$ only, and
$P(E)\le e^{-sz}+e^{G+z}P'(E)$ for every $z$ (`exists_measureReal_le_exp_add`).

For `thm:lower`(i), write $T=t_{\ell+3}$ and let $\Gamma$ be the cost of the path against $\xi$, as in the proof of
`lem:middle`. The paper keeps one slice $\zeta\log T\le\Gamma<(\zeta+\eta)\log T$ of large probability and builds one bad
instance from it. The Lean proof bounds the probability of every slice (`exists_slice_bound`). With
$\sigma=T^{-(\zeta+4\eta)/2}$, it is at most

$$v_\ell+2\,T^{-(\varepsilon+\beta\zeta-4\eta)}\Big(E_{\mu^{(\mu_\star-\sigma)}}[N_a(T)]+\sum_{c\ne a}E_{\mu^{(\mu_\star+\sigma)}}[N_c(T)]\Big),
\qquad v_\ell\to0,$$

for a consistent learner and every $\varepsilon>0$; the rank from which this holds does not depend on
$\varepsilon$. For a $\beta$-uniform learner every slice then has a probability that tends to 0, and finitely many slices
cover the event $V_\ell\le(1-\varepsilon)\log T$. Proposition `prop:key` follows from the same bound by the paper's choice
of a slice of large probability (`Incognita/P015/CheapPath.lean`): one of the $n$ slices has a probability of at least $p/n$,
and $v_\ell\le p/(2n)$ for $\ell$ large. The Lean proof takes $\eta_1=\eta/(8(1+\beta))$ and
$\sigma=T^{-(\zeta+4\eta_1)/2}$, where the paper has $\eta/(4+6\beta)$ and $T^{-(\zeta+6\eta_1)/2}$.

`lem:llr` and `lem:middle` are not used by the Lean proofs of the theorems. They have their own proofs.

* `lem:llr` (`Incognita/P015/LogLikelihood.lean`) follows the paper. (ii) was the first half of the proof of
  `measureReal_le_exp_add_exp_mul`, and is now a lemma on its own.
* `lem:middle` (`Incognita/P015/MiddleBatch.lean`) follows the paper, with the slices of `measureReal_cheap_le_sum` and, in
  Step 2, Chernoff's inequality (`exists_measureReal_le_exp_add`) in place of `lem:llr`. With
  $n=\lfloor1/(\beta\eta)\rfloor+1$ slices it takes $p_1=p/(2n)$.

`thm:lower`(ii), (iii) and the two corollaries follow the paper (`Incognita/P015/LowerLimsup.lean` and
`Incognita/P015/Corollaries.lean`), with two small differences. The strict inequality in (ii) takes $\rho=\xi$ close to
$\mu_a$ as in the paper, but uses the three-point identity
$\mathrm{kl}(\xi,\mu_\star)=\mathrm{kl}(\mu_a,\mu_\star)-\mathrm{kl}(\mu_a,\xi)-(\xi-\mu_a)(\theta(\mu_\star)-\theta(\xi))$ and the
continuity of $\theta$ instead of Lemma `lem:family`(iv). The minimum in (iii) is written as a sum of three squares.
For `cor:hy` the Bernoulli laws are the exponential family of $\mathrm{Ber}(1/2)$ (`meanBandit_bernoulliMeasure`).

## Proofs of the elementary lemmas

`thm:main`(i) and (iv), `lem:fixed-point` and `lem:recursion` follow the paper. Two proofs take a shorter way.

* `lem:family`(i), (iv). The paper integrates the second derivative of $\mathrm{kl}(\cdot,m')$. In Lean the
  lower bound of (i) is LMLExplore's `Measure.sq_div_le_expFamilyDiv`: $\mathrm{kl}(m,m')\ge(m-m')^2/(2B)$ when the laws with a
  mean between $m$ and $m'$ have variances of at most $B$. The upper bound of (i) is
  $\mathrm{kl}(m,m')\le|m-m'|\,|\theta(m)-\theta(m')|$ with $\theta$ Lipschitz on $\mathcal J$. Item (iv) uses the three-point identity
  $\mathrm{kl}(m,m')=\mathrm{kl}(m,q)+\mathrm{kl}(q,m')+(m-q)(\theta(q)-\theta(m'))$ at $m+h$, $m$, $m'$, with the paper's
  $\delta=\theta(m')-\theta(m)$.
* `lem:gaussmin`. The two successive minimisations are one identity, the cost as its minimum plus two squares, which also
  gives the uniqueness of the minimiser.

## Proofs of the lemmas of the upper bound

`lem:constants`, `lem:dispersion` and `lem:noise`(i)-(iii) follow the paper (`Incognita/P015/RankConstants.lean` and
`Incognita/P015/Noise.lean`). `lem:service` (`Incognita/P015/Service.lean`) differs in two points.

* The lower bound (Step 3). The paper follows the rounds up to a power of 2. In Lean the other arms have fewer than
  $t_{\ell+1}/2$ pulls in all at $t_{\ell+1}$, so the leader is pulled at some round of the second half of
  $[0,t_{\ell+1})$. The rule pulls the leader only when no other arm is below its target, so every target is reached there,
  and the targets are non-decreasing in $s$.
* The rank. In `exists_served` it depends on the pair used at $t_\ell$ only, and not on the pair used at $t_{\ell-1}$. The
  next lemmas apply it at the rank $\ell-1$, where the frozen statement would need the pair used at $t_{\ell-2}$.

`lem:spring` (`Incognita/P015/Springs.lean`) uses the three springs in a dual form: a move $v$ of an empirical mean, from the
count $N$ to $N'$, creates a dispersion of at least $pv-\frac{p^2}2(\frac1N-\frac1{N'})$ for every real $p$, also for an empty
batch.

`lem:poor` (`Incognita/P015/Poor.lean`) and `lem:alt` (`Incognita/P015/Alternatives.lean`) follow the paper. Two remarks for the
next lemmas.

* Step 5 of `lem:alt` starts from the inequality $N_c(t_{\ell-1})\Delta_c^2\le1$ and not from a capped plan: the capped plans are
  used only to prove it. Step 1 is the same computation, with the bound $I_{\ell-1}(1)\le Z_\ell\le\kappa Z_\ell$.
* `le_information_of_well_sampled` is also Step 2 of `lem:leader`: it asks for $\hat\mu_1-\hat\mu_c\le\Delta_c/2$, which holds
  when $c$ is the leader, and gives $Z_\ell\ge\frac1{16}(\log t_\ell)^{3/2}$ (the paper has $\frac14$ there), which
  `eventually_rank_alternatives` compares with $R_\ell$.

`lem:leader`, `lem:net` and `lem:onestep` (`Incognita/P015/Leader.lean`, `Incognita/P015/Nets.lean` and
`Incognita/P015/OneBatch.lean`) follow the paper. All their bounds are written with $L=\log t_\ell$ and $D=\log\Delta_c^{-2}$:
$\Delta_c^{-2\beta}e^mt_\ell^{-\gamma}=\exp(\beta D+m-\gamma L)$ and $\log\Delta_c=-\frac12D$. In `lem:net` the error $\delta_\ell$ is
the sum of the error of `lem:alt`, of $|R_\ell/L-\kappa x^2|$ and of $|\log(2t_{\ell+1})/L-x|$.

`lem:noise`(iv) (`Incognita/P015/Replay.lean` and `Incognita/P015/NoiseMoment.lean`) differs from the paper.

* First bound. The paper conditions on the batches one after the other. In Lean the squares are made linear first: with
  independent standard Gaussians $\xi_{c,j}$, $e^{\theta Z_\ell}$ is the mean over $\xi$ of
  $\exp(\sum_{c,j}\sqrt\theta\,\xi_{c,j}\sqrt{m_{c,j}}(\bar X_{c,j}-\mu_c))$. For fixed $\xi$ the exponent is a sum over the
  rounds, in which a pull of $c$ in batch $j$ has the parameter $\sqrt\theta\,\xi_{c,j}/\sqrt{m_{c,j}}$. It is predictable, since
  the counts $m_{c,j}$ are decided at $t_{j-1}$ (`exists_batchCount_eq`). So the mean over the run is at most
  $\exp(\sum\theta\xi_{c,j}^2/2)$, since the product of the weights of the rounds is a test supermartingale
  (LMLExplore's `ProbabilityTheory.isTestSupermartingale_prod_of_hasCondLaw`). The mean over $\xi$ gives $(1-\theta)^{-K\ell/2}$.
* Second bound. For every outcome $e^{\min(Z,r)}\le1+e\,r\,e^{\theta Z}$ with $\theta=r/(r+1)$ (`exp_min_le`). The first bound then
  replaces Fubini's theorem and Markov's inequality.

`lem:noise`(v), `lem:unroll` and `thm:upper`(i) (`Incognita/P015/NoiseCeiling.lean`, `Incognita/P015/Unroll.lean` and
`Incognita/P015/UpperBound.lean`) follow the paper. With $u_\ell=\log\log(16t_\ell)\ge1$, they use $\ell\le Bu_\ell$ and
$R_\ell+1\le B'\log(16t_\ell)$ for every rank $\ell\ge1$. The expectation in `lem:unroll`(iii) is a lemma on its own,
`exists_integral_unrolled_le`: a variable bounded by $\Pi_\ell(t_{\ell_0}+\sum_ie^{\min(Z_i,R_i)}c_i)$ with $0\le c_i\le D$ and
$D\ge1$ has a mean of at most $D\exp(Cu_\ell^2)$.

`thm:upper`(iii) (`Incognita/P015/UpperRegret.lean`) follows the paper, with an exponent $s'$ strictly between
$(x-\frac12+\frac\omega8)/x$ and the exponent of the theorem.

`lem:noisy` (`Incognita/P015/Noisy.lean`) differs from the paper in Step 2. Take $\varepsilon\in(0,1]$ with
$\varepsilon R_i\le\gamma\log t_i$ at every rank. For $m=\min(Z_i,R_i)$ and every $s$, on the noisy event $E$ either
$m-\gamma\log t_i\le s$, or $m-\gamma\log t_i\le m-\varepsilon s$. So
$e^{m-\gamma\log t_i}\mathbf 1_E\le e^s\mathbf 1_E+e^{-\varepsilon s}e^m$ (`indicator_exp_le`). With
$s=\frac\eta4\log t_\ell$, Step 1 bounds the mean of the first term and `lem:unroll`(iii) that of the second one. This replaces
Hölder's inequality.

`lem:path` (`Incognita/P015/Calm.lean` and `Incognita/P015/CalmBatch.lean`) follows the paper, with one difference: in Step 2 the
lower bound on the count comes from `lem:noise`(iii) (`evidence_le_mul_information_add`) and not from a direct computation with
square roots. All the steps after Step 3 are for one history (`calm_of_history`).

`thm:upper`(ii) and `thm:boundary`(i) (`Incognita/P015/UpperLimit.lean` and `Incognita/P015/BoundaryUniform.lean`) are two cases of
one lemma, `exists_phase_limit` (`Incognita/P015/PhaseLimit.lean`): the pairs $(\bar\beta_k,\bar\omega_k)$ are given, their maps $F$
converge uniformly on $[0,1/x^2]$ to that of a limit pair, and the phases are chosen long enough. The proof follows the paper, with
three differences of form.

* The phases are a function $\ell\mapsto\varphi(\ell)$ that increases one by one, and the phase $k\ge1$ starts after a given rank
  (`exists_phase`).
* Steps 4 and 5 of `thm:upper`(ii) are one pointwise bound (`tendsto_integral_div_of_noisy`): $N_c(t_\ell)$ is at most its value
  without noise plus the sum over the noisy ranks $j$ of $N_c(t_{j+1})+C\log t_\ell$, so the events $E_\ell$ and $E_{\ell,j}$ are not
  needed.
* The noisy ranks are summed phase by phase, and $\sum_k2^{-k}$ is made small by the choice of the first phase.

`thm:boundary`(ii) (`Incognita/P015/BoundarySuperpolynomial.lean`) is a third case of `exists_phase_limit`, with the pairs
$\bar\beta_k=2(k+1)x^2/(x-\frac12)$, $\bar\omega_k=1/(k+1)$ (the phases start at $k=0$ in Lean) and the limit pair
$(\infty,0)$. The regret is first bounded by $C_st_\ell^s$ for every $s>1-\frac1{2x}$, as in `thm:upper`(iii);
`exists_tendsto_exponent` then gives one sequence $\delta_\ell\to0$.

`cor:minimax` (`Incognita/P015/Minimax.lean`) takes $\omega=\varepsilon/3$ and $\beta=4x^2+3x/\varepsilon$.

## Proof of the price of optimality

`thm:price` (`Incognita/P015/Price.lean`) follows the paper. With $\theta=\frac{x-1}{x+\beta}$ and
$\eta_1=\frac12\min(\eta,\theta)$, it takes $\varepsilon=\theta-\eta_1$, and `prop:key` with $\eta_1$ and $p=\eta_1/2$. This replaces
the paper's reduction to $\eta<\theta$.

## Plan of the next pull requests

None: every frozen statement of the paper has a proof.

## Open problems

None.
