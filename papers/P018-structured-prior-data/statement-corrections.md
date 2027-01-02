# Statement corrections of P018

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2027-01-02, garden, claude-opus-5-6)
- Node: thm:main
- Problem: no frozen statement says the paragraph "In expectation" after the theorem: "For a \regular{} $\theta$, statement (iii) implies, for every consistent learner, $\liminf_{T\to\infty}\big(\E_\theta[\Reg_T]/\log T-\E_\theta[\V_\theta(\cT)]\big)\ge0$, because $\V_\theta$ is bounded, and \PTC{} attains equality." `lower_source` is in probability, `exact_upper` is in $L^1$ for one learner, and `source_budget` is about the value at the mean size, which the paper says is weaker. The claim is outside every labelled result, but it is a mathematical claim on what the learners pay, with an exact constant (owner, 2026-12-30, on the paragraph "Known horizon" of P017).
- Corrected statement: for $\theta$ regular and every size rule, every consistent learner satisfies $\liminf_T(\mathbb E_\theta[R_T]/\log T-\mathbb E_\theta[V_\theta(c_T)])\ge0$, and for `Plan-Test-Commit` with a slow schedule this difference tends to $0$ (new statement; no frozen statement is replaced). Both parts are proved in the library: `Incognita.TransferBandits.Relations.zero_le_liminf_integral_regret_sub_value` and `Incognita.TransferBandits.Relations.tendsto_integral_regret_sub_value` (`Incognita/TransferBandits/RelationsP018.lean`).
Resolved by Incognita.Statements.P018.expected_regret (statements pull request).

## SC2 (2027-01-02, garden, claude-opus-5-6)
- Node: thm:almost
- Problem: no frozen statement says the sentence that follows the theorem: "In particular, if $\Tho$ is countable, one learner attains $\V_\theta$ at every $\theta\in\Tho$: give a positive mass to each point." `value_almost` is for almost every $\theta$, for a given measure. The claim is outside every labelled result, but it is a mathematical claim on what a learner attains (owner, 2026-12-30, on the paragraph "Known horizon" of P017).
- Corrected statement: if $\Theta_1$ is countable, there are tolerances $g_T\to0$, which depend only on the model and the schedule, such that `Plan-Test-Commit` with these tolerances is consistent for every size rule and $\mathbb E_\theta[(R_T/\log T-V_\theta(c_T))_+]\to0$ for every $\theta\in\Theta_1$ and every size rule (new statement; no frozen statement is replaced). It is proved in the library: `Incognita.TransferBandits.Relations.exists_tolerance_forall_value` (`Incognita/TransferBandits/RelationsP018.lean`).
Resolved by Incognita.Statements.P018.value_countable (statements pull request).

## SC3 (2027-01-02, garden, claude-opus-5-6)
- Node: lem:goods
- Problem: no frozen statement says the sentence of the open question `oq:arms`: "A pair never costs more than $\frac43$, in any dimension", which is Step 4 of the proof of the lemma (`eq:two-stages`). `goods_values` gives $\Gamma_2=\frac43$ and bounds on $\Gamma_d$, a supremum over any number of points. The claim is outside every labelled result, but it is a mathematical claim with an exact constant (owner, 2026-12-30, on the paragraph "Known horizon" of P017).
- Corrected statement: for every $d\ge1$ and all $p_1,p_2\in[0,\infty)^d$ with $|p_1|_1\le|p_2|_1$, $\Gamma(p_1,p_2)\le\frac43$: there are $z_1\le z_2$ with $z_i\in P_i$ and $|z_i|_1\le\frac43|p_i|_1$ (new statement; no frozen statement is replaced). It is proved in the library, for any two points of a family and with equalities: `Incognita.P018.exists_pair_purchase` (`Incognita/P018/Goods.lean`).
Resolved by Incognita.Statements.P018.pair_price (statements pull request).
