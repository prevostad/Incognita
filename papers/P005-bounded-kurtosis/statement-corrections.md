# Statement corrections of P005

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:deviation
- Problem: no frozen statement says the last sentence, "the events are measurable": `kinf_upper_deviation` and `kinf_lower_deviation` bound the measure of the events, which Lean defines for every set.
- Corrected statement: for **measurable** `X n` (`∀ n, Measurable (X n)`, as random variables are in the paper), the two events of (i), for every `x` of the paper's range and, for the second, every `n ≥ 1`, and the event of (ii) are measurable sets (new statement; no frozen statement is replaced). The hypothesis `HasLaw` of the two frozen statements gives only a.e.-measurability, under which the claim is false. It follows from the measurability frozen for `lem:index` (i) (`kinf_empirical_usc`, second part) and a countable union. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P005.deviation_measurableSet (statements pull request).

## SC2 (2026-12-30, garden, claude-opus-5-6)
- Node: cor:exact
- Problem: no frozen statement says the paragraph "Why $\kappa$ must be known" of Section `sec:upper` (added by version 2, and cited as a result in the related work): "An algorithm that is consistent whatever the bound on the kurtosis has no logarithmic regret. Indeed, let an algorithm be consistent over $\mathcal H_{\kappa'}^\alpha$ for every $\kappa'>1$, and let $\nu\in\Hk^\alpha$ have a suboptimal arm. For $\kappa'\ge\kappa$ we have $\Hk\subset\mathcal H_{\kappa'}$, and Corollary~\ref{cor:exact}(i) and (iii), with $\kappa'$ in place of $\kappa$, give $\liminf_{T\to\infty}\Reg_T/\log T\ge\kappa'\sum_a\gap_a$. Since $\kappa'$ is arbitrarily large, $\Reg_T/\log T\to\infty$." The frozen statements of `cor:exact` are about one value of $\kappa$. The claim is outside every labelled result, but it is a mathematical claim with an exact constant (owner, 2026-12-30, on the paragraph "Known horizon" of P017).
- Corrected statement: let $\kappa>1$, let $\nu\in\mathcal H_\kappa^\alpha$ have a suboptimal arm, and let an algorithm be consistent over $\mathcal H_{\kappa'}^\alpha$ for every $\kappa'>1$. Then for every $\kappa'\ge\kappa$, $\kappa'\bigl(\sum_a\Delta_a\bigr)\log T\le\mathbb E[R_T]$ for all large $T$, and $\mathbb E[R_T]/\log T\to\infty$ (new statement; no frozen statement is replaced). Both parts are proved in the library, from `cstar_lower_bound` and `cstar_term_ge`: `Incognita.StochasticBandits.Relations.eventually_mul_sum_gap_mul_log_le_regret` and `Incognita.StochasticBandits.Relations.tendsto_regret_div_log_atTop_of_forall_isConsistent` (`Incognita/StochasticBandits/RelationsKurtosis.lean`), from which the proof of the frozen statement follows.
Resolved by Incognita.Statements.P005.unknown_kurtosis_regret (statements pull request).
