# Statement corrections of P007

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:constant
- Problem: the frozen statements (`not_isConsistent_const`, `not_isUniformlyFastConvergent_const`, `not_isUniformlySuperFastConvergent_const`) say three of the consequences on `Cons^b` only. Without a frozen statement: item (i) (`E[N_b(T)] = T` and `R_T = Δ_b T`); item (ii) (`E[N_a(T)] = T/K` and `R_T = (T/K) Σ_a Δ_a` for the uniform learner); `Cons^b` is not `γ`-consistent for any `γ ∈ [0, 1)` (only `γ = 0` is frozen) and not smarter than the uniform learner; the uniform learner is smarter than the uniform learner on every class, and not `γ`-consistent on a class that contains an instance with a suboptimal arm.
- Corrected statement: these claims as the paper states them (new statements; no frozen statement is replaced). Most are proved as library lemmas in `Incognita/P007/KnownCases.lean` (`integral_regret_const`, `not_isAlphaConsistent_const`, `integral_pullCount_uniform_eq`, `integral_regret_uniform`, `isSmarterThanUniform_uniform`, `not_isAlphaConsistent_uniform`) and `not_isSmarterThanUniform_const`.

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: prop:ucb-tails
- Problem: `ucb_tail_pullCount` is the display only. No frozen statement says the last sentence: `UCB` has `f`-upper tailed counts on the instances with laws on `[0, 1]` for `f(n) = (log n)^2` with the constants `10` and `1`, and `f`-upper tailed pseudo-regret with the constants `10(K - 1)` and `K - 1`.
- Corrected statement: that sentence, with the paper's constants (new statement; no frozen statement is replaced). Library lemmas `ucb_hasUpperTailedPullCount` and `ucb_hasUpperTailedRegret` in `Incognita/P007/KnownCases.lean`: check their constants against the paper.
