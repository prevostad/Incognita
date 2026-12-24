# Statement corrections of P007

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:constant
- Problem: items (i) and (ii) have no frozen statement.
- Corrected statement: for every instance and every `T ≥ 1`: (i) `E[N_b(T)] = T` and `R_T = Δ_b T` for `Cons^b`; (ii) `E[N_a(T)] = T/K` for every arm `a` and `R_T = (T/K) Σ_a Δ_a` for the uniform learner (new statements; no frozen statement is replaced). Library lemmas: `integral_pullCount_const_self`, `integral_regret_const`, `integral_pullCount_uniform_eq`, `integral_regret_uniform`. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P007.const_pullCount_regret and Incognita.Statements.P007.uniform_pullCount_regret (statements pull request).

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:constant
- Problem: of the consequences on `Cons^b`, `not_isConsistent_const`, `not_isUniformlyFastConvergent_const` and `not_isUniformlySuperFastConvergent_const` say three (`γ`-consistency for `γ = 0` only). The others have no frozen statement.
- Corrected statement: on every class that contains an instance in which `b` is suboptimal, `Cons^b` is not `γ`-consistent for any `γ ∈ [0, 1)` and not smarter than the uniform learner; for every `b`, the class `ℬ^α` of all the Bernoulli instances (the paper's "for example") contains such an instance (new statements; no frozen statement is replaced). Library lemmas: `not_isAlphaConsistent_const`, `not_isSmarterThanUniform_const`, and `gap_bernoulliBandit_ite` for the example. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P007.not_isAlphaConsistent_const, Incognita.Statements.P007.not_isSmarterThanUniform_const and Incognita.Statements.P007.bernoulli_exists_suboptimal (statements pull request).

## SC3 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:constant
- Problem: the consequences on the uniform learner have no frozen statement.
- Corrected statement: the uniform learner is smarter than the uniform learner on every class, and not `γ`-consistent for any `γ ∈ [0, 1)` on a class that contains an instance with a suboptimal arm (new statements; no frozen statement is replaced). Library lemmas: `isSmarterThanUniform_uniform`, `not_isAlphaConsistent_uniform`. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P007.isSmarterThanUniform_uniform and Incognita.Statements.P007.not_isAlphaConsistent_uniform (statements pull request).

## SC4 (2026-12-23, owner, claude-opus-5-6)
- Node: prop:ucb-tails
- Problem: `ucb_tail_pullCount` gives the display, hence the counts of the last sentence with the constants `10` and `1` (by unfolding `def:tails`). No frozen statement says the rest of it: `f`-upper tailed pseudo-regret for `f(n) = (log n)^2` with the constants `10(K - 1)` and `K - 1`.
- Corrected statement: the pseudo-regret part, with the two constants written in the statement (new statement; no frozen statement is replaced). `HasUpperTailedRegret` (hence the library lemma `ucb_hasUpperTailedRegret`) only says that some constants exist. The form to follow is that of `upperTailedRegret_of_pullCount`, applied to `ucb_tail_pullCount`.
Resolved by Incognita.Statements.P007.ucb_tail_regret (statements pull request).
