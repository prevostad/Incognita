# Statement corrections of P003

Entries `SC<n>` (AGENTS.md §6.6 (a)): a frozen Lean statement that mistranslates the paper. Append-only.

## SC1 (2026-11-19, owner, claude-opus-5-5)
- Node: prop:exclusion
- Frozen statement: Incognita.Statements.P003.followSource_not_isConsistent
- Problem: the second conjunct lets the source sizes `n` be `0`. With `n = 0` the learner `π^tr` has no source data and pulls arm `1` at every round, so the conjunct only says that a constant learner fails, not what the paper claims: that `π^tr` already fails when it does receive source data, with deterministic sizes (the paper's proof uses sizes `1` and Bernoulli laws). The current proof uses exactly this degenerate case (found by the audit of the library on Tau Ceti's rubrics, rubric `correctness`, 2026-11-19).
- Correction: the same statement with, in the second conjunct, the sizes required to be positive: `∃ n : α → ℕ, (∀ k, 1 ≤ n k) ∧ …` (relation `closeMatch`; the first conjunct is unchanged).
Resolved by Incognita.Statements.P003.followSource_not_isConsistent_v2 (statements pull request).

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:lookahead, thm:main, prop:stopped-games
- Problem: the paper's source space has stacks with values in `[0, 1]` (`def:source-space`), the Lean one real stacks (modelling decision 4). `lookahead_not_isSizeRule` and `lookahead_divergence` (for `thm:main` (b)) say that the look-ahead map is not a size rule on the **real** stacks, and `two_arms_sizeRule_eq_stoppedCounts` (for `prop:stopped-games` (b)) starts from a size rule on the real stacks. That a size rule of the paper, defined on the stacks with values in `[0, 1]`, extends to a size rule on the real stacks is in no frozen statement.
- Corrected statement: a map `N` on the points whose stacks have values in `[0, 1]` that satisfies the condition of `def:size-rule` there is the restriction of a size rule on the real stacks (truncate the stacks to `[0, 1]`); hence the look-ahead map does not satisfy that condition on the points whose stacks have values in `[0, 1]` (new statements; no frozen statement is replaced). The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P003.isUnitSizeRule_iff_exists_isSizeRule, Incognita.Statements.P003.lookahead_not_isUnitSizeRule and Incognita.Statements.P003.two_arms_unitSizeRule_eq_stoppedCounts (statements pull request).

## SC3 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:learner-exclusion
- Problem: same source spaces as in SC2: `learner_exclusion` excludes a function `f` and a learner that are right on every **real** stack, where the paper excludes those that are right on every stack with values in `[0, 1]`.
- Corrected statement: both exclusions with `∀ ω` restricted to the stacks with values in `[0, 1]` (new statement; no frozen statement is replaced).
Resolved by Incognita.Statements.P003.learner_exclusion_unit (statements pull request).

## SC4 (2026-12-24, formalize-statements, claude-opus-5-6)
- Node: prop:stopped-games
- Problem: same source spaces as in SC2, for the stopping times of items (a) and (c). The paper's stopping time is a map `τ : Ω' → {0, …, T'}` on the stacks with values in `[0, 1]` (`def:stopped-game`). `stoppedCounts_isSizeRule` (for (a), "The stopped counts of a prior game over T' rounds form a size rule") and `cyclicSize_not_stoppedCounts` (for (c), "There is no prior game, over any number T' of rounds, with a stopping time whose stopped counts have […] the same law […] as N^cyc") speak only of the stopping times defined on the **real** stacks. That a stopping time defined on the stacks with values in `[0, 1]` gives a size rule there, and cannot give the law of the cyclic map, is in no frozen statement.
- Corrected statement: (a) and (c) with the size maps, the stopping times and the laws on the stacks with values in `[0, 1]` (new statements; no frozen statement is replaced).
Resolved by Incognita.Statements.P003.unitStoppedCounts_isUnitSizeRule and Incognita.Statements.P003.cyclicSize_not_unitStoppedCounts (statements pull request).
