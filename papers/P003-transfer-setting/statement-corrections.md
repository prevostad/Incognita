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

## SC3 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:learner-exclusion
- Problem: same source spaces as in SC2: `learner_exclusion` excludes a function `f` and a learner that are right on every **real** stack, where the paper excludes those that are right on every stack with values in `[0, 1]`.
- Corrected statement: both exclusions with `∀ ω` restricted to the stacks with values in `[0, 1]` (new statement; no frozen statement is replaced).
