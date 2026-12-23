# Statement corrections of P003

Entries `SC<n>` (AGENTS.md §6.6 (a)): a frozen Lean statement that mistranslates the paper. Append-only.

## SC1 (2026-11-19, owner, claude-opus-5-5)
- Node: prop:exclusion
- Frozen statement: Incognita.Statements.P003.followSource_not_isConsistent
- Problem: the second conjunct lets the source sizes `n` be `0`. With `n = 0` the learner `π^tr` has no source data and pulls arm `1` at every round, so the conjunct only says that a constant learner fails, not what the paper claims: that `π^tr` already fails when it does receive source data, with deterministic sizes (the paper's proof uses sizes `1` and Bernoulli laws). The current proof uses exactly this degenerate case (found by the audit of the library on Tau Ceti's rubrics, rubric `correctness`, 2026-11-19).
- Correction: the same statement with, in the second conjunct, the sizes required to be positive: `∃ n : α → ℕ, (∀ k, 1 ≤ n k) ∧ …` (relation `closeMatch`; the first conjunct is unchanged).
Resolved by Incognita.Statements.P003.followSource_not_isConsistent_v2 (statements pull request).

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:lookahead
- Problem: the paper's source space has stacks with values in `[0, 1]` (`def:source-space`); `lookahead_not_isSizeRule` says that the look-ahead map is not a size rule on the space of **real** stacks. A negative result on the larger space does not say the paper's.
- Corrected statement: the map is not a size rule for stacks with values in `[0, 1]`: no size rule equals it at every point of the paper's space (new statement; no frozen statement is replaced). Truncating the stacks to `[0, 1]` reduces it to the frozen statement.

## SC3 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:learner-exclusion
- Problem: same difference: `learner_exclusion` excludes a function `f` and a learner that are right on every **real** stack, where the paper excludes those that are right on every stack with values in `[0, 1]`.
- Corrected statement: both exclusions with `∀ ω` restricted to the stacks with values in `[0, 1]` (new statement; no frozen statement is replaced).
