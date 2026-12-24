# Statement corrections of P005

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:deviation
- Problem: no frozen statement says the last sentence, "the events are measurable": `kinf_upper_deviation` and `kinf_lower_deviation` bound the measure of the events, which Lean defines for every set.
- Corrected statement: for **measurable** `X n` (`∀ n, Measurable (X n)`, as random variables are in the paper), the two events of (i), for every `x` of the paper's range and, for the second, every `n ≥ 1`, and the event of (ii) are measurable sets (new statement; no frozen statement is replaced). The hypothesis `HasLaw` of the two frozen statements gives only a.e.-measurability, under which the claim is false. It follows from the measurability frozen for `lem:index` (i) (`kinf_empirical_usc`, second part) and a countable union. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P005.deviation_measurableSet (statements pull request).
