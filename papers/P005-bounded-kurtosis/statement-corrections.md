# Statement corrections of P005

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:deviation
- Problem: no frozen statement says the last sentence, "the events are measurable": `kinf_upper_deviation` and `kinf_lower_deviation` bound the measure of the events, which Lean defines for every set.
- Corrected statement: the events of (i) and (ii) are measurable (new statement; no frozen statement is replaced). It follows from the semicontinuity frozen for `lem:index` (i) (`kinf_empirical_usc`).
