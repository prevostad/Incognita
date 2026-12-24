# Statement corrections of P010

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:termB
- Problem: `cap_term` gives `E'[E_cap] ≤ 0.65`. The sharper bound of the display, `E'[E_cap] ≤ Σ_(t ≥ 2) t^(-2)`, is in no frozen statement.
- Corrected statement: the bound by `Σ_(t ≥ 2) t^(-2)`, and `Σ_(t ≥ 2) t^(-2) ≤ 0.65` (new statement; no frozen statement is replaced).
Resolved by Incognita.Statements.P010.cap_term_sum (statements pull request).
