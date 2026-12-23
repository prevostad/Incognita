# Statement corrections of P011

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: lem:limits
- Problem: the paper says in (ii) that `k₁` depends only on the thinned grid and on the windows. `limits` and `limits_full` choose `k₁` before `ν`, `c` and `γ`, but after the learner `π`: that it does not depend on `π` is in no frozen statement.
- Corrected statement: the same statement with `k₁` chosen before the learner (new statement; no frozen statement is replaced), for both variants. The least `k₁` that satisfies the two conditions on the windows does.
