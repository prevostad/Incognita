# Statement corrections of P002

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: prop:threshold
- Problem: the paper writes `ω_d(q')` as a maximum over `q`, `G^d` as a minimum over `q'` and, in (c), `ω_TV(q')` as a maximum over the weights `α`. `reachGain`, `thresholdKL` and `threshold_tv` give a supremum, an infimum and a supremum: that they are attained is in no frozen statement.
- Corrected statement: with the hypotheses of `threshold_iff`, the maximum that defines `ω_d(q')` is attained for every `q'` of the simplex, and the minimum that defines `G^d` is attained; with those of `threshold_tv`, the maximum over `α` in (c) is attained for every `q'` of the simplex (new statements; no frozen statement is replaced). The first is the library lemma `exists_reachGain_eq`. The entry is resolved only when all of it is frozen.
Resolved by Incognita.Statements.P002.threshold_attained and Incognita.Statements.P002.threshold_tv_attained (statements pull request).

## SC2 (2026-12-24, formalize-statements, claude-opus-5-6)
- Node: lem:sub-reduction
- Problem: the paper defines `Φ_s` as a minimum over `Γ_a(μ⋆ - ε)`, and Step 1 of its proof shows that this minimum exists. `sub_reduction` writes an infimum: that it is attained is in no frozen statement.
- Corrected statement: in the setting of `sub_reduction`, for every `s ≥ 1`, some pair of `Γ_a(μ⋆ - ε)` attains the infimum that defines `Φ_s` (new statement; no frozen statement is replaced).
Resolved by Incognita.Statements.P002.sub_reduction_attained (statements pull request).
