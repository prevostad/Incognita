# Statement corrections of P001

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:main
- Problem: no frozen statement says the second half of (ii): for every `ε > 0` the policy Screen-Core (`def:sc`), with parameters depending on `ε`, has `sup_(ν ∈ C^K) R_T(SC, ν) ≤ (σ̄ V_K + ε) √T` for `T` large enough. `upper_bound` is only its consequence for the minimax regret `R⋆`. The other claims of the theorem are frozen (`tendsto_minimaxRegret`, `lower_bound`, `upper_bound`).
- Corrected statement: that claim, for a class with (R1) alone, as the paper states it (new statement; no frozen statement is replaced). The blueprint gives the route: Step 7 of the proof of `thm:u-upper` applied to `screenCore_upper`, which is proved.
Resolved by Incognita.Statements.P001.upper_bound_screenCore (statements pull request).

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:u-transfer
- Problem: no frozen statement says (ii), the uniform convergence of the regret of the discretization `π_T[m_0, σ]` (`def:u-disc`) to the risk of `π`; `transfer_continuous` is (i) only. The library lemma `transfer_discretization` is weaker than the paper: it assumes fourth moments at most `C_4 σ^4` and local variances in `[v_min, v_max]` with `v_min > 0`, where the paper assumes third moments at most `C_3 σ^3` and a compact subset of `ℝ^K × [0, ∞)^K` (variances may be `0`).
- Corrected statement: (ii) with the paper's hypotheses (new statement; no frozen statement is replaced). It needs the discretization of `def:u-disc` as a learner (blueprint, Open problems).
Resolved by Incognita.Statements.P001.transfer_uniform (statements pull request).

## SC3 (2026-12-23, owner, claude-opus-5-6)
- Node: prop:four
- Problem: no frozen statement says the limit in (b), `V_K = lim_(M → ∞) V^♭([-M, M]^K)`. `four_batched` gives `V_K = sup_(M > 0) V^♭([-M, M]^K)`.
- Corrected statement: the limit, for `M → ∞` in `ℝ` (new statement; no frozen statement is replaced). The function is monotone in `M`.
Resolved by Incognita.Statements.P001.four_batched_tendsto (statements pull request).
