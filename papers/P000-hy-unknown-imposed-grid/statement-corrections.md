# Statement corrections of P000

Entries `SC<n>` (AGENTS.md §6.6 (a)): what the frozen statements do not yet say of the paper, a mistranslation or
a claim without a frozen statement. Append-only.

## SC1 (2026-12-23, owner, claude-opus-5-6)
- Node: prop:fixedC
- Problem: the paper gives the remainder explicitly, `R¹(ε) = t_(ℓ₅(ε)-1) + K + C_π(ε) + C_ε/ρ_ε² + C₄(ε) < ∞`. `fixed_accuracy_upper` only says that some `R`, independent of `L`, exists (modelling decision 15 of the blueprint).
- Corrected statement: the bound with this `R¹(ε)`, each constant as the paper defines it, and `C₄(ε) < ∞`; for the choices the paper leaves open (the tilt, the ranks), the bound holds for every choice with the property the paper states (new statement; no frozen statement is replaced). The frozen statements `decomposition_xone`, `control_xone`, `sum_batch_pi_le` and `consistency_test_sum_xone` are the main ingredients of the paper's proof, with `stacks_realization` and `stacks_hy_run` to pass from the stacks to the run; the current Lean proof uses other constants.
Resolved by Incognita.Statements.P000.fixed_accuracy_explicit (statements pull request).

## SC2 (2026-12-23, owner, claude-opus-5-6)
- Node: thm:lower
- Problem: no frozen statement says the end of (i): the bound `liminf E[N_a(t_ℓ)] / log t_ℓ ≥ 1 / K_inf(ν_a, m⋆)` "holds on every grid, convergent or not". The frozen statements of (i) assume a convergent grid.
- Corrected statement: that claim, for every grid (new statement; no frozen statement is replaced). It follows from `one_batch_ahead` and `log t_(ℓ+1) ≥ log t_ℓ`.
Resolved by Incognita.Statements.P000.lower_liminf_every_grid (statements pull request).
