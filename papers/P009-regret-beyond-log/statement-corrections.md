# Statement corrections of P009

Entries `SC<n>` (AGENTS.md §6.6 (a)): a frozen Lean statement that mistranslates the paper. Append-only.

## SC1 (2026-12-19, prove, claude-opus-5-5)
- Node: lem:2a-sums
- Frozen statement: Incognita.Statements.P009.sum_unimodal_le_integral
- Problem: the right-hand side `∫ t in Set.Ioi 0, φ t + 2 * h * ⨆ t : Set.Ioi (0 : ℝ), φ t` parses as `∫ t in Set.Ioi 0, (φ t + 2 * h * ⨆ s : Set.Ioi (0 : ℝ), φ s)`: Mathlib's integral notation extends as far right as possible, so the constant `2 h sup φ` falls under the integral. When `sup φ > 0` the integrand `φ + 2 h sup φ` is not integrable on `(0, ∞)` and its Bochner integral is `0`, so the frozen statement claims `h ∑_j φ(x_j) ≤ 0`, which is false. The paper's (c) reads `h ∑_j φ(x_j) ≤ ∫_0^∞ φ + 2 h sup φ`, the integral of `φ` plus the constant, and is correct.
- Evidence: Incognita.P009.sum_unimodal_le_integral_false (counterexample `φ = 1_{(0, 1]}`, `x* = 1`, `h = 1`, `x_j = j + 1`); the paper's statement, with the frozen statement's hypotheses, is proved in `Exploration/P009/UnimodalSums.lean` (`Incognita.P009.Exploration.sum_unimodal_le_integral_corrected`).
- Correction: the same statement with the integral in parentheses: `h * ∑' j, φ (x j) ≤ (∫ t in Set.Ioi 0, φ t) + 2 * h * ⨆ t : Set.Ioi (0 : ℝ), φ t` (relation `closeMatch`; hypotheses and the summability conjunct unchanged).
Resolved by Incognita.Statements.P009.sum_unimodal_le_integral_v2 (statements pull request).
