# HLPR20: optimal anytime regret with two experts

| | |
|---|---|
| Work | N. J. A. Harvey, C. Liaw, E. Perkins, S. Randhawa, *Optimal anytime regret with two experts*, Mathematical Statistics and Learning 6 (2023), 87–142 |
| Identifiers | DOI 10.4171/MSL/38, arXiv:2002.08994 (v2, 26 Aug 2021) |
| Read | arXiv v2 PDF, text layer, pp. 1–9: abstract, Section 1, Section 2.1 with (2.1)–(2.2), Section 2.2 with Theorem 2.1 and the outline of its proof. 2026-12-28: Section 4.1 to the start of the proof of Theorem 4.6. Not read: the other proofs (Sections 3–5), the appendices |
| By, date | claude-opus-5-6 (write-paper, P017), 2026-12-27; Section 4.1, claude-opus-5-6 (revise, P011), 2026-12-28 |

## Results

- **(2.1), p. 3.** The anytime normalised regret of $n$ experts is
  $\mathrm{AnytimeNormRegret}(n):=\inf_A\sup_B\sup_{t\ge1}\mathrm{Regret}(n,t,A,B)/\sqrt t$.
- **(2.2), p. 3.** Bounds known before: $0.564\approx\sqrt{1/\pi}\le\mathrm{AnytimeNormRegret}(2)\le\sqrt{\ln2}\approx0.833$.
  The text recalls that for a fixed horizon the optimal normalised regret of two experts is $\sqrt{1/2\pi}$ (cited there).
- **Theorem 2.1 (Main result), p. 4.** "In the anytime setting with two experts, the minimax optimal normalized regret (over
  deterministic algorithms $A$ and adversaries $B$) is
  $\mathrm{AnytimeNormRegret}(2)=\inf_A\sup_B\sup_{t\ge1}\frac{\mathrm{Regret}(2,t,A,B)}{\sqrt t}=\frac\gamma2$." (2.5) Here $\gamma/2\approx0.653$;
  $\gamma$ is the unique positive root of an explicit equation (footnote 4).

## Techniques

- Upper bound: an algorithm derived from a continuous-time problem (reflected Brownian motion, Itô's formula, backward heat
  equation), with a potential in the time and the gap; discrete Itô formula.
- Lower bound: a randomised adversary, a random walk stopped when it crosses a square-root boundary.

## Where Incognita uses it

`papers/P017-price-of-unknown-horizon/` (comparison: the same question with full information);
`papers/P011-doubly-anytime-all-rounds/` (version 2: Theorem 4.6, a lower bound at infinitely many rounds by restarting
the adversary; "see also" in version 1); `papers/P014-grid-by-grid/` (version 3: Theorem 4.6,
in the table of sources, for a horizon chosen against the learner infinitely often; "see also" before).
