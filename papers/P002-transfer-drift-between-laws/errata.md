# Errata of P002-transfer-drift-between-laws

## E1 (2026-12-04, formalize-statements, claude-opus-5-5)
- Node: lem:lsc
- Problem: item (b) is false as printed when the compact metric space $\mathcal Z$ is empty: then $g(\vartheta)=\inf_{z\in\emptyset}h(\vartheta,z)=+\infty$ for every $\vartheta$, and no $z$ attains it. The hypothesis "$\mathcal Z$ nonempty" is missing. No use in the paper is affected: every application is to a nonempty set ($\Pairs_a(\mu)$, $\{q\in\Simp:\mean(q)\ge\ell\}$ with $\ell\le\xmax$, the index set when it is nonempty).
- Evidence: Incognita.P002.lsc_inf_empty_fails (counterexample $\mathcal X=\mathrm{Unit}$, $\mathcal Z=\emptyset$, $h=0$); the frozen statement Incognita.Statements.P002.lsc_inf already carries the hypothesis `[Nonempty Z]`.
Revised in the version of 2026-12-07: lem:lsc (b) now assumes the compact metric space $\mathcal Z$ nonempty, and its proof says where nonemptiness is used; the three applications of (b) (proofs of thm:main (i), lem:sub-kl, lem:sub-constant) now say that their $\mathcal Z$ ($\mathcal P_S$ or $\mathcal P_S^2$) is nonempty. No other statement changed.
Resolved by the version of 2026-12-07: no frozen statement changes (the frozen statement `Incognita.Statements.P002.lsc_inf` already assumes `[Nonempty Z]`, the hypothesis "$\mathcal Z$ nonempty" of version 3, and matches `lem:lsc` (b) of version 3 with no other difference).
