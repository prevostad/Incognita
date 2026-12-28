# Errata of P002-transfer-drift-between-laws

## E1 (2026-12-04, formalize-statements, claude-opus-5-5)
- Node: lem:lsc
- Problem: item (b) is false as printed when the compact metric space $\mathcal Z$ is empty: then $g(\vartheta)=\inf_{z\in\emptyset}h(\vartheta,z)=+\infty$ for every $\vartheta$, and no $z$ attains it. The hypothesis "$\mathcal Z$ nonempty" is missing. No use in the paper is affected: every application is to a nonempty set ($\Pairs_a(\mu)$, $\{q\in\Simp:\mean(q)\ge\ell\}$ with $\ell\le\xmax$, the index set when it is nonempty).
- Evidence: Incognita.P002.lsc_inf_empty_fails (counterexample $\mathcal X=\mathrm{Unit}$, $\mathcal Z=\emptyset$, $h=0$); the frozen statement Incognita.Statements.P002.lsc_inf already carries the hypothesis `[Nonempty Z]`.
Revised in the version of 2026-12-07: lem:lsc (b) now assumes the compact metric space $\mathcal Z$ nonempty, and its proof says where nonemptiness is used; the three applications of (b) (proofs of thm:main (i), lem:sub-kl, lem:sub-constant) now say that their $\mathcal Z$ ($\mathcal P_S$ or $\mathcal P_S^2$) is nonempty. No other statement changed.
Resolved by the version of 2026-12-07: no frozen statement changes (the frozen statement `Incognita.Statements.P002.lsc_inf` already assumes `[Nonempty Z]`, the hypothesis "$\mathcal Z$ nonempty" of version 3, and matches `lem:lsc` (b) of version 3 with no other difference).

## E2 (2026-12-27, garden, claude-opus-5-6)
- Node: tab:simulation
- Problem: one count in the interpretation of the table (Section `sec:experiments`) is wrong by one: for KL-UCB-$\TV$-Transfer with $c=25$, "in $23$ of the $40$ runs, only once, at the initial round". The saved runs of the paper have $24$ such runs. No theorem, no other number and no conclusion is affected. Fix: write $24$.
- Evidence: `notebook/calculs/sim.txt`: of the $40$ lines `tv 25.0`, $24$ have $N_2(T)=1$; the other $16$ are the seeds $5,8,11,16,18,20,22,25,26,28,29,32,35,36,39,40$. The mean $3.20$, the standard error $0.71$ and the range $1$ to $24$ of the table are those of these $40$ lines. A simulator written from the text of the paper, with other seeds, gives $N_2(T)=1$ in $65\%$ of $200$ runs.
