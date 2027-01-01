# APP20: regret balancing

| | |
|---|---|
| Work | Y. Abbasi-Yadkori, A. Pacchiano, M. Phan, *Regret Balancing for Bandit and RL Model Selection*, arXiv preprint, 2020 |
| Identifiers | arXiv 2006.05491 (v1, 9 Jun 2020) |
| Read | arXiv v1 PDF, pages 1 to 6: abstract, §1, §2.1 with Theorem 2.1 and its proof. Not read: §2.2 and after |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** $M$ base learners, i.i.d. contexts, $\mu_*$ the expected reward of the optimal action. A bound $U(\delta,S)$ on the realized regret
  of the *optimal* base learner is known, with probability at least $1-\delta$ at all times; it is at least of order $\sqrt t$.
- **Strategy (§2.1).** The optimistic value $b_t=\max_i\{R_{i,t}/N_{i,t}+U(\delta,S_{i,t})/N_{i,t}\}$ "estimates the value of the best action".
  The *empirical regret* of base $i$ is $N_{i,t}b_t-R_{i,t}$, and the base with the smallest one is played.
- **Theorem 2.1.** "If $\mu_{*,t}=\mu_*$ for a constant $\mu_*$ regardless of time $t$, and if with probability at least $1-\delta$,
  $G_{i_*,t}\le U(\delta,S_{i_*,t})$ for any $t$, then $\mathrm{Regret}_T\le M\max_iU(\delta,S_{i,T})$ with probability at least $1-\delta$."

## Where Incognita uses it

- P021: related work and attribution of the technique of `thm:value` (rewards of a base learner compared with an estimate of the best value). No proof uses it.
