# EMM06: Action elimination and stopping conditions

| | |
|---|---|
| Work | E. Even-Dar, S. Mannor, Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, Journal of Machine Learning Research 7(39), 1079–1105, 2006 |
| Identifiers | https://www.jmlr.org/papers/v7/evendar06a.html |
| Read | JMLR PDF, text layer: abstract, §1, §2.1, §2.3, §3 to the end of §3.1 (Algorithms 1–3, Theorems 6–8 with their proofs, Remark 9). Not read: §3.2 (Median Elimination) beyond its first lines, §4, §5 |
| By, date | Claude Opus 5.6 (revise, P001), 2026-12-28 |

## Results

$n$ arms with rewards in $\{0,1\}$ (or bounded), $\Delta_i=p_1-p_i$; the goal is to output an $\varepsilon$-optimal arm with probability at
least $1-\delta$.

- **Algorithm 3 (Successive Elimination with unknown biases, §3.1).** All the arms of the current set $S$ are sampled once per round $t$; arm $a$
  is removed when $\hat p^t_{\max}-\hat p^t_a\ge2\alpha_t$, with $\alpha_t=\sqrt{\ln(cnt^2/\delta)/t}$, $c$ a constant, until one arm remains.
- **Theorem 8 (summary).** If $\Delta_i>0$ for $i\ge2$, Algorithm 3 is a $(0,\delta)$-PAC algorithm, and with probability at least $1-\delta$ its
  number of samples is $O\big(\sum_{i=2}^n\ln(n/(\delta\Delta_i))/\Delta_i^2\big)$.

No regret bound: §1 says that the paper develops PAC bounds "rather than looking at the expected regret".

## Techniques

Confidence radius valid at all rounds by a union bound over $t$ and the arms. A footnote on the first page says that partial results appeared as
extended abstracts in COLT 2002 and ICML 2003 (not read).

## Where Incognita uses it

`papers/P001-minimax-constant/` (version 8), sources of the techniques: the origin of the elimination rule of Stage 1 of Screen-Core (`def:sc`),
as [PR13, Section 2] says.
