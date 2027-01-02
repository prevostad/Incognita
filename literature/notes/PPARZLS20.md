# PPARZLS20: model selection in contextual stochastic bandits

| | |
|---|---|
| Work | A. Pacchiano, M. Phan, Y. Abbasi-Yadkori, A. Rao, J. Zimmert, T. Lattimore, Cs. Szepesvári, *Model Selection in Contextual Stochastic Bandit Problems*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 10328–10337 |
| Identifiers | arXiv 2003.01704 (v3, 4 Dec 2022) |
| Read | arXiv v3 PDF, text layer: abstract; statements of Theorems 3.2, 4.11 (first lines); §6 from its start to Lemma 6.2 and the description of Figure 1 (pp. 26–28). NeurIPS PDF, text layer: §4.1 (Theorem 4.1, Lemma 4.2); Theorems 6.1 and 6.2 (statements). Not read: the proofs, the rest |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 (arXiv); Claude Opus 5.6 (bibliographer), 2027-01-02 (published version) |

## Results

- **Theorem 6.1.** Misspecified linear bandit of dimension $d$ and error $\epsilon_*$, unknown. Stochastic CORRAL with learning rate $\eta=1/(\sqrt Td)$ over LinUCB bases:
  $\tilde O(d\sqrt T+\epsilon_*\sqrt dT)$. With a fixed set of $k$ actions, $\sqrt k>d$, and the bases UCB and G-optimal design:
  $\tilde O\big(\min(\frac kd\sqrt T,\ d\sqrt T+\epsilon_*\sqrt dT)\big)$. "The product of the terms inside the minimum is of order $\tilde O(kT)$."
- **Lemma 6.2** ("Implied by Theorem 24.4 in [LS20]"). For any algorithm there are a 1-dimensional linear environment $\nu_1$ and a $k$-armed one $\nu_2$ with
  $R_{\nu_1}(T)R_{\nu_2}(T)\ge T(k-1)e^{-2}$. The feature set is chosen by the bound.

## Numbering: arXiv v3 and NeurIPS

The results above have the numbers of arXiv v3. In the NeurIPS version:

| Result | arXiv v3 | NeurIPS |
|---|---|---|
| misspecified linear bandit, regret of CORRAL | Theorem 6.1 | Theorem 4.1 |
| product of two regrets (from Theorem 24.4 of Lattimore and Szepesvári) | Lemma 6.2 | Lemma 4.2 |

Theorem 6.1 of the NeurIPS version is another result: a model selection problem where every master has a regret of order at least
$\sqrt T/\log T$. So a citation of "Theorem 6.1" must name the version, as the `refs.bib` of P021 does.

## Techniques

- CORRAL over stochastic bases made stable by a smoothing. The learning rate fixes the point of the trade-off; in the proof of Theorem 6.1 the
  UCB base costs $\tilde O(\sqrt T+1/\eta+Tk\eta)$, and the linear one $\tilde O(\sqrt T+1/\eta+Td^2\eta)$. So other values of $\eta$ would give other points of the frontier (remark of this note, not a statement of the paper).

## Where Incognita uses it

- P021: related work and comparison with `thm:general-insurance`, `thm:insurance` and `thm:structure-worst`(ii). No proof uses it.
