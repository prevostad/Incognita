# Agr20: concentration of the multinomial in relative entropy

| | |
|---|---|
| Work | R. Agrawal, *Finite-Sample Concentration of the Multinomial in Relative Entropy*, IEEE Transactions on Information Theory 66(10), 6297–6302, 2020 |
| Identifiers | DOI 10.1109/TIT.2020.2996134, arXiv 1904.02291 |
| Read | arXiv PDF, text layer: §I (Theorems I.2, I.3), §II (Definition II.1, the proof of Theorem I.2), §IV (the comparison with the method of types, (IV.1)–(IV.2)). The journal version not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-25 |

The displays below are rebuilt from the text layer; the words are the source's. $V_{n,k,P}$ is $\mathrm{KL}(\hat P_n,P)$, the relative
entropy of the empirical law of $n$ independent draws from a law $P$ on $k$ letters with respect to $P$ (Definition I.1).

## Results

- **Theorem I.2.** "Let $V_{n,k,P}$ be as in Definition I.1. Then for all $\varepsilon>\frac{k-1}n$, it holds that
  $\Pr[V_{n,k,P}\ge\varepsilon]\le e^{-n\varepsilon}\cdot\big(\frac{e\varepsilon n}{k-1}\big)^{k-1}$."
- **Theorem I.3.** "Let $V_{n,k,P}$ be as in Definition I.1. Then for all $0\le t<n$ it holds that
  $\mathbb E[\exp(t\cdot V_{n,k,P})]\le\big(\frac1{1-t/n}\big)^{k-1}$."
- **(IV.1)**, recalled as the standard bound given by the method of types:
  $\Pr[V_{n,k,P}>\varepsilon]\le e^{-n\varepsilon}\cdot\binom{n+k-1}{k-1}$.

## Techniques

- Moment generating function of $n\,\mathrm{KL}(\hat P_n,P)$, reduced from $k$ letters to two (§II.A). The bound is exponential in $k$ and does
  not depend on $n$ for a fixed $t/n<1$.
- *Reader's remark (not in the source).* With $k=m+1$ letters, (IV.1) contains the exact number of types $\binom{n+m}m$ used in P013
  (lem:types-count). The parts read do not sum the bound over $n$, nor treat a supremum over $n$.

## Where Incognita uses it

`catalogue/attribution/P013.md`: lem:types-count, and the comparison of lem:types-source.

`papers/P016-value-of-source-data/` (revision of 2026-12-25), appendix "Sources of the techniques": the count of types of `lem:opt`.
