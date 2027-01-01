# Les26: the exceptional sets in Cover's problem

| | |
|---|---|
| Work | A. Leshem, *Exact exceptional sets in Cover's rationality problem*, arXiv preprint, 2026 |
| Identifiers | arXiv:2612.45222 (v1, 28 Dec 2026) |
| Read | arXiv v1 PDF, text layer: §1 (introduction and history), App. B (Proposition B.1 with its proof). Not read in detail: the rest |
| By, date | Claude Opus 5.6 (bibliographer), 2027-01-01 |

## Results

- **Proposition B.1, verbatim.** "Suppose $\Theta$ is a nondegenerate interval and $\mu\mapsto P_\mu^{(1)}$ is continuous in total variation. For every measurable
  rationality test $F$, the set of irrational $\mu\in\Theta$ at which $F$ makes infinitely many errors almost surely is comeagre in $\Theta$. In particular,
  $E(F)$ is comeagre in $\Theta$." A rationality test is almost surely eventually right at every rational mean.
- Its source, in the words of App. B: "a version of the coin result of Koplowitz, Steif and Nerman (1995, Theorem 2)" (our `KSN95`, not read).

## History given in §1

- `Cov73`: a procedure decides the rationality of a mean outside a Lebesgue-null set of irrational means; "A Borel–Cantelli argument over the parameter space gives a
  null set containing the failures."
- Dembo and Peres (1994, Theorem 1): two sets of means can be told apart, for all laws with a moment of order $p>1$, if and only if they are in
  disjoint $F_\sigma$ sets. Kulkarni and Zeitouni (1991, 1995): generalisations of Cover's problem. Koplowitz (1977): an earlier abstract. None was read.
- `KSN95`, Theorem 2: for the coin, a test that settles on the right decision at every rational does so at only a meagre set of irrationals.

## Techniques

- *Category obstruction* (proof of Proposition B.1): the probability $P_n(\mu)$ of a decision at a fixed $n$ is continuous in $\mu$. The closed sets where it
  stays away from 1 from some $n$ on miss the dense set of the rationals, so they are nowhere dense.

## Where Incognita uses it

- `catalogue/attribution/P018.md`: history of the contrast "almost every parameter, but only a meagre set" of `prop:frontier` in
  `papers/P018-structured-prior-data/`. Les26 is later than that paper (28 December 2026 against 27 December 2026); only the older works that it
  credits count as earlier sources.
- `papers/P018-structured-prior-data/` (version 2, 2027-01-01): cited for a recent proof of the category statement (Proposition B.1), next to a "see also" for `KSN95`.
