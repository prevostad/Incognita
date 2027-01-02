# EKK97: Synchronization and optimality for multi-armed bandit problems in continuous time

| | |
|---|---|
| Work | N. El Karoui, I. Karatzas, *Synchronization and optimality for multi-armed bandit problems in continuous time*, Computational and Applied Mathematics 16(2), 1997, pp. 117–151 |
| Identifiers | no DOI found; Zbl 0893.90171, MR1674292 (from the reference list of eudml.org/doc/77845). The zbMATH record gives pp. 117–151 (2027-01-02); some citing works give 117–152 |
| Read | authors' preprint (September 1996), https://www.math.columbia.edu/~ik/bandit.pdf, text layer and page images (pp. 39–43): §8, acknowledgements. Not read: the other sections; the journal version was not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2027-01-01 (from (8.7), text layer); Claude Opus 5.6 (fix-pr), 2027-01-01 (the whole of §8, page images) |

## Results

Setting of §8: $d$ projects driven by independent Brownian motions $W_i$, discounted rewards $\eta_i(W_i)$. $T^*$ is the optimal allocation, $N$ the common lower envelope of the
indices, and $\nu^{-1}=\sum_i\nu_i^{-1}$, where $\nu_i$ is the index function of project $i$. The index process is $M_i(\theta)=\nu_i(W_i(\theta))$, and its lower envelope (running infimum) is
$\underline M_i(\theta)=\inf_{0\le u\le\theta}M_i(u)=\nu_i(A_i(\theta))$, with $A_i(\theta)=\min_{0\le u\le\theta}W_i(u)$ (8.4).

- **(8.8).** $\underline M_i(T_i^*(t))=N(t)$ for all $i$: the strategy "maintains equal lower envelopes of indices for all projects, at all times".
- **(8.10)–(8.11).** $S_i(t)=\nu_i^{-1}(M_i(T_i^*(t)))-\nu_i^{-1}(N(t))\ge0$, "at most one of the $S_i(t)$, $i=1,\dots,d$ can be strictly positive at any given time $t>0$", and $N$ moves only
  when all of them are $0$. Here $M_i$ is the index process itself, not its envelope; the first expression in the source is $(W_i-A_i)(T_i^*(t))$.
- **(8.12)–(8.13).** $S=\sum_iS_i=W+L$, with $W=\sum_iW_i(T_i^*)$ a standard Brownian motion and $L=-\nu^{-1}(N)$ continuous and increasing, constant where $S>0$. By the
  Skorokhod problem, $S$ is a reflecting Brownian motion and $L$ its local time at the origin.
- **(8.15).** The value of the problem: $\Phi(0)=\int_0^\infty\nu(-z/\sqrt{2\alpha})\,e^{-z}dz$.
- **§8.1, $d=2$, (8.16)–(8.20).** $X=S_1-S_2$ solves $X(t)=\varphi(L^X(t))+B(t)$, with $L^X$ its symmetric local time at the origin. If $\nu_1\equiv\nu_2$, $X$ is a Brownian motion. If
  $\nu_2(\alpha x)=\nu_1(x)$ for all $x$, for some $0<\alpha\le1$, then $\varphi(\ell)=\beta\ell$ with $\beta=(1-\alpha)/(1+\alpha)$, and $X$ is "a so-called skew Brownian motion" (the text refers to Harrison and Shepp 1981, Walsh 1978).
- **Acknowledgements.** The link between dynamic allocation and skew Brownian motion "goes back twelve years ago, to A. Mandelbaum (private communication)".

## Techniques

Synchronisation of the lower envelopes of the indices; the Skorokhod problem for the sum of the excursions; skew Brownian motion for two projects with different index functions.

## Where Incognita uses it

`catalogue/attribution/P017.md`: an earlier source, in a bandit, for the structure of `lem:spider` (two arms with unequal weights; the sum of the legs for every $d$).

`papers/P017-price-of-unknown-horizon/` (version 3): after `def:spider`, `sec:attribution` (§8).
