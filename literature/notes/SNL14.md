# SNL14: (A,B)-Prod

| | |
|---|---|
| Work | A. Sani, G. Neu, A. Lazaric, *Exploiting easy data in online optimization*, NIPS 2014, pp. 810-818 |
| Identifiers | — |
| Read | NeurIPS proceedings PDF, text layer: §2 (the algorithm, Theorem 1, Corollary 1, the remarks after it). Not read: the applications, the appendices |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** Full information: the losses of a learner $\mathcal A$ and of a benchmark $\mathcal B$ are both seen at each round. $L_T(\cdot)$ is the expected total loss.
- **Theorem 1** (credited to Even-Dar et al., Lemma 1). With the rate $\eta$ and the weights $w_{1,\mathcal A}+w_{1,\mathcal B}=1$, the loss of $(\mathcal A,\mathcal B)$-Prod is at most $L_T(\mathcal B)-\frac1\eta\log w_{1,\mathcal B}$, and at most $L_T(\mathcal A)+\eta\sum_t(f_t(b_t)-f_t(a_t))^2-\frac1\eta\log w_{1,\mathcal A}$.
- **Corollary 1.** If $C\ge1$ bounds the loss of the benchmark, a choice of the parameters gives the loss of $\mathcal B$ plus $2\log2$, and the one of $\mathcal A$ plus $2\sqrt{C\log C}$.

## Techniques

Multiplicative weights where the weight of the benchmark is fixed (§2, Figure 2).

## Where Incognita uses it

- P021: `prop:experts`(i) is, up to the constants, a consequence of Corollary 1 for the losses in $[0,1]$.
