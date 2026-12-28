# BRC21: On limited-memory subsampling strategies for bandits (LB-SDA)

| | |
|---|---|
| Work | D. Baudry, Y. Russac, O. Cappé, *On Limited-Memory Subsampling Strategies for Bandits*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139, pp. 727–737, 2021 |
| Identifiers | arXiv 2106.10935 (v1, 21 Jun 2021, the only version on the arXiv page read) |
| Read | arXiv:2106.10935v1 PDF, text layer (`pdftotext -layout`): abstract, §1, §2 from the lower bound on, §3 opening, Algorithm 1 (LB-SDA), §3.1 with (2), §3.2 up to Lemma 2 (statements), §3.3 opening. Not read: the proofs, §4 onwards, the appendices, the PMLR version |
| By, date | Claude Opus 5.6 (revise, P010), 2026-12-28 |

## Results

- **Last-block duel, §3.1, (2).** "At round $r$, the duel between arm $k\ne\ell(r)$ and the leader consists in
  comparing the average reward from arm $k$ with the average reward computed only from the last $N_k(r)$
  observations of the leader. The challenger $k$ thus wins its duel if
  $$\bar Y_{k,N_k(r)}\ge\bar Y_{\ell(r),\,N_{\ell(r)}(r)-N_k(r)+1:N_{\ell(r)}(r)},\qquad(2)$$"
  where $\bar Y_{k,i:j}$ is the average of the observations of arm $k$ between its $i$-th and $j$-th pull and
  $\bar Y_{k,n}:=\bar Y_{k,1:n}$ (the display of (2) is rebuilt from the text layer).
- **Algorithm 1 (LB-SDA).** At each round $r$, every challenger with $N_k\le\sqrt{\log r}$ or that wins its duel is
  pulled; if there is none, the leader is pulled.
- **Theorem 1, §3.2 (statement).** For a one-parameter exponential family, the regret of LB-SDA is at most
  $\sum_{k:\mu_k<\mu^\star}\frac{1+\varepsilon}{\mathrm{kl}(\mu_k,\mu^\star)}\log T+C(\nu,\varepsilon)$, for all $\varepsilon>0$. The proof was
  not read.

## Techniques

- **The last-block rule is not theirs.** The abstract says that the rule was "proposed in the recent work of Baudry et al.
  (2020) under the name of 'last-block subsampling'", and §1 that LB-SDA was "introduced by Baudry et al. (2020)", without
  theoretical guarantees. That work is [BKM20](BKM20.md), §2. The contribution here is the analysis (Theorem 1), the
  limited memory and the non-stationary variant.
- A deterministic subsampling rule, the last block of the leader's observations. §3.1 compares it with the
  algorithms of Baudry et al. (2020), "where the sampler is randomized", and credits Baransi et al. (2014) for the
  arguments why subsampling works.
- With duels on the last block, only the last observations of the leader need to be stored (§3.3).

## Where Incognita uses it

- `papers/P010-deterministic-vs-adaptive-sources/` (version 2, `sec:related`, `sec:attribution`): the analysis of LB-SDA, an
  earlier algorithm that averages over the last observations only (BKM20). The purpose differs: BC-UCB builds a confidence bound on the last block of a
  source sample.
