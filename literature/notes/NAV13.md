# NAV13: controlled sensing for multihypothesis testing

| | |
|---|---|
| Work | S. Nitinawarat, G. K. Atia, V. V. Veeravalli, *Controlled Sensing for Multihypothesis Testing*, IEEE Transactions on Automatic Control 58(10), 2451–2464, October 2013 |
| Identifiers | DOI 10.1109/TAC.2013.2261188, arXiv 1205.0858 |
| Read | arXiv v6 (4 Sep 2013), text layer: §I.A, §II, §III (Proposition 1, Theorem 1, Remarks 1–3, Theorem 2), §IV-A, App. A.1 (achievability of Theorem 1; start of the converse, (38)–(45)). Not read: the sequential results, the other proofs, the journal version |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

$M$ hypotheses, finite control set $\mathcal U$, observations of density $p_i^u$ under hypothesis $i$ and control $u$, a fixed number $n$ of
observations; $\beta_{OL}$, $\beta_C$ are the best exponents of the largest error probability with open-loop and with causal control.

- **Proposition 1.** For $M=2$, $\beta_{OL}=\beta_C$, the largest Chernoff information over the controls, (6)–(7): adapting the controls does
  not help. By (7) the tilted law of (5), at the best $s$, has the same divergence to both hypotheses.
- **Theorem 1.** "For $M>2$, it holds that $\beta_{OL}=\max_{q(u)}\min_{i\ne j}\max_{s\in[0,1]}-\sum_uq(u)\log\Big(\int_yp_i^u(y)^sp_j^u(y)^{1-s}d\mu_u(y)\Big)$, (9)
  where the left-most maximization is over all pmfs $q$ on $\mathcal U$ and the minimization is over all pairs of hypotheses $i,j$, $i\ne j$."
- **Theorem 2**: bounds for causal control when $M>2$ (finite alphabet for the lower bound). (Summarised.)

## Techniques

- Achievability (App. A.1): maximum likelihood and a union over the pairs of hypotheses.
- Converse (App. A.1, (38)–(45)): tilt every observation to the normalised $(p_i^u)^{s}(p_j^u)^{1-s}$ with the optimal $s$, so that
  its divergences to the two hypotheses are equal in total (39); under the tilted law the test fails for one of the two (40).
- §I.A credits Tsi88, Mitran–Kavčić and Hay09 for the exponent with fixed controls and related problems.

## Where Incognita uses it

The attribution audit of P012 (`catalogue/attribution/P012.md`): covering allocations; the tilt between two hypotheses. Cited by P012 from version 2 on.
