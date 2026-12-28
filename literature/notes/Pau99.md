# Pau99: A martingale approach for detecting the drift of a Wiener process

| | |
|---|---|
| Work | V. Paulsen, *A Martingale Approach for Detecting the Drift of a Wiener Process*, Stochastic Processes and their Applications 80(2), 177–191, 1999 |
| Identifiers | DOI 10.1016/S0304-4149(98)00071-4 |
| Read | author's PDF (uni-muenster.de), page images of pp. 179–180 (§2: Propositions 2.1–2.3 with proofs); text layer of pp. 178–185 (§1 from (1.3), §3, §4 to Proposition 4.2). Not read: p. 177, pp. 186–191 (end of §4, §5) |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

A Wiener process with drift $\theta$ under $P_\theta$; tests of power one of $\theta=0$; $F$ is the prior on the alternatives and
$\bar P=\int P_\theta F(d\theta)$ the mixture.

- **Proposition 2.2 (p. 180), verbatim**, for two laws $P_0$, $P_1$ whose density process $L$ is the exponential martingale of
  $M$ (so $\log L=M-\frac12[M]$), and $T_b=\inf\{t:L_t\ge b\}$. "Let $b>1$. Then (2.9) $E_1[M]_T\ge E_1[M]_{T_b}=2\log b$ for each stopping
  time $T$ with $P_0(T<\infty)\le1/b$." The proof is Jensen's inequality:
  $E_1\log L_T\ge-\log E_1L_T^{-1}=-\log P_0(T<\infty)\ge\log b$.
- **Proposition 3.4 (p. 183), summary.** $\int\theta^2E_\theta T\,F(d\theta)$ is the $\bar P$-mean of the integral up to $T$ of the posterior second
  moment (3.8). For $T_b$, defined with the mixture likelihood ratio, it equals $2\log b+\bar E\int_0^{T_b}v(W_s,s)ds$, where $v$
  is the posterior variance (used in (3.9)).
- **§4.** $v(W_t,t)$ is replaced by $1/(t+r)$, so the second term is $\bar E\log\frac{T_b+r}r+O(1)$, which is $\log\log b+O(1)$ (Lemma 4.1
  and the display before it, p. 184).

## Techniques

Change of measure from the null to the mixture of the alternatives, with Jensen's inequality, for any stopping time of small
probability under the null (Proposition 2.2 applied to $\bar P$; "From Eq. (3.9) or Proposition 2.2 we obtain the trivial lower bound",
p. 185). For normal priors the expansion is credited to Lerche (1986), not read.

## Where Incognita uses it

`catalogue/attribution/P009.md`: the "mixture, then Jensen" step of `lem:mixture`. `papers/P009-regret-beyond-log/`
(version 3, 2026-12-28) cites Proposition 2.2 and p. 185 for it, and says that the inequality for two laws is older:
see [notes/ARR25.md](ARR25.md) (p. 5) and [notes/Lai97.md](Lai97.md) (§1.3).
