# Pro03: The geometry of two-stage tests

| | |
|---|---|
| Work | M. A. Proschan, *The Geometry of Two-Stage Tests*, Statistica Sinica 13 (2003), 163–177 |
| Identifiers | no DOI found; publisher's PDF www3.stat.sinica.edu.tw/statistica/oldpdf/A13n110.pdf |
| Read | the publisher's PDF, text layer: abstract, §1, §2 (up to Result 1 and the paragraph on $n_2=0$), §3 up to (4) and Figure 1, the comparison of the conditional error functions after Figure 3 (in part), §4.2 (first paragraph), references. Not read: the rest of §2, §4.1, the proofs, the Discussion |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 (attribution audit of P015) |

Quotations are from the text layer; the rest is summarised.

## Results

Setting (§2, summary): one-sided comparison of two normal means with known variance. $z_1$ is the z-score of the first stage, with
$n_1$ observations per arm. The size $n_2=n_2(z_1)$ of the second stage depends on $z_1$, and $z_2$ is the z-score of the second stage alone.

- **Independence of the stage scores (§2, pp. 164–165), verbatim.** "Under the null hypothesis $Z_1$ has a standard normal distribution, and
  the conditional distribution of $Z_2$ given $Z_1=z_1$ is also standard normal, even if the second stage sample size depends on $z_1$. Because
  the conditional distribution of $Z_2$ given $Z_1=z_1$ does not depend on $z_1$, $Z_1$ and $Z_2$ are independent. Thus, $Z_1$ and $Z_2$ are
  independent and identically distributed standard normals under the null hypothesis in the adaptive sample size setting."
- **An empty stage (§2, summary).** When $n_2(z_1)=0$, an artificial standard normal variable plays the role of $Z_2$, and the statement stays true.
- **Sum of the squared stage scores (§3, summary).** As $n_2$ is not known in advance, the direction of the mean vector of
  $(Z_1,Z_2)$ is unknown and sweeps the positive quadrant. The likelihood ratio test of $0$ against the whole quadrant rejects, where both scores are positive, when
  $z_1^2+z_2^2>k^2$. Without the part $z_1<0$, it is the "circular" conditional error function (4) of Proschan and Hunsberger (1995).
- **Robustness to the choice of $n_2$ (§4.2, summary).** Even a "clairvoyant" who knows $z_2$ when choosing $n_2$ gets at most
  the norm of $(z_1,z_2)$ as z-score of all the observations. So the circular rule controls every choice of $n_2$.
- **Earlier source credited (§1).** Bauer and Köhne (1994): the p-values of the two stages are independent and uniform under the null, even if the size
  of the second stage depends on the first, so $-2\ln(p_1p_2)$ has a chi-squared law with 4 degrees of freedom. Not read here, nor
  Proschan and Hunsberger (1995).

## Techniques

Conditioning on the past stage, where the size of the next stage is fixed; the squared norm of the stage scores as a statistic that dominates every
weighting of the stages.

## Where Incognita uses it

`catalogue/attribution/P015.md`: precursor, for two stages and one known null value, of the sum over the batches of
$m_{c,j}(\bar X_{c,j}-\mu_c)^2$ and of its $\chi^2$ moments (`lem:noise`, `def:noise`). Not there: several arms, unknown means, a minimum over the
means (the dispersion), a bandit.

`papers/P015-optimality-vs-gap-uniformity/paper.tex` (version 3, 2026-12-28): `sec:overview` and `sec:attribution`, independence of the stage scores and sum of their squares.
