# PTL21: practical mean bounds for small samples

| | |
|---|---|
| Work | M. Phan, P. Thomas, E. Learned-Miller, *Towards Practical Mean Bounds for Small Samples*, ICML 2021, PMLR 139:8567–8576 |
| Identifiers | arXiv 2106.03163 |
| Read | arXiv v5 PDF (25 October 2021), text layer: §1.1 (paragraph "Anderson's bound" and footnotes 8–9), §4.2 up to (43) (Definition 4.1, Lemma 4.1). Everything else not read. This is an extended version: footnote 4 says "This is an extended work of our paper (Phan et al., 2021)", that is, of the ICML paper. The section, statement and equation numbers used here are those of arXiv v5; they may differ in PMLR 139, which was not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 |

## Results

- **Anderson's bound, as described in §1.1.** T. W. Anderson (1969) surrounds the empirical CDF with an envelope that contains the true CDF with high
  probability; the upper and lower extremes of the envelope are the CDFs with the minimum and maximum attainable means, which bounds the mean.
- **Definition 4.1, Lemma 4.1.** A lower confidence bound for the CDF, on a support bounded above, induces an upper confidence bound for the mean.
- **(43).** The equal-width instance uses the levels $\max\{0,i/n-\beta(n)\}$, with $\beta(n)$ from the one-sided Kolmogorov–Smirnov statistic.

Anderson's work itself (Bulletin of the ISI 43, 249–251, and a Stanford technical report, both 1969 in the reference list) was not read.

*Reader's remark (not in the source).* On $[0,1]$, the mean of the law with CDF $(F-\ell)_+$ on $[0,1)$ is $1-\int_0^1(F(u)-\ell)_+\,du$, the
formula of P016 (eq:ceiling) for the Kolmogorov distance; (43) is the case where $F$ is an empirical CDF.

## Techniques

Largest mean over a one-sided band around a CDF, attained at the lower edge of the band.

## Where Incognita uses it

`catalogue/attribution/P016.md`: lem:ceiling, Kolmogorov case. Not cited by P016 (version 1).
