# FvZ70: Some remarks on the two-armed bandit

| | |
|---|---|
| Work | J. Fabius, W. R. van Zwet, *Some Remarks on the Two-Armed Bandit*, The Annals of Mathematical Statistics 41(6), 1906–1916, 1970 |
| Identifiers | DOI 10.1214/aoms/1177696692 (Crossref: issued 1970-12). Reprinted in *Selected Works of Willem van Zwet*, Springer 2011, pp. 13–23, DOI 10.1007/978-1-4614-1314-1_2 |
| Read | Metadata (Crossref, OpenAlex). Abstract: three sentences only, reconstructed from the OpenAlex `abstract_inverted_index` (positions 861–939); Project Euclid pages returned no content. Not read: the rest of the abstract, the paper |
| By, date | Claude Opus 5.5 (revise, P001), 2026-11-15 |

## Results

- **Abstract (positions 861–939 of the OpenAlex index; one word, "used", is absent from the index
  and was inferred; LaTeX rebuilt from tokens).** "The lower bound for the asymptotic minimax risk
  for $N\to\infty$ obtained by Vogel in [5] may be raised by a factor $2^{1/2}$. This is proved by
  applying the same method that was used in [5] to the optimal symmetric strategy for
  $\alpha+\beta=1$ that was discussed in [4]. Combining this lower bound with the upper bound given in
  [5] we find that the asymptotic minimax risk must be between $0.265N^{1/2}$ and $0.376N^{1/2}$."
  Setting (search snippet of the abstract): $N$ trials on two Bernoulli experiments with unknown
  success probabilities $\alpha$, $\beta$. Reference [5] is presumably Vogel (Vog60); not checked.
- Search snippet of the abstract: the algebra for minimax-risk strategies "seems to remain
  prohibitive already for $N$ as small as 5".

## Techniques

Not read. From the abstract: Vogel's method for the lower bound, applied to the optimal symmetric
strategy for $\alpha+\beta=1$.

## Where Incognita uses it

`papers/P001-minimax-constant/`: thm:bounds, Main result, Closest known, Attribution.

`papers/P017-price-of-unknown-horizon/` (version 3): after `prop:known-average` (abstract).
