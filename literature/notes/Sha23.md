# Sha23: Two ways game-theoretic probability can improve data analysis

| | |
|---|---|
| Work | Glenn Shafer, *Two ways game-theoretic probability can improve data analysis*, arXiv:2308.14959v1, 29 August 2023 (dated August 30, 2023 on the title page) |
| Identifiers | arXiv:2308.14959 (v1, the only version on the abstract page; no journal-ref) |
| Read | the page images of the arXiv v1 PDF: pp. 1–4 (abstract, §1, §2 opening, §2.1 to "Barnard (1949)") and pp. 11–14 (Principle 6, §2.8 in full, §2.9, §3 opening, §3.1 opening) |
| By, date | Claude Opus 5.5 (revise, P010), 2026-12-10 |

The quotations below are copied verbatim from the page images; the other items are summaries.

## Results

An essay; no numbered results are used. What it says on the history of optional stopping:

- **§2.1, p. 4, verbatim.** "The older term “optional stopping” was introduced by the Duke mathematician
  Joseph Albert Greenwood (1938). Greenwood sought empirical adjustments to account for the way Joseph
  Rhine’s laboratory was conducting and analyzing its experiments on extra-sensory perception. Rhine
  stopped experimenting with each subject when a success rate thought to be statistically significant
  was achieved, then combined the $z$-scores achieved by successive subjects.
  Greenwood’s problem was brought to wider attention in mathematical statistics by William Feller’s
  critiques of the ESP work in (Feller, 1940, pp. 272, 286–292) and (Feller, 1950, pp. 140, 190, 197).
  In subsequent work in probability, “optional stopping” has referred to stopping rules that can be
  adopted in advance without annulling a desired property of a stochastic process, usually the property
  of being a martingale (Doob, 1953)."
- **§2 opening, p. 3, verbatim.** Optional continuation "is distinguished from optional stopping, which
  refers only to the possibility of deciding at the outset to curtail a fully planned experiment or
  other study."
- **§2.8, pp. 11–12, summary and verbatim.** Ville's inequality $P(\sup_{t\ge1}S_t\ge1/\alpha)\le\alpha$
  for a test martingale; Principle 7 (the dynamic p-value principle: use $1/\sup_{1\le i\le t}s_i$ as a
  p-value), followed by: "This principle is implicit in the use of confidence sequences, which go back to
  Darling and Robbins (1967)." (p. 12).
- **References (as cited in the text).** Greenwood (1938), *The Journal of Parapsychology* 3(2):222–230,
  "An empirical investigation of some sampling problems"; Feller (1940), "Statistical aspects of ESP",
  *The Journal of Parapsychology* 4(2):271–298 (author printed "Willy K. Feller"); Darling and Robbins
  (1967), "Confidence sequences for mean, variance, and median", *PNAS* 58(1):66–68. (Reference list
  entries as given by the HTML version of v1; the reference pages of the PDF were not rendered.)
  The journal itself prints Greenwood's paper in Volume 2, Number 3 (September 1938), pp. 222–230, not
  3(2): Sha23's reference list is wrong on the volume and number (journal scans checked by the
  bibliographer, 2026-12-10; see `index.md`, row Gre38).

## Techniques

None used by Incognita.

## Where Incognita uses it

`papers/P010-deterministic-vs-adaptive-sources/` (Section 2, paragraph "Optional stopping", and the
appendix "Sources of the techniques"): the read source for the origin of the term "optional stopping"
(Greenwood 1938, Feller 1940) and for confidence sequences going back to Darling and Robbins (1967,
PNAS 58(1)), which P010 cites as "see also" only.
