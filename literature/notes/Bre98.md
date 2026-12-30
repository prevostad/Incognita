# Bre98: On competitive on-line paging with lookahead

| | |
|---|---|
| Work | D. Breslauer, *On competitive on-line paging with lookahead*, Theoretical Computer Science 209(1–2), 365–375, December 1998 |
| Identifiers | DOI 10.1016/S0304-3975(98)00118-2 |
| Read | the technical report BRICS RS-95-50 (September 1995), text layer: Section 1 (p. 2) and the definitions of the three lookahead measures in Section 2. **The journal text was not opened.** Not read: the proofs |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-26 |

## Results

- **Section 1, p. 2 of the report.** Seeing the next $l$ requests gives no advantage in the worst case, "since any request
  sequence […] can be replaced by the request sequence […] in which each request is repeated $l$ times, thus, hiding the
  future requests from the algorithm". Stated without a source.
- **Section 1–2.** Three measures of lookahead that do help: Young's resource-bounded lookahead (number of page faults
  in the window), Albers' strong lookahead (number of distinct pages in the window), and the paper's natural lookahead
  (number of distinct pages of the window that are not in fast memory).
- The competitive ratios of the paper were not checked.

## Techniques

Repetition of requests, as in [BB94, Theorem 3.4](BB94.md). The remedy is to measure the lookahead by what matters for the
cost, not by a number of requests.

## Where Incognita uses it

`catalogue/attribution/P014.md`: the pair `thm:units`, `thm:horizon` of `papers/P014-grid-by-grid/` (a number of known ends is
worth nothing, a horizon in time is worth something) has the same structure. P014 cites it since version 3 (2026-12-30), in Section `sec:related` and the table of sources.
