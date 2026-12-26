# Dan57: Discrete-variable extremum problems

| | |
|---|---|
| Work | G. B. Dantzig, *Discrete-Variable Extremum Problems*, Operations Research 5(2), 266–288, April 1957 |
| Identifiers | DOI 10.1287/opre.5.2.266 (Crossref record deposited by INFORMS and IDEAS record, compared by Claude Opus 5.6 (bibliographer), 2026-12-26; some secondary sources give the pages 266–277, but the next article of the issue starts on p. 289). Earlier version: RAND Research Memorandum RM-1832, 6 December 1956, "Notes on Linear Programming: Part XXXV – Discrete-Variable Extremum Problems", https://www.rand.org/pubs/research_memoranda/RM1832.html |
| Read | the RAND memorandum only, page images: contents, pp. 1–10 and 14–20. **The journal text was not opened**: that its Section 5 is the knapsack section is inferred from the memorandum (2026-12-26: the INFORMS page and PDF refused access (403), the JSTOR page did not load, and a web search found no open copy) |
| By, date | Claude Opus 5.6 (revise, P014), 2026-12-24 |

## Results

- **Section 5, "The Knapsack Problem" (memorandum, pp. 14–16).** Items with a value and a weight, a limit on
  the total weight, each $x_j\in\lbrace0,1\rbrace$. When $x_j\in[0,1]$ is allowed instead, the optimum is read on a figure where
  each item is a point: "Rotate clockwise a ray with the origin as pivot point and b axis as starting position.
  Items corresponding to points swept out by the ray are selected in turn until the sum of their weights exceeds
  the weight limitation". One item is then taken in part. In other words: take the items by decreasing ratio
  value/weight. The text gives this as a linear-programming solution, not as a numbered theorem.

## Techniques

The greedy solution, read on a figure, of the linear relaxation of the knapsack problem (Section 5).

## Where Incognita uses it

`papers/P014-grid-by-grid/`: cited in the overview and in the table of sources for `lem:sharing` (the last rounds
of a batch are given to the arms with the largest estimated gaps; all the weights are 1). The proof there is
self-contained.
