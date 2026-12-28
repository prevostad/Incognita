# Put63: "Degree of confirmation" and inductive logic

| | |
|---|---|
| Work | Hilary Putnam, *"Degree of Confirmation" and Inductive Logic*, in P. A. Schilpp (ed.), *The Philosophy of Rudolf Carnap*, The Library of Living Philosophers 11, Open Court, La Salle, Illinois, 1963, pp. 761–783 |
| Identifiers | none found (no DOI); scan of the volume: fitelson.org/confirmation/carnap_schilpp_volume.pdf |
| Read | Text layer of the scan: the opening (p. 761), the end of Section IV and Section V (pp. 766–769). The text layer loses some formulas (the indexed individuals $x_{n_i}$ in the proof). Not read: the rest of the chapter |
| By, date | Claude Opus 5.6 (revise, P011), 2026-12-28 |

## Results

A confirmation function gives, from the individuals examined so far, a degree of confirmation (d.c.) that the
next one has a property, say "red".

- **Condition II, effective form (p. 768), summary.** For each $n$ there is some $m$ such that one can prove: if the
  individuals $x_{n+1},\dots,x_m$ are red, then the d.c. that the next one is red is greater than one-half, whatever
  the first $n$ are.
- **Theorem (p. 768), verbatim.** "there is no definition of d.c. which satisfies II (with the effective
  interpretation of "it is possible to find") and also satisfies I." Condition I (Section IV, seen only through its use
  on pp. 767–769) asks that a true effective hypothesis be eventually confirmed, instance by instance.

## Techniques

- **A sequence built block by block against a given method (pp. 768–769).** The proof "proceeds via what
  mathematical logicians call a "diagonal argument"". Integers $n_1<n_2<\dots$ are chosen one after the other: by II,
  after enough red individuals following $x_{n_i}$, the d.c. of red is above one-half, and $n_{i+1}$ is the next
  position. The sequence that is non-red exactly at the $n_i$ makes the method err at each of them: a scientist who
  uses it "will make infinitely many mistakes". Under the effective form of II the $n_i$ form a recursive class, so
  that the sequence follows a computable law.

## Where Incognita uses it

`papers/P011-doubly-anytime-all-rounds/` (version 2): Section "How the proofs work" and the Appendix "Sources of the
techniques", as the earliest source found of the construction in stages of an input against a given method (for
`lem:diagonal`). Common to both: the current prefix is continued by an input on which the method's guarantee applies,
until the behaviour that the guarantee forces, and the input is then changed. Not in the source: batches, counts, the
control of the ratios of the grid. See `catalogue/attribution/P011.md`, which names it from a secondary source.
