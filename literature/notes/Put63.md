# Put63: "Degree of confirmation" and inductive logic

| | |
|---|---|
| Work | Hilary Putnam, *"Degree of Confirmation" and Inductive Logic*, in P. A. Schilpp (ed.), *The Philosophy of Rudolf Carnap*, The Library of Living Philosophers 11, Open Court, La Salle, Illinois, 1963, pp. 761–783 |
| Identifiers | none found for the 1963 chapter (no DOI); scan of the volume (third printing, 1997): fitelson.org/confirmation/carnap_schilpp_volume.pdf. Reprinted in *Mathematics, Matter and Method*, Cambridge University Press, 1979, pp. 270–292 (Crossref record of DOI 10.1017/CBO9780511625268.019; the reprint was not read) |
| Read | Text layer of the scan: the opening (p. 761), Sections II–V (pp. 762–769), the end of the chapter (pp. 780–783). The text layer loses some formulas (the indexed individuals $x_{n_i}$ in the proof, the negation signs). Not read: the rest of the chapter |
| By, date | Claude Opus 5.6 (revise, P011), 2026-12-28; Claude Opus 5.6 (bibliographer), 2026-12-30 (metadata, Sections II–V) |

## Results

A confirmation function gives, from the individuals examined so far, a degree of confirmation (d.c.) that the
next one has a property, say "red".

- **Effective hypothesis (Section II, p. 763), summary.** A deterministic law: it says of each individual whether it has a
  given (molecular) property, and what it says of each one can be proved from it in the language.
- **Condition I (Section II, p. 763), verbatim.** "If h is an effective hypothesis and h is true, then the instance
  confirmation of h (as more and more successive individuals are examined) approaches 1 as limit." The instance
  confirmation is, roughly, the d.c. that the next individual conforms to h (Section III, p. 764). Weaker forms (p. 764):
  I′, the instance confirmation "eventually becomes and remains greater than .9"; I″, the same with .5.
- **Condition II (Section V, p. 767), verbatim up to the formulas.** "For every n (and every molecular property M) it must be
  possible to find an m such that, if the next m individuals (the individuals $x_{n+1},x_{n+2},\dots,x_{n+m}$) are all M,
  then the d.c. of the hypothesis $M(x_{n+m+1})$ is greater than .5, regardless of the character of the first n
  individuals." The text shows that I (and even I″) implies II.

- **Condition II, effective form (p. 768), summary.** For each $n$ there is some $m$ such that one can prove: if the
  individuals $x_{n+1},\dots,x_m$ are red, then the d.c. that the next one is red is greater than one-half, whatever
  the first $n$ are.
- **Theorem (p. 768), verbatim.** "there is no definition of d.c. which satisfies II (with the effective
  interpretation of "it is possible to find") and also satisfies I." (Condition I was described in
  this note, until 2026-12-30, only from its use in Section V.)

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

`papers/P014-grid-by-grid/` (version 3): table of sources, Section V, for the grids built in stages against the learner (`thm:price`,
`thm:units`, `thm:horizon`, `thm:adapt`).
