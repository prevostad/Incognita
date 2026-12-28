# Gol67: Language identification in the limit

| | |
|---|---|
| Work | E Mark Gold, *Language Identification in the Limit*, Information and Control 10(5):447–474, 1967 |
| Identifiers | DOI 10.1016/S0019-9958(67)91165-5 |
| Read | Scan of the journal article (a course page, jeffreyheinz.net/classes/25F/materials/), page images of pp. 461 (end of §9, start of §10) and 468–471 (Appendix I: Theorem I.5 with its proof, statements of Theorems I.6–I.7, Theorem I.8 with its proof, statement of Theorem I.9 and the start of its proof). Not read: the rest |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-23 |

## Results

Copied from the page images.

- **Theorem I.5 (p. 468).** "Using information presentation by methodical informant and the
  generator-naming relation, the class of recursive languages IS NOT identifiable in the limit."
- **Theorem I.8 (p. 470).** "Using information presentation by recursive text and the generator-naming
  relation, any class of languages which contains all finite languages and at lease one infinite language
  $L$ IS NOT identifiable in the limit." ("lease" as printed.)

## Techniques

- **An input built in steps against a given learner.** In the proof of Theorem I.5 (pp. 468–469), $G$ is a
  guessing rule that identifies every finite language and every complement of one. "The construction will
  proceed in steps": the sequence $i_1,\dots,i_n$ is extended to $i_1,\dots,i_n,0^x,1^y$, with $x$ and $y$ chosen
  so that the guess of $G$ changes. Such $x$ exists because $i_1,\dots,i_n,0^\infty$ describes a finite language,
  which $G$ must end up naming, and $y$ likewise with $1^\infty$. The limit language makes $G$ change its guess
  infinitely often.
- Theorem I.8 (pp. 470–471) uses the same scheme on a text: "As in the proof of Theorem I.5, this text will be
  constructed in steps". The $n$th step repeats $a_{2n-1}$, then $a_{2n}$, long enough to change the guess.
- The idea in words, p. 461: the text "ranges over successively larger, finite subsets of the infinite
  language. At each stage it repeats the elements of the current subset long enough to fool the learner."

## Where Incognita uses it

`papers/P011-doubly-anytime-all-rounds/` (cited for the proofs of Theorems I.5 and I.8 since version 2; "see also" in
version 1), for the construction in stages of an input against a learner, after [Put63](Put63.md) (Section "How the proofs work" and the Appendix "Sources of the techniques", for `lem:diagonal`). The
description agrees with the source. Both constructions continue the current prefix by an input on which the
learner's guarantee applies, wait for the learner's behaviour that this guarantee forces, then change the input.
P011's Lemma `lem:diagonal` is not in the source. See `catalogue/attribution/P011.md`.
