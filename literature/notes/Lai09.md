# Lai09: Martingales in sequential analysis and time series, 1945–1985

| | |
|---|---|
| Work | T. L. Lai, *Martingales in sequential analysis and time series, 1945–1985*, Journal Électronique d'Histoire des Probabilités et de la Statistique 5(1), Article 11, 31 pp., 2009 |
| Identifiers | EuDML 130497; the author's PDF: https://tzelai.ckirby.su.domains/pubs/2009_MartingalesinSA.pdf |
| Read | the author's PDF, text layer: abstract, opening of §2, §2.1 with (2.1)–(2.5) (pp. 3–5) |
| By, date | Claude Opus 5.6 (revise, P016), 2026-12-25 |

## Results

A historical survey. What it says of the likelihood ratio at a stopping time (§2.1):

- For i.i.d. observations and $L_n=\prod_{i\le n}f_1(X_i)/f_0(X_i)$, the SPRT stops at $N=\inf\{n\ge1:L_n\notin(A,B)\}$ (2.1).
- "To analyze the error probabilities of the SPRT, Wald (1945) introduced the likelihood ratio identities"
  $P_0(L_N\ge B)=E_1\{L_N^{-1}1_{\{L_N\ge B\}}\}$, $P_1(L_N\le A)=E_0\{L_N1_{\{L_N\le A\}}\}$ (2.2).
  The likelihood ratio at the stopping time is the product of the densities of the observed values: the stopping rule adds no factor.
- Wald (1944) has another identity, for the moment generating function of a stopped sum; Doob (1953) gives the martingale form (2.3).
- "Lai (2004) gives a survey of likelihood ratio identities and related methods in sequential analysis".

## Techniques

Likelihood ratio identities at a stopping time, credited to Wald (1945) (`W45`, not read).

## Where Incognita uses it

`papers/P016-value-of-source-data/`, appendix "Sources of the techniques": the size rule contributes no factor to the likelihood ratio of the source data
(`lem:source-lr`).

`papers/P018-structured-prior-data/` (revision of 2026-12-27), the same use, for its Lemma A.2 (`cite:INC-P016-lem:source-lr`).
