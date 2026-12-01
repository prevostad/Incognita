# Sources read for the roadmap StochasticBandits (2026-11-14)

Reader: Claude Opus 5.5 (agent), 2026-11-14. Method: each PDF was fetched from the URL given, its
text extracted with `pdftotext -layout`, and the cited parts read in the extraction; where the
mathematics was garbled, the page itself was read as an image (listed as "page image"). Only the
parts listed below were read; everything else in these works was not. A KNOWN.md entry that relies
on a part not read says `(to be checked)`.

These parts are also marked as read in [literature/index.md](../../literature/index.md) (column
"Read", by "agent (roadmap draft), 2026-11-14"); the works are entries of
`literature/bibliography.json`, whose metadata is `unchecked` until the bibliographer checks it.
This file records the reading of the draft; it is not kept up to date afterwards: `literature/` is
the reference.

## Works read

| Key | Version read (URL) | Parts read | Not read / caveats |
|---|---|---|---|
| GMS19 | arXiv:1602.07182v3 (13 Oct 2018), https://arxiv.org/pdf/1602.07182 | pp. 4–7: definition of $\mathcal K_{\inf}$, (2), §1.3–1.4, §2 inequality (6), (7), Remarks 1–2, (8) and start of its proof; §2.2 Definition 1, Theorem 1 and start of proof; §3.1 Definition 2, Theorem 2 and proof (p. 11, page image); §3.2 Definition 3, Theorem 3 (p. 11, page image); §3.3 Definition 4, Theorem 4 (p. 13, page image), (13); §4.1 Definitions 5–6, (16)–(17), Theorem 5, Remark 3 (p. 17, page image); §4.2 first paragraph and the first lines of Lemmas 3–4; reference list (titles of [9], [11], [14]–[25]) | proofs of Theorems 3–5 in full; Lemmas 3–4 in full; appendices |
| CGMMS13 | arXiv:1210.1136v4, https://arxiv.org/pdf/1210.1136 | introduction (pp. 4–5, contributions); §3 opening (Algorithm 1 description); §4.2 Theorem 1 and (13) (p. 14, page image); §5 empirical KL-UCB, Algorithm 3, Theorem 2 (pp. 14–16); §6.2 Proposition 1 and "Conjectured regret guarantees" paragraph; §8 Conclusion | supplementary proofs; §6.1; §7 |
| KKM12 | arXiv:1205.4217v2, https://arxiv.org/pdf/1205.4217 | §1 (pp. 1–2) including Theorem 1; Theorem 2 statement (§3.1) | proofs |
| AG13 | arXiv:1209.3353v1, https://arxiv.org/pdf/1209.3353 | §1.2–1.3: Algorithm 1, Theorems 1–2, comparison with earlier work | proofs, appendices |
| KKM13 | arXiv:1307.3400v1, https://arxiv.org/pdf/1307.3400 | introduction (Theorem 1); §3 Theorem 2 statement | proofs, Theorem 4 beyond its statement line |
| HT14 | arXiv:1311.1894v1, https://arxiv.org/pdf/1311.1894 | abstract; §2 model, (2)–(3); §2.2 Algorithm 1, prior, (4)–(5); §3 Theorems 1–2, Remarks 1–2 (p. 3, page image); final section (open problem) | proofs (Lemmas 5–10) |
| CHK18 | arXiv:1504.05823v2 (3 Jun 2015, technical report; title longer than the JMLR version), https://arxiv.org/pdf/1504.05823 | abstract; §1 pp. 1–5 (notation, UFC policies, ACF policy, $M_{BK}$ (8), policy BK (9), Conjecture 1, policy CHK (11), Remark 1, related work); Theorems 4–5 statements and proof of Theorem 4; first line of Proposition 6 | proofs of Theorems 3, 5, Proposition 6; the JMLR 2018 version (numbering to be checked) |
| MG17 | arXiv:1702.07211v2, https://arxiv.org/pdf/1702.07211 | abstract; §2 (lower bounds recap); §3 algorithm (2)–(3), Theorems 1–2 and the paragraph after them; end of §5; §6 | §4–§5 proofs |
| GHMS22 | arXiv:1805.05071v3 (1 Jul 2022), https://arxiv.org/pdf/1805.05071 | abstract; §1 and §1.1 literature review (pp. 1–4); §2.1 indices (5)–(8); §2.2 Theorems 1–2 and comments; §2.3 (9)–(14), Theorems 3–4 | §3 onwards, appendices |
| HT15 | JMLR 16 (2015) 3721–3756, https://jmlr.org/papers/volume16/honda15a/honda15a.pdf | abstract; §1 (pp. 3721–3723); §1.3; §2 (notation, Algorithm 1, (2), Proposition 1, (3)); §3 Theorems 2, 3, Corollary 4 with proof, Theorem 5 (p. 3727, page image) and the following paragraph; start of §4.1; §9 (pp. 3742–3743) | §§5–8, appendices (Lemma 18) |
| L18 | JMLR 19 (2018) 1–32, paper 17-513, https://jmlr2020.csail.mit.edu/papers/volume19/17-513/17-513.pdf | abstract; §1 (pp. 1–3); §2 strategy, Table 1, Theorem 1 (pp. 3–5, page images of pp. 3, 4, 5); §5 Theorem 10 (p. 13, page image), Theorem 11 and its proof; §6 paragraph "Alternative noise models and other extensions" | §3–§4 proofs, appendices |
| SA11 | arXiv:1107.4506v2 (25 Jul 2011), "Robustness of anytime bandit policies", https://arxiv.org/pdf/1107.4506 | abstract; §1 (pp. 1–3); §2 Definitions 1–3, Proposition 2.1; §3 Theorem 3.3 (p. 8, page image), Corollary 3.4, Theorems 3.5–3.6 (p. 9, page image); §5 opening and Theorem 5.1 (p. 14, page image), Corollary 5.2 | §4 in full; §7 proofs; the ALT 2011 version "Deviations of stochastic bandit regret" (not read: Springer) |
| FG24 | arXiv:2109.13595v8 (12 Nov 2024), https://arxiv.org/pdf/2109.13595v8 | abstract; §1 (pp. 1–2); §2 Definitions 1–2, (4)–(5); §3.1 Definition 3, Theorem 1, Lemma 1 statement, Corollary 1; Theorem 4 statement and the start of Remark 3 | §3.2–§7, in particular §4.5 (moments) and §6 (robust UCB); proofs |
| LS17 | arXiv:1610.04491v1 (14 Oct 2016), https://arxiv.org/pdf/1610.04491 | abstract; §1; §2 notation; §3 Theorem 1 (p. 2, page image), Corollary 2, (2), Examples 3–4; §4 Lemmas 5–6 statements; Theorem 10 statement; §8 (p. 8, page image); §9 | §5–§7 proofs, Algorithm 1 in detail, appendices; the AISTATS 2017 version |
| CMP17 | arXiv:1711.00400v1, https://arxiv.org/pdf/1711.00400 | abstract; §3 examples (Lipschitz, unimodal, combinatorial); §4 Theorem 1 and its examples; §5 OSSB, Algorithm 1, Assumptions 1–6, Theorem 2 (p. 7, page image); §6 Lemma 1 and the finite-time bound (p. 7); Appendix A opening | proofs beyond Appendix A opening; §7 |
| DSK20 | arXiv:2007.00969v1, https://arxiv.org/pdf/2007.00969 | abstract; §1 (contributions, related work on OSSB and forced exploration); Assumption 1; §2.1 Theorem 1; §2.2 Lemma 1, Theorem 2; Assumption 2; §2.5 Theorem 3; §3 list of compared algorithms; §4 Open Questions | appendices (Assumption 7), proofs |
| CP14 | arXiv:1405.5096v1, https://arxiv.org/pdf/1405.5096 | §3 model and unimodal structure (p. 3, page image); §4.1 Theorem 4.1; §4.2 OSUB (p. 4, page image); §4.3 Theorem 4.2, Lemma 4.3, Corollary 4.4 (p. 5, page image) | §5 non-stationary; proofs |
| JZ20 | arXiv:2006.08754v2, https://arxiv.org/pdf/2006.08754 | abstract; §1 (pp. 1–2, footnotes); §2 opening; §4 Theorem 1 and discussion, "Cheating code" example; §5 Theorem 2 (informal); §6; appendix paragraphs "worst-case regret" and "Future work" | CROP's definition (§3) in detail; formal Theorem 2 and all proofs |
| KLVS21 | arXiv:2011.05944v4 (COLT 2021 version), https://arxiv.org/pdf/2011.05944 | abstract; §1 related work; Theorem 1 (citing GL97, CMP17); (3); Theorem 2 statement; Theorem 5 statement and the remarks after it | Algorithm 1 in detail, proofs |
| AJK21 | arXiv:2102.03734v1 (dated 9 Feb 2021), https://arxiv.org/pdf/2102.03734 | abstract; §1; §2 (3)–(4); §3 Algorithm 1, (5); §3.1 Theorem 1, Corollary 2, Theorem 3; §3.2 Proposition 4 | §3.3–§5, appendices (Lemma 10) |
| RH20 | PMLR 117:1–50 (ALT 2020), https://proceedings.mlr.press/v117/riou20a/riou20a.pdf | abstract; §3 discussion of Non-parametric TS, Remarks 2–3, Algorithm 3; §4 Theorems 4–5, start of Lemma 6 | §2, Algorithms 1–2 in detail, proofs |
| KCG16 | JMLR 17 (2016) 1–42, https://jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf | §1 contributions paragraph; §2 opening, Lemma 1, start of Remark 2 | everything else |
| BCL13 | arXiv:1209.1727v1 (8 Sep 2012), https://arxiv.org/pdf/1209.1727 | abstract; Theorem 1 (truncated-mean Robust-UCB) and comments; Theorem 2 statement and start of proof | the published IEEE version; Assumption 1 and Proposition 1 in detail; other estimators |
| L17 | arXiv:1703.08937v1 (27 Mar 2017), https://arxiv.org/pdf/1703.08937 | abstract; §1 Table 1, Assumption 1, Theorem 2 (p. 2, page image); Theorem 7, Remark 8; §4 Summary | §2 algorithm, §3 Theorem 9, proofs |
| JXSXG21 | arXiv:2003.01803v3 (1 Oct 2020), https://arxiv.org/pdf/2003.01803 | abstract; §3.2 (2)–(4); §4.1 Theorems 1–3 and comments; §4.2 Algorithm 2, (8), Theorem 4, Remark 2; §7 | proofs; the venue (to be checked) |
| GKL16 | arXiv:1605.08988v2 (NIPS 2016), https://arxiv.org/pdf/1605.08988 | abstract; §1; §2 (p. 3, page image: definitions, table); Theorems 3–4 statements | other theorems, proofs |
| SAE13 | JMLR 14 (2013) 187–207, https://jmlr.org/papers/volume14/salomon13a/salomon13a.pdf | abstract; Definition 5 and the paragraph before it; Theorem 6; Theorem 8 and the following paragraph | §3, definition of UCB($\rho$), Theorem 4, proofs |
| AMS09 | author's version, https://sites.ualberta.ca/~szepesva/papers/ucbtuned-journal.pdf | abstract; §1 overview (pp. ~4–5, including the conjecture on the horizon); Theorem 10 and footnote 5; Theorem 13 statement (Appendix A.1) | everything else; the journal version's page numbers |
| LS | free online edition, https://tor-lattimore.com/downloads/book/book.pdf (states that its page numbers differ from the print edition) | §9.2; §9.3 Notes 1–3; §15.1 Lemma 15.1 statement; §16.1 Definition 16.1, Theorem 16.2 and the start of its proof; §16.2 Lemma 16.3, Theorem 16.4 and the start of its proof; §16.3 Note 3; §16.4; Exercise 16.4; remark after Exercise 19.5; §25.1 Theorem 25.1, Corollary 25.2, Theorem 25.3; §25.2; §25.3 Notes 1–2; §25.4; §36.5 Notes 1–2; §36.6 | everything else |

## Works cited without being read (marked "(to be checked)" in KNOWN.md)

| Key | Why not read | How it is cited |
|---|---|---|
| LR85 | ScienceDirect returned HTTP 403 | only as "original of K1", through [LS, Theorem 16.2] and [GMS19] |
| BK96 | not attempted after LR85's refusal (same publisher) | idem; its condition (A3) only through [CHK18] |
| GL97 | SIAM, not attempted | only as the result [CMP17, Theorem 1] relies on |
| HT10 | not fetched | only through [HT15, Proposition 1] |

Works seen only in other papers' reference lists or in web-search snippets (not cited as sources
of results): Degenne–Perchet 2016, Garivier 2013, Magureanu–Combes–Proutière 2014, Cowan–Katehakis
2015, Lee–Chiang–Sugiyama (AAAI 2024, a follow-up of HT14 found by a search: to be read before
working on D10c).

## Where the metadata of `literature/bibliography.json` comes from (new entries)

- Read from the PDF header: HT15 (JMLR 16, 3721–3756), L18 (JMLR 19, 1–32), KCG16 (JMLR 17, 1–42),
  SAE13 (JMLR 14, 187–207), RH20 (PMLR 117, 1–50, ALT 2020, editors), KLVS21 (PMLR 134, COLT 2021,
  "vol 134:1–42" in the arXiv header), GKL16 (NIPS 2016, footer of arXiv v2), FG24 (Operations
  Research, "to appear", arXiv v8 comment).
- From reference lists of read papers: BCL13 (IEEE Trans. Inf. Theory 59(11):7711–7717, in [AJK21],
  [LS], [L17]); L17 (NeurIPS 2017, pp. 1584–1593, in [AJK21]); KKM13 (NIPS 2013, pp. 1448–1456, in
  [LS]).
- From web-search results (unchecked): GHMS22 (JMLR 23(179):1–66, 2022); CHK18 (JMLR 18(154):1–28,
  2018; DBLP gives 2017); HT14 (PMLR 33:375–383, AISTATS 2014); AJK21 (PMLR 134:26–62); SA11 (ALT
  2011, LNCS 6925, 159–173, DOI 10.1007/978-3-642-24412-4_15); AMS09 (TCS 410(19):1876–1902; DOI from
  LMLExplore's bibliography); FG24 (DOI 10.1287/opre.2023.0283, from a search snippet).
- Keys reused from LMLExplore's `scripts/literature/bibliography.json` (pinned revision `b4e0ab9`):
  KCG16, KKM13, AMS09 (same works); their LMLExplore metadata is copied, with the fields read here
  added.
- Not verified at all: the venue of JXSXG21 (entered as an arXiv preprint).

## Existing keys of `literature/bibliography.json` used, with the parts read

GMS19, CGMMS13, KKM12, AG13, HT15, MG17, LS17, CMP17, DSK20, CP14, SAE13, LS (parts in the table
above); LR85, BK96, GL97, HT10 (not read). Observed identifiers for existing entries that lack them:
CGMMS13 arXiv:1210.1136; KKM12 arXiv:1205.4217; LS17 arXiv:1610.04491; CMP17 arXiv:1711.00400;
DSK20 arXiv:2007.00969; CP14 arXiv:1405.5096; MG17 arXiv:1702.07211 (the arXiv header of MG17 also
prints "Journal of Machine Learning Research 1–15, 2017 / Algorithmic Learning Theory 2017", the PMLR
template of ALT).

## Works read for sections G–L (2026-12-01)

Readers: six agents (Claude Opus 5.5), 2026-12-01, one per section of the roadmap; method as above (arXiv abstract and PDF, text extracted, theorem statements read; garbled displays marked in KNOWN.md). These works are not yet entries of `literature/bibliography.json` unless their key already was.

### Section G. Structured bandits with infinitely many arms, generalized linear, kernel and Lipschitz bandits

| Key | Full reference (authors, title, venue, year) | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| DHK08 | V. Dani, T. P. Hayes, S. M. Kakade, "Stochastic Linear Optimization under Bandit Feedback", COLT 2008 | https://www.learningtheory.org/colt2008/papers/80-Dani.pdf | Abstract, §3.2 (gap definition, Theorem 1), §3.3 (Theorem 3 and the construction $D_n$) | Proofs (§4–5), Theorem 2 in detail |
| AYPS11 | Y. Abbasi-Yadkori, D. Pál, C. Szepesvári, "Improved Algorithms for Linear Stochastic Bandits", NeurIPS 2011 | https://papers.nips.cc/paper_files/paper/2011/file/e1d5be1c7f2f456670de3d53c7b54f4a-Paper.pdf | Abstract, §1–2 (comparison with DHK08), §5.2 Theorem 5 (display garbled in extraction) | Proofs, appendix, Theorems 1–4 in detail |
| RT10 | P. Rusmevichientong, J. N. Tsitsiklis, "Linearly Parameterized Bandits", Math. Oper. Res. 2010 | arXiv:0812.3465v2, https://arxiv.org/abs/0812.3465 | Abstract, §1 (Table of results), §2 Theorem 2.1, §3 (SBAR definition, Theorem 3.1), §4 Theorems 4.1–4.2 | Proofs (§2.1, §3.1, App. A–B); journal version not compared |
| ZHC25 | R. Zhang, H. Hadiji, R. Combes, "Linear Bandits on Ellipsoids: Minimax Optimal Algorithms", COLT 2025 (PMLR 291) | arXiv:2502.17175v2 (6 Nov 2026), https://arxiv.org/abs/2502.17175 | Abstract, §1.1–1.2, §2 (Theorem 2.1 and proof start), §3 Theorems 3.1–3.2, Corollary 3.1, §5 | Appendices A–B proofs, experiments |
| BGCG23 | D. Banerjee, A. Ghosh, S. R. Chowdhury, A. Gopalan, "Exploration in Linear Bandits with Rich Action Sets and its Implications for Inference", AISTATS 2023 | arXiv:2207.11597v3, https://arxiv.org/abs/2207.11597 | Abstract, §2 (Definition 2.1, Theorem 2.2, comparisons), §3.1 (Definition 3.1, Theorem 3.3, Remarks 3.2, 3.4) | Proofs (§7–8), §4–6 applications; footnote on the quantifier of the $O(\sqrt n)$ assumption only partly |
| WF23 | A. Wagenmaker, D. J. Foster, "Instance-Optimality in Interactive Decision Making: Toward a Non-Asymptotic Theory", COLT 2023 | arXiv:2304.12466v1, https://arxiv.org/abs/2304.12466 | §1 (Proposition 1.1, Theorems 1.1–1.3, Remarks 1.1–1.4), §2.1 assumption names, Remark 2.2, §2.6 Examples 2.4–2.5, Propositions 2.4, 2.6, Corollaries 2.3, 2.4, related work (Appendix A paragraph) | Formal Theorems 2.1, 2.2, 3.1, 3.2 and all proofs; Proposition D.2 |
| AFC21 | M. Abeille, L. Faury, C. Calauzènes, "Instance-Wise Minimax-Optimal Algorithms for Logistic Bandits", AISTATS 2021 | arXiv:2010.12642v2, https://arxiv.org/abs/2010.12642 | Abstract, §1–2 (open questions), §4 Theorems 1–3 and discussion, §6, Appendix D (Theorem 2 restated, Corollary 2) | Proofs of Theorems 1, 3; Appendix B–C |
| SJ22 | S. Shekhar, T. Javidi, "Instance-Dependent Regret Analysis of Kernelized Bandits", ICML 2022 | arXiv:2203.06297v1, https://arxiv.org/abs/2203.06297 | Abstract, §1, §3 (Definitions 2–3, Remark 1, Theorem 1, Remarks 2–3, Corollary 1), §4 Definition 8 and Theorem 2, §6 future work | Proofs (App. B–E), Proposition 1–2 in detail, Proposition 5 statement only by title |
| L23 | T. Lattimore, "A Lower Bound for Linear and Kernel Regression with Adaptive Covariates", COLT 2023 (PMLR 195) | https://proceedings.mlr.press/v195/lattimore23b/lattimore23b.pdf | Abstract, §1 (including the remark on LS17 Theorem 8), Theorem 1 statement, Theorems 3–4, Corollary 5, §5 opening | Proofs, §6 experiments, Theorem 6 |
| KSU19 | R. Kleinberg, A. Slivkins, E. Upfal, "Bandits and Experts in Metric Spaces" (merged version of STOC 2008 and SODA 2010; J. ACM 2019, venue to be checked) | arXiv:1312.1277v4, https://arxiv.org/abs/1312.1277 | Abstract, §1.1–1.4 (Theorems 1.1–1.8, Table 1, tractability definition), §9 Conclusions | All proofs (§3–8), experts part beyond Theorems 1.9–1.13 titles |
| BMSS11 | S. Bubeck, R. Munos, G. Stoltz, C. Szepesvári, "X-Armed Bandits", JMLR 2011 | arXiv:1001.4475v2, https://arxiv.org/abs/1001.4475 | Abstract, §4.1 assumptions (names), Definition 5, Example 3, Theorem 6, Theorems 12–13 | Proofs (App. A), §5 discussion, Theorems 8–10 |
| MCP14 | S. Magureanu, R. Combes, A. Proutière, "Lipschitz Bandits: Regret Lower Bound and Optimal Algorithms", COLT 2014 | arXiv:1405.4758v1 (COLT format), https://arxiv.org/abs/1405.4758 | §2 model, §3 Theorem 1 and following discussion, §4 Algorithm 1, §5 Theorem 2, Assumption 1, Theorem 3, §7 continuous arms, §8 | Proofs (App. A–C), Theorems 4–5, contextual extension |
| PP26 | M. Potfer, V. Perchet, "Instance-dependent Stochastic Lipschitz bandit", arXiv preprint 2026 | arXiv:2605.29748v2 (23 Oct 2026), https://arxiv.org/abs/2605.29748 | Abstract, §1, §2.3–2.5 (Assumption 3, Theorem 1, Remark 1, Lemma 2, Corollary 1), §4, Appendix E Theorem 3 and Remark 7, Appendix F.1 (restated SJ22 lower bound) | Algorithms 1–2 in detail, proofs (App. B), §3 experts |
| KLVS21 | (existing key) Kirschner, Lattimore, Vernade, Szepesvári, "Asymptotically Optimal Information-Directed Sampling", COLT 2021 | PMLR 134 version (arXiv:2011.05944), https://arxiv.org/abs/2011.05944 | Theorem 5 and the paragraph after it; Appendix B.4 end of the proof sketch (choice $\varepsilon = \log(n)^{-2/3}$; garbled extraction) | Everything else for this review (K31 covers the rest) |
| HLS15 | M. K. Hanawal, A. Leshem, V. Saligrama, "Algorithms for Linear Bandits on Polyhedral Sets", arXiv preprint 2015 | arXiv:1509.07927v1, https://arxiv.org/abs/1509.07927 | Abstract, §3.1 Theorem 1 and its proof sketch, Theorem 4 statement | Proofs, experiments; publication status not checked. Not used for an entry (see D21) |

Search results seen but not read (not cited above): Ochoa Rivera–Tewari 2024 (pure exploration in
logistic bandits, arXiv:2410.20640); Tirinzoni et al. 2020 (primal-dual for contextual linear bandits,
arXiv:2010.12247, section H); Balsubramani 2026 (arXiv:2610.42133, abstract only: finite-arm
information ledger, no second-order or continuous-action result).

### Section H. Contextual bandits with stochastic contexts

| Key | Full reference | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| HLS20 | B. Hao, T. Lattimore, Cs. Szepesvári, *Adaptive Exploration in Linear Contextual Bandit*, AISTATS 2020 (PMLR 108) | arXiv v2, https://arxiv.org/pdf/1910.06996v2 | abstract, Sections 1–4 (Definition 3.1, Lemma 3.2, Theorem 3.3, Remarks 3.4–3.8, Example 3.7, Theorem 3.9, Algorithm 1, Definition 4.1, Theorem 4.3, Remark 4.4), Sections 5.2–5.3, 6 | appendices (proofs of Lemma 3.2, Theorems 3.9, 4.3) |
| TPRL20 | A. Tirinzoni, M. Pirotta, M. Restelli, A. Lazaric, *An Asymptotically Optimal Primal-Dual Incremental Algorithm for Contextual Linear Bandits*, NeurIPS 2020 | arXiv v2, https://arxiv.org/pdf/2010.12247v2 (formula fragments of Theorem 3 checked on https://arxiv.org/html/2010.12247) | abstract, Sections 1–5 (Assumption 1, Theorem 1, Proposition 1, $(P_z)$, Lemma 1, Section 4 description, Assumption 2, Theorems 2–3 and discussion), Section 7 | appendices B–K (proofs) |
| PTRL21 | M. Papini, A. Tirinzoni, M. Restelli, A. Lazaric, M. Pirotta, *Leveraging Good Representations in Linear Contextual Bandits*, ICML 2021 (PMLR 139) | arXiv v1, https://arxiv.org/pdf/2104.03781v1 | abstract, Section 3 (Table 2, Lemma 1), Section 4 (Lemma 2, Assumption 1, Theorem 1, Proposition 2, Lemma 3), App. C.5 (Proposition 7 statement and start of proof) | Section 5 (LEADER), other proofs |
| GZ09 | A. Goldenshluger, A. Zeevi, *Woodroofe's One-Armed Bandit Problem Revisited*, Ann. Appl. Probab. 19(4):1603–1633, 2009 | arXiv v1, https://arxiv.org/pdf/0909.0119 | abstract, Sections 2–3 (model, Definitions, Theorems 1–4, Remarks 1–3, Section 3.4) | Section 5 (proofs) |
| BBK21 | H. Bastani, M. Bayati, K. Khosravi, *Mostly Exploration-Free Algorithms for Contextual Bandits*, Management Science (2021; published version not checked) | arXiv v8, https://arxiv.org/pdf/1704.09011v8 | abstract, Section 2.1 (Assumptions 1–3, Definition 2, Remarks 1–2), Theorem 1 statement, Assumption 4 and Theorem 2 statement (first lines) | Theorems 3–4 in full, proofs, Section 2.2 |
| LYN21 | K. Li, Y. Yang, N. N. Narisetty, *Regret Lower Bound and Optimal Algorithm for High-Dimensional Contextual Linear Bandit*, Electron. J. Statist. 15:5652–5695, 2021 | arXiv v1, https://arxiv.org/pdf/2109.11612 | abstract, Section 2.1 (Assumption 1), Section 2.2 (Theorem 1 and discussion), Section 3.4 (comparison, incl. its account of GZ13) | Theorem 2 statement, proofs |
| PR13 | V. Perchet, P. Rigollet, *The Multi-Armed Bandit Problem with Covariates*, Ann. Statist. 41(2):693–721, 2013 | arXiv v3, https://arxiv.org/pdf/1110.6084v3 and https://ar5iv.labs.arxiv.org/html/1110.6084 | abstract, Section 3.2 (smoothness, margin), Theorem 5.1 and the paragraph after it | Theorems 2.1, 4.1 in detail, proofs |
| FRSX20 | D. J. Foster, A. Rakhlin, D. Simchi-Levi, Y. Xu, *Instance-Dependent Complexity of Contextual Bandits and Reinforcement Learning: A Disagreement-Based Perspective*, arXiv:2010.03104, 2020 | arXiv v1, https://arxiv.org/pdf/2010.03104v1 | abstract, Section 1.1, Section 2.1 (Algorithm 1), Section 2.2 (Theorems 2.1–2.2 and discussion) | Sections 2.3–3, Theorems 2.3–2.9 in full, appendices |
| KI25 | M. Kato, S. Ito, *LC-Tsallis-INF: Generalized Best-of-Both-Worlds Linear Contextual Bandits*, AISTATS 2025 (PMLR 258) | arXiv v3, https://arxiv.org/pdf/2403.03219v3 | abstract, Section 1, Section 2 (Assumptions 2.1–2.4, Definition 2.5), Theorems 4.1, 4.3 (statements) | Theorems 4.2, 4.4 in full, appendices |

Seen but not used for entries (abstract only): Chu, Li, Reyzin, Schapire, *Contextual Bandits with
Linear Payoff Functions*, AISTATS 2011 (adversarial contexts, $\tilde O(\sqrt{Td})$ and $\Omega(\sqrt{Td})$;
https://proceedings.mlr.press/v15/chu11a/chu11a.pdf, abstract and Theorem 2 line only); Kannan et al.,
arXiv:1801.03423 (smoothed greedy; abstract); Wu, Yang, Shen, arXiv:2003.02681 (constant regret of
LinUCB-d under diverse contexts; abstract); Zhao et al., arXiv:2408.09655 (nonparametric, unbounded
contexts; abstract); Hao, Lattimore, Qin, *Contextual Information-Directed Sampling*, ICML 2022
(Bayesian; abstract via search snippet). Not obtained: Goldenshluger, Zeevi, *A Linear Response
Bandit Problem*, Stochastic Systems 3(1), 2013 (GZ13; download blocked; cited only through BBK21 and
LYN21, marked "to be checked"). No 2023–2026 work giving an instance-dependent constant or a second
order for contextual bandits with stochastic contexts was found (searches on arXiv/Google, 2026-12-01).

### Section I. Pure exploration

| Key | Full reference (authors, title, venue, year) | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| GK16 (existing) | A. Garivier, E. Kaufmann, Optimal Best Arm Identification with Fixed Confidence, COLT 2016 | arXiv v2, https://arxiv.org/pdf/1602.04589 | Sections 2–5, 7; Theorems 1, 10, 14; Propositions 12–13; Remark 2 | appendix proofs (C, D) |
| KCG16 (existing) | E. Kaufmann, O. Cappé, A. Garivier, On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models, JMLR 17, 2016 | https://arxiv.org/pdf/1407.4443 (JMLR version text) | Sections 1.1–1.2, 5.1–5.2; Theorems 12–14, 16 | Sections 2–4 (fixed confidence), proofs |
| DKM19 | R. Degenne, W. M. Koolen, P. Ménard, Non-Asymptotic Pure Exploration by Solving Games, NeurIPS 2019 | arXiv v1, https://arxiv.org/pdf/1906.10431 | abstract, Sections 1–3, Assumptions 1–2, Theorems 1–2, Lemmas 2 and 4 | appendices (constants of $C_\mu$, $h$) |
| WTP21 | P.-A. Wang, R.-C. Tzeng, A. Proutiere, Fast Pure Exploration via Frank-Wolfe, NeurIPS 2021 | https://papers.nips.cc/paper_files/paper/2021/file/2dffbc474aa176b6dc957938c15d0c8b-Paper.pdf | Section 4.3, Theorems 1–2, Assumption 3 | appendices (definition of $\psi$, $c_1,c_2$) |
| BGK22 | A. Barrier, A. Garivier, T. Kocák, A Non-asymptotic Approach to Best-Arm Identification for Gaussian Bandits, AISTATS 2022 (PMLR 151) | arXiv v2, https://arxiv.org/pdf/2105.12978 | abstract, Section 1, Theorems 5–6 | exponent in (6) (garbled), proofs |
| JD23 | M. Jourdan, R. Degenne, Non-Asymptotic Analysis of a UCB-based Top Two Algorithm, NeurIPS 2023 | arXiv v3, https://arxiv.org/pdf/2210.05431 | abstract, Sections 1–2.1, 5, Theorems 2.3–2.4, Table 1 | Section 3 onwards, appendices |
| SJR17 | M. Simchowitz, K. Jamieson, B. Recht, The Simulator: Understanding Adaptive Sampling in the Moderate-Confidence Regime, COLT 2017 | arXiv v2, https://arxiv.org/pdf/1702.05186 | abstract, Section 2, Theorems 1–2 | Theorem 3 (LUCB++), Sections 5–6, appendices |
| YZZ26 | J. Yao, J. Zhao, X. Zhou, Gap Entropy and Almost Instance-Wise Optimal Best-Arm Identification, arXiv 2609.13703, 2026 (preprint) | arXiv v1, https://arxiv.org/pdf/2609.13703 | abstract, Sections 1–2.3, Theorems 2.1–2.2, start of Section 5 | proofs, Lean files |
| CL16 | A. Carpentier, A. Locatelli, Tight (Lower) Bounds for the Fixed Budget Best Arm Identification Bandit Problem, COLT 2016 (JMLR W&CP 49) | https://arxiv.org/pdf/1605.09004 | Sections 3–4.1, Theorem 1 | Section 4.2 (Theorem 2), proofs |
| Qin22 | C. Qin, Open Problem: Optimal Best Arm Identification with Fixed Budget, COLT 2022 (PMLR 178) | arXiv v1 (camera-ready), https://arxiv.org/pdf/2303.00950 | Sections 3–5 | — |
| AKKMQ21 | K. Ariu, M. Kato, J. Komiyama, K. McAlinn, C. Qin, Policy Choice and Best Arm Identification: Asymptotic Analysis of Exploration Sampling, arXiv 2109.08229, 2021 | arXiv v5, https://arxiv.org/pdf/2109.08229 | abstract, Section 3 (counterexample, Theorem 3.1) | Section 4, appendices |
| Deg23 | R. Degenne, On the Existence of a Complexity in Fixed Budget Bandit Identification, COLT 2023 (PMLR 195) | arXiv v2, https://arxiv.org/pdf/2303.09468 | abstract, Sections 1–2, 3 (statement of Theorem 3, Corollary 4), 4, 5, 6; Theorems 1, 5–8, 10 | appendices (proofs) |
| Gol26 | M. Goldberger, Fundamental Limitations of Fixed-Budget Best-Arm Identification, arXiv 2607.11635, 2026 (preprint) | arXiv v1, https://arxiv.org/pdf/2607.11635 | abstract, Sections 1–2, statements of Theorems 2–3, Definition 2, Lemma 3, Section 5 | proofs of Theorems 2–3 |
| WAP24 | P.-A. Wang, K. Ariu, A. Proutiere, On Universally Optimal Algorithms for A/B Testing, ICML 2024 | arXiv v4, https://arxiv.org/pdf/2308.12000 | abstract, Sections 1–3, 5 (Theorem 5.2), 6.1 | Section 4 (Theorem 4.1 proof), appendices |
| IQW25 | G. Imbens, C. Qin, S. Wager, Admissibility of Completely Randomized Trials: A Large-Deviation Approach, arXiv 2506.05329, 2025 (EC'25 abstract) | arXiv v1, https://arxiv.org/pdf/2506.05329 | abstract, Sections 1–3 (Definitions 1–2, Assumption 1, Proposition 1, Theorem 5) | Sections 4 onwards, proofs |
| KTH22 | J. Komiyama, T. Tsuchiya, J. Honda, Minimax Optimal Algorithms for Fixed-Budget Best Arm Identification, NeurIPS 2022 | arXiv v3, https://arxiv.org/pdf/2206.04646 | abstract, Sections 1–2.4 (Theorems 1, 7, Remarks 4–5) | Theorems 2–6, appendices |
| (not used) | P.-A. Wang, R.-C. Tzeng, A. Proutiere, Best Arm Identification with Fixed Budget: A Large Deviation Perspective, NeurIPS 2023 | arXiv v2, https://arxiv.org/pdf/2312.12137 | abstract only | theorems (Continuous Rejects) |
| (not used) | K. Balagopalan et al., Fixed Budget is No Harder Than Fixed Confidence in Best-Arm Identification up to Logarithmic Factors, ICML 2026 | arXiv v3, https://arxiv.org/pdf/2602.03972 | abstract only | everything else |
| (not read) | J.-Y. Audibert, S. Bubeck, R. Munos, Best Arm Identification in Multi-Armed Bandits, COLT 2010 (Successive Rejects) | HAL PDF refused automated download | — | all; its bounds are only quoted through [KCG16, Section 1.1], [Deg23], [Gol26] |

New keys to add to `literature/bibliography.json`: DKM19, WTP21, BGK22, JD23, SJR17, YZZ26, CL16,
Qin22, AKKMQ21, Deg23, Gol26, WAP24, IQW25, KTH22. GK16 and KCG16 already exist.

### Section J. Bayesian criteria

| Key | Full reference | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| Lai87 | T. L. Lai, *Adaptive treatment allocation and the multi-armed bandit problem*, Ann. Statist. 15(3):1091–1114, 1987 | JSTOR scan, local copy `Recherche-Bandits/SecondOrdre/litterature/pdf/Lai87_AoS.pdf` (doi 10.1214/aos/1176350495) | pp. 1091–1095 (Section 1, Section 2 to Lemma 1), pp. 1097–1098 ((2.25)–(2.34), class $\mathscr C$, start of Section 3), pp. 1100–1102 (Lemma 2, Theorem 3, Example 2, proof of Theorem 3(i) start) | pp. 1096, 1099, 1103–1114 (Section 4 proof of 3(ii), simulations, Gittins discussion) |
| LS | T. Lattimore, Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 | https://tor-lattimore.com/downloads/book/book.pdf | Section 35.1 (Theorem 35.1 and remark), 35.4.2 (Theorem 35.9 statement, Example 35.8), 35.6 Notes 1–10, 35.7; Theorem 36.1, 36.5 statements; 36.5 Notes 1–8 | all proofs; Exercises |
| MRT09 | A. J. Mersereau, P. Rusmevichientong, J. N. Tsitsiklis, *A structured multiarmed bandit problem and the greedy policy*, IEEE Trans. Automat. Control, 2009 (venue from memory, not verified on the publisher page) | http://faculty.marshall.usc.edu/Paat-Rusmevichientong/psfiles/structuredBandit.pdf | Abstract, Section 1 (setting, definitions of regret and risk, overview), Theorem 3.2 and discussion | proofs, Sections 2, 3.1–4 |
| BL13 | S. Bubeck, C.-Y. Liu, *Prior-free and prior-dependent regret bounds for Thompson sampling*, NeurIPS 2013 | https://arxiv.org/abs/1304.5758 (v2) | Abstract, Section 1, Theorem 1 and remark, Theorem 2 statement (constant garbled), Theorem 3 header | proofs |
| RV14 | D. Russo, B. Van Roy, *Learning to optimize via posterior sampling*, Math. Oper. Res., 2014 (volume not verified) | https://arxiv.org/abs/1301.2609 (v5) | Section 4: Propositions 1–2 with the proof of Proposition 1 | other sections |
| RV16 | D. Russo, B. Van Roy, *An information-theoretic analysis of Thompson sampling*, JMLR 17, 2016 | https://arxiv.org/abs/1403.5341 (v2) | Abstract, Section 5 (definition of the information ratio, Proposition 1), Section 6.3 (Proposition 3), Proposition 4 header | Propositions 5–6, appendices |
| L16 | T. Lattimore, *Regret analysis of the finite-horizon Gittins index strategy for multi-armed bandits*, COLT 2016, PMLR 49 | https://arxiv.org/abs/1511.06014 (v3) | Abstract, Section 1, Section 2 (definition (5), Theorem 1), Theorem 5, Theorem 12, Section 4 (Discussion, open problems), Appendix A with Theorem 13 statement | proofs (Appendices B–L) |
| K18 | E. Kaufmann, *On Bayesian index policies for sequential resource allocation*, Ann. Statist., 2018 (volume not verified) | https://arxiv.org/abs/1601.01190 (v3) | Abstract, Section 3 (index (8), Assumption 2, Theorem 3), Sections 4.2–4.4 (Definition 9, Theorem 10), Section 5.2, Section 6 | proofs, Theorem 8 details, Appendix D (incl. D.4 computation of $(K-1)/(K+1)$) |
| GF16 | E. Gutin, V. F. Farias, *Optimistic Gittins indices*, NIPS 2016 | http://web.mit.edu/~vivekf/www/papers/OptGittins.pdf | Abstract, Section 1, Section 3 end (OGI algorithm), Section 4 Theorem 1 and remarks | proofs, experiments |
| AKKC23 | A. Atsidakou, B. Kveton, S. Katariya, C. Caramanis, S. Sanghavi, *Finite-time logarithmic Bayes regret upper bounds*, NeurIPS 2023 | https://arxiv.org/abs/2306.09136 (v3, 22 Jan 2024) | Abstract, Sections 1–3, Section 4 (Theorem 1, Corollary 2, Lemma 3, Theorems 4–5), Section 5.1 | Theorem 6 (linear), proofs, Appendix B |
| Adu25 | K. Adusumilli, *Risk and optimal policies in bandit experiments*, Econometrica, 2025 (doi 10.3982/ECTA21075) | https://arxiv.org/abs/2112.06363 (v16, 3 May 2025) | Abstract, Sections 2.1–2.3 (setting, PDE (2.7), comparison with TS), Theorem 4, Theorem 6 statements | proofs, Sections 4–7 beyond statements, appendices |

Searched but not used: Bubeck–Sellke, *First-order Bayesian regret analysis of Thompson sampling*
(arXiv 1902.00681; adversarial/combinatorial, abstract only); Kobzar–Kohn (arXiv 2202.05767, minimax,
not Bayesian; abstract only); Liu–Wang–Kuhn–Wiesemann, *Multi-armed Bernoulli bandits via minimax
single-arm stopping* (arXiv 2609.22690, 2026; minimax index from single-arm stopping, abstract only:
belongs to D19 rather than J). Gittins (1979), Chernoff–Ray (1965), Berry–Fristedt (1985), Bradt et al.
(1956) were not read (cited through LS, L16 and Lai87). No 2024–2026 work on the second-order term of
the Bayes risk, on a finite-time Bayes risk lower bound, or on a proof that TS attains Lai's constant was
found (three targeted searches).

### Section K. Non-stationary stochastic rewards

All PDFs were downloaded on 2026-12-01 and read as text extracted with `pdftotext -layout`.

| Key | Full reference (authors, title, venue, year) | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| GM11 | A. Garivier, E. Moulines, "On Upper-Confidence Bound Policies for Switching Bandit Problems", ALT 2011, LNCS, pp. 174–188 (arXiv title: "... for Non-Stationary Bandit Problems") | arXiv v1, 22 May 2008, https://arxiv.org/pdf/0805.3415 | Abstract, Section 1 (D-UCB, SW-UCB), Theorem 1 and Remarks 2–6, Theorem 7 and Remarks 8–12, Section 4 (Theorem 13 with proof, Corollary 14, Remarks 15–17) | ALT published version (theorem numbers differ: the lower bound is Theorem 3 there); proofs of Theorems 1 and 7 (Steps 2–5); appendices |
| LS | T. Lattimore, Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (existing key) | author PDF, https://tor-lattimore.com/downloads/book/book.pdf | Section 31.2 (model, eq. (31.4), Theorem 31.2 and proof), Section 31.3 notes 1–3 | Section 31.1 (Exp4 for non-stationary bandits) beyond Theorem 31.1's statement; rest of note 3 |
| BGZ19 | O. Besbes, Y. Gur, A. Zeevi, "Optimal Exploration–Exploitation in a Multi-Armed-Bandit Problem with Non-Stationary Rewards", Stochastic Systems, 2019 (extended abstract NeurIPS 2014) | arXiv v2, 6 Jun 2019, https://arxiv.org/pdf/1405.3316 | Abstract, Section 2 (eq. (1), $\mathcal L(V_T)$, minimax regret), Theorem 1 and proof idea, Rexp3, Theorem 2, Theorem 3 (statement only, via its mention), Section 5 opening and eq. (3) | Proofs (appendix), Section 4 numerics, rest of Section 5 |
| AGO19 | P. Auer, P. Gajane, R. Ortner, "Adaptively Tracking the Best Bandit Arm with an Unknown Number of Distribution Changes", COLT 2019, PMLR 99:138–158 | PMLR PDF, http://proceedings.mlr.press/v99/auer19a/auer19a.pdf | Abstract, Section 1.1 with footnote 2, Section 2 and Theorem 1, Section 2.1 opening, Remark 2, Section 5 | Algorithm details, Section 4 and appendix proofs; footnote 2 is stated without proof there |
| WL21 | C.-Y. Wei, H. Luo, "Non-stationary Reinforcement Learning without Prior Knowledge: An Optimal Black-box Approach", COLT 2021, PMLR 134:4300–4354 (venue from the reference list of HGBV25) | arXiv v3, 5 Sep 2021, https://arxiv.org/pdf/2102.05406 | Abstract, Table 1, Section 2 (definitions of $\Delta_I$, $L_I$, Assumption 1), Theorem 2 | Algorithm MASTER in detail, proofs, Sections 3–4 |
| GHV25 | A. Gerogiannis, Y.-H. Huang, V. V. Veeravalli, "Is Prior-Free Black-Box Non-Stationary Reinforcement Learning Feasible?", AISTATS 2025, PMLR 258:2692–2700 (venue from the PMLR page found by search) | arXiv v2, 21 Oct 2024, https://arxiv.org/pdf/2410.13772 | Abstract, Section 3 (tests, Theorem 1, Lemma 2, Remark 1), Theorem 2 statement | Proofs (Appendix B), experiments |
| CWKX19 | Y. Cao, Z. Wen, B. Kveton, Y. Xie, "Nearly Optimal Adaptive Procedure with Change Detection for Piecewise-Stationary Bandit", AISTATS 2019, PMLR 89 | arXiv v4, 24 Jan 2019, https://arxiv.org/pdf/1802.03692 | Abstract, Sections 3–5 (model, Algorithms 1–2, Assumption 1, Theorem 1, Corollary 1, Remark 1, Lemmas 1–4 statements) | Appendix A proofs, experiments |
| BKMS22 | L. Besson, E. Kaufmann, O.-A. Maillard, J. Seznec, "Efficient Change-Point Detection for Tackling Piecewise-Stationary Bandits", JMLR 23(77):1–40, 2022 | arXiv v2, 8 Dec 2020, https://arxiv.org/pdf/1902.01575 | Abstract, Section 1, Section 4 end (Proposition 3, footnote 3), Section 5.1 (Assumption 4, Theorem 5, Corollary 6 and discussion), Section 5.2 (proof of Corollary 6), Appendix D statements (Assumption 11, Theorem 12, Corollary 13), end of Appendix D discussion | Proof of Theorem 5 (Section 5.3), GLR analysis (Section 3), experiments; JMLR version |
| ZWVL20 | H. Zhou, L. Wang, L. R. Varshney, E.-P. Lim, "A Near-Optimal Change-Detection Based Algorithm for Piecewise-Stationary Combinatorial Semi-Bandits", AAAI 2020 (arXiv comment "Accepted by AAAI 2020") | arXiv v4, 21 Feb 2020, https://arxiv.org/pdf/1908.10402 | Theorem 4.2, Corollary 4.3, Section 5 (Theorem 5.1 and proof sketch) | Appendix B proof; exact value of $M_2$ (garbled) |
| HGBV25 | Y.-H. Huang, A. Gerogiannis, S. Bose, V. V. Veeravalli, "Detection Augmented Bandit Procedures for Piecewise Stationary MABs: A Modular Approach", preprint (submitted to IEEE Trans. Inf. Theory), 2025 | arXiv v3, 3 Nov 2025, https://arxiv.org/pdf/2501.01291 | Abstract (abs page), Section I (end), Section II (eq. (2), Theorems 1–2, open question), Theorem 3 and its discussion, Section III.C (parameter choice), Section VI, Appendix A (proofs of Theorems 1–2, eqs. (28)–(44)) | Appendix B (proof of Theorem 3), Properties 1–2 in detail, Corollaries 1–2, experiments |
| SK22 | J. Suk, S. Kpotufe, "Tracking Most Significant Arm Switches in Bandits", COLT 2022, PMLR 178:1–23 | arXiv v6, 16 Jun 2022, https://arxiv.org/pdf/2112.13838 | Abstract, Section 1 (open problem, footnote 1), Section 2 (Definition 1, Proposition 1), Section 3 (Theorem 1, Remark 1, Corollaries 1–2, Proposition 2) | Algorithm META in detail, proofs |
| AGL23 | Y. Abbasi-Yadkori, A. György, N. Lazić, "A New Look at Dynamic Regret for Non-Stationary Stochastic Bandits", JMLR 24(288):1–37, 2023 (venue from the JMLR page found by search) | arXiv v3, 8 Mar 2022, https://arxiv.org/pdf/2201.06532 | Abstract, Section 3.3 (Theorem 3.1) | Algorithm ArmSwitch, Section 4 proofs, related-work discussion of lower bounds |
| Suk24 | J. Suk, "Adaptive Smooth Non-Stationary Bandits", preprint, 2024 (no venue found) | arXiv v2, 26 Feb 2025, https://arxiv.org/pdf/2407.08654 | Abstract, Section 2.2 (Definition 2), Section 3 (Theorem 1, Remark 1), Section 6.1–6.5 (Definitions 4–5, Theorems 5–8), Section 7 (Theorem 9) | Section 4–5 (algorithm, Theorem 2 proof), all appendices |
| ZZX26 | Y. Zhang, R. Zhu, Q. Xie, "On the Peril of (Even a Little) Nonstationarity in Satisficing Regret Minimization", preprint, 2026 | arXiv v2, 25 Apr 2026, https://arxiv.org/pdf/2603.18514 | Abstract, Section 2 (model, eq. (2), Assumption 1), Section 4 (hard instances, Theorems 1–2), Theorem 3 statement | Proofs (Section 6), Section 3 framework in detail, Theorem 4 (constant regret regime) |

Found but not read (not cited above): Liu, Lee, Shroff, CUSUM-UCB, AAAI 2018 (arXiv 1711.03539;
only its flaw as reported in [BKMS22, footnote 3] is cited); Mukherjee, Maillard, "Distribution-dependent
and time-uniform bounds for piecewise i.i.d. bandits" (arXiv 1905.13159, downloaded, not read);
Seznec, Ménard, Lazaric, Valko, AISTATS 2020 (rotting bandits lower bound cited by [BKMS22]);
Krishnamurthy, Gopalan 2021 (slowly varying, "detectable gap"); Jia, Xie, Kallus, Frazier 2023
(smooth non-stationary bandits); Exp3.S [ACFS02, existing key; its $\tilde O(\sqrt{KLT})$ with known
$L$ is cited above only through [AGO19]).

### Section L. Best of both worlds and corruption

| Key | Full reference | Version read (URL) | Parts read | Not read |
|---|---|---|---|---|
| BS12 | S. Bubeck, A. Slivkins, The best of both worlds: stochastic and adversarial bandits, COLT 2012 (PMLR 23) | arXiv v1, https://arxiv.org/abs/1202.4473 (HTML https://arxiv.org/html/1202.4473) | abstract; theorem statements 1.1, 3.1, 4.2; introduction and open questions (first 100k characters of the HTML) | proofs; last 8.7k characters of the HTML |
| AC16 | P. Auer, C.-K. Chiang, An algorithm with nearly optimal pseudo-regret for both stochastic and adversarial bandits, COLT 2016 (PMLR 49) | arXiv v1, https://arxiv.org/pdf/1605.08722 | abstract, Section 2 (Theorems 1–3, Remark 4, comparison), page 5 rendered as image | proofs (Section 3, Appendix B) |
| ZS21 | J. Zimmert, Y. Seldin, Tsallis-INF: An optimal algorithm for stochastic and adversarial bandits, JMLR 2021 | arXiv v6, https://arxiv.org/pdf/1807.07623v6 | abstract, Sections 1–2, Theorem 1 and Section 4.1 (Remark 2), Section 5.1 (equation (5), Corollary 8, Remark 9), Conclusion, Appendix A | proofs (Section 7, Appendices B–D), Theorems 3–4 in detail, experiments |
| MS21 | S. Masoudian, Y. Seldin, Improved analysis of the Tsallis-INF algorithm in stochastically constrained adversarial bandits and stochastic bandits with adversarial corruptions, COLT 2021 (PMLR 134, 3330–3350) | arXiv v2, https://arxiv.org/pdf/2103.12487 | abstract, Section 4 (Theorems 3–4 with equations (5)–(8)) | proofs (Section 5, Appendix B) |
| LLWZ21 | C.-W. Lee, H. Luo, C.-Y. Wei, M. Zhang, X. Zhang, Achieving near instance-optimality and minimax-optimality in stochastic and adversarial linear bandits simultaneously, ICML 2021 (PMLR 139) | arXiv v3, https://arxiv.org/pdf/2102.05858 | abstract, Sections 1–5 statements (pages 3, 5, 6 rendered: Theorems 1, 2, 6, 7, Assumption 1), Appendix D (pages 29, 30, 32 rendered: Definition 2, Assumption 2, Theorem 27) | most proofs, Appendices B, C, E |
| LMP18 | T. Lykouris, V. Mirrokni, R. Paes Leme, Stochastic bandits robust to adversarial corruptions, STOC 2018 | arXiv v1, https://arxiv.org/pdf/1803.09353 | abstract, Section 1 (model and results), Theorem 3 (page 10 rendered), Section 4 (Theorems 4–5, page 11 rendered), Theorem 6 | proofs (Appendices) |
| GKT19 | A. Gupta, T. Koren, K. Talwar, Better algorithms for stochastic bandits with adversarial corruptions, COLT 2019 | arXiv v2, https://arxiv.org/pdf/1902.08647 | abstract, Sections 1–2, Theorem 1 and Algorithm 1, Section 5 (5.1 lower bound, 5.2, 5.3 open questions) | proofs (Section 4 details), Appendices B–C |
| Ito21 | S. Ito, On optimal robustness to adversarial corruption in online decision problems, NeurIPS 2021 (venue to be checked) | arXiv v1, https://arxiv.org/pdf/2109.10963 | abstract, Table 1, Sections 1–3 (Definition 1, Examples), Theorem 5 proof sketch, Theorem 6, Section 6 (pages 2, 4, 9 rendered) | Theorems 3–4 proofs, appendix (proof of Theorem 6) |
| WZLL24 | X. Wang, J. Zuo, X. Liu, J. C. S. Lui, M. Hajiesmaili, Stochastic bandits robust to adversarial attacks, ICLR 2025 (venue from the authors' camera-ready header, not read) | arXiv v1, https://arxiv.org/pdf/2408.08859 | abstract, Section 1, Table 1, Section 2 (model, Procedure 1), Section 3.1 (Theorem 1, Proposition 2, pages 4–5 rendered), Theorem 6 statement | Sections 5–6, Propositions 4–5 proofs, appendices |
| AMBM24 | S. Agrawal, T. Mathieu, D. Basu, O.-A. Maillard, CRIMED: lower and upper bounds on regret for bandits with unbounded stochastic corruption, ALT 2024 (PMLR 237) | arXiv v1, https://arxiv.org/pdf/2309.16563 | abstract, Sections 1–3 (pages 5, 6, 7, 10 rendered): Definition 1, Theorem 1, Lemma 1, Lemma 2, Definition 3, Algorithm 1, Theorem 2, Corollary 4 | proofs, Theorem 3 details, appendices, experiments |
| HC25 | Z. Hu, C. Chen, A near-optimal, scalable and parallelizable framework for stochastic bandits robust to adversarial corruptions and beyond, NeurIPS 2025 (per arXiv comments) | arXiv v2, https://arxiv.org/pdf/2502.07514 | abstract, Table 1, Section 2 (regret definition and conversion), Theorem 1 statement | Theorems 2–6, proofs |
| ZM24 | J. Zimmert, T. V. Marinov, Incentive-compatible bandits: importance weighting no more, preprint 2024 | arXiv v1, https://arxiv.org/pdf/2405.06480 | abstract, Section 5 (Theorems 3–4 statements) | proofs, Sections 2–4 |
| Zha26 | M. Zhang, Achieving minimax-optimal first-order and best-of-both-worlds regret simultaneously in multi-armed bandits, preprint 2026 | arXiv v1, https://arxiv.org/pdf/2610.39457 | abstract, introduction, statement list (Theorems 3.1, 4.1) | proofs; Theorem 4.1 constants not checked |
| JLL23 (not cited in an entry) | T. Jin, J. Liu, H. Luo, Improved best-of-both-worlds guarantees for multi-armed bandits: FTRL with general regularizers and multiple optimal arms, NeurIPS 2023 (venue to be checked) | arXiv v2, https://arxiv.org/pdf/2302.13534 | abstract only (order-level results, no constant discussed) | everything else |

Searched and not found: a best-of-both-worlds algorithm with the Lai–Robbins or $\mathcal K_{\inf}$
constant in the stochastic regime, or a lower bound separating the two for pseudo-regret (web
searches 2026-12-01, several phrasings). Not reviewed: Seldin–Slivkins 2014 (EXP3++), Seldin–Lugosi
2017, Wei–Luo 2018, Ito 2021 (COLT, hybrid bounds), Dann–Wei–Zimmert 2023 (black-box BOBW),
Basu–Maillard–Mathieu (COLT 2022 / TMLR 2024, HuberUCB; superseded for the constant by AMBM24).
None of the keys above is in `literature/bibliography.json`; they are new.
