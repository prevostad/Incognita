# Dossier of P010-deterministic-vs-adaptive-sources, version 2

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml): **C4** (deterministic sizes against size rules, from
  P003v1 `oq:deterministic`). C4 asks: "Then $\mathcal C_L\subset\mathcal C^{\rm game}_L\subset\mathcal C^{\rm det}_L$.
  Is either inclusion strict: is there a transfer learner, consistent for every deterministic
  sequence of sizes, that fails against an adaptive strategy, for instance one that keeps sampling
  the source of the optimal arm until its empirical mean looks low?" `thm:main` (c) answers yes for
  the second inclusion (hence also $\mathcal C_L\subsetneq\mathcal C^{\rm det}_L$), for every
  $K\ge2$ and $L\in(0,1)^K$, with consistency kept on the closed set $\mathcal P_L$ (item (b) needs
  only $\mu_k\le\mu'_k+L_k$, equality included), as C4 requires.
- What the item asks that the paper does not give: the first inclusion
  ($\mathcal C_L$ vs $\mathcal C^{\rm game}_L$) is not decided (`oq:game-vs-rules`). The separating
  learner reads the order of its source values (last block); C4's hint, a learner whose confidence
  bounds are not uniform in the sample size through the empirical mean, is discussed in
  `oq:natural`: a mean-based cap seems not to separate (see the notebook, dead end 1). Said in the
  Scope paragraph.
- The owner's answer of 2026-12-10 (to the scope referee's question in round 1): this paper does
  **not** close C4. C4 stays open for natural learners, those that use their source samples only
  through empirical means or empirical laws (MIN-UCB of CL24, KL-UCB-Transfer). P010 answers the
  second inclusion only for a purpose-built learner; the paragraph "Natural learners" after
  `thm:main` says so, and
  `oq:natural` is stated precisely (which learners: natural ones, with MIN-UCB parametrised by
  $V=L$, $\delta_t=1/(2Kt^2)$; which strategies: all size rules, and prior bandit games) so that it
  can become a candidate direction once P010 is accepted.
- Acceptance criteria of the roadmap:
  1. Source model, drift condition, class, criterion: stated in `def:classes` and `thm:main`
     (deterministic sizes vs prior bandit games over $T'(T)$ rounds; two-sided closed drift set
     $\mathcal P_L$ of P003; the class of P003/PMRM26 §4.2; $\mathbb E N_a(T)$). Met.
  2. Closest known: P003 `oq:deterministic`; compared in Section 2. Met.
  3. Explicit (target, source, size strategy): `thm:main` (c) and `ex:instance`. Met.
  4. A lower bound states its class; an upper bound defines its algorithm: `def:bcucb` and
     Algorithm 1 define BC-UCB completely. Met.
- Conventions: those of P003 (two-sided closed drift set $\mathcal P_L$, size rules, learner that
  knows $L$, $K$ and not $T$). The theorem assumes $L\in(0,1)^K$, as C4 does.

## Closest known

- **INC-P003** (`oq:deterministic`, `def:consistency`, `lem:prior-game`, `prop:stopped-games`): states
  the inclusions without proof of strictness. Attempt: the divergence decomposition `thm:main` of
  P003 sees the strategy only through $\mathbb E N'_k$, so it cannot separate (P003 says so).
  `lem:prior-game` (b) is used for item (a); `prop:stopped-games` concerns size rules vs stopped
  games and does not give a learner.
- **K2, K7** (PMRM26 lower bound and its non-tightness): statements about learners of $\mathcal C_L$
  (K2) and a lower bound for random sizes (K7(a)); neither compares classes. K7(b) ("a learner
  consistent for every $L$ is in $\mathcal C_{\mathbf 1}$") is about the parameter $L$, not the set
  of strategies.
- **K1 / PMM25**: class defined with deterministic sizes (Gaussian). Our result shows that this
  class, transposed to $[0,1]$, is strictly larger than PMRM26's.
- **INC-P008** `thm:main`: lower bound over $\mathcal C_L$ (four drift sets), for size rules with
  finite expected sizes. Not a comparison of classes.
- **K3/K8 (KL-UCB-Transfer)**: belongs to $\mathcal C_L$ by K3 (logarithmic bound for every source
  strategy); it is not a separating learner.
- **CL24** (Cheung–Lyu, MIN-UCB; v2 numbering: §2.1 (4), §4 Algorithm 1, Corollary 1, Definition 3,
  Theorem 3). Offline sizes $T_{\mathrm S}(a)$ fixed in advance, a valid bias bound $V$ (our $L$),
  1-sub-Gaussian laws. MIN-UCB takes the minimum of the online UCB and a pooled warm-start UCB
  corrected by $V$: the structure of BC-UCB's index (credited in Section 2 and in the appendix of
  sources). Its lower bound (Theorem 3) is over $(C,p)$-consistent policies on Gaussian instances
  of $\mathcal I_V$ with the fixed sizes: a class defined, like $\mathcal C^{\rm det}_L$, with
  deterministic sizes. Attempt to derive `thm:main`: CL24 never lets the sizes depend on the data,
  so it says nothing on $\mathcal C^{\rm game}_L$ or $\mathcal C_L$, and MIN-UCB is not a
  separating learner as far as we can tell (see the notebook, 2026-12-10: a union over the sizes
  seems to show MIN-UCB $\in\mathcal C_L$; not claimed in the paper, posed as `oq:natural` (i)).
- **ZB17** (Zhang–Bareinboim, IJCAI 2017, §5, Algorithm 1, Theorem 3; found by the attribution audit). B-kl-UCB takes
  $\min\{U_x(t),h_x\}$, a kl-UCB index capped by a known upper bound $h_x$ on the mean, computed from the observational law of a
  source agent: the structure of BC-UCB's index, before CL24. Attempt to derive `thm:main`: $h_x$ is a number given to the
  learner, with no sample and no size, so no source strategy enters; its lower bound (Theorem 4) is over classically consistent
  strategies. Nothing on the classes.
- **CTTS26** (Chandak–Tkachuk–Tan–Szepesvári, arXiv:2610.12990v1, App. C, Prop. C.1, Remark 2):
  offline-to-online linear bandits with a fixed offline design; Prop. C.1 shows that a
  fixed-design confidence interval for $\langle e_d,\theta\rangle$ loses its coverage under an
  adaptive design with the same law of $V_T$. The offline sample size is deterministic ($T=d$);
  only the actions adapt; no learner, regret or class. Same mechanism at the level of one
  confidence interval; it does not give `thm:main`. Compared in Section 2.
- **Optional stopping** (the technique of (c)). Lai01 (Statistica Sinica 2001, §2, pp. 310–311,
  read) describes the repeated significance tests of AMR69 and the inflation of the overall level
  $\alpha^*>\alpha$. R52 (§4, "The problem of optional stopping"), Ans54 ("sampling to a foregone
  conclusion") and AMR69 could not be opened (AMS 403, Project Euclid empty, JSTOR inaccessible):
  cited in the paper as "see also" only, with metadata checked on Crossref. Siegmund 2003 (Ann.
  Statist. 31(2), 349–365, the review the scope referee called "Lai 2003") could not be opened
  either and is not cited. Earlier origins (round 2, SC2.1), read in Sha23 (Shafer,
  arXiv:2308.14959v1, §2.1 p. 4 and §2.8 p. 12): the term "optional stopping" is Greenwood's
  (Gre38, J. Parapsychology 1938), and Feller (Fel40, pp. 272, 286–292) brought the problem to
  statisticians; confidence sequences go back to Darling–Robbins (DR67b, PNAS 58(1), 1967). Gre38,
  Fel40 and DR67b could not be opened (no online copy found; PMC and PNAS 403): "see also" only.
  DR67 (PNAS 57(5), read, (8) p. 1189), a boundary-crossing bound uniform in the sample size, is
  cited for the remedy. The paper says that (c) transposes this phenomenon to the class of a
  transfer lower bound.
- Published literature on adaptively collected data (confidence sequences, bias of sample means
  under adaptive stopping, Shin–Ramdas–Rinaldo 2019/2021, Waudby-Smith et al.): none of these
  works defines classes of consistent bandit learners. Not cited (not read beyond search
  snippets).

## Sanity checks

- $K=2$: item (c) gives $\mathbb E N_2(T)\ge(1-e^{-T})(T-1)$; the simulation gives 9999 at $T=10^4$
  (arm 1 pulled once). With fixed sizes, BC-UCB behaves like UCB1 on the example (312 vs 313 pulls).
- Numbers of `sec:examples` (version 2, 1000 runs, standard errors in brackets): BC-UCB 311.7 (0.3), UCB1 313.1 (0.3), KL-UCB with
  $\mathcal K_{\inf}$ 15.0 (0.02), KL-UCB-Transfer 2.1 (0.08). They agree with the evidence of E1 (15.0 and 1.9, other seeds and
  another program). Check: $\mathcal K_{\inf}(\delta_{0.6},0.8)=\log2$ and
  $(\log T+\log\log T)/\log2\approx16.5$ at $T=10^4$. kl-UCB with the Bernoulli divergence, the curve of version 1, gives 89.1.
- The index of arm 2 under KL-UCB-Transfer: with $N_2\ge1$ and 300 source values, at most 0.8140 at $t=T$ (the level increases with $t$),
  below the 0.815 of the text.
- $N'_k=0$ or $N'_k<b_t$: cap $=+\infty$, BC-UCB is UCB1; item (b) holds (term $E_{\rm cap}=0$).
- Boundary $\mu_{k^\star}=\mu'_{k^\star}+L_{k^\star}$: allowed in item (b) (only $\le$ used).
- Ties: $\min\arg\max$; in (c) the inequalities $U_1<\mu_2<U_2$ are strict, so ties do not matter.
- Several optimal arms: item (b) fixes one optimal arm $k^\star$; the argument uses only it.
- Arms $k\ge3$ in (c): Dirac at 0 both target and source; drift zero; they are pulled at most
  $1+8\log T$ times.
- Proposition `prop:subpoly`, $\bar n$ constant: sizes bounded; fine.
- `thm:main` (c) with $x_T:=T-1-(K-2)(1+8\log T)<0$ (e.g. $K=3$, $3\le T\le28$): the bound is
  negative and the proof uses $N_2(T)\ge\max(x_T,0)$ on $G$ (round 2, PF2.1).
- No `[Lean]` entry in KNOWN.md.
- Explicit example: `ex:instance` ($K=2$, $L=(0.2,0.2)$, $w=0.2$).

## Weak points

1. `thm:main` (c), the use of `eq:mixture` for a size rule with huge sizes: the law of the game is
   $\mathbb P_D\otimes\kappa$ (P003 `def:game`); on $G$ the bound on $N_2(T)$ holds for every
   history of $\pi(D)$ (deterministic learner, deterministic rewards of arms $\ge2$, and the argument
   does not use the online rewards of arm 1 beyond its single pull), so the conditional expectation
   is at least the bound. I believe this is right but it is stated briefly.
2. `lem:stack`: proved in a few lines (measurability of the event $F$ w.r.t. the truncated stacks).
   Standard, but the formal version (P003's law of the game as a composition of kernels vs the stack
   model) needs care in Lean.
3. `lem:decomposition`: the first step ("at most $\ell$ pulls while $N_a<\ell$") counts the initial
   pull; and term $E_{\rm sub}$ is bounded with $\log t\le\log T$ inside the indicator. Checked, but these are
   the usual places for off-by-one errors.

Also: the proof of item (b) numerically sums $1+1/4+0.65+1/27=1.937\le2$.

## Searches

All on 2026-12-10:

- "bandit historical data adaptively collected offline data consistency fails optional stopping
  source samples": PMRM26, Shin–Ramdas–Rinaldo (bias of sample means under adaptive stopping),
  Artificial Replay; no class separation.
- "warm-start bandit offline data collected by adaptive policy confidence bound not uniform in
  sample size regret": MIN-UCB (arXiv:2405.02594), offline-to-online linear bandits
  (arXiv:2606.04305, assumes fixed-design offline data); nothing on classes.
- "\"optional stopping\" offline data bandit lower bound adversarial data collection stopping time":
  BAI with offline data (arXiv:2306.09048, offline counts given), bias papers; nothing.
- "transfer learning multi-armed bandit prior samples stopping rule separation deterministic
  sample size consistent algorithm": PMM25, PMRM26, Azar et al. 2013; nothing.
- "sampling to a foregone conclusion bandit prior data adaptive sample size confidence interval
  invalid": anytime-valid off-policy inference (Waudby-Smith et al.), post-bandit inference; the
  classical failure of fixed-$n$ intervals at data-dependent $n$, no bandit class separation.

- 2026-12-10 (revision round 1): `Siegmund "Herbert Robbins and sequential analysis" pdf`;
  `Robbins 1952 "Some aspects of the sequential design of experiments" pdf` (AMS, Project Euclid
  copies: 403 / empty); `"unwary statistician" Robbins optional stopping 1952` (snippets only);
  `"Herbert Robbins and sequential analysis" Siegmund "optional stopping" Armitage Anscombe`
  (found the Lai 2001 Statistica Sinica PDF, read); `Statistica Sinica Volume 11 Number 2 April
  2001 Lai "Sequential analysis"`; Crossref records of the DOIs of R52, Ans54, AMR69 and Siegmund
  2003 (found); arXiv:2610.12990 abstract page and v1 PDF (read, App. C in full).
- 2026-12-10 (revision round 2): arXiv:2308.14959 abstract page, HTML and v1 PDF (read, §2.1, §2.8);
  `Darling Robbins 1967 "Confidence sequences for mean, variance, and median" PNAS 58 66 PMC`
  (PMC335597 and the PNAS page: captcha / 403; Crossref record of DOI 10.1073/pnas.58.1.66 found);
  Crossref bibliographic queries for Feller 1940 and Greenwood 1938 (no record; the second refused,
  429).

- 2026-12-28 (version 2): no new search on novelty; the queries for the attributions are the 20 of `catalogue/attribution/P010.md`. Pages
  opened: the arXiv and PMLR pages of BRC21 (metadata), and the PDFs listed under Reading notes.
- 2026-12-28 (version 2, revision round 1): `Baudry Kaufmann Maillard "Sub-sampling for Efficient Non-Parametric Bandit Exploration" NeurIPS 2020
  proceedings volume 33 pages`; opened: the arXiv page and PDF of BKM20, its NeurIPS page and BibTeX file, the arXiv PDF of BRC21 again.

## Reading notes

- INC-P003 v1: `paper.tex` lines 200–520 (setting, `def:consistency`, `def:prior-game`,
  `lem:prior-game`, `prop:stopped-games` (a)), and `oq:deterministic` via directions.md C4.
- INC-P008 v1: `thm:main` statement.
- ACF02: as recorded in `literature/index.md` (§1 model, Theorem 1, Figure 1, proof of Theorem 1).
- PMRM26, PMM25: as recorded in `literature/index.md` and KNOWN.md; cited for the setting,
  KL-UCB-Transfer (Section 5.2) and the class (Section 4.2, quoted by P003).
- H63: classic (Hoeffding's inequality), cited for a standard fact.
- CGMMS13 (arXiv v4): §5, Algorithm 3 (empirical KL-UCB), Theorem 2 (the level $\log t+\log\log t$), used in the simulations; §6.1
  (kl-UCB with the Bernoulli divergence), no longer used in the paper. Theorem 2 applies to the example (finite supports, positive means,
  $\mu^\star=0.8<1$).
- PMRM26 (arXiv v1): §5.1–§5.2 read again for version 2 (the indices, $\delta_t=\ln t+\ln\ln t$, Algorithm 1). Its Algorithm 1 breaks ties
  uniformly at random; the simulation takes the smallest arm, as the paper says.
- For the attributions of version 2: ZB17 (§5), GM11 (arXiv v1, §1, Algorithm 3), BKM20 (arXiv v1, §1–§2), BRC21 (arXiv v1, abstract, §1,
  §3.1, statement of Theorem 1), GHMS22 (arXiv v3, §4.1) and
  LS (online edition, §4.6, Exercise 4.4), text layers read on 2026-12-28; BK96 (Remark 8) as recorded in `literature/notes/BK96.md`. Doob
  (1936, 1953) is not read: the paper names Doob's optional skipping only as GHMS22 recalls it.
- INC-P003 v1: `lem:mixture` (l. 868–874), restated as `cite:INC-P003-lem:mixture` (revision round 1).
- CL24 (v2): as recorded in `literature/index.md` (§2.1, §4 Algorithm 1, Lemma 1, Theorem 2,
  Corollary 1, Definitions 1–3, Theorem 3).
- CTTS26 (v1): pp. 1–13, 16–20 (App. C in full); see `literature/notes/CTTS26.md`.
- Lai01: pp. 303–315 and the references; see `literature/notes/Lai01.md`.
- R52, Ans54, AMR69: not read (metadata only); cited as "see also".
- Sha23: arXiv:2308.14959v1, page images of pp. 1–4 and 11–14 (§2.1, §2.8); see
  `literature/notes/Sha23.md`. Gre38, Fel40, DR67b: not read (metadata from Sha23's references and,
  for DR67b, Crossref); cited as "see also".
- DR67: as recorded in `literature/notes/DR67.md` ((8), p. 1189).

## Changes (version 2, 2026-12-28: erratum E1 and the attributions)

By `revise`, Claude Opus 5.6. No definition, lemma, theorem, proposition, algorithm, macro or proof changes: every environment and its
label are those of version 1, and `depends_on` is unchanged. No frozen statement is concerned.

Erratum E1 (`sec:examples`, `fig:counts`):
- KL-UCB is simulated with the index of CGMMS13, Algorithm 3 ($\mathcal K_{\inf}$, level $\log t+\log\log t$); version 1 ran kl-UCB with the
  Bernoulli divergence under that name. New displays `eq:klucb` and `eq:klucb-transfer` give both indices.
- "Setup" is split in "Algorithms" and "Setup"; 1000 runs instead of 50; new figure.
- Interpretation: KL-UCB about 15 pulls (was 89), KL-UCB-Transfer about 2; the passage from 15 to 2 is the effect of the source term. New: why
  UCB1 and KL-UCB differ, and why the curve of BC-UCB with fixed sizes stays flat up to $t\approx100$ and joins that of UCB1 near $t=500$ (its
  cap on arm 2 binds; the curve was the same in version 1, which did not explain it). The phrase "its source term excludes arm 2 from the start"
  is replaced by a bound on the index of arm 2.

Attributions (`catalogue/attribution/P010.md`; owner's answer of 2026-12-28), text only:
- capped index: ZB17 before CL24 (`sec:related`, `sec:attribution`); its two-term split, next to ACF02, for `lem:decomposition`;
- `lem:stack`: LS §4.6 and Exercise 4.4 for the law of the history (a sentence after the lemma, a row of `sec:attribution`), Doob's optional
  skipping through GHMS22 §4.1; ACF02 §1 for the model only;
- the union over the values of a count or of a size, and each value of the count used once (`lem:termA`, `lem:termC`, `prop:subpoly`): ACF02,
  BK96 Remark 8, GHMS22 §4.1;
- averages over the last observations only: GM11; for the last block of one arm, BKM20 (LB-SDA), analysed by BRC21.

Title block: version note and date.

Revision round 1 of version 2 (2026-12-28), text outside the nodes only:
- LB-SDA and its last-block average credited to BKM20 instead of BRC21, which keeps the analysis (`sec:related`, `sec:attribution`; SC1.1);
- $\mathcal K_{\inf}$, $\hat\nu_k(t)$ and $\hat\nu'_k$ have an anchor in `sec:examples` and a row in `sec:notation`; Section 2 refers to
  `eq:klucb-transfer` instead of using $\mathcal K_{\inf}$ before its definition (SC1.2);
- interpretation of `fig:counts`: two causes for the gap between UCB1 and KL-UCB, the exploration of UCB1 (313 to 89 pulls) and the whole
  empirical law (89 to 15) (SC1.3);
- `eq:klucb-transfer`: the source term is 0 when $N'_k=0$ (PF1.3).

## Changes (revision round 1, 2026-12-10)

- `def:source`: split into items (SC1.5); content unchanged.
- `thm:main` (c): the source strategy is defined at every horizon ($T'(T)=0$ for $T\le2$) and the
  expectation names its law (PF1.2); content unchanged.
- New `def:terms` ($\ell$, $A$, $B$, $C$ with their quantifiers, formerly in the prose), and
  `lem:decomposition`, `lem:termA`, `lem:termB`, `lem:termC` state their quantifiers (PF1.3);
  content unchanged.
- New `cite:INC-P003-lem:mixture` (P003v1 `lem:mixture`, restricted to size rules), used by
  `eq:mixture` and the proofs of `thm:main` (b), (c) and `prop:subpoly`; `depends_on` gains
  `P003v1:lem:mixture` (PF1.4).
- `lem:stack`: the proof spells out the measurability of $F$ and the sum over $j$ (PF1.6).
- Notation (SC1.4): block length $m_t\to b_t$ (and $m\to b$ in the proof of (c)); count index
  $s\to u$ in the proofs of `lem:termA`, `lem:termC`; size bound $b(T)\to\bar n(T)$ in
  `prop:subpoly`; Hoeffding's sample size $m\to q$.
- Section 2: optional stopping credited (Lai01; R52, Ans54, AMR69 as see also) (SC1.1); MIN-UCB
  and CTTS26 compared, MIN-UCB credited for the min-cap structure, a row of Table 1 (SC1.2).
- Section 5: $10^{120}\to10^{168}$ (SC1.3); "Section 4" of PMRM26 $\to$ "Section 5.2"; the false
  clause on the cap replaced (PF1.1); figure legend "Theorem 1(c)" $\to$ "Theorem 4.2(c)".
- `oq:natural` restated (which learners, which strategies; MIN-UCB as (i)) with a corrected
  heuristic (SC1.2, PF1.5, owner's answer); Scope paragraph and conclusion say that C4 stays open
  for natural learners; abstract shortened (SC1.5); appendix of sources updated.

## Changes (revision round 2, 2026-12-10)

- `thm:main` (c), proof, conclusion: on $G$, $N_2(T)\ge\max(x_T,0)$, so the bound holds also when
  $x_T<0$ (PF2.1); statement unchanged.
- New `def:stack` (the stack model, formerly in the prose), used by `lem:stack`, `def:terms`,
  `lem:termA`, `lem:termC`; `def:terms` also `\uses` `def:source` and `def:classes` (PF2.2).
- Counting terms renamed $A,B,C\to E_{\rm on},E_{\rm cap},E_{\rm sub}$ (`def:terms`,
  `lem:decomposition`, `lem:termA`–`lem:termC`, proof of (b), Section 4, notation table); the sets
  $E,E'$ of the proof of `lem:stack` renamed $\Lambda,\Lambda'$; $b:=b_T$ removed from the main
  text (SC2.2). Content unchanged.
- Section 2: "Optional stopping" in chronological order (Sha23 read; Gre38, Fel40 see also),
  confidence sequences credited (DR67 (8); Sha23 §2.8; DR67b see also), split in two paragraphs;
  "Bandits with offline data" split (MIN-UCB, CTTS26); "Constants and scope" split into scope and
  "Natural learners"; the heuristic of `oq:natural` as a display (SC2.1, SC2.3). Appendix of sources
  updated.
