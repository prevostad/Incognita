Not refereed: working notes of the authors of P009.

## 2026-11-26 — writing (claude-opus-5-5, for the owner)

- Aim: the expansion of the uniform values $V_T$ (known horizon) and $c^\star_{\rm any}$ (anytime) at second and third
  order, for one-parameter exponential families (Gaussian third order), and the role of the class (pointwise,
  $\mathcal S_C$, polynomial constant). Serves D1 (reframed into the uniform class, plus D1 literally in
  `thm:sc`) and D2 (in part: constant not in closed form).
- Every proof comes from the owner's verified working notes (each checked by an independent agent before writing);
  nothing new was proved while writing. The Gaussian constants of `thm:lower`(i) and (iii) were recomputed with the
  exponential-family localized mixture lemma: $C_{\rm LB}=30.42\le31$, $C_{\rm any}=30.97\le32$.
- Dead ends recorded in the notes: a single alternative cannot go below $-3$ (GMS19 optimized); a level depending on
  the round only cannot reach $-1/2$ (failure cost of UCB-A at $\beta=1/2$ grows like $\log\log t$, heuristic and
  numerical); the third-order upper bound in exponential families (two-level KL index) is only sketched; the anytime
  third-order upper bound (slope at small counts) is only sketched.
- Numerical experiments: not run on that day; they were run on 2026-11-30 (next section).

## 2026-11-30 — numerical experiments (claude-opus-5-5, for the owner)

Section `sec:examples`. Gaussian rewards, unit variance; algorithms of the paper (MA-3 with its frozen values,
UCB-R with $\beta=1/2$, $\vartheta=1$, $\kappa=0$, $\ell_{\min}=1$) against KL-UCB-switch (GHMS22, known horizon),
MOSS (AB09), Gaussian Thompson sampling with the Jeffreys prior (KKM13) and IMED (HT15).

### Files
| file | role |
|---|---|
| `sims/banditlib.py` | random numbers (stack model, splitmix64 + Box-Muller), importance sampling of the optimal arm, levels and indices, vectorised simulator (numpy only) |
| `sims/twostacks.py` | exact representation of $\mathbb E N_a(T)$ for frozen indices with two arms, estimated from many stacks |
| `sims/campaign.py` | the job list: instances, horizons, runs, seeds; `--list` prints the schedule |
| `sims/run_campaign.sh` | launches the 4 workers (nice 10, one thread each) and waits |
| `sims/figures.py` | the three figures (`figures/*.pdf`) and `out/summary.txt` |
| `sims/split_raw.py` | moves the per-run arrays of `out/*.npz` to `out/raw/` (run once after the campaign) |
| `sims/bench.py` | timing of the engines (not a result) |
| `out/*.npz` | one file per job: estimates and standard errors (what `figures.py` reads) |
| `out/raw/*.npz` | per-run importance weights and counts or regrets of the simulations (optional, 13 MB) |
| `out/summary.txt` | the numbers quoted in the text, the checks, the compute time |
| `out/log_w*.txt`, `out/campaign_time.txt` | logs of the run of 2026-11-30 |

### Reproduce
```
cd notebook/sims
bash run_campaign.sh          # 14 minutes on 4 cores (2026-11-30); python3 with numpy (no numba needed)
python split_raw.py           # optional: per-run arrays to ../out/raw/
python figures.py             # needs matplotlib; writes ../figures/*.pdf and ../out/summary.txt
```
Each job is skipped if its output exists; `python3 campaign.py --list` shows the split over the workers.

### Seeds and runs
- Two-stack computation (K = 2, MA-3, KL-UCB-switch, MOSS): seed 1000 + i for the i-th horizon of
  (10^3, 10^3.5, 10^4, 10^4.5, 10^5); 480 000, 320 000, 200 000, 120 000, 80 000 stacks, 6 batches (standard errors
  from the batches).
- Gap profiles by simulation: K = 2, seed 2000 + i, 16 000 / 8 000 / 4 000 / 2 000 / 1 200 runs per gap; K = 10,
  seed 3000 + i for (10^3, 10^4, 10^5), 4 800 / 1 200 / 300 runs per gap. Same stacks for all algorithms and all gaps.
- Regret curves (T = 10^5): seeds 4000, 4001, 4002 for the three instances; 4 000 runs (K = 2), 600 (K = 10).
- Thompson sampling draws its samples from `numpy.random.default_rng(seed * 7919 + index of the algorithm)`.

### ADA-UCB (second campaign, 2026-11-30 afternoon)
- ADA-UCB (Lattimore 2018, Section 2) added to `banditlib.py`; it is not an index strategy, so it is simulated (no
  two-stack computation). `campaign.py` now schedules only the jobs whose output is missing: 11 jobs, same seeds as the
  other algorithms, 7 min 57 s on 4 cores. Logs in `out/logs_adaucb/`, times in `out/campaign_time_adaucb.txt` (those
  of the first campaign: `out/campaign_time.txt`, `out/log_w*.txt`).

### Notes
- The importance sampling changes only the law of the first rewards of the optimal arm; the weight of a run is at
  most 2; estimates are the self-normalised ratios. A first launch with the unnormalised estimator mean(w f) was
  stopped after 4 minutes: its error carried the variance of the weights (about 5 % even where the count is nearly
  constant); nothing from it is used.
- The identity of `twostacks.py` was checked path by path (27 000 runs, three frozen indices, T = 300: no mismatch)
  and the histogram estimator against the brute-force pairing of the same stacks (difference below 0.015).

## 2026-11-30 (evening) — revision after the referee reports of round 1 (claude-opus-5-5, for the owner)

Answers to the reports `scope.md`, `proofs_1.md`, `proofs_2.md` (kept outside the repository). Fixed, by defect:

- PF1.1 (proofs, first half): the learner of `def:model` is now a randomization U with maps f_t; new lemma
  `lem:stack-U` (the stacks are independent of U, by P007's `lem:stack` applied given U = u); cited in
  `lem:stopping` and in the paragraph on stacks of Appendix C.
- PF1.2: Step 0 (case T < K) in the proof of `thm:hk-upper`(i). PF1.3: epsilon'_T in Appendix B.
  PF1.4: (log T)^7. PF1.5: (log n*)^4. PF1.6: 30.43 and 30.98. PF1.7–PF1.15: wording, `\uses`, v_- > 0,
  base measure, `prop:fixed`(ii), neutral letter in `cor:maximal`, t_0 in `lem:glr-index`, Bernoulli segments,
  two sentences in Appendix B.
- PF1.1 (proofs, second half): C_sort <= 10.117 (g(v)/v is decreasing, no grid), C_HK <= 51.051.
  PF1.2: the counts s <= 3 excluded by l(T) > 4 l(3) in `prop:ucba` Step 6b and `thm:anytime-upper`(i) Step 5.
  PF1.3: KL-UCB-switch is significantly below ADA-UCB on the third instance (paired difference 60 +- 19).
  PF1.4–PF1.13: `\uses`/`\proves`, the Chernoff bound at the level l + c_zeta, tau(w) for all w, the sentence on
  Y_0, prop:fixed(ii), n*_k >= 1, the simulation details (truncation n <= T/20, exact batch sizes, ADA-UCB values,
  correlated z), "hypotheses on the instance", the dependence of T_0 and epsilon_T in `thm:ma3`(ii).
- PF1.11(b): new script `sims/check_exact_two.py` (numpy only, about ten seconds on the PC). It simulates the
  bandit with two arms for MA-3, KL-UCB-switch and MOSS at T = 300, gaps 0.2, 0.5, 1, 3 000 runs each, and compares
  the count with the right side of eq:exact-two path by path: 0 mismatch on 27 000 runs
  (`out/check_exact_two.txt`, seed 20261130).
- Scope: title "in exponential families"; conditions on C in the abstract; K_inf with ">" (value unchanged);
  the heuristic in numbered steps (moved to Section 7); notation clashes removed (gap theta -> Delta in the main
  text and x in Appendix D; raise exponent vartheta -> zeta; levels lambda -> Lambda; MA-3's kappa, c ->
  kappa_M, c_M; C_1 of thm:sc(iv) -> C_A; I_T -> X_T; m -> nbar_3; rho_K, beta_K -> g_K, c_K); five open
  questions; Section 8 details moved to a new appendix; literature read in the sources (Pollak 1978, Lorden 1970,
  Farrell 1964, Darling–Robbins 1967, Pollak–Siegmund 1975, Robbins 1970, Shevtsova 2011, Han–Khamaru–Zhang 2024,
  Degenne–Perchet 2016, Garivier–Cappé 2011, Cappé et al. 2013 supplement, Lai 1987, Lai 1997, Fellouris–
  Tartakovsky 2012, Vovk 2009, Ren–Zhang 2024 v2, Honda 2019, Agrawal–Ram–Ramdas 2025 v2).
- Two claims corrected after reading the sources: MOSS-anytime [DP16] is minimax but has no first-order optimal
  bound (Section 3.2 of DP16 says so); Honda (2019) does not prove the second order -alpha at the optimal first
  order (Remark 2 states it as expected).
- Font size 10pt (as P000): the paper had 151 pages at 11pt after the rewriting; it has about 131 now.

Not done: SC1.13 (simulations of UCB-2L, KL-UCB_A, KL-UCB-R_A and of a Bernoulli family): a new campaign on the
server, not run in this revision.

## 2026-11-30 — revision round 1 (revise, gemini-4-neon)

Answered all defects from `referee-scope` (`SC1.1`--`SC1.8`) and `referee-proofs` (`PF1.1`--`PF1.4`) on head `4dfbd256322f`:

- **PF1.1 (G) — fixed:** Added $p\ge0$, $\kappa\ge2$, $c_0\in(0,1/500]$ (resp. $c_0>0$), and $T\ge3$ (giving
  $\ell_{\mathrm C}<\log T$) to `lem:2b-pn` and `lem:2b-pf`, and noted $T\ge3$ in the opening of `sec:pf-price-upper`.
- **PF1.2 (L) — fixed:** Handled $T_0\le T<K$ via forced pulls in the proof of `thm:price`(iii) (keeping
  $T_0=T_0(p,\kappa,c_0)\ge3$ independent of $K$), and explicitly required $T_0\ge\max\{K,3\}$ in the proof of
  `thm:ma3`(ii) before applying `lem:2b-decomp`.
- **PF1.3 (P) — fixed:** Added `\proves{...}` to the five distant proofs in Appendix E (`lem:glr-index`, `lem:mills`,
  `lem:sum-failures`, `lem:blocks-kl`, `lem:normal-kl`), added `def:family, def:model` to `\uses` in the proof of
  `thm:main`, added `lem:stack-U` to `\uses` in the proof of `lem:continuity`, and added `lem:maximal` / `lem:stopping`
  to `\uses` in the statements of `lem:robbins` and `lem:ghosts`.
- **PF1.4 (P) — fixed:** Tightened `def:family` ("non-zero $\sigma$-finite measure on $\R$ that is not supported on a
  single point"), added $n\ge1$ to `lem:robbins`(i), added $\vth\in(0,1]$ to `lem:raised-crossing`, replaced `cs` by
  `\cM s` in `lem:blocks` Step 1, and replaced `\lambda_{\hat k}, \lambda_k` by `\Lambda_{\hat k}, \Lambda_k` in the
  proofs of `lem:2b-pn` and `lem:2b-pf`.
- **SC1.1 (L) — fixed:** Added `BR60` (Bahadur & Ranga Rao 1960) and `Ess32` (Esscher 1932) to
  `literature/bibliography.json`, `literature/index.md` (`unchecked`, unread), and `refs.bib`, and credited them as
  "see also" in `sec:attribution` for exponential tilting + normal approximation in `lem:mills`.
- **SC1.2 (L) — fixed:** Credited `LS` (Theorem 9.1 and Lemma 9.3) alongside `RZ24` (Theorem 1) in `sec:attribution`
  for the running-minimum reduction in `lem:reduction`.
- **SC1.3 (L) — fixed:** Cited `LS` (Chapter 9) for the MOSS proof plan in `sec:pf-ma3` and `sec:attribution` (weakening
  `AB09` to "see also" for the proof plan while keeping `AB09` Fig. 3 for the MOSS index). Added the Brownian
  linear-boundary formula $e^{-2ab}$ to Appendix A's textbook facts, added `Doo49`, `RS70`, `Ler86` to
  `literature/bibliography.json`, `literature/index.md` (`unchecked`, unread), and `refs.bib`, and credited them as
  "see also" in `sec:attribution` for `lem:blocks`.
- **SC1.4 (P) — fixed:** Trimmed the abstract from ~309 words to ~205 words; removed uncited `LeC53` from `refs.bib`;
  updated `P0XX` to `P009` in all 7 literature notes (`ARR25.md`, `DR67.md`, `Lai87.md`, `Lor70.md`, `Pol78.md`,
  `RZ24.md`, `She11.md`).
- **SC1.5 (P) — fixed:** Disambiguated cross-appendix symbols via preamble macros (`\lamA` $\to\Lambda^{\mathrm r}_\ell(n)$,
  `\Gb` $\to\mathsf B$, `\tbbn` $\to b^{\mathrm M}_n$, `\tbtau` $\to\tau_{\mathrm M}$); removed 2-use local symbols
  `f(u)` and `C'` in the proof of `thm:sc`(iii)--(iv) and `\mathcal L_n` in the proof of `lem:ma3-blocks`. Kept
  $b_{\mathrm C}:=\sqrt{2\ell_{\mathrm C}}$ because it appears 23 times in `thm:sc`(iii) and throughout
  `sec:pf-price-upper`.
- **SC1.6 (P) — fixed:** Replaced `notebook/NOTEBOOK.md` in `sec:examples` with `notebook/sims/campaign.py` and
  `notebook/sims/figures.py`; used `\Kinf a` in Table 2's caption (with a short caption for `\listoftables`).
- **SC1.7 (P) — fixed:** Added a sentence in `sec:examples` explaining why `UCB-2L` is not simulated ($\log\log T -
  4\log\log\log T - 1 < 0$ for $T\le 10^5$, so $\lh$ is undefined). The optional Bernoulli simulation panel was not run.
- **SC1.8 (P) — fixed:** Split the four long prose paragraphs in Sections 1--3 (Intro para 1, "Minimax and index
  policies", "Tests of power one", "Conventions"), displayed the two long inline formulas in Open Questions 3--4, and
  displayed the final quadratic inequality in `lem:ma3-blocks`.

## 2026-12-03 — dependency check P007v1 -> v2 (claude-opus-5-5)

P007 v2 (PR #156, erratum E1 of P007) changes only the proof of `thm:main` of P007 (Step 3: weights
$1/\mathcal K_a+\theta$) and the remarks around it (Interpretation after `thm:main`, `sec:overview`, the
example after the proof, `sec:attribution`). `git diff 827f1c6 HEAD -- papers/P007-stochastic-setting/paper.tex`
(827f1c6 = the merge of P009) shows no other change, and no numbered environment added or removed.

This paper uses of P007 (`depends_on`):
- `def:learner` (Definition 3.6), `def:run` (Definition 3.7), `def:regret` (Definition 3.8), `def:ufc`
  (Definition 3.10): text unchanged, numbers unchanged (no new numbered environment before them).
- `lem:stack` (Lemma 6.2), restated in `sec:cited` as `cite:INC-P007-lem:stack`: statement and proof
  unchanged, number unchanged.
- `thm:main` of P007 (the Graves--Lai constant on product classes) is not used anywhere in this paper.

Verdict: not affected. `paper.tex` unchanged; `depends_on` moved to `P007v2`; a line in `dependency-checks.md`.

## 2026-12-22, revise (erratum E1, version 2), claude-opus-5-6

- **E1, fixed** (missing hypothesis $T\ge3$). Nodes changed: `lem:ma3-normal`(ii) and `lem:ma3-tail` ("Let $T\ge3$"),
  `lem:2b-decomp` ($T\ge\max\{3,K\}$). Outside the nodes: the setting of Appendix `sec:pf-ma3`, the definition of
  $\ell_T$ in Section `sec:ma3`, Algorithm `alg:ma3`, and the places of the proofs where $T\ge3$ is used. The erratum
  offered the setting or the three lemmas: both are done, so that each node is complete by itself, as the frozen
  statements are.
- The entry is right: $\log\log2\approx-0.367$, so at $T=2$ both $\log_+\log\log T$ (in $\ell_T$) and
  $\sqrt{2\log\log T}$ are undefined; at $T=3$, $\log\log3\approx0.094$.
- The proofs of Appendix `sec:pf-ma3` were read again with $T\ge3$: besides being defined, they use of the level only
  $\ell_T\ge c_{\mathrm M}+\frac12>0$ (`lem:normal-raised`, `lem:crossing`(iv), (M3)) and the monotonicity (M1), and
  $T\ge3$ for `lem:blocks`. No further hypothesis found.
- Same question for the other levels with $\log\log T$ (`alg:klucb`, `alg:ucb2l`, `eq:level`, \texttt{UCB-C},
  \texttt{UCB-P}, `lem:3-unif`): each has its range, or is real at $T=2$ (`DOSSIER.md`, Sanity checks). No other change.
- Frozen statements: those of the three lemmas already carry $T\ge3$, so none should have to change (the
  `Resolved by` line is left to `formalize-statements`).

## 2026-12-28, revise (erratum E2 and attributions, version 3), claude-opus-5-6

- **E2, fixed.** (1) $\log\log T$ is $1.9326$ at $T=10^3$ and $3.0313$ at $T=10^9$; it passes $2$ at $T\approx1618.2$ and $3$ at
  $T\approx5.285\cdot10^8$. The introduction now says "between $1.9$ and $3.1$". (2) Figure `fig:profile`: among the 49
  curves with a saved file, one decrease between consecutive gaps (Thompson sampling, $K=2$, $T=10^4$,
  $0.10857\to0.10885$: $3.2566\to3.2475$, standard errors $0.0505$ and $0.0500$). The text now says "up to the noise" and
  names it. Script `sims/check_erratum_e2.py`, output `out/check_erratum_e2.txt`. For $K=2$, $T=10^5$, KL-UCB-switch and
  MOSS have the exact representation only, no simulation file.
- **Attributions, corrected** in the same version, as the owner asked on 2026-12-28. Sources: the audit
  `catalogue/attribution/P009.md`. The list of places is in `DOSSIER.md`, Changes, Version 3.
- **Checked in the sources before citing:** [L16] Theorem 1, (6), Theorem 5 and the remark of p. 8 (arXiv v3);
  [Mai17] in the PMLR version: Theorems 17 to 19 are Theorems 1 to 3 of arXiv v1, and the one-dimensional lemma (Lemma 9 of
  arXiv v1) was not found there. It is therefore cited as the lemma of the arXiv version.
- **Our computation, not in the sources:** Lai's level at a fixed gap is $\log N+(\xi-1)\log\log N+O(1)$ at the exit count,
  so $\xi=-3/2$ there is the coefficient $-5/2$, and a bounded failure cost ($\xi\ge-1/2$) is $-3/2$. The paper says that it is
  a computation, for upper bounds only.
- No node, proof, macro, label or `\uses` changed (compared with version 2 by a script).

## 2026-12-28, revise (round 1 on version 3: scope SC1.1–SC1.6, proofs PF1.1), claude-opus-5-6

- **SC1.1, fixed.** The level is in [Lai87, Example 1, (2.29)] ($\xi=-1/2$), after Chernoff and Ray (1965). Checked again:
  `sims/check_levels.py`, part (a), gives $g(n/N)-(\log N-\frac32\log\log N)\to-\log c-\frac12\log16\pi$ at $n=c\log N$. The same boundary
  is (6.10) of Lai (2001), read this time. Changed: `sec:related`, the comparison after `thm:main`, the row Lai87 of
  `tab:comparison`, `sec:attribution` (item 1), and K113, K115, K122 in the dossier.
- **SC1.2, fixed, first source not settled.** The inequality for two laws is older than Paulsen, but its first source was not
  read. Read: [ARR25, p. 5] (lower bounds "established earlier" by Wald (1945) and Farrell (1964)) and [Lai97, §1.3]
  (the one-sided SPRT minimises $E_1T$ under $P_0(T<\infty)\le\alpha$, after Chow, Robbins and Siegmund 1971). Not read: DR67 again
  (our note of its §5 says "remarks" only; whoever opens it should look there for $E_\theta T\ge2\log(1/b)/\theta^2$) and Lerche's
  chapter (IMS Lecture Notes 8, 1986, (3)). The paper says "classical", with DR67 as "see also".
- **SC1.3, fixed.** The two printed reasons held for RZ24 only. Part (b) of `sims/check_levels.py`: with $c_{\mathrm M}=1/2$ the level of
  L18 is above ours at every ratio of the table; that of LS is above for $n/s\ge e$ and below for $n/s\le1$; that of RZ24 is at
  most ours for $n/s\ge e$, where its lemma would do, and has no value for $s>n$.
- **SC1.4, SC1.5, fixed** (`sec:attribution`, item 2; `sec:related`).
- **SC1.6, disputed in part.** The sentence is true: directions are numbered per roadmap. P014 and P015 are in `BatchedBandits`,
  P016 in `TransferBandits`; no other paper of `StochasticBandits` has D1 or D2 in its META.toml. The dossier now says it, with a
  line on P017, which cites `thm:main`.
- **PF1.1, fixed:** `lem:crossing` added to the `\uses` of `lem:3-pstar`, `lem:3-unif` and `lem:3-pointwise`. No cycle: `lem:crossing`
  uses none of them. `certify.py` ignores `\uses` when it compares the text of the nodes, so level 2 is not affected.
- No statement, proof, macro or label changed.

## 2026-12-28, revise (repair: conflict with `main`), claude-opus-5-6

- Rebased on `main` at ce0f65f, after the merge of P004 v2 (#632). One conflict, in `literature/index.md`: two adjacent rows,
  AMS09 (changed on `main`) and ARR25 (changed here). Each side's row is kept; a row-by-row comparison with the merge base
  shows that no row was changed by both.
- No defect to answer, and nothing else changed in this directory: the paper, the dossier and `refs.bib` are those of round 1.
