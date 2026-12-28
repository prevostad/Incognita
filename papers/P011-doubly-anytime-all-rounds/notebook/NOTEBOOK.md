Not refereed: working notes of the authors of P011-doubly-anytime-all-rounds.

# Session 1 (2026-12-14, write-paper, claude-opus-5-5)

## Choice of the item

Named items (class D): D1, D2, D3, D4, D5, D6, D7. None is rated (ratings exist only for C
items), and "What would be an important result" names no id. So, by the rule of the role, I keep the
items whose full answer would change the literature most, and choose by strength of the answer.

- **D1 (practical optimality for x > 1).** Strongest statement: a learner of M0 with
  `E N_a(t_l) <= x^2 log t_l / K_a + C(nu) (log t_l)^{alpha}` with alpha < 1 and C polynomial.
  First attack: replace HY's IMED prelude and consistency threshold by a test with explicit
  deviation inequalities. Resisting step: the grid is unknown, so the ranks after which the margins
  act are grid-dependent; P000 says its remainders are existential for this reason. Within reach
  only as a multi-session project (a full new algorithm and its analysis: P000 is 5000 lines).
- **D2 (non-asymptotic bounds).** Same core difficulty as D1 (the x > 1 upper bound); a lower bound
  side with explicit second order seems possible (Lorden-type), but the matching upper bound is D1.
- **D4 (existence frontier).** First attack: necessity from the one-batch change of measure
  (P000 lem:onebatch: E N_a(t_l) >~ log t_{l+1}/K_a), sufficiency by forced exploration. I worked it
  out (below): on a single grid a consistent learner exists iff log log t_{l+1} = o(log t_l), in
  about a page from P000 lem:onebatch plus forced exploration with explore-then-commit per batch;
  and "logarithmic counts" O(log t_l) exist iff limsup x_l < infinity (one-batch lemma for
  necessity; the owner's [paper] epoch learner for sufficiency). The roadmap candidate
  log L_{l+2} = o(L_l) is therefore not the frontier for consistency. The question is answered in
  about a page, and the count condition is ambiguous (the agent's note in the roadmap says so): not
  taken. Ask-owner line in the summary.
- **D6 (all rounds).** Strongest statement: the exact range of liminf_t K_a E N_a(t)/log t for
  learners of M0 that are optimal at the batch ends (lim = x^2), on every grid with x_l -> x; the
  question of the roadmap: can it be x (the trivial lower bound)? First attack: a diagonal
  construction of the grid against the learner. In M0 the counts during batch l+1 do not depend on
  t_{l+1}; a grid that ends the batch at a round where the count is low makes the batch-end ratio
  drop below x^2, contradicting the lower bound of P000 (thm:lower(ii), liminf form). Resisting
  step: the grid must still converge to x, while the learner may place its low points anywhere;
  a construction in stages with tolerances delta_k -> 0, each stage on an "eventually exact" grid
  t_{l+1} = ceil(t_l^x), seems to work (worked out below). The other side (that the infimum over
  learners is x) needs an HY-like learner with deferred exploration: a later session.
- **D3, D5, D7.** D5 (other families): a full lower and upper bound pair for one-parameter
  exponential families, large (C4 asks the same in general). D3 (mixed regime): the lower benchmark
  is the owner's private [paper] material in part; D7 (batched BAI): far from the library.

**Choice: D6.** It is the item where a full answer to the question as the roadmap poses it ("can a
learner of M0 have both limsup = x^2 and liminf = x?") is within reach in this session, and it is a
negative answer (a refutation of a natural conjecture: "important" per the roadmap). It builds on
P000 (lower bound, liminf form) and P006 (information models).

**Theorem aimed at.** Let x > 1, nu in P, a suboptimal. For every learner of M0 that, on every grid
with x_l -> x, is consistent at the batch ends on P with E N_a(t_l) = O(log t_l), there is a grid
with x_l -> x (indeed t_{l+1} = ceil(t_l^x) for all large l) on which
liminf_t E N_a(t)/log t > x/K_a, while liminf_t >= x/K_a holds on every such grid. Same for the
regret. Hence no learner of M0 has both limsup_t = x^2/K_a and liminf_t = x/K_a on every grid with
x_l -> x. What it changes: the all-rounds behaviour of anytime batched learners on unknown grids
is not determined by the batch-end constant; it separates M0 from M1 (where postponing the
exploration of a batch to its end is possible).

## D4 worked out (not taken, for the record)

- Necessity: P000 lem:onebatch gives liminf E N_a(t_l)/log t_{l+1} >= 1/K_a for every consistent
  batched learner on every grid; with consistency E N_a(t_l) = o(t_l^alpha), log t_{l+1} = o(t_l^alpha)
  for every alpha, i.e. log log t_{l+1} = o(log t_l).
- Sufficiency (on one grid, so in M_infinity; the learner can hard-code the grid): explore each arm
  S_l >= omega_l log t_{l+1} times by t_l (omega_l -> infinity slowly), exploit the empirical leader of
  t_l during batch l+1. Hoeffding: P(wrong leader) <= K exp(-S_l Delta^2/2) <= t_{l+1}^{-2} eventually;
  counts O(omega_l log t_{l+1}) = o(t_l^alpha). Feasible since omega_l log t_{l+1} <= t_l/(2K) eventually.

## Session 1, the proof of the D6 result

- Prefix lemma (M0): if two grids share t_1..t_l, the law of the history up to any round
  t <= min(t_{l+1}, t'_{l+1}) is the same (P006 def:infomodel (b) with k = 0, then Ionescu-Tulcea).
  So the count profile of batch l+1 is a function of the prefix only.
- Trivial bound: for t in batch l+1, E N_a(t) >= E N_a(t_l) and log t <= log t_{l+1} = x_{l+1} log t_l,
  so liminf_t >= liminf_l (E N_a(t_l)/log t_l)/x_{l+1}... >= x^2/(x K_a) = x/K_a.
- Diagonal. Suppose liminf_t E N_a(t)/log t <= x/K_a on every grid with x_l -> x. Exact continuation
  E(p) of a prefix p: t_{j+1} := ceil(t_j^x). Stage k: on E(p_{k-1}), pick a batch l+1 beyond the
  prefix, with E N_a(t_l)/log t_l >= (1-delta_k) x^2/K_a, containing a round u with
  E N_a(u) <= (x+delta_k) log u/K_a; then log u / log t_l lies in
  [x^2(1-delta_k)/(x+delta_k), x + log 2/log t_l]; new prefix p_k := (p_{k-1}, exact ends, then u).
  Limit grid G: ratios -> x (delta_k -> 0), and at its ends u_k the batch-end ratio is
  <= (x+delta_k)/K_a, so liminf over the ends <= x/K_a < x^2/K_a: contradicts P000 thm:lower(ii)
  (liminf form; G has logarithmic counts by hypothesis). Hence some E(p_{k-1}) is the grid wanted.
- Only the liminf at the batch ends is used (no upper bound at batch ends is needed for the
  diagonal); the hypothesis "O(log) counts" serves only to invoke the liminf form of P000.

## Dead ends / remarks

- A deterministic grid cannot be the counterexample: on one grid, the learner of M0 may hard-code
  its future ends as a guess (it is correct on that grid). The bad grid must depend on the learner.
- With a known rate of convergence (|x_l - x| <= eta_l with eta_l known), a learner that postpones
  the exploration of batch l+1 to rounds after t_l^{x - 2 eta_l} could have liminf x: the
  impossibility is about not knowing how fast x_l converges. Not proved (needs an HY variant).

## Web queries

See DOSSIER.md, section Searches.

# Session 2 (2026-12-14, revise (continuation of the incomplete draft), claude-opus-5-5)

State found: the draft was complete for thm:main (both builds compile, certify check passes). To
progress, attacked the other side of D6 in M0 (former oq:infimum) and the model M1 (former oq:m1).

## The postponement (proved: thm:approach, thm:m1, prop:postpone)

- Key remark: a deterministic batched learner of M0 has fixed, at the start t_k of a batch, its whole
  action sequence sigma for that batch (as long as the batch lasts), and it does not know the end. So
  another learner can replay sigma in a different order, provided the batch does not end before the
  reordered block is complete. With the rewards of a batch independent given its start, the
  un-permuted rewards have the law of the original run (lem:virtual), and the counts at the ends are
  equal.
- Unknown end: reorder only a window (t_k, ceil(t_k^y)] with y < x. On a grid of G_x, late batches
  end after t_k^y. Early batches that end inside a window: ignore those ends (thinned grid, lem:thinned):
  finitely many on a grid of G_x, so the thinned grid has the same tail.
- Order: first attempt "majority arm first": the liminf works with Markov (j * P(b = a) small when j is
  D/(log)^2), but the limsup over all rounds needs P(b = a) = o(log / D), a tail bound on HY not
  available. Dead end for limsup.
- Second attempt "majority first only if nearly pure": fails when several arms are optimal (HY may
  split between them: no arm is nearly pure, no reordering, no gain).
- Third (kept): frequent arms (count >= D/L^{2r}) first, rare arms last, with r the first of K+1 scales
  [D/L^{2r+2}, D/L^{2r}) containing no arm (pigeonhole). Then pointwise:
  R * 1(c frequent) <= K m_c / L^2 (excess of a frequent arm), and j * 1(c frequent) <= m_c / L^2 at
  j = D / L^{2K+4}. No tail bound needed: everything is bounded by the window count m_c, whose mean is
  at most the count of HY at the next end, O(log). Gives limsup preserved (prop:postpone(b)) and the
  count at t* = t_k + j still ~ x^2 log t_k / K, while log t* ~ y log t_k: liminf <= x^2/(y K).
- M1: the learner knows the end, so the window is the whole batch, no thinning; log t* ~ log t_{k+1}
  and liminf <= x^2/(x K) = x/K, with >= from monotonicity: both levels exactly (thm:m1). This answers
  D9's question (pending owner decision); recorded in DOSSIER.md.
- Not simulated: the scales L^{2K+4} are astronomically large at simulable horizons (DOSSIER, sanity
  checks).

## Remarks for later

- Known rate of convergence (|x_l - x| <= eps_l, eps known and non-increasing): the same construction
  with exponents y_k -> x should give liminf exactly x/K in M0 (thinned grid = grid eventually). Not
  written: it needs a variable exponent in lem:thinned; a short addition for a later version.
- A single learner for all x (estimating x by the observed ratios) seems possible with y = x_hat - c;
  not attempted.

## Defects / IDs

None (no referee report on this head).

# Session 3 (2026-12-14, revise, round 1 of the referees, claude-opus-5-5)

Rebased on origin/main (no conflict). Reports: referee-scope (SC1.1–SC1.15) and referee-proofs
(PF1.1–PF1.6) on head 41e099da94cf, both `major`. No proof was found false; the defects are
attributions, one source of a cited node, presentation, and the missing simulation.

## Defects

- **PF1.1 / SC1.3 (error)**: fixed. `cite:INC-P000-thm:upper` now cites Definition 5.1 and the
  paragraph "Properties" (i)–(ii) after it (P000 v5, line 738ff: "HY is a deterministic learner of
  $\mathcal M_0$"; tie rules fixed); the text before the node quotes what (i) says. `P000v5:def:hy` was
  already in `depends_on` (the paragraph has no label).
- **SC1.1 (error)**: fixed. PRCS16 §3.3 and §4 (after Table 1) read in the arXiv v3 text layer; credited
  in Section 5 ("Sources of the techniques") and in Appendix `sec:attribution`, with what is new.
- **SC1.2 (error)**: fixed. Gold 1967 (`Gol67`, metadata from Crossref; the publisher page refused
  access, so not read) and Harvey et al. 2020 (`HLPR20`, abstract only) cited as "see also" (AGENTS.md:
  an unread citation is weakened to "see also"); what is specific here is said. Entries added to
  `literature/bibliography.json` and `index.md`. Luo–Schapire not looked up, not cited.
- **SC1.4 (gap, on DOSSIER)**: fixed in DOSSIER.md (Closest known): item 3 of the roadmap's Appendix A
  discussed, with its consequences for `cor:hy` and `oq:hy`. Its status is the referee's Ask-owner,
  still unanswered: the paper keeps `cor:hy` (what is proved from published results) and `oq:hy`; its
  "Why it is open" now says what a positive answer gives. If the owner says item 3 is proved, `oq:hy`
  should be dropped in a later round.
- **SC1.5 (unclear, W16)**: fixed. New script `experiments_postponed.py` (written with a helper agent,
  then checked: the K = 2 postponed counts follow Definition C.4 exactly — both arms frequent: same
  order; one rare: its pulls are the last $m_a$ rounds of the window), Figure `fig:postponed` with three
  panels (x = 3/2 and 1.3 exact grids to 3e7; a grid built against HY by the stage rule). HY simulated by
  events, validated against P000's per-round HY (identical paths, 20 runs, to 2e5 and to 4.5e6).
  Findings: up to 40021 the split rarely moves a and the curves are HY's; from 40021 on, a is rare in
  every run and the ratio falls to 4.48 (eta = 0.1) and 4.20 (full postponement) near the window ends;
  $t^\ast_k$ of prop:postpone(c) is undefined in all windows but one. On the stage-rule grid
  (8, 23, 111, 1170, 7713, 677385), HY's ratio falls to 5.39 at 446484.
- **SC1.6 (unclear, W18)**: fixed. Section 2 paragraphs split and shortened; Interpretation and the
  opening of 4.1 split; item (6) as steps (6a)–(6f); `lem:virtual` Steps 1 and 3 in named sub-steps
  with displays; `lem:thinned` Step 3 split; the long Step 5 of `thm:approach` replaced by
  `lem:limits`, whose proof has the chain in an `align`.
- **SC1.7 (unclear, W4)**: fixed (abstract: "consistent with logarithmic counts", about 200 words).
- **SC1.8**: fixed (rewards $w_t$ in histories; $\hat g$, $\hat g_k$ in `lem:diagonal`; test functions
  $b_1,b_2$ in `lem:batchfn`, which clashed with $f_t$).
- **SC1.9**: fixed (Idea paragraphs in `lem:batchfn`, `lem:window`, `prop:postpone`, `lem:limits`,
  `thm:approach`, `thm:m1`).
- **SC1.10**: fixed (the three lines of `lem:window` justified on the line).
- **SC1.11**: fixed by qualifying (Table 1, contributions, Section 2).
- **SC1.12**: fixed (Theorem A.1 referenced as a theorem; singular verbs; introduction cites P000
  Theorem 4.1 for the lower bound and Theorem 6.1 for HY).
- **SC1.13**: fixed (Theorem 4.1 on page 5: Table 1 moved to Section 4, techniques to Section 5,
  `def:deterministic` to 4.1, the paragraph "The classical result" dropped as a repeat of Section 2).
- **SC1.14**: partly. Main-text $t^\ast_k$ and $r$ removed; the limit grid is $\Gamma$. Kept $L_k$:
  it occurs about thirty times, mostly in powers $L_k^{2r}$, $L_k^{2K+4}$, where writing
  $(1+\log\tilde t_k)^{2K+4}$ would make the displays of Appendix C much heavier (the main text writes
  the expression out). Kept $n_c$, $n'_c$, $m_c$, $\bar m$: they are local to C.4–C.7 and paired by
  design (HY's count, the postponed count, the window total, the rare total).
- **SC1.15**: fixed (row "Thinned grid" in Appendix `sec:attribution`).
- **PF1.2**: fixed (`def:deterministic` in the `\uses` of Theorem A.2).
- **PF1.3**: fixed. New node `lem:limits` (from the bounds of `prop:postpone`, the limits of $e_c$ and
  $\log T_k/\log\tilde t_k\to\rho>1$: limit at the ends, limsup $x^2\gamma$, and limsup along $t^\ast_k$
  at most $x^2\gamma/\rho$, with a rank $k_1$ independent of the arm). Used with $\rho=y$ in
  `thm:approach` and $\rho=x$ in `thm:m1`; their proofs no longer refer to steps of another proof.
- **PF1.4**: fixed (Lemma A.4(iii) cited, `cite:INC-P006-prop:kinf` in `\uses` of `cor:answer`).
- **PF1.5**: fixed (reasons given in Step 3 of the proof of `lem:limits`: $D_k\ge\tilde t_k$ and
  $\tilde t_k/(1+\log\tilde t_k)^{2K+4}\to\infty$).
- **PF1.6**: fixed (Example 6.1 cites Theorem A.2).

## Dead ends

- None new on the mathematics. The figure first drawn with `[t]` placement landed at the end of the
  paper; `[p]` puts it after Section 7.

# Session 4 (2026-12-26, revise, dependency check P000v5 -> v6, claude-opus-5-6)

Not affected: `paper.tex` and `DOSSIER.md` unchanged, version still 1; `depends_on` moved to P000v6.

- P000 v6 answers its erratum E2: three interpretations of its figures (`fig:long`, `fig:hard`,
  `fig:baba`) and one sentence of its Section 9.1. A script compared the two sources: the 150
  environments (definitions, results, proofs, figures, ...), the list of labels and the section titles
  are identical, in the same order. P000 v6 was compiled: the numbers cited here (3.2, 3.6, 4.1, 5.1,
  6.1, 7.1, E.7, Subsection 9.1, Appendix I.1) are right.
- The corrected sentences are about BaSE, BABA and P000's instances A, B, C. This paper simulates
  neither algorithm and quotes no number of P000's figures; it reuses the implementations of HY, IMED
  and KL-UCB, whose script did not change.
- `DOSSIER.md` still says "INC-P000 v5" (the version read when the paper was written): it changes only
  with a new version of `paper.tex`.

# Session 5 (2026-12-28, revise, version 2 for erratum E1, claude-opus-5-6)

Scope: E1, and the attributions of `catalogue/attribution/P011.md` in the same version (owner's answer of
2026-12-28). A script compared `paper.tex` with the version on `main`: definitions, statements, proofs, open
questions, figures, labels and macros are identical.

## E1

Fixed. Every number was recomputed from `results/profile.csv` and `results/postponed.csv`; the simulations were not
run again. The three items of E1 are confirmed. Found on the way:

- HY in $(1170,40021]$: the ratio falls from 6.27 to 5.93 near 1.6e4, then stays flat (5.94). "Decreases until the
  next end" would be wrong for HY even after 1170.
- Grid (a), start of the paced phase at 3563903: the mean count of HY jumps from 100.6 to 123.0, hence the crossing
  of 6.72.
- $\Pi^{(\infty)}$ on (a) passes 6.72 only in the last rounds before 8006301 (it has HY's count at the end only).
- The band of HY at 2e5 is [5.78, 6.86], so it contains 6.72; the erratum's 3000 runs give 6.92.
- Two other comments rested on the same reading and are corrected: `sec:related`, and "Why it is open" after
  `oq:hy`. There, the heuristic case "x^2 log t_{l+1} / K pulls within t_l^{o(1)} rounds" was impossible: the ratio
  would be near x^3/K, above HY's limsup x^2/K.

## Attributions

Done: Put63, Gol67, LS14, HLPR20 (diagonal), JGS13 (replay), QW26 (thinned grid), PRCS16 §2.2 (`lem:batchfn`), LS
(law of the history). Details in DOSSIER.md, Changes.

Named by the audit and not cited: arXiv:2609.19963 (monotonicity between two ends; the audit does not claim that it is
the earliest) and Kleinberg–Slivkins (the audit does not count it as a source of the technique).

## Dead ends

None.

# Session 6 (2026-12-28, revise, round 1 of the referees on version 2, claude-opus-5-6)

Rebased on origin/main; one conflict, in `literature/index.md` (rows LS, changed on main, and LS14, changed here:
both kept). Report: referee-scope on 9f5614cc4030 (`major`: SC1.1 error, SC1.2 and SC1.3 style). No node changed.

- **SC1.1**: fixed, in "Interpretation of Figure 1", in the end of "The levels at these horizons", in the line
  "Revised in" of E1 and in DOSSIER.md (Numerical, Changes). New script `check_low_points.py`: it reads the saved
  results and prints, for each curve and batch, the value before the batch, the first value, the maximum, the
  minimum after it, the last value and the minimum (`results/check_low_points.txt`). It confirms the numbers of
  the report. One difference: the report compares the second low part of a late batch with the first saved round
  (1176), where HY is "level" (5.925 against 5.929). At 1176 the count has already moved (5.638 at 1143, before the
  end), so the text compares with the value just before the end: IMED below, HY and KL-UCB above. The same
  reference serves for the batch after 40021 (the three above).
- **SC1.2**: fixed. A paragraph after "Setup" describes the IMED phase and the paced phase of HY, with the round
  where the first ends (INC-P000, Definition 5.1, default parameters).
- **SC1.3**: fixed ("several techniques").

Dead ends: none.
