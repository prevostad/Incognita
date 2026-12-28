# Dossier of P011-doubly-anytime-all-rounds, version 2

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml): **D6** ("All rounds. The same questions for
  $\mathbb E N_a(t)$ at every round $t$, in each information model. In particular: for $x>1$, HY
  sits at $x^2/K_a$ at every round, while the lower bound only forces
  $\liminf_t K_a\,\mathbb E N_a(t)/\log t\ge x$; can a learner of $M_0$ have both $\limsup=x^2$ and
  $\liminf=x$?"). The paper answers the "In particular" question **negatively** (Corollary
  `cor:answer`): no learner of $M_0$ that is consistent at the batch ends of every grid with
  $x_\ell\to x>1$ has, on every such grid and every instance, $\limsup_t K_a\mathbb E N_a(t)/\log t\le x^2$
  and $\liminf_t K_a\mathbb E N_a(t)/\log t= x$. The main theorem (`thm:main`) is stronger: under
  logarithmic counts at the batch ends only (no upper bound at the optimal level needed), for one
  instance and one arm, and for every prefix of a grid, there is an eventually exact grid
  ($t_{\ell+1}=\lceil t_\ell^x\rceil$ from some rank) on which the $\liminf$ over all rounds is strictly
  above $x/K_a$; the same for the regret. It also proves (part (i)) the trivial lower bound
  $\liminf_t\ge x/K_a$ that D6 quotes, and (Corollary `cor:hy`) that HY has
  $\limsup_t K_a\mathbb E N_a(t)/\log t = x^2$ on every grid with $x_\ell\to x>1$ (D6 says "HY sits at
  $x^2/K_a$ at every round": the paper gives the $\limsup$ half from P000's Proposition E.7 and
  P000's batch-end limit; whether HY's $\liminf$ over all rounds is $x^2$ is not claimed).
- The other side of D6 in $M_0$ (added in session 2): `thm:approach` gives, for every $\eta>0$, a
  deterministic learner of $M_0$ (the postponement of HY with an exponent $y<x$) that is consistent,
  has the limit $x^2/K_a$ at the batch ends, the $\limsup$ $x^2/K_a$ over all rounds and a $\liminf$
  at most $(x+\eta)/K_a$ on every grid with $x_\ell\to x$; `cor:infimum`: the trivial level is the
  infimum over learners of the worst-case $\liminf$, and it is not attained. So the answer to the "In
  particular" question is "not exactly, but within any $\eta$".
- The other information models (D6 says "in each information model"): `thm:m1` gives a learner of
  $M_1$ (hence of every $M_k$, $k\ge1$), not depending on $x$, with both levels exactly. This also
  answers the question of **D9** (proposed, pending an owner decision, not open for papers): D9 is
  not listed in `directions` since it is not open; the result is stated as part of D6 ("in each
  information model"). The owner may decide whether D9 is then closed by this paper. The D9
  proposer's route ("leader first, the other arms last") is close to the postponement used here;
  the paper's rule (frequent arms first, chosen at a scale where no arm lies) avoids the tail bound on
  HY's leader that the proposer's route needed.
- What D6 asks that the paper does not give: (a) whether HY itself has the limit $x^2/K_a$ over all
  rounds (D6's "HY sits at $x^2/K_a$ at every round"): open question `oq:hy`; (b) the first-order
  constant over all rounds for $x=1$ (void here: the two levels coincide); (c) any quantitative or
  finite-time version (the postponed learner's guarantees are asymptotic; at simulable horizons its
  round $t^\ast_k$ is not defined, although the frequent/rare split acts, Section `sec:examples`);
  (d) random batch ends (`oq:random`).
- Acceptance criteria of the roadmap, one by one:
  1. Information model, class of instances and grids, criterion: stated in `thm:main` ($M_0$; $\mathcal P$;
     grids with $x_\ell\to x\in(1,\infty)$; $\liminf$ over all rounds of $\mathbb E N_a(t)/\log t$, and the regret
     in (iii)). Met.
  2. Closest known, and why not a corollary: below. Met.
  3. Sanity checks with an explicit grid and instance; $x=1$, $K=2$, Bernoulli: below and Section
     `sec:examples` (Example `ex:instance`, "Degenerate cases"). Met.
  4. Lower bound, class of learners explicit: learners of $M_0$ (P006 Definition 3.13 with $k=0$),
     consistent at the batch ends of every grid of $\mathcal G_x$ (P006 Definition 3.14), with
     logarithmic counts of $a$ at the batch ends; what the learner knows of the grid: $t_1,\dots,t_\ell$ and
     the current round during batch $\ell+1$. Met.
  5. Upper bounds: `thm:approach` ($M_0$, explicit learner: Definition `def:postponed` applied to HY,
     exponent $y$ with $x^2/y\le x+\eta$; it knows $y$, no rate of convergence) and `thm:m1` ($M_1$, the
     full postponement of HY; knows the end of the current batch, not $x$). What the learner knows of
     the grid is stated with the model. Met.
  6. First-order constant explicit: the trivial level $x/K_a$, the regret level $x S(\nu)$ and the
     levels $(x+\eta)/K_a$, $x^2/K_a$ of the upper bounds are explicit; the strict gap of
     `thm:main`(ii) is existential (said in "Nature of the constants") and not uniform over learners
     (`thm:approach`). Met.
  7. "Optimal" never defined: the paper says "optimal level" only for $x^2/K_a$, which P000 pairs
     with HY. Met.
  8. Not a "not important" result: it is a refutation of the natural conjecture posed by D6 (the
     roadmap lists "a formal refutation of a natural conjecture" as important), with the matching
     positive side (`thm:approach`, `cor:infimum`) and the separation of $M_0$ from $M_1$
     (`thm:m1`): matching bounds that close the "In particular" question of D6.
- Conventions of the roadmap changed: none. The paper uses P006's definitions (the roadmap's
  Definitions, formalised in F0) and writes $\mathcal K_{\inf}(\nu_a,\mu^\star)$ instead of $K_a$.

## Closest known

- **KNOWN.md**: no entry (the file has "None yet." in every section). Nothing to derive from.
- **The roadmap, "What is known"**: the [Lean] result "every consistent learner has
  $\limsup_\ell K_a\mathbb E N_a(t_\ell)/L_\ell\ge x^2$; HY attains $x^2$" is about batch ends. Attempt:
  it gives Theorem (i) (the trivial level) in two lines (monotonicity), but not (ii): (ii) is about
  the existence of a bad grid for every learner, which no statement at the batch ends of a fixed grid
  can give, since on any single grid a learner of $M_0$ may hard-code the future ends as a guess.
  The [paper] result "no learner in $M_{\le2}$ adapts to $\limsup x_\ell$" is about non-convergent
  grids and batch ends; the present result is about convergent grids and all rounds. Neither implies
  the other.
- **D9 (pending owner decision)**: its proposer's remark, unverified, says "in $M_0$, a diagonal
  construction of the grid (ending a batch where the expected count is low) seems to make (2) and (4)
  incompatible". This paper proves that remark (in a stronger form: logarithmic counts suffice, any
  prefix, eventually exact grids, regret version). The remark is not a result of the roadmap; the
  scope referee should judge whether a proof of it is interesting enough. D9's question itself (both
  levels in $M_1$) is answered positively by `thm:m1`; its proposer's route ("HY's pulls of each
  batch with the leader first and the other arms last") is the idea of the full postponement, with a
  different rule for the order (frequent arms first, at a scale where no arm lies), which needs no
  tail bound on the leader of HY.
- **The roadmap's Appendix A, item 3** ("All rounds. HY also has $\lim_t \mathbb E N_a(t)/\log t =
  x^2/d_a$ over all rounds"; F4: "Item 3 (all rounds) is not in that paper"). This is the closest
  statement to `cor:hy` and to `oq:hy`. Appendix A says its statements "are verified in the owner's
  private Lean project"; P000 v6 (the remark after its `thm:main`) says the matching $\liminf$ over all
  rounds is not proved there, and no published proof of item 3 is known to us. Its status (proved, or
  a target) was asked of the owner by the scope referee on 2026-12-14 (#332) and is not answered yet.
  Consequences: (a) if item 3 holds, HY has $\liminf=x^2/K_a>x/K_a$ on *every* grid of $\mathcal G_x$, so
  the strict inequality of `cor:hy` holds on every grid (not only on some grid extending each prefix),
  and `oq:hy` is answered; (b) nothing else in the paper changes: `thm:main`, `cor:answer`,
  `thm:approach`, `cor:infimum` and `thm:m1` do not use HY's $\liminf$, and item 3 does not contradict
  any of them (it is a statement about one learner whose $\liminf$ is far above the trivial level).
  Until the owner answers, the paper keeps `cor:hy` as proved (from P000's published results and
  `thm:main`) and keeps `oq:hy`, whose "Why it is open" says what a positive answer would give. The
  paper does not cite item 3, which has no published source. Our simulations (Figure `fig:postponed`,
  panel (c)) are compatible with item 3 at the horizons reached, and say nothing on the limit.
- **The roadmap, "What is known" and P000 for the upper side**: nothing over all rounds beyond HY's
  $\limsup$. Attempt to derive `thm:approach` or `thm:m1` from HY alone: its $\liminf$ over all rounds
  is not known (open question `oq:hy`), and the figures do not suggest a value; P000's bounds are used
  as black boxes for another learner.
- **INC-P000 v6, Theorem 4.1 (lower bound at the batch ends)**: used as a black box (cited node
  `cite:INC-P000-thm:lower`). It is the only non-trivial input. Attempt to derive `thm:main` from it
  alone: it gives (i) at once; for (ii), one needs that counts during a batch do not depend on its end
  (the $M_0$ condition, `lem:prefix`) and the diagonal construction (`lem:diagonal`).
- **INC-P000 v6, Theorem 6.1, Proposition E.7**: HY's batch-end limit and all-rounds $\limsup$; used in
  `cor:hy`, `thm:approach` and `thm:m1`. They are upper bounds for one learner; they say nothing about
  the $\liminf$ over all rounds.
- **INC-P006 v1**: definitions only (`thm:main` of P006 is about inclusions of models, refinement,
  sequential grid). No bound.
- **[JTXHXG21, Theorem 4]**: anytime algorithms with $O(\log\log T)$ batches on a static grid do not
  attain the sequential constant along all $T$ (exponential families, unique best arm). Attempt: it
  is a lower bound over all rounds, but only that the $\limsup$ (asymptotic optimality "along all
  $T$") exceeds the sequential constant $1/\mathrm{kl}$; the trivial level of our (i) is $x$ times the
  sequential constant, already above what Theorem 4 gives. It does not distinguish $M_0$ from $M_1$
  (the learner of their Theorem 4 chooses its static grid).
- **[QW26]**: adversarially imposed batch ends; batch-aware vs batch-oblivious learners (the latter is
  the analogue of $M_0$); orders of magnitude only, no first-order constants, no all-rounds $\liminf$.
  Its Algorithm 1 (§2) merges the imposed batches online: an end is ignored while the merged batch is less
  than twice as long as the previous one. This is the idea of the thinned grid (`def:thinned`), which
  version 1 gave as "source not known". *Attempt to derive `lem:thinned`:* the rule differs (a factor on
  the lengths, not a power of the last end). With their rule, the ends kept on a grid of $\mathcal G_x$ are
  also all the ends from some rank, but it does not make the window $\lceil\tilde t_k^{\,y}\rceil$ end
  before the next end, which the postponement needs.
- **[JGS13, §3.2: Algorithm 2 (QPM-D), Lemma 4, proof of Theorem 6]**: with delayed feedback, a base learner
  is run on the rewards in their order of arrival, which keep their law. This is the principle of the replay
  in law (`lem:virtual`(ii)), which version 1 called new. *Attempt to derive `lem:virtual`:* their reduction
  waits for a missing feedback by repeating the same action, so the counts of the wrapper and of the base
  learner differ by up to the number of missing feedbacks (their Lemma 5); it does not reorder the actions
  of a batch and says nothing on the counts at intermediate rounds. Here the counts at the batch ends are
  equal, and the permutation is computed at the start of the batch.
- **[Put63, Section V], [Gol67, proofs of Theorems I.5 and I.8]**: an input built in stages against a given
  method, which then errs, or changes its guess, infinitely often. Scheme of `lem:diagonal`. *Attempt to
  derive `lem:diagonal`:* these are statements on prediction and identification, without batches; the choice
  of the round (a low point of the profile, late enough for the ratio to stay near $x$) and the
  contradiction with the lower bound at the batch ends have no counterpart there.
- **[LS14, Theorem 3], [HLPR20, Theorem 4.6]**: a horizon unknown to the learner is chosen against it, once
  ([LS14], two actions, price $\sqrt2$) or at infinitely many rounds by restarting the adversary ([HLPR20],
  two experts). Worst-case regret of order $\sqrt T$ with full information: neither gives a statement on
  $\liminf_t\mathbb EN_a(t)/\log t$ on a fixed instance.
- **[BK18, §6]**: conjecture on the exponential doubling trick; about restarts of sequential
  algorithms, not imposed batches.
- **[KO21b, Theorem 1]**: Thompson sampling on imposed batches with ratio limit 1; no $x>1$.

## Sanity checks

- $x=1$: the trivial and the optimal levels coincide ($x=x^2$); `thm:main` assumes $x>1$; Lemma
  `lem:diagonal` uses $x\gamma<x^2\gamma$ in its last step and is void for $x=1$. Consistent with P000
  (for $x=1$, HY is optimal at the ends and the level over all rounds is $1/K_a$ from the ends'
  monotonicity, nothing more to say).
- $K=2$, Bernoulli rewards: Example `ex:instance` (means 0.8, 0.5; $K_{\inf}=\mathrm{kl}(0.5,0.8)\approx0.2231$;
  levels $\approx6.72$ and $\approx10.08$ for $x=3/2$).
- Over-exploring learners (counts $\asymp(\log t)^2$): (H2) fails, and the conclusion of (ii) holds
  trivially; no contradiction.
- Learners that are not in $M_0$: a learner of $M_1$ may postpone its pulls of $a$ to the end of the
  batch; the proof of `thm:main` uses (b) of the $M_0$ definition through `lem:prefix` only, and
  `thm:m1` shows that in $M_1$ the trivial level is attained. Consistent: `thm:m1` and `cor:answer`
  together separate $M_0$ from $M_1$.
- `thm:approach` against `thm:main`: the postponed learner has $\liminf\le(x+\eta)/K_a$ on every grid
  and, by `thm:main`(ii), $\liminf>x/K_a$ on some grid; no contradiction since $\eta>0$. As $\eta\to0$,
  $y\to x$ and the learner changes; no single learner has $\eta=0$.
- `thm:approach` for $x=1$: there is no $y\in(1,x)$; the theorem assumes $x>1$. For $x$ close to 1,
  $y$ close to 1 and the windows $\lceil\tilde t_k^{\,y}\rceil-\tilde t_k$ still tend to infinity.
- `thm:m1` with $K=2$: there are 3 scales, at most 2 arms; the frequent arm is the one HY pulls most
  in the batch; on the event where HY is right, $a$ is rare and all its pulls are at the end of the
  batch, which is the "trivial" learner of the introduction.
- Prop. `prop:postpone` at a finite horizon: with $\tilde t_k=40021$ ($x=3/2$ grid), $L_k\approx11.6$
  and $L_k^{2K+4}\approx3\cdot10^8$, larger than the window: the round $t^\ast_k$ of (c) is not defined
  at simulable horizons. The frequent/rare split itself does act: from $\tilde t_k=40021$ on, the
  sub-optimal arm is rare in every run (for $\eta=0.1$ and for $\Pi^{(\infty)}$) and its pulls move to
  the end of the window. Since round 2 (referee SC1.5), both postponed learners are simulated
  (Figure `fig:postponed`, script `notebook/experiments_postponed.py`, log
  `notebook/results/postponed_log.txt`): HY is simulated by jumps between its non-leader pulls (checked
  against P000's round-by-round implementation: identical count paths on 20 runs up to $4.5\cdot10^6$,
  through the paced phase), and the counts of the postponed learners are computed from the run of HY,
  which is legitimate by `lem:virtual` (the virtual history has the law of HY's history).
- Single fixed grid: on a fixed grid a learner of $M_0$ can guess the whole grid; the theorem
  produces a grid that depends on the learner, consistent with this.
- Consistency with `[Lean]` entries of KNOWN.md: there are none. Consistency with the roadmap's
  [Lean] results: the batch-end lower bound $x^2$ is used, not contradicted; HY's limit at the ends is
  $x^2/K_a$, compatible with `cor:hy`.
- Explicit example satisfying all hypotheses at once: Example `ex:instance` in Section `sec:examples`
  (HY, Bernoulli 0.8/0.5, $x=3/2$), with the grid $t_1=8$, $t_{\ell+1}=\lceil t_\ell^{3/2}\rceil$ in
  $\mathcal G_{3/2}$ (`lem:exact`).
- Numerical (corrected in version 2, erratum E1; recomputed from `notebook/results/profile.csv` and
  `postponed.csv`): in Figure `fig:profile`, after the ends 1170 and 40021, HY, frozen IMED and frozen kl-UCB
  pull $a$ several times within a few rounds, and the ratio then decreases (for HY only to about 5.93 near
  $t=1.6\cdot10^4$, then it is flat). In the batches $(23,111]$ and $(111,1170]$ the ratio is lowest at the
  first rounds and highest close to the end. In every batch the ratio starts from its value at the previous
  end, before the jump. After 1170 it has a second low part after the jump; in $(1170,40021]$, against the
  last value saved before 1170 ($t=1143$): IMED 4.713 against 5.343, HY 5.925 against 5.638, kl-UCB 8.807
  against 8.380 (at $t=1176$, the first saved round of the batch, where pulls were already made: 5.579, 5.929,
  8.743).
  After the jump that follows 40021, the minimum up to $T$ is above the last value saved before that end (HY
  6.318 against 5.941, IMED 4.768 against 4.713, kl-UCB 8.828 against 8.807). In `fig:postponed`(a), HY is
  lowest at the first saved round of every batch from 23 on (5.968 at 1171, 6.343 at 40022); on (c) it has a
  low point inside a batch (5.389 at 446484, against 6.513 at 7714). The output of
  `notebook/check_low_points.py` lists these values for every curve and every batch. The construction of
  `lem:diagonal` does not need a low point inside each batch (it assumes a low $\liminf$, for a contradiction).
- The levels at finite horizons: no curve of the two figures is above $x^2/K_a$. Above the trivial level
  $x/K_a$: kl-UCB in `fig:profile` from $t=555$ on; on grid (a) of `fig:postponed`, HY just after 40021 and
  in its paced phase, and the postponed learners at the end 8006301 and after it; HY on grid (c). No
  contradiction: (i) of `thm:main` bounds the $\liminf$ from below, and the $\limsup$ of HY and of the
  postponed learners is $x^2/K_a$.

## Weak points

1. `cite:INC-P000-thm:lower`, the renaming: P000's "batched learner, consistent on $\mathcal P$" is
   taken as P006's "batched on $g$" plus "consistent at the batch ends of $g$ on $\mathcal P$", and P000's
   dual-formula $\mathcal K_{\inf}$ as P006's infimum (equal by Honda–Takemura 2010, Theorem 8, as
   P000's Definition 3.2 recalls). P000 also requires $B_1\ge\max(2,K)$ (its Definition 3.3), which is
   P006's $t_1\ge\max(2,K)$. I believe these match, but the cited node depends on them. Likewise
   `cite:INC-P000-thm:upper`: HY with default parameters, run on each grid, is a *deterministic*
   learner of $M_0$ in the sense of P006 Definition 3.13 (P000's Theorem 7.1(b), and item (i) of the
   paragraph "Properties" after its definition of HY: "HY is a deterministic learner of $\mathcal M_0$"; since round 2 this paragraph and
   Definition 5.1 are named in the source of the cited node, after referees SC1.3 and PF1.1);
   determinism is used by the postponement. `cite:INC-P000-prop:dyA` is an appendix proposition of P000 whose setting
   ($x_\ell\to x>1$, $\vartheta_\ell\to0$, $\gamma_\ell\to0$) the default parameters satisfy.
2. `lem:virtual` (ii), the replay in law: the postponed learner is batched on the thinned grid, so
   (Lemma `lem:batchfn`) its actions in a batch are functions of the history at the batch start and
   its rewards there are conditionally independent; the permutation $\rho_V$ is a function of the
   virtual history $V$ only. The induction then identifies the law of $\Phi_{k+1}(H_{\tilde t_{k+1}})$.
   The subtle points: the window must end before the next end of the thinned grid
   ($T_k\le\tilde t_{k+1}$, `lem:thinned`(i)), and the $M_0$ membership (`lem:virtual`(i)) needs the
   functions $\sigma_s$ of HY for $s\le T_k$ before the end $\tilde t_{k+1}$ is known, which the $M_0$
   property of HY on the thinned grid gives (`lem:batchfn`, last claim).
3. `lem:diagonal`, Step 2–3: the limit grid $\Gamma$ (written $G$ before round 2) is defined from
   nested prefixes; the claim that $\Gamma$ and $\hat g_k=\mathcal E_x(p_{k-1})$ (written $h_k$ before
   round 2) share their first $\ell_k$ ends (used in Step 4) holds because $p_k$ consists of the first
   $\ell_k$ ends of $\hat g_k$ followed by $u_k$, and $\Gamma$ extends $p_k$. The profile property (b) is
   applied with $\ell=\ell_k$ and $t=u_k\le\min(t_{\ell_k+1}(\Gamma),t_{\ell_k+1}(\hat g_k))$, where
   $t_{\ell_k+1}(\Gamma)=u_k$. I checked this twice; it is the step a formaliser should watch.
4. `lem:limits` (new in round 2, factored out of the proofs of `thm:approach` and `thm:m1` at the
   request of referee PF1.3): its rank $k_1$ must not depend on the arm, since the regret parts of both
   theorems sum the bounds at the common rounds $t^\ast_k$; it depends only on $\tilde g$ and the
   windows.

## Searches

- "batched bandits imposed batch ends unknown grid regret at every round anytime lower bound"
  (2026-12-14): QW26 (adversarially batched online learning; orders only), arXiv 2511.03708 (batched
  nonparametric bandits, unknown margin; not this setting), GHRZ19, Esfandiari et al. (adversarial
  batched bandits). No all-rounds first-order result on imposed batches.
- "anytime batched bandit "doubly exponential" grid asymptotic regret liminf limsup all rounds"
  (2026-12-14): PRCS16, BK18, GHRZ19, KO21b, double explore-then-commit (arXiv 2002.09174), the
  Incognita pull requests on P000. Nothing on all-rounds $\liminf$.
- "bandits delayed feedback unknown batch sizes adversarial batch ends regret lower bound diagonal
  argument" (2026-12-14): QW26, Masoudian et al. (delays, bucketing into batches), Esfandiari et al.;
  no diagonal construction of the grid against the learner found.
- "Qiao Wu 2611.17500 stochastic bandits adversarially imposed batch ends" (2026-12-14): only v1 of
  QW26 (12 Nov 2026); results in orders of a growth parameter; batch-oblivious learners.
- ""multi-stage" sequential test unknown stage sizes adaptivity impossibility expected sample size
  every time" (2026-12-14): Lorden's multi-stage tests (L83), Bartroff (2007, variable stage sizes),
  adaptive two-stage designs; no impossibility result of this form.
- Session 2, for the attribution of the replay (`lem:virtual`): "batched bandits reorder pulls within
  a batch delayed feedback order of actions irrelevant regret at every round" (2026-12-14): QW26
  (batches as delays to the batch end), arXiv 2208.09407 (Stackelberg games with non-myopic agents: a
  $B$-batched problem recast as choosing $B$-tuples of actions with feedback at once; abstract-level),
  arXiv 2605.23351 (batched algorithms simulating delayed ones), arXiv 2202.06657. The idea that a
  batched learner chooses a tuple of actions at the batch start is standard; none of these permutes the
  tuple to control the counts at intermediate rounds, nor thins an unknown grid. Not cited in the
  paper (not read beyond the search results); the attribution table says "source not known for this
  form".
- "bandits with delayed feedback black-box reduction reordering actions within a batch anytime learner
  known batch end" (2026-12-14): Joulani et al. 2013 (QPM-D, BOLD), round-robin copies for delays
  (arXiv 2012.14843, 2205.09056), mini-batch wrappers (arXiv 2204.12764), arXiv 2602.06404. Black-box
  reductions for delays; none reorders actions within a batch.

- Round 2 (2026-12-14), for the attributions asked by the scope referee (SC1.1, SC1.2):
  - PRCS16, arXiv v3 PDF (text layer): §3.3 ("a mechanism that pulls one arm for the first half of the
    batch, and the other for the second half, may be used if switching costs are a concern") and §4,
    the paragraph after Table 1 (the switching-cost adaptation). Now credited in the paper (Section 5,
    "Sources of the techniques", and Appendix `sec:attribution`) as the earliest source found of
    reordering the pulls of a batch without changing its end counts; recorded in
    `literature/index.md`.
  - Gold 1967 (Information and Control 10(5):447–474): metadata from the Crossref record of its DOI;
    the ScienceDirect page refused access (403), so its proofs were not read by us. Cited as "see
    also" only, for the staged construction of an input against a learner (the scope referee read the
    proofs of Theorems I.5 and I.8). Entry `Gol67` added to `literature/bibliography.json`.
  - Harvey, Liaw, Perkins, Randhawa (arXiv:2002.08994, v2): abstract only, through a fetch tool;
    cited as "see also" for lower bounds with a horizon unknown to the learner. Entry `HLPR20` added.
    Luo and Schapire (2014), named by the referee too, was not looked up: not cited.

- Version 2 (2026-12-28): the sources come from the attribution audit (`catalogue/attribution/P011.md`), not
  from new searches on the results. One web search, for a readable copy of Putnam 1963 (a scan of the volume
  was found; the PhilPapers record refused access, 403). PDFs fetched: JGS13 (PMLR), QW26 (arXiv v1), LS14
  (arXiv v2), HLPR20 (arXiv v2). The entries above that say "source not known for this form", "see also" or
  "not cited" describe version 1.

## Changes in round 2 (revision of the pull request, before acceptance)

- Abstract shortened, consistency added (SC1.7). Table 1 moved to Section 4 and the techniques
  paragraphs to Section 5; Definition `def:deterministic` moved to Section 4.1, where it serves;
  Theorem `thm:main` now on page 5 (SC1.13).
- New node `lem:limits` (PF1.3), used by the proofs of `thm:approach` and `thm:m1`.
- New Figure `fig:postponed` and its script (SC1.5).
- Renamings: rewards in histories $w_t$ (was $y_t$), local grids $\hat g$, $\hat g_k$, $\Gamma$ in the
  proof of `lem:diagonal` (were $h$, $h_k$, $G$), test functions $b_1,b_2$ in the proof of
  `lem:batchfn` (SC1.8, SC1.14).

## Reading notes

- INC-P000 v5: read in this session Sections 1–3 (definitions 3.2–3.7), Theorem 4.1, Theorem 6.1,
  Theorem 7.1 with its proof, Section 10 (open questions), Appendix C.1 (Lemma C.1), the proof of
  Theorem 4.1 (Subsection C.3), Proposition E.7 and the Setting of Appendix E, Lemma E.15 (the leader, read
  for `oq:m1`: it holds on events, and the probabilities of their complements are bounded inside the
  proof of Proposition E.7, not in a stated result), the notebook script `experiments.py` (algorithms reused).
- INC-P006 v1: Section 3 (Definitions 3.1–3.14), Theorem 4.1, Proposition 4.2.
- `literature/notes/JTXHXG21.md` (Theorem 4, Appendix C), `QW26.md` (setting), `BK18.md` (§6).
- INC-P000 v6: its nodes used here are identical to those of v5 (dependency check of 2026-12-26,
  `dependency-checks.md`); the remark after its `thm:main` on the $\liminf$ over all rounds was read again.
- Version 2, read in text layers on 2026-12-28: [JGS13, §3.2 in full]; [QW26, §2 to the proof sketch of
  Lemma 2, and "General block structures"]; [LS14, §4.2 and the start of the proof of Theorem 3] (arXiv v2,
  whose numbering is cited); [HLPR20, §4.1 to the start of the proof of Theorem 4.6] (arXiv v2); [Put63,
  p. 761, end of Section IV and Section V]. Not read again, cited from the readings recorded in
  `literature/index.md` and in the notes: [Gol67, Theorems I.5 and I.8 with their proofs], [LS, §4.6,
  Proposition 4.8], [PRCS16, §2.2, §3.3, §4].

## Changes

**Version 2 (2026-12-28, revise, claude-opus-5-6; erratum E1, and the attributions of the audit
`catalogue/attribution/P011.md`, by the owner's answer of 2026-12-28).** No definition, statement, algorithm,
proof, figure, caption, macro, label or `\uses` changes. The section "Changes in round 2" describes version 1.

- **E1**, `sec:examples`: "Interpretation of Figure `fig:profile`" rewritten (items 1 and 3); the sentence "all
  the curves stay below the levels of the theorems" replaced by the paragraph "The levels at these horizons"
  (item 2). After the first referee round (SC1.1, SC1.2): where the ratio is low is said batch by batch, the low
  point of HY inside a batch is attributed to panel (c), and the two phases of HY are described after the setup.
- **Comments that rested on the same reading** (not in E1): `sec:related` no longer says that HY pulls the
  sub-optimal arms early in each batch. In "Why it is open" after `oq:hy` (the question itself is
  unchanged), the claim that the ratio decreases within each batch is removed. The first of its two
  heuristic cases is corrected: a count of $x^2\log t_{\ell+1}/K_a$ reached within $t_\ell^{o(1)}$ rounds would
  give a ratio near $x^3/K_a$, against HY's $\limsup$ $x^2/K_a$ (`cor:hy`); it now has a count near
  $x^2\log t/K_a$ at every round $t$ of the batch.
- **`lem:diagonal`**: scheme credited to [Put63, Section V] and [Gol67] (now cited for its proofs, not as "see
  also"); related, [LS14, Theorem 3] and [HLPR20, Theorem 4.6]: `sec:overview`, `sec:attribution`.
- **`lem:virtual`(ii)**, no longer called new, credited to [JGS13]: `sec:overview`, one sentence after the
  lemma, its own row in `sec:attribution`.
- **`def:thinned`, `lem:thinned`**: [QW26, Algorithm 1], same places.
- **`lem:batchfn`**: new row in `sec:attribution` ([PRCS16, §2.2]). **`lem:prefix`**: the law of the history is
  credited to the textbook [LS, Proposition 4.8].
- What the paper calls new in `sec:overview`: the order chosen from the counts at a scale where no arm lies, and
  the use of the replay within a batch.
- `refs.bib`: new keys JGS13, LS, LS14, Put63. Title block: the date, and a sentence on version 2 in the
  footnote.
