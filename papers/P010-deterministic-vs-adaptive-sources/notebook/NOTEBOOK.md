Not refereed: working notes of the authors of P010.

# 2026-12-10, write-paper, claude-opus-5-5

## Choice of the item

Named items (class C): C1 (high), C2–C5 (medium). The session has about 75 minutes.

- C1 (nonparametric model, $W_1$/TV): rated high, but its candidate statement itself says the method
  of types fails and the dual statistic costs $e^{O(s)}$ in union bounds; no route that closes in
  one session. Not taken for lack of time, not because it is answered.
- C2, C3, C5 need the whole machinery of P002 (laws on a finite support), second-order or random
  versions of its semicontinuity lemma: long.
- **C4 (deterministic sizes against size rules)** asks whether the inclusions
  $\mathcal C_L\subset\mathcal C^{\rm game}_L\subset\mathcal C^{\rm det}_L$ of P003 are strict, and
  suggests the route: a learner whose use of the source is valid for fixed sizes only. Chosen: a
  counterexample is a complete answer to one half of the question and fits in a short paper.

Not answered by the library: P003 states the inclusions and leaves the strictness open
(oq:deterministic); P008 and P002 use only deterministic sizes or $\mathbb E N'$; KNOWN K7(a) is a
lower bound for a learner of $\mathcal C_L$, not a separation of classes.

## Aim

Theorem: for every $K\ge2$ and $L\in(0,1)^K$ there is a transfer learner (anytime, knows $L$, $K$)
in $\mathcal C^{\rm det}_L$ (even with $\mathbb E N_a(T)\le 8\log T/\Delta_a^2+C$ for every
deterministic size) and an instance in $\mathcal P_L$ and a prior bandit game over $T'(T)$ rounds
under which $\mathbb E N_2(T)\ge(1-e^{-T})(T-\dots)$: linear. Hence
$\mathcal C^{\rm game}_L\subsetneq\mathcal C^{\rm det}_L$ and $\mathcal C_L\subsetneq\mathcal C^{\rm det}_L$.

Complement: polynomial source sizes are necessary: if the sizes are bounded by $b(T)$ with
$\log b(T)/\log T\to0$, every learner of $\mathcal C^{\rm det}_L$ is consistent against every size
rule (union over the $(b+1)^K$ size vectors, the maximizing vector being itself a deterministic
sequence).

What it changes: the class of a lower bound depends on how the source was collected; a lower
bound proved against all size rules (K2, P008) quantifies over a strictly smaller class of
learners than one proved against fixed sizes (K1, PMM25).

## Attempts and dead ends

1. Mean-based source cap $\hat\mu'_1+L_1+\sqrt{\log t/N'_1}$ (valid for fixed sizes, not
   uniform in $N'$). Dead end for a separation: the adaptive source must push the empirical mean
   below $\mu'_1-\gamma-\sqrt{\log T/n}$ with $\gamma>0$ fixed; at $n=m\log T$ this costs
   $T^{-2(\sqrt m\gamma+1)^2}\le T^{-2}$, and for large $n$ the linear drift $n\gamma$ dominates,
   so the crossing probability of the whole boundary is $T^{-2}\,\mathrm{polylog}(T)$. The
   events at different $n$ are too correlated (LIL gives only $\log\log$). So natural learners do
   not separate this way: kept as an open question.
2. Block cap: the learner uses only the mean of the LAST $m_t=\lceil\log t/w^2\rceil$ source
   values. Disjoint blocks give independent chances to the adaptive source; with
   $J\approx T\eta^{-m_T}$ blocks (sizes polynomial in $T$) the all-zero block occurs with
   probability $\ge1-e^{-T}$. For fixed sizes the last block is i.i.d., Hoeffding gives
   $t^{-2}$. This works.

3. Proposition (subpolynomial sizes): $\mathbb E[N_a]\le\sum_{n\le b}\mathbb E_n[N_a]
   \le(b+1)^K\max_n\mathbb E_n[N_a]$ by the mixture identity of P003's law of the game; the maximiser
   $n^\star(T)$ is a deterministic strategy. Works for any $L$.

## Numerical experiments

`simulate.py` (about one minute): $K=2$, $L=(0.2,0.2)$, $T=10^4$, 50 runs. Output in
`simulate_output.txt`: with sizes (300,300), BC-UCB 312 pulls of arm 2 (as UCB1, 313), KL-UCB 89,
KL-UCB-Transfer 1.6; against the game, BC-UCB 9999 (linear). The game cannot be drawn (sizes of
order $10^{120}$); simulated on the event $G$, exact for BC-UCB, which reads only $N'_1$ and the last
$m_t$ values. KL-UCB-Transfer cannot be run against the game (it reads the whole sample).

## Remarks for a revision

- `INC-P008` cannot be cited without adding it to `depends_on` (certify.py); citations removed.
- Open: $\mathcal C_L$ vs $\mathcal C^{\rm game}_L$ for $K\ge3$ (size rules not games in law,
  P003 prop:stopped-games); natural (mean-based) learners; whether the lower-bound constant over
  $\mathcal C^{\rm det}_L$ equals that over $\mathcal C_L$.

## Web queries (2026-12-10)

See DOSSIER.md, Searches.

# 2026-12-10, revise (round 1), claude-opus-5-5

Reports: referee-scope (SC1.1–SC1.5) and referee-proofs (PF1.1–PF1.6), both `major`, no node
false. Owner's answer (2026-12-10): C4 stays open for natural learners; say so in the Scope remark
and in DOSSIER.md; keep `oq:natural`, stated precisely.

## Defects

- SC1.1 (error, attribution): fixed. Section 2, new paragraph "Optional stopping", and the row of
  `sec:attribution`. Read: Lai 2001 (Statistica Sinica, §2: the overall level of repeated
  significance tests, Armitage–McPherson–Rowe 1969). Not readable here: Robbins 1952 (AMS PDF
  403, Project Euclid empty), Anscombe 1954 and AMR69 (JSTOR), and the review the referee called
  "Lai 2003", which Crossref gives as D. Siegmund, Ann. Statist. 31(2) 2003 (empty bodies).
  So R52 and Ans54 are cited as "see also"; AMR69 through Lai01. Bibliography entries added with
  Crossref metadata.
- SC1.2 (gap, bibliography): fixed. Section 2, new paragraph "Bandits with offline data" (CL24
  MIN-UCB §4 Algorithm 1, Corollary 1, Theorem 3; CTTS26 App. C Prop. C.1), a paragraph under
  "Closest related work", a row of Table 1, MIN-UCB credited for the min-cap in
  `sec:attribution`, `oq:natural` restated with MIN-UCB as (i), DOSSIER Closest known.
  Correction of the referee's description of CTTS26: there the offline *size* is fixed ($T=d$);
  only the actions adapt, and what fails is the coverage of one interval (read in full, App. C).
- SC1.3 (error): fixed, $10^{168}$ ($b_T=231$, $\log_{10}J=165.5$, $\log_{10}T'=167.8$).
  Also PMRM26 "Section 4" -> "Section 5.2" for KL-UCB-Transfer (as the referee asked).
- SC1.4 (style): fixed. $m_t\to b_t$ (and the local $m\to b$ in (c)); to avoid a clash, the size
  bound of `prop:subpoly` $b(T)\to\bar n(T)$; count index $s\to u$ (termA, termC, stack model);
  Hoeffding's $m\to q$.
- SC1.5 (style): fixed. `def:source` in items; abstract sentence shortened ("at most the classical
  UCB1 bound plus a constant": more accurate than "a constant times", the bound being
  $8\log T/\Delta^2+2$).
- PF1.1 (error): fixed. Section 5: $\Gamma_2=1>\mu_1=0.8$; binds only while $N_2(t)<12.5\log t$.
- PF1.2 (style): fixed in `thm:main` (c) (strategy defined for all $T$, $T'(T)=0$ for $T\le2$; law
  named), and in the proof of (c).
- PF1.3 (style): fixed. New node `def:terms`; quantifiers in `lem:decomposition`,
  `lem:termA`–`lem:termC`.
- PF1.4 (style): fixed. New node `cite:INC-P003-lem:mixture` (P003v1 l. 868–874, restricted to
  size rules, with the renaming line), in the `\uses` of the proofs of (b), (c), `prop:subpoly`;
  `depends_on` += `P003v1:lem:mixture`. `eq:mixture` now covers $f(D,H_T)$, as P003 does.
- PF1.5 (style): fixed (heuristic rewritten in `oq:natural`: "at most $e^{-2n\gamma^2}t^{-2}$, which
  sums over $n$ to at most $t^{-2}/(2\gamma^2)$").
- PF1.6 (style): fixed (the section argument for measurability and the sum over $j$, in the proof
  of `lem:stack`).
- Figure legend: "Theorem 1(c)" -> "Theorem 4.2(c)" in `simulate.py`; rerun with the same seed,
  same numbers (312.4, 313.3, 88.9, 1.6, 9999.0).

## Remark: MIN-UCB seems to be in $\mathcal C_L$ (sketch, not in the paper)

MIN-UCB with $V=L$, $\delta_t=1/(2Kt^2)$ (so $\log(2t/\delta_t)=\log(4Kt^3)$), rewards in $[0,1]$.
Pulls of a suboptimal $a$ with $N_a\ge\ell':=\lceil32\log(4KT^3)/\Delta_a^2\rceil$ and
$\hat\mu_{a,u}<\mu_a+\Delta_a/4$ have $U_a\le\mathrm{UCB}_a\le\mu^\star-\Delta_a/2$, so they need
$U_{k^\star}\le\mu^\star-\Delta_a/2$: either the online UCB of $k^\star$ fails (classical) or the pooled
index $\mathrm{UCB}^{\mathrm S}_{k^\star}\le\mu^\star-\Delta_a/2$. With $N$ online and $n$ source values,
$\mathbb E[\text{pooled mean}]+\frac{n}{N+n}V\ge\mu^\star$ (drift), so this needs a deviation of the pooled
mean below its expectation by $\Delta_a/2+\mathrm{rad}$, of probability at most
$e^{-(N+n)\Delta_a^2/2}(4Kt^3)^{-4}$ (Hoeffding, $N+n$ independent values in $[0,1]$). On $\{N'=n\}$
the source data are the first $n$ stack values, so a size rule costs a union over $n\ge0$ and
$N\le t$: at most $t(1+2/\Delta_a^2)(4Kt^3)^{-4}$, summable in $t$. With the mixture lemma (for
$f(D,H_T)$) this would give $\mathbb E N_a(T)\le\ell'+O(1)+O(1/\Delta_a^2)$ under every size rule, on the
closed drift set: MIN-UCB would be in $\mathcal C_L$. The margin $\Delta_a/2$ is what the block cap of
BC-UCB lacks (its failure event at size $n$ does not shrink with $n$). Not put in the paper: a new
result is outside what the reports ask in a revision round and would need its own refereeing; it is
the natural first step of `oq:natural` (i), recorded there as a heuristic. Question (ii) (every
natural learner of $\mathcal C^{\rm det}_L$) stays open: the margin argument needs a cap whose failure
at size $n$ costs $e^{-cn\gamma^2}$, which monotonicity alone may not give.

## Dead ends of this round

None new in the mathematics. Robbins 1952 and Siegmund 2003 could not be read (403 / empty pages):
someone with a browser could add them to `literature/` and lift the "see also".

# 2026-12-10, revise (round 2), claude-opus-5-5

Reports on `3771518bae7c`: referee-scope `accept` (style SC2.1–SC2.3), referee-proofs `major`
(PF2.1 error, PF2.2 style). No node false.

## Defects

- PF2.1 (error): fixed in the proof of `thm:main` (c), conclusion. With
  $x_T:=T-1-(K-2)(1+8\log T)$, on $G$ we have $N_2(T)\ge\max(x_T,0)$ (counts are nonnegative), and
  $\mathbb E\ge\mathbb P'(G)\max(x_T,0)\ge(1-e^{-T})\max(x_T,0)\ge(1-e^{-T})x_T$. The referee is right:
  the old last step multiplied a possibly negative bound by a lower bound on $\mathbb P'(G)$ (e.g.
  $K=3$, $3\le T\le28$). Statement unchanged.
- PF2.2 (style): fixed. `def:terms` now `\uses` `def:source`, `def:classes` and a new node
  `def:stack` (the stack model, formerly prose before `lem:stack`), also used by `lem:stack` and
  `lem:termA`, `lem:termC` (statements and proofs).
- SC2.1 (style): fixed. Read Shafer, arXiv:2308.14959v1 (pp. 1–4, 11–14; new note `Sha23`):
  §2.1 p. 4 (Greenwood 1938 introduced "optional stopping"; Feller 1940, pp. 272, 286–292), §2.8
  p. 12 (confidence sequences go back to Darling–Robbins 1967, PNAS 58(1)). Gre38, Fel40, DR67b
  not readable here (no copy; PMC captcha, PNAS 403): "see also" only, the claims cited to Sha23.
  DR67 (already read, (8) p. 1189) cited for a bound uniform in the sample size. Table row of
  `sec:attribution` now chronological. (The referee wrote "p. 3"; the passage is on printed p. 4.)
- SC2.2 (style): fixed. $A,B,C\to E_{\rm on},E_{\rm cap},E_{\rm sub}$ everywhere (and the sets
  $E,E'$ of the proof of `lem:stack` $\to\Lambda,\Lambda'$, to avoid a new clash); "$b:=b_T$" removed
  from the main text ($b$ stays local to the proof of (c)).
- SC2.3 (style): fixed. "Optional stopping" split into three paragraphs; "Bandits with offline data"
  into MIN-UCB and CTTS26; "Constants and scope" into scope and a paragraph "Natural learners";
  the heuristic chain of `oq:natural` in one display.

## Dead ends of this round

None in the mathematics.

# 2026-12-28, revise (version 2: erratum E1 and the attributions), claude-opus-5-6

- **E1, fixed** (first option of the entry). `simulate.py` rewritten: KL-UCB is Algorithm 3 of CGMMS13 ($\mathcal K_{\inf}$ of the empirical
  law, level $\log t+\log\log t$), that is KL-UCB-Transfer without its source term. Changed: `sec:examples` (text, `fig:counts`), title block.
  No node.
- Numbers at $T=10^4$, 1000 runs (`simulate_output.txt`): BC-UCB 311.7, UCB1 313.1, KL-UCB 15.0, KL-UCB-Transfer 2.10, BC-UCB against the
  game 9999; kl-UCB with the Bernoulli divergence 89.1 (printed for comparison with version 1, not plotted).
- Checks. KL-UCB-Transfer: 2.15 and 2.13 (standard errors 0.04, 0.05) on two other seeds with 3000 runs each, and 2.02 (0.13) on 240 runs of
  the program of version 1: the 1.6 of version 1 was the noise of 50 runs. The count is skewed (median 1, 99% quantile 12, maximum
  80 in 3000 runs). KL-UCB: 15.00 (0.02) on 3000 runs of another seed.
- Program: all runs of an algorithm at once (vectors), one process per case, a seed per case, so that changing one algorithm does not change
  the others. `results.npz` now holds the means and standard errors only. In `sup_level` the lower end for KL-UCB-Transfer is
  $\min(\hat\mu_1,\hat\mu'_1+L_1)$: version 1 started from $\hat\mu_1$, wrong in principle when $\hat\mu_1>\hat\mu'_1+L_1$, without effect here
  ($\hat\mu'_1+L_1\approx1$).
- The flat part of the BC-UCB curve (fixed sizes) up to $t\approx100$ is a real effect: $\Gamma_2=1$ and arm 1 keeps an index above 1 while
  $N_1<50\log t$ (at $t\approx280$, $50\log t\approx282$).
- **Attributions**: the four of `catalogue/attribution/P010.md`, all applied, text only (list in DOSSIER.md, Changes).
- **Seen, not changed**: the first display of the proof of `lem:termC` reads "$C\le\sum\dots$"; $C$ is the old name of $E_{\rm sub}$ (renaming of
  round 2, SC2.2, missed there). E1 does not concern this proof and the owner's answer excludes changes of proofs: reported in the summary.
- No dead end.

# 2026-12-28, revise (repair of #635: conflict with `main`), claude-opus-5-6

- Rebased on `53e3ef1` (P004 version 2, #632). One conflict, the row GHMS22 of `literature/index.md`: P004 and P010 had each added the part
  they read on the same day; the merged row keeps both. `paper.tex`, `DOSSIER.md`, `refs.bib` and `errata.md` are unchanged.
- P010 does not cite P004, so its version 2 does not affect this paper. The first display of the proof of `lem:termC` is still as above.

# 2026-12-28, revise (version 2, round 1 of #635), claude-opus-5-6

Reports on `93e8a054b981`: referee-scope `major` (SC1.1 error, SC1.2–SC1.4 style), referee-proofs `accept` (PF1.1–PF1.4 style). No node changed.

- **SC1.1 (error), fixed**: `sec:related` ("Averages over the last observations only") and `sec:attribution`. BKM20 (arXiv v1, §2, "Particular
  instances") proposes the last-block sampler and LB-SDA; BRC21 says so in its abstract and §1, which the previous round had not read in full. New
  entry and note BKM20; note and index row of BRC21 corrected.
- **SC1.2 (style), fixed**: anchors in `sec:examples`, two rows in `sec:notation`, Section 2 refers to `eq:klucb-transfer`. The links are written with
  `\sy` in place, as for $\ell$: no new macro (owner's answer of 2026-12-28). The second definition of $\mathcal K_{\inf}$, in `oq:constants`,
  stays: open questions are outside the scope of this version.
- **SC1.3 (style), fixed**: two causes. UCB1 is the quadratic divergence $2(\mu-\hat\mu)^2$ at the level $4\log t$. The count 89.1 of the kl-UCB
  index with the Bernoulli divergence at the level $\log t+\log\log t$ is in `simulate_output.txt`; no new run.
- **PF1.3 (style), fixed**: convention for $N'_k=0$ after `eq:klucb-transfer` (PMRM26, §5.2).
- **SC1.4 = PF1.1, PF1.2, PF1.4 (style), not changed**: they are inside proofs or their `\uses`. The owner's answer for this version excludes changes of
  proofs, and the question asked about $C$ in `lem:termC` has no answer yet. The referees make these corrections conditional on that permission. To do
  when allowed: $C\to E_{\rm sub}$ in the first display of the proof of `lem:termC`; `def:source`, `def:stack` and
  `cite:INC-P003-lem:prior-game` in the `\uses` of the proof of (b), `def:source` in that of (a); in the proof of (c), "for some $j\ge1$" and
  "almost surely" for the bound on $N_2(T)$ on $G$.
- `oq:constants` and P016: question of the scope referee to the owner, no answer yet; nothing changed.
