Not refereed: working notes of the authors of P020-many-arms-constant.

# 2027-01-01, write-paper, claude-opus-5-6

## Choice of the item

Class C was drawn. Items rated `high`: C3, C8, C12, C13, C14, C16, C17. Kept (at most four, those whose
full answer would change the literature most):

- C3: the minimax constant of the K-armed bandit for many arms; concerns everybody who quotes sqrt(KT).
- C13: second order in linear bandits, no second-order constant is known in any structure.
- C14: one policy optimal at three orders and in the worst case.
- C12: second order on all laws of [0,1].

(C8 is computational and about one class; C16 and C17 build on the anytime game and C17 needs C3 first.)

**C3.** Strongest statement: `V_K/sqrt K` converges, the limit is strictly larger than
kappa = 0.9025, and an explicit policy brings the upper constant (2.83 today) close to the lower one.
First attack: with many arms the good arms are few and hidden; once found they cost nothing to exploit, so the
game becomes a search. (a) Existence: compare K arms with N >> K arms by hiding the K real arms among
simulated ones. (b) Strictness: after finding a good arm one cannot know whether a better one exists.
(c) Upper bound: explore along lines X = A s - beta, commit to the best arm found.
Expected resistance: the law of the other arms is arbitrary and unknown, and gaps are unbounded.

**C13.** Statement: coefficient gamma(m) = (m-1)/2 - 3/2 or similar when the confusing alternatives have
dimension m. First attack: Laplace mixture over the alternatives in the lower bound, self-normalised
boundary for the upper bound. Resistance: uniformity in theta (constants chosen before theta) near
degenerate geometries where the Graves-Lai optimum is not unique.

**C14.** Statement: run a near-optimal core of the limit game and switch to MA3-UCB when the gaps are
non-local. First attack: as KL-UCB-switch. Resistance: the core of P001 is not explicit, and the
-log log log T term leaves no room for the cost of the switch.

**C12.** Statement: coefficients -3/2 and -1/2 on [0,1] away from point masses, other values near them.
First attack: mixture over tilted laws. Resistance: arms close to a point mass.

**Chosen: C3**, because the three parts of the attack looked within reach, and because the full answer
closes the question. Theorem aimed at: `lim_K V_K/sqrt K` exists; it is > kappa; it is at most an
explicit constant near 1. It would replace sqrt 2 sqrt(KT) (rewards in [0,1]) by about 0.53 sqrt(KT),
asymptotically, against a lower bound 0.4513 sqrt(KT).

## Attempts and ideas

- Scaling: arms have drift g_k, total time K. Risk = (1/K) sum_k (M - g_k) S_k.
- Needle lemma: under the null world, the average over the arms of log L_j is -(a^2/2) y + o(1)
  *pathwise* (the average of the noises has variance y/K). So an unfound arm of height a has weight at
  least exp(-a^2 y/2), whatever the policy. y = time per arm explored.
- "Ideal-rate game" (every height found at rate a^2/2): value kappa with at most two good arms (numerical
  LP, scratch script not kept). So two heights alone do not beat kappa through the needle lemma.
- With decoys (five arms at 1.60 and one at 3.51, probability 0.072, against one arm at 1.60) the Bayes
  value of the ideal-rate game is about 0.914 (numerical, dynamic programming). Kept as a remark.
- Dead end: fixed slope for the upper bound. Heights M large then cost of order log M, because
  the time at which one may stop with best arm b is log(1/s)/(2 alpha s). Slopes must decrease with time.
- Dead end: assuming that the other arms are all equal. For a general law of the other arms, arms far
  below cost more than nominal when the best arm found is low. Fixed by Wald's identity:
  (A - g) E S = beta for every g, so only the harmonic mean of A - g matters.

## How the proof changed

- Unbounded drifts. First plan: treat all drifts at once in the hiding argument. The second moment of the
  likelihood ratio is exp(gap^2 L), so the drifts must be bounded before q -> infinity. Hence the reduction
  to [-log K, log K] (`lem:box`), with a reference arm drawn from a run of a near-minimax policy.
- Hiding. Comparing the laws of the two worlds is not enough: the real arms are a fraction 1/q of the slots,
  so an error on their time is invisible in the risk of the large policy. Pairs of hidden arms give the
  second moment of the time spent on real arms (`lem:budget`).
- Lower bound. The dynamic programme (0.914) was replaced by a closed formula L(a,a',d,p), weaker (0.90985
  at its maximum) but with a short certificate.
- Upper bound. The schedule is three rational formulas, so the certificate has no table. An optimised
  schedule gives about 1.04 in double precision; not certified.

## Programs

- `certificate.py lower` and `certificate.py upper`: the two computations (0.90978 and 1.0561011, 4529 cells).
- `experiments.py`: the four policies, K = 300, T = 120000, outputs `out_*.csv`, figure `fig_regret.pdf`.
- `limit_process.py`: limit of the risk of STC on the same instances (maxima 1.037 and 1.016).
- `more_arms.py K M REPS CONF`: finite STC with more arms.

A bug worth knowing: the finite STC first gave 1.3 to 1.5 where the limit is about 0.91. The overshoot of a
test was carried to the next phases in units of reward, which made an arm skip the early phases. Carried in
units of time, the values agree with the limit (K = 3000, M = 6.5: 0.91 +- 0.13 against 0.904).

## Searches (2027-01-01)

Web searches on the minimax constant of bandits as the number of arms grows, on sharp constants for
sqrt(KT), and on quickest search among many Brownian motions. Nothing found on the limit in K. Found and
added to the bibliography: DET26 (search among three Brownian motions, fixed time). The remark of GKL16 on
a factor sqrt(log K) concerns their policy UCB* only.

## Checks

- A second agent session read the proofs without the notes, and recomputed both constants
  (0.909838 for L, 1.0542 for the maximum of the risk function on a grid). It found no gap; its small
  corrections are applied. It did not check P001, the simulations or the bibliography.

# 2027-01-01, revise (research round 1), claude-opus-5-6

Report answered: draft-judge, 7/10. Limits named: constant not identified, commitment not known to be optimal, small strict gap,
constant 1.057 not the best of its method, no rate, BP13 not discussed.

## What was proved

- **Commitment is free** (`thm:commit`; it answers the former question `oq:commit`, removed). The hiding policy of `prop:hiding` already
  explores and commits: each real arm is pulled at most polylog(K) units of time, then a single arm. As "explore, then pull one arm"
  is an empty definition (every policy commits at its last pull), `def:commit` caps the own time of every arm before the commitment.
- For all drifts the reduction `lem:box` had to be redone: the failed arms were copies of the reference arm J, which could then be
  pulled for a long time before the commitment. Now they are simulated, and the time saved goes to the better of J and the chosen arm.
- **Worst instances** (`thm:structure`): the large policy needs to be good only for the learned background plus the at most n_0
  exceptional arms. The learned law takes finitely many values (means rounded to multiples of e_0), so that q and n can be chosen
  before the run.
- **One-sided rate**: every error of the hiding argument is O(Lambda^{-1/4}); `lem:box` is uniform for eps >= 3 Lambda^{-1/3}, which gives
  (log K)^{-1/6}. Nothing on the other side: it would need to know how fast the supremum in `thm:structure` is approached.

## Attempts and dead ends

- **Better constants.** Same method with a free schedule (splines, double precision): about 1.045 for an unknown background, about 1.01 if
  the background is known to be delta_0. Slopes that depend on the best arm found gain almost nothing (`adaptive.py`: 1.018 without,
  1.017 with, on a coarse grid and a local optimiser). So, with line tests and decoys found at the worst times, 1.01 looks like a floor: not worth a
  new certificate. To go lower one must use that the decoys are found at random times.
- **One hidden arm of unknown height** is worth only kappa: the slope a*/2 alone has a risk at most kappa for every height (checked
  numerically on a grid of heights up to 60; the maximum is at a*). So all the excess over kappa comes from not knowing whether to stop.
- **Is delta_0 the worst background?** (now `oq:background`). For a background F of maximum 0, the innovation X_t - int E[x|past] ds is a
  Brownian motion without drift, and a hidden arm of drift H has there the drift H - E[x|past] >= H. So a policy for delta_0 can be
  run on F. The cost per unit of time is larger by g = -E[x|past]. Slowing the clock by A/(A+g) compensates if H/2 <= A <= H, but H
  is unknown: for H small the background F is strictly harder (exploring costs something even without a hidden arm).
- **v_K <= v_infinity for every K?** Would follow from hiding without error; false start, the background must be learned.

## Most promising next attack

An exact search game for F = delta_0: the learner chooses stopping rules of a Brownian motion, the hidden arms are found at random times.
Lower bound: replace the separate rates a^2/2 of `lem:needle` by the optimal stopping problem min E_0[sum_i w_i exp(u_i X - u_i^2 s/2) + c s].

# 2027-01-01, revise (research round 2), claude-opus-5-6

Report answered: draft-judge, 7/10 (judgement 2). Limits named: only iterated limits, nothing for finite K; "finitely many" good arms not
quantitative; the policy of `thm:commit` not explicit; the comparison with GKL16 changes two things; constant not identified; BHJK20 missing.

## What was proved

- **All horizons at once** (`thm:main`(ii), `prop:profile`). Key remark: the hiding argument never needed Gaussian rewards, nor T -> infinity first. With
  simulated arms of the same type as the real ones (two-point rewards) it compares K arms and Kq arms at the *same ratio* T/K. This answers the former
  question on few pulls per arm (`oq:joint`, removed).
- **Polynomial errors.** The errors (log K)^{-1/6} came from union bounds over the K arms (`lem:box`, removed). The comparison of the worlds only
  needs that the real arms look like the learned law *on average* (`ass:play`), so the tests can be short. The good arms are then polynomially many in 1/eps.
- **Gaussian rewards at every horizon** (`prop:gauss`): cut one real reward into many small ones with a Gaussian bridge; cost one pull per arm.
- **Exact lower bound for [0,1]** (`lem:unitlower`): the exit sign of an interval is independent of the exit time, also with a drift.
- **The profile is not monotone** (`prop:profile`(v)), seen on the figure: (2/3)^{3/2} = 0.5443 > 0.5285.
- **Short horizons** (`prop:short`): for T <= K/2 - 1 the minimax regret is known within 1/4. Ballot-type identity for the test "leave at a loss if
  losses > pulls/3". With "pulls/k": Step 4 of the proof allows r up to 4/7 for k = 3, and the detection of a best arm of mean 1 - delta needs
  (r/2)(1 + (k-1)/(1 - r/2)) <= 1, that is r <= 4 - 2 sqrt 3 = 0.536 for k = 3 and 0.417 for k = 4. So k = 3 is the best of this family.

## Attempts and dead ends

- **Direct Gaussian approximation of all the arms** (KMT, or Lindeberg on the whole path): needs T much larger than K^2, because some arm always has a bad path.
- **First version of the screening cost**: E G^+ <= D + 3 c_0 is too crude (eps^3 * eps^{-4}). One needs E G^+ <= 3 c_0, from the two runs of MOSS.
- **Arms that fail the screening**: their slot must be redrawn from the posterior at the own time L, as in world B; the first version kept the level. Found by the
  second reader. No cost, because these slots are simulated.
- **Mean-field search problem for v_infinity** (N = infinity): not started; it is the way to the value of the constant.
- **Play the winner** (leave at the first loss) for short horizons: fails when the best mean is 1 - T^{-1/2}: the good arm is found, then lost.

## Programs

- `profile_bounds.py run | plot`: bounds on the profile, and MOSS and KL-UCB++ on K = 300 Bernoulli arms (`out_profile.csv`, `fig_profile.pdf`).
- `short_horizon.py`: simulation of `prop:short` and `lem:ballot`, under a minute.

## Checks

- A second agent read `paper.tex` without the notes, twice. First pass: appendices B and C, `lem:needletwo`, end of the proof of `thm:upper`: one mismatch (the failed arms,
  above), repaired, and seven small corrections, applied. Second pass: `prop:short` and the repairs: no gap. It computed the regret of the policy exactly for
  K <= 16 on a grid of instances: always at most the *lower* bound T - T(T+1)/(2K). It did not check the certificates, the simulations or the cited results.
- `certificate.py` was run again, unchanged: 0.90978 and 1.05611 (4529 cells). `experiments.py` was not run again: nothing in it changed.
- `profile_bounds.py run`: about a minute and a half to a few minutes; 15 pairs at most per ratio, 60 runs per pair.

## Most promising next attacks

- Is R*_K(T) = T - T(T+1)/(2K) exactly for T <= K/2? The exact computations suggest it. And up to which ratio: if it holds at r = 2/3, where the formula is
  maximal, one gets the value of the profile at its probable maximum.
- The mean-field search problem for F = delta_0 (see round 1).


# 2027-01-02, revise (revision round 1), gemini-4-neon

Reports answered: `referee-scope` (`SC1.1`–`SC1.12`) and `referee-proofs` (`PF1.1`–`PF1.5`) on head `71c3b7496a1f`.

## Defects resolved

- **PF1.1** (`def:stc`): fixed. Specified $I$ as the smallest *nonnegative* integer with $10^6\cdot 2^I\ge 4\lceil\log K\rceil$, and set $\delta:=\min(\lceil\log K\rceil^{-1/4},\alpha_m/2)$ so $\delta\in(0,\alpha_m)$ for all $K\ge 2$ while agreeing with $\lceil\log K\rceil^{-1/4}$ for large $K$ (Appendix F.1 notes this).
- **PF1.2** (`lem:reference`, Step 1; `def:hide`, Step 2): fixed. Handled the degenerate case $|\mathcal K|=1$ explicitly ($M'-g_{I'}=0$, so \eqref{eq:random-pull} holds trivially) before invoking `cite:AB09-thm5` for $|\mathcal K|\ge 2$.
- **PF1.3** (`lem:scale`, `prop:gauss`): fixed. Added `\proves{lem:scale}` and `\proves{prop:gauss}` to their appendix proofs.
- **PF1.4** (`def:twopoint`, `lem:scale`, `prop:gauss`, `lem:confirm`): fixed. Added the four missing `\uses` entries (`def:risk`, `def:value`, `def:vk`, `lem:background`).
- **PF1.5** (`def:risk`, `lem:needle`, `cite:AB09-thm5`): fixed. Made "$n\ge 1$ an integer" explicit in `def:risk`, added $K>r$ in `lem:needle` (and the preceding paragraph), and added an introducing sentence and renaming line before `cite:AB09-thm5`.
- **SC1.1** (`sec:attribution`, `refs.bib`): fixed. Replaced the wrong credit to `P001 Theorem 4.3` for the truncated-likelihood-ratio Jensen argument in `lem:needle`/`lem:needletwo` with "source not known", noting that `P001 Theorem 4.3` instead obtains $\kappa$ via `GMS19` (6) and joint convexity of `kl` from `GMS20` Section 3 (added `GMS20` to `refs.bib`).
- **SC1.2** (`sec:attribution`, `refs.bib`): fixed. Credited `AG12` (Section 1.2, Algorithm 2) for Bernoulli rounding in `lem:unit`(i) and added `AG12` to `refs.bib`. Also added `BCZ97` alongside `BP13` (as discussed in `BP13`), and noted the classical log-concave decreasing mean excess property (`lem:line`) and classical random-round simple-regret conversion (`lem:reference`) in prose without citing unread works not in `literature/bibliography.json` (per AGENTS.md §7).
- **SC1.3** (`sec:cited`, `cite:AB09-thm5`, `cite:INC-P001-prop:u-local`): fixed. Added an introducing sentence and renaming line before `cite:AB09-thm5`, and credited `P001` Proposition 4.2(b) in prose for the supremum identity over $M$ (not used in any proof).
- **SC1.4** (`lem:scale`, `prop:gauss`, `lem:unitlower`, `lem:line`, `lem:worldA`, `lem:block`, `prop:hiding`, `thm:lower`, `prop:short`, `prop:stc`): fixed. Added right-hand justifications (`&& \text{(...)}`) on every transforming line of every appendix `align*` block, and added *Setting.*/*Goal.* blocks (B7) to `prop:hiding`, `thm:lower`, `prop:short`, and `prop:stc`.
- **SC1.5** (`def:stc`, `alg:stc`, `thm:upper`, `ex:instance`, `def:decoy`, `sec:setting`, `sec:main`, `prop:stc`, `lem:learn`, `lem:tail`, `lem:certlow`, `sec:notation`): fixed. Removed `\Lm` (`\Lambda := \lceil\log K\rceil`) throughout the entire paper and Notation table, writing `\lceil\log K\rceil` directly; inlined $a^2/2$ in `def:decoy` and `lem:certlow` (keeping $\lambda:=a^2/2$ local to the proof of `thm:lower`); dropped unused $A_t$ (Section 3.1) and $a^\star$ (Section 4); trimmed local symbols in `prop:stc` (inlined $m$ and $\beta_i$).
- **SC1.6** (`sec:related`, `sec:setting`, `sec:main`, `sec:upper`, `sec:examples`, `sec:open`, `lem:learn`, `prop:stc`, `lem:tail`): fixed. Split long paragraphs in Sections 2, 4, 9, 10, and `prop:hiding`; displayed parameter definitions in `def:vk`, `def:schedule`, `def:stc`, and `prop:profile`; broke up dense paragraphs and displayed load-bearing inequalities with one definition per sentence in `lem:learn`, `prop:stc`, and `lem:tail`.
- **SC1.7** (`sec:related`, `tab:comparison`, `refs.bib`): fixed. Credited `ACFS02` (via `GMS19` Appendix B.1) for `1/20` and added `CBL06` Theorem 6.11 (`1/8` via `GMS19` Appendix B.1; `0.1365` via `LWKW26` Section 5.2) in Section 2 and Table 1.
- **SC1.8** (`sec:app-lower`, `sec:app-upper`): fixed. Added two-sentence opening paragraphs at the start of Appendices D and F.
- **SC1.9** (`alg:stc`, `def:stc`, `sec:hide`, `sec:app-upper`): fixed. Moved Algorithm 1 after `def:stc` (with `[htbp]`, appearing after `def:stc` in the PDF); renamed `e_0` to `\eta_0` in Appendix F.1 (`eq:params`, `lem:learn`, `prop:stc`); eliminated the redundant alias `\delta:=\varepsilon` in Appendix C.3 (`def:hide`, `lem:confirm`, `prop:hiding`) so `\delta` is not overloaded across C.3 and Section 7/F.
- **SC1.10** (`lem:line`, `lem:ratio`, `lem:reference`, `lem:background`, `lem:confirm`, `lem:needletwo`, `lem:tail`): fixed. Added a concise `\emph{Idea.}` paragraph at the start of each of the seven proofs.
- **SC1.11** (preamble, `def:schedule`, `alg:stc`, `sec:overview`, `sec:examples`, `ass:play`, `prop:play`, `lem:confirm`, `prop:stc`, `sec:notation`): fixed. Added `\protect` inside `\sy` and `\STC`; used `\STC` and `\prof` everywhere after definition; moved `\dt{s:Fh}` to Algorithm 1 and `\dt{s:lev}` to `ass:play` (removing the lone main-text use of `\lev` in Section 8); added `(see the proof at the end of Subsection~\ref{sec:play}).` after `prop:play`; used `:=` in `def:schedule`; replaced "by the same argument" with "by the argument of Step~3" in `lem:confirm` Step 4.
- **SC1.12** (`sec:examples`): fixed. Added a `\paragraph{Reproduction}` block naming `notebook/experiments.py`, `notebook/more_arms.py`, and `notebook/profile_bounds.py` with their commands and random seeds.
