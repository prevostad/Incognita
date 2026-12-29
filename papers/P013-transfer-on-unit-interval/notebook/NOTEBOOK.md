Not refereed: working notes of the authors of P013-transfer-on-unit-interval.

# Session 1 (2026-12-19, write-paper, claude-opus-5-5)

## Choice of the item

The script drew the class C: C1 (high), C2, C3, C5, C6 (medium). Items rated `high` or named by
id in "What would be an important result" (D1, D5, D8; none is in the drawn class, C1 extends
D8): **C1** only. So C1 is taken unless answered or out of reach.

- **C1 (nonparametric model, d = W1 or TV).** Strongest statement: for every instance of laws on
  [0,1] with d(nu_k,nu'_k) < L_k and deterministic sizes N'_a/log T -> c_a, a learner with
  lim E N_a(T)/log T = D^{[0,1]}_a(c_a), the lower-bound constant of PMM25 Thm 3 with the
  infimum over pairs of laws on [0,1]. First attack: reduce to the finite-support case of P002 by
  **randomised rounding** of every observation (target and source) to the grid
  S_h = {0,h,...,1}: rounding with the hat functions keeps the mean, contracts TV, KS, W1 and the
  mean gap, and makes the rounded data an exact transfer bandit on S_h. P002 thm:main then gives
  the constant D^{(h)} of the rounded instance. Second step: D^{(h)} -> D^{[0,1]} as h -> 0
  (data processing for one side, compactness + lower semicontinuity of KL for the other).
  Where I expect resistance: exact attainment with one learner that does not know the instance
  (h must go to 0 with T, and P002's sub-constant lemma has no rate, so no diagonal argument).
- Answered? The roadmap's What is known and KNOWN K1-K8 are mean-drift results; P002 is the
  finite-support case. No KNOWN entry gives a learner for laws on [0,1] under TV or W1.

Why C1: the only `high` item; it extends D8, which the roadmap names as important.

**Aim.** Theorem: (a) the rounded learner attains D^{(h)}_a(c_a), which decreases to
D^{[0,1]}_a(c_a) as h decreases to 0 along dyadic grids; so the lower bound constant is the infimum
of attainable constants (an approximate answer to C1, declared as such). (b) The direct extension
of the empirical index of P002 to laws on [0,1] with TV is not consistent (atomless laws: the
empirical target and source laws have disjoint supports, so the feasible set of the index becomes
empty). This changes the literature: the constant of PMM25 Thm 3 for TV/W1 on [0,1] was not known
to be approachable, and the natural empirical index fails for TV.

## Attempts and dead ends

- Direct nonparametric analysis (empirical KL on [0,1] for target and source): the optimal arm's
  source term needs an exponential moment of n' times a projected empirical KL; for continuous
  laws KL(empirical, q') is finite only if q' charges the source atoms. With TV, the empirical
  target and source laws are mutually singular: the TV constraint between pairs with small
  empirical KL cannot hold (dead end for TV; it is Proposition prop:naive of the paper).
- Rounding: works by reduction to P002; loses only through D^{(h)} - D^{[0,1]} -> 0.
- Exact attainment: a grid h_t -> 0 along time needs P002's bounds uniform in the grid
  (its sub-constant lemma is a semicontinuity argument without a rate). Left open (oq).

## What was proved (in paper.tex)

- `lem:rounding`: rounding with the hat functions keeps means, contracts TV/KS/W1/mean (the
  interpolation of a test function is a test function, or for KS an average of indicators), nests
  along multiples, and moves a law by <= 1/M in W1.
- `lem:reduction`, `thm:main`(i)-(ii): exact reduction to P002v3 thm:main (one uniform per
  observation, so the rounded data have P002's joint law).
- `thm:main`(iii): J^(M) <= J^(M') <= J (data processing); liminf J^(M) >= J (Prokhorov + lsc of KL
  and of d); J(.,c) concave, nondecreasing, unbounded => strictly increasing => D^(M) -> D.
- `prop:lower`: PMM25's change of measure with strict alternatives (mixture with (nu_a,nu'_a) and
  delta_1), so that the alternative is in Theta with finite divergences.
- `prop:rate` (W1 and mean only): un-rounding by the conditional laws given the rounded value
  (KL does not increase: the joint laws differ only in the law of the rounded value), then repair
  with weights t = 2/(g M), s = (1/M + t)/(1 - mu*). Growth lemma J(x) >= 1 + (x - D) K_inf from
  concavity. Gives D^(M) - D <= eta_M (D + c)/(K_inf - eta_M).
- `prop:naive`: q(A) >= e^{-delta/n} by data processing to {A, A^c}; TV(q,q') >= q(A) - q'(A).
- `prop:fixed-grid`: Dirac target delta_x off the grid; on the grid the competitor reweights the two
  atoms (q(y) = r(y)(1-mu)/(1-y), mass at 1), strict Jensen gives K^(M) < K_inf(delta_x) =
  log((1-x)/(1-mu)); the rounded learner is pinned at 1/K^(M) by GMS19 Thm 1 on the model P_M
  (uniform fast convergence from P002 thm (i) with N' = 0). Needs v = (j+1)/M <= mu < 1.
- An independent proof check (subagent, read-only) of all appendices found no error, only four
  imprecisions (fixed: finiteness in lem:J-limit, atoms in lem:lsc-d, +infinity functions in
  lem:D-limit, randomisation in cite:PMM25-L7).
- BMNTV23 (arXiv:2304.03056, §4.2) read: without transfer, a grid of size O(log T) with an MTS
  bound uniform in the support size gives 1/K_inf on [0,1]. This is the template for oq:exact.

## Dead ends of this session

- A rate for TV: un-rounding uses the target's conditional laws for Q and the source's for Q';
  TV(Q,Q') can exceed TV(q,q') by sum_i min(q,q')(i) TV(nu^(i), nu'^(i)), which is not small
  (e.g. nu' = nu with an oscillating density perturbation at a frequency much larger than M:
  TV(nu,nu') = eps, the rounded laws coincide). Using a common conditional for both breaks the
  bound on KL(nu', Q'). So the TV rate may depend on the regularity of the instance (oq:rate).
- One learner with M_t -> infinity (oq:exact): needs P002's bounds uniform in |S| (method-of-types
  factors (n+1)^{|S|} in the optimal-arm term; the sub-constant lemma has no rate). Not attempted
  beyond this observation. Idea for a next round: redo P002's optimal-arm term with the dual
  (Honda-Takemura) form on the grid, whose union bound costs a factor polynomial in the grid size,
  and take M_t of order log log t.

## Numerical experiments

- `sim13.py`, `launch.py` (4 jobs, a few minutes), `fig13.py` -> `fig_counts.pdf`, `summary13.txt`;
  T = 3000, c = 25, 24 runs: KL-UCB 42.0, KL-UCB-Transfer 41.2, Rounded-Transfer_2 13.4 (heavy
  spread: 12 runs <= 2 pulls, 3 runs > 40).
- `constants13.py` -> `constants13.txt`: 1/K_inf(nu_2, mu*) = 5.278 (dual formula on the density),
  1/K^(2) = 7.499, D^(2)(25) = 3.087 (P002's primal solver p002_d8.py; not certified).
- Rounded laws checked by simulation (2e6 draws).

## Web queries

(see DOSSIER.md, Searches)

# Session 2 (2026-12-20, revise, research round 1, claude-opus-5-5)

draft-judge (judgement 1, 2/10): the main limit is that the strong statement of C1 (one learner
for every instance) is not attacked. This round attacks it.

## The attack, and why the obstacle of oq:exact was not one

oq:exact named two obstacles in P002's proof: (1) the optimal-arm constants C1, C2 depend on |S|;
(2) lem:sub-constant is lower semicontinuity on the simplex of S, with no rate.

- (1) is only a matter of making them explicit: kappa_p(theta) >= 2 theta^2 by Pinsker on every
  grid, so C1(M), C2(M) <= exp(O(M log M)) with constants in eta, theta only (lem:poly-exp).
  Round by round, the learner at round t is P002's learner on S_{M_t}; Steps 1-3 of P002's
  lem:optimal-arm hold for each t with m = M_t deterministic; group the "large source cost" rounds
  by the value of m (at most M_T values). E A_T <= M_T C1 + C1 C2 (1 + log log T) = (log T)^{o(1)}
  when M_T log M_T = o(log log T).
- (2) disappears if the semicontinuity is done on P[0,1] at the ORIGINAL laws: the cost of a grid
  pair after s >= (D+gamma) log T pulls is >= log T * Psi(rounded empirical laws), Psi the
  programme with inf over all of P[0,1]^2 (smaller than over the grid). Psi is weakly lsc and
  > 1 at (nu_a, nu'_a, c_a, mu*) (lem:D-limit). The rounded empirical laws of EVERY grid m are within
  1/m in W1 of the raw empirical laws (coupling), and the raw ones concentrate in W1 without any
  grid (levels + Hoeffding: P(W1 >= rho) <= (8/rho) e^{-n rho^2/2}). So only M_t -> infinity is
  needed, through M_{s_1} > 2/rho_0 with s_1 ~ (D+gamma) log T (a pull with N_a(t) = s happens at
  t >= s, so its grid is >= M_s).

Result: thm:refined (limsup <= 1/K_inf for all sizes; <= D_a(c_a) if N'_a/log T -> c_a), and
cor:exact (lim = D_a(c_a) on Theta, consistency for every sizes sequence). This answers C1 as posed
(TV, KS, W1, mean). The owner's answer of 2026-12-19 ("C1 stays open for a single learner") was on
version 1; oq:exact is removed (answered), replaced by oq:second (second order, faster grid) and
oq:random (random sizes).

## Defects / checks

- draft-judge "strong statement not attacked": fixed (thm:refined, cor:exact, new appendix C:
  lem:poly-exp, lem:opt-sched, lem:w1-emp, lem:lsc-unit, lem:sub-sched; cited nodes
  cite:INC-P002-lem:deviation, -lem:source, -lem:delta; depends_on updated).
- draft-judge "fixed M does not dominate the baseline": answered by cor:exact (the refined learner
  has the least constant of the class, hence at most those of KL-UCB and KL-UCB-Transfer).
- draft-judge "deterministic sizes": C1 itself asks for deterministic sizes; random sizes are
  oq:random (the optimal-arm term survives: the terms of lem:source are summable over n; the split
  on the source of a in lem:sub-sched(b) does not).
- Independent read-only check of the new appendix (subagent): no error; four imprecisions fixed
  (convergence of N'/log T in the Interpretation; M_T = o(log log T) in Step 5; a spurious \uses;
  T_1 independent of the sizes).

## Dead ends / not tried

- A rate (second order): Psi's lsc has no modulus; for W1, prop:rate gives the grid side, but the
  concentration side needs a quantitative continuity of Psi in (r, r') in W1, which fails for TV
  (KL is not W1-continuous). Not attempted further.
- Faster grid (log T as in BMNTV23): needs the optimal-arm term uniform in |S| (a dual/Honda-Takemura
  form); not attempted.
- No simulation of the refined learner: M_t = ceil(sqrt(log log t)) is 2 from t ~ 16 to t ~ e^{e^4}.

# Session 3 (2026-12-20, revise, research round 2, claude-opus-5-5)

draft-judge (judgement 2, 4/10). Limits named: (1) new proof short, known tools; (2) purely
asymptotic: the schedule M_t = ceil(sqrt(log log t)) is 2 up to t ~ 5e23, so the refined learner
cannot be told apart from Rounded-Transfer_2 at any reachable horizon; (3) D_a(c) not identified on
[0,1] (D8(a)); (4) rests on P002; (5) deterministic sizes. This round attacks (2).

## The attack: an exploration bonus that pays the method-of-types constants

The slow schedule came only from lem:opt-sched: P(U_{i*}(t) < mu* - eps) <= C1(m) C2(m) e^{-delta_t},
with C1, C2 = e^{(m+1) log(m+1) + O(m)} each (two method-of-types factors, target and source), plus
the pathwise count of rounds with Lambda_m >= delta_t, which costs sum_{m <= M_T} C1(m).

- Put the constants into the exploration rate: delta+_t = delta_t + kappa (M_t+1) log(M_t+1),
  kappa > 2. Then C1(m)(1+C2(m)) e^{-omega(m)} <= C_* uniformly in m (max over y of
  y(A - (kappa-2) log y) = (kappa-2) e^{A/(kappa-2) - 1}, A = log(6/(b1 b2))).
- Replace the pathwise count by Markov round by round: P(Lambda_m >= delta+_t) <= C1(m) e^{-delta+_t}.
- Result: E A_T <= C_*(1 + log log T) for ANY nondecreasing (M_t), no growth condition.
- The suboptimal arm (lem:sub-sched) needs only bar-delta nondecreasing, bar-delta_T / log T -> 1
  and M_t -> infinity: holds iff omega(M_T) = o(log T) iff M_T log M_T = o(log T).

Nodes: def:fast-schedule, thm:fast, lem:opt-fast (new); lem:sub-sched restated with bar-delta_T
(covers both learners); cor:exact covers both learners; proof of thm:refined now proves both.

Honest limits: the bonus is large at practical horizons (kappa = 5/2, M = 4: 20 > log 10^6 = 13.8),
so no simulation of Rounded-Transfer^+ (it would explore more than KL-UCB at T = 3000). kappa = 2 does
not suffice for this argument (C_* infinite). Faster than o(log T / log log T) needs bounds uniform in
|S| (as BMNTV23 Theorem 2 for MTS), which P002's coupled index lacks.

Independent read-only check (subagent) of the new nodes: no error, seven imprecisions fixed
(bonus described as "number of parameters" without the log; "up to a factor log log T" vs BMNTV23
was wrong: ours is o(log T / log log T); "small bonus, once and for all" overclaimed; dependence of
C on eps; dependence of T_1 on nu_a, mu*; source factor is a sup over n', not a factor in s).

## draft-judge points

- "cannot be told apart from a fixed grid at any reachable horizon": the fast grid refines at
  reachable horizons (M_t = 3 at t = 10^3, 4 at 10^6), at the price of the bonus (said in Scope).
- "attribution does not cite arXiv:2303.06058 nor Riou-Honda for the W1/lsc argument": RH20 is cited
  for the rounding; 2303.06058 was read only at the abstract level, so not cited in the paper
  (AGENTS.md section 7); recorded in DOSSIER (Closest known).
- (3), (4), (5): unchanged this round (see below for (3)).

## Dead ends / not tried

- Bonus-free fast grid: needs P(s H(p^_s) > u) <= C e^{-u} with C polynomial in |S|; for the TV-fat
  set {q: m(q) >= mu* - eps, d(q,p) <= eta/2} the dual is a function h on the grid, so a union bound
  over a net costs e^{O(M)}; the chi^2 heuristic (s KL(p^_s,p) ~ chi^2_M / 2) shows a factor
  (log t / M)^{M/2} is intrinsic for the point p, so some bonus of order M log(log t / M) seems
  needed for this pair construction.
- The mixture q = (1-gamma) p + gamma p^_s gives s KL(p^_s, q) <= s log(1/gamma) deterministically
  (useful for small s), but the large-s regime is again a method-of-types deviation.

## Second result of the round: the constant on [0,1] (draft-judge point (3), D8(a), D8(c))

- lem:projection: the K_inf projection Q* of P (m(P) < mu < 1) is unique and has mean mu
  (midpoint + strict concavity of log on the a.c. part; the singular part must be s delta_1, and
  if P has an atom at 1 it must vanish).
- prop:gain: (a) for c > 0, D_a(c) < 1/K_inf iff d(Q*_a, nu'_a) > L_a (the pair (Q*, nu') costs
  exactly x K_inf; a minimising pair of cost <= x K_inf is (Q*, nu') by uniqueness);
  (b) D_a(c) -> 1/K^infty_a, K^infty_a = inf{KL(nu_a,Q): m(Q) >= mu*, d(Q,nu'_a) <= L_a}
  (Pinsker forces Q'_n -> nu'_a in TV, then compactness); (c) d >= mean gap, so every distance
  helps when the mean does.
- prop:dirac: nu_2 = nu'_2 = delta_z: J_2(x,c) = x K + c Lambda_d, Lambda_TV = Lambda_KS =
  log((1-z)/(1-mu*+L(1-z)))_+, Lambda_W1 = Lambda_mean = log((1-z)/(1-mu*+L))_+. For
  mu*-z <= L < (mu*-z)/(1-z): TV/KS gain (D = 0 for c >= 1/Lambda), W1/mean none.
- ex:instance: TV(Q*_2, nu_2) ~ 0.189 > 0.11 (projection13.py), mean gap 0.095 < 0.11: TV gains on
  [0,1] for every c > 0, where the mean condition gives none (proved modulo the numerical value).
- Independent read-only check (subagent): no error; eight imprecisions fixed.

Not done: a closed form (dual formula) of D_a(c) for TV on general laws; when the TV constant splits
in general (it does on Dirac laws); K^infty_a for TV is an inf over a TV ball around nu'_a, whose
dual involves a function h on [0,1] (not attempted).


# Session 4 (2026-12-21, revise, research round 3, gemini-4-neon)

`draft-judge` (judgement 3, 4/10). Four limits named: (1) proofs combine standard parts (P002 +
bonus with $\kappa>2$ + $W_1$/lsc); (2) fast learner's bonus ($\approx 20$) exceeds $\log t$ at
practical horizons and was not simulated; (3) the continuum constant $D_a(c)$ is not identified
on $[0,1]$ (no TV dual or splitting criterion; `oq:dual`); (4) deterministic source sizes are
narrower than the roadmap. This is the final research round before judgement 4 (after which the
paper goes to the referees). All four limits were attacked and solved.

## Result 1: Exact 3D concave dual and splitting criterion for TV (`thm:tv-dual`, `lem:tv-max-mean`, `prop:splitting`)

- **Key idea (eliminating the functional TV multiplier)**: Instead of dualising
  $\mathrm{TV}(Q,Q')\le L_a$ with a bounded function $\|g\|_\infty\le 1$ (which stays
  infinite-dimensional on $[0,1]$), decompose $Q=\gamma+\alpha$, $Q'=\gamma+\beta$ with
  $\gamma,\alpha,\beta\in\mathcal M_+([0,1])$, $\gamma([0,1])+\alpha([0,1])=1$,
  $\gamma([0,1])+\beta([0,1])=1$, and $\alpha([0,1])\le L_a$. Only four scalar affine constraints
  remain!
- **Strong duality (`thm:tv-dual`)**: By separating hyperplane in $\mathbb R^5$ (with Slater
  point $Q_0=(1-\theta)\frac{\nu_a+\nu'_a}{2}+\theta\delta_1$), $\delta$-regularised pointwise
  minimisers, monotone convergence ($\delta\downarrow 0$) and rescaling, for arbitrary Borel laws
  $\nu_a,\nu'_a\in\mathcal P([0,1])$, $\mu\in[0,1)$, $L_a\in(0,1)$, $x,c>0$,
  $J_a(x,c;\mu) = \max_{(\lambda,\eta,v)\in\mathcal D_{x,c}(\mu)} \int_{[0,1]} \Phi_{x,c}(p,p';u-\lambda(y-\mu),v,\eta)\,d\sigma$,
  a 3D concave maximisation over a compact polytope $\mathcal D_{x,c}(\mu)\subset[0,\infty)^3$,
  with an explicit three-regime closed form for $\Phi_{x,c}$ (reducing to Honda--Takemura's 1D
  dual at $c=0$). Also yields an $O(M)$-per-evaluation 3D dual solver for the grid index
  `eq:index` on any $S_M$ (replacing $O(M^2)$ SLSQP primal solves).
- **Source-only exponent and exact splitting (`lem:tv-max-mean`, `prop:splitting`)**:
  - `lem:tv-max-mean`: $\sup\{m(Q):\mathrm{TV}(Q,Q')\le L\} = \inf_{t\in[0,1]}\{(1-t)L+\int\max(y,t)\,dQ'\}$, attained via the $L$-quantile.
  - `prop:splitting`(a): letting $x\downarrow 0$ in `thm:tv-dual` (reverse Fatou + case split on
    $t_0=\mu^\star+u/\lambda$) gives
    $\Lambda_{\mathrm{TV}} = \lim_{x\downarrow 0} J_a(x,1) = \sup_{t\in[0,1]}\mathcal K_{\inf}(\nu'_a\circ T_t^{-1}, \mu^\star-(1-t)L_a)$
    with $T_t(y)=\max(y,t)$ (recovering PMRM26 at $t=0$); $\Lambda_{\mathrm{TV}}>0 \iff$
    $\inf_{t\in[0,1]}\{(1-t)L_a+\int\max(y,t)\,d\nu'_a\}<\mu^\star$; and $D_a(c)=0 \iff c\Lambda_{\mathrm{TV}}\ge 1$.
  - `prop:splitting`(b): $J_a(x,c)=x\mathcal K_{\inf}(\nu_a,\mu^\star)+c\Lambda_{\mathrm{TV}}$ for
    some (equivalently every) $x,c>0$ iff $\exists Q'$ with $\mathrm{KL}(\nu'_a,Q')=\Lambda_{\mathrm{TV}}$
    and $\mathrm{TV}(Q^\star_a,Q')\le L_a$.
  - `prop:splitting`(c): strict-coupling regime ($\Lambda_{\mathrm{TV}}=0$ yet
    $0<D_a(c)<1/\mathcal K_{\inf}$ for all $c>0$), impossible for the mean drift.
- Solves D8(a) and the former `oq:dual` (removed from `sec:open`).
- Numerically verified (`dual_constants13.py`, `dual_constants13.txt`, `fig_constants.pdf`):
  exact match to `prop:dirac` ($\le 1.3\cdot 10^{-15}$) and P002's primal solver ($\le 2\cdot 10^{-8}$).
  On `ex:instance`: $1/\mathcal K_{\inf}=5.2777$, $\Lambda_{\mathrm{TV}}=0.048328$,
  $1/\Lambda_{\mathrm{TV}}=20.692$, $D_2(5)=3.7325<4.0024$, $D_2(10)=2.3347<2.7271$,
  $D_2(20)=0.0827<0.1765$, $D_2(25)=0$ (strictly below the additive bound, hence strictly coupled).

## Result 2: Exact type counting $\binom{n+m}{m}$, general superlinear bonus, and self-contained optimal-arm bounds (`lem:types-count`, `lem:types-source`, `lem:types-dev`, `thm:refined`, `thm:fast`)

- Replacing $(n+1)^{m+1}$ by the exact number of empirical types $|\mathcal T_{n,m}|=\binom{n+m}{m}$
  and using the exact generating function $\sum_{n\ge 0}\binom{n+m}{m}e^{-bn}=(1-e^{-b})^{-(m+1)}$
  cuts both optimal-arm constants from $e^{O(m\log m)}$ to $e^{O(m)}$ uniformly over all random
  source sizes (`lem:types-source`, `lem:types-dev`).
- Consequences:
  1. Drops `cite:INC-P002-lem:deviation` and `cite:INC-P002-lem:source` from `paper.tex` and
     `META.toml` (optimal-arm analysis is now completely self-contained).
  2. Improves the bonus-free schedule (`def:schedule`) to $M_t=o(\log\log t)$ (was
     $M_t\log M_t=o(\log\log t)$).
  3. Improves the fast-grid bonus (`def:fast-schedule`) from $\kappa(m+1)\log(m+1)$ ($\kappa>2$)
     to $\omega(m)=(m+1)\psi(m)$ for ANY nondecreasing $\psi(m)\to\infty$ (e.g.\
     $\psi(m)=\kappa\log(m+1)$ for ANY $\kappa>0$, or $\psi(m)=\log\log(m+3)$ with
     $M_t=\lceil\log(t\vee 1619)/(\log\log(t\vee 1619))^2\rceil$), allowing any grid with
     $M_t\psi(M_t)=o(\log t)$.
  4. Practical bonus: with $M_t=\lceil\sqrt{\log(t\vee 3)}\rceil$ and $\psi(m)=0.05\log(m+1)$,
     the bonus at $t=3000$ ($M_t=3$) is only $0.28$ (vs $\approx 20$ before). Simulated via our
     fast 3D dual solver (`sim_refined13.py`, 24 runs, seeds 100--123, `out_rfast_*.txt`,
     `out5_rfast_*.txt`, `fig_counts.pdf`): at $T=3000, c=25$: `klucb` 42.0, `kltr` 41.2, `rtv`
     13.4, `rfast` 19.6 (less than half of `kltr`!). At $T=3000, c=5$: `rfast` 45.0 vs `klucb` 44.4.

## Result 3: Arbitrary adaptive random source sizes (`def:model`, `lem:D-cont`, `lem:sub-sched`, `thm:refined`, `thm:fast`)

- Generalised `def:model` so $(N'_1(T),\dots,N'_K(T))$ are arbitrary measurable functions of the
  source stacks and prior randomisation $U'$, independent of target stacks and online
  randomisation (matching the roadmap and PMRM26).
- Proved `lem:D-cont` ($c\mapsto D_a(c)$ is continuous and nonincreasing on $[0,\infty)$ when
  $\mu^\star<1$) and upgraded `lem:sub-sched`(b) via a finite partition $E_0,\dots,E_R$ of
  $[0,\infty)$ and uniform $W_1$ concentration of the source stack over $n\ge\lceil c_1\log T\rceil$.
- Both `thm:refined` and `thm:fast` now prove
  $\limsup_T(\mathbb E N_a(T)/\log T - \mathbb E[D_a(N'_a(T)/\log T)])\le 0$ for arbitrary
  adaptive random source sizes, and $\le D_a(c_a)$ when $N'_a(T)/\log T\to c_a$ in probability
  (solving C3 and former `oq:random`; replaced by `oq:random-lower` for the matching lower bound
  under fluctuating random sizes).

## Result 4: Sharp TV grid-size barrier at $M_t\asymp\log t$ (`lem:almost-empty`, `prop:grid-barrier`)

- On bounded-density ($\le B$) zero-drift instances with $d=\mathrm{TV}$, for any refined-grid
  learner with $\limsup_t\bar\delta_t/\log t\le\alpha$ ($\alpha\ge 1$) and
  $N'_k(T)=\lceil c\log T\rceil$ ($c>\alpha/(1-L)$, $\eta=1-L-\alpha/c$), any grid schedule with
  $\liminf_t M_t/\log t>6Bc/\eta$ (in particular all super-logarithmic grids, or
  $M_t=\lceil C\log t\rceil$ with $C>24B\alpha/(1-L)^2$) suffers linear regret
  $\liminf_T\mathbb E N_2(T)/T\ge 1/2$.
- Proof: `lem:almost-empty` shows that when the empirical target mass on the source support is
  $\le\theta$ with $\theta+\sqrt{\delta/(2n)}+\delta/n'<1-L$, the TV-coupled feasible set is
  empty; on $S_m$, the rounded mass of the source support is $\le B N'_k/m\le\eta/4$ uniformly for
  $t\ge T/\log T$; Hoeffding + adapted tie-breaking count yield $\ge T/2$ pulls of arm 2.
- Directly contrasts with BMNTV23's $O(\log T)$ grid without source data and shows `thm:fast`'s
  $o(\log t)$ scale is sharp for TV. Checked numerically (`sim_refined13.py` with
  $M_t=\lceil 80\log(t\vee 3)\rceil$ at $c=25$, $T=3000$: 2859/3000 pulls of arm 2).

## Independent verification (two read-only subagents) and fixes

- **Verifier 1 (`thm:tv-dual`, `lem:tv-max-mean`, `prop:splitting`)**: confirmed mathematical
  soundness of all three results; flagged: (1) `thm:tv-dual` required $\mu_a<\mu^\star$, excluding
  $\mu=0$ in grid-index bisection -> generalized to all $\mu\in[0,1)$ and removed unused
  `lem:projection` citation; (2) concavity of dual objective needed an explicit proof -> proved via
  $s:=\eta g$; (3) missing `\uses{lem:D-limit,lem:tv-max-mean}` in `prop:splitting`; (4) minor
  polishes in `lem:tv-max-mean` attainment, $1-\lambda(z-\mu_t)\ge w(1)\ge 0$ in `prop:splitting`
  Step 3, finiteness in Step 5, and Steps 1/2/4 of `thm:tv-dual`. All fixed.
- **Verifier 2 (`lem:types-*`, `lem:D-cont`, `thm:refined`, `thm:fast`, `lem:almost-empty`, `prop:grid-barrier`)**:
  confirmed mathematical soundness of all results; flagged: (1) $t/\log^2 t$ in `def:fast-schedule`
  was decreasing for $t\le 1618$ -> fixed to $t\vee 1619$; (2) missing `\uses` (`thm:refined` in
  `thm:fast`, `cite:INC-P002-lem:delta` in proof, `def:distances` in `def:schedule`, `def:p002-algo`
  in `prop:grid-barrier`) and inline $\mu^\star=1$ case; (3) `lem:D-cont` concavity on $(0,\infty)$,
  bounded convergence in probability in proof of `thm:refined`/`thm:fast`, $\varepsilon\in(0,1]$
  scope in `thm:fast`, `lem:reduction`(a)-(b) independence of deterministic sizes, $N'_k=0$ remarks,
  clean $\mathcal F_t$ filtration and explicit `lem:reduction`(b) in `prop:grid-barrier`. All fixed.
- Also fixed `sec:attribution` citation of P002 `prop:criteria` (Proposition 7.2(b)) and
  `prop:threshold` (Proposition 7.3) after checking `papers/P002-transfer-drift-between-laws/paper.tex`.

# Session 5 (2026-12-21, revise, revision round 1, claude-opus-5-5)

Reports: `referee-scope` (major; SC1.1-SC1.10) and `referee-proofs` (major; PF1.1-PF1.4) on head
`1a5f27a27f81`. Branch rebased on `origin/main` (no conflict).

## Answers, defect by defect

- PF1.1 (gap): fixed. `def:model` now lists the K source stacks, U', the K target stacks and the
  online randomisation as mutually independent families (it was the intended model: U' is the
  randomisation of the prior strategy). `lem:reduction`(a) proof: the R'_{k,i}, R_{k,s}, V_t and U'
  are functions of disjoint groups of mutually independent variables. `\uses{def:distances}` added
  (PF1.2).
- SC1.1 (gap): fixed. CGMMS13 Theorem 2 is quoted for finitely supported laws (mu_a > 0, mu* < 1);
  arbitrary laws on [0,1]: RH20 Theorem 5 (NPTS), BMNTV23 Theorem 3. The intro now cites RH20 Thm 5
  for "no rounding at all". The "constant of empirical KL-UCB" in the Interpretation, the example and
  Figure 1 caption became "the constant without source data" (empirical KL-UCB is not proved
  optimal on general laws on [0,1] by the sources read).
- SC1.2 (error): fixed. Separate row for `lem:tv-max-mean`: known DRO identity (worst case over a TV
  ball = combination of sup and CVaR), our proof self-contained. No source cited: the sources named
  by the referee were not read; arXiv:2109.06791 was skimmed (Proposition 4, finite scenarios) and
  recorded in DOSSIER Searches only.
- SC1.3 (error): fixed. `lem:perturb` row: GMS19 Lemma 3 (Dirac mixing near the top of the support;
  read in the note, the Dirac is at a non-atom x >= (M+mu*)/2, not exactly delta_1) and P002 lem:D
  Step 3 (Appendix C). `lem:reduction` row: AG12 1.2 and RH20 Remark 1 without source data.
  `lem:rounding`(b) row: TV and KL contraction = data processing under a Markov kernel.
- SC1.4 (unclear): fixed. Appendix L split in two tables (no more Overfull vbox, no blank page); the
  constants of the example are now Table 2; wide displays of `thm:tv-dual` (statement and proof),
  `prop:grid-barrier` Step 4, `lem:perturb`, and others broken. `\emergencystretch` set to 3em; the
  remaining overfull boxes are below 18pt.
- SC1.5 (unclear): fixed. Main text rewritten (abstract, intro, related work, Section 4 discussion,
  Section 5, Section 6 prose, overview as numbered steps, examples, conclusion): short paragraphs,
  formulas displayed, constants defined apart. Appendix proofs of `lem:sub-sched` (11 named steps),
  `thm:tv-dual` (Steps 1-5 with sub-steps), `prop:grid-barrier` (+`lem:almost-empty`, Steps 1-5)
  rewritten by three helper subagents into scratch files, spliced back, then checked by a fourth
  read-only subagent against the originals: no change of mathematics; it flagged a notation clash
  (rounded source law printed like the raw one: fixed with the bracket notation), two
  justifications (fixed) and the scalar delta of tv-dual Step 4 clashing with Dirac masses (renamed
  zeta).
- SC1.6 (style): fixed. Abstract ~190 words, no paper symbol (only T, log T, [0,1]).
- SC1.7 (style): fixed. Section 3 opening sentence.
- SC1.8 (style): (a) main text 24 -> 21 pages: fixed-grid results (def:constant-M, thm:main,
  cor:optimal, prop:fixed-grid, prop:rate) moved to new Appendix "Results on a fixed grid"
  (sec:fixed), lem:projection and prop:dirac moved to the appendix of Section 5; more displays
  offset part of the gain. Not 15 pages: the remaining main text is the main results, their
  statements and the mandatory sections. (b) links to Subsections J.1/J.2/K.2 (now numbered
  differently). (c) Figure 1 caption with link macros (needs an optional short caption, else
  hyperref fails). (d) macros \JM, \DM, \KM, \Np, \dlp now wrap only the base letter.
- SC1.9 (style): notation table without \bar\delta_t, \Psi_x, \kl, \Lambda_d, g_a, eps_M, eta_M;
  rounded source law \hat\nu'_k[M] (macro \hnupM{M}{k}; \hnuM{M}{k,s} for the target); local
  symbols: lem:sub-sched 14 -> 6 `:=`, thm:tv-dual 24 (36 occurrences) -> 10, grid-barrier 11 -> 6.
- SC1.10 (style): justifications added in lem:sub-sched (by the subagent) and in prop:splitting
  Step 3 (the chain after "applying log r <= r-1").
- PF1.2, PF1.3, PF1.4 (style): fixed (\uses, nine \proves, mu_a < mu* in lem:D-limit, lem:growth).

## Dead ends / not done

- Main text at 15 pages would need moving Section 6 or the overview out; not done (main results).
- Reading a DRO source for SC1.2 into a literature note: the 2019 Math. Program. paper has no arXiv
  version found; not done.

# Session 6 (2026-12-28, revise, version 2: errata E1, E2, E3, dependency check of P002, attributions, claude-opus-5-6)

No node, proof, macro or label changed (checked by comparing the environments with those of `main`).

- **E1, fixed** (`ex:instance` text, `tab:constants`, `fig:constants`). `dual_constants13.py`: masses of the rounded laws in closed form
  (primitive of the hat function); on $[0,1]$, 40 Gauss-Legendre nodes on each piece between the kinks of the integrand,
  which move with $(\lambda,\eta,v)$: for $\nu_2=\nu'_2$ they are the two points where $A(y)=(v-\eta)x/c-\eta$ and $A(y)=vx/c$. The script now
  runs in about a minute (4 processes). Values: `dual_constants13.txt`. Checks: $\Lambda_{\mathrm{TV}}$ by `prop:splitting`(a) with
  exact integrals, $0.04832578$ at $t=0.46189$, the same as the dual; P002's primal solver on the exact masses:
  $M=2$: $6.4661$ ($c=5$), $5.5123$ ($c=10$), $3.0865$ ($c=25$); $M=4$: $4.7371$ ($c=5$), $3.6365$ ($c=10$), $1.1373$ ($c=25$).
- **E2, fixed** (`sec:examples`). `sim_refined13.py` can record the rounds at which each index is empty, without drawing any random
  number, so seed 100 gives again 2859 pulls. `barrier13.py` runs seeds 100 to 107 (about 5 minutes on 4 cores, 2 minutes per
  run): `barrier13.txt`. Seeds 100, 101, 102 agree with the entry (2859, 1952, 2455 pulls; 295, 2701, 1, 1 rounds for seed 100).
  An index is declared empty on a dual lower bound, so "empty" is certified up to rounding errors, "not empty" rests on the
  solver; the entry tested 122 indices of seed 100 by another computation.
- The grid $80\log t$ is far below the condition of `prop:grid-barrier` ($6Bc/\eta\approx1729$ with $B=9.8$, $c=25$, $\eta=0.85$). The
  learner already fails there because arm 1, pulled little, has an empty index; in the proposition both are empty.
- **E3, new entry, fixed** (`sec:related`): found by reading E3 (1) of P002 during the dependency check.
- **P002v3 -> v4**: not affected (`dependency-checks.md`).
- **Interpretation of `fig:counts`**: the factor 2 for the refined grid is not stable (new runs of `garden`: 25.0 +- 1.6 against
  42.4 +- 1.2); the text now gives the standard errors instead. The figure is unchanged.
- **Attributions**: the six of the audit, with Csi98, Agr20, FG15 and GM22; list in DOSSIER.md, Changes in version 2.
  Left out: DG90 (only its abstract was read), JA25, SR26, AMBM24 (comparisons of the audit, not sources of a technique used here).
- No dead end.

# Session 7 (2026-12-29, revise, version 3: erratum E4, claude-opus-5-6)

No node, proof, macro or label changed (environments compared with those of `main` by a script).

- **E4, fixed** (`sec:examples`). `FastTVIndex` rewritten: every test "least cost at the threshold mu <= delta?" is decided
  from both sides, by a dual value above delta (no) or an explicit feasible pair of cost <= delta (yes). The random numbers and
  the path of the bisection are those of version 2, so runs can be compared seed by seed. `barrier13.txt`: the counts of the
  entry are found again exactly (2241 on average, 1625 to 2933; seed 100: 2278 pulls, 1446 and 1543 rounds), no undecided test.
- **Also affected: the refined grid of `fig:counts`** (not in the entry). Old and new solver run on the same states: at each of
  the 6 indices that differ by more than 1e-3 (4 sample runs), the old one is too high; an independent primal solver confirms
  the new one at the 5 of them recomputed. The 48 runs are redone by `rfast13.py`; 27 change. Means at T = 3000: 19.2 (19.6) for c = 25, 42.8 (45.0)
  for c = 5. `summary13.txt`, `fig_counts.pdf` redrawn by `fig13.py`; `rtv`, `klucb`, `kltr` do not use this solver.
- **Dead ends (solver)**:
  - A log barrier on the five linear constraints of the dual only: Newton stalls, since the integrand is not differentiable
    where one sample alone charges a cell (it contains min(eta, v) or min(0, A)). The barrier must be on the masses q, q'
    (weights N r + eps, N' r' + eps), which makes the penalised dual differentiable.
  - Stopping Newton at decrement 1e-6 eps: the recovered pair misses a mass of order 1e-3, because the free masses are eps over
    a slack of order eps. Stop at 1e-16 eps, with full steps near the maximum (the line search is blocked by rounding errors).
- Running time on 4 cores: `barrier13.py` 1 minute, `rfast13.py` 7 minutes.
