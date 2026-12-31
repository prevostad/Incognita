Not refereed: working notes of the authors of P012.

# Session 1 (2026-12-19, write-paper, claude-opus-5-5)

## Choice of the item

Drawn class: C. Named items: C1 (high), C4 (high), C2, C3, C5 (medium). The roadmap's
"What would be an important result" names no id. Items rated high: C1, C4.

- **C1 (explicit remainders).** Strongest statement: a learner of M0 with
  E N_a(t_l) <= x^2 L_l / K_a + C(nu) L_l^alpha + r_l, alpha < 1, C(nu) polynomial in 1/K_a,
  1/(1-m*), K. First attack: re-analyse HY (P000) with its parameters made explicit, replacing the
  existential epsilon-arguments (leader, rejection, water level) by deviation bounds with explicit
  exponents; tools: the deviation inequalities of n K_inf (P000 lem:lowerdev/upperdev), a
  quantitative water-level lemma. Expected resistance: the x = 1 water-level/chain argument and the
  consistency threshold hat Lambda, whose remainders are, by P000's own account, astronomically
  large; an exponent alpha < 1 needs a new algorithm, not a re-analysis.
- **C4 (the factor x^2 in other bandit models).** Strongest statement: for every structured class
  in the sense of Combes-Magureanu-Proutiere (2017), x^2 C(theta) is the batch-end constant (lower
  bound for every consistent learner, attained in M0). First attack: the "boundary tilt" lower bound
  of P000 needs, for each confusing instance, nearby instances of the class on both sides of the
  decision boundary; a class without such a boundary (a finite class) should escape it. So first test
  the conjecture on finite classes: the one-batch argument (change of measure at horizon t_{l+1})
  gives x C(theta) for every class; an upper bound linear in x for finite classes would refute (i).
  Expected resistance: the upper bound must make the decision at t_l right with probability
  1 - t_{l+1}^{-1}, which needs a two-sided test (Chernoff information, not KL), and a learner of M0
  that does not know x.

Choice: **C4**. Reason: a refutation of the natural conjecture (C4(i)) in a class of the CMP17
framework changes what the literature can expect from the x^2 phenomenon: it is a property of
classes with a decision boundary, not of batching itself. The first attack above already gives a
plausible complete proof route (lower bound x C(theta) in every structured class; upper bound
x c(theta) in every finite class, with an exact match x C(theta) in a family of finite classes).

Target theorem (thm:main):
(a) every structured class, every grid, every learner consistent at batch ends:
    liminf_l R(t_l)/log t_{l+1} >= C(theta);
(b) every finite class: a learner of M0 (not knowing x), for every grid with x_l -> x in [1, inf):
    limsup_l R(t_l)/log t_l <= (1+eps) x c_w(theta), c_w a Chernoff-information constant;
(c) a two-instance class where c_w = C: the constant is exactly x C(theta) for every x >= 1,
    so x^2 C(theta) is not a lower bound for any x > 1.

## Known? (searches)

Search agent, about 17 queries (list in DOSSIER.md): nothing on structured or finite-class bandits
under imposed batch ends with a first-order constant. Closest: QW26 (adversarial ends, orders only,
unstructured), Ren-Jin-Xu ICML 2024 (structured linear, but a learner-chosen grid of 3 batches),
JTXHXG21 (chosen grid). The x^2 phenomenon itself is known only for the class P (P000).

## Attack and how it went

1. Lower bound. P000's one-batch lemma (observations O_l = rewards up to t_l + actions up to
   t_{l+1}) carries over verbatim to any class, with the alternatives taken in Theta: gives
   sum_b E N_b(t_l) KL(theta_b, lambda_b) >= (1-o(1)) log t_{l+1}, hence x C(theta) when
   Lambda(theta) is finite. For infinite Lambda(theta) the uniformity in lambda fails (the usual
   Graves-Lai compactness issue with infinite KL); only item (i) is claimed there.
2. Why the boundary tilt of P000 fails in a finite class: it needs a law at the decision boundary
   and instances of the class on both sides, arbitrarily close in KL. A finite class has none.
3. Upper bound, first idea (dead end): explore arm b up to (1+eps) x_l w_b log t in batch l+1.
   Fails to be tracked on grids with small batches: the target jumps at batch starts by
   (x_l - x_{l-1}) log t_l, which a short batch cannot fill. Fix: the level
   (log t)^2 / log t_l (a running maximum over past rounds), which is continuous across batch
   ends up to 2/t_j and reaches x_{l+1} log t_{l+1} at the end of batch l+1. Then a Lindley
   recursion on the integer deficit gives tracking within a constant (lem:tracking).
4. Decision rule. With the truth theta and an alternative lambda, the error that matters is
   P_theta(MLE = lambda), which must be <= t_{l+1}^{-1} because a wrong decision costs a whole
   batch. Markov on (Lik_lambda/Lik_theta)^s with adaptive counts: e^{-sum n_b Ch_s}. This is a
   Chernoff coefficient, not KL; KL is the exponent of the error under lambda, which is what the
   lower bound sees. Hence the gap C(theta) <= c_w(theta).
5. Exact case: a pair where the likelihood ratio is deterministic under the truth (arm 2 Dirac
   at 0 under theta, Bernoulli(p) under lambda): Ch_1(theta_2, lambda_2) = KL(theta_2, lambda_2)
   = log 1/(1-p), and in the other direction Ch_0(lambda_2, theta_2) = log 1/(1-p) (KL infinite).
   So c_w = C exactly, constant x C for every x.
6. Summability of the wrong batches: B_{j+1} t_j^{-(1+eps) x_j} <= sum over rounds t of the batch
   of t^{-(1+eps) x_j / x_{j+1}}: summable since x_j / x_{j+1} -> 1. Works for every x >= 1,
   batches of size 1 included.

## Heuristic on general finite classes (not proved; became oq:finite)

Two instances with full-support laws on arm 2 (Bernoulli(q) vs Bernoulli(r)): at t_l the decision
must have both errors <= t_{l+1}^{-1}. If the information is gathered by t_{l-1}, the batch-l
samples need not be controlled (x^2 regime); if it is gathered in batch l, its fluctuation under
the truth must be controlled at level e^{-L_{l+1}}, which needs n >= A(1+s)/Ch_s (one-sided
threshold A) or n >= A/Ch_{1/2}-type (MLE). So the true constant of such a class is probably
strictly above x C(theta) for some x, a large-deviation fixed point. For symmetric Gaussians,
Ch_{1/2} = KL/4.

## Numerical experiments

`simulate.py` (2 s): class Theta_p with p = 3/4, grids t_l = ceil(4^{x^{l-1}}), x in
{1.25, 1.5, 2, 2.5, 3}, ends up to 1e18 (exact per-batch simulation; FEML exact).
- FEML count / log t_l at the last end: 1.015, 1.21, 1.62, 1.99, 2.40, on (1+eps) x / log 4.
- IMED with frozen statistics: about 1.25 to 1.32 for every x (the sequential level 1/log 2 of the
  class P minus lower-order terms). Below the lower bound x/log 4 for x > 2: by prop:lower it cannot
  be consistent on Theta_p there (if its counts behave as observed).
- Thompson sampling of KO21b (Gaussian, frozen posterior): counts grow polynomially (tens to
  hundreds of log t_l): a frozen sampling probability over a batch of size about t_{l+1} gives a
  polynomial share; its guarantee needs sub-polynomial batch sizes.
- FEML under theta^p: expected regret at the last end <= 1.4 (closed form).
A first version used Beta-Bernoulli TS, which is not KO21b's algorithm; replaced.

## Review

An independent proof check (a fresh agent, read-only) found no gap; three minor wording points,
fixed: lem:tracking stated for t >= max(r_0 - 1, t_1 + 1); def:consistent written for a subset E
of P with "Delta_b > 0" (so that P000's consistency on P is the same notion); a vacuous remark on
C = infinity replaced by the fact that C is finite when Lambda is finite.

# Session 2 (2026-12-20, revise, research round 1, claude-opus-5-5)

## The judge's report (3/10) and the choice

draft-judge (judgement 1): only the easy half of C4 (finite classes); the owner (2026-12-19)
places the interest of C4 in infinite classes and asked for the conjecture "x^2 returns when the
alternatives accumulate at the boundary". The general finite case not tight; the exact case
degenerate; ingredients routine.

Choice: attack the strong statement on the infinite side, C4(i) for every structured class whose
alternatives accumulate at the boundary, and C4(i)+(ii) for a parametric class where an upper
bound is available (Bernoulli bandits, via HY of P000). The general finite case (oq:finite) stays
open: a lower bound seeing the error under the truth needs a new idea; the boundary result is
both the owner's question and the larger change of what the paper says.

## Attack: two batches ahead in a structured class

Definition (boundary alternatives): lambda0 (laws on [0,1], not necessarily in Theta) with
lambda0_a = theta_a (a = opt(theta)), KL(theta_b, lambda0_b) < inf, and for every delta > 0 two
instances lambda-, lambda+ of Theta with the law theta_a on a, opt(lambda-) = a, opt(lambda+) != a,
KL(lambda0_b, rho_b) <= delta and KL(theta_b, rho_b) <= KL(theta_b, lambda0_b) + delta.
C_boundary(theta) := LP of C(theta) with the constraints of the boundary alternatives.

- C_boundary <= C (lambda+ is a confusing instance and delta -> 0).
- Finite class: no boundary alternative (pigeonhole on a sequence delta = 1/n gives
  lambda- = lambda+). So the dichotomy: finite classes x C (this paper), accumulating boundaries
  x^2 C_boundary.
- Lower bound (P000's mechanism, with the whole instance): tilted measure Q, rewards up to
  t_{l-1} from theta, rewards of batch l from lambda0. On the observations O_l (rewards to t_l,
  actions to t_{l+1}), P_rho(F) >= E_Q[1_F e^{-S^rho}] (density of the history), and Q = P_theta
  on the rewards to t_{l-1} and actions to t_l (batched). The batch-l rewards of the sub-optimal
  arms cost <= delta each; their number is <= C log t_{l+1} with probability >= 1 - c'/C by the
  logarithmic counts (Markov), which replaces P000's tightness. a = opt(theta) costs nothing:
  same law under theta, lambda0, lambda+-.
- Typical values without bounded log-likelihood ratios: reward stacks, two per arm (one for the
  rounds to t_{l-1}, law theta_c; one for batch l, law lambda0_c); the sup over n of the centred
  partial sums minus n eps_H is a.s. finite by the strong law (only KL finite is needed: the
  negative part of the log-likelihood ratio has mean <= 1), and its law does not depend on l.
  This is simpler and more general than P000's Hoeffding bound (which needed bounded ratios).
- LP with infinitely many constraints: no duality needed. The normalised counts are bounded
  (logarithmic counts), so along a subsequence they converge; the limit satisfies every boundary
  constraint (finite sums of finite divergences pass to the limit).
- Bernoulli class Theta_B (all Bernoulli instances with a unique best arm): the K-1 boundary
  alternatives theta with arm b replaced by Ber(mu*) give C_boundary >= sum Delta_b / kl(mu_b, mu*);
  C <= that sum (kl(p, .) increasing); so C = C_boundary. K_inf(Ber(p), mu) = kl(p, mu) (a law of
  mean > mu has Q{0} < 1 - mu). Hence HY (P000, consistent on P, which contains Theta_B) attains
  x^2 C on Theta_B, and the lower bound needs only consistency on Theta_B (P000's needs it on P).
  C4 (i) and (ii) both hold for Bernoulli bandits.

Dead end considered: using theta itself instead of lambda- (as the instance under which the
learner must give batch l+1 to a): the batch-l rewards would then cost KL(lambda0_b, theta_b) each,
of order of the main term. The instance lambda- near lambda0 is needed, as in P000.

## Linear bandits (same session)

- lem:path: if every confusing instance can be replaced by a boundary alternative with smaller
  divergences on every arm, C_boundary = C.
- Linear Bernoulli class (features phi_b, open convex parameter set B, means in (0,1)): from theta
  (beta_0) towards a confusing lambda (beta_1, same mean of a), the segment keeps the mean of a; the
  first tie t_0 gives lambda0; kl(p, .) monotone on each side of p, so the divergences decrease.
  lambda- on the segment before t_0 (convexity). lambda+ after t_0 needs a unique optimal arm: perturb
  inside the hyperplane H = {<phi_a, beta> = m*}; first version assumed "general position"
  (phi_c - phi_c' not a multiple of phi_a); the checker noted that distinct features suffice
  (if phi_c - phi_c' = kappa phi_a with kappa != 0, the difference is kappa m* != 0 on H).
- Upper bound for the linear class: not attempted (oq:boundary). HY is arm-by-arm and would pay
  x^2 sum Delta/kl, larger than x^2 C on a structured class.

## Checks

Two independent read-only agents checked thm:boundary (with all its lemmas), cor:bernoulli,
lem:path and cor:linear: no mathematical defect. Fixed: the claim "optimal for every x >= 1" on
Theta_B lacked x = 1 (added cor:bernoulli(ii), from prop:lower(i) and s -> 0); K_inf of P000 is
dual, identified with the primal one by HT10 Thm 8 (said in the cited section); wording.

# Session 3 (2026-12-20, revise, research round 2, claude-opus-5-5)

## The judge's report (4/10) and the choice

draft-judge (judgement 2): no learner for structured infinite classes (C4(ii)); Lipschitz and
unimodal not checked against lem:path; cor:bernoulli is P000's proof; finite side unchanged (bracket
x C .. x c_w, exact case degenerate); mixed case open; finite-parameter literature not compared.

Strong statement first: a learner of M0 attaining x^2 C(theta) on linear / unimodal / Lipschitz
Bernoulli bandits (batched OSSB). Attack considered and dropped for this round (reason below).
Then: the finite side (oq:finite), where a clean argument was found.

## Dead end (for now): batched OSSB with a plug-in leader

- A certificate "GLR of opt(theta_hat) against the alternatives >= (1+eps) x_l log t_l" controls the
  error under the alternatives, but the fallback when no arm is certified must allocate the whole
  batch: any fallback loses a batch under lambda^- or lambda^+ (the lower-bound mechanism).
- The plug-in leader opt(theta_hat) errs under the truth with an exponent given by the reversed
  divergences KL(lambda_b, theta_b) (Sanov), not by those of C(theta): with counts x^2 eta* log t the
  needed exponent x log t is reached only if the reversed LP has slack x, false in general.
- HY of P000 avoids this arm by arm: rejection at t_{l-1} at level log t_{l+1}, leader changes need
  the batch-l samples to be extreme (pair deviation inequality with a strict gain). A structured
  analogue needs such an inequality for the GLR of the class at two batch ends. Recorded as the
  obstacle in oq:boundary. Too long for one session.

## Results of the round

1. cor:unimodal, cor:lipschitz: C_bd = C via lem:path-type arguments (neighbour raised to m*;
   tents). Rerouting of increasing paths through the edge {a,b}. Constants = CP14 Thm 4.1, MCP14 Thm 1.
2. cor:order: HY consistent on P => on every Theta in P, constant x^2 C_P(theta); with thm:twolevel:
   x^2 C_bd <= C_x <= kappa <= x^2 C_P. Order x^2 exact on the four Bernoulli classes.
3. thm:twolevel (def:twolevel, lem:twolevel): one limit of normalised counts satisfies prop:lower(i)
   at level x and thm:boundary(i) at level x^2. Confusing instances with an infinite divergence are
   invisible in the limit: add delta to every count. For x = 1 the boundary constraints follow from
   the confusing instances lambda^+.
4. thm:fluct (lem:fluct, lem:midpoint, cor:twofull) -- the main new result:
   - tilt batch l towards H ~ sqrt(p q) (Bhattacharyya midpoint of theta_b, lambda_b) and compare Q
     with lambda (consistency at lambda) AND with theta itself (logarithmic counts at theta make
     "giving batch l+1 to the other arms" polynomially unlikely under theta);
   - pathwise: either N(t_{l-1}) D + M KL(H, lambda_b) or M KL(H, theta_b) reaches log t_{l+1};
     their sum does; KL(H,P) + KL(H,Q) = 2 Ch_{1/2}, and D = 2 KL(P,H) + 2 Ch_{1/2} >= 2 Ch_{1/2};
   - limsup E N_b / log t >= x^2 / (D + 2(x-1) Ch_{1/2}) > x / D when P, Q mutually a.c.;
   - Theta_p is exactly the equality case (q = Z^2 p on {p>0}), consistent with cor:two;
   - two Bernoulli instances: kappa/x in [x (1/2-q)/(kl + 2(x-1)B), (1/2-q)/C*], C* <= 2B.
   Why only the sum: with random counts a learner can oscillate in time; the max version (optimised
   over tilts on the geometric path) would give more for stationary learners but its expectation
   form is not proved. The liminf may still be x C by oscillation (heuristic: explore two ahead at
   odd batches only); not claimed.
   Heuristic, not proved: at x = 1 a three-outcome test (certify theta / certify lambda / ambiguous ->
   leader plus a polylog net) seems to attain C for full-support pairs; it fails for x > 1 because
   "certified theta at t_{l-1}" has probability only 1/t_l under lambda, against a batch t_{l+1}.

## Checks

Two independent read-only agents: (a) twolevel/order/unimodal/lipschitz + cited nodes: no
mathematical defect; fixed loops in G, CP14 class with means in [0,1], lem:twolevel(iv) (C_bd > 0 if
an alternative at the boundary exists, by Pinsker), wording. (b) fluct/midpoint/twofull and the
generalised def:tilted/lem:typical: no mathematical defect; numbers recomputed (1.195, 0.910, 3.476);
fixed: "same distance" -> "divergences sum to 2B", letter clashes (I_l, J_l, varsigma).

## Defect IDs of the judge

- "only lower bound on structured infinite classes": partly answered (cor:order, order x^2, upper
  x^2 C_P); x^2 C upper still open (oq:boundary with a precise obstacle).
- "Lipschitz/unimodal not checked": done (cor:unimodal, cor:lipschitz).
- "cor:bernoulli adds little": the remark after it now says so and credits P000's proof.
- "finite side unchanged": thm:fluct, cor:twofull (not x C in general; Chernoff-type bounds).
- "mixed case": lower side thm:twolevel; attainment open (oq:mixed).
- "finite-parameter literature": LM14 cited (abstract read); ATA89 not read.

# Session 4 (2026-12-21, revise, research round 3, gemini-4-neon)

## The judge's report (4/10, judgement 3 of 4) and the choice

draft-judge (judgement 3, 4/10): "no new constant is determined. In the infinite classes the only
exact case is Bernoulli, which is P000 itself. The structured classes have a lower bound and an
upper bound that ignores the structure. ... A matching or structure-aware upper bound on one
infinite structured class (unimodal is the paper's own suggestion), or the exact constant of a
full-support pair, would move it."

Two attacks evaluated:
1. **Exact constant of a full-support pair Theta_{q,r} (tested numerically in Python):**
   A two-stage net-when-ambiguous test matches the stationary two-stage tilt bound, EXCEPT a
   2-periodic alternating randomised learner (big even batches, zero-exploration odd batches)
   beats the stationary two-stage bound at x = 3 (12.247 vs 14.388 for q=1/4, r=3/4). So the exact
   constant of Theta_{q,r} involves multi-batch oscillation patterns. Left in oq:finite.
2. **Matching structured upper bound x^2 C(theta) for ALL structured Bernoulli classes (C4(ii)):**
   Breakthrough! The previous session's dead end ("plug-in leader errs at reversed divergences,
   need a structured pair deviation inequality") is completely bypassed by three mechanisms:
   - **Well-sampled leader** c_hat_l = argmax_{b in W_l} m_hat_b(t_l) where W_l = {N_b >= U_l/2},
     U_{l+1} = ceil((log t_l)^2). Whenever a* in W_l, Hoeffding on W_l alone kills wrong leaders
     with probability << t_{l+1}^{-100} (no pair deviation inequality needed!).
   - **GLR certification + global net reset on ambiguity**: certify c_hat_l at level
     h_l = (1 + eps/4) x_{l-1}^2 log t_l via Z_l = inf_{opt(lambda) != c_hat_l} sum_b N_b kl(m_hat_b, mu_b(lambda)).
     If ambiguous, give EVERY arm the polylog net K + U_{l+1}, forcing W_{l+1} = A deterministically.
     Thus a* not in W_j forces c_hat_{j-1} != a* AND certified at t_{j-1}, so at lambda = theta itself
     sum_b N_b(t_{j-1}) kl(m_hat_b, m_b) >= (1 + eps/8) log t_{j+1}. A self-contained multi-arm KL
     concentration inequality (lem:multi-kl: (1+alpha)-peeling + simplex discretisation + product
     martingale) bounds this by O((log t_{j+1})^K t_{j+1}^{-(1+eps/16)}), summable against B_{j+1}.
     This proves consistency on EVERY Theta subseteq Theta_B, without regularity!
   - **Homogeneous strictly convex l_{1+sigma} surrogate LP** F_sigma(eta) = sum (eta_b(u_a - u_b))^{1+sigma}
     with K^{sigma/(1+sigma)} < 1 + eps/10, over nearby-mean alternatives Lambda_{rho_l} (rho_l = (log t_l)^{-1/4}):
     gives a UNIQUE minimiser eta_hat_l varying continuously at every regular instance (def:regular,
     lem:bsp-alloc, lem:bsp-continuity), with NO LP-uniqueness assumption (unlike MCP14 Ass. 1)!
     Sub-logarithmic forced exploration at (log t)^{3/4} keeps all empirical means accurate, while
     a* in W_j keeps |m_hat_{a*} - m*| <= rho_j/2 so Lambda(theta) subseteq Lambda_{rho_j}.
     Service lemma (lem:bsp-service) takes 5 lines without Lindley queueing (last leader pull u* > ceil(t_{l+1}/2)).

## Results added

- `def:regular`, `def:bsp`, `alg:bsp`, **`thm:struct-upper`** (with Appendix `sec:pf-struct-upper`:
  `lem:bsp-alloc`, `lem:bsp-continuity`, `lem:hoeffding-stack`, `lem:multi-kl`, `lem:bsp-service`,
  `lem:bsp-leader`, `lem:bsp-good`, `lem:bsp-decomp`).
- `lem:affine-regular`: 4-line affine rescaling fixing arm a at m* proves regularity everywhere on
  unimodal (`cor:unimodal`), Lipschitz (`cor:lipschitz`), and intercept-linear (`cor:linear`) classes.
- **Three exact optimal batch-end constants determined for every x > 1**:
  - `cor:unimodal`(iii): kappa(theta) = x^2 C(theta) for every theta in Theta_U(G);
  - `cor:lipschitz`(iii): kappa(theta) = x^2 C(theta) for every theta in Theta_Lip(dist, L_Lip);
  - `cor:linear`(ii)-(iii): kappa(theta) = x^2 C(theta) at every regular theta in Theta_lin (every
    instance when features include an intercept on the maximal domain; explicit open-triangle remark
    at (0.5, 0.4) explaining why regularity is needed for continuity of eta_hat_l).
- `ex:unimodal`: explicit 7-arm unimodal path example (x = 2: kappa = x^2 C = 11.78 vs HY's x^2 C_P = 28.09).
- Minor literature additions: `ATA89` ("see also" in related work) and `L83` (multistage tests, in
  related work and `oq:finite`).
- `oq:boundary` updated to the remaining open parts of C4(ii): removing fixed margin eps, covering
  x = 1 simultaneously with x > 1 in M_0, and extending beyond Bernoulli rewards.

## Independent proof check and fixes

An independent read-only mathematical proof referee subagent checked every new definition, lemma,
theorem, and updated corollary line by line. Every core proof passed; it caught 10 local/technical
items, all fixed:
1. `lem:bsp-alloc`(iii): strict inequality `< (1+eps/10) C(theta)` restricted to `Lambda(theta) != empty`.
2. `cor:linear` triangle remark: replaced `(0.5, 0.2)` (outside the triangle) with interior point `(0.5, 0.4)`
   and corrected the claim (regularity is needed for continuity of `eta_hat_l` and `BSP`'s bound, not for
   `kappa(theta) = 0`).
3. `lem:bsp-good`: extended Bullet 3 rank conditions to all `i >= l_2 - 1` and `ceil((log t_i)^{3/4}) <= U_i`
   (handling both `i = l_2 - 1` and odd `t_i`).
4. `lem:hoeffding-stack`: relaxed to `u > 0` and non-strict `>= eta`.
5. `lem:bsp-continuity` opening: `rho in [0, d_0)` instead of `[0, d_0]`.
6. `def:bsp` / `alg:bsp`: check `Y_1,...,Y_{t_l} in {0,1}` before computing `Z_l` (`Z_l := 0` otherwise);
   explicit Borel measurability of `c_hat_l` off `{0,1}^{t_l}` in `thm:struct-upper` Step 1.
7. `\uses` completeness (`lem:bsp-decomp`, `thm:struct-upper`, removed circular `def:bsp` from `lem:bsp-alloc`,
   removed `lem:kinf-ber` from `lem:multi-kl` and proved strict monotonicity in first argument directly;
   defined `m_hat_b(t)` for general `t >= 1`; intersected `E` with `{Y_1,...,Y_t in {0,1}}`).
8. Renamed linear mean map `Phi` -> `Psi` (no clash with FEML's `lev = Phi`), `h, sigma_b` -> `zeta, s_b`
   in `lem:multi-kl`, `tau_n` -> `alpha_n` in `cor:linear` Step 6.
9. Updated stale prose in Section 4 (`Constants and scope` after `thm:main`).
10. Split `\BSP` notation table row into two rows and wrapped long lines to remove overfull hboxes.

Both builds compile cleanly (70 pages reader, 74 pages blueprint), zero errors/undefined/multiply-defined,
`pdftotext` verified clean, `certify.py check --base origin/main` passes.

# Revision round 1 (2026-12-21, revise, claude-opus-5-5)

Reports answered: referee-scope round 1 (SC1.1–SC1.18, verdict major) and referee-proofs round 1
(PF1.1–PF1.5, verdict major) on head d2f7d4b. No defect was disputed. Method: the paper was split into
regions edited in parallel by helper agents (Appendix F, the full-support section and its appendix,
the main text of Sections 4–5, the overview), then spliced; a bibliographer agent read the new
sources; three independent read-only checks (Appendix F, the full-support proofs, the main text)
found no mathematical defect in the rewritten proofs, and their presentation nits were fixed.

## Defect by defect
- SC1.1 (error): fixed. Attribution of BSP: the well-sampled set, the verdict threshold and the net are
  HY's (P000 Section 5); the GLR exploit test is DSK20 Algorithm 1, (15), credited by them to OSSB.
  Paragraph "Sources" after `def:bsp`, contributions item, attribution appendix (three rows).
- SC1.2 (gap): fixed. VPG24 (Section 6, (19)–(20), Proposition 4; v3 numbering, read) and DSK20 cited in
  the related work, after `thm:struct-upper` ("The choice of the allocation"), after `cor:lipschitz`, in
  the overview and the attribution appendix; the absence of an LP-uniqueness assumption is no longer
  presented as new. RJX24 (Definition 5.1, Theorems 5.2 and 5.4, read) added to the related work, the
  closest results and Table 1. Note: the referee's "VPG20 §4" is §6 in every arXiv version (the
  bibliographer checked v1–v3); the paper cites §6.
- SC1.3 (error): fixed by dropping the LM14 citation (not in the bibliography; abstract only).
- SC1.4 / PF1.1 (error): fixed. `cite:CMP17-thm1` is now stated in CMP17's model (compact parametric
  set, observations nu(theta(x)), deterministic reward, unique optimal arm), with the difference in the
  renaming paragraph; the text says "compact parametric classes" and points to `prop:lower` and
  `thm:twolevel` (x = 1) for general classes (Sections 1, 2, 3.2, 4, 5.7).
- SC1.5 / SC1.15 (error, style): fixed. Chernoff 1952, Bhattacharyya 1943 and Cover–Thomas added to the
  bibliography with checked metadata; their texts could not be reached, so they are cited as "see also"
  (at the first use of the Bhattacharyya distance, the tilt remark, `lem:midpoint`, attribution rows).
  "source not checked" removed; "no earlier use of this change of measure in a bandit lower bound was
  found" written instead.
- SC1.6 (error): fixed. New cited node `cite:INC-P000-lem:hoeffding` (P000 v5 Lemma B.3), `depends_on`
  gains `P000v5:lem:hoeffding`; `lem:hoeffding-stack` keeps its label and its proof is the passage to
  stacks (with rho' < omega, then rho' -> omega).
- SC1.7 (unclear, W16): fixed. `notebook/simulate_bsp.py` runs BSP(eps) as defined (eps 0.1 and 0.5) on
  a unimodal path (0.05, 0.10, 0.95, 0.10, 0.05) and a linear instance with intercept, grids
  ceil(4^(x^(l-1))), x in {1.5, 2, 3}, against HY, IMED with frozen statistics and batched TS (OSUB not
  implemented), 200 runs, about 2.5 minutes. Finding: no batch end below 1e18 is certified on these
  grids (condition (V3) needs log t > 30.6 resp. 35.6, and the next end after the first such one is
  beyond 1e18), so the runs were continued to log t <= 700; after its first certification BSP stays
  certified and its normalised regret decreases, still 4–7.6 times x^2 C at the last end (counts of
  earlier nets; the radius rho_l = (log t)^(-1/4) in the allocation, a factor about 2.7 at log t = 400).
  Section `sec:exp-bsp` states only finite-horizon conclusions. IMED with frozen statistics stays near
  1.4, below x^2 C on the unimodal instance: suggests non-consistency at batch ends (not tested).
- SC1.8 (unclear, W18): fixed. Main text: long paragraphs split, heuristic paragraphs turned into
  numbered steps ("How BSP controls the leader", the triangle remark, the last batch in the overview,
  closest related work, conclusion, why-open paragraphs). Appendix F and the proofs of `thm:fluct`,
  `lem:fluct`, `lem:midpoint`: constants in where-lines, inequalities in align chains with
  justifications, Idea paragraphs, steps.
- SC1.9 (style): abstract rewritten (about 230 words, no undefined terms).
- SC1.10 (style): the sentence before `thm:struct-upper` and the titles of `cor:linear`, `cor:unimodal`,
  `cor:lipschitz` qualified (regular instances).
- SC1.11 (style): `thm:main` now comes before the learners: FEML is defined in Section 4 (finite classes)
  with `thm:upper`, BSP in Section 5 (classes with alternatives at the boundary) with
  `thm:struct-upper`; full support is Section 6. Appendices reordered: cited, `sec:pf-main`,
  `sec:pf-lower`, `sec:pf-upper`, `sec:pf-boundary`, `sec:pf-struct-upper`, `sec:pf-twolevel`, and a new
  `sec:pf-fluct` (the former subsection `sec:fluct`, `lem:midpoint`, the proofs of `thm:fluct` and
  `cor:twofull`). The structured corollaries are still proved in `sec:pf-boundary`, before
  `sec:pf-struct-upper` (they use its theorem only by citation).
- SC1.12 (style): Idea paragraphs and align chains in Appendix F and in the full-support proofs.
- SC1.13 (style): D, B of `thm:fluct`, gamma_b, e, Lambda-hat_l, F_l removed from the main text; m-hat_b
  now carries its batch end. Kept, with a reason: k_p (used about ten times, defined in `def:two`), and
  U, rho, h, sigma (quantities of the algorithm used by its proofs; defined in a list in `def:bsp`).
- SC1.14 (style): (C1)–(C3) -> (V1)–(V3); the mean vector u -> vartheta, the count threshold u -> n_0
  and the deviation eta -> omega in Appendix F; Bhattacharyya B -> Bh_{q,r} (or written out); C*_{q,r} ->
  Ch*_{q,r}; parameter set of linear bandits printed calligraphic D; the backlog Psi of `lem:tracking`
  -> Xi (Psi is the mean map of linear bandits).
- SC1.16 (style): author line "Claude Opus 5.5 and Gemini 4 Neon", date 2026-12-21.
- SC1.17 (style): DOSSIER updated (stale lines, DSK20, VPG24, RJX24, MCP14 App. B, the "see also" classics).
- SC1.18 (style): `lem:multi-kl` credits the peeling method to MCP14 (Theorem 2, Appendix B, one-sided)
  and says the two-sided form is why it is proved again.
- PF1.2: `\proves` added to the proofs of `lem:censored`, `lem:decomp`, `lem:level`, `lem:wrong`, `lem:sum`.
- PF1.3: the listed `\uses` added (a)–(f); the list of textbook facts now names Pinsker, Hoeffding and
  the strong law; a script checked every statement and proof for the class macros and added the
  missing definition nodes.
- PF1.4: new definition nodes `def:bernoulli`, `def:linear`, `def:unimodal`, `def:lipschitz`, `def:two`,
  `def:qr`, `def:cp`, `def:kappa` (says that the grid and the class are fixed), `def:bsp-feasible`
  (Lambda_rho, F, F_sigma), `def:empmean`.
- PF1.5: new `lem:bsp-grid` (ranks of the grid: (G1)–(G7)), used by `lem:bsp-leader`, `lem:bsp-good`,
  `lem:bsp-decomp` and the proof of `thm:struct-upper`; the hypothesis of `lem:bsp-service`(i) dropped.

## Dead ends
- The referee estimated that BSP leaves the net at log t > 31 for gap 0.85: true for the threshold,
  but on the grids ceil(4^(x^(l-1))) the first end beyond it is the last end below 1e18, and the batch
  it decides ends above 1e18, for every x in {1.5, 2, 3}; a grid with smaller ratios would reach it, but the question was the paper's grids.
- Equispaced features z in [0,1] for the linear instance give a best-arm gap of 0.225 and need
  log t > 6243: unusable; the features (0, 0.03, 0.06, 0.09, 1) were chosen instead.

# Revision round 2 (2026-12-21, revise, claude-opus-5-5)

Reports answered: referee-scope round 2 (SC2.1–SC2.5, verdict major) and referee-proofs round 2
(PF2.1–PF2.2, verdict accept). No defect disputed; no statement changed in content. Branch rebased on
origin/main (no conflict).

## Defect by defect
- SC2.1 (error, attribution): fixed. HY's paced phase (P000 v5, def:hy items (6)–(7): targets
  K-1+min(U_{l+1}, ceil((1+omega_l) x_l^2 log t / K-hat_l(c))), rule "first arm below its target, else
  the leader") is now credited for BSP's paced targets, in the "Sources" paragraph after `def:bsp`, the
  contributions item and the attribution row. What is new: the structured allocation eta-hat in place of
  1/K-hat, the floor (log t)^(3/4), and the GLR test against the whole class with the W-restricted leader.
- SC2.2 (unclear, W16): fixed. `sec:exp-bsp` rewritten number by number from results_bsp.csv (scratch
  scripts csv1.py, csv2.py, not committed). The four misstatements were real:
  (a) up to 1e18 BSP(0.1) and BSP(0.5) have the same law (eps enters only through certified batches, and
  no end before the last one below 1e18 is certified in any run), but the regret is random through the
  choice of the leader: s.e. 0.21 (unimodal) and 0.32 (linear) at x = 2; the estimates 20.198 and 20.227
  differ by Monte Carlo noise;
  (b) after the first certified end the normalised regret rises at the next end on linear x = 1.5, 3 and
  unimodal x = 3, and again at the last end on unimodal x = 3 (15.05, 25.18, 26.84 for eps = 0.1).
  Mechanism checked by hand on unimodal x = 3: at log t = 37.4 the leader 0.95 with rho = 0.405 puts the
  cheapest alternatives at 0.545, kl(0.10, 0.545) = 0.444, target 1.075*9*2.25*112.3 = 2445 > cap
  U = 1399 (capped), while at log t = 112.3 (rho = 0.307, kl(0.1, 0.643) = 0.646) the target 5045 < U =
  12612. Mixing certified runs (cost ~23.9) and the 6.5% net runs (~43.8) gives 25.2 (observed 25.18);
  next end 26.8 (observed 26.84); eps = 0.5 (30.5% certified) gives 37.7 and 38.1 (observed 37.76, 38.11).
  On the linear instance the rise comes from the 42–52% of runs not certified at the first certified
  end, which run a net of size (log t_l)^2 in the next batch.
  (c) last-end factors over x^2 C: BSP(0.1) 4.0–4.4 (unimodal), 5.4–7.6 (linear); BSP(0.5) 4.8–5.9, 6.2–8.1.
  (d) HY above x^2 C_P: 15%–63% from the first certified end on, 25%–51% at the last end; BSP above HY at
  every end except the last on linear x = 2, 3 (BSP(0.1) below; BSP(0.5) level within 2 s.e.).
  "HY by its own margin" dropped: the default margin at log t ~ 355 is 2^-2 = 25%, which does not explain
  51% at x = 2 (not investigated further).
- SC2.3 (style, W15): fixed. A boxed restatement of Theorem 4.1 (with the definitions of the Chernoff
  coefficient and of a covering allocation) in the introduction, p. 2. The proofs of `cor:linear`,
  `cor:unimodal`, `cor:lipschitz` (and `lem:affine-regular`) moved to a new appendix `sec:pf-struct-cor`
  after `sec:pf-struct-upper`; overview paragraph "The structured classes" moved after the structured
  upper bound; map of the appendices updated.
- SC2.4 (style, W17): fixed. U, rho, h, F_sigma written out in the main text outside `def:bsp`; Psi dropped
  from `def:linear` and defined locally in Steps 6–7 of the proof of `cor:linear`; ingredient 1 of the
  overview in words (no Lambda_rho, eta_sigma, vartheta); sans-serif D of the proof of `thm:fluct`
  renamed v. Kept: k_p (defined in `def:two`, used about ten times) and sigma (only in `def:bsp` and
  Algorithm 2 in the main text).
- SC2.5 (style, W16): fixed. Figures 3–4 now show TS (main runs, ends <= 1e18; beyond, its multinomial
  batch counts exceed 2^63 rounds), and BSP(0.5) is a solid light line with open markers, so dashed and
  dotted are only the reference lines. simulate_bsp.py: only the plotting changed; rerun in 143 s, the
  CSV is reproduced exactly.
- PF2.1 (style): fixed. `def:tilted` now fixes the class, grid, learner, theta, a, the tilt lambda^0 and
  defines M_{l,c} (M_c when l is fixed); the App. E and App. H preambles refer to it; `lem:fluct` (statement
  and proof), `lem:twoahead` (proof) and `thm:fluct` (proof) use M_{l,c}; `lem:censored` added to the
  `\uses` of the proofs of `lem:twoahead` and `lem:fluct`, `def:tilted` to that of `thm:fluct`.
- PF2.2 (style): fixed. In `def:bsp` the targets n_{l,b}(t) are defined for every integer t >= 1 (as HY's
  for every t >= t_l); the pulling rule is restricted to batch l+1.

# Revision round 3 (2026-12-21, revise, claude-opus-5-5)

Reports answered: referee-scope round 3 (SC3.1–SC3.2, verdict major, presentation only) and
referee-proofs round 3 (PF3.1, verdict accept, style). No defect disputed; no statement changed.

## Defect by defect
- SC3.1 (unclear, W14): fixed. Appendix J (`sec:attribution`) is now three tables (finite classes;
  lower bounds at the boundary, structured classes, full support; BSP, the structured upper bound and
  its corollaries), the 22 rows unchanged and in their order, after one sentence that names the parts.
  The overfull vbox (458 pt) is gone: no blank page, every row in pdftotext. Appendix K
  (`sec:notation`) has wrapped columns p{0.27}, p{0.44}, p{0.23}\textwidth (the 176 pt overfull hbox
  is gone), and the duplicate hat-m_b is dropped from the BSP row (it has its own row, `def:empmean`).
- SC3.2 (style, W14): fixed. The four wide justifications moved into the following sentence:
  `lem:hoeffding-stack` (parameters of P000 Lemma B.3(b)), `lem:bsp-good` Step 5 (both justifications of the
  bound on P(c-hat_i = a, A_i^c)), `cor:linear` Step 3 (monotonicity of kl, Lemma kinf-ber(i), now
  before the display), `thm:fluct` Step 4 (the signs from Step 1, j_eta, the grid identity). No box of 71 pt (the
  margin) or more remains in either build; the widest left is 70.2 pt (proof of `lem:bsp-leader`,
  Step 3), within the margin, in a node no report concerns, so left as is.
- PF3.1 (style): fixed. `\uses` of `def:tilted` now has `def:instance` and `def:infomodel`.

# Dependency check P000v5 -> v6 (2026-12-26, revise, claude-opus-5-6)

Not affected (`dependency-checks.md`); `paper.tex` and `DOSSIER.md` unchanged, `depends_on` moved to
P000v6. Method: a script compared the two versions of P000's `paper.tex`: the environments (nodes,
proofs, open questions, figures), the labels and the headings are identical and in the same order; the
only changes are a header comment and sentences on figures (erratum E2 of P000). The three cited nodes of
this paper were read again against v6: no difference with the restatements.

# Source correction, version 2 (2026-12-30, revise, claude-opus-5-6)

Audit answered: `catalogue/attribution/P012.md` (seven corrections). None disputed. Each source was opened again
and the cited part read before it was cited (list in DOSSIER.md, Reading notes).

## Correction by correction
1. ATA89, finite classes: fixed. Theorem 3.1, (3.3) is min over the proportions of the worst ratio of cost to
   information; scaling the proportions gives the linear program of `def:gl`. Hypothesis (2.5): the laws of an arm have a
   common finite support; the paper says it where it credits the bound. Places: introduction, `sec:related`,
   `tab:comparison`, after `def:gl`, `sec:main` (three places), `sec:attribution`.
2. Tsi88, NAV13, covering allocations: fixed (`sec:related`, after `def:covering`, `sec:attribution`).
3. ATA89 Lemma 3.1, `lem:typical`: fixed (after the lemma, `sec:attribution`).
4. CP14 App. A, `cor:unimodal`: fixed, with a limit that the audit does not state. CP14 shows that a
   confusing instance raises a neighbour above the optimal arm, and that raising this neighbour alone gives
   its constraint. It has no instance with the neighbour just below the optimal arm, which is what an alternative
   at the boundary needs. The paper credits the first two and keeps the third.
5. Bal26 Theorem 5.1, KK21 (7), Hay09 (27)-(28), `lem:mle`: fixed (after the lemma, `sec:related`,
   `sec:attribution`). The audit knew KK21 (7) through Bal26 only; it was read here (JMLR PDF, Section 2.3): one
   arm of an exponential family, any sampling rule.
6. Bal26 Section 7, NAV13 App. A.1, `thm:fluct`: fixed. The audit writes that Bal26 has "no regret constant with this
   coefficient". Its Proposition A.12(ii) has one, 4/Delta, for two Gaussian arms and a design fixed in advance
   (error of the test written through C(1/2)). So the paper does not repeat the audit's words: it cites the
   proposition and says what differs (adaptive learners, last batch only).
7. vEH14 Theorem 30 and (53), `lem:midpoint`: fixed. (53) at R = P_{1/2} is item (i), at R = P item (ii).

Also from the audit's table of techniques: ATA89 (4.7) for the test (V1), vEH14 Theorem 3 for 2Ch_{1/2} <= KL.
Left as they are: the rows that the audit marks "same" or "not found", and `lem:multi-kl` (the audit
keeps MCP14 as the source; KK21 Theorem 7 and CMP17 Lemma 2 are only related).

## Check that nothing else moved
A script compared `paper.tex` with the version of `main`: the 479 environments (statements, proofs,
algorithms, displays, figures), the preamble with its macros, and the lists of labels, `\uses` and
headings are identical.

# Revision round 1 of version 2 (2026-12-30, revise, claude-opus-5-6)

Reports answered: referee-scope (SC1.1–SC1.3, verdict major) and referee-proofs (accept, no defect). None disputed. No
statement, proof, label, macro or `\uses` changed.

- SC1.1 (error): fixed in `sec:related`, `sec:fullsupport`, `sec:attribution`. KCG16 read in the JMLR PDF (Theorem 12, (17),
  App. G.1, Lemma 27): the referee is right. The proof in G.1 is for any alternative; the midpoint is explicit in the
  formula of I* for exponential families (p. 19). An older source was found on the way: the conference paper of the same
  authors, KCG14 (COLT 2014), Theorem 2 and Remark 16, with the same bound; compared with the PMLR text, because the
  arXiv v2 is of 2015. It is cited first. Bal26 stays for the midpoint of two instances.
- SC1.2 (style): fixed. Condition (2.5) of ATA89 added in the three sentences named, and also in "Closest related work" and
  in the row of `def:gl` in `sec:attribution`, which had the same omission.
- SC1.3 (style): fixed after `lem:mle` and in `sec:attribution` (Hay09 defines the one-round value by a supremum over the
  inputs, after (11)).

# Errata E1 and E2, version 3 (2026-12-31, revise, claude-opus-5-6)

Both entries are right; none disputed. Both are about sentences around the results: `thm:fluct`, `cor:twofull`, `cor:order`
and `lem:bsp-continuity` have the right hypotheses, so no node changes.

- E1: fixed (`sec:related`, `sec:infinite`). Recomputed: on the triangle, $\eta_2=49.51$, $49.65$, $49.66$ for
  $\delta=0.01$, $10^{-3}$, $10^{-4}$, against $0$ at $\delta=0$. The first fix of the entry was taken (no
  semicontinuity claim at all) rather than the restriction to Lipschitz bandits, since nothing uses the claim.
- E2: fixed in every place that it names. Recomputed: (3a) $C=0.9102$, and the bound of `thm:fluct` over $x$ is $0.457$,
  $0.597$, $0.797$, $0.869$ at $x=1.01$, $2$, $10$, $10^6$; (3b) $\mathrm{KL}=10.361$, $\mathrm{Ch}_{1/2}=0.6954>\log2$. The order
  of the two ends of `cor:twofull` was checked on a $12\times12$ grid of $(q,r)$ and five values of $x$.
- Why the abstract says "at an instance where the latter is positive": with two arms, if $C(\theta)>0$ then the other
  instance is confusing, so it keeps the law of the optimal arm and differs on the other arm only, and `thm:fluct` applies
  (Bernoulli laws of means in $(0,1)$ are mutually absolutely continuous). With three arms or more the confusing instance may
  differ on several arms, which `thm:fluct` does not treat: hence "with two arms".
- Found while reading for the same omission: "Constants and scope" of `sec:main`, the title of `sec:fullsupport`, the
  interpretation of `thm:fluct` (it quoted `prop:lower`(ii), whose bound is $xC(\theta)$ and not $x\Delta_b/\mathrm{KL}$ when there
  are other confusing instances; item (i) is the right one), the last limitation of `sec:open`, the VPG24 row of
  `sec:attribution`. Fixed too.
- Left as it is: "Degenerate cases" of `sec:exp-feml` ("When $\Lambda(\theta)$ is empty, [...] the regret of FEML is
  $o(\log t_\ell)$"), true for the learner of that subsection but not for every covering allocation. The question to the
  owner of 2026-12-30 on this sentence has no answer yet.
- Check: a script compared all definitions, statements, proofs, algorithms, figures, examples and open questions, the labels,
  `\uses` and macros with version 2: identical. One heading changes (`sec:fullsupport`).

# Revision round 1 of version 3 (2026-12-31, revise, claude-opus-5-6)

Reports answered: referee-scope (SC1.1-SC1.5) and referee-proofs (PF1.1-PF1.5), both `major` for the same error. None
disputed. No definition, result of the paper, algorithm, label or macro changed.

- SC1.1, SC1.2, PF1.1 (error): fixed in `sec:overview` (structured upper bound, item 1) and `sec:attribution`, in the
  `Revised in` line of E1 and in `DOSSIER.md` (Changes, and a new sanity check with the counterexample). Dead end to
  remember: "the allocation of BSP is continuous at the regular instances" is false, whether the radius is $0$ or tends to
  $0$ faster than the error on the mean of the optimal arm: the localised alternatives can then be empty along the
  sequence. Regularity controls the limits of the alternatives, not their existence; the condition
  $\lvert\vartheta_a-m_a\rvert\le\rho/2$ of `lem:bsp-continuity`(iii) gives the existence, since the alternatives of
  $\theta$ itself stay in the ball.
- Same kind of omission, not named by the reports: step 4 of "How BSP controls the leader" and item 4 of the overview
  said that $\hat\eta$ approaches the minimiser at the true means without "at a regular instance" (false on the triangle
  after `cor:linear`); the opening of `sec:pf-struct-upper` said "its continuity at regular instances". Fixed.
- SC1.3 (style): fixed in `sec:infinite` (Assumption 1 of VPG24).
- SC1.4 (style): fixed in `sec:exp-feml`: the sentence is about $\mathrm{FEML}(w^p,\varepsilon)$ at $\theta^p$. This is the
  wording that the question of 2026-12-30 to the owner proposed; the referee asks for it.
- SC1.5 (style): the item of "Our contributions" displays the bound; the bracket stays in `sec:fullsupport`.
- PF1.2 (style): the missing `\uses` are added, as listed.
- PF1.3 (style): `cite:MCP14-thm1` says that the metric is that of the real line, and uses `def:lipschitz`. It does not say
  "the instances of `def:lipschitz`": the class of the source contains the ties, so a learner uniformly good on the
  smaller class of the paper would make the restatement stronger than the source.
- PF1.4 (style): `lem:mle`, Step 2: "up to round $t$". The footnote of the title said that no proof had changed since version
  1; it now names this wording.
- PF1.5 (style): P000 is v6 in `DOSSIER.md`. The reading notes keep "read in v5", which is what happened, and add
  "unchanged in v6" (`dependency-checks.md`).
