# Dossier of P019-sequential-to-batched, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted.

## Roadmap correspondence

- Items served (`directions` of META.toml):
  - **D5** ("One-parameter exponential families, Gaussians with unknown variance, heavy tails: does the constant
    $x^2/\mathcal K_{\inf}$ persist, with the matching $\mathcal K_{\inf}$?"). Answer: yes, for the three.
    - Upper bound for every class: `thm:main` (a black-box reduction from a two-armed sequential learner).
    - Lower bound: `thm:lower`, for regular pairs (`def:regular`, `prop:regular`).
    - The models of D5: `cor:families`(b) exponential families, (c) Gaussians with unknown variance, (d) laws with a
      bounded moment; (a) is $[0,1]$ again.
    - What happens for any other class: `thm:between`. For two arms the factor between the best constants of a pair is between $x$ and $x^2$, both attained;
      it is $x^2$ for every convex class, without assuming that one learner is optimal for all pairs. `prop:pair` gives the best sequential constant of a pair, $1/\mathcal K_{\mathcal F}$.
    - **The exact constant** (`thm:exact`, `prop:guards`, `cor:ends`): $x^2/\mathcal K_a$, without $\varepsilon$, on grids with limit $x$ and long batches, needs
      $k^\star=0$ known end for $[0,1]$, for a bounded moment and for the exponential families with $\inf\Theta>-\infty$ or a lowest atom; it needs $k^\star=2$ for Gaussian laws and for all the other
      exponential families. A positive result ((i), (ii)) and an impossibility ((iii), every learner of $M_1$).
  - **D3** (mixed regime): an **extension** of INC-P014, which covers it for $[0,1]$, to these classes. `thm:main`(i) and (iii) hold on every grid with bounded ratios and long
    batches, convergent or not, with the benchmark $\log t_{\ell+2}/\mathcal K_a$; `thm:price` gives the factors
    $X^2,X^2,X,1$ for 0, 1, 2, 3 known ends, by the same proof as INC-P014.
- Candidate **C12** (`directions.md`: a learner of $M_0$ for the Gaussian case of INC-P015 with constant at most $2x^2/\Delta^2$ **and** a bound $\varphi(t)\Psi(1/\Delta)$ at every end): `cor:ends`(iii), with
  $\Theta=(-1,2)$, gives the first half only. The remainder of `Lift` is existential, so the second half is not answered, and C12 stays open.
- What the items ask that the paper does not give: the exact constant for a class that has no guard and is not fragile (`oq:dichotomy`);
  the remainders are existential; short batches are not treated for these classes in `thm:main`(i); the exact factor of a
  pair that is not regular, in a class that is not convex (`oq:between`, with a candidate value).
- Acceptance criteria of the roadmap, one by one:
  1. Information model, classes, criterion: in `thm:main` ($M_3$ and $M_0$; class $\mathcal F$; grids with bounded ratios and long batches, or
     with a limit; batch ends in (i), all rounds in (ii); expected counts). Met.
  2. Closest known, and why not a corollary: below. Met.
  3. One grid and one instance with all the hypotheses: `ex:instance`; $x=1$, $K=2$, Bernoulli: Sanity checks. Met.
  4. Lower bound, class of learners: batched on $g$, consistent at the batch ends on $\mathcal F$, counts of $a$ in $O(\log t_{\ell+2})$ at $t_{\ell+1}$ for the
     $\liminf$; it may know the whole grid. In `thm:between`: logarithmic counts on all instances. Met.
  5. Upper bound, algorithm by its formula: `def:params`, `def:duel`, `def:lift`, `def:levels` (ties, initialisation, missing samples);
     information used: `lem:levels`, Step 1. For `thm:exact`: `def:guard`, `def:lift` (size of a test), `def:guardlevels`(a), (b); the guards are explicit in the proof of `prop:guards`. Met.
  6. First-order constant explicit; second-order terms existential, said in "Scope and constants". Met.
  7. "Optimal": for learners batched on $g$, only when both bounds are present (`thm:main`(iii), `cor:families`). An "optimal box" is a
     defined word: a sequential learner that attains $1/\mathcal K_{\mathcal F}$. Met.
  8. Not a "not important" result: it closes D5 for its three families, with the exact constant and the exact number of ends that must be known. Met.
- Conventions changed, declared in Section 3: rewards in a class $\mathcal F$ of laws with finite means instead of $[0,1]$; no condition
  $\mu^\star<1$ in general (it reappears in `cor:families`(a)); a learner is written as a map of a uniform variable and of the past, with
  stacks of rewards, instead of kernels.

## Closest known

- **KNOWN.md** of BatchedBandits: no entry is used.
- **INC-P000 v6, Theorems 4.1 and 6.1**: $x^2/\mathcal K_{\inf}$ for $[0,1]$. Attempt to derive `thm:main`: HY and its analysis need
  $\mathcal K_{\inf}$ of the empirical law, its dual form, its continuity in the mean and deviations with a strict gain in the exponent. For the class
  of all integrable laws with a logarithmic learner nothing of this exists. Fails at the definition of the algorithm. Attempt for `thm:lower`:
  the proof has the same structure; the laws $(1-s)G+s\delta_1$ are not in the class (Gaussian, exponential family), and the
  log-likelihood ratios are unbounded. Repaired by `def:regular` and `lem:lln`: this part is an **extension**, said in the paper.
- **INC-P015 v3, Corollary 6.3 and Theorem 6.5(ii)**: Gaussian rewards of variance 1, means in $[0,1]$, every grid with limit $x>1$. Corollary 6.3: for each $\varepsilon$, a learner of $M_0$, whose parameters may depend on $x$,
  with constant at most $(1+\varepsilon)2x^2/\Delta^2$ and an almost minimax regret. Theorem 6.5(ii): exactly $2x^2/\Delta^2$, with a superpolynomial finite-time bound, for a schedule that depends on the whole grid.
  - Overlap: for these laws the value in `cor:families`(b) was **known** up to $\varepsilon$, and with the grid known for the exact value. Said in `sec:related`, in Table 1 and after `cor:families` and `cor:ends`.
  - New here for these laws: one learner for all $x\ge1$ and all means; the exact constant without margin and without the grid when $\inf\Theta>-\infty$; the impossibility in $M_1$ for arbitrary means. No contradiction with
    `cor:ends`: with means in $[0,1]$ one can take $\Theta=(-1,2)$, so $k^\star=0$.
  - Attempt to derive `thm:main` from it: its learners plan with $2\log(\cdot)/\widehat\Delta^2$ and its proofs use Gaussian deviations of empirical means; neither exists for a class seen through a box. Fails at the definition of the algorithm.
  - What it has and P019 has not: finite-time and minimax guarantees, and the exact price of uniformity in the gap (its Theorem 4.1).
- **[KO21b, Theorem 1]**: finite variance, a unique optimal arm, subexponential batches (so $x=1$), even adversarial: the regret of batched Thompson sampling divided by $\log T$ tends almost surely to $\sum_c2/\Delta_c$. A first-order constant
  outside $[0,1]$, **known** at $x=1$; it is the optimal one for Gaussian laws of variance 1 only. It says nothing for $x>1$, nor on the expectation.
- **`thm:exact`(i), (ii) against INC-P000 v6, Section 8 and Theorem 6.1**: on $[0,1]$ the exact constant without future ends is known; the strict gain in the exponent comes from
  deviation inequalities of the empirical $\mathcal K_{\inf}$. Attempt to derive (i) from it: for another class, such an inequality with a strict gain is needed. For Gaussian laws it is false (it would contradict (iii)).
  So the condition must see the class: this is (G2) with a strong (G1). The gain is obtained from the protection of the law $R'$ by the box (`lem:gain`(iii)); no deviation of an information constant is used.
- **`thm:exact`(iii) against FG24 (Theorem 1, Definition 3, Lemma 1) and PA26 (Definition 4.2, Theorem 4.1)**: with sequential feedback, an optimal policy prefers the second-best arm with probability
  $T^{-1+o(1)}$ in discrimination equivalent classes. Attempt to derive (iii): their event has probability $T^{-1+o(1)}$ for one fixed policy and the horizon $T$; its cost is $T^{o(1)}$, and it does not contradict a logarithmic regret,
  which indeed holds. The contradiction needs a horizon that the learner could not foresee, a grid that keeps the limit $x$, and rewards of batch $\ell+1$ that are uninformative for both alternatives (the law $G$). Fails at the
  passage from the probability to the expected count. The classification in `prop:guards`(c) **is** that of FG24, Lemma 1 and Propositions 1 and 2, for the full family (credited in the text and in the table of sources); that bounded supports and bounded moments are on the other side is PA26, Examples 4.3 and 4.4 (credited).
  The guards, the restriction of the parameters and the use with batches are not there.
  Relation of the definitions: `def:fragile` asks for one pair only, but with $\mathcal K_{\mathcal F}\to\infty$ and a law $P^-$; neither definition is shown to imply the other.
- **INC-P014 v3, Theorems 4.1, 4.2, 5.3, 7.2, Definition D.1**: the grid-by-grid benchmark, the price of information, the thinned grid, for
  $[0,1]$. `thm:price`(i) uses the same construction of grids: **same proof**, with `thm:lower` in place of its lower bound (credited).
- **INC-P012 v2, Proposition 4.2**: a lower bound with factor $x$ for all structured classes, in terms of divergences. It gives $x/\mathcal K_a$ for two arms and
  laws on $[0,1]$. By `prop:pair`, $\mathfrak c=1/\mathcal K_a$ as soon as the class has a logarithmic box. So on a class of laws on $[0,1]$ the left inequality of `thm:between`(i) **is** Proposition 4.2;
  for other laws it is an **extension**. What Proposition 4.2 does not give is `lem:unlift`: one sequential learner whose constants are divided by $x$ at all pairs together.
- **INC-P012 v2, Theorem 4.1**: finite classes, a factor at most linear in $x$, up to a covering constant. `thm:between`(iii) is one class where the factor
  is exactly $x$; its two laws $\delta_0$ and $Q_h$ are separated by a one-sided test, which is why the constant is exact.
- **[Ram26, Theorem 2, Appendix A.1]**: the device of the duels (many short runs of a policy, margin $L^{-1/2}$, union bound). It is the origin of
  `lem:votes` and `lem:errors`, credited in `sec:related`, `sec:overview` and in the table of sources. Attempt to derive `thm:main` from it: its Theorem 3 gives a sequential policy
  from an e-process; with batches, the number of samples of the next test must be fixed two ends before, for a level not known in $M_0$, and
  the errors must be summed over the ends at the horizon $t_{\ell+2}$. The e-process has no control of the expected count needed at a future level. Fails at the
  planning. It also assumes an optimal policy and positive information numbers.
- **[Ram26, Theorem 3 and the remark after Theorem 2]**: for optimal policies, two arms suffice: **known**, credited in "Two arms suffice". Here the box need not be optimal, and that the information constant is positive is a consequence (`lem:boxlower`), not an assumption.
- **[Ram26, Theorem 6]**, after **[ZCYC19, Theorem 3]** (goodness-of-fit tests with the same exponent, by Sanov's theorem; earlier, credited): for a known law, tests with exponent $D(P\Vert R)$ against every fixed $R$. It is quoted as `cite:Ram26-thm6` and it is the core of `prop:pair`. What `prop:pair` adds:
  a bandit learner that uses this test at one pair and stays logarithmic on all instances (screening, vote of a given box as a fallback, phases of geometric level). Attempt to derive `prop:pair` from
  Theorems 2, 3 or Lemma 5(a) of the same paper: they give one policy for all pairs, and need a countable class or a common e-process; Appendix C shows that this fails for some classes with
  a logarithmic learner. Fails at the uniformity over the pairs, which `prop:pair` does not claim. The lower half of `prop:pair` is its Theorem 1 (**known**), proved again in a few lines.
- **[JGS13, Theorem 6]**: black-box reduction for delays, additive term equal to the largest number of missing rewards; on geometric batches it is of order $t$.
- **[CK15, Theorem 1]**: finite means only, any slowly growing $g$, pseudo-regret $O(g(n))$ almost surely with sequential feedback. Earliest source found of the idea of `prop:free`. Attempt to derive `prop:free`: the source notes that uniform integrability can fail, so its
  bound does not pass to the expectation; and it has no batches. Fails at both.
- **[ANKJ20, Theorems 1, 3, 4]** (numbers of the AISTATS version; Theorem 4 is Theorem 5 of arXiv v1): no logarithmic regret for the union of the moment classes; regret $f(t)\log t$ with sequential feedback. `prop:free` is the
  analogue on imposed grids. It needs only finite means; their Theorems 3 and 4 are for laws with a finite moment of order $1+\epsilon$.
- **[JTXHXG21, Theorem 4]**: exponential families, static grid, the sequential constant is not attained; no constant.
- **[GSZW25, Theorems 1 and 3]**: batched bandits with a bounded moment of order $1+\varepsilon$, grid chosen by the learner; orders in $T$ and $M$, no first-order constant.
- **C4** (`directions.md`): asks for $x^2C(\theta)$ in structured problems and mentions unstructured parametric families. `cor:families`(b) answers this last part.

## Sanity checks

- `thm:exact`(iii) with $x=1$ against [KO21b, Theorem 1] (Thompson sampling keeps its asymptotic regret on subexponential batches): no contradiction. The grids of (iii) have $\log t_{\ell+1}/\log t_\ell\to1$, but some batches are longer than any
  subexponential growth allows.
- `thm:exact`(iii) against `thm:main`(ii): $(1+\varepsilon)x^2$ is possible for each $\varepsilon$. The grid of (iii) uses $\varepsilon_i\to0$: a fixed $\varepsilon$ gives a reserve that beats it from some stage on.
- `thm:exact`(iii) against (ii): with two known ends the learner sees $t_{\ell+2}$ at $t_\ell$ and still has batch $\ell+1$ to sample the arm. The proof of (iii) uses that the actions of batch $\ell+1$ do not depend on $t_{\ell+2}$ (Step 1).
- `prop:guards`, numbers: with $u_1<u_2$ two better means, the ratio $d(p,u_2)/d(p,u_1)$ for the worst arms $p$ was computed: $1.000$ for Gaussian laws of known variance ($p=-10^5$), $1.009$ for exponential laws ($p=10^{-33}$), $1.005$ for Gaussian laws of unknown
  variance ($P_{300}$); it stays at $1.5$ (Poisson), $1.32$ (Bernoulli), $2.0$ (opposite of exponential laws). This agrees with the classification.
- Restriction of the parameters: $\mathcal N(\mu,1)$ with $\mu>\mu_0$ has $\inf\Theta>-\infty$ and $k^\star=0$, although the tail is Gaussian: an arm cannot be very bad. With an unknown variance and means larger than $\mu_0$ the class is still fragile ($Q=G=\mathcal N(\mu_0+2,1)$,
  $P^\pm=\mathcal N(\mu_0+2\pm1,1)$, $P_i=\mathcal N(\mu_0+1,e^{-2i})$). The paper says "with a known variance".
- $x=1$: `thm:main` gives $C_a$ (up to $\varepsilon$ in $M_0$), the sequential constant; `thm:between` gives equality.
- $K=2$, Bernoulli: exponential family, $\mathcal K_a=\mathrm{kl}(\mu_a,\mu^\star)$; it is also a subset of $[0,1]$, and the values agree: for a Bernoulli law
  $\mathcal K_{\inf}$ over all laws of $[0,1]$ is attained by a Bernoulli law.
- Gaussian with known variance: exponential family, $\Delta^2/(2\sigma^2)$; with unknown variance $\frac12\log(1+\Delta^2/\sigma^2)$, smaller, as it must be.
- Ties: several optimal arms. $C_a$ is a maximum over them; `lem:leader` bounds the probability of a *sub-optimal* leader. A duel between two optimal arms
  has an arbitrary verdict: an optimal arm can be rejected by another one, which is harmless.
- $C_a=0$ ($\mathcal K_a=\infty$): the target is $m_i(\overline Y_i+2)=o(i)$, since $m_i=O(i/\log i)$. The count is $o(\log t)$.
- $\mathcal K_a=0$: no logarithmic box exists when the pair is regular (`thm:lower` would give $\infty$), so `thm:main`(iii) is then empty.
- `thm:between`(iii) against (ii): the pair $(\delta_0,\frac12)$ is not regular in $\{\delta_0,\delta_{1/2},Q_h\}$, as no two laws are close. No contradiction. In a class where $h$
  varies in an interval around $\frac12$ the pair becomes regular and the factor is $x^2$.
- `prop:pair` against [Ram26, Appendix C]: no policy attains $1/\mathcal K_{\mathcal F}$ on all instances of that class, but each pair separately is attained. No contradiction: the learner depends on the pair.
- `prop:pair` for the class of all laws with finite means: no logarithmic box exists, $\mathcal K_{\mathcal F}=0$, both sides are infinite.
- `prop:pair` when $\mathcal K_{\mathcal F}(P,\mu(Q))=\infty$ (no better law, or all singular): $\mathfrak c=0$, for instance laws with disjoint supports. As expected.
- `oq:between`, candidate value: regular pairs, $G$ and $P^\pm$ close to the boundary give $\mathcal K/x^2$; $\{\delta_0,\delta_{1/2},Q_h\}$: $P^-=\delta_0$ forces $G=\delta_0$ and gives $\mathcal K/x$; $x=1$ gives $\mathcal K$.
- `thm:price` for $X=1$: all factors are 1.
- IMED when an empirical mean is 1 (Bernoulli rewards): all its indices would be infinite and the source leaves ties open. With ties broken towards a worse arm its count
  can be linear. The paper fixes the index of the empirical leaders to $\log N_i$ (Appendix A), as INC-P004 does; the script of the experiments has this convention.
- $N=0$: impossible after batch 1, since $t_1\ge K$ and the arm with the smallest count is pulled.
- `thm:lower`(ii) against the frozen policies of the figures, which stay below the benchmark: finite-size effect, commented in the paper.
- Consistency with the roadmap's known results: $x^2$ for $[0,1]$ (yes).

## Weak points

1. `lem:plan`, Step 1, with `lem:service`: the test at $s_k$ must have its samples although the target was computed two ends before, at a level that
   is only an upper bound. It uses that $m_j(y_j+1)$ is non-decreasing (`lem:params`, `lem:chain`(iii)): the monotonicity of the parameters is essential.
2. `lem:unlift`, Step 3: the count of $a$ is bounded by the number of stack elements read in one phase, plus the pulls as a leader; the verdicts use
   actions of batch $\ell(j)+2$ that are not played.
3. `thm:lower`, Step 4: the ranks with $t_{\ell+2}<2t_{\ell+1}$, where batch $\ell+2$ is too short for the argument of Step 3.
4. `lem:pairbox`: Step 2, the case $R_2=Q$ (only arm 1 can reveal the error) and Step 3, the case $a=2$ (the $j^2$ pulls of arm 2 are paid only if the screening is passed). The levels must grow geometrically,
   otherwise the maximum over the phases of the rare votes would not be negligible.
5. `lem:gain`(iii): the change of law is made at a stopping time of the stack of the optimal arm, and the box must protect the instance with $R'$. `thm:exact`(iii), Steps 2 to 4: the order of the limits ($i$ fixed, then $\ell\to\infty$), and
   the event $H$ of probability of order $\varepsilon_i$ only. `prop:guards`(a), heavy tails, Step 3: the tilted law must stay in the class when the moment constraint is saturated.
6. Outside the proofs: the asymptotic regime starts at astronomically large horizons, because the length of the duels grows like $j^{1/16}$. The paper says that `Lift` is not practical.
7. (Settled.) `cite:HT15-thm3`: the convention on ties is ours. The scope referee of round 1 compared it with the proof of Theorem 3 in the source (p. 3742): it is compatible.
8. Novelty: the test hidden in a policy is due to [Ram26]; the lower bounds for regular pairs have the structure of INC-P000.

Two independent agents (same model, fresh context, not referees) read the proofs before the submission. The first read Appendices B to E line by line, before `prop:pair` was added. It found no false
statement; it found the missing tie rule of IMED, four sentences of the text that claimed too much, a mismatch between Algorithm 1 and `def:lift`, and missing `\uses`. The second read `prop:pair`, `lem:pairbox`,
the new proof of `thm:between`, `cite:Ram26-thm6` against its source, and `oq:between`. It found no error in the proofs; it found one false informal sentence (after `thm:between`) and clashes of
notation. All is corrected. In the research round, after judgement 1, a third agent of the same kind read Appendices B, C and E, `lem:boxlower`, `prop:pair`, `thm:exact`, `prop:guards` and `cor:ends`. It found no error that invalidates a theorem; it found
a false sentence on Gaussian laws of unknown variance with restricted means, a statement on the left tail that needed the full parameter set, a guard that could be negative, a density that was not positive outside $[0,1]$, and
missing hypotheses in informal sentences. All is corrected. The two referees of round 1 read the paper after these corrections; the proofs referee found no error. The revision of round 1 (statements unchanged, one new lemma `lem:oneduel`, `def:guardlevels` split from
`def:levels`, justifications added) has been read by its author only.

## Searches

All on 2026-12-30.

- "black-box reduction from any sequential stochastic bandit algorithm to batched or delayed feedback preserving asymptotically optimal log T constant":
  JGS13 (additive delay); nothing that keeps the constant.
- "any consistent bandit policy implies existence of policy with regret arbitrarily slightly more than logarithmic f(T) log T for general class of reward distributions":
  ANKJ20; nothing on batches.
- "batched bandits exponential families heavy-tailed rewards asymptotic optimality KL-inf imposed batch grid lower bound constant": JTXHXG21, AJK21; nothing for imposed ends.
- "bandit algorithm as hypothesis test one-sided simulated arm known distribution reduction regret to sequential test power one splitting samples amplify error probability":
  Ram26; arXiv:2608.14319 (Lemma 3.5, a reduction to a test with simulated known arms, no batches).
- "delayed feedback multi-armed bandits asymptotic lower bound imposed update times "batched" sequentially optimal policy transfer general distributions reduction virtual
  simulation of base algorithm 2025 2026": nothing matching.
- "self-improving property consistent bandit policy near-logarithmic regret necessary and sufficient condition model class existence consistent policy "bandit" uniformly good
  policy exists if and only if": nothing matching.
- For `thm:between`: "converting a batched or delayed-feedback bandit policy into a sequential policy with better regret constant, lower bound for batched bandits by reduction to
  fully sequential regret, log T constant ratio of batch end logarithms": Ren, Jin and Xu (optimal batched linear bandits, three batches chosen by the learner), PRCS16, GSZW25; nothing matching.
- For `thm:between`: "best achievable logarithmic regret constant general class of distributions where Lai-Robbins Burnetas-Katehakis bound not attained, black-box amplification of
  bandit policy by independent short runs, batched feedback": Ram26, FG24, arXiv:2604.14876; nothing matching.

- For `prop:pair`: "Burnetas Katehakis lower bound attained at a single fixed instance by a uniformly good policy for arbitrary class of distributions, instance-by-instance optimal constant, infimum over
  consistent policies": Ram26; nothing on a single pair.
- For `prop:pair`: "hypothesis test power one simple versus composite null pointwise type I error exponent inf KL no separability "countable" dense continuous functions universal likelihood ratio general family of
  distributions": arXiv:2504.19952, 2512.20039, 2604.03218 (excerpts; sequential tests, uniform in the null, compactness); Ram26, Theorem 6, is the statement used.

- For `thm:exact`: "batched bandits known future batch ends exact asymptotic constant not attained Gaussian rewards discrimination equivalence fragility optimized bandit algorithms batch feedback": nothing matching (Jin et al. 2021, DETC and
  anytime batched bandits: number of batches chosen by the learner; Ren, Jin and Xu: three batches).
- For `thm:exact`: "multi-armed bandit delayed or batched feedback asymptotically optimal impossible light left tail Gaussian regret tail T^{-1} imposed update times lookahead number of future update times": nothing matching.
- For `thm:exact`(iii): "Fan Glynn fragility optimized bandit algorithms batched OR delayed follow-up "discrimination equivalent" exponential family left tail regret distribution 2026": FG24; PA26 (arXiv:2604.14876, now cited); arXiv:2608.01069 (bias in inference
  after a bandit, excerpt only). No batches or delays.
- For `thm:exact`: "batched bandits exogenous batch schedule geometric batches optimal regret constant squared growth ratio Lai-Robbins lower bound "batch" log T constant future batch sizes unknown 2026": QW26 (orders only, cited); nothing on constants.
- For `cor:ends`: "bandit algorithm must know future batch sizes lookahead asymptotic optimality batched feedback unknown next batch size adversarial grid exponential family": KO21b (cited), Jin et al. 2021; no statement on the number of ends to be known.

- Round 1 of the revision, for SC1.5 and SC1.6: searches on Zhu, Chen, Yang and Chen (universal goodness-of-fit tests with kernels, AISTATS 2019) and on the AISTATS 2021 version of ANKJ20; both found on proceedings.mlr.press and read (below).

## Reading notes

- Revision of round 1 (texts extracted from the PDFs): FG24, arXiv v8, Propositions 1 and 2 with their proofs, Examples 1 to 4; PA26, Examples 4.3 and 4.4; CK15, arXiv v2, Theorems 1, 2 and 4 (statements); ZCYC19, PMLR version, Sections 1 to 4.1 and Theorem 4 (statement);
  ANKJ20, PMLR version, Theorems 1 and 3, Section 4.3 with Theorem 4; KO21b, arXiv v1, Section II.A and Theorem 1; Ram26, Theorems 2 and 3 and the remark between them; arXiv:2609.19963v3 (XMWX26), Corollary F.20 with its proof.
- INC-P015 v3: the setting, Theorem 4.1, Corollary 6.3, Theorem 6.5; numbers compared with a fresh build.

- PA26, arXiv v1, extracted text of pp. 4 to 7: Section 4.1 and 4.2 in full, Section 4.3 to Corollary 4.8 (statements).
- Ram26, arXiv v1, extracted text: Theorem 2, Theorem 6 with its proof, Appendix A.1. ANKJ20, arXiv v1, extracted text: Sections 2 to 4, Theorems 1 to 3, Appendices A (Theorem 4, Lemma 1) and D (Algorithms 3 and 4, Theorem 5).
- CHK18, JMLR PDF: policy (13), Theorems 2 and 5.
- INC-P000 v6, INC-P006 v1, INC-P012 v2, INC-P014 v3, INC-P015 v3: the parts listed in `depends_on`.
- GSZW25: excerpts of the arXiv HTML v3 through a web reading tool, no proof.
- HT15, CGMMS13, AJK21, JGS13, JTXHXG21, QW26, L83, BK96: through the notes and the index of `literature/`, not opened again. W. Hoeffding's paper of 1965 (credited by ZCYC19): not read.
