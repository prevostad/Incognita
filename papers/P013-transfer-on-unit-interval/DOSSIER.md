# Dossier of P013-transfer-on-unit-interval, version 1

Refereed and versioned with `paper.tex`, never compiled into the PDF: what the referees and the
owner need and the reader does not. It changes only with a new version of `paper.tex` after
acceptance. Private KNOWN entries are cited by id only, never quoted (the roadmap has none).

## Roadmap correspondence

- Items served (`directions` of META.toml): **C1** (candidate direction from P002v1
  `oq:nonparametric`, "The nonparametric model"). C1 asks: in the model where target and source
  laws are any laws on $[0,1]$, with $d=W_1$ or $d=\mathrm{TV}$, deterministic sizes
  $N'_a(T)/\log T\to c_a$ and the consistency class of P002 Definition 3.4 on that model, is there a
  learner with $\lim_T\mathbb E N_a(T)/\log T=D^{[0,1]}_a(c_a)$, the constant of P002
  Definition 4.1 with the infimum over pairs of laws on $[0,1]$ (the lower bound of PMM25 Theorem
  3)? C1 extends D8.
- What the paper gives:
  - **the answer to C1, upgraded to arbitrary adaptive random source sizes** (`thm:refined`,
    `thm:fast`, `cor:exact`, `lem:types-count`, `lem:types-source`, `lem:types-dev`, `lem:D-cont`):
    using exact type counting $\binom{n+m}{m}$ in place of $(n+1)^{m+1}$ reduces the optimal-arm
    constants from $e^{O(m\log m)}$ to $e^{O(m)}$ uniformly over arbitrary random source sizes
    (making the refined-grid optimal-arm analysis completely self-contained, dropping P002's
    `lem:deviation` and `lem:source`). Without bonus, `Rounded-Transfer`$_{(M_t)}$ works for any
    $M_t=o(\log\log t)$; with any superlinear exploration bonus $\omega(m)=(m+1)\psi(m)$
    ($\psi(m)\to\infty$, e.g.\ $\kappa(m+1)\log(m+1)$ for any $\kappa>0$ or $(m+1)\log\log(m+3)$),
    `Rounded-Transfer`$^+_{(M_t),\psi}$ has $O(\log\log T)$ underestimations of the optimal arm
    uniformly over all grids and source strategies and works for any $M_t\psi(M_t)=o(\log t)$. For
    arbitrary random source sizes chosen by an adaptive prior strategy, both learners satisfy
    $\limsup_T(\mathbb E N_a(T)/\log T-\mathbb E[D_a(N'_a(T)/\log T)])\le0$, answering C3 as well as
    C1; when $N'_a/\log T\to c_a$ in probability, both attain $D_a(c_a)$ on every instance of
    $\Theta$;
  - **exact three-dimensional concave dual, source-only exponent and splitting criterion for total
    variation** (`thm:tv-dual`, `lem:tv-max-mean`, `prop:splitting`, new in research round 3; solves
    D8(a) and the former `oq:dual`): decomposing $Q=\gamma+\alpha$, $Q'=\gamma+\beta$ with
    $\alpha([0,1])\le L_a$ turns $\mathrm{TV}(Q,Q')\le L_a$ into four scalar affine constraints on
    $\mathcal M_+([0,1])^3$, giving strong duality in $\mathbb R^5$ over a compact polytope
    $\mathcal D_{x,c}\subset[0,\infty)^3$ with an explicit three-regime integrand $\Phi_{x,c}$ (which
    reduces to Honda–Takemura at $c=0$ and yields an $O(M)$-per-evaluation dual solver for the grid
    index). Letting $x\downarrow0$ gives
    $\Lambda_{\mathrm{TV}}=\sup_{t\in[0,1]}\mathcal K_{\inf}(\nu'_a\circ T_t^{-1},\mu^\star-(1-t)L_a)$,
    the zero-constant threshold $D_a(c)=0\iff c\Lambda_{\mathrm{TV}}\ge1$, the exact necessary and
    sufficient condition for additive splitting ($J_a(x,c)=x\mathcal K_{\inf}+c\Lambda_{\mathrm{TV}}$),
    and a strict-coupling regime ($\Lambda_{\mathrm{TV}}=0$ with $0<D_a(c)<1/\mathcal K_{\inf}$ for
    all $c>0$) that does not exist for the mean drift;
  - **the constant on $[0,1]$ for all four distances** (`lem:projection`, `prop:gain`, `prop:dirac`;
    D8(a) and D8(c)): uniqueness of the $\mathcal K_{\inf}$-projection $Q^\star_a$; the source data
    improve on KL-UCB ($D_a(c)<1/\mathcal K_{\inf}$, $c>0$) iff $d(Q^\star_a,\nu'_a)>L_a$;
    $D_a(c)\to1/\mathcal K^\infty_a$ as $c\to\infty$; every distance helps when the mean gap does; on
    Dirac laws $\nu_2=\nu'_2=\delta_z$, $D_2(c)=(1-c\Lambda_d)_+/\mathcal K$ in closed form;
  - **sharp grid-size barrier for total variation** (`prop:grid-barrier`, `lem:almost-empty`, new in
    research round 3): for any refined-grid learner with exploration rate $\bar\delta_t$ satisfying
    $\limsup_t\bar\delta_t/\log t\le\alpha$, any schedule with
    $\liminf_t M_t/\log t>6Bc/\eta$ (in particular every super-logarithmic grid $M_t/\log t\to\infty$,
    or $M_t=\lceil C\log t\rceil$ with $C>24B\alpha/(1-L)^2$) suffers linear regret
    $\liminf_T\mathbb E N_2(T)/T\ge1/2$ on bounded-density instances, matching `thm:fast`'s
    $o(\log t)$ scale and contrasting sharply with BMNTV23's $O(\log T)$ grid without source data;
  - the lower bound on $[0,1]$ in the class $\mathcal C(N')$ (`prop:lower`), so that
    $D^{[0,1]}_a=D_a$ of `def:constant` is the right target;
  - for every fixed grid size $M$, a learner (`def:algo`) with
    $\limsup_T\mathbb E N_a(T)/\log T\le D^{(M)}_a(c_a)$, and $D^{(M)}_a(c_a)\downarrow D_a(c_a)$
    (`thm:main`), hence $\inf_M\limsup_T\mathbb E N_a(T)/\log T=D_a(c_a)$ (`cor:optimal`);
  - for $W_1$ and the mean gap, an explicit excess $D^{(M)}_a(c)-D_a(c)=O(1/M)$ (`prop:rate`);
  - for every fixed $M\ge2$, an instance of $\Theta$ (Dirac laws, no source data) on which
    `Rounded-Transfer`$_M$ has $\lim\mathbb E N_2/\log T=1/\mathcal K^{(M)}_2>D_2(0)$
    (`prop:fixed-grid`): no fixed grid is optimal on all of $\Theta$, which is why the learner of
    `thm:refined` refines its grid;
  - a negative result: the direct extension of the empirical index of P002 to $[0,1]$ with TV is
    not consistent (`prop:naive`); it is the dead end named in C1's statement ("the method of
    types fails"), made precise.
- What C1 asks that the paper does not give: nothing of the question as posed (first-order limit
  for deterministic sizes; in fact the upper bounds now cover arbitrary random source sizes as well,
  matching the roadmap's source model). Beyond it: no second-order remainder for the suboptimal arms
  (`oq:second`), no matching lower bound when random source sizes fluctuate on the $\log T$ scale
  (`oq:random-lower`), and no fixed-grid discretisation rate for TV/KS (`oq:rate`).
  The owner's answer of 2026-12-19 (C1 stays open for a single learner) was given on version 1,
  which did not have `thm:refined`; this version answers that single-learner question.
- Acceptance criteria of the roadmap, one by one:
  1. Source model, drift, consistency class, criterion in the main result: `thm:refined` and
     `thm:fast` state arbitrary random source sizes generated as in `def:model`, the drift
     $d(\nu_{i^\star},\nu'_{i^\star})<L_{i^\star}$ on one optimal arm, and the criterion
     $\limsup(\mathbb E N_a(T)/\log T-\mathbb E[D_a(N'_a(T)/\log T)])\le0$; the class
     $\mathcal C(N')$ is in `def:class` and used in `prop:lower`, `cor:exact`, `cor:optimal`. Met.
  2. Closest known and why it is not a corollary: below, and in the Related work of the paper. Met.
  3. One explicit (target, source, size strategy) satisfying all hypotheses: `ex:instance`
     (densities, TV, $L=0.11$, $N'_k=\lfloor25\log T\rfloor$). Met.
  4. Lower bound with its class of learners explicit (`prop:lower`: $\mathcal C(N')$); upper bound
     with its algorithm completely defined (`def:schedule`, `def:fast-schedule`, `def:algo`,
     `def:p002-algo`, Algorithm 1). Met.
- Conventions of the roadmap changed: the main refined-grid upper bounds (`thm:refined`, `thm:fast`)
  now use the roadmap's random adaptive source sizes (`def:model`); `prop:lower` and the secondary
  fixed-grid reduction `thm:main` keep deterministic sizes (as in C1, PMM25 and P002); the drift is
  between laws (as D8 allows); consistency is $\mathcal C(N')$ for one deterministic sequence of
  sizes, declared in the Setting ("Conventions").

## Closest known

- **K2, K3, K4 (arXiv:2610.21582, mean drift on $[0,1]$).** Lower and upper bound with the mean
  constant $(1-c\mathcal K'_a)_+/\mathcal K_a$. With TV, KS or $W_1$ (each dominates the mean gap)
  the instances satisfy the mean condition, so K3 gives KL-UCB-Transfer the mean constant. Attempt
  to derive `thm:main`: the mean constant is $D^{\rm mean}_a(c)\ge D_a(c)$; on a finite support
  P002 Proposition 7.2 shows the inequality is strict when $d$ separates the KL projections, so K3
  does not give $D^{(M)}_a$ or $D_a$. It gives neither `prop:naive` (an algorithm with a different
  index) nor `prop:rate`.
- **K8 (KL-UCB-Transfer).** Its index uses the source only through
  $\mathcal K_{\inf}(\hat\nu'_a,\mu-L_a)$; it is the comparison learner of the simulations.
- **K7(b).** Unrelated (unknown $L$).
- **[PMM25, Theorem 3] (lower bound, any pseudo-distance, deterministic sizes).** Our `prop:lower`
  is its specialisation to laws on $[0,1]$ in our class $\mathcal C(N')$. PMM25's proof (per the
  bibliographer's note) does not address the order of inf and liminf and uses consistency at
  alternatives that need not satisfy the constraint; ours uses only alternatives in $\Theta$ with
  strict constraint and finite divergences (`lem:perturb`). Not a new result: credited as such in
  the paper ("This bound is PMM25 Theorem 3 for laws on [0,1]").
- **INC-P002 (v3), thm:main and cor:optimal.** The finite-support case. Attempt to derive
  `thm:main`: P002 applies only to laws carried by a known finite set; a law with a density is not.
  `thm:main`(i)-(ii) is P002's theorem applied to the rounded instance, after `lem:rounding` and
  `lem:reduction` (the new steps: contraction of the four distances by rounding, mean preservation,
  exactness of the reduction). `thm:main`(iii) and `prop:rate` are not in P002 (P002 has no grid
  and no limit).
- **Attempt to derive `thm:refined` from P002 or BMNTV23.** P002 `thm:main` is on one fixed
  finite set; its `lem:sub-constant` is a lower-semicontinuity argument on that set (a
  neighbourhood that depends on $S$), and its constants $C_1,C_2$ depend on $|S|$; applied to
  $S_{M_T}$ with $M_T\to\infty$ it gives nothing (the neighbourhoods may shrink with $M$). The new
  steps: the suboptimal arm is analysed at the laws on $[0,1]$ (`lem:lsc-unit`, `lem:sub-sched`),
  using that all the rounded empirical laws are within $1/M$ of one raw empirical law in $W_1$
  (`lem:w1-emp`); the optimal arm uses self-contained exact type counting (`lem:types-count`,
  `lem:types-source`, `lem:types-dev`, `lem:opt-sched`, `lem:opt-fast`) with constants $e^{O(m)}$
  uniform over arbitrary random source sizes. BMNTV23 refine a grid without source data (constant
  $1/\mathcal K_{\inf}$, MTS bound uniform in the support); with source data their argument does
  not apply (coupled pair, drift constraint).
- **Attempt to derive `thm:tv-dual` and `prop:splitting` from HT10, PMRM26 or P002.** HT10 Theorem 8
  gives a 1D dual for $\mathcal K_{\inf}(P,\mu)$ (a single law, single linear mean constraint).
  PMRM26 separates the duals of target and source because the mean drift decouples. P002 has only a
  weak-duality lemma with a functional multiplier $B$ on a finite set, and no finite-dimensional
  dual or splitting criterion on $[0,1]$. Writing $Q=\gamma+\alpha$, $Q'=\gamma+\beta$ eliminates
  the functional multiplier altogether and yields exact 3D strong duality on arbitrary Borel laws on
  $[0,1]$ (`thm:tv-dual`), from which $\Lambda_{\mathrm{TV}}$ and exact splitting (`prop:splitting`)
  follow.
- **Attempt to derive `prop:grid-barrier` from BMNTV23 or `prop:naive`.** Without source data,
  BMNTV23 prove that $M_t=O(\log T)$ grids work without bonus. `prop:naive` uses exact disjointness
  of empirical supports on $[0,1]$ ($M=\infty$). On a finite grid $S_m$, the supports can overlap,
  so `prop:grid-barrier` bounds the rounded mass of the source support by $B N'_k/m$, establishes
  uniform small overlap over all $t\ge T/\log T$ and $s\ge m_T$ via Hoeffding, and applies a new
  small-overlap empty-index lemma (`lem:almost-empty`) with an adapted martingale count.
- **Attempt to derive `thm:fast` and random source sizes from BMNTV23, PMRM26 or P002.** Exact type
  counting $\binom{n+m}{m}$ replaces P002's $(n+1)^{|S|}$ bounds, cutting the optimal-arm constants
  from $e^{O(m\log m)}$ to $e^{O(m)}$ uniformly over all random sizes (`lem:types-source`,
  `lem:types-dev`), so `thm:refined` and `thm:fast` no longer depend on P002's optimal-arm lemmas
  and handle arbitrary adaptive random source sizes via continuity of $D_a$ (`lem:D-cont`), a finite
  bin partition of $[0,\infty)$, and uniform $W_1$ concentration of the source stack.
- **Attempt to derive `prop:gain` and `prop:dirac` from P002 or K2–K4.** P002 Proposition 7.2(b)
  gives the gain criterion on a finite support, and Proposition 7.3 gives the $o(\log T)$ threshold;
  on $[0,1]$ `prop:gain` needs uniqueness of the $\mathcal K_{\inf}$-projection over all laws on
  $[0,1]$ (`lem:projection`) and weak compactness, and `prop:splitting` gives the continuum dual
  formula for $\Lambda_{\mathrm{TV}}$ and the exact splitting criterion.
- **[RH20, Remark 1 and Lemma 6].** The rounding itself and the $c=0$ case of the rate
  ($\mathcal K_{\inf}$ loses at most $1/(M(1-\mu)-1)$). Attempt to derive `prop:rate`: Lemma 6 is
  about $\mathcal K_{\inf}$ only (one law, no coupled pair, no drift constraint); our un-rounding
  must keep the pair within $L_a$ in $W_1$ and repairs it by a mixture with $(\nu_a,\nu'_a)$ that
  uses the slack $g_a$. Our $c=0$ case gives
  $\mathcal K_{\inf}\le\mathcal K^{(M)}+\log\frac{M(1-\mu)}{M(1-\mu)-1}$, consistent with
  (slightly sharper than) Lemma 6.
- **[AG12, Section 1.2].** Rounding to $\{0,1\}$; credited.
- **[BMNTV23, §4.2, Theorems 2–3, Remark 1]** (arXiv:2304.03056, read: §4.1 from Theorem 2, §4.2).
  Rounded Multinomial TS with a grid of size $O(\log T)$ attains $1/\mathcal K_{\inf}$ on $[0,1]$
  *without source data*, thanks to an MTS bound uniform in the support size (Theorem 2) and RH20
  Lemma 6. This is the no-transfer analogue of `thm:refined`; it does not give `thm:main` or
  `thm:refined` (no source data, no drift constraint, no coupled pair). Its grid of size $O(\log T)$
  is much faster than our schedule (`oq:second`). Cited in the Related work and in `oq:second`.
- **arXiv:2606.09191 (risk-averse TS; search snippet only).** Uses grid-restricted divergences and
  lower semicontinuity to pass to the continuum, the same template as `lem:J-limit`, without source
  data. Not cited (not read).

## Sanity checks

- $c=0$: $D_a(0)=1/\mathcal K_{\inf}(\nu_a,\mu^\star)$, $D^{(M)}_a(0)=1/\mathcal K^{(M)}_a$;
  `thm:main`(iii) gives $\mathcal K^{(M)}_a\uparrow\mathcal K_{\inf}$, consistent with RH20 Lemma 6.
- $M=1$ (grid $\{0,1\}$): the rounded instance is Bernoulli, and P002 `prop:bernoulli` (Bernoulli
  laws: no gain over the mean drift) applies to it; `thm:main` still holds ($|S|=2$).
- $d=$ mean gap: rounding keeps means, so the rounded instance has the same mean drift; the
  constant $D^{(M)}_a$ is the mean constant of the rounded laws, which tends to the mean constant on
  $[0,1]$ (K3's constant): consistent with K3/K4.
- $\mu^\star=1$: $D_a\equiv0$ (`prop:lower` Step 1); `thm:main`(i): $\mathcal K^{(M)}_a=\infty$
  (no law on the grid with mean $\ge1$ other than $\delta_1$, at infinite divergence), read as 0.
- Laws already on $S_M$: $P\rho_M=P$ for $P\in\mathcal P_M$ (a grid point is rounded to itself),
  and the learner is P002's learner.
- Ties, $N'=0$: inherited from P002's definition ($N'_k\mathrm{KL}:=0$).
- `prop:naive` degenerate checks: $L\to1$ makes the size condition $N'\ge2\delta_T/(1-L)$ blow up
  (the result needs $L<1$; for $L\ge1$, TV$\le1$ always holds and the index is not empty). With
  atoms (e.g. laws on a finite set) the argument fails, consistent with P002's theorem.
- `thm:refined` with $N'=0$: constant $1/\mathcal K_{\inf}(\nu_a,\mu^\star)$ on $[0,1]$, that of
  empirical KL-UCB (CGMMS13) and of BMNTV23; with a constant schedule (excluded, $M_t\not\to\infty$)
  `prop:fixed-grid` shows the claim would be false, consistent with the proof needing
  $M_{s_1}>2/\varrho_0$.
- `thm:refined` with $\mu^\star=1$: $D_a=0$, $\mathcal K_{\inf}=\infty$; part (i) gives 0; the proof
  needs $\mu^\star-\varepsilon<1$ only (no hypothesis $\mu^\star<\max S$ as in P002).
- `thm:fast` with a bounded sequence $(M_t)$: `lem:opt-fast` still holds (no growth condition),
  but `lem:sub-sched` needs $M_t\to\infty$, and `prop:fixed-grid` shows the first-order claim
  would be false; with $M_t\log M_t\asymp\log t$ the bonus would be of order $\log T$ and change the
  first-order constant, consistent with the growth condition.
- `prop:dirac` against `prop:gain`(a): $\mathrm{TV}(Q^\star,\delta_z)=\mathrm{KS}=1-p^\star=
  (\mu^\star-z)/(1-z)$ and $W_1(Q^\star,\delta_z)=\mu^\star-z$, so the gain thresholds agree; with
  $z=0$ the four $\Lambda_d$ coincide (laws on $\{0,1\}$ for arm 2: the Bernoulli case, consistent
  with P002 `prop:bernoulli`); with $c=0$, $D_2(0)=1/\mathcal K$; as $c\to\infty$ with
  $L<(\mu^\star-z)/(1-z)$, $\mathcal K^\infty_2=\infty$ for TV ($Q(\{z\})\ge1-L>p^\star$ is
  impossible) and $D_2(c)=0$ for $c\ge1/\Lambda$, consistent with `prop:gain`(b).
- `ex:instance` and `prop:gain`(a): $\mathrm{TV}(Q^\star_2,\nu_2)\approx0.189>0.11$ (numerical,
  `notebook/projection13.py`; $\lambda^\star\approx2.4646<1/(1-\mu^\star)$, no mass at 1, $1/\mathcal
  K_{\inf}\approx5.2777$ as in `constants13.txt`), consistent with $D^{(2)}_2(25)\approx3.09<5.28$.
- `thm:tv-dual` verified numerically against `prop:dirac` (diff $\le 1.3\cdot10^{-15}$), against
  P002's primal solver `p002_d8.py` on `ex:instance` ($M=2$, diff $\le 10^{-8}$) and on a 5-point
  instance with $\nu\neq\nu'$ (diff $\le 2\cdot10^{-8}$), and used to compute the continuum
  constants of `ex:instance` (`notebook/dual_constants13.py`: $1/\mathcal K_{\inf}=5.2777$,
  $\Lambda_{\mathrm{TV}}=0.048328$, $1/\Lambda_{\mathrm{TV}}=20.692$, $D_2(5)=3.7325<4.0024$,
  $D_2(10)=2.3347<2.7271$, $D_2(25)=0$, strictly below the additive bound). At $c=0$, `thm:tv-dual`
  reduces to Honda–Takemura's 1D dual; at $t=0$, `prop:splitting`(a) recovers $\mathcal K_{\inf}(\nu'_a,\mu^\star-L_a)$.
- `prop:grid-barrier` checked numerically on `ex:instance` with $M_t=\lceil80\log(t\vee3)\rceil$,
  $c=25$, $T=3000$: indices collapse to $-\infty$ and arm 2 is pulled 2859/3000 times.
- `lem:types-count`, `lem:types-source`, `lem:types-dev`: at $m=1$, $\binom{n+1}{1}=n+1$ and
  $\sum_{n\ge0}(n+1)z^n=(1-z)^{-2}$; at $\eta\to0$, $b_1=\eta^3/4\to0$ and the bound blows up.
- `lem:opt-fast`: for any $\psi(m)\to\infty$, $A-\psi(m)\le0$ eventually, so $C_\star<\infty$; if
  $\psi$ is bounded (e.g. $\psi\equiv\kappa$), $C_\star=\infty$ whenever $A>\kappa$, consistent with
  requiring $\psi(m)\to\infty$.
- No `[Lean]` entry in KNOWN.md.
- The explicit example: `ex:instance` (Section 8); rounded laws checked by simulation
  (2,000,000 draws: (0.0200, 0.7698, 0.2102) and (0.0335, 0.9329, 0.0336)).

## Weak points

0. `thm:tv-dual` (new in round 3): Step 3 (convexity of $\mathrm{KL}(P,\mu)$ on $\mathcal M_+$ and
   Slater's condition in $\mathbb R^5$ for $w_0>0$), Step 4 (the perturbation by $\zeta>0$ of
   $(A,v)$ bounding $q_\zeta,q'_\zeta\le(x+c)/\zeta$ and monotone convergence as
   $\zeta\downarrow0$; the scalar was called $\delta$ before revision round 1), and Step 5
   (rescaling by $\tau=(x+c)/S_0$ with $S_0>0$).
0'. `prop:splitting` (new in round 3): Step 1 ($\lim_{x\downarrow0}J_a(x,c)=c\Lambda_{\mathrm{TV}}$
   via mixing with $Q_0$), Step 3 (reverse Fatou as $x_n\downarrow0$ and the three subcases for
   $t_0=\mu^\star+u/\lambda$ reducing $v+\min(0,A(y))$ to $1-\lambda(\max(y,t)-\mu_t)$).
0''. `lem:D-cont` and `lem:sub-sched`(b) for random source sizes (new in round 3): continuity of
   $c\mapsto J_a(x,c)$ at $c=0$, the finite bin partition $E_0,\dots,E_R$ and independence of
   $E_0,(\mathcal E'_T)^c\in\mathcal S$ from $\mathcal B^0_T$.
0'''. `prop:grid-barrier` (new in round 3): the $\mathcal F_t$-measurability of $B_t,E_t$ (so
   tie-breaking $V_t$ is independent of $\mathcal F_t$), the constants $m_T=\lceil60\alpha\log T/\eta^2\rceil$
   and $\min(\alpha,c\eta/6)$ in the rate condition, and the union bound on $\mathcal G_T^c$.

1. `cite:INC-P002-thm:main` and `lem:reduction`(c): the restatement of P002's model with an
   enlarged randomisation. Our learner uses the extra uniforms $W$ only for rounding; the rounded
   data and $(V_t)$ have exactly P002's joint law, so the counts have the same law. The point to
   check is that P002's theorem is about the law of the counts only (it is: its statements are on
   $\mathbb E N_a(T)$).
2. `lem:lsc-d` for TV: the reduction of TV to continuous test functions (regularity + Urysohn);
   and `lem:J-limit` uses joint weak lower semicontinuity of KL (Donsker–Varadhan) and
   $\nu_a\rho_{M_n}\to\nu_a$; and the convention $0\cdot\infty=0$ when $c=0$ (the source term is
   dropped before taking limits).
3. `prop:rate`, Step 2: the repair of the drift constraint uses
   $(1-t-s)(L_a+2/M)+t\,d(\nu_a,\nu'_a)\le L_a+2/M-tg_a$, which needs $L_a\ge0$ only; and the mean
   repair drops $(t+s)/M$. The case where a divergence of the grid pair is infinite with weight 0 is
   handled by $Q:=q$.

## Searches

- "transfer learning bandit prior samples total variation distance between source and target
  distributions asymptotically optimal regret" (2026-12-19): PMM25, PMRM26, contextual transfer
  works (Cai et al. 2024, covariate shift), causal bounds, latent continuity; no TV/W1 nonparametric
  transfer bandit result.
- "bandit offline data Wasserstein distance source target reward distribution lower bound regret
  nonparametric bounded rewards" (2026-12-19): PMM25, Cheung–Lyu (biased offline data, mean bias),
  estimation papers with W2/W∞; nothing on the constant on $[0,1]$.
- "randomized rounding rewards finite grid bandit asymptotic optimality K_inf discretization gap
  vanishes" (2026-12-19): arXiv:2606.09191 (risk-averse TS, grid + lsc), KL Maillard sampling
  (Bernoulli rounding is not optimal), multimodal bandits; no transfer.
- "multinomial Thompson sampling randomized rounding grid bounded rewards regret constant converges
  to K_inf as grid refines" (2026-12-19): RH20 (Remark 1, Lemma 6), arXiv:2304.03056 (rounded MTS
  with an $O(\log T)$ grid, anytime re-rounding).
- "historical data bandit distribution shift total variation contamination source samples KL-UCB
  empirical likelihood index" (2026-12-19): PMRM26, empirical-likelihood bandits (arXiv:2610.18055,
  Karampatziakis et al. 2020), CGMMS13; no TV-contamination transfer.

- "bandit transfer source samples distance between distributions total variation Wasserstein
  asymptotically optimal algorithm bounded rewards discretization grid refined over time"
  (2026-12-20): PMM25, latent-continuity transfer, Dirichlet sampling, the general recipe for
  randomised bandits; nothing on a refined grid with source data.
- arXiv abstract page of 2303.06058 (2026-12-20): title and authors confirmed (Baudry, Suzuki,
  Honda); MED and h-NPTS on bounded laws, no source data.
- `"total variation" dual "Kullback-Leibler" infimum pair of probability measures bandit transfer`
  and `minimize KL(P, Q) + KL(P', Q') subject to TV(Q, Q') dual formula` (2026-12-21): standard
  Fenchel-Rockafellar formulations use the infinite-dimensional bounded-function dual of TV
  ($\|g\|_\infty\le1$); no published three-dimensional concave dual or TV splitting criterion for
  coupled transfer programmes on $[0,1]$.

- Attribution audit of revision round 1 (2026-12-21), on the worst-case expectation over a
  total-variation ball (`lem:tv-max-mean`, referee item SC1.2): web search
  `Rahimian Bayraksan Homem-de-Mello identifying effective scenarios distributionally robust total
  variation arXiv` found Rahimian, Bayraksan, Homem-de-Mello, Math. Program. 173 (2019) 393-430
  (no arXiv version found) and the multistage follow-up arXiv:2109.06791 (SIAM J. Optim. 2022).
  The text layer of arXiv:2109.06791 was skimmed: its Proposition 4 writes the nested problem with
  total-variation ambiguity sets through the risk measure
  $\gamma\sup[\cdot]+(1-\gamma)\mathrm{CVaR}_\gamma[\cdot]$, on finite scenario sets, attributed to
  the 2019 paper. Not cited in the paper (statement not copied into a note, discrete setting); the
  identity is described in Appendix "Sources of the techniques" as a known identity of
  distributionally robust optimisation, with our self-contained proof on $[0,1]$. The referee also
  names Rockafellar-Uryasev (2000), Shapiro (2017, SIAM J. Optim. 27(4), Section 3.2) and Jiang-Guan
  (2018); not read.

## Reading notes

- PMM25: Theorem 3, Lemma 7, Appendix A, from `literature/notes/PMM25.md` (verbatim statements read
  by the bibliographer from arXiv v1).
- RH20: Remark 1 and Lemma 6, from `literature/notes/RH20.md`.
- AG12: Section 1.2, from `literature/notes/AG12.md`.
- GMS19: Lemma 1, (10), (11), Theorem 1, from `literature/notes/GMS19.md`.
- CGMMS13: Theorem 2, Algorithm 3; HT10: Theorem 8; PMRM26: Theorem 3, §5.2: from their notes.
- BMNTV23: arXiv v1 PDF, §4.1 from Theorem 2 and §4.2 in full (new note `literature/notes/BMNTV23.md`).
- INC-P002 v3, Appendix D (lemmas D.3-D.9, proofs) and Section 7 (`prop:criteria`, `prop:threshold`)
  read for `lem:opt-sched`, `cite:INC-P002-lem:delta`, and the attribution of `prop:gain`/`prop:splitting`.
- INC-P002 v3: `paper.tex` read in full for Sections 1–6 (definitions, `thm:main`, `cor:optimal`,
  `prop:lower`) and the notebook code `calculs/sim.py` (copied to `notebook/p002_index.py`).
- GMS19 Lemma 3 (mixing with a Dirac mass near the top of the support), from
  `literature/notes/GMS19.md` (verbatim), for the attribution of `lem:perturb` (revision round 1).
- RH20 Theorem 5 (nonparametric Thompson sampling on arbitrary laws on $[0,1]$), from
  `literature/notes/RH20.md`; CGMMS13 Theorem 2 is for finitely supported laws ($\mu_a>0$,
  $\mu^\star<1$), from `literature/notes/CGMMS13.md` (revision round 1, SC1.1).
- INC-P002 v3, proof of `lem:D` (Appendix C, Step 3: mixing a coupled pair with the endpoint Dirac
  mass and a common law), for the attribution of `lem:perturb`.

## Changes in revision round 1 (2026-12-21)

Answers to `referee-scope` and `referee-proofs` on head `1a5f27a27f81`.

- `def:model`: the source stacks of the $K$ arms, the prior randomisation $U'$, the target stacks
  and the online randomisation are now stated mutually independent (PF1.1). This was the intended
  model (the source sizes are functions of the source stacks and $U'$); `lem:reduction`(a) now
  proves the independence from $U'$.
- Main text shortened and restructured (SC1.5, SC1.8): the results on a fixed grid
  (`def:constant-M`, `thm:main`, `cor:optimal`, `prop:fixed-grid`, `prop:rate`) moved to a new
  Appendix "Results on a fixed grid"; `lem:projection` and `prop:dirac` moved to the appendix of
  Section 5 (statements unchanged); new abstract, introduction, related work, overview and
  discussion paragraphs written as short paragraphs with displays. `prop:splitting` names the
  infimum $m^{\rm TV}$ in its statement (same statement); `thm:tv-dual`(a) displays its three cases
  as a list (same statement).
- Appendix proofs of `lem:sub-sched`, `thm:tv-dual`, `prop:grid-barrier` (with `lem:almost-empty`)
  rewritten in named steps with displayed chains and fewer local symbols (SC1.5, SC1.9, SC1.10);
  no change of mathematics.
- `lem:D-limit`, `lem:growth`: the hypothesis $\mu_a<\mu^\star$ is in the statement (PF1.4).
- `\uses`/`\proves` completed (PF1.2, PF1.3).
- Appendix "Sources of the techniques" split in two tables and corrected (SC1.2, SC1.3, SC1.4).
- Related work: CGMMS13 Theorem 2 is quoted for finitely supported laws; RH20 Theorem 5 for
  arbitrary laws on $[0,1]$ (SC1.1).
