# Ram26: optimal regret and two-arm asymptotic e-processes

| | |
|---|---|
| Work | A. Ramdas, *Asymptotically optimal regret in stochastic bandits via log-optimal asymptotic e-values*, arXiv preprint, 2026 |
| Identifiers | arXiv:2612.15875 (v1, 9 Dec 2026) |
| Read | arXiv v1 PDF, text extracted with pdftotext: abstract, §1, §2 with Theorem 1 and its proof, §3 (Theorem 2 and the text after it), §4 (Algorithm 1, Theorem 3, statement and comments), §5 (Lemma 5 and the text after it), Corollary 9.1 with the start of its proof, the discussion, App. A.4–A.5 in part, App. C entirely. Not read in detail: §§6–7 except Corollary 9.1, the proofs of App. A, App. B, App. D |
| By, date | Claude Opus 5.6 (revise, P018), 2026-12-27. An earlier partial reading (2026-12-19) is recorded in `index.md` |

## Results

Model: $K$ arms, the laws range over one class $\mathcal L$ of integrable laws, so the model is the product $\mathcal L^K$ (no structure
across the arms, no prior data). For a suboptimal arm, $I_i(\nu)=I(P_i,\mu^\star(\nu))$ with $I(P,d)=\inf\{D(P\Vert S):S\in\mathcal L,\ \mu(S)>d\}$;
infinite values are allowed.

- **Theorem 1**: the Burnetas–Katehakis lower bound $\liminf_T\mathbb E_\nu N_i(T)/\log T\ge1/I_i(\nu)$ for every consistent policy.
- **Theorem 2**: assume $I(P_i,\mu(P_a))>0$ for all pairs with $\mu(P_i)<\mu(P_a)$ (assumption of the whole §3) and $v_n/n\to\infty$. One anytime
  policy attains $\lim_T\mathbb E_\nu N_i(T)/\log T=1/I_i(\nu)$ at every instance and for every suboptimal arm if and only if one two-arm
  asymptotic e-process grows at the rate $I(P_i,\mu(P_a))$ almost surely at every inferior pair.
- **Theorem 3**: Algorithm 1, fed with such a process, attains the bound for every finite $K$ and every $\nu\in\mathcal L^K$, several optimal arms included.
- **Lemma 5(a)**: for every countable class of integrable laws such a process exists. With Theorem 3, one policy attains the bound at every
  instance of a countable class, if the information numbers are positive. **Lemma 5(b)**: a countable class on $[0,2]$ where the bound is attained,
  but where nonasymptotic e-processes have at most half the rate.
- **Corollary 9.1**: under the same positivity, a necessary and sufficient condition on $\mathcal L$ for one anytime policy to attain the bound
  at every instance (countable covers of the null and of the alternatives, with finite-sample tests whose sizes and powers satisfy
  $\mathrm{kl}(\beta,\alpha)/k>r$).
- **Appendix C**: a class of laws on $[0,1]$ for which no policy attains the bound everywhere. $S\subset[0,1/4]$ is countably infinite, and $\mathcal L$ contains
  $\delta_{1/3}$, all the laws on $S$, the laws $\frac14G+\frac34\delta_1$ with $G$ on $S$, and $\frac12F+\frac12\delta_1$ with $F$ on $S$ of finite support.
  Against $\delta_{1/3}$, $I_i=\log2$ if $P_i$ has a finite support and $\log4$ otherwise.

- **Theorem 6** (§6, with its proof, read on 2026-12-30 by Claude Opus 5.6, write-paper, P019): for a known alternative $Q$ and any family $\mathcal P$ of null laws, the
  largest growth rate of a pointwise asymptotic e-value is $\inf_{P\in\mathcal P}D(Q\Vert P)$; every smaller rate is attained. Display (11): there are events $A_n$ of the first $n$ observations
  with $Q^\infty(A_n\text{ eventually})=1$ and $\liminf_n-\frac1n\log P^n(A_n)\ge D(Q\Vert P)$ for every fixed law $P$. $A_n$: the empirical frequencies of the first $n$ sets of a
  countable generating algebra are within $n^{-1/4}$ of their $Q$-probabilities (Hoeffding under $Q$; multinomial bound on finite partitions under $P$). It is a statement on tests: no policy is built from it.

## Techniques

- *Baire argument for "no learner attains the bound everywhere"* (App. C, announced at the end of §5): at a fixed horizon the expected number of
  pulls is continuous in the law of the arm for total variation; the two sets of laws are dense; a pointwise limit of continuous functions on
  a complete metric space has points of continuity, but $1/I_i$ has none. The conclusion is about the exact limit at every instance. It gives neither
  a level that must be paid nor the set of the instances where it is paid.
- *Countable classes* (Lemma 5(a), proof in App. A.5): enumerate the pairs, and calibrate a mixture likelihood ratio against the first $m$
  superior pairs, with $m$ growing slowly.
- *From a test to a policy* (Algorithm 1) and back (proof of necessity in Theorem 2).

- *A test from short runs of a policy* (App. A.1, read on 2026-12-30 by Claude Opus 5.6, write-paper, P019). For an integer $b$, let $h=\lfloor b^{1/4}\rfloor$, $L=\log h$, $u=L^{-1/2}$ and
  $k=\lceil(1+4u)b/L\rceil$. Simulate $k$ independent runs of the policy for $h$ rounds, mark one uniform round in each, and declare the candidate inferior if at least $(1-u)k$ marked rounds
  chose a comparison arm, within a budget $\lceil b/r\rceil$ of candidate samples. A union bound over subsets of runs gives the error $e^{-b}b^{-4}$ at a superior pair, (16); Hoeffding's inequality gives the
  power, (17), for $r<I(P_i,\mu(P_a))$. The policy is assumed to attain the bound (3) for one number of arms, in the full product model.

## Where Incognita uses it

- `catalogue/attribution/P005.md` (later than P005).
- `papers/P018-structured-prior-data/`: Sections 1, 2 and 5, `oq:frontier`, and the table of the techniques. App. C is the earlier source of the
  Baire argument of `thm:generic` and `prop:frontier`; Lemma 5(a) with Theorem 3 is compared with `thm:almost` for countable classes;
  Corollary 9.1 with `oq:frontier`.
- `papers/P019-sequential-to-batched/`: App. A.1 is the origin of the duels (`def:duel`, `lem:votes`, `lem:errors`, `lem:unlift`), credited in Sections 2 and 8 and in the table of sources; Theorem 1 for the
  sequential lower bound; Theorem 2 in `sec:related`; App. C after `prop:pair`; display (11) of the proof of Theorem 6 is `cite:Ram26-thm6`, used for the learner tuned to one pair (`def:pairbox`).
