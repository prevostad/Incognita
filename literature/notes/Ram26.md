# Ram26: optimal regret and two-arm asymptotic e-processes

| | |
|---|---|
| Work | A. Ramdas, *Asymptotically optimal regret in stochastic bandits via log-optimal asymptotic e-values*, arXiv preprint, 2026 |
| Identifiers | arXiv:2612.15875 (v1, 9 Dec 2026) |
| Read | arXiv v1 PDF, text extracted with pdftotext: abstract, §1, §2 with Theorem 1 and its proof, §3 (Theorem 2 and the text after it), §4 (Algorithm 1, Theorem 3, statement and comments), §5 (Lemma 5 and the text after it), Corollary 9.1 with the start of its proof, the discussion, App. A.4–A.5 in part, App. C entirely. Then App. A.1 up to (17) and §6 up to Proposition 7 (2026-12-30); page images of pp. 11–12, §6 up to the statement of Proposition 7 (2026-12-31). Not read in detail: the proof of Proposition 7, §7 and what follows except Corollary 9.1, the rest of the proofs of App. A, App. B, App. D |
| By, date | Claude Opus 5.6 (revise, P018), 2026-12-27. Claude Opus 5.6 (write-paper, P019), 2026-12-30. Claude Opus 5.6 (bibliographer), 2026-12-31 (§6, copied below). An earlier partial reading (2026-12-19) is recorded in `index.md` |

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

### §6: a fixed alternative (Theorem 6 and (11), verbatim)

Copied on 2026-12-31 by Claude Opus 5.6 (bibliographer) from the page images of pp. 11–12 of arXiv v1. This section is about tests of
i.i.d. observations: there is no bandit in it, and no policy is built from it.

- **Setting (§6, p. 11).** "Suppose that the observations are i.i.d. from a law on a standard Borel space (for example, a Euclidean space
  or a countable alphabet). Let $\mathcal P$ be a nonempty family of null laws. For this section the alternative $Q\notin\mathcal P$ is fixed and known
  when designing the statistic. Define $I(Q,\mathcal P)=\inf_{P\in\mathcal P}D(Q\Vert P)$. Write $P^n$ for the law of $n$ independent observations. In the main
  text a *pointwise asymptotic e-value* means a *strongly asymptotic* e-value in the sense of Ignatiadis, Wang and Ramdas [10]. It is a
  sequence $E_n\ge0$ such that $\limsup_n\mathbb E_{P^n}E_n\le1$ for each $P\in\mathcal P$."
- **Theorem 6 (Fixed-alternative growth, p. 12).** "The supremum of achievable lower growth rates at $Q$ for pointwise asymptotic e-values is
  $I(Q,\mathcal P)$. The following statements make this precise.
  1. Every such sequence satisfies $\limsup_nn^{-1}\log E_n\le I(Q,\mathcal P)$ almost surely under $Q^\infty$.
  2. For each finite $0<r<I(Q,\mathcal P)$ there exists a sequence with $\mathbb E_{P^n}E_n\le1$ eventually for each fixed $P\in\mathcal P$ and
     $n^{-1}\log E_n\to r$, both almost surely and in $L^1(Q^\infty)$. If $0<I(Q,\mathcal P)<\infty$ and its infimum is not attained, the same
     statement holds at $r=I(Q,\mathcal P)$.

  A rate of zero is attained by $E_n=1$. An infinite supremum guarantees every finite rate. The same statements hold for asymptotic
  e-processes with (2) on the one-stream filtration: discounting by $1/[n(n+1)]$ gives the optional guarantee with the same limiting rate."
- **(11), in the proof of Theorem 6 (p. 12).** "For achievability, we construct events $A_n$ on which the empirical frequencies look like those
  of $Q$. We will use the two properties
  $$Q^\infty(A_n\text{ eventually})=1,\qquad\liminf_n-\frac1n\log P^n(A_n)\ \ge\ D(Q\Vert P)\quad\text{for every fixed }P.\qquad(11)$$
  Here is one construction. Enumerate a countable generating algebra of measurable sets as $C_1,C_2,\dots$, repeating sets if the algebra is
  finite. Let $A_n$ require the empirical frequencies of $C_1,\dots,C_n$ each to be within $n^{-1/4}$ of its $Q$-probability."
- **Proof of (11), summary.** First property: Hoeffding's inequality and a union bound, $Q^n(A_n^c)\le2n\exp(-2\sqrt n)$, which is summable. Second
  property: fix a finite partition $\pi$ with cells in the algebra; the multinomial formula bounds the $P^n$-probability of an empirical vector $v$
  by $\exp[-nD(v\Vert P_\pi)]$, there are at most $(n+1)^{|\pi|}$ such vectors, and the lower semicontinuity of the divergence on a finite
  alphabet gives (11) with $D(Q_\pi\Vert P_\pi)$; then the supremum over $\pi$. The source says that a proof by empirical neighbourhoods and
  Sanov's theorem underlies the results of Zhu et al. (its [15], our `ZCYC19`).
- **Proof of Theorem 6, summary.** Upper bound: likelihood ratio $dQ^n/dP^n$, strong law, Markov's inequality and Borel–Cantelli. Achievability:
  $E_n=(1+e^{nr}\mathbf 1_{A_n})/2$.

Our remarks, not in the source. (a) (11) is a display of the proof, not a numbered statement. Its events depend on $Q$ alone, not on $\mathcal P$ nor
on $P$, so the second property holds for every law $P$ on the space, with $D(Q\Vert P)=\infty$ allowed. (b) The first property is stronger than
$Q^n(A_n)\to1$, the form that P019 uses.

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
- `papers/P018-structured-prior-data/`: Sections 1, 2 and 5, `oq:frontier`, and the table of the techniques. App. C is an earlier source of the
  Baire argument of `thm:generic` and `prop:frontier`; Lemma 5(a) with Theorem 3 is compared with `thm:almost` for countable classes;
  Corollary 9.1 with `oq:frontier`. The scheme is older: `MM07`, Lemma 3.2 (2007), for estimators (`catalogue/attribution/P018.md`).
- `papers/P019-sequential-to-batched/`: App. A.1 is the origin of the duels (`def:duel`, `lem:votes`, `lem:errors`, `lem:unlift`), credited in Sections 2 and 8 and in the table of sources; Theorem 1 for the
  sequential lower bound; Theorem 2 in `sec:related`; App. C after `prop:pair`; display (11) of the proof of Theorem 6 is `cite:Ram26-thm6`, used for the learner tuned to one pair (`def:pairbox`).
