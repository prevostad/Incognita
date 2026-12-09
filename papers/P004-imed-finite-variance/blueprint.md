# Blueprint of P004-imed-finite-variance

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The formalisation is split (AGENTS.md §6.1; role `formalize-statements`, Size): the first statements
pull request adds the definitions with their checks and catalogue entries, and no frozen statement;
the next ones freeze every result of the paper, in the order of the table below.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:model | definition | Incognita.StochasticBandits.semiBoundedLaws, Incognita.StochasticBandits.semiBoundedMomentLaws | new (`Incognita/StochasticBandits/SemiBounded.lean`); $\mathcal M_r$ = `semiBoundedMomentLaws r \ {Measure.dirac 1}`; arms, instances, means, $m^\star$, $\Delta_a$ reused (LML: `Kernel α ℝ`, `(ν a)[id]`, `gap ν a`) |
| def:kinf | definition | LMLExplore.Bandits.dInf, InformationTheory.klDiv | reused: $\mathcal K_{\inf}(P,\mu;\mathcal D)$ = `dInf D P μ` (strict inequality, `inf ∅ = ∞`), $\mathcal K_{\inf}(P,\mu)$ = `dInf semiBoundedLaws P μ`; the empirical law $\hat P[x_{1:s}]$ is written `(s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (x l)`, as in P000 |
| def:run | definition | Learning.Algorithm, Learning.trajMeasure, Learning.Environment.bandit, Learning.pullCount, Bandits.regret | reused (LML), as in P007; the samples $X_{a,s}$ are LML's `rewardByCount A R a s` (the array model, law `⨂ (a, m), ν a`: `hasLaw_rewardByCount_infinitePi`) |
| def:classes | definition | LMLExplore.Bandits.IsConsistent, Incognita.StochasticBandits.IsUniformlyFastConvergent | reused (LMLExplore; P007) |
| def:imed | definition | Incognita.StochasticBandits.IsIMED, Incognita.StochasticBandits.imedIndex, Incognita.StochasticBandits.imedDiv, Incognita.StochasticBandits.imedKinf, Incognita.StochasticBandits.imedBestMean, Incognita.StochasticBandits.imedProd, Incognita.StochasticBandits.imed | new (`Incognita/StochasticBandits/IMED.lean`); "IMED with any tie rule" is `IsIMED alg`; `imed` is one instance (planned roadmap name) |
| def:rate | definition | Incognita.StochasticBandits.dualObjective, Incognita.StochasticBandits.dualMaximiser, Incognita.StochasticBandits.chernoffRate | new; $\mathcal K_i$ and $\tilde\Lambda_i(\delta)$ written inline in the statements |
| def:dev | definition | Incognita.StochasticBandits.devWeight, Incognita.StochasticBandits.devFunctional | new |
| thm:main | frozen | (next statements pull request) | |
| cite:HT15-thm3 | cited | (not frozen) | compared with, not used |
| cite:GMS19-thm1 | cited | (not frozen) | used by cor:optimal and cor:pareto; LMLExplore has the consistent form (`eventually_mul_log_le_integral_pullCount_of_isConsistent`); the uniformly fast convergent form is to be proved by `prove` |
| cor:optimal | frozen | (next statements pull request) | items (a) and (b), one statement per claim |
| thm:counter | frozen | (next statements pull request) | items (i) and (ii) |
| cor:pareto | frozen | (next statements pull request) | the law $P_{q,\varpi}$ is `Incognita.StochasticBandits.paretoLowerLaw q ϖ` (new) |
| lem:three-moments | frozen | (next statements pull request) | |
| lem:sup | frozen | (next statements pull request) | items (a) and (b) |
| prop:key | frozen | (next statements pull request) | |
| cite:HT15-thm2 | cited | (not frozen) | its empirical form is lem:dualfacts(c) |
| lem:dualfacts | frozen | (next statements pull request) | items (a)–(d); (c) also identifies `imedKinf` with the primal $\mathcal K_{\inf}$ of the empirical law; (d) is already the library check `Incognita.StochasticBandits.dInf_semiBoundedLaws_dirac_zero` (its proof will be one line) |
| lem:optimizer | frozen | (next statements pull request) | items (a)–(c) |
| lem:shift | frozen | (next statements pull request) | |
| lem:subopt | frozen | (next statements pull request) | |
| lem:class | frozen | (next statements pull request) | |
| lem:pa-assumptions | frozen | (next statements pull request) | items (a)–(c) |
| lem:decomp | frozen | (next statements pull request) | |
| lem:termA | frozen | (next statements pull request) | |
| lem:termB | frozen | (next statements pull request) | |
| lem:termC | frozen | (next statements pull request) | |
| lem:bennett | frozen | (next statements pull request) | |
| lem:grid | frozen | (next statements pull request) | |
| lem:moments | frozen | (next statements pull request) | items (a) and (b) |
| lem:goodpart | frozen | (next statements pull request) | |
| lem:jump | frozen | (next statements pull request) | |
| lem:explore | frozen | (next statements pull request) | |
| lem:pairs | frozen | (next statements pull request) | |

## Modelling decisions

1. **Laws and the model.** A law is a `Measure ℝ`. $\mathcal S$ is `semiBoundedLaws`: probability
   measures with `∀ᵐ x ∂P, x ≤ 1` (that is $P((-\infty,1])=1$) and `Integrable id P`. $\mathcal S_r$
   is `semiBoundedMomentLaws r`, with the moment condition `Integrable (fun x ↦ |x| ^ r) P`, which for
   this continuous function is the finiteness of $\mathbb E_P|X|^r$. $\mathcal M_r$ is not a new
   definition: `semiBoundedMomentLaws r \ {Measure.dirac 1}`. The roadmap's planned `momentLaws ε B`
   is another class ($\mathbb E_P|X|^{1+\varepsilon}\le B$, no upper bound on the rewards) and is not
   used here. Means are Bochner integrals `P[id]`, as in LMLExplore's `dInf` and LML's `gap`.
2. **$\mathcal K_{\inf}$** is LMLExplore's `dInf semiBoundedLaws P μ` (strict inequality on the mean,
   `inf ∅ = ∞`, in `ℝ≥0∞`); no new definition. On a class $\mathcal D$, `dInf D P μ`.
3. **Instances and learners**, as in P007: arms a `Fintype α` with `[Nontrivial α]` for $K\ge2$,
   `[MeasurableSpace α] [MeasurableSingletonClass α]`; an instance is `ν : Kernel α ℝ` with
   `[IsMarkovKernel ν]` and `∀ a, ν a ∈ semiBoundedLaws` ($\nu\in\mathcal S^\alpha$); a learner is an
   LML `Algorithm Unit α ℝ`, run by `trajMeasure alg (Environment.bandit ν)`; rounds from `0`, as in
   the paper; $N_a(T)$ is `pullCount IT.action a T`. The paper's uniform seed $U$ is the
   randomisation of LML's policies.
4. **IMED and its tie rules.** The paper's "IMED with any tie rule" is "every `alg` with
   `IsIMED alg`": after every history, the policy gives mass `1` to the arms of minimal
   `imedIndex`. The index is in `EReal`: `⊥` for an arm not yet pulled, so that IMED pulls every
   arm once before any arm twice, in an order chosen by the tie rule (the first $K$ rounds of
   Algorithm 1), and otherwise $N_a D_a + \log N_a\in[0,\infty]$, with $N\cdot\infty=\infty$ for
   $N\ge1$. $\hat m_a(t)$ is LML's `empMean'`, $\hat m^\star(t)$ is `imedBestMean` (the maximum over
   the arms), and $D_a(t)$ (`imedDiv`) is `0` for an empirical leader ($\hat m_a=\hat m^\star$,
   exact equality, as in the paper). `imed` (LMLExplore's index policy on `-imedIndex`) is one IMED
   learner (`isIMED_imed`).
5. **The empirical divergence of the index** (`imedKinf`) is written with the empirical dual
   formula of Lemma `lem:dualfacts`(c), not with `dInf` of the empirical law: `+∞` if
   $\mu\ge1$ (Lemma `lem:dualfacts`(b)), and for $\mu<1$ the supremum over the rational
   $\lambda\in[0,1/(1-\mu)]$ of `ENNReal.ofReal (log (∏ (1 - λ (x - μ))) / N_a)`, the product over
   the rewards of the arm in the history. Reason: a learner is a sequence of measurable maps
   (Definition `def:run`; the tie rule is measurable, Definition `def:imed`), and the non-vacuity of
   every frozen statement about IMED needs an IMED learner in Lean, hence a measurable index; the
   rational supremum makes the index measurable by construction (as P000's `HY.pseudoKinf`). For
   rewards at most `1` the product is a nonnegative polynomial in $\lambda$, so the rational
   supremum is its maximum on $[0,1/(1-\mu)]$, and truncating the logarithm at `0` changes nothing
   since the value at $\lambda=0$ is $0$; Lemma `lem:dualfacts`(c), to be frozen in the primal form,
   is exactly the identity `imedKinf = dInf semiBoundedLaws (empirical law) μ` on such histories, so
   the frozen statements about IMED are those of the paper once it is proved. The paper's own
   measurability argument (Lemma `lem:dualfacts`(c), "its maximum over $[0,1/(1-\mu)]$ equals its
   supremum over the countable set of rational $\lambda$") is the same construction.
   It is the formula of P000's `HY.pseudoKinf` with the weight `w₀ = 0` and the cutoff `n`:
   `imedKinf_eq_pseudoKinf` proves `imedKinf n h a μ = HY.pseudoKinf 0 h n a μ` for $\mu<1$ and
   rewards of `a` at most `1` (the closed endpoint $\lambda(1-\mu)=1$ adds nothing to the strict
   range of `pseudoKinf`). It is kept as its own definition because `pseudoKinf` is read at batch
   ends, with a weight `w₀` and a cutoff, which the paper's IMED does not have; the lemma ties the
   two. On a history where the arm has a reward above `1` the value is junk (the primal
   $\mathcal K_{\inf}$ would be $+\infty$, since $\hat\nu_a\not\ll Q$ for every $Q\in\mathcal S$);
   such histories are null under every bandit with arms in $\mathcal S$, so `IsIMED` is unaffected
   on the runs the paper considers.
6. **The dual function and $\lambda^\star$.** $L(\lambda)=\mathbb E_P\log(1-\lambda(X-\mu))$ takes
   values in $[-\infty,\infty)$ (Lemma `lem:optimizer`(a)); `dualObjective` writes it in `EReal` as
   the lower integral of the positive part of the logarithm minus that of its negative part, the
   negative part being `∞` where $1-\lambda(x-\mu)\le0$ (the paper's $\log0=-\infty$). A Bochner
   integral would give the junk value `0` when the negative part is not integrable, and
   `Real.log 0 = 0`. `dualMaximiser P μ` is a maximiser of `dualObjective P μ` on
   $[0,1/(1-\mu)]$ chosen by `Classical.choose` (the paper's "fixed once and for all"), and `0` if
   none exists (never under the hypotheses $P\in\mathcal S$, $m(P)<\mu<1$ of Definition
   `def:rate`, by Lemma `lem:optimizer`(a)).
7. **The rate** `chernoffRate P μ u` is the real supremum over the subtype `Set.Icc (-1) 0` of
   `η * u - log ∫ (1 - λ⋆ (x - μ)) ^ η ∂P` (not `⨆ η ∈ Set.Icc …`, whose empty inner suprema would be
   `0` in `ℝ`). `Real.rpow` gives `0 ^ η = 0` for `η < 0` where the paper has `+∞`; this happens
   only on a `P`-null set at a maximiser (Lemma `lem:optimizer`(b)), where the integrand has
   expectation at most `1`, and the supremum is bounded above by Jensen's inequality and Lemma
   `lem:optimizer`(c); these are the paper's hypotheses whenever $\tilde\Lambda$ is used. The paper's
   $\mathcal K_i=\mathcal K_{\inf}(\nu_i,m^\star)$ and
   $\tilde\Lambda_i(\delta)=\tilde\Lambda(\nu_i,m^\star,\mathcal K_i-\delta/(1-m^\star))$ will be
   written inline (with `(dInf semiBoundedLaws (ν i) m⋆).toReal`, finite by `thm:main`).
8. **The deviation functional.** `devWeight μ s x` is $w_s(x;\mu)$ for a sequence `x : ℕ → ℝ`
   indexed from `0` (the paper's $x_1,\dots,x_s$ are `x 0, …, x (s-1)`), in `ℝ≥0∞`, with
   $\exp(+\infty)=+\infty$ and $0\cdot\infty=0$ through the indicator of $\bar x_s\le\mu$.
   `devFunctional P μ` is $\Gamma(P,\mu)$: the lower integral `∫⁻` of `⨆ s, devWeight μ (s + 1) x`
   against Mathlib's `Measure.infinitePi fun _ : ℕ ↦ P` (the law of an i.i.d. sequence). The lower
   integral is the integral because $w_s$ is Borel (Lemma `lem:dualfacts`(c)). On a run, the
   sequence $X_{j,\cdot}$ of Lemma `lem:sup`(b) is `fun m ↦ rewardByCount A R j (m + 1) ω`, whose law
   is that product measure (LML's `hasLaw_rewardByCount_infinitePi`).
9. **Pareto lower tails.** $P_{q,\varpi}$ is `paretoLowerLaw q ϖ`:
   `ofReal (1 - ϖ) • δ_1 + ofReal ϖ • (paretoMeasure 1 q).map (fun v ↦ -v)`, the law of `V` being
   Mathlib's `ProbabilityTheory.paretoMeasure 1 q` (density $q v^{-q-1}$ on $[1,\infty)$, that is
   $P(V\ge v)=v^{-q}$).
10. **Planned forms of the statements** (next pull request): `liminf`/`limsup` of
    $\mathbb E N_i(T)/\log T$ in eventual form (`∀ c < L, ∀ᶠ T in atTop, …` and
    `∀ c > L, ∀ᶠ T in atTop, …`, the roadmap's convention); the bounds of `thm:main` in `ℝ`, with
    `Γ` through `ENNReal.toReal` after its finiteness; the "on every run" statements (`lem:sup`,
    `lem:decomp`, `lem:termA`, `lem:termB`) almost surely under `trajMeasure`, or on LML's array
    model with `rewardByCount`.

## Back-translations

None yet: this pull request freezes no statement. Each frozen statement of the next pull requests
gets its back-translation here.

## Open problems

- None of the nodes seems false or ill-posed so far. The statements are frozen in the next
  pull requests.
