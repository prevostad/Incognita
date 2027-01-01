# Candidate directions of TransferBandits

The open questions of accepted papers that the scope referee rated as candidates (interest,
novelty, fit), added by the loop when the paper is merged (`scripts/certify.py add-candidates`).
A writer may take an entry `C<n>` like a direction `D<n>` of [ROADMAP.md](ROADMAP.md): its paper
lists it in `directions` (META.toml). **Append-only**: entries are never edited, renumbered or
deleted; `garden` (or the owner) may add a line `Dropped (<date>, <role>, <model>): <reason>`
under an entry. The status is computed (AGENTS.md, section 4): candidate, taken (an open pull
request serves it), done by P<nnn> (a paper on `main` serves it), covered (a rejected paper served
it), dropped.

## C1 (2026-11-15, from P002v1 oq:nonparametric)
- Title: The nonparametric model
- Statement: In the model where the target and source laws are any laws on $[0,1]$, with $d=W_1$ or $d=\TV$, deterministic sizes $N'_a(T)/\log T\to c_a$ and the consistency class of Definition~\ref{def:class} on that model: is there a learner with $\lim_T\E N_a(T)/\log T=D^{[0,1]}_a(c_a)$, the constant of Definition~\ref{def:constant} with the infimum over pairs of laws on $[0,1]$ (the lower bound of \cite[Theorem~3]{PMM25})? The method of types fails: for a continuous law, $\KL(\hat\nu_{1,s},q)=\infty$ for every $q$ close to $\nu_1$, and a dual (Honda--Takemura type) statistic has a functional multiplier ($B$ in Lemma~\ref{lem:weak-duality}), bounded for $\TV$ and Lipschitz for $W_1$, whose union bounds cost $e^{O(s)}$. Extends D8.
- Source: papers/P002-transfer-drift-between-laws, version 1, label oq:nonparametric
- Rating: interest high; novelty open (queries "asymptotically optimal bandit bounded rewards prior samples ... Wasserstein constraint ..." and "transfer learning multi-armed bandit ... Wasserstein ..." found none); fit D8 (referee-scope, pull request #24, head ebbe0ac57ba5)

## C2 (2026-11-15, from P002v1 oq:misspecification)
- Title: Misspecification
- Statement: For $(\nu,\nu')\in\Simp^K\times\Simp^K$ with $d(\nu_1,\nu'_1)\ge L_1$ (arm 1 the unique optimal arm): describe the regret of \Alg{} as in K5. Is the threshold quantity $\mu'_1+\omega_d(\nu'_1)=\max\{m(q):d(q,\nu'_1)\le L_1\}$, which replaces $\mu'_1+L_1$ of K5, so that the regret stays logarithmic iff $\mu_a<\mu'_1+\omega_d(\nu'_1)$ for every suboptimal $a$? Extends D8(c) and K5.
- Source: papers/P002-transfer-drift-between-laws, version 1, label oq:misspecification
- Rating: interest medium; novelty open (queries "KL-UCB-Transfer misspecified source total variation ..." and "bandit offline data distribution shift total variation ..." found only mean-shift works; K5 is the mean case); fit D8 (c) (referee-scope, pull request #24, head ebbe0ac57ba5)

## C3 (2026-11-15, from P002v1 oq:random)
- Title: Random source sizes
- Statement: On $\Simp$, let the source sizes be chosen by a source strategy as in the roadmap (the first $N'_k$ values of an i.i.d.\ stack of $\nu'_k$, $N'_k$ a stopping time of the source data, with $\limsup_T\E N'_a(T)/\log T<\infty$). Does \Alg{} satisfy $\limsup_T\E N_a(T)/\log T\le\limsup_T\E\big[D_a(N'_a(T)/\log T)\big]$, the analogue of K3(i) (for the mean gap, $D^{\dmean}_a(N'_a/\log T)\log T=(\log T-N'_a\Kop)_+/\Ko$)? The term of the optimal arm survives (the proof of Lemma~\ref{lem:source} gives a bound summable over the sizes), but Lemma~\ref{lem:sub-constant} splits on the source sample of $a$ with a deterministic size. Extends D1 and D8.
- Source: papers/P002-transfer-drift-between-laws, version 1, label oq:random
- Rating: interest medium; novelty open (query "bandit historical data random number of samples ... N' K_inf ..." and round-1 query found only PMRM26, mean drift); fit D1, D8 (referee-scope, pull request #24, head ebbe0ac57ba5)

## C4 (2026-11-16, from P003v1 oq:deterministic)
- Title: Deterministic sizes against size rules
- Statement: For $L\in(0,1)^K$, let $\mathcal C^{\rm det}_L$ be the class of Definition~\ref{def:consistency} with the source strategies restricted to deterministic sizes ($\Np^{(T)}\equiv n(T)$ for sequences $n(T)\in\N^K$), and $\mathcal C^{\rm game}_L$ the class with the strategies restricted to prior bandit games (Definition~\ref{def:prior-game}) over $T'(T)$ rounds. Then $\ClL\subset\mathcal C^{\rm game}_L\subset\mathcal C^{\rm det}_L$. Is either inclusion strict: is there a transfer learner, consistent for every deterministic sequence of sizes, that fails against an adaptive strategy, for instance one that keeps sampling the source of the optimal arm until its empirical mean looks low? Theorem~\ref{thm:main} cannot separate the classes, since it sees the strategy only through $\E \Np_k$; a separation needs a learner whose use of the source is valid for fixed sizes only (confidence bounds that are not uniform in the sample size), and must keep consistency on the closed set $\PcL$, including $\mean'_1+L_1=\mean_1$. The answer says whether the class of a lower bound depends on how the source was collected.
- Extends: D1
- Source: papers/P003-transfer-setting, version 1, label oq:deterministic
- Rating: interest medium; novelty open. The queries of rounds 1–3 ("bandit with historical data consistency fails when historical samples collected adaptively …", "offline-to-online bandit adaptively collected offline data logging policy unknown …") and this round's "transfer bandit lower bound source samples collected adaptively …" (2026-11-16) found no separation of the classes; fit D1 (referee-scope, pull request #29, head b3394d876118)

## C5 (2026-12-07, from P002v3 oq:second-order)
- Title: Second order
- Statement: On $\Simp$ with $d=\TV$: a non-asymptotic bound $\E \Nc_a(T)\le \Dc_a(N'_a(T)/\log T)\log T+O((\log T)^{\beta})$ with $\beta<1$ and explicit constants, for every $T\ge3$, uniformly in $N'_a$. The natural target is $\beta=4/5$, the order of the second-order term of KL-UCB-Transfer for the mean drift, $O((\log T)^{4/5}(\log\log T)^{1/5})$ \citep[Theorem~3]{PMRM26}. Lemma~\ref{lem:sub-constant} is a semicontinuity argument without a rate.
- Extends: D8, D7
- Source: papers/P002-transfer-drift-between-laws, version 3, label oq:second-order
- Rating: interest medium; novelty open (unchanged since v1); fit D8, D7 (referee-scope, pull request #219, head 3072312deb84)

## C6 (2026-12-10, from P010v1 oq:natural)
- Title: Natural learners
- Statement: Call a transfer learner \emph{natural} if it uses the source of each arm $k$ only through the size $\Np_k$ and the empirical law $\hat\nu'_k$ of the $\Np_k$ source values, and if its index of arm $k$ is nondecreasing in $\hat\nu'_k$ for the stochastic order. Examples: MIN-UCB \citep[Section~4, Algorithm~1]{CL24} on rewards in $[0,1]$, with bias bound $V=L$ and confidence parameters $\delta_t=1/(2Kt^2)$; UCB1 capped by $\hat\mu'_k+L_k+\sqrt{\log t/\Np_k}$, with $\hat\mu'_k$ the source empirical mean; KL-UCB-Transfer, whose logarithmic bound holds against every prior strategy when the drift inequalities are strict \citep[Theorem~3]{PMRM26}. \begin{enumerate}[label=(\roman*)] \item For $K\ge2$ and $L\in(0,1)^K$: is MIN-UCB, so parametrised, in $\Cl$? Its bound \citep[Corollary~1]{CL24} is proved for offline sizes fixed in advance. \item Is every natural learner of $\Cdet$ in $\Cl$, that is, consistent against every size rule? If not, is it at least in $\Cgame$? \end{enumerate} A heuristic for (i): a suboptimal arm profits from the source only when the cap of the optimal arm falls below its mean by a margin $\gamma>0$ proportional to the gap. Take a cap with a fixed-size radius $r_n(t)$ such that $e^{-2nr_n(t)^2}\le t^{-2}$. At size $n$ this event has probability at most $e^{-2n(\gamma+r_n(t))^2}$, and \begin{equation*} \sum_{n\ge1}e^{-2n(\gamma+r_n(t))^2}\le\sum_{n\ge1}e^{-2n\gamma^2}\,e^{-2nr_n(t)^2} \le\frac{t^{-2}}{2\gamma^2} . \end{equation*} So a union over all the sizes a size rule may choose costs only a constant factor. The block construction of Theorem~\ref{thm:main} has no analogue for an index that is monotone in the empirical law, and (ii) asks whether every natural learner of $\Cdet$ has such a margin.
- Extends: C4
- Source: papers/P010-deterministic-vs-adaptive-sources, version 1, label oq:natural
- Rating: interest medium; novelty open (queries above and earlier rounds). (i) is probably "yes" by the paper's own heuristic made rigorous (union over sizes, or Combes–Proutière 2014 Lemma 4.3); fit C4, D1 (referee-scope, pull request #283, head 44fc3e0be3b1)

## C7 (2026-12-21, from P013v1 oq:random-lower)
- Title: Matching lower bound under fluctuating random source sizes
- Statement: Let $d\in\{\TV,\KSd,\Wone,\dmean\}$, $K\ge2$ and $L\in(0,1)^K$, and let the source sizes $\Np(T)$ be chosen by an adaptive prior strategy with $\E\Np_k(T)<\infty$ for every $k$. Theorems~\ref{thm:refined} and~\ref{thm:fast} give learners with \begin{equation*} \limsup_{T\to\infty}\left(\frac{\E\Nc_a(T)}{\log T}-\E\Big[\Dc_a\Big(\frac{\Np_a(T)}{\log T}\Big)\Big]\right)\le0 . \end{equation*} When $\Np_a(T)/\log T$ fluctuates on the scale $\log T$, Jensen's inequality leaves a gap between this expected constant and the lower bound $\Dc_a(\E\Np_a(T)/\log T)$ given by the expected divergence decomposition. Does every consistent learner on $\Thet$ (with respect to all prior strategies) satisfy \begin{equation*} \liminf_{T\to\infty}\frac{\E\Nc_a(T)}{\log T}\ge\liminf_{T\to\infty}\E\Big[\Dc_a\Big(\frac{\Np_a(T)}{\log T}\Big)\Big], \end{equation*} or can a learner beat $\E[\Dc_a(\Np_a(T)/\log T)]$ under fluctuating source sizes? This extends the random-size tightness problem from the mean drift to distributional drifts and tests whether $\E[\Dc_a(\Np_a/\log T)]$ is the universal transfer constant for adaptive sources.
- Extends: D1, D8
- Source: papers/P013-transfer-on-unit-interval, version 1, label oq:random-lower
- Rating: interest high; novelty open; fit D1, D8 (referee-scope, pull request #418, head b72bcc64118a)

## C8 (2026-12-21, from P013v1 oq:second)
- Title: A second-order term and bypassing the TV grid barrier
- Statement: For $d\in\{\TV,\Wone\}$, $K\ge2$ and $L\in(0,1)^K$: is there a learner, not depending on the instance, and, for every $(\nu,\nu')\in\Thet$ and every arm $a$ with $\mk_a<\mus$, a constant $C$ and $\beta<1$ such that \begin{equation*} \E\Nc_a(T)\le\Dc_a\Big(\frac{\Np_a(T)}{\log T}\Big)\log T+C(\log T)^{\beta} \end{equation*} for every $T\ge3$ and every sequence of deterministic sizes? Theorems~\ref{thm:refined} and~\ref{thm:fast} give no remainder because the suboptimal-arm step uses lower semicontinuity on $[0,1]$ (Lemma~\ref{lem:sub-sched}). For $d=\TV$, Proposition~\ref{prop:grid-barrier} shows that rounded transfer cannot use grids of order $\log T$ as in \citet[Theorem~3]{BMNTV23} without source data, so any learner achieving an $O((\log T)^\beta)$ remainder under total variation must either analyse grids at $M_t=o(\log t)$ quantitatively or use a non-rounding index (such as a smoothed or dual empirical-likelihood statistic directly on $[0,1]$).
- Extends: C1, D8
- Source: papers/P013-transfer-on-unit-interval, version 1, label oq:second
- Rating: interest medium; novelty open; fit C1, D8 (referee-scope, pull request #418, head b72bcc64118a)

## C9 (2026-12-21, from P013v1 oq:empirical)
- Title: The empirical index with the Wasserstein distance
- Statement: For $d=\Wone$, $K\ge2$, $L\in(0,1)^K$ and deterministic sizes: is \texttt{Empirical-Transfer} (Definition~\ref{def:naive}) in $\Cons(\Np)$ for every sequence $\Np$, and does it satisfy $\limsup_T\E\Nc_a(T)/\log T\le\Dc_a(c_a)$ on $\Thet$ when $\Np_a(T)/\log T\to c_a$? The obstruction of Propositions~\ref{prop:naive} and~\ref{prop:grid-barrier} is specific to total variation: $\Wone$ between two empirical laws is small when the laws are close. The analysis needs a deviation bound for the source term $\inf\{\Np_a\KL(\hnu'_a,q'):\Wone(q',\nu'_a)\le\eta\}$ that holds for laws with a density, where the method of types does not apply.
- Extends: C1, D8
- Source: papers/P013-transfer-on-unit-interval, version 1, label oq:empirical
- Rating: interest medium; novelty open; fit C1, D8 (referee-scope, pull request #418, head b72bcc64118a)

## C10 (2026-12-25, from P016v1 oq:general)
- Title: Prior information in other sequential problems
- Statement: Consider a $K$-armed bandit whose arms have the laws $\nu_{\theta,k}$, for an unknown $\theta$ in a known compact set, with divergences $\KL(\nu_{\theta,k},\nu_{\vartheta,k})$ finite and continuous in $(\theta,\vartheta)$. The prior data $Z$ have a law $P_\theta$, and $\lambda_\vartheta:=\log\frac{dP_\theta}{dP_\vartheta}(Z)$. Let the true $\theta$ have one optimal arm, and let $\mathcal A_\theta$ be the set of $\vartheta$ that give the same law to this arm but make another arm better. Let $v_T(Z)$ be the least value of $\sum_k(\mus-\mk_k)x_k$ over the $x\in[0,\infty)^K$ such that \begin{equation*} \sum_{k=1}^Kx_k\,\KL(\nu_{\theta,k},\nu_{\vartheta,k})\ge(\log T-\lambda_\vartheta)_+\qquad\text{for every }\vartheta\in\mathcal A_\theta . \end{equation*} Is the pseudo-regret of every consistent learner at least $v_T(Z)-\varepsilon\log T$ with probability tending to one, for every $\varepsilon>0$? Does one learner reach at most $v_T(Z)+\varepsilon\log T$, in the same sense, for every $\theta$? The method stops there because the optimal $x$ is a joint solution for all $\vartheta$, to be tracked for a random right-hand side.
- Extends: D1, D6
- Source: papers/P016-value-of-source-data, version 1, label oq:general
- Rating: interest high; novelty open: four queries over two rounds, only online results found; fit yes: bandits with prior data, a parametric structured model; extends D1, D6 (referee-scope, pull request #551, head 59b37fecddcb)

## C11 (2026-12-25, from P016v1 oq:rate)
- Title: The exact price of a rate
- Statement: Let $d=\dmean$ and $\Np_a(T)=T^{o(1)}$. Is the exponent $1-c^2/2$ of Proposition~\ref{prop:price}(i) attained, for every $c\in(0,\sqrt2)$ at once, by a learner that is first-order optimal on $\Thet$ and pulls a critical arm a bounded number of times when $\Np_a(T)\ge g(T)\log T$? The method stops there because Lemma~\ref{lem:cap-opt} asks that the source samples be typical with probability $1-O(t^{-3})$, whereas a test at the scale of these gaps errs with probability about $t^{-c^2/2}$.
- Extends: D2, D7
- Source: papers/P016-value-of-source-data, version 1, label oq:rate
- Rating: interest medium; novelty open: no such exponent found, two more queries this round; fit yes: the boundary case with a known drift bound; extends D2, D7 (referee-scope, pull request #551, head 59b37fecddcb)

## C12 (2026-12-25, from P016v1 oq:second)
- Title: Fluctuations of the pulls
- Statement: Let $d=\dmean$, let $\Np(T)$ be size rules, $(\nu,\nu')\in\Thet$ and $a$ a suboptimal arm that is not \critical{}. Consistency alone allows arbitrarily slow rates, so we fix a constant $C>0$ and the class of the learners with \begin{equation*} \E[\Nc_k(T)]\le\frac{C\log T}{(\mus-\mk_k)^2}\qquad\text{for every instance of }\Thet,\text{ every suboptimal }k\text{ and every }T\ge2 . \end{equation*} For $C$ large enough it contains UCB1 \citep[Theorem~1]{ACF02}. For $x>0$, what is the supremum over this class of \begin{equation*} \limsup_{T\to\infty}\PP\Big(\Nc_a(T)\le\Dc_a\Big(\frac{\Np_a(T)}{\log T}\Big)\log T-x\sqrt{\log T}\Big), \end{equation*} and how does it depend on the size rule? Is it attained by a learner that satisfies the conclusion of Corollary~\ref{cor:exact}? The method stops there because our alternatives are fixed before $T\to\infty$, whereas this scale needs alternatives whose gaps are at most of order $1/\sqrt{\log T}$. The fluctuations in the law of large numbers of Proposition~\ref{prop:exchange} are of order $\sqrt{\log T}$ too, and a size rule may correlate them with $\Np_a(T)$.
- Extends: D1, D7
- Source: papers/P016-value-of-source-data, version 1, label oq:second
- Rating: interest medium; novelty open: arXiv 2210.05660 has a central limit theorem without source data; two more queries found no bound over a class of learners; fit yes: random source sizes at second order; extends D1, D7 (referee-scope, pull request #551, head 59b37fecddcb)

## C13 (2026-12-28, from P018v1 oq:horizon)
- Title: When is the horizon worth nothing?
- Statement: For a bandit model $\Th$, let $\beta(\Th)$ be the infimum of the $\beta$ for which Theorem~\ref{thm:price}(i) holds with $\beta$ in place of $\Ga_{K-1}$. There is no conflict between horizons if, for every fixed source data, some optimal numbers of pulls are nondecreasing in $T$, as when $K=2$ or when the arms have no common parameter. Is this condition necessary for $\beta(\Th)=1$? Our lower bounds do not decide it, because they compare finitely many horizons in particular models. The question makes sense beyond bandits: the upper bound $e$ only uses that, for each log-horizon, the sufficient allocations form a convex set, which shrinks when the horizon grows. This should hold in many sequential problems where evidence is bought and the horizon is not announced, for example in a finite class of episodic Markov decision processes with prior data.
- Extends: D1, D6
- Source: papers/P018-structured-prior-data, version 1, label oq:horizon
- Rating: interest high; novelty open (round 1, queries 20 to 22; round 2, query 11; round 3, query 6; round 4, query 4; query 3 above); fit yes: prior data with an unknown horizon; extends D1, D6 (referee-scope, pull request #618, head e65d2b2ccc59)

## C14 (2026-12-28, from P018v1 oq:arms)
- Title: The price for four arms
- Statement: What is $\Ga_3$? It is at least $\frac32$. Is the supremum in Definition~\ref{def:goods} attained by finitely many points, and what is the order of $e-\Ga_d$? The method of Lemma~\ref{lem:goods} stops at $d=2$, because in dimension two the sufficient purchases of a given cost form an interval and only pairs of horizons conflict. A pair never costs more than $\frac43$, in any dimension, so in dimension three some conflicts involve three horizons at once.
- Extends: D1, D6
- Source: papers/P018-structured-prior-data, version 1, label oq:arms
- Rating: interest medium; novelty open (round 1, queries 26 to 31; round 3, query 4; round 4, query 5; query 4 above); fit yes: it is the exact price for four arms with prior data; extends D1, D6 (referee-scope, pull request #618, head e65d2b2ccc59)

## C15 (2026-12-28, from P018v1 oq:frontier)
- Title: One learner at all parameters
- Statement: Let the sizes be deterministic with $\cT\to c\in[0,\infty)^{\Jc}$. Is there a consistent learner with $\limsup_T\E_\theta[\Reg_T]/\log T\le\Vs_\theta(c)$ for every $\theta\in\Tho$? Can it have, at the same time, the smaller limit $\V_\theta(c)$ at $\pi$-almost every $\theta$, for a given finite measure $\pi$? By Theorem~\ref{thm:generic} no learner is below $\Vs_\theta(c)$ outside a meagre set. Theorem~\ref{thm:almost} gives the second property alone, and Theorem~\ref{thm:main} the larger bound $\Vb_\theta(c)$ at every $\theta$. Without structure or prior data, \citet[Corollary~9.1]{Ram26} characterises the classes where one policy attains the lower bound at every instance, but does not treat the envelope. The methods stop there because the right speed for $\gT\to0$ depends on $\theta$, and the data do not reveal it.
- Extends: D1
- Source: papers/P018-structured-prior-data, version 1, label oq:frontier
- Rating: interest medium; novelty open (round 1, queries 6, 7, 9; round 2, queries 4, 8, 12; round 3, query 3; round 4, query 7; query 5 above). Ramdas 2026, Corollary 9.1, treats product classes without prior data and not the envelope; fit yes: stated with source sizes; extends D1 (referee-scope, pull request #618, head e65d2b2ccc59)

## C16 (2026-12-28, from P018v1 oq:nonparam)
- Title: Classes without continuity
- Statement: Let the laws be arbitrary on $[0,1]$, with a structure defined by the means only, such as the common shift of Section~\ref{sec:shift} with $\nu'_k$ of mean $\mk_k+b$. The divergences are then neither finite nor continuous. Is the exact regret still given by the programme, with $\kap k$ and $\kaps j$ replaced by the least divergences under constraints on the means? The method stops there because Lemma~\ref{lem:quant} needs a uniform approximation on finite partitions, which no fixed partition gives.
- Extends: D1, D7
- Source: papers/P018-structured-prior-data, version 1, label oq:nonparam
- Rating: interest high; novelty open (round 1, queries 34, 35; round 3, query 7; round 4, query 6; query 6 above); fit yes: arbitrary laws on [0,1] with a structure on the means, the setting of the roadmap; extends D1, D7 (referee-scope, pull request #618, head e65d2b2ccc59)

## C17 (2026-12-28, from P018v1 oq:second)
- Title: Second order
- Statement: For a finite $\Th$ and deterministic sizes with $\cT\to c$, what is the order of the least possible excess $\E_\theta[\Reg_T]-\V_\theta(c)\log T$, among the learners whose regret is at most $C\log T$ at every parameter, for a given constant $C$? Is it $\sqrt{\log T}$, the scale of the fluctuations of the evidence? The method gives only $o(\log T)$, as $\nz$ and $\xiT$ are not tuned.
- Extends: D7
- Source: papers/P018-structured-prior-data, version 1, label oq:second
- Rating: interest medium; novelty open (round 1, queries 8, 36, 37; round 3, query 8; round 4, query 8; query 7 above); fit yes: second order with prior data; extends D7 (referee-scope, pull request #618, head e65d2b2ccc59)

## C18 (2027-01-01, from P021v1 oq:bandit-profile)
- Title: An adaptive source and any profile
- Statement: In the setting of Theorem~\ref{thm:bandit-source}, what is the regret exponent of \AlgR{} for an arbitrary profile $\bet_1$? It is at least $\Ga_+$. It can be larger if the source samples of arm $1$ are atypically low, which makes the profile act at a larger drift. This costs a factor $T^{-c\KL(P',\nu'_1)}$ for $c\log T$ samples that look like $P'$. The source algorithm decides $c$, and it may stop sampling arm $1$ because its samples are low. So the pair $(c,P')$ is constrained by this algorithm. For KL-UCB, is the constraint $c\,\Kinf(P',\mkp_j)\ge1$, and is the exponent the supremum of the bracket in~\eqref{eq:Gammau} over such pairs and $u\in[0,1]$?
- Extends: D3
- Source: papers/P021-price-of-unknown-drift, version 1, label oq:bandit-profile
- Rating: interest medium; novelty open; fit yes: transfer bandits with source collected by a consistent bandit algorithm under an unknown drift profile; extends D3 (referee-scope, pull request #761, head a8bf31ed5f2a)
