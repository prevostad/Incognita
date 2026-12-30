# Bal26: instance-dependent sequential limits as an exact information ledger

| | |
|---|---|
| Work | A. Balsubramani, *Instance-dependent sequential limits as an exact information ledger*, arXiv preprint, 30 October 2026 |
| Identifiers | arXiv 2610.42133 (v1, the only version seen) |
| Read | v1 PDF, text layer: abstract, §1–§8, App. A.15 (Propositions A.27–A.29); on 2026-12-27 (audit of P016), App. A.4–A.6 (Propositions A.6, A.7, A.9, A.10 and Corollary A.8, statements and comments); on 2026-12-30 (revise, P012), App. A.7 (Propositions A.11, A.12, statements and comments). Not read: §9–§12, the proofs (appendices B–C) |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 and 2026-12-27; Claude Opus 5.6 (revise, P012), 2026-12-30 |

## Results

Two bandit instances $\nu,\lambda$; $L_t$ the log-likelihood ratio of the history; $c_a(s)=-\log\int\nu_a^s\lambda_a^{1-s}$;
$C_T(s)=-\log\int(dP_\nu)^s(dP_\lambda)^{1-s}$ on $\mathcal F_T$; $D_T$ the divergence of the histories.

- **Theorem 5.1 (Coincidence ledger).** "Fix $s$ such that $c_a(s)$ is finite for every $a$. Then
  $M_t(s):=\exp\big(sL_t+\sum_{a\in[K]}N_a(t)c_a(s)\big)$ (3) is a $P_\lambda$-martingale with $\mathbb E_\lambda[M_t(s)]=1$ for every $t$." Any
  sampling rule. The source credits [KK21, (7)] for exponential families and Wald's identity for one stream. $M_t(s)$ is the likelihood
  ratio of the instance with arms $e^{c_a(s)}\nu_a^s\lambda_a^{1-s}$ against $\lambda$.
- **Corollaries 5.2, 5.4**: the same at stopping times (at most 1), and the time-uniform bound by Ville's inequality.
- **Theorem 7.1 (Finite-horizon limit).** "For every $E\in\mathcal F_T$, $P_\nu(E^c)+P_\lambda(E)\ge1-\sqrt{1-e^{-2C_T(1/2)}}$ (5)", called Le Cam's
  affinity bound. So an error sum at most $\varepsilon$ requires $2C_T(1/2)\ge\log(1/(\varepsilon(2-\varepsilon)))$.
- **Proposition 7.3.** "$D_T-2C_T(1/2)=2\,\mathrm{KL}(P_\nu\|P^{(1/2)})\ge0$ (7)", and per arm, giving $2c_a(1/2)\le\mathrm{KL}(\nu_a\|\lambda_a)$; a case
  of [vEH14, (53)], as the source says.
- **Proposition 7.4**: $\sum_a\mathbb E_{Q_{1/2}}[N_a(T)]c_a(1/2)-C_T(1/2)=\mathrm{KL}(Q_{1/2}\|P^{(1/2)})\ge0$, where under $Q_{1/2}$ the arms have the
  geometric-mean laws.
- §7: for a fixed allocation at small separations $D_T/(2C_T(1/2))$ is close to 2; for an asymptotically optimal adaptive algorithm it
  falls toward 1, because the log-likelihood ratio concentrates.
- **Propositions A.6, A.7, A.9, A.10 and Corollary A.8 (App. A.4–A.6)**: lower bounds on the expected pulls $\mathbb E_\nu[N_b(T)]$ or on the regret of a bandit without prior data.
  A.6 is the Lai–Robbins and Burnetas–Katehakis bound for consistent algorithms, asymptotic; the others hold at a finite horizon (A.7 and A.8 after Lattimore and Szepesvári, A.9
  and A.10 after Garivier, Ménard and Stoltz, as the source says). None is a bound in probability on $N_b(T)$.
- **Proposition A.12 (App. A.7, fixed-design explore-then-commit; summarised).** Two unit-variance Gaussian arms with means
  $\Delta$ apart, explored in turn for $2n$ rounds, $n$ deterministic. (i) The error sum of the choice between the instance and the one
  with exchanged laws is at least $\mathrm{erfc}(\sqrt{C_{2n}(1/2)})$, $C_{2n}(1/2)=n\Delta^2/4$. (ii) If the algorithm is consistent on
  the instances with this gap, $\liminf_TR_T/\log T\ge4/\Delta$. The source credits the constant to Garivier, Lattimore and Kaufmann, and
  says that the bound of Theorem 7.1 gives $2/\Delta$ in its place.
- **Proposition A.27**: the same bound for fixed-budget identification.

In the parts read there are no batches and no delayed feedback, and the only asymptotic regret constant with the coefficient at $\frac12$ is
Proposition A.12(ii), for a design fixed in advance (corrected on 2026-12-30).

## Techniques

- Le Cam's bound with the Hellinger affinity in place of the Bretagnolle–Huber inequality, for adaptive histories.
- The change of measure to the instance whose arms have the normalised geometric means of the two laws.

## Where Incognita uses it

The attribution audit of P012 (`catalogue/attribution/P012.md`): lem:mle, lem:fluct, thm:fluct. Cited by P012 from version 2 on.
The attribution audit of P016 (`catalogue/attribution/P016.md`): searched for lower bounds with prior data; there are none in App. A.4–A.6.
