# AFC21: Instance-wise minimax-optimal algorithms for logistic bandits

| | |
|---|---|
| Work | M. Abeille, L. Faury, C. Calauzènes, *Instance-Wise Minimax-Optimal Algorithms for Logistic Bandits*, AISTATS 2021, PMLR 130:3691–3699 (see `bibliography.json`) |
| Identifiers | arXiv:2010.12642 (v2, 9 Mar 2021, read here) |
| Read | arXiv v2 PDF: page images of pp. 5–6 (§4: the detrimental arms $\mathcal X_-$, Theorem 1, Theorem 2, Proposition 2 with (2)–(3), Theorem 3; §5.1 opening); text layer of p. 1 (abstract) and of Appendices C.3, C.4 and D (the restatements of Proposition 2 and Theorems 3 and 2). Not read: §1–§3, the proofs |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

Logistic bandit, OFULog; $\kappa_\star=\kappa_\star(\theta_\star)=1/\dot\mu(x_\star(\theta_\star)^\top\theta_\star)$, $\kappa_{\mathcal X}$ the worst-case constant over the arm set; $\lesssim_T$ hides
logarithmic factors in $T$ (definitions in §2, not read).

- **Theorem 1 (General Regret Upper-Bound) (p. 5, page image), verbatim.** "The regret of OFULog satisfies:
  $\mathrm{Regret}_{\theta_\star}(T)\le R^{\mathrm{perm}}_{\theta_\star}(T)+R^{\mathrm{trans}}_{\theta_\star}(T)$, where with high-probability:
  $R^{\mathrm{perm}}_{\theta_\star}(T)\lesssim_Td\sqrt{\frac T{\kappa_\star}}$ and $R^{\mathrm{trans}}_{\theta_\star}(T)\lesssim_T\kappa_{\mathcal X}d^2\wedge\Bigl(d^2+\sum_{t=1}^T\mathbb 1(x_t\in\mathcal X_-)\Bigr)$."
- **Theorem 2 (Local Lower-Bound) (p. 5, page image), verbatim.** "Let $\mathcal X=\mathcal S_d(0,1)$. For any problem instance $\theta_\star$
  and for $T\ge d^2\kappa_\star(\theta_\star)$, there exists $\epsilon_T$ small enough such that:
  $\mathrm{MinimaxRegret}_{\theta_\star,T}(\epsilon_T)=\Omega\Bigl(d\sqrt{\frac T{\kappa_\star(\theta_\star)}}\Bigr)$." Here $\mathrm{MinimaxRegret}_{\theta_\star,T}(\epsilon)=\min_\pi\max_{\|\theta-\theta_\star\|\le\epsilon}\mathbb E[\mathrm{Regret}^\pi_\theta(T)]$.
  Appendix D adds $\frac56\kappa_\star(\theta_\star)\le\kappa_\star(\theta)\le\frac65\kappa_\star(\theta_\star)$ on the $\epsilon_T$-ball.
- **Proposition 2 (p. 6, page image), verbatim.** "The following holds w.h.p: $R^{\mathrm{trans}}_{\theta_\star}(T)\lesssim_Td^2+dK$ if $|\mathcal X_-|\le K$, (2)
  $R^{\mathrm{trans}}_{\theta_\star}(T)\lesssim_Td^3$ if $\mathcal X=\mathcal B_d(0,1)$. (3)"
- **Theorem 3 (Unit-Ball Regret Upper-Bound) (p. 6, page image), verbatim.** "If $\mathcal X=\mathcal B_d(0,1)$ the regret of OFULog
  satisfies: $\mathrm{Regret}_{\theta_\star}(T)\lesssim_Td\sqrt{\frac T{\kappa_{\mathcal X}}}+d^2$ w.h.p." Its proof (Appendix C.4, restated identically
  there): "merging Theorem 1 with Equation (3) in Proposition 2". As printed, the statement does not match
  that proof: Theorem 1 has $\kappa_\star$ under the root, and (3) has $d^3$, not $d^2$.
- **Abstract (p. 1).** "In most favorable cases this leads to a regret upper-bound scaling as $\tilde O(d\sqrt{T/\kappa})$, which
  dramatically improves over the $\tilde O(d\sqrt T+\kappa)$ state-of-the-art guarantees", and an "$\Omega(d\sqrt{T/\kappa})$
  problem-dependent lower-bound".

## Techniques

Self-concordance of the logistic function and a second-order Taylor expansion of the regret around the
optimistic pair (§5.1), the elliptical potential lemma; local lower bound over an $\epsilon_T$-ball (Appendix D, not
read beyond the statement).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K77 (checked 2026-12-03). K77 writes Theorem 3 as
$\tilde O(d\sqrt{T/\kappa_\star}+d^2\kappa)$; the printed Theorem 3 is $\lesssim_Td\sqrt{T/\kappa_{\mathcal X}}+d^2$ ($\kappa_{\mathcal X}$ under the root, no $\kappa$ on $d^2$). Its stated
proof (Theorem 1 with (3)) would give $d\sqrt{T/\kappa_\star}+d^3$ instead, so the printed display looks inconsistent with
its own proof. The rest of K77 (Theorem 1's split, Theorem 2 with $T\ge d^2\kappa_\star$) agrees with the source.
