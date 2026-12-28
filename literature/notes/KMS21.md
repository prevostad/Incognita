# KMS21: Parallelizing Thompson sampling

| | |
|---|---|
| Work | A. Karbasi, V. Mirrokni, M. Shadravan, *Parallelizing Thompson Sampling*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 10535–10548 |
| Identifiers | arXiv:2106.01420 (v1, 2 Jun 2021, the only version) |
| Read | NeurIPS PDF, text layer: §4 from Theorem 4.7, §5 in full (Algorithm 3, (2)–(4), Theorems 5.1–5.3). arXiv v1 PDF, text layer: Appendix B, Definitions B.1–B.5 and B.10–B.12, Lemma B.15 with its proof, B.3 (Lemma B.16, proof of Theorem 5.2), B.4 (proof of Theorem 5.3, Lemmas B.17–B.18). Not read: §1–§3, the rest of §4, §6–§7, Appendix A, the rest of Appendix B, Appendix C |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 (attribution audit of P015) |

Statements marked "verbatim" are transcribed from the text layer, formulas in LaTeX. The text layer of the arXiv PDF drops the
letter $\epsilon$: Lemmas B.16 and B.18 were compared with the page images (pp. 30 and 33) on 2026-12-27.

## Results

Setting (summary): $N$ arms, horizon $T$ known. The learner chooses the batches: a batch ends when the count of some arm reaches the
next power of 2 (Algorithm 3). $B(t)$ is the last time before $t$ when a batch was observed.

- **Theorem 5.1, verbatim.** "If the reward of each arm is 1-subgussian then the regret of B-MOTS is bounded by
  $R(T)=O(\sqrt{NT}+\sum_{a:\Delta_a>0}\Delta_a)$. Moreover, the number of batches is bounded by $O(N\log T)$."
- **Theorem 5.2, verbatim.** "Assume that the reward of each arm $a\in[N]$ is 1-subgaussian with mean $\mu_a$. For any fixed
  $\rho\in(1/2,1)$, the regret of B-MOTS can be bounded as $R(T)=O\bigl(\log(T)\sum_{a:\Delta_a>0}\frac1{\rho\Delta_a}\bigr)$."
- **Theorem 5.3, verbatim.** "Assume that the reward of each arm $a$ is sampled from a Gaussian distribution $\mathcal N(\mu_a,1)$
  and $\alpha>2$. Then, the regret of B-MOTS-J can be bounded as follows:
  $$R(T)=O\Bigl(\sqrt{KT}+\sum_{a=2}^k\Delta_a\Bigr),\qquad\lim_{T\to\infty}\frac{R(T)}{\log(T)}=\sum_{a:\Delta_a>0}\frac2{\Delta_a}.$$"
  The text before it says that B-MOTS-J "achieves both minimax and asymptotic optimality when the reward distribution is Gaussian".
- **Lemma B.18 (arXiv, Appendix B.4, p. 33), verbatim.** "for any $\epsilon_T>0$, $\epsilon>0$ that satisfies $\epsilon+\epsilon_T<\Delta_a$, we have
  $$\mathbb E\Bigl[\sum_{s=1}^{T-1}\mathbb I\{G'_{ih(s)}>1/T\}\Bigr]\le1+\frac4{\epsilon_T^2}+\frac{4\log T}{(\Delta_a-\epsilon-\epsilon_T)^2}.$$"
  The index $i$ is the source's; the arm is $a$ in the rest of the lemma. Lemma B.16 (p. 30) is the same with $G'_{ah(s)}$ and with
  $\rho(\Delta_a-\epsilon-\epsilon_T)^2$ in the last denominator. Here $h(s)$ is "the largest power of 2 that is
  less than or equal to" $s$ (Definition B.3).

## Reader's remark on the constant of Theorem 5.3 (not in the source)

The printed proof does not give the constant $2/\Delta_a$.
- Appendix B.3 ends by "combining the above equations": the bound on $\mathbb E[k_a(t)]$ is a sum of terms of order $(\log\log T)^2$ and of the
  bound of Lemma B.16, whose main term is $4\log T/(\rho\Delta_a^2)$. This gives a limit of at most $4/(\rho\Delta_a)$ for
  $\Delta_a\mathbb E[k_a]/\log T$. The display states $2/(\rho\Delta_a)$.
- The factor 2 is lost in the proof of Lemma B.16, which uses $h(s)\ge s/2$ to replace the posterior after $h(s)$ pulls by one after $s/2$ pulls.
- Appendix B.4 says that the proof of the limit in Theorem 5.3 "is similar", with Lemma B.18, where the same factor appears.

So the statement is published, and its printed proof gives it up to a factor 2. Whether the statement is true is not decided here: the best arm
also closes batches, so the statistics of a sub-optimal arm are refreshed more often than the proof uses.

## Techniques

Batches closed when a count doubles; clipped posterior samples of MOTS (Jin et al., 2020); a Rayleigh-type sampling law for Gaussian
rewards, also from that work; decomposition of the counts after Lattimore–Szepesvári.

## Where Incognita uses it

- `catalogue/attribution/P015.md`: a published claim on the question of [JXXG21, Section 6.2] for batches chosen by the learner.
- `papers/P000-hy-unknown-imposed-grid/refs.bib` has the key.

`papers/P015-optimality-vs-gap-uniformity/paper.tex` (version 3, 2026-12-28): Theorem 5.3 as a claim, with the factor 2 of Lemma B.18.
