# BSS10: Information Relaxations and Duality in Stochastic Dynamic Programs

| | |
|---|---|
| Work | D. B. Brown, J. E. Smith, P. Sun, *Information Relaxations and Duality in Stochastic Dynamic Programs*, Operations Research 58(4, part 1), 785–801, 2010 |
| Identifiers | DOI 10.1287/opre.1090.0796 |
| Read | the "Articles in Advance" PDF (9 April 2010, own pagination 1–17), text layer with several symbols lost: abstract, §1 (part), §2.1, §2.2 (Lemma 2.1 and its proof, (5)–(6)), opening of Proposition 2.3. The examples and the other proofs not read |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

A decision maker maximizes $\mathbb E[r(\alpha)]$ over the policies adapted to the natural filtration $\mathbb F$. Blackboard letters for the
filtrations are restored by the reader (lost in the extraction).

- **Relaxation (§2.2).** A filtration $\mathbb G$ is a relaxation of $\mathbb F$ if $\mathcal F_t\subseteq\mathcal G_t$ for every $t$; the perfect
  information relaxation reveals everything at time $0$. A penalty $z$ is dual feasible if $\mathbb E[z(\alpha_F)]\le0$ for every policy adapted
  to $\mathbb F$.
- **Lemma 2.1 (weak duality).** If $\alpha_F$ is adapted to $\mathbb F$, $z$ is dual feasible and $\mathbb G$ is a relaxation of $\mathbb F$, then
  $\mathbb E[r(\alpha_F)]\le\sup_{\alpha_G}\mathbb E[r(\alpha_G)-z(\alpha_G)]$, the supremum over the policies adapted to $\mathbb G$. With $z=0$
  this is the bound by the value of the relaxed problem.
- **Proposition 2.3 (opening read).** For $\mathbb F\subseteq\mathbb G^1\subseteq\mathbb G^2$ and penalties built from the same generating functions, the
  smaller relaxation gives the better bound.

Partial ("imperfect") relaxations are part of the method: in the option-pricing example the volatilities and the interest rates are
known in advance, but not the stock price (§1).

## Techniques

Relax the non-anticipativity constraint, possibly partially, and penalize the use of the extra information; weak and strong duality,
complementary slackness.

## Where Incognita uses it

`catalogue/attribution/P001.md`: the general principle of `prop:K2-relax`. The paper P001 does not cite it (version 7).
