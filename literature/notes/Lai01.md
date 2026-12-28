# Lai01: Sequential analysis: some classical problems and new challenges

| | |
|---|---|
| Work | Tze Leung Lai, *Sequential analysis: some classical problems and new challenges*, Statistica Sinica 11(2), 303–408, 2001 (Lai's article pp. 303–351, followed by comments; "Celebrating the New Millennium: Editors' Invited Article - I") |
| Identifiers | none found (no Crossref record); publisher PDF https://www3.stat.sinica.edu.tw/statistica/oldpdf/a11n21.pdf |
| Read | the page images of the publisher PDF: pp. 303–315 (abstract, §1 and §2 whole), the references pp. 343, 344, 346 and the end of the references p. 351 (with the start of H. Chernoff's comments) |
| By, date | Claude Opus 5.5 (revise, P010), 2026-12-10 |

The quotations below are copied verbatim from the page images; the other items are summaries.

## Results

A survey: no numbered results of its own are used. What it says that bears on repeated significance
testing:

- **Armitage, McPherson and Rowe (1969) (§2, pp. 310–311), verbatim.** "In 1969, Armitage, McPherson and
  Rowe proposed a new alternative to the SPRT and its variants, called the “repeated significance test”
  (RST). The underlying motivation for the RST is that, since the strength of evidence in favor of a
  treatment from a clinical trial is conveniently indicated by the results of a conventional significance
  test, it is appealing to apply the significance test, with nominal significance level $\alpha$, repeatedly
  during the trial. Noting that the overall significance level $\alpha^*$, which is the probability that the
  nominal significance level is attained at some stage, is larger than $\alpha$, they developed a recursive
  numerical algorithm to compute $\alpha^*$ in the case of testing a normal mean $\theta$ with known variance
  $\sigma^2$, for which the RST of $H_0:\theta=0$ is of the form $T=\inf\{n\le M:|S_n|\ge a\sigma\sqrt n\}$, (2.5)
  rejecting $H_0$ if $T<M$ or if $T=M$ and $|S_M|\ge a\sigma\sqrt M$, where $S_n=X_1+\cdots+X_n$."
- **Sequels (§2, p. 311), summary.** Haybittle (1971) modifies the rejection region of (2.5) to raise its
  power; Pocock (1977) gives a "group sequential" version of (2.5); O'Brien and Fleming (1979) use a constant
  boundary $T=\inf\{n\le M:|S_n|\ge b\}$ (2.6).
- **Anscombe (§2, p. 310).** Only Anscombe (1963), a review of Armitage's (1960) book *Sequential Medical
  Trials*, is cited: "an overview of these developments was given in Armitage’s (1960) book, which was
  subsequently reviewed by Anscombe (1963)". Anscombe (1954) is not cited in the parts read, nor in the
  reference list p. 343.
- **Robbins (1952) (§1, p. 304), verbatim.** Cited only for the bandit problem: "the “multi-armed bandit
  problem” introduced by Robbins (1952)". The parts read do not mention optional stopping or the law of the
  iterated logarithm.
- **Reference list (p. 343), verbatim.** "Armitage, P., McPherson, C. K. and Rowe, B. C. (1969). Repeated
  significance tests on accumulating data. *J. Roy. Statist. Soc. Ser. A* **132**, 235-244."

- **The finite-horizon one-armed bandit (§6, pp. 338–339; text layer of the publisher PDF, Claude Opus 5.6 (revise,
  P009), 2026-12-28), summary.** Normal observations of unknown mean against a known mean $0$, $N$ observations in all,
  normal prior: the optimal rule samples the unknown arm until $T^*=\inf\{n\le N:\hat\mu_n+a_{n,N}\le0\}$. Lai (1987)
  approximates $a_{n,N}$ by $\sqrt{v_n}\,h(n/N)$, $v_n$ the posterior variance. By (6.10), for $0<t\le0.01$,
  $h(t)=\{2\log t^{-1}-\log\log t^{-1}-\log16\pi+0.99\exp(-0.038t^{-1/2})\}^{1/2}$. The boundary was "first studied by Chernoff and
  Ray (1965)"; $h(t)=\tilde\psi(t^{-1})+o(1)$ as $t\to0$, with $\tilde\psi$ the discounted analogue (6.8) of Chang and Lai (1987). With
  $h^2=2g$, this agrees with [Lai87, (2.29)]. Lai's index for several arms is (6.11).

## Techniques

None used by Incognita. The survey frames the RST of Armitage, McPherson and Rowe as a fixed-level test
applied repeatedly up to a maximal sample size $M$, whose overall level $\alpha^*$ exceeds the nominal
$\alpha$ and is computed numerically (§2, pp. 310–311).

## Where Incognita uses it

`papers/P010-deterministic-vs-adaptive-sources/` (Section 2, paragraph "Optional stopping", and the
appendix "Sources of the techniques"): cited for §2, the inflation of the level by repeated significance
tests (Armitage, McPherson and Rowe 1969), as the read source of the optional-stopping phenomenon
exploited by `thm:main` (c).

`papers/P009-regret-beyond-log/` (version 3, 2026-12-28): "see also" for (6.10), the boundary of the one-armed bandit.
