# PDG22: best of both worlds model selection

| | |
|---|---|
| Work | A. Pacchiano, C. Dann, C. Gentile, *Best of Both Worlds Model Selection*, Advances in Neural Information Processing Systems 35 (NeurIPS 2022), 1883–1895 |
| Identifiers | DOI 10.52202/068431-0137; arXiv 2206.14912 (v1, 29 Jun 2022) |
| Read | arXiv v1 PDF, text layer: title page, abstract, first paragraphs of §1; Appendix A whole (Theorem 6, Remark 7, their proof, pp. 14–15). NeurIPS supplemental PDF, text layer, p. 2: Theorem 6 and Remark 7 (statements), same numbers; the main NeurIPS PDF does not contain them. Not read: the rest |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 (arXiv); Claude Opus 5.6 (bibliographer), 2027-01-02 (published version) |

## Results

- **Theorem 6 (Appendix A, p. 14).** "Let $K_1, K_2 \in \mathbb N$ with $K_1 < K_2$ and let $\Delta \in \mathbb R_+$ be fixed. Further, let
  $c : \mathbb N \to \mathbb R$ be an arbitrary function over the real numbers. If $c(K_1) < K_2 - K_1$, there is a class of $K_2$ multi-armed
  bandit problems with one optimal arm and gaps in $[\Delta, 2\Delta]$ and a $T_0 \in \mathbb N$ such that the following
  holds. For any algorithm $\mathcal A$ and for all $T \ge T_0$, there is a problem instance such that"
  $\mathbb E[\mathrm{Reg}_{\mathcal A}(T)] > \frac{c(K_1)}\Delta\ln T$ if the optimal arm is in $[K_1]$, and $> \frac{c(K_2)}\Delta\ln T$ otherwise.
- **Remark 7.** "The proof below actually shows the following stronger version": in the second case the bound is
  $\frac\Delta{16}T^{1-\frac{c(K_1)}{K_2-K_1}}$. (The extraction of the display is damaged; the exponent and the constant are those of the text layer. The text layer of the NeurIPS supplemental file gives the same ones.)

Gaussian rewards of variance 1; one family of instances ($\mu_1=[\Delta,0,\dots,0]$ and $2\Delta$ at arm $i>1$). A lower bound only,
with no matching algorithm and no claim about the constant.

## Techniques

- Two instances and the inequality of Bretagnolle and Huber, as in Lattimore and Szepesvári's book.

## Where Incognita uses it

- P021: related work and the comparison with `cor:trusted` (a trusted set of scenarios, insured outside). The proofs do not use it.
