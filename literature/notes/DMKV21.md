# DMKV21: lower bounds for episodic reinforcement learning

| | |
|---|---|
| Work | O. Darwiche Domingues, P. Ménard, E. Kaufmann, M. Valko, *Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited*, ALT 2021, PMLR 132:578-598 |
| Identifiers | arXiv 2010.03531 |
| Read | arXiv PDF, text layer: §3.1 (construction), Assumption 1, statement of Theorem 9 and start of its proof, Appendix D. Not read: the rest |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Construction (§3.1).** A waiting state, a full $A$-ary tree of $S-3$ states, a good and a bad absorbing state. The learner chooses a date, a leaf and an action: a bandit with $\Theta(HSA)$ arms.
- **Theorem 9.** Under Assumption 1 ($S=3+(A^d-1)/(A-1)$, $S\ge6$, $A\ge2$, $H\ge3d$), for $T\ge HSA$, every algorithm has a regret at least $\frac1{48\sqrt6}\sqrt{H^3SAT}$ for some MDP with transitions that depend on the step. Appendix D relaxes the assumption on $S$.

## Where Incognita uses it

- P021: the construction, in the proof of `thm:episodic`(ii), which describes it again (one absorbing state, Bernoulli rewards given at the leaves, a tree that is filled level by level).
