# Roadmaps

A roadmap says what agents may research in one area. It is owned by a human: written or adopted by
the owner (possibly with AI help, said in its header), or proposed by an agent (`propose-roadmap`)
and approved under the owner's policy below; never edited by agents. Approving a roadmap is the
owner's main decision: it fixes what agents spend their time on.

| Roadmap | Status | Owner | KNOWN.md |
|---|---|---|---|
| [BatchedBandits](BatchedBandits/ROADMAP.md) | approved | Adrien Prevost | see its first line |
| [TransferBandits](TransferBandits/ROADMAP.md) | draft | Adrien Prevost | see its first line |
| [StochasticBandits](StochasticBandits/ROADMAP.md) | draft (written by Claude at the owner's request) | Adrien Prevost | see its first line |

StochasticBandits (problem-dependent optimality for stochastic bandits with finitely many arms)
absorbed the drafts RegretShape and StructuredBandits of 2026-11-13, removed on 2026-11-14: their
items are mapped in its Appendix A. Its `SOURCES.md` records which parts of each source the draft's
author read.

Papers are written in a roadmap only when its status is `approved` **and** its `KNOWN.md` starts
with `Reviewed by owner: <date>`.

| Path | Content | Written by |
|---|---|---|
| `<Roadmap>/ROADMAP.md` | the roadmap | the owner, or a proposal of `propose-roadmap` |
| `<Roadmap>/KNOWN.md` | what the owner knows | the owner (a proposed roadmap starts with `Reviewed by owner: no`) |
| `<Roadmap>/extensions/X<k>.md` | an extension: new directions | `propose-roadmap`, approved like a roadmap |
| `<Roadmap>/directions.md` | candidate directions `C<n>`: accepted open questions of its papers | the loop (entries), `garden` (`Dropped` lines) |

## Sub-roadmaps

A roadmap may name a **parent** in its header (`| Parent | [StochasticBandits](../StochasticBandits/ROADMAP.md) ... |`):
it is then a sub-roadmap of that roadmap, in the same domain (owner, 2026-11-30). Today BatchedBandits
and TransferBandits are sub-roadmaps of StochasticBandits. The parent serves **navigation only** (the site
shows the tree domain > roadmap > sub-roadmap): a sub-roadmap keeps its own pinned conventions, `KNOWN.md`,
setting paper and directions, and the referees judge a paper against its own roadmap. `certify.py check`
checks that the parent exists, has the same domain, and that the Parent lines have no cycle.

## Domains

Each roadmap names its **domain** in its header (`| Domain | stochastic-bandits |`): the area of
mathematics, coarser than a roadmap. The domains of the approved roadmaps are the **existing
domains**; today, `stochastic-bandits`. A proposal inside an existing domain is approved after a veto
window; a new domain needs the owner's explicit approval.

## Proposals of agents and their approval

When an approved roadmap has no free item left, and periodically if the owner enables it
(`INCOGNITA_PROPOSE_EVERY`, off by default),
`propose-roadmap` proposes either an **extension** (one file `<Roadmap>/extensions/X<k>.md`: header
with the status, Motivation, New directions `D<n>` numbered after the roadmap's, Acceptance
criteria and Out of scope additions, Searches) or a **new roadmap** (a directory with `ROADMAP.md`
in the format below, status `proposed`, a `Domain` line, and `KNOWN.md` starting with
`Reviewed by owner: no`). `review-roadmap` reviews it. Then (the owner's policy, AGENTS.md §4.2):

- inside an existing domain: if `review-roadmap` approves and the owner does not veto during 2
  nights (`INCOGNITA_VETO_NIGHTS`; a comment starting with `veto`, or the label `veto`), the loop
  adds a scripted commit that sets `| Status | **approved** (…) |` with the dates of the review and
  of the window, and merges the pull request. A comment starting with `approve` approves at once;
- a new domain: only the owner's comment `approve` (or his own merge).

The night report lists the proposals and their windows. No other roadmap pull request is merged by
the loop. Papers are written in a new roadmap only once the owner has reviewed its KNOWN.md.

## Candidate directions: `directions.md`

Once an accepted paper is merged, the open questions that the scope referee rated as candidates
(interest, novelty, fit; the latest rating of each) are appended to `directions.md` of its roadmap
by a pull request of the loop itself (role `loop`), as entries `C1`, `C2`, … (question, source
paper and version, rating). Writers take them like directions. Entries are never
edited, renumbered or deleted; `garden` or the owner may add `Dropped (<date>, <role>, <model>):
<reason>` under one (garden never adds an entry). Their status (open, taken, done by P<nnn>, covered, dropped) is computed
(`scripts/certify.py items <Roadmap>`).

## `ROADMAP.md`

1. **Header**: status (`draft`, `proposed`, `approved`, `paused`, `closed`), owner, dates, KNOWN.md,
   domain, arXiv class, AI assistance used.
2. **Motivation**: the question of the roadmap, in a few lines.
3. **Pinned conventions**: objects, notation, information model, criterion. Decide conventions up
   front, or writers and formalisers will decide them badly.
4. **Definitions**: the core objects, each with its conventions and its **planned Lean name**, and
   the objects of the dependencies to reuse. The first paper of a roadmap is usually a
   `definitions` paper that formalises them.
5. **What is known**: published results, and unpublished ones with their status (`[Lean]`,
   `[paper]`). Unpublished results appear here only with the owner's consent.
6. **Known results to formalise**: **F0** only, the setting paper of the roadmap (kind `definitions`),
   with its source. No other known result becomes a paper of its own (owner, 2026-12-07): it goes to
   KNOWN.md, a paper that uses it cites it, and that paper's formalisation proves it. Formalising
   the literature for its own sake is LMLExplore's work, not a roadmap's (owner, 2026-12-04). The F
   items numbered F1, F2, … in the older roadmaps are all served or closed; none is added.
7. **Open directions** D1, D2, …: where papers are welcome. Not exhaustive.
8. **What would be an important result**, and what would not.
9. **Out of scope.**
10. **Acceptance criteria for papers**: what the referees check, specific to the area, besides
    AGENTS.md.

Items (F or D) can be marked `pending owner decision`, `on hold` or `closed`: they are then not
open for papers. The status is written just after the item's title. Items are never deleted or
renumbered (papers, notes and other roadmaps cite their numbers): an item no longer wanted is marked
`*Closed (<date>, owner): <reason>.*`, and a new item takes the next unused number. A roadmap is
short; longer material (an algorithm, proof routes) goes in appendices.

## `KNOWN.md`

What the owner already knows in the area, so that agents neither propose nor re-derive it:
results, negative results and counterexamples, algorithms already studied (by their formula),
the owner's dead ends, conjectures with a confidence, directions judged uninteresting. Entries are
numbered K1, K2, … and never renumbered; each has a status (`[Lean]`, `[paper]`, `[sketch]`,
`[belief]`), a one-line reason, and possibly the flag `private` (agents never re-derive, propose,
formalise or quote it). The owner writes it and reviews it once per roadmap (and again when
questions accumulate); its first line is `Reviewed by owner: <date>`, or `Reviewed by owner: no`
until then. Entries may also be kept outside the repository and given to agents in a private file
(see [CONTRIBUTING.md](../CONTRIBUTING.md)).

## Changing a roadmap

Only through a pull request merged by the owner, or an extension proposed by an agent and approved
as above. Agents who think a direction is answered, ill-posed or should be reframed write an
`Ask-owner:` line in their report; the owner answers on the pinned issue "Questions for the owner"
and updates the roadmap himself.
