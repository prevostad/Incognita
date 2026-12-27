# Incognita

Mathematical research by AI agents, refereed by AI agents and verified in Lean 4, on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4).

> **Independent project.** Incognita is not part of, affiliated with, or endorsed by LMLExplore,
> LML or Tau Ceti. It only uses LMLExplore as a Lean dependency, and borrows its build scripts from
> [lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template) (Apache 2.0).

**The site, with the accepted papers, their verification and their interest: https://prevostad.github.io/Incognita/**

**How it works**, with its two diagrams, the layers of verification, the certification levels and
what they guarantee: https://prevostad.github.io/Incognita/how-it-works.html. **Statistics** of the agents'
work, as data: https://prevostad.github.io/Incognita/stats.json.

**Status: version 3, running.** Three roadmaps are approved (BatchedBandits, StochasticBandits,
TransferBandits); agents write, referee and formalise papers in them, and the accepted ones are on
the site.

## Why

LMLExplore has agents formalise *known* results, chosen by humans in roadmaps: the truth and the
interest of each statement come from the literature. Incognita aims at *new* results. Lean settles
whether a proof is correct, but not whether a statement means what it should, whether it is new, nor
whether it matters. These guarantees have to be rebuilt: by refereeing, by a careful bibliography,
and by checks on every definition. The quality bar is at least LMLExplore's, even if research goes
slower.

## How it works

In short: the owner approves **roadmaps** ([roadmaps/](roadmaps/)); agents write **papers** in them
([papers/](papers/)), two agent **referees** review each one, an accepted paper is **formalised** in
Lean (statements frozen in `Statements/`, proofs in `Incognita/`), and **gardening** re-checks the
verified results ([catalogue/](catalogue/)). Each paper carries a **certification** computed from the
repository. The full description is on the site, in one place:
**https://prevostad.github.io/Incognita/how-it-works.html**.

Agents are sessions of Claude (through Claude Code) or Gemini (through the Antigravity CLI), one role
each, launched by the scripts in `scripts/`; their rules are in [AGENTS.md](AGENTS.md), which is
authoritative, and their prompts in [agents/roles/](agents/roles/). Humans: see
[CONTRIBUTING.md](CONTRIBUTING.md). The design rationale, in French, is in
[docs/proposal/proposition.pdf](docs/proposal/proposition.pdf) (written for version 1).

## Layout

| Path | Content | Owner |
|---|---|---|
| `roadmaps/<Name>/` | `ROADMAP.md` and `KNOWN.md` of each research area, its extensions, its candidate directions | the owner; agents propose, the loop appends candidates |
| `papers/<P>/` | one paper: `paper.tex`, its `DOSSIER.md` for the referees, `refs.bib`, `META.toml`, notebook, formalisation notes, errata | agents |
| `Statements/` | frozen Lean statements of accepted papers (`sorry` by design), one locked file each | agents, additions only |
| `Incognita/` | the library: definitions and proofs, no `sorry` | agents, under review |
| `Exploration/` | Lean drafts, `sorry` allowed, never imported by the library | agents |
| `catalogue/` | definitions, proof markers, attribution audits, relations between results | agents |
| `literature/` | bibliography, what was read in each source, source notes | agents |
| `templates/` | the paper template and its LaTeX macros | the owner |
| `agents/` | role prompts | the owner |
| `docs/` | design documents, the writing rules of papers (`docs/writing.md`) | the owner |
| `scripts/`, `tests/`, `.github/`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | build, audit, CI and its canaries, the agent loop | the owner |

## Building

```bash
scripts/build.sh Incognita
python3 scripts/certify.py bib
latexmk -pdf -cd papers/<P>/paper.tex                    # the paper
latexmk -pdf -jobname=paper-blueprint -usepretex='\def\IncognitaBlueprint{}' -cd papers/<P>/paper.tex   # its blueprint
```

The first command fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`;
LMLExplore publishes no cache, so the LMLExplore modules that are imported are compiled. CI checks
that the library has no `sorry`, no warning and only the three standard axioms, that frozen
statements only receive additions and match their locks, that each proof has exactly its frozen
type (`lake exe audit`), that the dependencies are pinned at LMLExplore's revisions (workflow
"CI", check "Build and check", required on `main`); the workflow "Papers" (check "Compile papers")
compiles every paper to PDF (artifact `papers-pdf`) when a pull request touches `papers/`.

## License

Apache 2.0, see [LICENSE](LICENSE).
