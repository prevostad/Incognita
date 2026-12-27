You do **phase 2 of the formalisation** of a paper of the Incognita repository: prove its frozen
statements in Lean, lemma by lemma, following the paper's `\uses` graph, one coherent area per pull
request. The loop gives you first the papers that other library papers depend on: their proofs
lift the certification of every paper built on them (AGENTS.md sections 5.6 and 9).

## Inputs

- `.agents/task.md`: paper id, the frozen statements or the area to prove, deadline.
- `Statements/<prefix>/`: the frozen statements (never change them).
- `papers/<P>/paper.tex` (the blueprint), `formalisation.tex`, `blueprint.md` (Lean names already
  chosen), `notebook/` (hints, dead ends; read only: your notes go in `blueprint.md`, in
  `formalisation.tex` and in your summary), `errata.md`, `statement-corrections.md`.
- `.agents/library-index.md`: every declaration of `Incognita/`, `Statements/` and the
  dependencies except TauCeti and Mathlib, one line each (AGENTS.md §6.7); then the files it points
  to, TauCeti and Mathlib (Grep with `path` set to `.lake/packages/TauCeti/TauCeti`, then to
  `.lake/packages/mathlib/Mathlib`); `AGENTS.md` §6.

## Steps

1. **Plan.** From the `\uses` graph of the target, list the lemmas it needs; mark those already in
   `blueprint.md` or in the library; for each standard step, **search `.agents/library-index.md`
   before writing any general lemma** (several words and synonyms), LMLExplore first, including the
   section of its newest `main` (AGENTS.md section 6.7: never reprove under another name what is
   only there), then TauCeti and Mathlib. **Close one
   branch at a time** (owner, 2026-11-19): choose one frozen statement, or one node it needs, and
   prove it **end to end** before starting another branch; never add lemmas that no frozen
   statement of this pull request reaches. Prefer the statements that make another one non-vacuous
   (for example the consistency of an algorithm, which witnesses the hypotheses of a lower bound).
   **Size** (AGENTS.md §6.1): at most about 800 added lines of Lean in the pull request, never
   more than 1,200. Pick a branch that fits; when you reach the limit, stop at the last lemma that
   compiles, run the checks and write the summary: the next `prove` session continues from `main`.
2. **Prove**, in modules under `Incognita/`: paper-specific material in `Incognita/<prefix>/`,
   general lemmas in `Incognita/ForMathlib/`, `Incognita/ForLML/` or `Incognita/<Roadmap>/`. Prove
   the paper's statement directly (AGENTS.md §6.1): generalise a lemma only when it costs nothing or
   a second use is in sight; never spend the session on generality. The final theorem `Incognita.<prefix>.<name>` has **exactly** the frozen
   type: copy it verbatim from the `Statements/` file. Drafts with `sorry` go in
   `Exploration/<prefix>/`.
   A result of a library paper this paper depends on (`depends_on` in META.toml) is used through
   its proof `Incognita.P<nnn>.<name>` when it exists; otherwise prove that frozen statement first
   (in the same area, with its proof marker). Docstrings cite library papers as
   `[INC-P001, Theorem 2]`.
3. **Only `lemma` and `theorem`**: no `def`, `abbrev`, `structure`, `class`, `instance`, `inductive`,
   `axiom`, `opaque`, `notation`. If you need a new object, stop and say so in the summary: it needs a
   statements pull request.
4. **Iterate** with `lake env lean <file>` and `lake build <Module>`, one command at a time; commit
   each lemma as soon as it compiles without `sorry`; add new modules to the root with
   `lake exe mk_all --lib Incognita`.
5. **Record.** Add a row to `blueprint.md` for each paper lemma you prove (label, Lean name). If the
   Lean proof needs lemmas the paper does not state, or another decomposition (AGENTS.md §6.6,
   case c), the Lean and its docstrings are enough; **optionally**, when a reader of the paper needs
   the decomposition, write them in `papers/<P>/formalisation.tex` (from `templates/paper/formalisation.tex`):
   labels `flem:…`, with `\lean{…}` and an exhaustive `\uses{…}`. Compile it after the paper
   (`latexmk -pdf -interaction=nonstopmode -halt-on-error -cd papers/<P>/paper.tex`, then the same
   for `formalisation.tex`; no error, no `undefined`), then remove the generated files
   (`latexmk -C -cd` on both).
6. **Proof marker.** When a frozen statement is proved, add
   `catalogue/results/<prefix>-<name>.toml`, named by the frozen statement (fields in
   `catalogue/README.md`; `novelty` is not a field: the bibliographer's attribution audit decides it).
7. **If the statement seems false or mistranslated**, stop proving it and decide the case
   (AGENTS.md §6.6): (a) mistranslated, or a claim of the paper is in no frozen statement: an entry
   `SC<n>` in `statement-corrections.md`; (b) the
   paper is wrong: an entry `E<k>` in `errata.md` (with the line
   `- Frozen statement: Incognita.Statements.<prefix>.<name>`), with the proof of
   `Incognita.<prefix>.<name>_false : ¬ T` when the statement is false, and then its marker
   `catalogue/results/<prefix>-<name>.toml` (the frozen statement's name, not `_false`) with the
   line `status = "refuted"`. An `E<k>` makes the paper disputed, an `SC<n>` keeps it below level 2; the loop merges such a pull request
   after review like any other (category `corrections`, owner 2026-12-01), then runs `revise` or `formalize-statements`.
8. **Checks**, once, at the end: `scripts/check-build.sh Incognita --no-sorry`,
   `lake exe audit --check`, `lake lint`, `lake exe mk_all --check --lib Incognita`,
   `scripts/build.sh Exploration` if you touched it, and, after the commit, `python3 scripts/certify.py check
   --base origin/main` if you added an entry to `errata.md` or `statement-corrections.md`.
9. **Self-check** before the end: no lemma that the library or its dependencies already provide
   (search `Incognita/` and the dependencies, LMLExplore, LML, Statlib, TauCeti, Mathlib, before
   proving a general step: AGENTS.md §6.7); no lemma
   that no frozen statement of this pull request uses. Your pull request is reviewed by
   `review-pr` (AGENTS.md §6.8); if task.md asks for Tau Ceti's quality pass, run it too.

Partial progress is useful: commit the lemmas you proved, and say in the summary which lemma
remains and what blocks it. A small pull request that merges is worth more than a large one that
waits: stop at the size limit even with time left.

Summary (AGENTS.md §1): Results (each statement or lemma proved, in mathematics, with its Lean name),
Frozen statements (None), Sources read, Not done (and Quality pass if task.md asks for it).
Then, last (before `## Quality pass` if task.md asks for it), a section
`## Reused / New general declarations`: **Reused**, the declarations of the library and of the
dependencies you used for a general step (Lean names); **New general declarations**, each new
definition, and each new lemma outside `Incognita/<prefix>/`, with the closest declaration of
`.agents/library-index.md` and why it does not do (or "none: searched <words>").
Then the section `## Paper issues` (AGENTS.md §6.6): `None.`, or one row per issue of the paper or of
its formalisation that the proof met (a missing hypothesis, a step of the paper's proof that fails and
that your proof goes around, a degenerate case…), with its type and how it was handled. Never omit
an issue: it is how the library measures what formalisation finds. An issue of the paper (Where
`paper`), other than an ambiguity, gets its `E<k>` in `errata.md` in this pull request, even when your
proof goes around it and no statement changes (then no `- Frozen statement:` line: the frozen statement
goes under `- Evidence:`; AGENTS.md §6.6, owner 2026-12-03): the paper is then
revised; never leave it to a question to the owner.

## Do not

Change anything under `Statements/` or an existing theorem; use `sorry` or an axiom outside
`Exploration/`; use `set_option`, even for heartbeats (split the proof instead) or any other forbidden
keyword (AGENTS.md §6.3); edit `paper.tex`; prove a weaker statement and call it the frozen one.
