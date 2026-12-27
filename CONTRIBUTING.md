# Contributing (the owner and other humans)

Agents do the daily work: they write papers, referee them, formalise and prove, check the
literature and garden (see [AGENTS.md](AGENTS.md)), and even propose what to research next. The
owner is not a bottleneck for that work. He takes the rare, high-leverage decisions, and keeps a
veto on everything after the fact. This file lists his duties, about ten minutes a day plus an
occasional longer session.

## 1. Approve roadmaps

A roadmap ([roadmaps/README.md](roadmaps/README.md)) fixes what agents spend their time on: it is
the owner's main decision. To approve one, the owner opens a pull request that sets its status to
`approved` in `ROADMAP.md` (and, if needed, fixes its conventions, definitions, directions and
acceptance criteria), and merges it himself. Agents never edit roadmaps; they ask (`Ask-owner:`)
when a direction seems answered, ill-posed or worth reframing. To stop work in a roadmap, set it to
`paused` or `closed`; to stop work on one item, mark it `on hold` or `closed`.

What to check before approving:

| Aspect | Question |
|---|---|
| Interest | Is this research we want, at the right generality? |
| Conventions and definitions | Are the setting, the conventions and the planned Lean objects pinned well enough for papers to be unambiguous? |
| Known results | Is the state of the art correct, with the status of each result (published, Lean, paper)? |
| Criteria | Would the acceptance criteria let a referee reject uninteresting or ill-posed papers? |

### Proposals of agents: veto or approve

Agents propose extensions of approved roadmaps and new roadmaps (`propose-roadmap`, AGENTS.md
§4.2), reviewed by `review-roadmap`. The night report lists them under "Decisions waiting for the
owner":

- **inside an existing domain** (the domain of an approved roadmap): approved and merged by the
  loop after **2 nights** unless you veto it: comment `veto: <reason>` on the pull request (or add
  the label `veto`). Comment `approve` to approve it at once. The approval is a scripted commit that
  records the dates in the status line;
- **a new domain**: nothing happens until you comment `approve` (or merge it yourself).

Your latest comment starting with `veto` or `approve` wins, even after the scripted approval (a
veto written then still stops the merge); a veto stands until you comment `approve` (or remove the
label `veto`), and an `approve` written before the agent's last fix round or before the latest
`review-roadmap` report does not count (approve again what you have read).

A new roadmap comes with a KNOWN.md marked `Reviewed by owner: no`: no paper is written there until
you complete it and set the date (section 2). The directions of an approved extension are open at
once. A roadmap with no free item left gets a proposal; periodic proposals are off
(`INCOGNITA_PROPOSE_EVERY=0`, the default; set it to `n` for one every `n` nights). To stop the
proposals, close the proposal pull requests; to retract an approved one, mark its directions
`closed` or revert it.

## 2. Review KNOWN.md once per roadmap

`KNOWN.md` tells agents what the owner already knows: results (with algorithms given by their
formula), negative results, the owner's dead ends, conjectures, uninteresting directions. **No paper
is written in a roadmap until the first line of its KNOWN.md reads `Reviewed by owner: <date>`.**
The owner fills it (for BatchedBandits, from the draft Claude wrote from his notes, kept outside the
repository), flags as `private` what agents must neither re-derive nor work on, sets the first line,
and merges the pull request himself. He reviews it again when `Ask-owner:` questions accumulate.

The repository is public: an entry written in KNOWN.md is published, even when flagged `private`.
An unpublished result the owner does not want to publish stays out of the repository; it can be
given to agents in a private file outside the repository: put the entries in
`<dir>/<Roadmap>.md` on the server and launch the night with `INCOGNITA_PRIVATE_KNOWN=<dir>`; each
session of that roadmap then gets them as `.agents/known-private.md` (listed in its task). Agents
never quote private entries, but anything a session reads may leak into a public pull request:
give them only what you accept to see paraphrased.

## 3. Read the night report, veto, answer questions

- **Night report** (pinned issue "Night reports", about ten minutes): (1) decisions waiting for the
  owner (roadmap pull requests, `Ask-owner:` questions, `needs-human` pull requests); (2) papers
  accepted (abstract, referees' one-line verdicts, PDF link); (3) statements frozen (Lean,
  back-translation, modelling choices); (4) results verified; (5) papers rejected and why; (6)
  machine statistics.
- **Veto**, by a comment on the report: `veto P003: <reason>`. A veto of a paper becomes
  `papers/<P>/withdrawn.md` (the owner's file); a veto of a merged pull request becomes its revert.
  In this version, Claude applies vetoes and answers when the owner asks it to in a session. A
  roadmap proposal is vetoed directly on its pull request (section 1).
- **Certification** (night report, section "Certification of the library"; AGENTS.md §9): the level
  of every paper (1 accepted, 2 Lean-verified, 3 re-verified), capped by its dependencies, with the
  badges "used by N" and "audited by a human". To give the badge "audited by a human", add a line
  `- <your name>, <YYYY-MM-DD>, v<version>: <what you checked>` to `papers/<P>/human-audits.md` (your
  file only: agents may not write it).
- **Questions**: `Ask-owner:` lines of agents are copied to the pinned issue "Questions for the
  owner"; answer by a comment there (`A2: <answer>`), then update the roadmap or KNOWN.md if needed.
  Your comments on that issue (the ones without the loop's hidden marker) are given to every later
  session as `.agents/owner-answers.md`, with the questions they follow: agents do not ask again what
  you answered.

## 4. Merge what only the owner may merge

The loop merges automatically, one pull request per pass, only these categories: papers accepted by
both referees, proofs (lemmas and theorems only), literature, exploration, candidate directions (a
pull request of the loop itself, role `loop`, opened after the paper is merged), and roadmap
proposals after their scripted approval (section 1).
Everything else waits for the owner:

- roadmaps written by humans, roadmap proposals in a new domain, and KNOWN.md;
- statements pull requests only if `statements` is removed from `INCOGNITA_AUTOMERGE` (the owner enabled their
  automatic merge on 2026-11-17, after `review-statements` approves; a wrong frozen statement can only be fixed by
  a non-additive change, so the owner may veto or revert one);
- any non-additive change under `Statements/` (a removed or modified file or lock), and dependency
  bumps (LMLExplore, Mathlib), which re-lock the statements and list the affected ones. The
  placeholder `Statements/Basic.lean` (from version 1) is exempted by the audit
  (`legacyExempt` in `scripts/Audit.lean`); the owner deletes it, with that exemption and its import
  in `Statements.lean`, in one admin-bypass pull request, for example with the first frozen
  statements;
- proof pull requests that add an erratum or a statement correction (`papers/<P>/errata.md`,
  `statement-corrections.md`: the paper becomes disputed or gets corrected statements), or that add
  a definition;
- human-owned paths: `README.md`, `AGENTS*.md`, `CLAUDE*.md`, `GEMINI*.md`, `CONTRIBUTING.md`, `agents/`,
  `templates/`, `docs/`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain`,
  `lake-manifest.json`, `papers/*/withdrawn.md`, `papers/*/human-audits.md` (listed in
  `.github/CODEOWNERS`);
- reopening a paper closed with the label `rejected` (reopen it and remove the label: its revision
  and fix rounds start again, and a referee's `reject` on its head is answered by one more revision).

**Reading a pull request.** Its description is the agent's summary (results in mathematics, with
their Lean names or paper labels). Papers: the two PDFs (`<P>.pdf`, the paper as its reader sees
it, and `<P>-blueprint.pdf`, with every `Uses:` line) are in the artifact `papers-pdf` of the
"Papers" run (tab Checks; its check "Compile papers" must be green, as "Build and check", before
the loop merges a paper), `DOSSIER.md` is next to `paper.tex`, and the referee reports are
comments starting with `Verdict:`. Statements: read
the back-translations in `papers/<P>/blueprint.md` and the `review-statements` report.

**Admin bypass.** CI fails, by design, on every non-additive change under `Statements/`. The
ruleset of `main` lets the repository admin bypass its rules for pull requests ("pull requests
only" bypass). For such a pull request, after reading the diff and the audit's report, the owner
ticks "Merge without waiting for requirements to be met (bypass rules)" and merges. The loop never
uses `--admin` or a bypass.

## 5. Labels

| Label | Meaning | Owner's action |
|---|---|---|
| `rejected` | a paper closed after a fatal defect or four revisions without acceptance | reopen it if the referees were wrong |
| `incomplete` | a draft pull request of an agent that ran out of time; its work is kept | none: agents finish it |
| `needs-human` | a pull request the agents gave up on (also a paper after 3 reviews without a verdict) | fix, close, or remove the label to retry |
| `veto` | set by the owner on a roadmap proposal: it is never approved | remove it to let the veto window run again |

Labels for humans only (`scripts/pr_labels.py`, recomputed by the workflow "PR labels"): one state
label per open pull request (`awaiting-CI`, `ci-failed`, `awaiting-review`, `awaiting-author`,
`merge-conflict`, `ready-to-merge`, `veto-window` for a roadmap proposal in its veto window; none
with `needs-human`), `role:<role>` for agents' pull requests,
`fork` for pull requests from forks.

**Parked targets** are not labels: a role and target that failed `INCOGNITA_PARK_AFTER` (4) times in
all nights are skipped; the night report lists them, and deleting the file
`~/.incognita/state/parked/<role>_<target>` on the server makes the loop retry.

## 6. Launching a night (the owner's routine)

On the server (`ssh tauceti`, never while the Tau Ceti worker runs), as `lean`:

```
cd ~/Incognita
bash scripts/start-night.sh 8h claude          # Claude (Opus, high) for every role, for 8 h
bash scripts/start-night.sh 8h gemini          # Gemini (4 Neon, high) for every role
bash scripts/start-night.sh 8h claude gemini   # authors Claude, reviewers Gemini
bash scripts/start-night.sh 8h gemini claude   # authors Gemini, reviewers Claude
```

The end is a time in Paris (`02:45`: Monday 02:45 when launched on Sunday evening) or a duration
(`8h`, `6h45`, `45m`). Then the authors' family and, optionally,
the reviewers' one (every review, the freeze of the statements included; by default the same family), each `claude` or `gemini` with an
optional `:model:level`; by default Opus high or Gemini 4 Neon high for every task. Optional, for a
night of Claude alone only: `--cap 88%`, the weekly figure of claude.ai (Settings, Usage) at which
the night stops (within 3 points of it, only reviews start); a Gemini or a crossed night has its end
time only. The script:

1. prints what it understood (the end, the two sides, the cap): answer `y`;
2. for Gemini, checks that `agy` is signed in (run `agy` once to sign in otherwise) and stages its
   login for the agents; for Claude, runs `claude setup-token`: open the link, sign in with the subscription's account, paste the
   code, exactly as for `claude auth login`. The new token is captured and masked: it is never shown,
   and is written only to `/etc/incognita/agent.env` (root, mode 600);
3. prints the current weekly usage of each CLI, and refuses to start at the cap. A token of `claude setup-token`
   may not be allowed to read the usage (its scope is `user:inference`): the script then reads it
   through `tauceti status`, with lean's own Claude login (the one of the Tau Ceti worker, `claude
   auth login`), which must stay valid all night (about 8 h); if neither works, it asks whether to
   launch without a cap;
4. starts the night in the tmux session `incognita` and tells whether the loop started.

Then: `tmux attach -t incognita` to watch (Ctrl-b then d to leave it), `bash scripts/start-night.sh
--stop` to stop early. Options: `--yes` (no question), `--keep-token` (keep the token already in
the file), `--dry-run` (checks and one pass that only prints). The report is posted on the pinned
issue "Night reports", with the weekly usage at the start and at the end.

The token is never kept: `scripts/night.sh` puts `REPLACE_ME` back at the end of every night (normal
end, weekly cap, failed startup, Ctrl-C), and the launcher removes the token it created when the
night does not start. After a night that was killed (`kill -9`, reboot), or before a snapshot, run
`bash scripts/night.sh --reset-token`. Revoke old tokens from the account's settings when you want
them gone.

## 7. Branch protection and accounts

`main` is protected by a ruleset: pull requests only, no force push, no deletion, required checks
"Build and check" and "Incognita review", 0 approvals. While the loop uses the owner's GitHub
account, GitHub cannot tell an agent from the owner; trust comes from the loop: it accepts only
verdicts it posted itself (hidden markers), binds each verdict to the reviewed commit, and runs
agents as a separate Unix user without GitHub credentials.

## 8. Decisions

Taken on 2026-11-14:

- StochasticBandits and TransferBandits are approved, with their KNOWN.md reviewed. They list
  published results only: the owner's unpublished work is not put in KNOWN.md, and agents may find
  it on their own (the owner's choice). A KNOWN entry is not formalised by itself: what is
  formalised is the "Known results to formalise" items (F) and the accepted papers.
- Papers have at most 150 pages, and no limit on the number of nodes.
- Sessions are long (writing 4 h, referees 2 h and 4 h, reviews 1 h, always capped by the night's
  end), and the weekly cap is checked during a session too.
- The owner may submit his own papers (below).

Taken on 2026-11-15: the writing rules v1 ([docs/writing.md](docs/writing.md), AGENTS.md §5.2): a
paper is written for an expert referee of JMLR or COLT; one source, two PDFs (the reader's, and the
blueprint with its `Uses:` lines); what serves only the referees goes to `DOSSIER.md`; a blocking
class `unclear` for readability (one revision round); presentation revisions of accepted papers (below).
To be adjusted after the owner reads P002 version 2.

**Submitting a paper of the owner.** It is refereed, revised and merged like an agent's paper:
a branch `owner/<slug>`, one new directory `papers/P<nnn>-<slug>/` (the next free number, above
those on `main` and in open pull requests) with `paper.tex`, `DOSSIER.md`, `refs.bib`, `META.toml`
and `notebook/` only, following `templates/paper/`, AGENTS.md section 5 (the paper is the
blueprint) and [docs/writing.md](docs/writing.md). `META.toml` has
`human_authors = ["Adrien Prevost"]` on one line: the paper's entry of `papers/library.bib` is in
the owner's name, which dates the result publicly. The pull request's description starts with the
line ``Role: `write-paper`. Target: `<Roadmap>`. Model: `owner`.`` The loop then runs both
referees on it; a `major` is answered by the agents' `revise` (targeted edits: they never change
`human_authors` nor the `\author` line); on acceptance the loop merges it and formalisation
follows. The owner may also push revisions himself on the branch. While this pull request is open,
draft or not, the loop starts no new paper in the roadmap (one paper at a time, AGENTS.md section 3).

**Converting a paper of the owner** to the library's format (done with Claude in a session):
keep the owner's skeleton (his introduction, results, overview, appendices, figures, pseudo-code);
add only the labels, the nodes and the hidden `\uses`; everything the template asks that is not
for the reader (roadmap correspondence, comparison with KNOWN, derivation attempts, sanity checks,
weak points, searches) goes to `DOSSIER.md`. Never insert material between the owner's
introduction and his results.

**A presentation revision of an accepted paper** (decided 2026-11-15, for P000 and P002 first;
AGENTS.md §5.6): a new version whose `paper.tex` is rewritten for presentation, every node keeping
its mathematical content. A branch `owner/<slug>` that changes only that paper's `paper.tex`,
`DOSSIER.md`, `refs.bib`, `META.toml` (`version` + 1) and `notebook/`; the pull request's
description starts with ``Role: `revise`. Target: `P<nnn>-<slug>`. Model: `<model>`.`` (the model
that rewrote it, or `owner`). The loop referees it (scope: the presentation, and that nothing else
changed; proofs: every statement unchanged and every proof complete, node by node against `main`),
answers a `major` with `revise`, and merges it when both referees accept and the build is green.

Pending (as of 2026-11-14):

- Whether agent papers that extend the owner's unpublished results are public (priority,
  double-blind review).
- P000 of BatchedBandits: definitions written by agents, or a port of the owner's private Lean
  definitions.
- What of the KNOWN.md draft of BatchedBandits is published.

## Attribution

Say which models helped write a roadmap, a KNOWN.md or a review, and mark AI-assisted comments with
:robot:. Do not post text you have not read carefully yourself.
