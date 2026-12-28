#!/usr/bin/env python3
"""The library's metadata, computed from the repository (never written by hand).

    certify.py [--repo DIR] report [--audit FILE] [--out FILE]
        Certification of every paper on the tree (catalogue/certification.md format): level 0-3,
        conditional, re-check passes, badges "used by N" and "audited by a human".
    certify.py [--repo DIR] leanok [--audit FILE] [--base REF]
        papers/<P>/certification.tex for each paper (never committed): the results of paper.tex
        whose frozen statements (attached to them at the freeze, by the first citation of the paper
        in each statement's docstring) are all proved (green "LEAN APPROVED" box), those with only
        some proved, or with a claim that waits for a frozen statement ("k of n" mark), and the
        certification line of the PDF, in plain words, with the coverage (results with frozen
        statements) and the superseded statements. --base (a pull request): a paper whose paper.tex differs from REF is "submitted".
    certify.py [--repo DIR] bib [--check]
        papers/library.bib (keys INC-P<nnn>, with the version): generated, never committed
        (.gitignore); written before compiling a paper. --check: fail if out of date.
    certify.py [--repo DIR] check [--base REF]
        META.toml fields (roadmap: an existing roadmap), depends_on, citations of library papers,
        open questions (\\extends), directions.md; with --base, the version rules and the
        append-only rules against REF (directions.md, catalogue/garden.md, errata and statement
        corrections), and, for each new or changed paper.tex, no KNOWN id (K12) in its prose
        (outside comments, mathematics and \\extends: a heuristic), no "(to be checked)", and a
        DOSSIER.md (AGENTS.md 5.2; errors name the line).
    certify.py [--repo DIR] items ROADMAP [--free] [--prs FILE]
        Items of a roadmap (D, F, C): "<id> open|closed|covered|dropped <detail>". --prs: also the
        pull requests of FILE (lines "open|rejected|set-aside <number> <head sha>"): "taken #N",
        "covered #N rejected", "covered #N set-aside" (AGENTS.md 4.1).
    certify.py [--repo DIR] draw ROADMAP --prs FILE --seed S
        The items a write-paper task may take (AGENTS.md 4.1): "class F0|D|C|busy|none", "offered <the
        items, comma-separated>", "free D=<n> C=<n>"; the class is drawn by random.Random(S).
    certify.py [--repo DIR] items-hash ROADMAP
    certify.py [--repo DIR] dependants
        "<P> <n>": papers depending on each paper (formalisation priority).
    certify.py [--repo DIR] depchecks
        "<D> <P><nnn>v<k>-><v>": dependencies of D revised since D cited them.
    certify.py [--repo DIR] disputed-deps
        "<D> <P>": papers depending on a disputed paper.
    certify.py [--repo DIR] states [--audit FILE]
        one line per paper, for the loop (cmd_states). FILE: the output of `lake exe audit --status`, `-` for
        the standard input
    certify.py [--repo DIR] recheck-needed [--audit FILE]
        "<P> <check> <date>": Lean-verified papers disputed only by an earlier failed re-check
        whose library/statements/paper changed since that re-check; "<P> back-translation labels|whole-paper
        <what>": proved papers whose text changed since the Lean was checked (priority gardening targets).
    certify.py [--repo DIR] add-candidates --paper DIR --report FILE --pr N --head SHA
        Append the open questions the scope referee rated as candidates to
        roadmaps/<R>/directions.md; prints the number of entries added.
    certify.py [--repo DIR] proposal --base REF --head REF
        Check a pull request of propose-roadmap; prints "new <Name> <domain> existing|new" or
        "extension <R>/X<k> <domain> existing".
    certify.py [--repo DIR] approve-roadmap --base REF --text TEXT
        Set the status of the proposal files changed since REF from proposed to approved.
    certify.py [--repo DIR] verify-scripted --kind approved|directions --parent REF --head REF
        Check that a scripted commit of the loop does only what its kind allows.
    certify.py [--repo DIR] dropped-only --base REF --head REF
        Check that the directions.md files changed since REF only gain `Dropped (` lines under
        existing entries (what garden may do), never a new entry.

Rules: AGENTS.md (sections 4, 5, 9), papers/README.md, roadmaps/README.md, catalogue/README.md.
Reads only text files and git objects; never runs anything from the repository. Python 3.11+.
"""
import argparse
import datetime
import hashlib
import os
import random
import re
import subprocess
import sys
import tomllib

REPO_URL = "https://github.com/prevostad/Incognita"
# The re-checks of gardening (AGENTS.md 8). A paper reaches level 3 when each check of LEVEL3_CHECKS
# is confirmed on the whole paper (owner, 2026-12-23): the frozen statements say what the paper
# says, no claim is missing, the numbers hold.
LEAN_CHECKS = ("back-translation", "double-formalisation", "known-cases")
LEVEL3_CHECKS = ("back-translation", "coverage", "numerical")
RECHECK_TYPES = LEAN_CHECKS + ("coverage", "numerical")
GARDEN_CHECKS = RECHECK_TYPES + ("implication", "contradiction", "duplicate", "same-object", "directions")
# The Item of a check of the whole paper in garden.md: "P001", "P001 (50 frozen statements)"; or, of
# what changed since the last pass over the whole paper for the same check, "P001 (since <its Main>)".
WHOLE_PAPER = re.compile(r"^P\d{3}( \(\d+ (active )?frozen statements\))?$")
SINCE = re.compile(r"^P\d{3} \(since ([0-9a-f]{7,40})\)$")
LEVEL_NAMES = {0: "submitted", 1: "accepted", 2: "Lean-verified", 3: "re-verified"}
# Who did the research of a paper (AGENTS.md 5.1, owner 2026-12-02): A the autonomous loop; B1 an
# interactive session with no human content; B2 a session guided by a human; C a session from human
# work; B a session whose subtype was not recorded.
ORIGINS = ("A", "B", "B1", "B2", "C")
PAPER_DIR = re.compile(r"^P(\d{3})-[a-z0-9][a-z0-9-]*$")
DEP_RE = re.compile(r"^P(\d{3})v(\d+):((?:def|ass|lem|prop|thm|cor):[A-Za-z0-9_.:-]+)$")
EXTENDS_ITEM = re.compile(r"^[DFC]\d+(\([a-z0-9]+\))?$")
KNOWN_ID = re.compile(r"\bK[0-9]{1,3}\b")
TO_BE_CHECKED = re.compile(r"\(\s*to be checked\s*\)", re.I)
# Mathematics, blanked before the checks of the prose of a paper (AGENTS.md 5.2).
MATH_ENVS = r"(?:equation|align|alignat|gather|multline|flalign|eqnarray|displaymath|math)\*?"
# Commands whose braced argument is a key, a label or a path, not prose.
KEY_COMMANDS = ("extends", "label", "ref", "eqref", "cref", "Cref", "autoref", "pageref", "nameref",
                "uses", "proves", "cite", "citep", "citet", "citealp", "nocite", "url", "href",
                "hyperref", "hyperlink", "hypertarget", "includegraphics", "input", "include",
                "bibliography", "bibliographystyle", "usepackage", "documentclass")
ITEM_RE = re.compile(r"^\s*- \*\*([DF]\d+)\.")
CLOSED_RE = re.compile(r"(?i)\b(pending owner decision|on hold)\b|(?<![\w-])closed(?![\w-])")
ENTRY_RE = re.compile(r"^## (E|SC|C)(\d+)\b")
PR_LINE = re.compile(r"^(open|rejected|set-aside) ([0-9]+) ([0-9a-f]{40})$")
STATUS_LINE = re.compile(r"^\| Status \| \*\*([a-z]+)\*\*")
ROADMAP_NAME = re.compile(r"^[A-Z][A-Za-z0-9]+$")
# A frozen statement named in an errata or correction entry: (prefix, short name).
STATEMENT_NAME = re.compile(r"\bIncognita\.Statements\.(P\d{3})\.([^\s`(),;]+)")
# Nodes of a paper cited in the docstring of a frozen statement, with an optional part:
# `thm:main`(b); (prop:order), item (c); thm:main (ii).
NODE_LABEL = re.compile(r"\b((?:thm|prop|cor|lem|def|ass|alg):[A-Za-z0-9_.:-]*[A-Za-z0-9_])")
NODE_PART = re.compile(r"^[`)]*\s*(?:,\s*(?:item|part)\s*)?\(([a-z]|[ivx]+)\)")
# The results of a paper (coverage, AGENTS.md 9); the first three are its main results.
RESULT_ENVS = ("theorem", "proposition", "corollary", "lemma")
TEX_LABEL = re.compile(r"^[A-Za-z0-9_.:-]+$")
LEAN_NAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
INC_CITE = re.compile(r"\\[Cc]ite(?:p|t|alp|alt|author|year|yearpar)?\*?(?:\s*\[[^\]]*\])*\s*\{([^}]*)\}")
# The environments of paper.tex: the results, and those that hold none. Any other is refused by check
# (unreadable_results): a "claim" would be a result that Paper.results does not count. Add here a new
# one that holds no result.
OTHER_ENVS = set("""document abstract definition assumption remark example openquestion proof setgoal algorithm algorithm*
    algorithmic appendices enumerate itemize description center quote quotation flushleft flushright minipage multicols tabbing
    tabular tabular* tabularx longtable array table table* threeparttable figure figure* wrapfigure
    subfigure tikzpicture axis semilogxaxis semilogyaxis loglogaxis groupplot scope math displaymath eqnarray eqnarray*
    equation equation* align align* aligned alignat alignat* alignedat flalign flalign* gather gather* gathered multline
    multline* split subequations cases dcases rcases matrix pmatrix pmatrix* bmatrix bmatrix* Bmatrix Bmatrix* vmatrix vmatrix* Vmatrix
    Vmatrix* smallmatrix subtable sidewaystable verbatim lstlisting""".split())
# What else would hide one.
HIDES_RESULTS = (
    (re.compile(r"\\(?:new\w*theorem\w*|declaretheorem|spnewtheorem|(?:re)?newenvironment|\w*DocumentEnvironment)\b"),
     "an environment of its own"),
    (re.compile(r"\\(?:end)?(?:%s)(?![A-Za-z])" % "|".join(RESULT_ENVS)), "an environment written as a command"),
    (re.compile(r"\\(?:input|include|subfile|import|subimport|InputIfFileExists)(?![A-Za-z])"), "a part in another file"),
    (re.compile(r"\\(?:begin|end)(?:\s+\{|\{\s)\s*\w+"), "a space before or in the braces"),
)


class Fail(Exception):
    pass


# ---------------------------------------------------------------- reading the tree
class Tree:
    """The repository at a git ref (ref is not None) or in the working directory (ref None)."""

    def __init__(self, repo, ref=None):
        self.repo = repo
        self.ref = ref

    def git(self, *args, check=True):
        r = subprocess.run(["git", "-C", self.repo, "-c", "core.quotePath=false", *args],
                           capture_output=True, text=True)
        if check and r.returncode != 0:
            raise Fail("git %s: %s" % (" ".join(args), r.stderr.strip()))
        return r.stdout

    def read(self, path):
        if self.ref is None:
            try:
                with open(os.path.join(self.repo, path), encoding="utf-8") as f:
                    return f.read()
            except (FileNotFoundError, IsADirectoryError, NotADirectoryError):
                return None
        r = subprocess.run(["git", "-C", self.repo, "show", "%s:%s" % (self.ref, path)],
                           capture_output=True)
        return r.stdout.decode("utf-8", "replace") if r.returncode == 0 else None

    def ls(self, path):
        if self.ref is None:
            try:
                return sorted(os.listdir(os.path.join(self.repo, path)))
            except (FileNotFoundError, NotADirectoryError):
                return []
        out = self.git("ls-tree", "--name-only", "%s:%s" % (self.ref, path), check=False)
        return sorted(x for x in out.splitlines() if x)

    def exists(self, path):
        return self.read(path) is not None

    def files(self, path):
        """Every file under the directory path, recursively, as paths from the repository root."""
        if self.ref is None:
            out = []
            for root, _dirs, fs in os.walk(os.path.join(self.repo, path)):
                rel = os.path.relpath(root, self.repo).replace(os.sep, "/")
                out += ["%s/%s" % (rel, f) for f in fs]
            return sorted(out)
        out = self.git("ls-tree", "-r", "--name-only", self.ref, "--", path, check=False)
        return sorted(x for x in out.splitlines() if x)


def toml(text, where):
    try:
        return tomllib.loads(text)
    except tomllib.TOMLDecodeError as e:
        raise Fail("%s: invalid TOML (%s)" % (where, e))


def braced(text, start):
    """(content, end): the content of the balanced braces opening at text[start] == '{', and the
    index just after the closing brace."""
    depth, i = 0, start
    while i < len(text):
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1:i], i + 1
        i += 1
    return text[start + 1:], len(text)


def strip_comments(tex):
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in tex.splitlines())


def blank(s):
    """s with every character but the line breaks replaced by a space (line numbers are kept)."""
    return re.sub(r"[^\n]", " ", s)


def braced_args(text, name):
    """[(start, end)] of the contents of the braced arguments of \\name{...} (optional arguments
    [..] and a star skipped)."""
    out = []
    for m in re.finditer(r"\\%s\*?(?:\s*\[[^\]]*\])*\s*\{" % re.escape(name), text):
        content, end = braced(text, m.end() - 1)
        out.append((m.end(), end - 1))
    return out


def extends_of(text):
    """The items of the \\extends{...} of a text: ["D8", "C3"]."""
    items = []
    for a, b in braced_args(text, "extends"):
        items += [x.strip() for x in text[a:b].split(",") if x.strip()]
    return items


def prose(tex):
    """paper.tex with only its prose left, line by line: comments, mathematics and the arguments of
    the commands that hold keys, labels or paths (\\extends, \\cite, \\label...) are blanked. For the
    checks of what never appears in a paper's text (AGENTS.md 5.2); a heuristic."""
    t = strip_comments(tex)
    for pat, flags in ((r"\\begin\{(%s)\}.*?\\end\{\1\}" % MATH_ENVS, re.S), (r"\$\$.*?\$\$", re.S),
                       (r"\\\[.*?\\\]", re.S), (r"\\\(.*?\\\)", re.S),
                       (r"(?<!\\)\$(?:\\.|[^$\\])*\$", re.S)):
        t = re.sub(pat, lambda m: blank(m.group(0)), t, flags=flags)
    for name in KEY_COMMANDS:
        spans = braced_args(t, name)
        for a, b in reversed(spans):
            t = t[:a] + blank(t[a:b]) + t[b:]
    return t


def process_words(tex, where):
    """Errors for what never appears in the text of paper.tex (AGENTS.md 5.2): KNOWN ids (K12) in
    the prose, outside mathematics, comments and \\extends; "(to be checked)" outside comments. Each
    error names the line."""
    errs = []
    lines = tex.splitlines()
    for i, line in enumerate(prose(tex).splitlines()):
        m = KNOWN_ID.search(line)
        if m:
            errs.append("%s:%d: a KNOWN id (%s) in the text of the paper: KNOWN ids go to DOSSIER.md "
                        "(AGENTS.md 5.2): %s" % (where, i + 1, m.group(0), lines[i].strip()[:120]))
    for i, line in enumerate(strip_comments(tex).splitlines()):
        if TO_BE_CHECKED.search(line):
            errs.append("%s:%d: \"(to be checked)\" in the paper: cite only what was read, or weaken the "
                        "citation to \"see also\" or drop it (AGENTS.md 5.2): %s" % (where, i + 1, lines[i].strip()[:120]))
    return errs


class Paper:
    def __init__(self, tree, d):
        self.dir = d
        self.num = PAPER_DIR.match(d).group(1)
        self.prefix = "P" + self.num
        meta_text = tree.read("papers/%s/META.toml" % d)
        self.meta = toml(meta_text, "papers/%s/META.toml" % d) if meta_text is not None else {}
        self.has_meta = meta_text is not None
        self.tex = tree.read("papers/%s/paper.tex" % d) or ""
        self.version = self.meta.get("version", 1)
        self.kind = self.meta.get("kind", "")
        self.roadmap = self.meta.get("roadmap", "")
        self.directions = self.meta.get("directions", [])
        self.depends_on = self.meta.get("depends_on", [])
        self.authors = self.meta.get("authors", [])
        self.human_authors = self.meta.get("human_authors", [])   # a paper of the owner (AGENTS.md 5.1)
        self.keywords = self.meta.get("keywords", [])             # optional search words (site)
        self.withdrawn = tree.exists("papers/%s/withdrawn.md" % d)
        self.errata = tree.read("papers/%s/errata.md" % d) or ""
        self.corrections = tree.read("papers/%s/statement-corrections.md" % d) or ""
        self.audits = tree.read("papers/%s/human-audits.md" % d) or ""

    @property
    def title(self):
        t = strip_comments(self.tex)
        m = re.search(r"\\title\s*(\[[^\]]*\])?\s*\{", t)
        if not m:
            return self.dir
        s = braced(t, m.end() - 1)[0]
        while True:
            k = s.find("\\thanks")
            j = s.find("{", k) if k >= 0 else -1
            if j < 0:
                break
            s = s[:k] + s[braced(s, j)[1]:]
        return " ".join(s.split())

    @property
    def year(self):
        m = re.search(r"\\date\{(\d{4})-\d{2}-\d{2}\}", self.tex)
        return m.group(1) if m else None

    def labels(self):
        return set(re.findall(r"\\label\{([^}]*)\}", strip_comments(self.tex)))

    def results(self):
        """[(environment, label or None)] of the results of paper.tex: its theorem, proposition,
        corollary and lemma environments, each with its first label."""
        out = []
        t = strip_comments(self.tex)
        for m in re.finditer(r"\\begin\{(%s)\}(.*?)\\end\{\1\}" % "|".join(RESULT_ENVS), t, re.S):
            lab = re.search(r"\\label\{([^}]*)\}", m.group(2))
            out.append((m.group(1), lab.group(1).strip() if lab else None))
        return out

    def required_results(self):
        """The results a Lean verification must cover (owner, 2026-12-01: a paper is Lean-verified only
        when all of it is in Lean, lemmas included, even those other results use: each becomes a frozen
        statement of the library that later papers can use). Every theorem, proposition, corollary and
        lemma of the paper; cited results (labels cite:) are not the paper's and are left out. An
        unlabelled result counts, as "(unlabelled <environment>)", and can never be covered."""
        return [lab or "(unlabelled %s)" % env for env, lab in self.results()
                if not (lab and lab.startswith("cite:"))]

    def deps(self):
        """[(prefix, version, label)] of depends_on, bad entries skipped."""
        out = []
        for d in self.depends_on:
            m = DEP_RE.match(d) if isinstance(d, str) else None
            if m:
                out.append(("P" + m.group(1), int(m.group(2)), m.group(3)))
        return out

    def open_questions(self):
        """[(label, title, statement, extends)] of the openquestion environments; extends: the
        roadmap items of its \\extends{...} (printed only in the blueprint build), removed from the
        statement."""
        out = []
        t = strip_comments(self.tex)
        for m in re.finditer(r"\\begin\{openquestion\}(\[[^\]]*\])?(.*?)\\end\{openquestion\}", t, re.S):
            title = (m.group(1) or "[]")[1:-1].strip()
            body = m.group(2)
            lab = re.search(r"\\label\{(oq:[^}]*)\}", body)
            ext = extends_of(body)
            text = re.sub(r"\\label\{[^}]*\}", "", body)
            for a, b in reversed(braced_args(text, "extends")):
                start = text.rfind("\\extends", 0, a)
                text = text[:start] + text[b + 1:]
            out.append((lab.group(1) if lab else None, title, " ".join(text.split()), ext))
        return out


def papers(tree):
    out = []
    for d in tree.ls("papers"):
        if PAPER_DIR.match(d) and tree.exists("papers/%s/META.toml" % d):
            out.append(Paper(tree, d))
    return out


def by_prefix(ps):
    return {p.prefix: p for p in ps}


# ---------------------------------------------------------------- errata and corrections
def entries(text, kinds=("E", "SC")):
    """[(id, revised, resolved, frozen statement or None, lines, statements named on the `Resolved
    by` lines as (prefix, short name))] of a file of entries."""
    out, cur = [], None
    for line in text.splitlines():
        m = ENTRY_RE.match(line)
        if line.startswith("## "):
            if cur:
                out.append(cur)
            cur = None
            if m and m.group(1) in kinds:
                cur = [m.group(1) + m.group(2), False, False, None, [line], []]
            continue
        if cur is None:
            continue
        cur[4].append(line)
        s = re.sub(r"^- ", "", line)
        if s.startswith("Revised in "):
            cur[1] = True
        elif s.startswith("Resolved by "):
            cur[2] = True
            cur[5] += [(m2.group(1), m2.group(2).rstrip("."))
                       for m2 in STATEMENT_NAME.finditer(s.replace("`", ""))]
        elif line.startswith("- Frozen statement:"):
            v = line.split(":", 1)[1].strip().replace("`", "").split()
            cur[3] = v[0] if v else None
    if cur:
        out.append(cur)
    return out


def resolutions(p, locked):
    """{old: (entry, [replacements])} for the resolved entries of the paper that name a frozen
    statement (`- Frozen statement:`). locked: the short names of the paper's frozen statements
    (lock files). Only the replacements named on the `Resolved by` line that are frozen statements
    of the same paper, other than the old one, are kept."""
    out = {}
    for e in entries(p.errata) + entries(p.corrections):
        if not (e[2] and e[3]):
            continue
        old = re.sub(r"^Incognita\.Statements\.[^.]*\.", "", e[3])
        if old not in locked:
            continue
        new = [n for (pp, n) in e[5] if pp == p.prefix and n in locked and n != old]
        prev = out.get(old, (e[0], []))
        out[old] = (prev[0], prev[1] + [n for n in new if n not in prev[1]])
    return out


def superseded(p, locked):
    """{old: new}: the frozen statements of the paper replaced after a resolved entry, each with the
    frozen statement that finally replaces it (papers/README.md). A resolved entry supersedes its
    `- Frozen statement:` only when its `Resolved by` line names another frozen statement of the
    same paper (lock file); chains are followed (v1 -> v2 -> v3) and a cycle supersedes nothing."""
    res = resolutions(p, locked)

    def final(n, seen):
        if n not in res:
            return n
        for r in res[n][1]:
            if r not in seen:
                f = final(r, seen | {n})
                if f:
                    return f
        return None

    out = {}
    for old in res:
        f = final(old, frozenset())
        if f and f != old:
            out[old] = f
    return out


def bad_resolutions(p, locked):
    """[(entry, old)]: resolved entries naming a frozen statement that they do not supersede (their
    `Resolved by` line names no other frozen statement of the paper): that statement still counts."""
    sup = superseded(p, locked)
    return sorted((e, old) for old, (e, _new) in resolutions(p, locked).items() if old not in sup)


def open_errata(p):
    return [e[0] for e in entries(p.errata) if not e[1] and not e[2]]


# The attribution audit of a paper (catalogue/attribution/<prefix>.md, format in catalogue/README.md) says whether
# the sources the paper gives are to be corrected; `revise` adds the second line with the version that does it
# (a source correction, AGENTS.md 5.6; owner, 2026-12-28).
TO_CORRECT = re.compile(r"^Paper to correct: *(.*?) *$", re.M)
CORRECTED_IN = re.compile(r"^Corrected in version ([0-9]+): \S", re.M)


def audit_path(p):
    return "catalogue/attribution/%s.md" % p.prefix


def sources_to_correct(tree, p):
    text = tree.read(audit_path(p)) or ""
    return TO_CORRECT.findall(text) == ["yes"] and not CORRECTED_IN.search(text)


def audit_errors(tree, p, old_tree=None, old=None):
    """The two lines of the attribution audit of p; with the base (old: p there), the version that corrects the
    sources: the next one, whose statements and definitions are those of the base, citations aside. With an
    erratum, open there or added here, the same version may change statements: the referees check it."""
    where, text = audit_path(p), tree.read(audit_path(p))
    if text is None:
        return []
    errs, done = [], CORRECTED_IN.findall(text)
    if TO_CORRECT.findall(text) not in (["yes"], ["no"], ["owner"]):
        errs.append('%s: exactly one line "Paper to correct: yes", "no" or "owner" (catalogue/README.md)' % where)
    if len(re.findall(r"^Corrected in", text, re.M)) != len(done):
        errs.append('%s: write "Corrected in version <k>: <what changed>"' % where)
    if old is None:
        return errs
    before = CORRECTED_IN.findall(old_tree.read(where) or "")
    if done[:len(before)] != before:
        errs.append('%s: a line "Corrected in version" is never changed nor removed' % where)
    new = done[len(before):]
    if not new:
        return errs
    if new != [str(p.version)] or p.version != old.version + 1:
        errs.append('%s: "Corrected in version" names the version of paper.tex that this pull request writes (%d)'
                    % (where, old.version + 1))
    if not open_errata(old) and len(entries(p.errata)) == len(entries(old.errata)):
        def texts(q):   # a cited result (label cite:) may get another source: the referees check it
            return [{k: " ".join(CITATION.sub(" ", v).split()) for k, v in part.items() if not k.startswith("cite:")}
                    for part in statement_texts(q.tex)]
        pairs = list(zip(texts(old), texts(p)))   # results, definitions, macros (a macro that only one side uses: a cited result)
        moved = sorted({k for i, (a, b) in enumerate(pairs) for k in (set(a) & set(b) if i == 2 else set(a) | set(b))
                        if a.get(k) != b.get(k)})
        if moved:
            errs.append("papers/%s/paper.tex: a source correction changes no statement, definition nor macro, citations "
                        "aside (AGENTS.md 5.6): %s. Put the source next to it, not in it" % (p.dir, ", ".join(moved)))
    return errs


def open_corrections(p):
    return [e[0] for e in entries(p.corrections, ("SC",)) if not e[2]]


def waiting_entries(p):
    """[(id, old frozen statement (short name) or None, labels of its `- Node:` line)]: the entries that
    wait for a statements pull request: errata revised but not
    resolved, statement corrections not resolved. Until then a claim of the paper has no correct
    frozen statement: the paper is not Lean-verified and the nodes have no green box (AGENTS.md 9)."""
    out = []
    for e in [e for e in entries(p.errata) if e[1] and not e[2]] + \
             [e for e in entries(p.corrections, ("SC",)) if not e[2]]:
        old = re.sub(r"^Incognita\.Statements\.[^.]*\.", "", e[3]) if e[3] else None
        node = next((x for x in e[4] if x.startswith("- Node:")), "")
        out.append((e[0], old, NODE_LABEL.findall(node)))
    return out


# ---------------------------------------------------------------- Lean status
def lean_status(tree, audit_file):
    """{(prefix, name): open|proved|refuted}, frozen statements (lock files) only."""
    st = {}
    for d in tree.ls("Statements"):
        if re.match(r"^P\d{3}$", d):
            for f in tree.ls("Statements/" + d):
                if f.endswith(".lock"):
                    st[(d, f[:-5])] = "open"
    if audit_file:
        with (sys.stdin if audit_file == "-" else open(audit_file, encoding="utf-8")) as f:
            for line in f:
                w = line.split()
                if len(w) == 3 and w[2] in ("open", "proved", "refuted"):
                    k = re.match(r"^(P\d{3})", w[0])
                    if k:
                        st[(k.group(1), w[1])] = w[2]
    else:
        for f in tree.ls("catalogue/results"):
            m = re.match(r"^(P\d{3})-(.+)\.toml$", f)
            if not m:
                continue
            data = toml(tree.read("catalogue/results/" + f), "catalogue/results/" + f)
            if (m.group(1), m.group(2)) in st:
                st[(m.group(1), m.group(2))] = "refuted" if data.get("status") == "refuted" else "proved"
    return st


def bracket(text, i):
    """The content of the balanced brackets opening at text[i] == '['."""
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "[":
            depth += 1
        elif text[j] == "]":
            depth -= 1
            if depth == 0:
                return text[i + 1:j]
    return text[i + 1:]


def statement_nodes(tree, prefix, name):
    """[(label, part or None)]: the nodes of the paper that the frozen statement
    Incognita.Statements.<prefix>.<name> belongs to, read from its file Statements/<prefix>/<name>.lean
    (added once, reviewed by review-statements at the freeze, never changed after): the labels of the
    first citation of the paper, [INC-<prefix>, ...], in the docstring of the theorem (for example
    "[INC-P000, Theorem `thm:upper`, consistency; Theorem `thm:main`(b)]"), or, without one, in the
    title of the module docstring ("/-! # P000, `thm:upper`: ..."). [] when there is none: the
    statement is then attached to no node (never guessed from the `label` of a proof marker, which
    `prove` writes)."""
    text = tree.read("Statements/%s/%s.lean" % (prefix, name))
    if text is None:
        return []
    out = []

    def take(s):
        for m in NODE_LABEL.finditer(s):
            pm = NODE_PART.match(s[m.end():])
            item = (m.group(1), pm.group(1) if pm else None)
            if item not in out:
                out.append(item)

    m = re.search(r"\b(?:theorem|lemma)\s+(?:Incognita\.Statements\.%s\.)?%s(?![\w'.])"
                  % (prefix, re.escape(name)), text)
    if m:
        k = text.rfind("/--", 0, m.start())
        e = text.find("-/", k) if k >= 0 else -1
        if 0 <= k and 0 <= e < m.start():
            doc = text[k:e]
            c = re.search(r"\[INC-%s\b" % prefix, doc)
            if c:
                take(bracket(doc, c.start()))
    if not out:
        t = re.search(r"/-!\s*#\s*%s\b([^\n]*)" % prefix, text)
        if t:
            take(t.group(1))
    return out


def markers(tree):
    """{(prefix, name): marker dict} of the proof markers."""
    out = {}
    for f in tree.ls("catalogue/results"):
        m = re.match(r"^(P\d{3})-(.+)\.toml$", f)
        if m:
            try:
                out[(m.group(1), m.group(2))] = toml(tree.read("catalogue/results/" + f), f)
            except Fail:
                pass
    return out


# ---------------------------------------------------------------- gardening log
def garden_rows(text):
    """[(date, model, paper prefix, check, outcome, main sha, on the whole paper, item, since the last
    reset)] of the re-check rows of catalogue/garden.md (columns Date | Model | Item | Check | Outcome | Main). A row "since"
    a commit is on the whole paper only when that commit is the one of the last pass over the whole
    paper for the same check (its other parts were examined there); otherwise it is on a part. A row
    `reset` says that the checks of gardening changed: what was confirmed before it counts neither in
    the counter nor for level 3 (a failure is never forgotten)."""
    rows, last, first = [], {}, 0
    for line in (text or "").splitlines():
        if not line.startswith("|"):
            continue
        c = [x.strip().strip("`") for x in line.strip().strip("|").split("|")]
        if len(c) >= 6 and c[3] == "reset":
            last, first = {}, len(rows)
        if len(c) < 6 or c[3] not in RECHECK_TYPES:
            continue
        m = re.match(r"^(P\d{3})", c[2])
        if not m:
            continue
        # The details may contain "|" (a norm, a conditional law): the commit is the last column.
        # The documented format: "confirmed: <details>", "failed: <details>" or "incomplete: SC<n>"
        # (catalogue/README.md); anything else is a check not done.
        o = re.match(r"(confirmed|failed)\b|(incomplete): *sc\d", c[4].strip().lower())
        outcome = (o.group(1) or o.group(2)) if o else ""
        key, since = (m.group(1), c[3]), SINCE.match(c[2])
        whole = bool(WHOLE_PAPER.match(c[2])) or bool(since and same_commit(last.get(key), since.group(1)))
        if whole and outcome:
            last[key] = c[-1]
        rows.append((c[0], c[1], m.group(1), c[3], outcome, c[-1], whole, c[2]))
    return [r + (i >= first,) for i, r in enumerate(rows)]


def same_commit(a, b):
    return bool(a and b) and re.match(r"^[0-9a-f]{7,40}$", a) is not None and (a.startswith(b) or b.startswith(a))


def active_statements(repo, prefix, sha):
    """The number of frozen statements of the paper that count (not superseded) at the commit `sha`;
    None when the commit or the paper is not there."""
    t = Tree(repo, sha)
    p = by_prefix(papers(t)).get(prefix)
    if p is None:
        return None
    locked = {f[:-5] for f in t.ls("Statements/" + prefix) if f.endswith(".lock")}
    return len(locked - set(superseded(p, locked)))


def garden_well_formed(old, new, checks_changed=False, active=lambda prefix, sha: None):
    """The rows a pull request adds to garden.md are read as they are meant (catalogue/README.md). Only a
    change of this script (the owner's) may say that the checks changed. active(prefix, sha): the number of
    statements a check of the whole paper reads (active_statements)."""
    errs, had = [], (old or "").splitlines()
    for line in (new or "").splitlines()[len(trim(had)):]:
        if not line.startswith("|"):
            continue
        c = [x.strip().strip("`") for x in line.strip().strip("|").split("|")]
        where = 'catalogue/garden.md: "%s"' % line[:60]
        if len(c) == 6 and c[3] == "reset" and checks_changed:
            continue
        if len(c) < 6 or c[3] not in GARDEN_CHECKS:
            errs.append("%s: six columns, the fourth one of %s" % (where, ", ".join(GARDEN_CHECKS)))
            continue
        if c[3] not in RECHECK_TYPES:
            continue
        if not re.match(r"^[0-9a-f]{7,40}$", c[-1]):
            errs.append("%s: the last column is the commit of main" % where)
        if not re.match(r"^P\d{3}( [^( ].*[a-z]:[A-Za-z0-9].*| [a-z]+:[A-Za-z0-9].*)?$", c[2]) and not WHOLE_PAPER.match(c[2]):
            row = garden_rows((new or "")[:(new or "").index(line) + len(line)])[-1:] if SINCE.match(c[2]) else []
            if not (row and row[0][6]):
                errs.append('%s: the item is "P001", "P001 <labels>", or "P001 (since <commit>)" with the commit of '
                            'the last pass of this check over the whole paper, below the last row `reset` (none: read '
                            'the whole paper again)' % where)
        if WHOLE_PAPER.match(c[2]) and re.match(r"[0-9a-f]{7,40}$", c[-1]):
            said, n = re.search(r"\((\d+)", c[2]), active(c[2][:4], c[-1])
            if c[3] == "back-translation" and not said and not c[4].startswith("not checked"):
                errs.append('%s: write how many statements were read: "%s (<n> frozen statements)"' % (where, c[2]))
            elif said and int(said.group(1)) != n:
                errs.append("%s: %s has %s frozen statements that count at %s, not %s: a check of a part names its "
                            "labels" % (where, c[2][:4], "no known number of" if n is None else n, c[-1][:12], said.group(1)))
        if c[3] == "back-translation" and c[4].lower().startswith("confirmed") and not any(
                rx.match(c[2]) for rx in (WHOLE_PAPER, SINCE, LABELS_ITEM)):
            errs.append('%s: this item confirms nothing: "%s <label>, <label>" and no other word, for results read in '
                        'full (one read in part: "not checked: <what is left>")' % (where, c[2][:4]))
        if not re.match(r"confirmed\b|failed\b.*\b(E|SC)\d|incomplete: *SC\d|not checked: *\S", c[4]):
            errs.append('%s: the outcome is "confirmed: ...", "failed: ..." with its entry E<k> or SC<n>, '
                        '"incomplete: SC<n>" or "not checked: <why>"' % where)
    return errs


def same_paper(tree, p, sha):
    """paper.tex at the commit `sha` is the current one (the author block aside)."""
    if not re.match(r"^[0-9a-f]{7,40}$", sha or ""):
        return False
    then, now = [(x.read("papers/%s/paper.tex" % p.dir) or "").replace("\r\n", "\n") for x in (Tree(tree.repo, sha), tree)]
    return bool(then) and (then == now or attribution_only(then, now))


def counted_rechecks(tree, p, rows):
    """The counter of AGENTS.md 9: the confirmed re-checks of the current version of the paper, one per
    check type and model."""
    counted = {}
    for r in rows:
        if r[4] == "confirmed" and (r[3], r[1]) not in counted and same_paper(tree, p, r[5]):
            counted[(r[3], r[1])] = r
    return list(counted.values())


def failed_rechecks(rows):
    """The failed re-checks that dispute the paper. A failure is cleared by later confirmed re-checks
    of the same item, of each of its labels in full (in one row or in several) or of the whole paper: for a Lean
    re-check, by any Lean re-check; for coverage and numerical, by the same check only."""
    out = []
    for types in (LEAN_CHECKS, ("coverage",), ("numerical",)):
        open_ = {}   # item: [its row, its labels not confirmed since]
        for r in rows:
            if r[3] not in types:
                continue
            item = r[2] if r[6] else r[7]
            if r[4] == "failed":
                open_[item] = [r, item_labels(item, parts=True)]
            elif r[4] == "confirmed" and r[6]:
                open_ = {}
            elif r[4] == "confirmed":
                open_.pop(item, None)
                for v in open_.values():
                    v[1] -= item_labels(item)
                open_ = {k: v for k, v in open_.items() if v[1]}
        out += [v[0] for v in open_.values()]
    return out


def level3_missing(tree, p, frozen, rows):
    """The checks of LEVEL3_CHECKS still to do: the last one on the whole paper must be confirmed, at a
    commit where paper.tex was the same (the author block aside) and, for the two checks that read
    the frozen statements, where every current one existed."""
    out = []
    for t in LEVEL3_CHECKS:
        last = [r for r in rows if r[3] == t and r[6] and r[4]][-1:]
        ok = bool(last) and last[0][4] == "confirmed" and same_paper(tree, p, last[0][5])
        if ok and t != "numerical":
            ok = {n + ".lock" for n in frozen} <= set(Tree(tree.repo, last[0][5]).ls("Statements/" + p.prefix))
        if not ok:
            out.append(t)
    return out


# ---------------------------------------------------------------- the text since the Lean was checked
# The item of a back-translation that confirms results, definitions...: their labels and nothing else (a word
# more may say that only a part was read: "thm:main (i)", "all but thm:main").
LABELS_ITEM = re.compile(r"^P\d{3} %s(?:(?:,| and|, and) %s)*$" % ((NODE_LABEL.pattern,) * 2))
# Any label (fig:, tab:, rem:... too), and the item of a re-check made of labels only; "parts" allows "(i)", "(a) and (b)"
# after each. An item with other words is one whole ("all but thm:main" is not about thm:main).
ANY_LABEL = r"[a-z]+:[A-Za-z0-9_.:-]*[A-Za-z0-9_]"
ITEM_PARTS = r"(?:(?:-|,| and|, and)? ?\([a-z]{1,5}\))*"


def item_labels(item, parts=False):
    lab = ANY_LABEL + (ITEM_PARTS if parts else "")
    return set(re.findall(ANY_LABEL, item)) if re.match(r"P\d{3} %s(?:(?:,| and|, and) %s)*$" % (lab, lab), item) else {item}


MACRO_RE = re.compile(r"\\(?:(?:re|provide)?(?:new)?command|DeclareRobustCommand|DeclareMathOperator|DeclarePairedDelimiter(?:XPP|X)?"
                      r"|(?:New|Renew|Provide|Declare)DocumentCommand|[gex]?def|let)\*?\s*\{?\s*(\\(?:[A-Za-z@]+|[^A-Za-z\s]))\s*\}?")


MACRO_USE = re.compile(r"\\(?:[A-Za-z@]+|[^A-Za-z\s])")


CITATION = re.compile(r"~?\\[Cc]ite[a-zA-Z]*\*?\s*(?:\[[^\]]*\]\s*)*\{[^}]*\}")


def statement_texts(tex):
    """({label: text of a result}, {label: text of a definition, an assumption or an algorithm}, {macro that
    they use: its definition}) of a paper.tex, without comments, spaces, nor what no reader sees (\\label, \\uses,
    \\lean)."""
    t = strip_comments((tex or "").replace("\r\n", "\n"))
    results, defs, macros = {}, {}, {}
    for m in re.finditer(r"\\begin\{(%s|definition|assumption|algorithm\*?)\}.*?\\end\{\1\}" % "|".join(RESULT_ENVS), t, re.S):
        lab = re.search(r"\\label\{([^}]*)\}", m.group(0))
        body = " ".join(re.sub(r"\\(?:label|uses|lean)\s*\{[^}]*\}", " ", m.group(0)).split())
        into = results if m.group(1) in RESULT_ENVS else defs
        key = lab.group(1).strip() if lab else "(unlabelled_%s)" % m.group(1)
        into[key] = into.get(key, "") + body
    for m in MACRO_RE.finditer(t):
        i = m.end()   # its arguments and its body: [..] {..} #1, or, for \let, the rest of the line
        while i < len(t):
            k = re.compile(r"\s*(?=[\[{])|#\d").match(t, i)
            if not k:
                break
            i = k.end()
            if t[i:i + 1] == "{":
                i = braced(t, i)[1]
                if not re.search("PairedDelimiter|DocumentCommand", m.group(0)):
                    break
            elif t[i:i + 1] == "[":
                i += len(bracket(t, i)) + 2
        if i == m.end():
            i = (t.find("\n", i) + 1 or len(t) + 1) - 1
        macros[m.group(1)] = macros.get(m.group(1), "") + " ".join(t[m.start():i].split())
    used, new = set(), set(MACRO_USE.findall(" ".join([*results.values(), *defs.values()])))
    while new:   # those of the texts above, directly or through another one (not the layout of a table)
        used |= new
        new = {x for k in new for x in MACRO_USE.findall(macros.get(k, ""))} - used
    return results, defs, {k: v for k, v in macros.items() if k in used}


def changed_text(tree, p, nodes, rows):
    """What of paper.tex is no longer as somebody compared it with the Lean (AGENTS.md 9, level 2): its
    results, definitions, assumptions, algorithms and macros. The text of each must be the one it had when
    the frozen statement was frozen (review-statements) or at a later `back-translation` confirmed on the
    whole paper or on its label (also before a row `reset`: it is worth the comparison of the freeze). A result is
    compared through its own statements; the others through every statement of the paper, since any may use
    them; a macro has no label: only the whole paper confirms it. A definition or a macro that is new
    since the freeze changes nothing; the first check that saw it is its reference (a
    result may have been confirmed with it)."""
    path, frozen_at, sha = "papers/%s/paper.tex" % p.dir, {}, None

    def git(*args):
        return subprocess.run(["git", "-C", tree.repo] + list(args), capture_output=True, text=True)

    log = git("log", "--diff-filter=A", "--format=@%H", "--name-only", tree.ref or "HEAD", "--", "Statements/" + p.prefix)
    if log.returncode != 0 or git("rev-parse", "--is-shallow-repository").stdout.strip() != "false":
        return ["(git_history_unknown)"]
    for line in log.stdout.splitlines():
        if line.startswith("@"):
            sha = line[1:]
        elif line.endswith(".lock"):
            frozen_at[line.rsplit("/", 1)[1][:-5]] = sha
    texts, now = {}, statement_texts(p.tex)

    def at(commit):
        if commit not in texts:
            t = Tree(tree.repo, commit)
            texts[commit] = statement_texts(t.read(path)) + (set(t.ls("Statements/" + p.prefix)),)
        return texts[commit]

    checks = [r for r in rows if r[3] == "back-translation" and r[4] == "confirmed" and re.match(r"[0-9a-f]{7,40}$", r[5])]
    named = {}
    for r in checks:
        if not r[6] and LABELS_ITEM.match(r[7]):
            for lab in NODE_LABEL.findall(r[7]):
                named.setdefault(lab, []).append(r[5])

    def compared(n, kind, key):
        there = [r for r in checks if n + ".lock" in at(r[5])[3]]   # the checks since this freeze
        seen = [frozen_at[n]] + [r[5] for r in there if r[6]] + [x for x in named.get(key, []) if n + ".lock" in at(x)[3]]
        if kind and key not in at(frozen_at[n])[kind]:   # new since: its reference is the first check that saw it
            first = [r[5] for r in there if key in at(r[5])[kind]][:1]
            if not first:
                return True
            seen = first + seen[1:]
        return any(at(x)[kind].get(key) == now[kind].get(key) for x in seen)

    used = {n for sts in nodes.values() for n, _part in sts if n in frozen_at}
    out = {lab for lab, sts in nodes.items() for n, _part in sts if n in used and not compared(n, 0, lab)}
    for n in {frozen_at[n]: n for n in used}.values():   # one statement per freeze: the others give the same
        for kind in (1, 2):
            for key in set(at(frozen_at[n])[kind]) | set(now[kind]):
                if (kind == 1 or key in now[2]) and not compared(n, kind, key):
                    out.add(key)
    return sorted(out)


# ---------------------------------------------------------------- referees (merge trailers)
def without_author(tex):
    """paper.tex with its first \\author{...} block (braces balanced, \\thanks included) removed."""
    i = tex.find("\\author{")
    if i < 0:
        return tex
    j, depth = i + len("\\author{"), 1
    while j < len(tex) and depth:
        depth += {"{": 1, "}": -1}.get(tex[j], 0) if tex[j - 1] != "\\" else 0
        j += 1
    return tex[:i] + tex[j:]


def attribution_only(old, new):
    """True if two versions of paper.tex differ only inside the \\author block (an attribution
    correction, AGENTS.md 5.1)."""
    return old is not None and new is not None and old != new and without_author(old) == without_author(new)


def referees(tree, p):
    """"both referees" if the commit that last changed paper.tex was merged by the loop after both
    referees accepted (trailer Incognita-Reviews), "the owner" otherwise, None without git. A commit
    that only corrects the attribution (the \\author block) is skipped: the mathematics the
    referees accepted is unchanged."""
    path = "papers/%s/paper.tex" % p.dir
    r = subprocess.run(["git", "-C", tree.repo, "log", "--format=%H", tree.ref or "HEAD", "--", path],
                       capture_output=True, text=True)
    if r.returncode != 0 or not r.stdout.strip():
        return None

    def show(rev):
        s = subprocess.run(["git", "-C", tree.repo, "show", "%s:%s" % (rev, path)], capture_output=True, text=True)
        return s.stdout if s.returncode == 0 else None

    for sha in r.stdout.split():
        if attribution_only(show(sha + "^"), show(sha)):
            continue
        msg = subprocess.run(["git", "-C", tree.repo, "log", "-1", "--format=%B", sha],
                             capture_output=True, text=True).stdout
        if re.search(r"^Incognita-Reviews: .*referee-scope=accept.*referee-proofs=accept", msg, re.M):
            return "both referees"
        return "the owner"
    return "the owner"


# ---------------------------------------------------------------- certification
class Cert:
    pass


def certify(tree, audit_file=None):
    ps = papers(tree)
    idx = by_prefix(ps)
    st = lean_status(tree, audit_file)
    rows = garden_rows(tree.read("catalogue/garden.md"))
    certs = {}
    for p in ps:
        c = Cert()
        c.paper = p
        locked = {n for (pp, n) in st if pp == p.prefix}
        c.superseded = superseded(p, locked)
        c.bad_resolutions = bad_resolutions(p, locked)
        frozen = {n: s for (pp, n), s in st.items() if pp == p.prefix and n not in c.superseded}
        c.frozen = frozen
        c.frozen_proved = bool(frozen) and all(s == "proved" for s in frozen.values())
        # Nodes (AGENTS.md 9): each result of paper.tex with the frozen statements attached to it
        # at the freeze (statement_nodes); a statement attached to no result is listed apart.
        c.results = p.results()
        result_labels = {lab for _e, lab in c.results if lab}
        c.nodes, c.unattached = {}, []
        for n in sorted(frozen):
            labs = [(lab, part) for lab, part in statement_nodes(tree, p.prefix, n) if lab in result_labels]
            for lab, part in labs:
                c.nodes.setdefault(lab, []).append((n, part))
            if not labs:
                c.unattached.append(n)
        # Level 2 needs the whole paper (owner, 2026-12-01 and 2026-12-23): every frozen statement
        # proved, every result the paper must cover (required_results) with a frozen statement
        # attached, and no entry waiting for a statement (a claim mistranslated or not frozen).
        c.required = p.required_results()
        c.missing = [lab for lab in c.required if lab not in c.nodes]
        c.waiting = waiting_entries(p)
        prows = [r for r in rows if r[2] == p.prefix]
        # And the paper still says what was compared with the Lean (owner, 2026-12-26).
        c.changed = changed_text(tree, p, c.nodes, prows) if c.nodes else []
        c.proved = c.frozen_proved and not c.missing and not c.waiting
        c.verified = c.proved and not c.changed
        now = [r for r in prows if r[8]]
        c.rechecks = counted_rechecks(tree, p, now)
        c.garden = prows
        c.failed_rechecks = failed_rechecks(prows)
        c.recheck_failed = bool(c.failed_rechecks)
        # Level 3: the checks still to do on the whole paper (only read once the paper is at level 2).
        c.level3_missing = level3_missing(tree, p, frozen, now) if c.verified else list(LEVEL3_CHECKS)
        refuted = [n for n, s in frozen.items() if s == "refuted"]
        c.disputed_why = []
        if open_errata(p):
            c.disputed_why.append("errata " + " ".join(open_errata(p)))
        if refuted:
            c.disputed_why.append("refuted " + " ".join(sorted(refuted)))
        if c.recheck_failed:
            c.disputed_why += ["re-check failed (%s, %s)" % (r[3], r[0]) for r in c.failed_rechecks]
        c.referees = referees(tree, p)
        if p.withdrawn:
            c.own = 0
            c.status = "withdrawn"
        elif c.disputed_why:
            c.own = 0
            c.status = "disputed"
        else:
            c.own = 3 if c.verified and not c.level3_missing else 2 if c.verified else 1
            c.status = LEVEL_NAMES[c.own]
        certs[p.prefix] = c
    # Caps by dependencies (a dependency missing from the library caps at 0).
    memo = {}

    def eff(pref, stack=()):
        if pref in memo:
            return memo[pref]
        if pref not in certs or pref in stack:
            return 0
        c = certs[pref]
        v = c.own
        for (dp, _k, _l) in c.paper.deps():
            v = min(v, eff(dp, stack + (pref,)))
        memo[pref] = v
        return v

    for pref, c in certs.items():
        c.level = eff(pref)
        c.conditional = [d for d in c.paper.deps() if eff(d[0]) < 2]
        c.capped = c.level < c.own
        c.used_by = sorted(q.prefix for q in ps if q.prefix != pref and certs[q.prefix].verified
                           and any(d[0] == pref for d in q.deps()))
        c.dependants = sorted(q.prefix for q in ps if any(d[0] == pref for d in q.deps()))
        c.human = []
        for line in c.paper.audits.splitlines():
            m = re.match(r"^- (.+?), (\d{4}-\d{2}-\d{2}), v(\d+)(:.*)?$", line.strip())
            if m:
                c.human.append((m.group(1), m.group(2), int(m.group(3))))
        c.outdated_deps = [(d, idx[d[0]].version) for d in c.paper.deps()
                           if d[0] in idx and idx[d[0]].version > d[1]]
    return ps, certs


def level_text(c):
    if c.status in ("withdrawn", "disputed"):
        return "0 %s (%s)" % (c.status, "; ".join(c.disputed_why) or "withdrawn.md")
    if c.capped:
        return "%d %s (own level %d %s)" % (c.level, "capped" if c.level == 0 else LEVEL_NAMES[c.level] + ", capped",
                                            c.own, LEVEL_NAMES[c.own])
    t = "%d %s" % (c.level, LEVEL_NAMES[c.level])
    if c.level == 1 and c.referees == "the owner":
        t += " (by the owner)"
    return t


def badges(c):
    b = []
    if c.used_by:
        b.append("used by %d (%s)" % (len(c.used_by), ", ".join(c.used_by)))
    for who, date, v in c.human:
        b.append("audited by a human: %s, %s, v%d%s" % (who, date, v,
                 "" if v == c.paper.version else " (current: v%d)" % c.paper.version))
    return "; ".join(b) or "-"


def notes(c):
    n = []
    if c.conditional:
        n.append("conditional on " + ", ".join("%sv%d:%s" % d for d in c.conditional))
    if c.outdated_deps:
        n.append("dependency check pending: " + ", ".join("%sv%d -> v%d" % (d[0], d[1], v) for d, v in c.outdated_deps))
    if c.frozen:
        k = sum(1 for s in c.frozen.values() if s == "proved")
        n.append("%d/%d frozen statements proved" % (k, len(c.frozen)))
        n.append("frozen: " + coverage(c))
        if c.missing:
            n.append("not frozen yet: " + ", ".join(c.missing))
        if c.waiting:
            n.append(waiting_text(c))
        if c.changed:
            n.append(changed_note(c))
        if c.verified and c.level3_missing:
            n.append("still to check for level 3: " + ", ".join(c.level3_missing))
        if c.unattached:
            n.append("attached to no result: " + ", ".join(c.unattached))
    elif c.status != "withdrawn":
        n.append("no frozen statement yet")
    if c.superseded:
        n.append("superseded: " + ", ".join("%s by %s" % (o, r) for o, r in sorted(c.superseded.items())))
    if c.bad_resolutions:
        n.append("resolved without a replacement (still counted): " +
                 ", ".join("%s %s" % (e, o) for e, o in c.bad_resolutions))
    return "; ".join(n) or "-"


def coverage(c):
    """How much of the paper is frozen: "2 of 11 results" (the results it must cover,
    Paper.required_results, with at least one frozen statement attached, superseded ones excluded;
    cited results are not counted)."""
    m = len(c.required)
    return "%d of %d %s" % (m - len(c.missing), m, "result" if m == 1 else "results")


def changed_note(c):
    return "text changed since the Lean was checked: " + ", ".join(c.changed)


def waiting_text(c):
    """"waiting for a frozen statement: SC1 (thm:main), SC2 (lem:tail)"."""
    return "waiting for a frozen statement: " + ", ".join(
        "%s (%s)" % (e, ", ".join(labs)) if labs else e for e, _old, labs in c.waiting)


def node_proved(c, label):
    """(proved, k, n) of a node: its frozen statements [(name, part)] that are proved and say what the
    paper says, their number k, and the number n of statements the node needs. An entry that waits for
    a statement (waiting_entries) counts in n: it replaces the frozen statement it names, or, when it
    names none, adds the missing one. A result whose text changed since the Lean was checked (changed_text)
    counts one more too. The node is proved, with its green box, when k = n."""
    sts = c.nodes.get(label, [])
    wrong = {old for _e, old, _labs in c.waiting if old}
    proved = [(s, part) for s, part in sts if c.frozen.get(s) == "proved" and s not in wrong]
    added = sum(1 for _e, old, labs in c.waiting if label in labs and old not in {s for s, _part in sts})
    return proved, len(proved), len(sts) + added + (label in c.changed)


def proved_results(c):
    """The results the paper must cover (Paper.required_results) that are proved: those with a node
    all of whose statements are (node_proved). The rule of the green box "LEAN APPROVED" of the PDF
    (AGENTS.md 9, cmd_leanok); read by the site's Lean progress bar (scripts/stats.py,
    scripts/site.py)."""
    out = []
    for lab in c.required:
        _proved, k, n = node_proved(c, lab)
        if lab in c.nodes and k == n:
            out.append(lab)
    return out


def cmd_report(args, tree):
    ps, certs = certify(tree, args.audit)
    head = tree.git("rev-parse", tree.ref or "HEAD", check=False).strip()[:12] or "?"
    lines = [
        "# Certification of the library",
        "",
        "Generated by `scripts/certify.py report` (never edited by hand, never committed) on %s, "
        "from `main` at `%s`. Lean status: %s. Rules: AGENTS.md, section 9." % (
            datetime.date.today().isoformat(), head,
            "`lake exe audit --status`" if args.audit else "the proof markers (`catalogue/results/`)"),
        "",
        "Levels: 0 submitted (open pull request), disputed or withdrawn; 1 accepted; 2 Lean-verified "
        "(every claim of every result of the paper frozen, cited results excepted, and every frozen "
        "statement proved); "
        "3 re-verified by gardening (back-translation, coverage and numerical claims confirmed on the whole "
        "paper as it is now). A paper's level is capped by "
        "the levels of the papers it depends on.",
        "",
        "| Paper | Version | Roadmap | Level | Re-checks | Badges | Notes |",
        "|---|---|---|---|---|---|---|",
    ]
    for p in sorted(ps, key=lambda q: q.num):
        c = certs[p.prefix]
        rc = "%d (%s)" % (len(c.rechecks), ", ".join("%s by %s" % (r[3], r[1]) for r in c.rechecks)) if c.rechecks else "0"
        lines.append("| [%s](../papers/%s/) | v%d | %s | %s | %s | %s | %s |" % (
            p.prefix, p.dir, p.version, p.roadmap or "-", level_text(c), rc, badges(c), notes(c)))
    if not ps:
        lines.append("| (no paper on main yet) | | | | | | |")
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


def tex_escape(s):
    return re.sub(r"[#$%&_{}~^\\]", lambda m: {"~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
                                              "\\": r"\textbackslash{}"}.get(m.group(0), "\\" + m.group(0)), s)


def frozen_notes(c):
    """Sentences of the certification line on the frozen statements that no node shows: those
    attached to no result of the paper, and those superseded after a correction."""
    text = ""
    if c.unattached:
        text += " Frozen %s attached to no result of the paper: %s." % (
            "statement" if len(c.unattached) == 1 else "statements", ", ".join(c.unattached))
    if c.superseded:
        text += " Superseded after a correction: %s." % ", ".join(
            "%s (by %s)" % (o, r) for o, r in sorted(c.superseded.items()))
    return text


def plain_certification(c, certs, submitted=False):
    """The certification line of the PDF, in plain words (AGENTS.md 9): "Incognita library, P002
    version 2. Refereed and accepted by two AI referees; not yet formalised in Lean." Badges only
    when there are some. submitted: the paper.tex of a pull request, not accepted yet."""
    p = c.paper
    head = "Incognita library, %s version %d." % (p.prefix, p.version)
    if submitted:
        return head + " Submitted: under refereeing by AI agents, not accepted yet."
    if c.status == "withdrawn":
        return head + " Withdrawn by the owner: do not rely on it."
    if c.status == "disputed":
        return head + " Disputed (%s): it is being corrected; do not rely on it.%s" % (
            "; ".join(c.disputed_why), frozen_notes(c))
    review = {"both referees": "Refereed and accepted by two AI referees",
              "the owner": "Accepted by the owner"}.get(c.referees, "Accepted")
    n = len(c.frozen)
    k = sum(1 for s in c.frozen.values() if s == "proved")
    # "Lean-verified" means the whole paper (owner, 2026-12-01): every result frozen (coverage) and
    # every frozen statement proved; otherwise the line says what is still missing.
    if c.verified:
        lean = "Lean-verified (%s; frozen: %s)" % ("its frozen statement proved" if n == 1
                                                   else "all %d frozen statements proved" % n, coverage(c))
    elif n:
        lean = "being formalised in Lean (%d of %d frozen statements proved; frozen: %s%s%s%s)" % (
            k, n, coverage(c), "; not frozen yet: " + ", ".join(c.missing) if c.missing else "",
            "; " + waiting_text(c) if c.waiting else "", "; " + changed_note(c) if c.changed else "")
    else:
        lean = "not yet formalised in Lean"
    parts = [review, lean]
    if c.rechecks:
        r = len(c.rechecks)
        parts.append("%s %s by gardening" % ("re-verified" if c.own == 3 else "re-checked" if c.verified
                                             else "re-checked on its frozen part",
                                             "once" if r == 1 else "%d times" % r))
    text = "%s %s.%s" % (head, "; ".join(parts), frozen_notes(c))
    if c.conditional:
        deps = []
        for dp in sorted({d[0] for d in c.conditional}):
            cd = certs.get(dp)
            why = ("not in the library" if cd is None else cd.status if cd.status in ("disputed", "withdrawn")
                   else "not yet Lean-verified")
            deps.append("%s (%s)" % (dp, why))
        text += " Conditional on %s." % ", ".join(deps)
    if c.used_by:
        text += " Used by %d Lean-verified %s (%s)." % (len(c.used_by), "paper" if len(c.used_by) == 1 else "papers",
                                                       ", ".join(c.used_by))
    for who, date, v in c.human:
        text += " Audited by a human: %s, %s, version %d%s." % (
            who, date, v, "" if v == p.version else " (now version %d)" % p.version)
    return text


def cmd_leanok(args, tree):
    ps, certs = certify(tree, args.audit)
    mk = markers(tree)
    # With --base (a pull request): a paper whose paper.tex is new or changed is under refereeing.
    bidx = by_prefix(papers(Tree(tree.repo, args.base))) if args.base else None
    for p in ps:
        c = certs[p.prefix]
        out = ["% Generated by scripts/certify.py leanok for the PDF; never committed (.gitignore).",
               "% Never write \\leanok by hand: it comes from here (proof markers checked by the audit)."]
        # A node gets the green box only when every statement it needs is frozen and proved
        # (node_proved); a node with some proved gets the grey mark "k of n" instead.
        for label, sts in sorted(c.nodes.items()):
            if not TEX_LABEL.match(label):
                continue
            proved, k, needed = node_proved(c, label)
            if not proved:
                continue
            names = []
            for n, part in proved:
                proof = mk.get((p.prefix, n), {}).get("proof")
                if not (isinstance(proof, str) and LEAN_NAME.match(proof)):
                    proof = "Incognita.%s.%s" % (p.prefix, n)
                if not LEAN_NAME.match(proof):
                    continue
                names.append(("(%s) " % part if part and k < needed else "") + proof)
            if k == needed:
                out.append("\\incognitaverified{%s}{%s}" % (label, ", ".join(names)))
            else:
                out.append("\\incognitapartial{%s}{%d}{%d}{%s}" % (label, k, needed, ", ".join(names)))
        submitted = bidx is not None and (p.prefix not in bidx or bidx[p.prefix].tex != p.tex)
        line = plain_certification(c, certs, submitted)
        out.append("\\incognitacertification{%s}" % tex_escape(line))
        with open(os.path.join(tree.repo, "papers", p.dir, "certification.tex"), "w", encoding="utf-8") as f:
            f.write("\n".join(out) + "\n")
        print("papers/%s/certification.tex: %s" % (p.dir, line))


# ---------------------------------------------------------------- library.bib
def bib_text(tree):
    out = ["% papers/library.bib: the papers of the Incognita library. Generated by",
           "% `python3 scripts/certify.py bib` from papers/*/META.toml and the titles of papers/*/paper.tex:",
           "% never edit it by hand (CI checks it). Cite a library paper as \\cite[Theorem~2]{INC-P001} and",
           "% record the exact version in META.toml (depends_on = [\"P001v2:thm:main\"]). AGENTS.md, section 5.6.",
           ""]
    for p in sorted(papers(tree), key=lambda q: q.num):
        title = p.title.replace("\n", " ")
        authors = ", ".join(a for a in p.authors if isinstance(a, str)) or "unknown"
        humans = [h for h in p.human_authors if isinstance(h, str) and h.strip()] \
            if isinstance(p.human_authors, list) else []
        if humans:   # a paper of the owner: its human authors; the models only revised it
            author = " and ".join(tex_escape(h.strip()) for h in humans)
            note = "Version %d. Written by %s" % (p.version, tex_escape(", ".join(humans)))
            if p.authors:
                note += "; AI assistance: %s" % tex_escape(authors)
        else:   # a paper of the agents prints as its identifier: "P007 (2026)" (docs/writing.md, Citations)
            author = "{%s}" % p.prefix
            note = "Version %d. Written by Incognita agents (%s)" % (p.version, tex_escape(authors))
        fields = [("author", author), ("title", "{%s}" % title)]
        if p.year:
            fields.append(("year", p.year))
        fields += [("howpublished", "Incognita library, paper \\texttt{%s}" % tex_escape(p.dir)),
                   ("version", str(p.version)),
                   ("note", note),
                   ("url", "%s/tree/main/papers/%s" % (REPO_URL, p.dir))]
        out.append("@misc{INC-%s," % p.prefix)
        for k, v in fields:
            out.append("  %-12s = {%s}," % (k, v))
        out.append("}")
        out.append("")
    return "\n".join(out)


def cmd_bib(args, tree):
    want = bib_text(tree)
    path = os.path.join(tree.repo, "papers", "library.bib")
    have = tree.read("papers/library.bib")
    if args.check:
        if have != want:
            print("papers/library.bib is out of date: run `python3 scripts/certify.py bib` and commit it")
            sys.exit(1)
        print("papers/library.bib is up to date")
        return
    if have != want:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(want)
        print("papers/library.bib written")
    else:
        print("papers/library.bib already up to date")


# ---------------------------------------------------------------- check (CI)
def check_tree(tree, base=None):
    errors = []
    ps = papers(tree)
    idx = by_prefix(ps)
    for d in tree.ls("papers"):
        if d.startswith("P") and tree.read("papers/%s/META.toml" % d) is None and tree.ls("papers/" + d):
            errors.append("papers/%s: no META.toml" % d)
        elif d.startswith("P") and not PAPER_DIR.match(d) and tree.ls("papers/" + d):
            errors.append("papers/%s: a paper directory is P<nnn>-<slug> (lowercase letters, digits, hyphens)" % d)
    nums = {}
    for p in ps:
        w = "papers/%s/META.toml" % p.dir
        nums.setdefault(p.num, []).append(p.dir)
        for k in ("roadmap", "kind", "directions", "authors", "version"):
            if k not in p.meta:
                errors.append("%s: missing field %s" % (w, k))
        extra = set(p.meta) - {"roadmap", "kind", "directions", "authors", "version", "depends_on", "source",
                               "human_authors", "keywords", "origin"}
        if extra:
            errors.append("%s: unknown fields %s" % (w, ", ".join(sorted(extra))))
        if "human_authors" in p.meta and not (isinstance(p.human_authors, list) and p.human_authors
                                              and all(isinstance(h, str) and h.strip() for h in p.human_authors)):
            errors.append("%s: human_authors is a non-empty list of names" % w)
        if "keywords" in p.meta and not (isinstance(p.keywords, list)
                                         and all(isinstance(k, str) and k.strip() for k in p.keywords)):
            errors.append("%s: keywords is a list of non-empty strings" % w)
        if "origin" in p.meta and p.meta.get("origin") not in ORIGINS:
            errors.append("%s: origin is one of %s (AGENTS.md 5.1)" % (w, ", ".join(ORIGINS)))
        if not isinstance(p.version, int) or p.version < 1:
            errors.append("%s: version must be an integer >= 1" % w)
        if p.kind not in ("internal", "external", "definitions"):
            errors.append("%s: kind must be internal, external or definitions" % w)
        if not isinstance(p.roadmap, str) or not ROADMAP_NAME.match(p.roadmap):
            errors.append("%s: roadmap must be the name of a roadmap (letters and digits, starting with a capital)" % w)
        elif tree.read("roadmaps/%s/ROADMAP.md" % p.roadmap) is None:
            errors.append("%s: there is no roadmap roadmaps/%s/" % (w, p.roadmap))
        if not isinstance(p.directions, list) or not all(isinstance(x, str) and re.match(r"^[DFC]\d+$", x) for x in p.directions):
            errors.append("%s: directions is a list of items D<n>, F<n> or C<n>" % w)
        if not isinstance(p.depends_on, list):
            errors.append("%s: depends_on is a list" % w)
            continue
        cited = set()
        for key in INC_CITE.findall(strip_comments(p.tex)):
            for k in key.split(","):
                k = k.strip()
                if k.startswith("INC-"):
                    cited.add(k[4:])
        deps = set()
        for dep in p.depends_on:
            m = DEP_RE.match(dep) if isinstance(dep, str) else None
            if not m:
                errors.append("%s: depends_on entry %r is not P<nnn>v<k>:<label> (label def:, ass:, lem:, prop:, thm: or cor:)" % (w, dep))
                continue
            dp, k, label = "P" + m.group(1), int(m.group(2)), m.group(3)
            deps.add(dp)
            if dp == p.prefix:
                errors.append("%s: a paper does not depend on itself" % w)
            elif dp not in idx:
                errors.append("%s: depends on %s, which is not in the library" % (w, dp))
            else:
                q = idx[dp]
                if k > q.version:
                    errors.append("%s: depends on %sv%d but %s is at version %d" % (w, dp, k, dp, q.version))
                elif k == q.version and label not in q.labels():
                    errors.append("%s: %s has no label %s" % (w, dp, label))
        for dp in sorted(cited - deps):
            errors.append("papers/%s/paper.tex cites INC-%s, which is not in depends_on" % (p.dir, dp))
        for dp in sorted(deps - cited):
            errors.append("papers/%s/paper.tex does not cite INC-%s (in depends_on)" % (p.dir, dp))
        t = strip_comments(p.tex)
        if p.tex and not re.search(r"\\section\*?\{(?:Conclusion and open questions|Open questions)\}", t):
            errors.append("papers/%s/paper.tex: no section \"Conclusion and open questions\" (or \"Open questions\")" % p.dir)
        oqs = p.open_questions()
        if p.kind == "internal" and p.tex and not oqs:
            errors.append("papers/%s/paper.tex: an internal paper states at least one open question (openquestion environment)" % p.dir)
        for lab, _t, _s, ext in oqs:
            if not lab:
                errors.append("papers/%s/paper.tex: an open question without \\label{oq:...}" % p.dir)
            for x in ext:
                if not EXTENDS_ITEM.match(x):
                    errors.append("papers/%s/paper.tex: \\extends{%s} in %s: the items are roadmap items D<n>, F<n> "
                                  "or C<n> (a part may follow: D8(c))" % (p.dir, ", ".join(ext), lab or "an open question"))
                    break
        if re.search(r"\\(leanok|mathlibok)\b", t):
            errors.append("papers/%s/paper.tex: \\leanok and \\mathlibok come from the audit, never from the paper" % p.dir)
        errors += unreadable_results(p)
        if base is None:
            errors += audit_errors(tree, p)
    # Boxes come only from certification.tex (generated): no .tex file of a paper may set them, nor
    # touch the internals of blueprint-macros.sty (only the switch \ifincognita@blueprint is read).
    for d in tree.ls("papers"):
        for f in [x for x in tree.files("papers/" + d) if x.endswith(".tex")]:
            if f.endswith("/certification.tex"):
                continue
            t = strip_comments(tree.read(f) or "")
            if re.search(r"\\incognita(verified|partial|certification)\b", t) or \
                    "incognita@" in t.replace("\\ifincognita@blueprint", ""):
                errors.append("%s: \\incognitaverified, \\incognitapartial, \\incognitacertification and the "
                              "macros incognita@... come from scripts/certify.py (certification.tex), never "
                              "from a paper (only \\ifincognita@blueprint may be read)" % f)
    for n, ds in nums.items():
        if len(ds) > 1:
            errors.append("papers: number %s used by %s" % (n, ", ".join(ds)))
    # Cycles in depends_on.
    graph = {p.prefix: [d[0] for d in p.deps()] for p in ps}
    state = {}

    def visit(v, path):
        state[v] = 1
        for w in graph.get(v, []):
            if state.get(w) == 1:
                errors.append("depends_on: cycle " + " -> ".join(path + [v, w]))
            elif w in graph and not state.get(w):
                visit(w, path + [v])
        state[v] = 2

    for v in graph:
        if not state.get(v):
            visit(v, [])
    # papers/library.bib is generated and never committed (.gitignore): nothing to check here.
    for r in tree.ls("roadmaps"):
        text = tree.read("roadmaps/%s/directions.md" % r)
        if text is not None:
            errors += check_directions(text, "roadmaps/%s/directions.md" % r)
    if base is not None:
        bt = Tree(tree.repo, base)
        bidx = by_prefix(papers(bt))
        for p in ps:
            w = "papers/%s/META.toml" % p.dir
            b = bidx.get(p.prefix)
            errors += audit_errors(tree, p, bt, b)
            # A new or changed paper.tex: what never appears in it, and its DOSSIER.md (AGENTS.md
            # 5.2). Papers that the pull request does not change are not checked again.
            if p.tex and (b is None or b.tex != p.tex):
                errors += reader_rules(tree, p)
            if b is None:
                if p.version != 1:
                    errors.append("%s: a new paper has version 1" % w)
                continue
            if b.dir != p.dir:
                errors.append("papers/%s: renamed from papers/%s" % (p.dir, b.dir))
                continue
            if b.meta.get("human_authors") != p.meta.get("human_authors"):
                # The one exception (owner, 2026-12-01): the owner withdraws his name from a paper he
                # did not write, by an attribution correction: human_authors removed, and paper.tex
                # changed only in its \author block (with the next version). The loop refuses it from
                # an agent (scripts/lib.sh, human_authors_kept).
                withdrawn_name = (b.meta.get("human_authors") and "human_authors" not in p.meta
                                  and attribution_only(b.tex, p.tex))
                if not withdrawn_name:
                    errors.append("%s: human_authors never changes, except its removal by the owner in an "
                                  "attribution correction that changes only the \\author block of paper.tex "
                                  "(AGENTS.md 5.1)" % w)
            changed = b.tex != p.tex
            if changed and p.version != b.version + 1:
                errors.append("%s: paper.tex changed, so version must be %d (now %s)" % (w, b.version + 1, p.version))
            if not changed and p.version != b.version:
                errors.append("%s: version changes only with a new paper.tex (keep %d)" % (w, b.version))
        for r in tree.ls("roadmaps"):
            old = bt.read("roadmaps/%s/directions.md" % r)
            new = tree.read("roadmaps/%s/directions.md" % r)
            if old is not None:
                errors += directions_append_only(old, new, "roadmaps/%s/directions.md" % r)
        # The gardening log: rows are only appended.
        old = bt.read("catalogue/garden.md")
        if old is not None:
            errors += lines_append_only(old, tree.read("catalogue/garden.md"), "catalogue/garden.md")
            errors += garden_well_formed(old, tree.read("catalogue/garden.md"), bt.read("scripts/certify.py")
                                         != tree.read("scripts/certify.py"),
                                         lambda prefix, sha: active_statements(tree.repo, prefix, sha))
        # Errata and statement corrections: entries never edited, renumbered or deleted; under an
        # entry, only the lines of later roles (`Revised in …`, `Resolved by …`).
        for d in bt.ls("papers"):
            for f in ("errata.md", "statement-corrections.md"):
                old = bt.read("papers/%s/%s" % (d, f))
                if old is not None:
                    errors += entries_append_only(old, tree.read("papers/%s/%s" % (d, f)), "papers/%s/%s" % (d, f))
        for p in ps:
            b = bidx.get(p.prefix)
            for f, kind in (("errata.md", "E"), ("statement-corrections.md", "SC")):
                where = "papers/%s/%s" % (p.dir, f)
                errors += entries_well_formed(tree, p, bt.read(where) or "", tree.read(where) or "", kind, where,
                                              b is None or b.tex != p.tex)
    # Sub-roadmaps: the parent exists, has the same domain, and the tree has no cycle.
    for r in tree.ls("roadmaps"):
        text = tree.read("roadmaps/%s/ROADMAP.md" % r)
        par = roadmap_parent(text)
        if text is None or par is None:
            continue
        ptext = tree.read("roadmaps/%s/ROADMAP.md" % par)
        if ptext is None:
            errors.append("roadmaps/%s/ROADMAP.md: the parent roadmap %s does not exist" % (r, par))
        elif roadmap_domain(ptext) != roadmap_domain(text):
            errors.append("roadmaps/%s/ROADMAP.md: the parent %s has another domain" % (r, par))
        seen, cur = {r}, par
        while cur:
            if cur in seen:
                errors.append("roadmaps/%s/ROADMAP.md: the Parent lines form a cycle" % r)
                break
            seen.add(cur)
            cur = roadmap_parent(tree.read("roadmaps/%s/ROADMAP.md" % cur))
    return errors


def unreadable_results(p):
    """Results of paper.tex that Paper.results would not count, or would take for cited ones: the paper
    would be Lean-verified without them (AGENTS.md 9). Refused, never skipped."""
    where, t = "papers/%s/paper.tex" % p.dir, strip_comments(p.tex)
    bad = [(m.group(0), what) for rx, what in HIDES_RESULTS for m in [rx.search(t)] if m]
    bad += [("\\begin{%s}" % e, "an environment that is not in the list of certify.py (OTHER_ENVS, the owner's)")
            for e in sorted(set(re.findall(r"\\begin\{([^}]*)\}", t)) - set(RESULT_ENVS) - OTHER_ENVS)]
    for m in re.finditer(r"\\(?:usepackage|RequirePackage)\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", t):
        if any("/" in x and not re.match(r"\.\./\.\./templates/paper/[\w-]+$", x.strip()) for x in m.group(1).split(",")):
            bad.append((m.group(0), "a package of its own"))
    n = [len(re.findall(r"\\%s\{(?:%s)\}" % (b, "|".join(RESULT_ENVS)), t)) for b in ("begin", "end")]
    if n != [len(p.results())] * 2:
        bad.append(("%d \\begin, %d \\end" % tuple(n), "%d results read: one is nested in another or hidden in a macro"
                    % len(p.results())))
    errs = ['%s: "%s": %s: certify.py would not count its results. Use the environments of '
            "blueprint-macros.sty, in paper.tex itself" % (where, a, what) for a, what in bad]
    # A cited result (label cite:) cites its source and has no proof here (AGENTS.md 5.2).
    proof = r"\\begin\{proof\}\s*(?:\[((?:[^\[\]]|\[[^\]]*\])*)\])?((?:\s*\\(?:uses|proves|label)\{[^}]*\})*)"
    for m in re.finditer(r"\\begin\{(%s)\}(.*?)\\end\{\1\}\s*(?:%s)?" % ("|".join(RESULT_ENVS), proof), t, re.S):
        lab = re.search(r"\\label\{\s*(cite:[^}]*?)\s*\}", m.group(2))
        if lab and not re.search(r"\\[Cc]ite", m.group(2)):
            errs.append("%s: %s is a cited result (label cite:) without a citation" % (where, lab.group(1)))
        if lab and "\\begin{proof}" in m.group(0) and not re.search(r"ref\*?\{|\\proves\{", (m.group(3) or "") + (m.group(4) or "")):
            errs.append("%s: %s is proved here: it is a result of the paper, not a cited one (label cite:); the proof of "
                        "another result begins with \\proves{<label>}" % (where, lab.group(1)))
    for m in re.finditer(proof, t):
        of = re.findall(r"\\proves\{([^}]*)\}", m.group(2)) or re.findall(r"ref\*?\{([^}]*)\}", m.group(1) or "")
        if of and all(x.strip().startswith("cite:") for x in of):
            errs.append("%s: %s is proved here: it is a result of the paper, not a cited one (label cite:)" % (where, of[0]))
    return errs


def reader_rules(tree, p):
    """The rules a new or changed paper.tex must follow (AGENTS.md 5.2): no KNOWN id and no "(to be
    checked)" in its text, and a DOSSIER.md next to it."""
    errs = process_words(p.tex, "papers/%s/paper.tex" % p.dir)
    if (tree.read("papers/%s/DOSSIER.md" % p.dir) or "").strip() == "":
        errs.append("papers/%s: no DOSSIER.md (the roadmap correspondence, closest known, sanity checks, "
                    "weak points and searches; from templates/paper/DOSSIER.md, AGENTS.md 5.2)" % p.dir)
    return errs


def trim(lines):
    while lines and not lines[-1].strip():
        lines = lines[:-1]
    return lines


def lines_append_only(old, new, where):
    """Every line of old stays, in order, at the start of new (lines are only appended)."""
    if new is None:
        return ["%s: deleted (it is append-only)" % where]
    o, n = trim(old.splitlines()), new.splitlines()
    if n[:len(o)] != o:
        return ["%s: existing lines were changed or removed (it is append-only)" % where]
    return []


def entries_well_formed(tree, p, old, new, kind, where, new_version):
    """The entries a pull request adds, revises or resolves can be read by the certification and by the loop,
    and are closed by what they ask for (papers/README.md): a heading `## <kind><n> (…` with a number of its own, a
    line `- Node:` whose labels are in paper.tex, one frozen statement of the paper at most on
    `- Frozen statement:`; a `Revised in` line comes with a new paper.tex (new_version); a `Resolved by`
    line names a frozen statement on the result it is about or, for an erratum already revised, `the
    version of <date>`. What cannot be read is refused, never skipped."""
    errs, had = [], set(old.splitlines())
    was, ids = [e[0] for e in entries(old, (kind,))], [e[0] for e in entries(new, (kind,))]
    for i in sorted(set(ids)):   # two pull requests that took the same number
        if ids.count(i) > max(1, was.count(i)):
            errs.append("%s: %s is used twice: take the next free number" % (where, i))
    head = True   # before the first entry: a title and a text, no entry in disguise
    for line in new.splitlines():
        entry = re.match(r"^## %s\d+ \(" % kind, line)
        head = head and not entry
        if line in had or entry:
            continue
        name = r"(e|sc|erratum|correction|statement correction)\s*\d"
        if re.match(r"^\s*##(?!#)", line) or re.match(r"(?i)^\s*#+\s*" + name, line) or \
                re.match(r"(?i)^[\s*_>-]*(e|sc)\s?\d+\b[\s*_:.]*\(\d{4}-", line) or \
                head and re.match(r"(?i)^[\s*_>-]*" + name, line):
            errs.append('%s: "%s" is not an entry: write "## %s<n> (<date>, <role>, <model>)"' % (where, line[:40], kind))
    locked = {f[:-5] for f in tree.ls("Statements/" + p.prefix) if f.endswith(".lock")}
    full = "Incognita.Statements.%s." % p.prefix

    results = {lab for _env, lab in p.results() if lab}

    def nodes(names):   # the results of the paper that these frozen statements are on
        return {lab for n in names for lab, _part in statement_nodes(tree, p.prefix, n)} & results

    before = {e[0]: e for e in entries(old, (kind,))}
    for e in entries(new, (kind,)):
        was_revised, was_named = (before[e[0]][1], before[e[0]][5] if before[e[0]][2] else None) if e[0] in before \
            else (False, None)
        node = next((x for x in e[4] if x.startswith("- Node:")), "")
        labels = NODE_LABEL.findall(node)
        replaced = [x.split(":", 1)[1].strip().replace("`", "") for x in e[4] if x.startswith("- Frozen statement:")]
        if e[0] not in before:
            for lab in labels:
                if "\\label{%s}" % lab not in p.tex:
                    errs.append("%s: %s: no label %s in paper.tex" % (where, e[0], lab))
            if kind == "SC" and not labels:   # an erratum may be about a remark or a sentence
                errs.append('%s: %s needs a line "- Node: <label>" with a label of paper.tex' % (where, e[0]))
            if len(replaced) > 1 or any(not r.startswith(full) or r[len(full):] not in locked for r in replaced):
                errs.append('%s: %s: "- Frozen statement:" names one frozen statement of the paper, %s<name>, and '
                            "nothing else (one entry per statement)" % (where, e[0], full))
        if e[1] and not was_revised and not new_version:
            errs.append('%s: %s: "Revised in" without a new version of paper.tex' % (where, e[0]))
        if not e[2] or was_named == e[5]:
            continue
        by_version = any(re.sub(r"^- ", "", x).startswith("Resolved by the version of ") for x in e[4])
        if kind == "E" and not e[1]:
            errs.append('%s: %s is resolved but not revised: a "Revised in" line comes first (revise)' % (where, e[0]))
        others = [(prefix, n) for prefix, n in e[5] if "Incognita.Statements.%s.%s" % (prefix, n) != e[3]]
        if kind == "E" and by_version and not (e[3] and others):   # a name in passing replaces nothing
            continue
        named = [n for prefix, n in others if prefix == p.prefix and n in locked]
        about = nodes(named)
        if not named:
            errs.append('%s: %s: "Resolved by" names no frozen statement of the paper (but the one to replace)' % (where, e[0]))
        elif not about and (nodes([e[3].removeprefix(full)]) if e[3] else set(labels) & results):
            errs.append('%s: %s: the statements on "Resolved by" are on no result of paper.tex' % (where, e[0]))
        elif about:   # on the result they replace, else on a node of the entry (a definition, or a label that is gone, says nothing)
            due = nodes([e[3].removeprefix(full)]) if e[3] else set()
            lost = due - about or (set() if due or about & set(labels) else set(labels) & results)
            if lost:
                errs.append('%s: %s: the statements on "Resolved by" are on %s, not on %s: name all the statements that '
                            "replace it, or freeze one whose docstring cites that result"
                            % (where, e[0], ", ".join(sorted(about)), ", ".join(sorted(lost))))
    return errs


def entries_append_only(old, new, where):
    """Errata (E<k>) and statement corrections (SC<n>): the text before the first entry and every
    entry stay; new entries come after the old ones; under an old entry, only lines starting with
    `Revised in` or `Resolved by` (possibly as list items) may be added."""
    if new is None:
        return ["%s: deleted (entries are never deleted)" % where]

    def split(text):
        head, ents, cur = [], [], None
        for line in text.splitlines():
            m = ENTRY_RE.match(line)
            if m and m.group(1) in ("E", "SC"):
                cur = [m.group(1) + m.group(2), [line]]
                ents.append(cur)
            elif cur is None:
                head.append(line)
            else:
                cur[1].append(line)
        return head, ents

    errs = []
    oh, oe = split(old)
    nh, ne = split(new)
    if trim(oh) != trim(nh)[:len(trim(oh))] or (oe and trim(nh) != trim(oh)):
        errs.append("%s: the text before the entries was changed" % where)
    if [e[0] for e in ne[:len(oe)]] != [e[0] for e in oe]:
        errs.append("%s: entries were removed, renumbered or reordered" % where)
        return errs
    for (eid, ol), (_, nl) in zip(oe, ne):
        ol = trim(ol)
        if nl[:len(ol)] != ol:
            errs.append("%s: %s was edited (only lines may be added under an entry)" % (where, eid))
            continue
        for line in nl[len(ol):]:
            s = re.sub(r"^- ", "", line.strip())
            if line.strip() and not (s.startswith("Revised in ") or s.startswith("Resolved by ")):
                errs.append("%s: under %s, only a line \"Revised in …\" or \"Resolved by …\" may be added" % (where, eid))
                break
    return errs


def direction_entries(text):
    """{C-id: [lines]} in file order (an OrderedDict by construction)."""
    out, cur = {}, None
    for line in text.splitlines():
        if line.startswith("## "):
            m = re.match(r"^## (C\d+) ", line)
            cur = m.group(1) if m else None
            if cur:
                out[cur] = [line]
            continue
        if cur:
            out[cur].append(line)
    return out


def check_directions(text, where):
    errs = []
    ids = [int(k[1:]) for k in direction_entries(text)]
    if ids != list(range(1, len(ids) + 1)):
        errs.append("%s: entries must be C1, C2, ... in order (got %s)" % (where, ", ".join("C%d" % i for i in ids)))
    for k, lines in direction_entries(text).items():
        body = "\n".join(lines)
        for f in ("- Statement:", "- Source:", "- Rating:"):
            if f not in body:
                errs.append("%s: %s has no line %s" % (where, k, f))
    return errs


def directions_append_only(old, new, where):
    errs = []
    if new is None:
        return ["%s: deleted (entries are never deleted)" % where]
    o, n = direction_entries(old), direction_entries(new)
    if list(n)[:len(o)] != list(o):
        errs.append("%s: entries were removed or reordered" % where)
    for k, lines in o.items():
        nl = n.get(k, [])
        while lines and not lines[-1].strip():
            lines = lines[:-1]
        if nl[:len(lines)] != lines:
            errs.append("%s: %s was edited (only lines may be added under an entry)" % (where, k))
        for line in nl[len(lines):]:
            if line.strip() and not line.startswith("Dropped ("):
                errs.append("%s: under %s, only a line \"Dropped (<date>, <role>, <model>): <reason>\" may be added" % (where, k))
    return errs


def cmd_check(args, tree):
    errors = check_tree(tree, args.base)
    for e in errors:
        print("error: " + e)
    if errors:
        sys.exit(1)
    print("library metadata: ok (%d papers)" % len(papers(tree)))


# ---------------------------------------------------------------- roadmap items
def roadmap_status(text):
    for line in (text or "").splitlines():
        m = STATUS_LINE.match(line)
        if m:
            return m.group(1)
    return None


def roadmap_domain(text):
    for line in (text or "").splitlines():
        m = re.match(r"^\| Domain \| `?([a-z0-9-]+)`?", line)
        if m:
            return m.group(1)
    return None


def roadmap_parent(text):
    """The parent roadmap of a sub-roadmap (`| Parent | [Name](...) ... |`), or None. Navigation only
    (owner, 2026-11-30): a sub-roadmap keeps its own conventions, KNOWN.md and setting paper."""
    for line in (text or "").splitlines():
        m = re.match(r"^\| Parent \| \[?`?([A-Z][A-Za-z0-9]*)", line)
        if m:
            return m.group(1)
    return None


def doc_items(text):
    """[(id, closed?)] of the D and F items of a roadmap or an extension."""
    out, cur, buf = [], None, []
    for line in text.splitlines():
        m = ITEM_RE.match(line)
        if m or line.startswith("#") or (cur and re.match(r"^\s*- ", line)):
            if cur:
                out.append((cur, bool(CLOSED_RE.search(" ".join(buf)))))
            cur, buf = (m.group(1), [line]) if m else (None, [])
            continue
        if cur:
            buf.append(line)
    if cur:
        out.append((cur, bool(CLOSED_RE.search(" ".join(buf)))))
    return out


def extensions(tree, r):
    out = []
    for f in tree.ls("roadmaps/%s/extensions" % r):
        m = re.match(r"^X(\d+)\.md$", f)
        if m:
            text = tree.read("roadmaps/%s/extensions/%s" % (r, f)) or ""
            out.append((int(m.group(1)), roadmap_status(text), text))
    return sorted(out)


def read_prs(path):
    """[(state, number, head)] of a file of lines "open|rejected|set-aside <number> <head sha>"."""
    out = []
    with open(path, encoding="utf-8") as f:
        for k, line in enumerate(f, 1):
            if not line.strip():
                continue
            m = PR_LINE.match(line.strip())
            if not m:
                raise Fail("%s:%d: not a line \"open|rejected|set-aside <number> <head sha>\"" % (path, k))
            out.append((m.group(1), int(m.group(2)), m.group(3)))
    return out


def pr_papers(tree, prs, r):
    """[(state, number, paper)]: the papers of the roadmap r at the head of each pull request that
    are not on main (tree): a pull request that revises a paper of main serves no new item. A
    META.toml that cannot be read is skipped with a warning (one broken head never stops the
    writers of a roadmap)."""
    on_main = set(tree.ls("papers"))
    out = []
    for state, n, sha in prs:
        head = Tree(tree.repo, sha)
        if head.git("cat-file", "-t", sha, check=False).strip() != "commit":
            raise Fail("pull request #%d: %s is not a commit of the repository" % (n, sha))
        for d in head.ls("papers"):
            if d in on_main or not PAPER_DIR.match(d) or not head.exists("papers/%s/META.toml" % d):
                continue
            try:
                p = Paper(head, d)
            except Fail as e:
                print("warning: pull request #%d: %s; its items are not counted" % (n, e), file=sys.stderr)
                continue
            if p.roadmap == r and isinstance(p.directions, list):
                out.append((state, n, p))
    return out


def items(tree, r, prs=None):
    """[(id, state, detail)]: state open, closed, covered (detail: the papers), dropped. With prs
    (read_prs), the pull requests too (AGENTS.md 4.1): taken (detail "#N": an open pull request
    serves it), covered ("#N rejected" or "#N set-aside": a rejected paper or a set-aside draft
    serves this D or C item). Without prs, main only."""
    if not ROADMAP_NAME.match(r or ""):
        raise Fail("bad roadmap name %r" % r)
    text = tree.read("roadmaps/%s/ROADMAP.md" % r)
    if text is None:
        raise Fail("no roadmap %s" % r)
    found = [(i, "closed" if c else "open", "") for i, c in doc_items(text)]
    for k, status, et in extensions(tree, r):
        for i, c in doc_items(et):
            if i.startswith("D"):
                found.append((i, "closed" if c or status != "approved" else "open",
                              "" if status == "approved" else "extension X%d %s" % (k, status)))
    for k, lines in direction_entries(tree.read("roadmaps/%s/directions.md" % r) or "").items():
        dropped = any(x.startswith("Dropped (") for x in lines)
        found.append((k, "dropped" if dropped else "open", ""))
    served = {}
    for p in papers(tree):
        if p.roadmap == r:
            for i in p.directions:
                served.setdefault(i, []).append(p.prefix)
    by_pr = {}
    for state, n, p in pr_papers(tree, prs or [], r):
        for i in p.directions:
            # A rejected paper or a set-aside draft covers its D and C items; its F items, and every
            # item of a `definitions` paper, stay open (AGENTS.md 3 and 5.4): a roadmap needs its
            # setting paper.
            if not isinstance(i, str) or state != "open" and (
                    p.kind == "definitions" or not i.startswith(("D", "C"))):
                continue
            by_pr.setdefault(i, []).append((state, n))
    out = []
    for i, s, d in found:
        if s == "open" and i in served:
            out.append((i, "covered", " ".join(served[i])))
        elif s == "open" and i in by_pr:
            taken = ["#%d" % n for st, n in by_pr[i] if st == "open"]
            if taken:
                out.append((i, "taken", " ".join(taken)))
            else:
                out.append((i, "covered", " ".join("#%d %s" % (n, st) for st, n in by_pr[i])))
        else:
            out.append((i, s, d))
    return out


def cmd_items(args, tree):
    for i, s, d in items(tree, args.roadmap, read_prs(args.prs) if args.prs else None):
        if args.free and s != "open":
            continue
        print(("%s %s %s" % (i, s, d)).rstrip())


def cmd_items_hash(args, tree):
    ids = sorted("%s:%s" % (i, s if s in ("closed", "dropped") else "") for i, s, _ in items(tree, args.roadmap))
    print(hashlib.sha256("\n".join(ids).encode()).hexdigest()[:16])


def interest(lines):
    """The interest the scope referee gave a candidate direction (its line `- Rating: interest …`)."""
    for line in lines:
        m = re.match(r"^- Rating: interest ([a-z]+)", line)
        if m:
            return m.group(1)
    return None


def draw_class(dl, cl, seed):
    """D or C with probability 1/2 (random.Random(seed): the same seed, the same class), the other
    class when one has no free item, "none" when neither has one."""
    if dl and cl:
        return "D" if random.Random(seed).random() < 0.5 else "C"
    return "D" if dl else "C" if cl else "none"


def draw(tree, r, prs, seed):
    """(class, offered, free D, free C): the items a writer may take (AGENTS.md 4.1; owner,
    2026-12-04, 2026-12-05 and 2026-12-07). F0 alone until a paper on main serves it; otherwise
    every free item of the class D or C (draw_class), candidates rated high first. An F item other
    than F0 is never offered (roadmaps/README.md, item 6). No writer: "busy" while an open pull
    request takes F0, or a D or C item when neither class has a free one (not exhausted: the item
    is free again if the pull request closes without serving it, which items-hash does not see);
    else "none" (the roadmap is exhausted)."""
    its = items(tree, r, prs)
    state = {i: s for i, s, _ in its}
    dl = [i for i, s, _ in its if i.startswith("D") and s == "open"]
    entries = direction_entries(tree.read("roadmaps/%s/directions.md" % r) or "")
    rank = {"high": 0, "medium": 1}
    cs = sorted(((i, interest(entries.get(i, []))) for i, s, _ in its if i.startswith("C") and s == "open"),
                key=lambda x: rank.get(x[1], 2))
    cl = ["%s (%s)" % (i, v or "interest not rated") for i, v in cs]
    if state.get("F0") == "open":
        return "F0", ["F0"], len(dl), len(cl)
    if state.get("F0") == "taken":   # F0 alone until a paper on main serves it
        return "busy", [], len(dl), len(cl)
    cls = draw_class(dl, cl, seed)
    if cls == "none" and any(s == "taken" for i, s in state.items() if i[0] in "DC"):
        cls = "busy"
    return cls, {"D": dl, "C": cl}.get(cls, []), len(dl), len(cl)


def cmd_draw(args, tree):
    cls, offered, nd, nc = draw(tree, args.roadmap, read_prs(args.prs), args.seed)
    print("class %s" % cls)
    print(("offered %s" % ", ".join(offered)).rstrip())
    print("free D=%d C=%d" % (nd, nc))


def cmd_states(args, tree):
    """One line per paper (not withdrawn), what the loop needs to choose its tasks (state_of in scripts/lib.sh):
    `<paper dir> <statements> <level2> <disputed> <to-freeze> <missing> <sources>`, each list comma-separated, `-`
    when empty.
    - statements: `none` (no frozen statement); else, for those not superseded, `open` (one is still
      open: prove has work), `settled` (none open, one refuted) or `proved`;
    - level2: `yes` or `no`: Lean-verified (AGENTS.md 9), whatever disputes the paper besides;
    - disputed: the errata neither revised nor resolved (revise);
    - to-freeze: the entries that wait for a statements pull request (waiting_entries);
    - missing: the results that have no frozen statement yet (Paper.required_results);
    - sources: `yes` when its attribution audit asks for a source correction not done yet (revise)."""
    _ps, certs = certify(tree, args.audit)

    def show(items):
        return ",".join(x.replace(" ", "_") for x in items) or "-"

    for c in sorted(certs.values(), key=lambda x: x.paper.num):
        p, st = c.paper, set(c.frozen.values())
        if p.withdrawn:
            continue
        state = "none" if not st else "open" if "open" in st else "settled" if "refuted" in st else "proved"
        print(p.dir, state, "yes" if c.verified else "no", show(open_errata(p)), show(e[0] for e in c.waiting),
              show(c.missing), "yes" if sources_to_correct(tree, p) else "-")


# ---------------------------------------------------------------- dependencies
def cmd_dependants(args, tree):
    ps = papers(tree)
    for p in sorted(ps, key=lambda q: q.num):
        n = sum(1 for q in ps if any(d[0] == p.prefix for d in q.deps()))
        print("%s %d" % (p.dir, n))


def cmd_depchecks(args, tree):
    ps = papers(tree)
    idx = by_prefix(ps)
    for p in sorted(ps, key=lambda q: q.num):
        if p.withdrawn:
            continue
        for dp, k, _label in p.deps():
            if dp in idx and idx[dp].version > k:
                print("%s %sv%d->v%d" % (p.dir, dp, k, idx[dp].version))


def cmd_disputed_deps(args, tree):
    ps, certs = certify(tree, args.audit)
    for p in sorted(ps, key=lambda q: q.num):
        for dp, k, _l in p.deps():
            c = certs.get(dp)
            if c is None or c.status in ("disputed", "withdrawn"):
                print("%s %s %s" % (p.dir, dp, c.status if c else "missing"))


def _tree_oid(repo, ref, path):
    r = subprocess.run(["git", "-C", repo, "rev-parse", "--verify", "-q", "%s:%s" % (ref, path)],
                       capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else None


def _changed_since_recheck(tree, sha, p, paths=("Incognita",)):
    """True when Incognita/, Statements/<P>/ or papers/<dir>/ changed since `sha` (or `sha` is unknown)."""
    if not re.match(r"^[0-9a-f]{7,40}$", sha or ""):
        return True
    r = subprocess.run(["git", "-C", tree.repo, "rev-parse", "--verify", "-q", "%s^{commit}" % sha],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return True
    cur = tree.ref or "HEAD"
    paths += ("Statements/" + p.prefix, "papers/" + p.dir)
    return any(_tree_oid(tree.repo, sha, path) != _tree_oid(tree.repo, cur, path) for path in paths)


def cmd_recheck_needed(args, tree):
    """The papers that only gardening keeps from being Lean-verified, `<paper dir> <check> <date>`, or `<paper dir> <check>
    labels|whole-paper <what changed>`, by number of dependants descending, then oldest first (the loop asks each of these
    lines RECHECK_ASKS times a night at most: a check that settles nothing is not redone without end):
    - disputed ONLY by an earlier failed re-check, after a fix landed (no open errata, no open
      statement corrections, no refuted statement, and tree changed since the failed re-check);
    - whose text changed since the Lean was checked (changed_text): only the whole paper
      confirms what has no label (a macro)."""
    ps, certs = certify(tree, args.audit)
    dep_count = {p.prefix: 0 for p in ps}
    for p in ps:
        for dp, _k, _l in p.deps():
            if dp in dep_count:
                dep_count[dp] += 1
    out = []
    for p in ps:
        c = certs[p.prefix]
        if p.withdrawn or not c.proved:
            continue
        if open_errata(p) or open_corrections(p):
            continue
        if any(s == "refuted" for s in c.frozen.values()):
            continue
        for r in c.failed_rechecks:
            if not _changed_since_recheck(tree, r[5], p):
                continue
            out.append((-dep_count[p.prefix], p.num, p.dir, r[3], r[0]))
            break
        else:
            if c.changed:
                by_label = all(NODE_LABEL.fullmatch(x) for x in c.changed)
                out.append((-dep_count[p.prefix], p.num, p.dir, "back-translation",
                            ("labels " if by_label else "whole-paper ") + ",".join(c.changed)))
    for _d, _n, pdir, chk, dt in sorted(out):
        print("%s %s %s" % (pdir, chk, dt))


# ---------------------------------------------------------------- candidate directions
DIRECTIONS_HEADER = """# Candidate directions of {r}

The open questions of accepted papers that the scope referee rated as candidates (interest,
novelty, fit), added by the loop when the paper is merged (`scripts/certify.py add-candidates`).
A writer may take an entry `C<n>` like a direction `D<n>` of [ROADMAP.md](ROADMAP.md): its paper
lists it in `directions` (META.toml). **Append-only**: entries are never edited, renumbered or
deleted; `garden` (or the owner) may add a line `Dropped (<date>, <role>, <model>): <reason>`
under an entry. The status is computed (AGENTS.md, section 4): candidate, taken (an open pull
request serves it), done by P<nnn> (a paper on `main` serves it), covered (a rejected paper served
it), dropped.
"""


def scope_ratings(report):
    """{label: (interest, novelty, fit, candidate)} from the table "## Open questions" of a scope
    report: | Question | Interest | Novelty | Fit | Candidate | ... |."""
    out = {}
    for line in report.splitlines():
        if not line.startswith("|"):
            continue
        c = [x.strip().strip("`*") for x in line.strip().strip("|").split("|")]
        if len(c) >= 5 and re.match(r"^oq:[A-Za-z0-9_.:-]+$", c[0]):
            out[c[0]] = (c[1], c[2], c[3], c[4].lower().startswith("yes"))
    return out


def cmd_add_candidates(args, tree):
    if not PAPER_DIR.match(args.paper or ""):
        raise Fail("bad paper directory %r" % args.paper)
    p = Paper(tree, args.paper)
    if not isinstance(p.roadmap, str) or not ROADMAP_NAME.match(p.roadmap) \
            or tree.read("roadmaps/%s/ROADMAP.md" % p.roadmap) is None:
        raise Fail("%s: unknown roadmap %r" % (p.dir, p.roadmap))
    with open(args.report, encoding="utf-8") as f:
        ratings = scope_ratings(f.read())
    path = "roadmaps/%s/directions.md" % p.roadmap
    text = tree.read(path) or DIRECTIONS_HEADER.format(r=p.roadmap)
    have = direction_entries(text)
    n = len(have)
    added = []
    today = args.date or datetime.date.today().isoformat()
    for label, title, statement, ext in p.open_questions():
        if not label or label not in ratings or not ratings[label][3]:
            continue
        src = "%sv%d %s" % (p.prefix, p.version, label)
        # Once per question: a later version of the paper does not add it again.
        seen = re.compile(r"from %sv\d+ %s\)" % (p.prefix, re.escape(label)))
        if any(seen.search(lines[0]) for lines in have.values()):
            continue
        n += 1
        interest, novelty, fit, _ = ratings[label]
        entry = ["",
                 "## C%d (%s, from %s)" % (n, today, src),
                 "- Title: %s" % (title or "-"),
                 "- Statement: %s" % statement]
        if ext:   # the roadmap items it extends (\extends{...} of the question)
            entry.append("- Extends: %s" % ", ".join(ext))
        entry += ["- Source: papers/%s, version %d, label %s" % (p.dir, p.version, label),
                  "- Rating: interest %s; novelty %s; fit %s (referee-scope, pull request #%s, head %s)" % (
                      interest, novelty, fit, args.pr, args.head[:12])]
        added.append("\n".join(entry))
    if added:
        text = text.rstrip("\n") + "\n" + "\n".join(added) + "\n"
        with open(os.path.join(tree.repo, path), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    print(len(added))


# ---------------------------------------------------------------- roadmap proposals
def domains(tree):
    out = set()
    for r in tree.ls("roadmaps"):
        t = tree.read("roadmaps/%s/ROADMAP.md" % r)
        if t and roadmap_status(t) == "approved" and roadmap_domain(t):
            out.add(roadmap_domain(t))
    return out


def changed(tree, base, head, *paths):
    """What head changes since its merge base with base (`base...head`, as scripts/ci/check-additive.sh
    does): a branch behind base does not "delete" what base added since."""
    out = tree.git("diff", "--name-status", "--no-renames", "%s...%s" % (base, head), "--", *paths)
    return [tuple(line.split("\t", 1)) for line in out.splitlines() if line]


def proposal(tree, base, head):
    bt, ht = Tree(tree.repo, base), Tree(tree.repo, head)
    ch = changed(tree, base, head, "roadmaps")
    if any(st != "A" for st, _ in ch):
        raise Fail("a proposal only adds files under roadmaps/: %s" % ", ".join("%s %s" % c for c in ch if c[0] != "A"))
    paths = sorted(p for _, p in ch)
    m = [re.match(r"^roadmaps/([A-Z][A-Za-z0-9]+)/(ROADMAP|KNOWN)\.md$", p) for p in paths]
    if len(paths) == 2 and all(m) and m[0].group(1) == m[1].group(1):
        name = m[0].group(1)
        if bt.ls("roadmaps/" + name):
            raise Fail("roadmaps/%s already exists on main" % name)
        rm = ht.read("roadmaps/%s/ROADMAP.md" % name)
        kn = ht.read("roadmaps/%s/KNOWN.md" % name) or ""
        if roadmap_status(rm) != "proposed":
            raise Fail("roadmaps/%s/ROADMAP.md: the status line must be | Status | **proposed** ... |" % name)
        d = roadmap_domain(rm)
        if not d:
            raise Fail("roadmaps/%s/ROADMAP.md: no line | Domain | <domain> |" % name)
        if kn.splitlines()[:1] != ["Reviewed by owner: no"]:
            raise Fail("roadmaps/%s/KNOWN.md: the first line must be \"Reviewed by owner: no\"" % name)
        return "new %s %s %s" % (name, d, "existing" if d in domains(bt) else "new")
    m = re.match(r"^roadmaps/([A-Za-z0-9]+)/extensions/X(\d+)\.md$", paths[0]) if len(paths) == 1 else None
    if m:
        r, k = m.group(1), int(m.group(2))
        rt = bt.read("roadmaps/%s/ROADMAP.md" % r)
        if roadmap_status(rt) != "approved":
            raise Fail("roadmaps/%s is not an approved roadmap on main" % r)
        want = 1 + max([x[0] for x in extensions(bt, r)] or [0])
        if k != want:
            raise Fail("the next extension of %s is X%d, not X%d" % (r, want, k))
        et = ht.read(paths[0])
        if roadmap_status(et) != "proposed":
            raise Fail("%s: the status line must be | Status | **proposed** ... |" % paths[0])
        old = {i for i, _ in doc_items(rt)} | {i for _, _, t in extensions(bt, r) for i, _ in doc_items(t)}
        new = [i for i, _ in doc_items(et)]
        if not new or any(not i.startswith("D") or i in old for i in new):
            raise Fail("%s: new directions D<n> with numbers not used in the roadmap" % paths[0])
        return "extension %s/X%d %s existing" % (r, k, roadmap_domain(rt) or "-")
    raise Fail("a proposal adds either roadmaps/<New>/ROADMAP.md and KNOWN.md, or one "
               "roadmaps/<Roadmap>/extensions/X<k>.md (got: %s)" % (", ".join(paths) or "nothing"))


def cmd_proposal(args, tree):
    print(proposal(tree, args.base, args.head))


def proposal_files(tree, base):
    return [p for st, p in changed(tree, base, "HEAD", "roadmaps")
            if st == "A" and re.search(r"/(ROADMAP\.md|extensions/X\d+\.md)$", p)]


def cmd_approve_roadmap(args, tree):
    files = proposal_files(tree, args.base)
    if not files:
        raise Fail("no proposal file since %s" % args.base)
    for path in files:
        full = os.path.join(tree.repo, path)
        with open(full, encoding="utf-8") as f:
            lines = f.read().split("\n")
        hits = [i for i, x in enumerate(lines) if re.match(r"^\| Status \| \*\*proposed\*\*.*\|\s*$", x)]
        if len(hits) != 1:
            raise Fail("%s: exactly one line | Status | **proposed** ... | expected" % path)
        lines[hits[0]] = "| Status | **approved** (%s) |" % args.text.replace("|", "/")
        with open(full, "w", encoding="utf-8", newline="\n") as f:
            f.write("\n".join(lines))
        print(path)


def cmd_verify_scripted(args, tree):
    diff = tree.git("diff", "--no-renames", "-U0", args.parent, args.head)
    ch = changed(tree, args.parent, args.head)
    if not ch:
        raise Fail("the scripted commit changes nothing")
    for st, path in ch:
        if args.kind == "directions":
            if not re.match(r"^roadmaps/[A-Za-z0-9]+/directions\.md$", path):
                raise Fail("a directions commit changes only roadmaps/<R>/directions.md (got %s)" % path)
        elif args.kind == "approved":
            if st != "M" or not re.search(r"^roadmaps/[A-Za-z0-9]+/(ROADMAP\.md|extensions/X\d+\.md)$", path):
                raise Fail("an approval commit changes only proposal files (got %s %s)" % (st, path))
    minus = [x for x in diff.splitlines() if x.startswith("-") and not x.startswith("--- ")]
    plus = [x for x in diff.splitlines() if x.startswith("+") and not x.startswith("+++ ")]
    if args.kind == "directions":
        if minus:
            raise Fail("a directions commit only adds lines")
        for st, path in ch:
            old = Tree(tree.repo, args.parent).read(path)
            new = Tree(tree.repo, args.head).read(path) or ""
            errs = check_directions(new, path) + (directions_append_only(old, new, path) if old else [])
            for line in new.splitlines()[len((old or "").splitlines()):]:
                if line.startswith("Dropped ("):
                    errs.append("%s: a scripted commit drops nothing" % path)
            if errs:
                raise Fail("; ".join(errs))
    else:
        if len(minus) != len(ch) or len(plus) != len(ch):
            raise Fail("an approval commit changes exactly one line per file")
        if not all(re.match(r"^-\| Status \| \*\*proposed\*\*", x) for x in minus) or \
           not all(re.match(r"^\+\| Status \| \*\*approved\*\* \(", x) for x in plus):
            raise Fail("an approval commit only turns | Status | **proposed** into **approved**")
    print("ok: scripted %s commit" % args.kind)


def cmd_dropped_only(args, tree):
    """garden's changes to candidate directions: `Dropped (` lines under existing entries only."""
    errs = []
    for st, path in changed(tree, args.base, args.head, "roadmaps"):
        if not re.match(r"^roadmaps/[A-Za-z0-9]+/directions\.md$", path):
            continue
        if st != "M":
            errs.append("%s: %s (a directions.md is only modified)" % (path, st))
            continue
        old = Tree(tree.repo, args.base).read(path) or ""
        new = Tree(tree.repo, args.head).read(path) or ""
        errs += directions_append_only(old, new, path)
        o, n = direction_entries(old), direction_entries(new)
        if list(n) != list(o):
            errs.append("%s: new entries %s (only the loop adds candidate directions)" % (
                path, ", ".join(k for k in n if k not in o) or "?"))
        oh = old.split("\n## ", 1)[0]
        if not new.startswith(oh):
            errs.append("%s: the header was changed" % path)
    for e in errs:
        print("error: " + e)
    if errs:
        sys.exit(1)
    print("ok: only Dropped lines")


# ---------------------------------------------------------------- main
def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=".")
    ap.add_argument("--ref", default=None, help="read the tree at this git ref instead of the working tree")
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("report"); s.add_argument("--audit"); s.add_argument("--out")
    s = sub.add_parser("leanok"); s.add_argument("--audit"); s.add_argument("--base")
    s = sub.add_parser("bib"); s.add_argument("--check", action="store_true")
    s = sub.add_parser("check"); s.add_argument("--base")
    s = sub.add_parser("items"); s.add_argument("roadmap"); s.add_argument("--free", action="store_true")
    s.add_argument("--prs")
    s = sub.add_parser("items-hash"); s.add_argument("roadmap")
    s = sub.add_parser("draw"); s.add_argument("roadmap")
    s.add_argument("--prs", required=True); s.add_argument("--seed", required=True)
    sub.add_parser("dependants")
    s = sub.add_parser("states"); s.add_argument("--audit")
    sub.add_parser("depchecks")
    s = sub.add_parser("disputed-deps"); s.add_argument("--audit")
    s = sub.add_parser("recheck-needed"); s.add_argument("--audit")
    s = sub.add_parser("add-candidates")
    s.add_argument("--paper", required=True); s.add_argument("--report", required=True)
    s.add_argument("--pr", required=True); s.add_argument("--head", required=True); s.add_argument("--date")
    s = sub.add_parser("proposal"); s.add_argument("--base", required=True); s.add_argument("--head", required=True)
    s = sub.add_parser("approve-roadmap"); s.add_argument("--base", required=True); s.add_argument("--text", required=True)
    s = sub.add_parser("verify-scripted"); s.add_argument("--kind", required=True, choices=["approved", "directions"])
    s.add_argument("--parent", required=True); s.add_argument("--head", required=True)
    s = sub.add_parser("dropped-only"); s.add_argument("--base", required=True); s.add_argument("--head", required=True)
    args = ap.parse_args(argv)
    tree = Tree(os.path.abspath(args.repo), args.ref)
    # --base is compared through the merge base with the head (--head, else the tree read): a branch
    # behind main would otherwise "delete" the lines main appended since (directions.md, garden.md,
    # errata), or "change" the papers main revised since (2026-11-25 audit).
    if getattr(args, "base", None):
        head = getattr(args, "head", None) or args.ref or "HEAD"
        mb = tree.git("merge-base", args.base, head, check=False).strip()
        if re.fullmatch(r"[0-9a-f]{40}", mb):
            args.base = mb
    fn = {"report": cmd_report, "leanok": cmd_leanok, "bib": cmd_bib, "check": cmd_check,
          "items": cmd_items, "items-hash": cmd_items_hash, "draw": cmd_draw,
          "dependants": cmd_dependants, "states": cmd_states,
          "depchecks": cmd_depchecks, "disputed-deps": cmd_disputed_deps,
          "recheck-needed": cmd_recheck_needed,
          "add-candidates": cmd_add_candidates, "proposal": cmd_proposal,
          "approve-roadmap": cmd_approve_roadmap, "verify-scripted": cmd_verify_scripted,
          "dropped-only": cmd_dropped_only}[args.cmd]
    try:
        fn(args, tree)
    except Fail as e:
        print("error: %s" % e, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main(sys.argv[1:])
