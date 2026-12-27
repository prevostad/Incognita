#!/usr/bin/env python3
"""Statistics of the Incognita loop, computed from GitHub and the repository only (owner request of
2026-11-19).

The state of a night (~/.incognita/state/nights/<night>/events.tsv and usage.tsv) lives only on the
server, which the owner deletes between nights. scripts/night.sh therefore posts it with the night
report on the pinned issue "Night reports" (post_night_report in scripts/lib.sh), in blocks that this
script writes (events-block) and reads back:

    <details><summary>Raw events of the night of 2026-11-19 (part 1/1, 68 lines; read by scripts/stats.py)</summary>

    <!-- incognita:events v1 night=2026-11-19 part=1/1 lines=68 -->
    ~~~tsv
    2026-11-19 21:47:16<TAB>task<TAB>fix-pr<TAB>67<TAB>ok pushed #67 b0ebb5d1a324 (turns 19, 181s, $0.53)
    ~~~

    </details>

One line per event, the columns of events.tsv: time (server time, UTC), kind, role, target, text.
The readings of the weekly usage (usage.tsv) are lines of kind `usage`, text `ok <weekly %> <weekly
reset> <five-hour %> <five-hour reset> <source>` or `err <reason>`. Every data line starts with its
time, so no line can close the fence. Only comments of the owner's account are read (the loop posts
with it, and so does scripts/stats-backfill.sh); a line is kept once, whatever the number of
comments that carry it. Nights before these blocks existed are read from the task list of their
night reports (sessions only, to the minute).

Usage:
    stats.py [--repo DIR] [--fixtures DIR] [--json FILE] [--html FILE]
        Every metric (production, quality, formalisation, cost) as JSON (--json; "-": stdout) and as
        an HTML fragment (--html; scripts/site.py puts it in the page stats.html of the site).
        GitHub is read with GH_TOKEN or GITHUB_TOKEN. Without a token, or when GitHub cannot be
        read, the metrics that need it are marked unavailable and the others (formalisation, merge
        trailers, errata: from the repository) are still computed. --fixtures DIR reads GitHub from
        files instead (tests, no network): pulls.json, issues.json, comments/<n>.json, in the format
        of the REST API.
    stats.py events-block --night NIGHT --out DIR [--budget BYTES] [--log FILE] FILE...
        The events files (a missing one is skipped) as blocks DIR/part-<k>.md of at most BYTES
        bytes each (default 60000); prints the number of parts (0: no event). Lines that are not
        events, or that look like a secret, are left out; the others are cleaned as the loop cleans
        what it posts (control and bidi characters, `<!--`, `@`). --log: the night's log, which gives
        their model to task lines written before it was recorded (scripts/stats-backfill.sh).

The metrics (agents/README.md, "Statistics"): production, quality, formalisation, cost (by role,
night, paper, Lean pull request, stage, model; to acceptance and to Lean verification),
contributors, interest scores, the size of the project and the Lean library over time, loop efficiency (open to merge, duration
of "Build and check"), literature and candidate directions. Extended on 2026-11-19 (owner).
    stats.py events-read FILE...
        The events stored in comment bodies (Markdown files), one TSV line each, the night first.

Reads only text files, git objects and the GitHub API; never runs anything from the repository.
Written by Claude for the owner, 2026-11-19. Python 3.11+.
"""
import argparse
import ast
import collections
import datetime
import html
import json
import os
import re
import statistics
import subprocess
import sys
import urllib.parse
import urllib.request

REPO =os.environ.get("GITHUB_REPOSITORY", "prevostad/Incognita")
OWNER = os.environ.get("INCOGNITA_OWNER", REPO.split("/")[0])
TOKEN = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
REPORT_TITLE = "Night reports"
CI_CHECK = "Build and check"   # the check of the workflow CI (CI_JQ in scripts/lib.sh)

# ---------------------------------------------------------------- the events blocks
BLOCK_VERSION = 1
MARK_RE = re.compile(r"^<!-- incognita:events v(\d+) night=([A-Za-z0-9-]{1,32}) part=(\d+)/(\d+) lines=(\d+) -->$")
LINE_RE = re.compile(r"^(\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2})\t([a-z][a-z0-9-]{0,40})\t([^\t]{0,80})\t([^\t]{0,120})\t([^\t]*)$")
NIGHT_RE = re.compile(r"^[A-Za-z0-9-]{1,32}$")
# What looks like a secret (as SECRET_RE and sanitize in scripts/lib.sh): such a line is left out.
SECRET_RE = re.compile(r"sk-ant-[A-Za-z0-9_-]{8,}|gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}"
                       r"|-----BEGIN [A-Z ]*PRIVATE KEY-----|CLAUDE_CODE_OAUTH_TOKEN|Bearer [A-Za-z0-9._-]{20,}"
                       r"|AIza[A-Za-z0-9_-]{35}|AQ\.A[A-Za-z0-9_-]{30,}|GOCSPX-[A-Za-z0-9_-]{20,}"
                       r"|ya29\.[A-Za-z0-9._-]{20,}|1//0[A-Za-z0-9_-]{30,}")
ZWSP = "​"


def clean_field(s):
    """A field of an event as the loop posts agent text (sanitize in scripts/lib.sh): control and
    bidi characters removed, `<!--` escaped, `@` followed by a zero-width space. Idempotent."""
    s = "".join(c for c in s if ord(c) >= 32 and ord(c) != 127 and not (0x202A <= ord(c) <= 0x202E)
                and not (0x2066 <= ord(c) <= 0x2069))
    s = s.replace("<!--", "&lt;!--")
    return re.sub("@(?!%s)" % ZWSP, "@" + ZWSP, s)


def event_lines(paths):
    """(kept lines sorted by time, number of lines left out) of events files."""
    kept, dropped = [], 0
    for path in paths:
        try:
            with open(path, encoding="utf-8", errors="replace") as f:
                raw = f.read().splitlines()
        except (FileNotFoundError, IsADirectoryError, NotADirectoryError):
            continue
        for line in raw:
            if not line.strip():
                continue
            if SECRET_RE.search(line):
                dropped += 1
                continue
            cols = line.split("\t")
            if len(cols) != 5:
                dropped += 1
                continue
            line = "\t".join(clean_field(c) for c in cols)
            if not LINE_RE.match(line):
                dropped += 1
                continue
            kept.append(line)
    kept.sort(key=lambda x: x[:19])   # stable: the order of the files within one second
    return kept, dropped


def block_text(night, part, total, lines, dropped=0):
    note = "; %d line%s left out" % (dropped, "" if dropped == 1 else "s") if dropped and part == 1 else ""
    return ("<details><summary>Raw events of the night of %s (part %d/%d, %d lines%s; read by "
            "scripts/stats.py)</summary>\n\n<!-- incognita:events v%d night=%s part=%d/%d lines=%d -->\n"
            "~~~tsv\n%s~~~\n\n</details>\n"
            % (night, part, total, len(lines), note, BLOCK_VERSION, night, part, total, len(lines),
               "".join(x + "\n" for x in lines)))


LOG_SESSION = re.compile(r"^(\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}) == session: (\S+) (\S+), model ([A-Za-z0-9._:\[\]-]+),")


def with_models(lines, logs):
    """Task lines written before the model was recorded (2026-11-19) get it from the night's log:
    the model of the last line `== session: <role> <target>, model <m>, …` of the same role and target
    before the task ended. Used by scripts/stats-backfill.sh (--log)."""
    starts = []
    for path in logs or []:
        try:
            with open(path, encoding="utf-8", errors="replace") as f:
                for line in f:
                    m = LOG_SESSION.match(line)
                    if m:
                        starts.append(m.groups())
        except (FileNotFoundError, IsADirectoryError, NotADirectoryError):
            continue
    if not starts:
        return lines
    out = []
    for line in lines:
        c = line.split("\t")
        m = SESSION_RE.search(c[4]) or EXIT_RE.search(c[4])
        if c[1] == "task" and m and m.group("model") is None:
            ms = [s[3] for s in starts if s[1] == c[2] and s[2] == c[3] and s[0] <= c[0]]
            if ms and re.match(r"^[A-Za-z0-9._:\[\]-]+$", ms[-1]):
                c[4] = re.sub(r"\)\s*$", ", model %s)" % ms[-1], c[4])
                line = "\t".join(c)
        out.append(line)
    return out


def events_block(night, paths, budget=60000, logs=None):
    """The parts (Markdown texts) of the events of a night, each at most `budget` bytes."""
    if not NIGHT_RE.match(night):
        raise ValueError("bad night name: %r" % night)
    lines, dropped = event_lines(paths)
    lines = with_models(lines, logs)
    if not lines:
        return []
    room = budget - len(block_text(night, 99, 99, [], 999).encode())
    chunks, cur, size = [], [], 0
    for line in lines:
        n = len(line.encode()) + 1
        if cur and size + n > room:
            chunks.append(cur)
            cur, size = [], 0
        cur.append(line)
        size += n
    chunks.append(cur)
    return [block_text(night, k + 1, len(chunks), c, dropped) for k, c in enumerate(chunks)]


def read_blocks(body):
    """[(night, part, total, declared lines, [lines])] of the events blocks of a comment body."""
    out = []
    lines = (body or "").replace("\r\n", "\n").split("\n")
    i = 0
    while i < len(lines):
        m = MARK_RE.match(lines[i].strip())
        i += 1
        if not m or int(m.group(1)) != BLOCK_VERSION:
            continue
        if i >= len(lines) or not lines[i].startswith("~~~"):
            continue
        i += 1
        rows = []
        while i < len(lines) and not lines[i].startswith("~~~"):
            if LINE_RE.match(lines[i]):
                rows.append(lines[i])
            i += 1
        out.append((m.group(2), int(m.group(3)), int(m.group(4)), int(m.group(5)), rows))
    return out


# ---------------------------------------------------------------- GitHub (API or fixtures)
class Unavailable(Exception):
    pass


class Api:
    """The GitHub REST API with a token; any failure raises Unavailable."""

    def __init__(self, token):
        self.token = token
        self.calls = 0

    def get(self, path):
        req = urllib.request.Request("https://api.github.com/" + path,
                                     headers={"Accept": "application/vnd.github+json",
                                              "User-Agent": "incognita-stats"})
        req.add_header("Authorization", "Bearer " + self.token)
        self.calls += 1
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.load(r)
        except Exception as e:  # network, rate limit, permissions
            raise Unavailable("%s: %s" % (path.split("?")[0], e))

    def pages(self, path, limit=30):
        out = []
        sep = "&" if "?" in path else "?"
        for page in range(1, limit + 1):
            batch = self.get("%s%sper_page=100&page=%d" % (path, sep, page))
            out += batch
            if len(batch) < 100:
                break
        return out

    def pulls(self):
        return self.pages("repos/%s/pulls?state=all" % REPO)

    def issues(self):
        return self.pages("repos/%s/issues?state=all&creator=%s" % (REPO, OWNER))

    def comments(self, n):
        return self.pages("repos/%s/issues/%d/comments" % (REPO, n))

    def check_runs(self, sha):
        return self.get("repos/%s/commits/%s/check-runs?check_name=%s&per_page=100"
                        % (REPO, sha, urllib.parse.quote(CI_CHECK))).get("check_runs", [])


class Fixtures:
    """The same answers from files: pulls.json, issues.json, comments/<n>.json (tests)."""

    def __init__(self, d):
        self.d = d
        self.calls = 0

    def load(self, name, default=None):
        try:
            with open(os.path.join(self.d, name), encoding="utf-8") as f:
                return json.load(f)
        except FileNotFoundError:
            if default is None:
                raise Unavailable("fixture %s missing" % name)
            return default

    def pulls(self):
        return self.load("pulls.json")

    def issues(self):
        return self.load("issues.json", [])

    def comments(self, n):
        return self.load(os.path.join("comments", "%d.json" % n), [])

    def check_runs(self, sha):
        return self.load(os.path.join("checks", "%s.json" % sha), {}).get("check_runs", [])


def source_from(fixtures):
    if fixtures:
        return Fixtures(fixtures), None
    if TOKEN:
        return Api(TOKEN), None
    return None, "no GitHub token (GH_TOKEN or GITHUB_TOKEN)"


# ---------------------------------------------------------------- pull requests and their comments
ROLE_LINE = re.compile(r"^Role: `([a-z-]+)`\. Target: `([^`]*)`\.")
MARKER = re.compile(r"^<!-- incognita:([a-z-]+):([0-9a-f]{40}) -->$")
VERDICT = re.compile(r"^Verdict:\s*([a-z_]+)", re.M)
# A row of a referee's defect table: ID, class, then Criterion | Node | Step | Defect | Fix
# (7 columns since 2026-12-01; older reports had 6 columns without Criterion and used F, G, L, R, P).
DEFECT = re.compile(r"^\|\s*((?:SC|PF)\d+\.\d+)\s*\|\s*([A-Za-z]+)\s*\|(.*)$", re.M)
PREV_DEFECTS_HEADING = re.compile(r"^#{1,6}\s+Previous defects\b", re.I | re.M)
ROBOT_MODEL = re.compile(r":robot:\s*`([^`]+)`")
CLASSES = ("fatal", "gap", "error", "unclear", "style")
OLD_CLASS = {"F": "fatal", "G": "gap", "L": "error", "R": "unclear", "P": "style"}
# The criterion a defect fails: the dedicated Criterion column (7-column tables since 2026-12-01),
# else (6-column tables) the named criterion starting the Defect column or W1-W18 in Step/Defect.
W_CRIT = re.compile(r"\bW(1[0-8]|[1-9])\b")
NAMED_CRIT = ("Novelty", "Roadmap fit", "Interest", "Bibliography", "Attribution", "Open questions",
              "Correctness", "Completeness", "Ready for Lean")


def crit_order(crit):
    """Named criteria in the order of the reports, then W1-W18, then "unspecified"."""
    if crit in NAMED_CRIT:
        return (0, NAMED_CRIT.index(crit))
    if crit.startswith("W") and crit[1:].isdigit():
        return (1, int(crit[1:]))
    return (2, 0)


def defect_class(s):
    s = s.strip()
    return OLD_CLASS.get(s) or (s.lower() if s.lower() in CLASSES else None)


def defect_criteria(rest):
    """The criteria of a defect row (the text after its class): the Criterion column (7-column tables
    since 2026-12-01), else (6-column tables) the named criterion starting the Defect column or any
    W1-W18 in the Step or Defect columns (not Fix), else "unspecified"."""
    cells = [c.strip() for c in rest.strip().rstrip("|").split("|")]
    # 7-column format: Criterion | Node | Step | Defect | Fix
    if cells:
        found = []
        for part in re.split(r"[,;/]", cells[0]):
            tok = part.strip().strip("`")
            if re.fullmatch(r"W(1[0-8]|[1-9])", tok):
                if tok not in found:
                    found.append(tok)
            else:
                for name in NAMED_CRIT:
                    if tok.lower() == name.lower() or (len(cells) >= 5 and tok.lower().startswith(name.lower())):
                        if name not in found:
                            found.append(name)
                        break
        if not found and len(cells) >= 5:
            found = sorted({"W%s" % m for m in W_CRIT.findall(cells[0])}, key=lambda w: int(w[1:]))
        if found:
            return sorted(found, key=crit_order)
    # Legacy 6-column format: Node | Step | Defect | Fix
    # Check the Defect column's leading "Name:" BEFORE scanning W1-W18 so a W<n> mentioned in Fix
    # does not override a named criterion like "Bibliography:".
    for idx in (2, 3):
        if len(cells) > idx:
            for name in NAMED_CRIT:
                if cells[idx].lower().startswith(name.lower() + ":"):
                    return [name]
    mid = " ".join(cells[1:-1]) if len(cells) >= 3 else rest
    ws = sorted({"W%s" % m for m in W_CRIT.findall(mid)}, key=lambda w: int(w[1:]))
    return ws or ["unspecified"]


STYLE_LIMITS = (6, 5, 3)   # style defects, different W criteria, style defects on one criterion
VERDICT_ORDER = {"accept": 0, "major": 1, "reject": 2}


def enforce_verdict(text, role, declared, accumulation_allowed):
    """(verdict, reason) of a referee report, computed from its defect table (rows under "Previous
    defects" ignored): any fatal -> reject; any gap, error or unclear -> major; for referee-scope,
    when allowed, an accumulation of style defects (STYLE_LIMITS, docs/writing.md section 4) -> major.
    The declared verdict is only ever raised, never lowered; reason is "" when it is kept. Used by
    scripts/agent.sh (lib.sh enforce_referee_verdict) and by the tests."""
    if declared not in VERDICT_ORDER:
        return declared, ""
    main = PREV_DEFECTS_HEADING.split(text.replace("\r\n", "\n"), 1)[0]
    seen, by_class = set(), collections.defaultdict(list)
    style_crit, style_w = collections.Counter(), set()
    for did, raw, rest in DEFECT.findall(main):
        cls = defect_class(raw)
        if cls is None or did in seen:
            continue
        seen.add(did)
        by_class[cls].append(did)
        if cls == "style":
            for cr in defect_criteria(rest):
                if cr != "unspecified":
                    style_crit[cr] += 1
                if cr.startswith("W") and cr[1:].isdigit():
                    style_w.add(cr)
    req, reason, style_accum = "accept", "", False
    if by_class["fatal"]:
        req = "reject"
        reason = "the defect table has %d fatal defect(s) (%s)" % (len(by_class["fatal"]),
                                                                  ", ".join(by_class["fatal"][:5]))
    elif any(by_class[c] for c in ("gap", "error", "unclear")):
        req = "major"
        reason = "the defect table has blocking defects (%s)" % ", ".join(
            "%s: %d" % (c, len(by_class[c])) for c in ("gap", "error", "unclear") if by_class[c])
    elif role == "referee-scope" and accumulation_allowed:
        n, nw = len(by_class["style"]), len(style_w)
        top_c, top_n = style_crit.most_common(1)[0] if style_crit else ("", 0)
        if n >= STYLE_LIMITS[0] or nw >= STYLE_LIMITS[1] or top_n >= STYLE_LIMITS[2]:
            req = "major"
            style_accum = True
            reason = ("style accumulation: %d style defects, %d criteria W1-W18%s (limits %d / %d / %d, "
                      "docs/writing.md section 4; applied once per pull request)"
                      % (n, nw, ", %d on %s" % (top_n, top_c) if top_n else "", *STYLE_LIMITS))
    if VERDICT_ORDER[req] > VERDICT_ORDER[declared]:
        return req, "Verdict raised from %s to %s: %s." % (declared, req, reason)
    # Record a note even when the referee already declared `major` for style accumulation, so
    # agent.sh and loop.sh can still recognise that this PR used its one free style-accumulation round.
    if style_accum and declared == "major":
        return declared, "Verdict kept as major (%s)." % reason
    return declared, ""


ISSUE_TYPES = ("false statement", "missing hypothesis", "degenerate case", "wrong constant", "proof gap",
               "ambiguity")
ISSUE_WHERE = ("paper", "formalisation")
ISSUE_ROLES = ("prove", "formalize-statements", "garden")
ISSUES_HEADING = re.compile(r"^#{1,6}\s+Paper issues\s*$", re.M | re.I)
NONE_ISSUE_RE = re.compile(r"^(?:none|no issues?)\.?$", re.I)


def paper_issues(body):
    """The section `## Paper issues` of a Lean or garden pull request's description (or fix-pr comment;
    AGENTS.md 6.6): None if absent, [] for explicit "None.", "malformed" if present with non-table text
    (never silently counted as zero issues), else [(label, type, where)]."""
    m = ISSUES_HEADING.search(body or "")
    if not m:
        return None
    rest = body[m.end():]
    nxt = re.search(r"^#{1,6}\s", rest, re.M)
    sec = rest[:nxt.start()] if nxt else rest
    sec = re.split(r"(?m)^---\s*$", sec, 1)[0]
    out = []
    for line in sec.splitlines():
        cells = [c.strip().strip("`") for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not line.strip().startswith("|") or set(cells[0]) <= set("-: ") \
                or cells[0].lower() == "label":
            continue
        typ = cells[1].lower()
        where = cells[2].lower()
        out.append((cells[0], typ if typ in ISSUE_TYPES else "other",
                    where if where in ISSUE_WHERE else "unknown"))
    if out:
        return out
    clean = sec.strip().strip("*_`")
    return [] if NONE_ISSUE_RE.fullmatch(clean) else "malformed"


def referee_model_of(body):
    """The model from the comment footer (`:robot: `<model>``), or None if absent."""
    ms = ROBOT_MODEL.findall(body or "")
    return ms[-1] if ms else None
PAPER_DIR = re.compile(r"^(P\d{3})-[a-z0-9][a-z0-9-]*$")
PAPER_PREFIX = re.compile(r"^(P\d{3})\b")
REFEREES = ("referee-scope", "referee-proofs")
REVIEWS = ("review-pr", "review-statements", "review-roadmap")
REVIEW_ROLES = REFEREES + REVIEWS
LEAN_ROLES = ("prove", "formalize-statements")
FIX_KINDS = ("fix-pr", "fix-pr-nochange")
RUBRIC_ORDER = ("correctness", "reuse", "scope", "attribution", "api-design", "generality", "placement",
                "naming", "documentation", "proof-quality", "quality-pass")


def trusted(comments):
    """The comments of the owner's account whose first line is the loop's marker, oldest first:
    {kind, sha, body (marker removed), created_at, url}."""
    out = []
    for c in comments or []:
        if (c.get("user") or {}).get("login") != OWNER:
            continue
        lines = (c.get("body") or "").replace("\r\n", "\n").split("\n")
        m = MARKER.match(lines[0])
        if m:
            out.append({"kind": m.group(1), "sha": m.group(2), "body": "\n".join(lines[1:]),
                        "created_at": c.get("created_at") or "", "url": c.get("html_url") or ""})
    return sorted(out, key=lambda x: x["created_at"])


def verdict_of(body):
    m = VERDICT.search(body or "")
    if not m:
        return None
    v = m.group(1)
    return "major" if v == "minor" else v


def pr_record(p):
    body = p.get("body") or ""
    m = ROLE_LINE.match(body.split("\n", 1)[0])
    head, base = p.get("head") or {}, p.get("base") or {}
    hr, br = (head.get("repo") or {}).get("full_name"), (base.get("repo") or {}).get("full_name")
    ref = head.get("ref") or ""
    labels = [x.get("name") for x in p.get("labels") or []]
    state = ("merged" if p.get("merged_at") else "rejected" if p.get("state") == "closed" and "rejected" in labels
             else "closed" if p.get("state") == "closed" else "open")
    r = {"number": p.get("number"), "title": p.get("title") or "", "role": m.group(1) if m else None,
         "target": m.group(2) if m else None, "ref": ref, "state": state, "labels": labels,
         "created": p.get("created_at") or "", "merged": p.get("merged_at") or "",
         "closed": p.get("closed_at") or "", "by": "owner" if ref.startswith("owner/") else "agents",
         "login": (p.get("user") or {}).get("login") or "?", "sha": head.get("sha") or "",
         "body": body}
    mm = re.search(r"Model: `([^`]*)`", body.split("\n", 1)[0])
    r["model"] = mm.group(1) if mm else None
    r["agents"] = bool(m) and (hr is None or br is None or hr == br) \
        and (ref.startswith("agent/") or ref.startswith("owner/")) and (p.get("user") or {}).get("login") == OWNER
    pm = PAPER_DIR.match(r["target"] or "")
    tm = PAPER_PREFIX.match(r["title"])
    r["paper"] = pm.group(1) if pm else tm.group(1) if tm else None
    return r


def seconds_between(a, b):
    try:
        t0 = datetime.datetime.fromisoformat(a.replace("Z", "+00:00"))
        t1 = datetime.datetime.fromisoformat(b.replace("Z", "+00:00"))
    except (ValueError, AttributeError):
        return None
    return (t1 - t0).total_seconds()


def days(a, b):
    s = seconds_between(a, b)
    return None if s is None else round(s / 86400, 1)


def median(xs):
    xs = [x for x in xs if x is not None]
    return round(statistics.median(xs), 1) if xs else None


def mean(xs):
    xs = [x for x in xs if x is not None]
    return round(sum(xs) / len(xs), 2) if xs else None


def production(prs, tc):
    papers = []
    for r in prs:
        if r["role"] != "write-paper":
            continue
        cs = tc.get(r["number"], [])
        papers.append({"pr": r["number"], "paper": r["paper"], "by": r["by"], "state": r["state"],
                       "submitted": r["created"][:10], "accepted": r["merged"][:10] or None,
                       "accepted_at": r["merged"] or None,
                       "days_to_accept": days(r["created"], r["merged"]) if r["merged"] else None,
                       "revision_rounds": sum(1 for c in cs if c["kind"] == "revise"),
                       "repairs": sum(1 for c in cs if c["kind"] in ("revise-fix", "revise-fix-nochange")),
                       "scope_reports": sum(1 for c in cs if c["kind"] == "referee-scope"),
                       "proofs_reports": sum(1 for c in cs if c["kind"] == "referee-proofs")})
    acc = [p for p in papers if p["state"] == "merged"]
    count = collections.Counter(p["state"] for p in papers)
    by = {w: collections.Counter(p["state"] for p in papers if p["by"] == w) for w in ("agents", "owner")}
    revs = [r for r in prs if r["role"] == "revise"]
    return {"papers": sorted(papers, key=lambda p: p["pr"]),
            "written": len(papers), "accepted": count["merged"], "rejected": count["rejected"],
            "in_review": count["open"], "closed": count["closed"],
            "by": {w: {"written": sum(c.values()), "accepted": c["merged"], "rejected": c["rejected"],
                       "in_review": c["open"]} for w, c in by.items()},
            "revision_rounds_mean": mean([p["revision_rounds"] for p in acc]),
            "revision_rounds_max": max([p["revision_rounds"] for p in papers], default=None),
            "days_to_accept_median": median([p["days_to_accept"] for p in acc]),
            "days_to_accept_mean": mean([p["days_to_accept"] for p in acc]),
            "new_versions": {"opened": len(revs), "merged": sum(1 for r in revs if r["state"] == "merged")}}


def quality(prs, tc):
    ref_v = {k: collections.Counter() for k in REFEREES}
    rev_v = {k: collections.Counter() for k in REVIEWS}
    rub_v = collections.defaultdict(collections.Counter)
    defects = {k: collections.Counter() for k in REFEREES}
    by_criterion = collections.defaultdict(collections.Counter)   # criterion -> class -> count
    by_round = {k: collections.defaultdict(collections.Counter) for k in REFEREES}   # round -> class
    detail = []   # every defect once: its pull request, paper, referee, round, class and criteria
    first_round = {k: collections.Counter() for k in REFEREES}
    seen = set()
    lean = []
    # What formalisation found (AGENTS.md 6.6): per Lean pull request, its section `## Paper issues`.
    issues = {"prs": collections.Counter(), "by_type": collections.defaultdict(collections.Counter), "detail": []}
    for r in prs:
        cs = tc.get(r["number"], [])
        firsts = set()
        rounds = collections.Counter()
        for c in cs:
            k, v = c["kind"], verdict_of(c["body"])
            if k in REFEREES:
                if v:
                    ref_v[k][v] += 1
                    if k not in firsts:
                        first_round[k][v] += 1
                        firsts.add(k)
                rounds[k] += 1
                rmodel = referee_model_of(c["body"])
                body_main = PREV_DEFECTS_HEADING.split(c["body"], 1)[0]
                for did, cls, rest in DEFECT.findall(body_main):
                    cls = defect_class(cls)
                    if cls is None or (r["number"], did) in seen:
                        continue
                    seen.add((r["number"], did))
                    defects[k][cls] += 1
                    crits = defect_criteria(rest)
                    for crit in crits:
                        by_criterion[crit][cls] += 1
                    by_round[k][rounds[k]][cls] += 1
                    detail.append({"pr": r["number"], "paper": r["paper"], "referee": k, "round": rounds[k],
                                   "referee_model": rmodel, "id": did, "class": cls, "criteria": crits})
            elif k in REVIEWS and v:
                rev_v[k][v] += 1
            elif k.startswith("rubric-") and v:
                rub_v[k[len("rubric-"):]][v] += 1
        rubric = [c for c in cs if c["kind"].startswith("rubric-")]
        if r["role"] in ISSUE_ROLES:
            blocks = [paper_issues(r.get("body"))] + [paper_issues(c["body"]) for c in cs if c["kind"] in FIX_KINDS]
            found, seen_iss = [], set()
            for b in blocks:
                if isinstance(b, list):
                    for item in b:
                        if item not in seen_iss:
                            seen_iss.add(item)
                            found.append(item)
            status = ("some" if found else "malformed" if any(b == "malformed" for b in blocks)
                      else "none" if any(b == [] for b in blocks) else "unknown")
            issues["prs"][status] += 1
            for label, typ, where in found:
                issues["by_type"][where][typ] += 1
                issues["detail"].append({"pr": r["number"], "paper": r["paper"], "role": r["role"],
                                         "state": r["state"], "label": label, "type": typ, "where": where})
        if r["role"] in LEAN_ROLES or rubric:
            lean.append({"pr": r["number"], "paper": r["paper"], "role": r["role"], "state": r["state"],
                         "fix_rounds": sum(1 for c in cs if c["kind"] in FIX_KINDS),
                         "reviews": sum(1 for c in cs if c["kind"] in ("review-pr", "review-statements")),
                         "changes_requested": sum(1 for c in cs if c["kind"] in ("review-pr", "review-statements")
                                                  and verdict_of(c["body"]) == "request_changes"),
                         "rubric_reports": len(rubric),
                         "blocks": sum(1 for c in rubric if verdict_of(c["body"]) == "block")})
    order = [x for x in RUBRIC_ORDER if x in rub_v] + sorted(x for x in rub_v if x not in RUBRIC_ORDER)
    return {"referee_verdicts": {k: dict(v) for k, v in ref_v.items()},
            "referee_first_round": {k: dict(v) for k, v in first_round.items()},
            "defects": {k: {c: v[c] for c in CLASSES} for k, v in defects.items()},
            "defects_by_criterion": {crit: {c: by_criterion[crit][c] for c in CLASSES}
                                     for crit in sorted(by_criterion, key=crit_order)},
            "defects_by_round": {k: {str(n): {c: v[n][c] for c in CLASSES} for n in sorted(v)}
                                 for k, v in by_round.items()},
            "defects_detail": detail,
            "review_verdicts": {k: dict(v) for k, v in rev_v.items()},
            "rubric_verdicts": {x: {v: rub_v[x][v] for v in ("approve", "request_changes", "block")} for x in order},
            "lean_prs": sorted(lean, key=lambda x: x["pr"]),
            "paper_issues": {"prs": {k: issues["prs"][k] for k in ("none", "some", "malformed", "unknown")},
                             "by_type": {w: {t: issues["by_type"][w][t] for t in ISSUE_TYPES + ("other",)}
                                         for w in ISSUE_WHERE + ("unknown",)},
                             "detail": issues["detail"]},
            "fix_rounds_mean": mean([x["fix_rounds"] for x in lean if x["state"] == "merged"])}


INTEREST_RE = re.compile(r"^\|\s*Interest\s*\|\s*(\d+)\s*/\s*(10|5)\b[^|]*\|\s*([^|\n]*)", re.M)


def interest_from(tcs):
    """(score out of 10, one-line reason, report URL) of the trusted comments of the pull request
    that added a paper: the score of the last scope report that gives one (a score out of 5, of
    older reports, is doubled), the reason of the last substantive one; Nones without a score.
    Also used by scripts/site.py."""
    score = url = reason = None
    for c in reversed(tcs or []):
        if c["kind"] != "referee-scope":
            continue
        m = INTEREST_RE.search(c["body"])
        if not m:
            continue
        if score is None:
            score = int(m.group(1)) * (2 if m.group(2) == "5" else 1)
            url = c.get("url")
        r = m.group(3).strip()
        if len(r) > 30 and not re.match(r"(?i)(unchanged|same|as before)", r):
            reason = r
            break
    return score, reason or "", url


def interest(prs, tc):
    rows = []
    for r in prs:
        if r["role"] == "write-paper" and r["paper"]:
            s, _reason, url = interest_from(tc.get(r["number"], []))
            rows.append({"paper": r["paper"], "pr": r["number"], "state": r["state"], "score": s, "url": url})
    scores = [x["score"] for x in rows if x["score"] is not None]
    return {"papers": sorted(rows, key=lambda x: x["paper"]), "median": median(scores), "mean": mean(scores),
            "distribution": {str(k): scores.count(k) for k in range(1, 11)}}


PR_KINDS = {"write-paper": "paper", "revise": "paper", "formalize-statements": "statements", "prove": "proofs",
            "bibliographer": "literature", "garden": "garden", "loop": "scripted", "propose-roadmap": "roadmap"}


def pr_kind(r):
    return PR_KINDS.get(r["role"], "other") if r["agents"] else "human"


def efficiency(all_prs, src, tasks, events, warnings):
    """Open to merge and the duration of the check "Build and check" (on the last head) per kind of
    pull request; failed, skipped and parked tasks."""
    merge_h = collections.defaultdict(list)
    for r in all_prs:
        if r["merged"]:
            s = seconds_between(r["created"], r["merged"])
            if s is not None:
                merge_h[pr_kind(r)].append(round(s / 3600, 1))
    ci = collections.defaultdict(list)
    fails = 0
    for r in all_prs:
        if not r["sha"] or src is None or fails >= 5:
            continue
        try:
            runs = [x for x in src.check_runs(r["sha"]) if x.get("name") == CI_CHECK
                    and x.get("started_at") and x.get("completed_at")]
            fails = 0
        except Unavailable as e:
            fails += 1
            if fails == 5:
                warnings.append("check runs not read any more after 5 failures (%s)" % e)
            continue
        if runs:
            x = max(runs, key=lambda y: y["completed_at"])
            s = seconds_between(x["started_at"], x["completed_at"])
            if s is not None:
                ci[pr_kind(r)].append(round(s / 60, 1))

    def summary(xs):
        return {"count": len(xs), "median": median(xs), "mean": mean(xs), "max": max(xs) if xs else None}
    kinds = sorted(set(merge_h) | set(ci))
    tk = tasks or []
    return {"open_to_merge_hours": {k: summary(merge_h.get(k, [])) for k in kinds},
            "ci_minutes": {k: summary(ci.get(k, [])) for k in kinds},
            "ci_minutes_all": summary([v for xs in ci.values() for v in xs]),
            "tasks": None if tasks is None else {
                "total": len(tk), "fail": sum(1 for t in tk if t["outcome"] == "fail"),
                "skip": sum(1 for t in tk if t["outcome"] == "skip"),
                "fail_by_role": dict(collections.Counter(t["role"] for t in tk if t["outcome"] == "fail").most_common()),
                "fail_reasons": dict(collections.Counter(t["detail"] for t in tk if t["outcome"] == "fail").most_common()),
                "skip_reasons": dict(collections.Counter(t["detail"] for t in tk if t["outcome"] == "skip").most_common()),
                "parked": sorted("%s %s" % (e[3], e[4]) for e in events or [] if e[2] == "parked"),
                "loop_restarts": sum(1 for e in events or [] if e[2] == "loop-died"),
                "refused": sum(1 for e in events or [] if e[2] == "refused")}}


def contributors(all_prs, form, tasks, by_role):
    """Humans (their merged pull requests, their papers), agents by role, models."""
    humans = collections.defaultdict(lambda: {"prs_merged": 0, "owner_papers": 0})
    for r in all_prs:
        if not r["agents"] and r["merged"]:
            humans[r["login"]]["prs_merged"] += 1
        if r["agents"] and r["by"] == "owner" and r["role"] in ("write-paper", "revise"):
            humans[r["login"]]["owner_papers"] += 1
    authors = collections.defaultdict(list)
    for p in form["papers"]:
        for a in p.get("human_authors") or []:
            authors[a].append(p["paper"])
    roles = collections.defaultdict(lambda: {"prs_opened": 0, "prs_merged": 0})
    models_prs = collections.Counter()
    for r in all_prs:
        if r["agents"] and r["ref"].startswith("agent/"):
            roles[r["role"]]["prs_opened"] += 1
            roles[r["role"]]["prs_merged"] += 1 if r["merged"] else 0
            if r["model"] and r["model"] != "-":
                models_prs[r["model"]] += 1
    for k, v in (by_role or {}).items():
        roles[k].update(sessions=v["sessions"], hours=round(v["seconds"] / 3600, 1), usd=v["usd"],
                        unpriced=v["unpriced"], estimated=v["estimated"])
    return {"humans": dict(sorted(humans.items())), "human_authors": dict(sorted(authors.items())),
            "agents_by_role": dict(sorted(roles.items())), "prs_by_model": dict(models_prs.most_common())}


def milestones(prod, form, tasks):
    """Per paper: the cumulative cost of its sessions until its acceptance (merge of the pull request
    that added it) and until its Lean verification (level 2), when reached."""
    acc = {x["paper"]: x for x in (prod or {}).get("papers", []) if x["paper"]}
    out = {}
    for p in form["papers"]:
        k = p["paper"]
        ts = [t for t in tasks if t["paper"] == k]
        a = acc.get(k)
        at = iso_utc(a.get("accepted_at")) if a and a.get("accepted_at") else None
        vt = p.get("verified_at")
        out[k] = {"accepted_at": at, "verified_at": vt, "sessions": len(ts),
                  "usd_total": round(sum(t["usd"] or 0 for t in ts), 2),
                  "unpriced_total": sum(1 for t in ts if t["usd"] is None),
                  "estimated_total": sum(1 for t in ts if t.get("estimated")),
                  "estimated_to_acceptance": sum(1 for t in ts if t.get("estimated") and t["time"] <= at) if at else None,
                  "estimated_to_verification": sum(1 for t in ts if t.get("estimated") and t["time"] <= vt) if vt else None,
                  "usd_to_acceptance": round(sum(t["usd"] or 0 for t in ts if t["time"] <= at), 2) if at else None,
                  "unpriced_to_acceptance": sum(1 for t in ts if t["usd"] is None and t["time"] <= at) if at else None,
                  "usd_to_verification": round(sum(t["usd"] or 0 for t in ts if t["time"] <= vt), 2) if vt else None,
                  "unpriced_to_verification": sum(1 for t in ts if t["usd"] is None and t["time"] <= vt) if vt else None}
    return out


# ---------------------------------------------------------------- the repository
def git(repo, *args):
    r = subprocess.run(["git", "-C", repo, "-c", "core.quotePath=false", *args], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def merges(repo):
    """The merge commits of the loop (trailer Incognita-Role): by role, and the PR numbers."""
    out = git(repo, "log", "--format=%s%x1f%(trailers:key=Incognita-Role,valueonly,separator=%x2c)%x1f"
                     "%(trailers:key=Incognita-Reviews,valueonly,separator=%x2c)%x1e", "HEAD")
    by_role, numbers, owner_merged = collections.Counter(), {}, 0
    for rec in out.split("\x1e"):
        f = rec.strip("\n").split("\x1f")
        if len(f) < 3:
            continue
        m = re.search(r"\(#(\d+)\)\s*$", f[0])
        role = f[1].strip()
        if role:
            by_role[role] += 1
            if m:
                numbers[int(m.group(1))] = {"role": role, "reviews": f[2].strip()}
        elif m or f[0].startswith("Merge pull request #"):
            owner_merged += 1
    return {"by_role": dict(sorted(by_role.items())), "by_the_loop": sum(by_role.values()),
            "by_the_owner": owner_merged, "prs": numbers}


def utc(epoch):
    """'YYYY-MM-DD HH:MM:SS' in UTC, the format of the events' times (the server runs in UTC)."""
    return datetime.datetime.fromtimestamp(epoch, datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def iso_utc(s):
    """An ISO time of GitHub ('2026-11-16T10:00:00Z') in the format of the events' times."""
    return (s or "").replace("T", " ").replace("Z", "")[:19] or None


# Lean declarations (at the start of a line, after attributes and modifiers).
DECL_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                     r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|alias|example|opaque|axiom)\b")
# A line at column 0 that ends the declaration before it (for the length of a proof).
TOP_RE = re.compile(r"^(?:@\[|/--|/-!|--|#|section\b|namespace\b|end\b|open\b|variable\b|attribute\b|set_option\b|"
                    r"universe\b|noncomputable section|private\b|protected\b|noncomputable\b|theorem\b|lemma\b|def\b|"
                    r"abbrev\b|instance\b|structure\b|class\b|inductive\b|alias\b|example\b|opaque\b|axiom\b|import\b)")
DEPRECATED_RE = re.compile(r"@\[\s*deprecated\b")


def lean_counts(text):
    """{files, lines, theorems, defs, deprecated} of one .lean file."""
    c = collections.Counter(files=1, lines=text.count("\n") + (0 if text.endswith("\n") or not text else 1))
    for line in text.splitlines():
        m = DECL_RE.match(line)
        if m:
            k = m.group(1)
            c["theorems" if k in ("theorem", "lemma") else "defs" if k in ("def", "abbrev") else "others"] += 1
    c["deprecated"] = len(DEPRECATED_RE.findall(text))
    return c


def proof_lengths(text):
    """[(name, lines)] of the theorems and lemmas of a file: from the declaration to the next top-level
    line, without the trailing blank lines."""
    lines = text.splitlines()
    out = []
    starts = [i for i, x in enumerate(lines) if DECL_RE.match(x)]
    for i in starts:
        m = DECL_RE.match(lines[i])
        if m.group(1) not in ("theorem", "lemma"):
            continue
        j = i + 1
        while j < len(lines) and not (lines[j][:1].strip() and TOP_RE.match(lines[j])):
            j += 1
        while j > i + 1 and not lines[j - 1].strip():
            j -= 1
        name = re.search(r"\b(?:theorem|lemma)\s+(\S+)", lines[i])
        out.append((name.group(1) if name else "?", j - i))
    return out


def daily_files(repo, wanted, *paths):
    """The text files of the last commit of each day on the first-parent line of HEAD, oldest day first:
    ([(day, {path: blob})], {blob: text}), for the paths that `wanted` accepts (under `paths`, if given)."""
    days = {}
    for line in git(repo, "log", "--first-parent", "--format=%H %ct", "HEAD").splitlines():
        sha, ct = line.split()
        days.setdefault(utc(int(ct))[:10], sha)   # newest first: the day's last commit
    trees, blobs = [], set()
    for d in sorted(days):
        files = {}
        for row in git(repo, "ls-tree", "-r", days[d], "--", *paths).splitlines():
            meta, path = row.split("\t", 1)
            if meta.split()[1] == "blob" and wanted(path):
                files[path] = meta.split()[2]
        blobs.update(files.values())
        trees.append((d, files))
    texts = {}
    if blobs:
        r = subprocess.run(["git", "-C", repo, "cat-file", "--batch"],
                           input=("\n".join(sorted(blobs)) + "\n").encode(), capture_output=True)
        data, k = r.stdout, 0
        while k < len(data):
            nl = data.index(b"\n", k)
            head = data[k:nl].decode().split()
            if len(head) < 3:
                break
            size = int(head[2])
            texts[head[0]] = data[nl + 1:nl + 1 + size].decode("utf-8", "replace")
            k = nl + 1 + size + 1
    return trees, texts


def lean_history(repo):
    """The Lean library under Incognita/ and Statements/: per day (the last commit of the day on the
    first-parent line of HEAD) files, lines, theorems and lemmas, defs, deprecated aliases; and the
    distribution of the proof lengths now."""
    trees, texts = daily_files(repo, lambda p: p.endswith(".lean"), "Incognita", "Statements")
    counts = {b: lean_counts(t) for b, t in texts.items()}
    series = []
    for d, files in trees:
        row = {"day": d}
        for part in ("Incognita", "Statements"):
            c = sum((counts.get(b, collections.Counter()) for p, b in files.items() if p.startswith(part + "/")),
                    collections.Counter())
            row[part] = {k: c.get(k, 0) for k in ("files", "lines", "theorems", "defs", "deprecated")}
        series.append(row)
    lengths = []
    if series:
        for p, b in trees[-1][1].items():
            if p.startswith("Incognita/"):
                lengths += [(p, n, k) for n, k in proof_lengths(texts.get(b, ""))]
    ks = sorted(k for _, _, k in lengths)
    buckets = collections.OrderedDict((b, 0) for b in ("1-5", "6-20", "21-50", "51-100", "101-200", ">200"))
    for k in ks:
        b = "1-5" if k <= 5 else "6-20" if k <= 20 else "21-50" if k <= 50 else "51-100" if k <= 100 \
            else "101-200" if k <= 200 else ">200"
        buckets[b] += 1
    return {"series": series, "proofs": {"count": len(ks), "median": median(ks), "max": ks[-1] if ks else None,
                                         "buckets": dict(buckets),
                                         "longest": [{"name": n, "file": p, "lines": k} for p, n, k in
                                                     sorted(lengths, key=lambda x: -x[2])[:5]]}}


# The size of the project, by part (owner, 2026-12-22): what it produces (Lean, LaTeX) and its
# infrastructure, i.e. what runs the loop: scripts, their tests, and the texts the agents follow.
INFRA_PARTS = (("scripts", "Scripts"), ("tests", "Tests"), ("rules", "Rules and roles"))
TEXT_EXT = (".py", ".sh", ".lean", ".yml", ".yaml", ".md", ".tex", ".sty", ".toml", ".html")


def size_part(path):
    """The part of the project a file counts in (None: data, texts about the literature, copies)."""
    top, name = path.split("/")[0], path.split("/")[-1]
    if not path.endswith(TEXT_EXT) or path.startswith("agents/rubrics/tauceti/"):   # a copy of Tau Ceti's
        return None
    if top in ("Incognita", "Statements"):
        return "lean" if path.endswith(".lean") else None
    if top == "papers":
        return "latex" if path.endswith(".tex") else None
    if top == "tests" or (top == "scripts" and name.startswith("test-")):
        return "tests"
    if top in ("scripts", ".github"):
        return "scripts"
    if top in ("agents", "templates") or path in ("AGENTS.md", "CLAUDE.md", "CONTRIBUTING.md", "docs/writing.md"):
        return "rules"
    return None


def function_lengths(path, text):
    """[(name, lines)] of the functions of a script: Python (top level and methods), or shell: from
    `name() {` at the start of a line to the first line not indented that ends with `}`."""
    out = []
    if path.endswith(".py"):
        try:
            tree = ast.parse(text)
        except (SyntaxError, ValueError):
            return out
        for x in tree.body:
            for f in (x.body if isinstance(x, ast.ClassDef) else [x]):
                if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    out.append((f.name, f.end_lineno - f.lineno + 1))
    elif path.endswith(".sh"):
        lines, i = text.splitlines(), 0
        while i < len(lines):
            m = re.match(r"([A-Za-z_][A-Za-z0-9_-]*)\(\) *\{", lines[i])
            j = i
            if m and not re.search(r"\}\s*(#.*)?$", lines[i]):
                j = next((k for k in range(i + 1, len(lines)) if re.match(r"\}|\S.*\}\s*$", lines[k])), i)
            if m:
                out.append((m.group(1), j - i + 1))
            i = j + 1
    return out


def project_size(repo):
    """Lines per day of the Lean library, the papers' LaTeX and the infrastructure (INFRA_PARTS); and,
    now, the longest files of the infrastructure and the longest functions of its scripts."""
    trees, texts = daily_files(repo, size_part)
    count = {b: len(t.splitlines()) for b, t in texts.items()}
    series = []
    for d, files in trees:
        row = dict({"day": d, "lean": 0, "latex": 0}, **{k: 0 for k, _ in INFRA_PARTS})
        for p, b in files.items():
            row[size_part(p)] += count.get(b, 0)
        row["infrastructure"] = sum(row[k] for k, _ in INFRA_PARTS)
        series.append(row)
    now_files = trees[-1][1] if trees else {}
    infra = [(p, b) for p, b in now_files.items() if size_part(p) in dict(INFRA_PARTS)]
    files = sorted(((count.get(b, 0), p) for p, b in infra), key=lambda x: (-x[0], x[1]))
    funcs = sorted(((n, name, p) for p, b in infra if size_part(p) == "scripts"
                    for name, n in function_lengths(p, texts.get(b, ""))), key=lambda x: (-x[0], x[1]))
    return {"series": series, "longest_files": [{"file": p, "lines": n} for n, p in files[:5]],
            "longest_functions": [{"name": f, "file": p, "lines": n} for n, f, p in funcs[:5]]}


TO_CHECK_RE = re.compile(r"\(\s*to be checked\s*\)", re.I)


def literature(repo):
    """References of literature/bibliography.json, source notes, and "(to be checked)" in the Lean
    files and the papers."""
    try:
        with open(os.path.join(repo, "literature", "bibliography.json"), encoding="utf-8") as f:
            refs = len(json.load(f))
    except (FileNotFoundError, ValueError):
        refs = None
    notes = sorted(x for x in os.listdir(os.path.join(repo, "literature", "notes"))
                   if x.endswith(".md") and x not in ("TEMPLATE.md", "README.md")) \
        if os.path.isdir(os.path.join(repo, "literature", "notes")) else []
    marks = {"lean": collections.Counter(), "papers": collections.Counter()}
    for top, kind, ext in (("Incognita", "lean", ".lean"), ("Statements", "lean", ".lean"), ("papers", "papers", ".tex")):
        for d, _dirs, files in os.walk(os.path.join(repo, top)):
            for fn in files:
                if not fn.endswith(ext) or (kind == "papers" and fn != "paper.tex"):
                    continue
                path = os.path.join(d, fn)
                with open(path, encoding="utf-8", errors="replace") as f:
                    n = len(TO_CHECK_RE.findall(f.read()))
                if n:
                    marks[kind][os.path.relpath(path, repo).replace(os.sep, "/")] = n
    return {"references": refs, "source_notes": len(notes),
            "to_be_checked": {k: {"occurrences": sum(v.values()), "files": dict(sorted(v.items()))} for k, v in marks.items()}}


def directions(repo, C, prs):
    """Candidate directions (roadmaps/*/directions.md) per roadmap: total, open, taken (an open paper
    pull request of the roadmap names the entry in its description), done (a paper on main lists it
    in META.toml), dropped."""
    tree = C.Tree(repo)
    out = {}
    for r in tree.ls("roadmaps"):
        text = tree.read("roadmaps/%s/directions.md" % r)
        if text is None or not C.ROADMAP_NAME.match(r):
            continue
        try:
            items = {i: (s, d) for i, s, d in C.items(tree, r) if re.match(r"^C\d+$", i)}
        except C.Fail:
            continue
        open_prs = [p for p in prs or [] if p["state"] == "open" and p["role"] == "write-paper" and p["target"] == r]
        row = collections.Counter(total=len(items))
        for i, (s, _d) in items.items():
            taken = any(re.search(r"\b%s\b" % i, p["body"] + " " + p["title"]) for p in open_prs)
            k = "dropped" if s == "dropped" else "done" if s == "covered" else "taken" if taken else "open"
            row[k] += 1
        out[r] = {k: row.get(k, 0) for k in ("total", "open", "taken", "done", "dropped")}
        if prs is None:
            out[r]["taken"] = None
    return out


LEAN_PAPER_REF = re.compile(r"\bIncognita\.(?:Statements\.)?(P\d{3})\b")


def reuse(repo, C, interest_scores=None):
    """Who did the research, and how papers build on one another (owner, 2026-12-02: the "house of
    cards" shows the autonomy of the research). Per paper on main: its origin (META.toml, AGENTS.md
    5.1; "unknown" if absent), the library papers it cites (depends_on), those that cite it, and, in
    Lean, the other papers whose declarations its files (Incognita/<prefix>/) name."""
    tree = C.Tree(repo)
    ps = sorted(C.papers(tree), key=lambda q: q.num)
    cites = {p.prefix: sorted({d[0] for d in p.deps()}) for p in ps}
    lean = {}
    for p in ps:
        used = set()
        for root, _d, files in os.walk(os.path.join(repo, "Incognita", p.prefix)):
            for f in files:
                if f.endswith(".lean"):
                    with open(os.path.join(root, f), encoding="utf-8", errors="replace") as fh:
                        used |= set(LEAN_PAPER_REF.findall(fh.read()))
        used.discard(p.prefix)
        lean[p.prefix] = sorted(used)
    papers = {}
    for p in ps:
        papers[p.prefix] = {"origin": p.meta.get("origin") or "unknown", "kind": p.kind,
                            "depends_on": cites[p.prefix],
                            "cited_by": sorted(q for q in cites if p.prefix in cites[q]),
                            "lean_uses": lean[p.prefix],
                            "lean_used_by": sorted(q for q in lean if p.prefix in lean[q]),
                            "interest": (interest_scores or {}).get(p.prefix)}
    by_origin = collections.defaultdict(lambda: {"papers": 0, "citing": 0, "cited": 0, "interest": []})
    for k, v in papers.items():
        o = by_origin[v["origin"]]
        o["papers"] += 1
        o["citing"] += bool(v["depends_on"])
        o["cited"] += bool(v["cited_by"])
        if v["interest"] is not None:
            o["interest"].append(v["interest"])
    return {"papers": papers,
            "edges": sum(len(v["depends_on"]) for v in papers.values()),
            "lean_edges": sum(len(v["lean_uses"]) for v in papers.values()),
            "share_citing": round(sum(bool(v["depends_on"]) for v in papers.values()) / len(papers), 2) if papers else None,
            "by_origin": {o: {"papers": v["papers"], "citing": v["citing"], "cited": v["cited"],
                              "interest_mean": round(mean(v["interest"]), 2) if v["interest"] else None}
                          for o, v in sorted(by_origin.items())}}


def formalisation(repo, C, audit=None):
    """audit: the statuses of `lake exe audit --status`, as on the main page and in the PDFs (site.py
    --audit); None: the proof markers."""
    tree = C.Tree(repo)
    ps, certs = C.certify(tree, audit)
    papers, levels = [], collections.Counter()
    for p in sorted(ps, key=lambda q: q.num):
        c = certs[p.prefix]
        k = sum(1 for s in c.frozen.values() if s == "proved")
        name = c.status if c.status in ("disputed", "withdrawn") else C.LEVEL_NAMES[c.level]
        levels["%d %s" % (c.level, name)] += 1
        title = re.sub(r"\s+", " ", re.sub(r"\\\\(\[[^\]]*\])?", " ", getattr(p, "title", "") or "")).strip()
        req_n = len(getattr(c, "required", ()) or ())
        cov_n = req_n - len(getattr(c, "missing", ()) or ())
        papers.append({"paper": p.prefix, "dir": p.dir, "title": title, "kind": p.kind, "roadmap": p.roadmap,
                       "version": p.version, "level": c.level, "status": name, "frozen": len(c.frozen), "proved": k,
                       "required": req_n, "covered": cov_n, "results_proved": len(C.proved_results(c)),
                       "human_authors": [a for a in p.human_authors if isinstance(a, str)]
                       if isinstance(p.human_authors, list) else [],
                       "refuted": sum(1 for s in c.frozen.values() if s == "refuted"),
                       "errata": len(C.entries(p.errata, ("E",))),
                       "errata_open": len([e for e in C.entries(p.errata, ("E",)) if not e[1] and not e[2]]),
                       "corrections": len(C.entries(p.corrections, ("SC",))),
                       "corrections_resolved": len([e for e in C.entries(p.corrections, ("SC",)) if e[2]])})
    # Over time: the day each lock (frozen statement) and each proof marker reached the branch.
    log = git(repo, "log", "--reverse", "--diff-filter=A", "--format=@%ct", "--name-only", "HEAD", "--",
              "Statements", "catalogue/results")
    day, when, events = None, None, []
    for line in log.splitlines():
        if line.startswith("@"):
            when = utc(int(line[1:]))
            day = when[:10]
            continue
        m = re.match(r"^Statements/(P\d{3})/(.+)\.lock$", line)
        if m:
            events.append((day, m.group(1), "frozen", when))
        m = re.match(r"^catalogue/results/(P\d{3})-(.+)\.toml$", line)
        if m:
            events.append((day, m.group(1), "proved", when))
    # A Lean-verified paper (level 2 or more): verified when its last lock or proof marker arrived.
    for x in papers:
        ts = [e[3] for e in events if e[1] == x["paper"]]
        x["verified_at"] = max(ts) if certs[x["paper"]].verified and ts else None
    timeline = collections.defaultdict(list)
    tot = collections.defaultdict(lambda: [0, 0])
    for d, p, what, _ in events:
        tot[p][0 if what == "frozen" else 1] += 1
        if timeline[p] and timeline[p][-1][0] == d:
            timeline[p][-1] = [d, tot[p][0], tot[p][1]]
        else:
            timeline[p].append([d, tot[p][0], tot[p][1]])
    return {"papers": papers, "levels": dict(sorted(levels.items())), "timeline": dict(sorted(timeline.items())),
            "frozen": sum(p["frozen"] for p in papers), "proved": sum(p["proved"] for p in papers)}


# ---------------------------------------------------------------- nights: events and night reports
REPORT_HEAD = re.compile(r"^# Night report (\S+)\s*$", re.M)
REPORT_SPAN = re.compile(r"^(\d{4}-\d{2}-\d{2} \d{2}:\d{2}) → (\d{4}-\d{2}-\d{2} \d{2}:\d{2}) \(server time\)\. "
                         r"Stopped: (.*?)\.?\s*$", re.M)
# One line per CLI of the night since 2026-12-18 (crossed nights): the Claude line (claude.ai) is read
# when there is one, so that the usage figures stay Claude's; otherwise the only line (a Gemini night).
REPORT_USAGE = re.compile(r"^Weekly usage of the subscription([^:]*): (.*?) at the start, (.*?) at the end; "
                          r"cap ([^;]*?)(?:; weekly reset ([^;]*?))?\.\s*$", re.M)
REPORT_TASK = re.compile(r"^- (\d{2}):(\d{2}) (\S+) (\S+): (.*)$")
# The session of a task event: "(turns N, Ss, $C)" or "(exit R, Ss)", since 2026-11-19 with ", model M"
# before the parenthesis closes (older events have none: model "unrecorded").
# "$?": no cost reported directly by the CLI (Gemini through agy reports tokens from its transcripts
# since 2026-12-01, converted to API-equivalent USD via API_PRICING below when the model is known).
# A session whose cost cannot be determined is never counted as $0: it is "unpriced".
SESSION_RE = re.compile(r"\(turns (\d+|\?), (\d+)s, \$([0-9.]+|\?)(?:, model (?P<model>[A-Za-z0-9._:\[\]-]+))?"
                        r"(?:, tokens in (?P<tin>\d+) cached (?P<tcached>\d+) out (?P<tout>\d+))?"
                        r"(?:, rev (?P<rev>[0-9a-f]{7,40}))?\)\s*$")
EXIT_RE = re.compile(r"\(exit (-?\d+), (\d+)s(?:, model (?P<model>[A-Za-z0-9._:\[\]-]+))?"
                     r"(?:, tokens in (?P<tin>\d+) cached (?P<tcached>\d+) out (?P<tout>\d+))?"
                     r"(?:, rev (?P<rev>[0-9a-f]{7,40}))?\)\s*$")
MADE_RE = re.compile(r"\b(?:pr|draft) #(\d+)\b")

# Official Google AI Studio / Vertex AI Standard Paid Tier API pricing (USD per 1M tokens: uncached
# input, implicit cached input [-95%], output including thinking tokens), flat across the 1M context
# window. Each model maps to (effective_from_date_inclusive, (in, cached, out)), newest first; a
# session uses the latest rate effective on or before its UTC date (YYYY-MM-DD). Carbon and Argon
# doubled on 2026-12-01 (2/0.10/10 -> 4/0.20/20). Matched by model prefix so effort suffixes inherit
# their model's rate; unknown or future models remain "unpriced" until added here.
API_PRICING_DATE = "2026-12-01"
ESTIMATE_MIN = 5   # sessions with tokens of a price family needed to estimate the others from their duration
API_PRICING = (
    ("gemini-4-neon", (("2026-01-01", (3.00, 0.15, 15.00)),)),
    ("gemini-4-carbon", (("2026-12-01", (4.00, 0.20, 20.00)), ("2026-01-01", (2.00, 0.10, 10.00)))),
    ("gemini-4-argon", (("2026-12-01", (4.00, 0.20, 20.00)), ("2026-01-01", (2.00, 0.10, 10.00)))),
    ("gemini-4-hydrogen", (("2026-01-01", (1.50, 0.075, 7.50)),)),
)


def price_family(model):
    """The API_PRICING prefix a model is priced by, or None."""
    m = (model or "").lower()
    return next((prefix for prefix, _ in API_PRICING
                 if m == prefix or m.startswith(prefix + "-") or m.startswith(prefix + ":")), None)


def estimate_usd(model, tok, when=None):
    """API-equivalent USD from recorded token counts and API_PRICING (at UTC date `when`, YYYY-MM-DD,
    defaulting to the latest rate), or None if unknown."""
    if not model or not tok:
        return None
    m = model.lower()
    day = (when or "")[:10]
    for prefix, schedule in API_PRICING:
        if m == prefix or m.startswith(prefix + "-") or m.startswith(prefix + ":"):
            rate = schedule[0][1]
            if day:
                for start, r in schedule:
                    if day >= start:
                        rate = r
                        break
                else:
                    rate = schedule[-1][1]
            p_in, p_cached, p_out = rate
            return (tok["in"] * p_in + tok["cached"] * p_cached + tok["out"] * p_out) / 1_000_000.0
    return None


def pct(s):
    m = re.match(r"\s*(\d+(?:\.\d+)?) %", s or "")
    return float(m.group(1)) if m else None


def parse_report(body):
    m = REPORT_HEAD.search(body)
    if not m:
        return None
    rep = {"night": m.group(1), "start": None, "end": None, "stopped": None, "usage_start": None,
           "usage_end": None, "cap": None, "tasks": []}
    s = REPORT_SPAN.search(body)
    if s:
        rep["start"], rep["end"], rep["stopped"] = s.group(1), s.group(2), s.group(3)
    us = list(REPORT_USAGE.finditer(body))
    u = next((x for x in us if "claude.ai" in x.group(1)), us[0] if us else None)
    rep["usage_cli"] = ("agy" if "agy" in u.group(1) else "claude") if u else None
    if u:
        rep["usage_start"], rep["usage_end"], rep["cap"] = pct(u.group(2)), pct(u.group(3)), pct(u.group(4))
    lines = body.split("\n")
    if "Tasks:" in lines and rep["start"]:
        # The task list of a night report is the whole events.tsv of its night (every run of it),
        # in order, to the minute: a time earlier than the one before is on the next day.
        day = datetime.date.fromisoformat(rep["night"]) if re.match(r"^\d{4}-\d{2}-\d{2}$", rep["night"]) \
            else datetime.date.fromisoformat(rep["start"][:10])
        last = None
        for line in lines[lines.index("Tasks:") + 1:]:
            t = REPORT_TASK.match(line)
            if not t:
                if line.startswith("</details>"):
                    break
                continue
            hm = (int(t.group(1)), int(t.group(2)))
            if last is not None and hm < last:
                day += datetime.timedelta(days=1)
            last = hm
            rep["tasks"].append(("%s %02d:%02d:00" % (day.isoformat(), hm[0], hm[1]), "task", t.group(3),
                                 t.group(4), t.group(5)))
    return rep


def session(text):
    """(outcome, turns, seconds, usd, model) of the text of a task event."""
    w = text.split()
    outcome = w[0] if w else "?"
    m = SESSION_RE.search(text)
    if m:
        return (outcome, None if m.group(1) == "?" else int(m.group(1)), int(m.group(2)),
                None if m.group(3) == "?" else float(m.group(3)), m.group(4))
    m = EXIT_RE.search(text)
    if m:
        return outcome, None, int(m.group(2)), None, m.group(3)
    return outcome, None, None, None, None


def session_tokens(text):
    """{"in", "cached", "out"} of the text of a task event when recorded (agy sessions), else None."""
    m = SESSION_RE.search(text) or EXIT_RE.search(text)
    if m and m.group("tin") is not None:
        return {"in": int(m.group("tin")), "cached": int(m.group("tcached")), "out": int(m.group("tout"))}
    return None


def session_rev(text):
    """Short commit SHA of main recorded on a task event (rules version), else None."""
    m = SESSION_RE.search(text) or EXIT_RE.search(text)
    return m.group("rev") if m and m.group("rev") else None


def zero_tokens():
    return {"in": 0, "cached": 0, "out": 0}


def add_tokens(d, tok):
    if tok:
        for k in ("in", "cached", "out"):
            d[k] += tok[k]


def sum_tokens(toks):
    d = zero_tokens()
    for tok in toks:
        add_tokens(d, tok)
    return d


def nights(issue_comments):
    """(events, reports, warnings): events [(night, time, kind, role, target, text, source)], the
    lines of the blocks and, for what no block covers, the task lists of the night reports."""
    warnings, seen, events, reports = [], set(), [], []
    parts = collections.defaultdict(dict)
    for c in issue_comments or []:
        if (c.get("user") or {}).get("login") != OWNER:
            continue
        body = c.get("body") or ""
        for night, part, total, declared, rows in read_blocks(body):
            parts[night][part] = total
            if len(rows) != declared:
                warnings.append("events of the night of %s, part %d/%d: %d lines instead of %d"
                                % (night, part, total, len(rows), declared))
            for line in rows:
                if (night, line) in seen:
                    continue
                seen.add((night, line))
                events.append((night, *line.split("\t"), "events"))
        if MARKER.match(body.split("\n", 1)[0]) and body.split("\n", 1)[0].startswith("<!-- incognita:night-report:"):
            rep = parse_report(body)
            if rep:
                reports.append(rep)
    for night, ps in parts.items():
        total = max(ps.values())
        missing = [k for k in range(1, total + 1) if k not in ps]
        if missing:
            warnings.append("events of the night of %s: parts %s missing" % (night, ", ".join(map(str, missing))))
    covered = {(e[0], e[1][:16], e[3], e[4], e[5].split(" ", 1)[0]) for e in events if e[2] == "task"}
    have = set()
    for rep in sorted(reports, key=lambda r: r["start"] or ""):
        for t in rep["tasks"]:
            k = (rep["night"], t[0][:16], t[2], t[3], t[4].split(" ", 1)[0])
            if k in covered or k in have:
                continue
            have.add(k)
            events.append((rep["night"], *t, "report"))
    events.sort(key=lambda e: (e[1], e[0]))
    return events, reports, warnings


def category(role):
    if role.startswith("rubric-"):
        return "rubrics"
    return "reviews" if role in REVIEW_ROLES else "writing"


# The stages of a paper's way (AGENTS.md 5.5): the role of a session gives its stage; a review, a
# rubric or a fix round belongs to the stage of the pull request it works on.
STAGES = ("writing", "refereeing", "acceptance", "statements", "proofs", "gardening", "bibliography", "other")
STAGE_OF_ROLE = {"write-paper": "writing", "draft-judge": "writing", "referee-scope": "refereeing", "referee-proofs": "refereeing",
                 "revise": "refereeing", "formalize-statements": "statements", "review-statements": "statements",
                 "prove": "proofs", "garden": "gardening", "bibliographer": "bibliography"}


def stage_of(role, pr_role):
    if role in ("review-pr", "fix-pr") or role.startswith("rubric-"):
        return "refereeing" if pr_role in ("write-paper", "revise") else STAGE_OF_ROLE.get(pr_role or "", "other")
    return STAGE_OF_ROLE.get(role, "other")


def cost(events, reports, prinfo, merged_prs):
    tasks = []
    created = {}   # PR -> (role, paper) of the session that opened it
    for night, time, kind, role, target, text, src in events:
        if kind != "task":
            continue
        outcome, turns, secs, usd, model = session(text)
        tok = session_tokens(text)
        if usd is None and tok is not None:
            usd = estimate_usd(model, tok, time)
        m = MADE_RE.search(text)
        pm = PAPER_DIR.match(target)
        if m:
            created.setdefault(int(m.group(1)), (role, pm.group(1) if pm else None))
        w = text.split()
        tasks.append({"night": night, "time": time, "role": role, "target": target, "outcome": outcome,
                      "detail": w[1] if len(w) > 1 else "", "turns": turns, "seconds": secs, "usd": usd,
                      "tokens": tok, "model": model or "unrecorded", "rev": session_rev(text),
                      "made": int(m.group(1)) if m else None,
                      "paper": pm.group(1) if pm else None, "quota_cut": "quota-cut" in w[:3], "source": src})

    # Sessions of a priced model (API_PRICING) recorded with neither a cost nor token counts (Gemini
    # through agy before 2026-12-01: its transcripts were not read then, and are gone) get the tokens per
    # second of the sessions of the same price family that recorded tokens (at least ESTIMATE_MIN of
    # them), priced at the session's own date like any other (estimate_usd); they are flagged
    # "estimated", and every cost shown that contains one says so (cost_cell). Their tokens are not
    # added to the token totals. Without such a basis they stay unpriced: never $0.
    basis = collections.defaultdict(lambda: {"sessions": 0, "seconds": 0, "tokens": zero_tokens()})
    for t in tasks:
        f = price_family(t["model"])
        if f and t["tokens"] and any(t["tokens"].values()) and t["seconds"]:
            b = basis[f]
            b["sessions"] += 1
            b["seconds"] += t["seconds"]
            add_tokens(b["tokens"], t["tokens"])
    basis = {f: b for f, b in basis.items() if b["sessions"] >= ESTIMATE_MIN}
    for t in tasks:
        f = price_family(t["model"])
        t["estimated"] = t["usd"] is None and t["tokens"] is None and f in basis and bool(t["seconds"])
        if t["estimated"]:
            b = basis[f]
            t["usd"] = estimate_usd(t["model"], {k: v * t["seconds"] / b["seconds"] for k, v in b["tokens"].items()},
                                    t["time"])

    def pr_role(n):
        if n in prinfo:
            return prinfo[n]["role"]
        return created.get(n, (None,))[0] or (merged_prs.get(n) or {}).get("role")

    def pr_paper(n):
        if n in prinfo and prinfo[n]["paper"]:
            return prinfo[n]["paper"]
        return created.get(n, (None, None))[1]

    def is_lean(n):
        if n in prinfo:
            return prinfo[n]["role"] in LEAN_ROLES or prinfo[n].get("lean", False)
        return created.get(n, (None,))[0] in LEAN_ROLES or (merged_prs.get(n) or {}).get("role") in LEAN_ROLES

    # usd: the sum of the known and estimated costs; unpriced: the sessions whose cost is unknown (never
    # counted as $0); estimated: the sessions whose cost in usd is an estimate (above).
    def add(d, t):
        d["sessions"] += 1
        d["seconds"] += t["seconds"] or 0
        d["usd"] += t["usd"] or 0
        d["unpriced"] += t["usd"] is None
        d["estimated"] += t["estimated"]
        add_tokens(d["tokens"], t["tokens"])

    def zero():
        return {"sessions": 0, "seconds": 0, "usd": 0.0, "unpriced": 0, "estimated": 0, "tokens": zero_tokens()}

    by_role = collections.defaultdict(lambda: {"sessions": 0, "ok": 0, "fail": 0, "skip": 0, "seconds": 0,
                                               "usd": 0.0, "unpriced": 0, "estimated": 0, "tokens": zero_tokens(),
                                               "turns": 0})
    per_paper = collections.defaultdict(lambda: {c: zero() for c in ("writing", "reviews", "rubrics")})
    per_pr = collections.defaultdict(lambda: {c: zero() for c in ("writing", "reviews", "rubrics")})
    by_stage = {s: zero() for s in STAGES}
    by_model = collections.defaultdict(zero)
    for t in tasks:
        r = by_role[t["role"]]
        r["sessions"] += 1
        r[t["outcome"] if t["outcome"] in ("ok", "fail", "skip") else "fail"] += 1
        r["seconds"] += t["seconds"] or 0
        r["usd"] += t["usd"] or 0
        r["unpriced"] += t["usd"] is None
        r["estimated"] += t["estimated"]
        add_tokens(r["tokens"], t["tokens"])
        r["turns"] += t["turns"] or 0
        pr = int(t["target"]) if t["target"].isdigit() else t["made"]
        paper = t["paper"] or (pr_paper(pr) if pr else None)
        t["pr"], t["paper"] = pr, paper
        t["stage"] = stage_of(t["role"], pr_role(pr) if pr else None)
        if t["role"] == "fix-pr" and t["target"] == "main":
            t["stage"] = "other"
        add(by_stage[t["stage"]], t)
        add(by_model[t["model"]], t)
        cat = category(t["role"])
        if paper:
            add(per_paper[paper][cat], t)
        if pr and is_lean(pr):
            add(per_pr[pr][cat], t)
    # Per night: the sessions, the waits, the usage (night reports: start and end of every run).
    nights_out = collections.OrderedDict()
    keys = sorted({e[0] for e in events} | {r["night"] for r in reports})
    for k in keys:
        nt = [t for t in tasks if t["night"] == k]
        ne = [e for e in events if e[0] == k]
        runs = sorted([r for r in reports if r["night"] == k], key=lambda r: r["start"] or "")
        waits = collections.Counter()
        for e in ne:
            if e[2] == "quota-wait":
                m = re.match(r"(\d+)s(?: \((.*?)\))?", e[5])
                if m:
                    why = m.group(2) or "?"
                    why = ("rate limit" if why.startswith("rate limit") else "usage unknown" if why.startswith("usage unknown")
                           else "five-hour window" if "five-hour" in why else why)
                    waits[why] += int(m.group(1))
        readings = [(float(e[5].split()[1]), e[5].split()[-1]) for e in ne if e[2] == "usage" and e[5].startswith("ok ")
                    and re.match(r"^\d+(\.\d+)?$", e[5].split()[1] if len(e[5].split()) > 1 else "")]
        # A crossed night reads both CLIs: Claude's readings only (source agent or lean), as the report line.
        if any(src != "agy" for _, src in readings):
            readings = [r for r in readings if r[1] != "agy"]
        readings = [w for w, _ in readings]
        deltas = [r["usage_end"] - r["usage_start"] for r in runs
                  if r["usage_start"] is not None and r["usage_end"] is not None and r["usage_end"] >= r["usage_start"]]
        sources = sorted({e[6] for e in ne})
        nights_out[k] = {
            "sessions": len(nt), "ok": sum(1 for t in nt if t["outcome"] == "ok"),
            "fail": sum(1 for t in nt if t["outcome"] == "fail"), "skip": sum(1 for t in nt if t["outcome"] == "skip"),
            "seconds": sum(t["seconds"] or 0 for t in nt), "usd": round(sum(t["usd"] or 0 for t in nt), 2),
            # Claude's sessions only (a crossed night): the cost a point of Claude's weekly usage pays for.
            "usd_claude": round(sum(t["usd"] or 0 for t in nt if not str(t["model"]).startswith("gemini")), 2),
            "usage_cli": runs[-1].get("usage_cli") if runs else None,
            "unpriced": sum(1 for t in nt if t["usd"] is None),
            "estimated": sum(1 for t in nt if t["estimated"]),
            "merges": sum(1 for e in ne if e[2] == "merge") if "events" in sources else None,
            "quota_wait_min": {w: round(s / 60) for w, s in waits.items()} if "events" in sources else None,
            "idle_min": round(sum(int(m.group(1)) for e in ne if e[2] == "idle"
                                  for m in [re.match(r"(\d+)s", e[5])] if m) / 60) if "events" in sources else None,
            "quota_cuts": sum(1 for t in nt if t["quota_cut"]),
            "rate_limits": sum(1 for e in ne if e[2] == "quota"),
            # A stop at the cap: its event, or (nights without events) the reason of the run's report.
            "weekly_cap": max(sum(1 for e in ne if e[2] == "weekly-cap"),
                              sum(1 for r in runs if (r["stopped"] or "").startswith("weekly cap"))),
            "usage_start": runs[0]["usage_start"] if runs else None,
            "usage_end": runs[-1]["usage_end"] if runs else (readings[-1] if readings else None),
            "usage_max": max(readings) if readings else None,
            "usage_points": round(sum(deltas), 1) if deltas else None,
            "cap": runs[-1]["cap"] if runs else None,
            "runs": [{"start": r["start"], "end": r["end"], "stopped": r["stopped"], "usage_start": r["usage_start"],
                      "usage_end": r["usage_end"], "cap": r["cap"]} for r in runs],
            "source": "+".join(sources) or "report"}
    # Dollars per point of Claude's weekly usage: Claude's sessions over Claude's points, never a
    # Gemini night's points or a crossed night's Gemini sessions (Gemini's review of #383).
    pts = [(n["usd_claude"], n["usage_points"]) for n in nights_out.values()
           if n["usage_points"] and n["usage_cli"] != "agy"]
    for r in by_role.values():
        r["usd"] = round(r["usd"], 2)
    for d in list(per_paper.values()) + list(per_pr.values()) + [by_stage, by_model]:
        for c in d.values():
            c["usd"] = round(c["usd"], 2)
    by_stage["acceptance"]["merges"] = sum(1 for e in events if e[2] == "merge")   # collect() takes the trailers'
    return {"sessions": len(tasks), "seconds": sum(t["seconds"] or 0 for t in tasks),
            "by_stage": by_stage,
            "by_model": dict(sorted(by_model.items(), key=lambda kv: -kv[1]["usd"])),
            "_tasks": tasks,
            "usd": round(sum(t["usd"] or 0 for t in tasks), 2),
            "unpriced": sum(1 for t in tasks if t["usd"] is None),
            "estimated": {"sessions": sum(1 for t in tasks if t["estimated"]),
                          "usd": round(sum(t["usd"] for t in tasks if t["estimated"]), 2),
                          "basis": {f: {"sessions": b["sessions"], "hours": round(b["seconds"] / 3600, 1),
                                        "tokens_per_hour": {k: round(3600 * v / b["seconds"])
                                                            for k, v in b["tokens"].items()}}
                                    for f, b in sorted(basis.items())}},
            "tokens": sum_tokens(t["tokens"] for t in tasks),
            "by_role": dict(sorted(by_role.items(), key=lambda kv: -kv[1]["usd"])),
            "per_night": nights_out,
            "per_paper": dict(sorted(per_paper.items())),
            "per_lean_pr": {str(k): dict(v, paper=pr_paper(k)) for k, v in sorted(per_pr.items())},
            "usd_per_weekly_point": round(sum(u for u, _ in pts) / sum(p for _, p in pts), 2) if pts else None,
            "quota": {"sessions_cut": sum(1 for t in tasks if t["quota_cut"]),
                      "rate_limits": sum(n["rate_limits"] for n in nights_out.values()),
                      "weekly_cap_stops": sum(n["weekly_cap"] for n in nights_out.values()),
                      "wait_min": dict(sum((collections.Counter(n["quota_wait_min"] or {}) for n in nights_out.values()),
                                           collections.Counter()))}}


# ---------------------------------------------------------------- everything
def collect(repo=".", fixtures=None, audit=None):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import certify as C  # noqa: E402  (only here: events-block runs without it)

    src, why = source_from(fixtures)
    data = {"generated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
            "repo": REPO, "head": git(repo, "rev-parse", "--short=12", "HEAD").strip() or None,
            "github": {"available": False, "reason": why}, "warnings": []}
    data["formalisation"] = formalisation(repo, C, audit)
    mg = merges(repo)
    data["merges"] = {k: v for k, v in mg.items() if k != "prs"}
    prs, tc, issue_comments = [], {}, None
    if src is not None:
        try:
            prs = [pr_record(p) for p in src.pulls()]
            for r in prs:
                if r["agents"]:
                    tc[r["number"]] = trusted(src.comments(r["number"]))
            n = os.environ.get("INCOGNITA_REPORT_ISSUE")
            if not (n and n.isdigit()):
                n = next((i["number"] for i in src.issues() if i.get("title") == REPORT_TITLE
                          and "pull_request" not in i and (i.get("user") or {}).get("login") == OWNER), None)
            issue_comments = src.comments(int(n)) if n else []
            if not n:
                data["warnings"].append('no issue "%s" found' % REPORT_TITLE)
            data["github"] = {"available": True, "reason": None, "calls": src.calls, "report_issue": int(n) if n else None}
        except Unavailable as e:
            data["github"] = {"available": False, "reason": str(e)}
            prs, tc, issue_comments = [], {}, None
    all_prs = prs
    prs = [r for r in prs if r["agents"]]
    gh_ok = data["github"]["available"]
    if gh_ok:
        data["production"] = production(prs, tc)
        data["quality"] = quality(prs, tc)
        for x in data["quality"]["lean_prs"]:
            x["merged_by_the_loop"] = x["pr"] in mg["prs"]
        data["interest"] = interest(prs, tc)
    else:
        data["production"] = data["quality"] = data["interest"] = None
    scores = {x.get("paper"): x.get("score") for x in ((data.get("interest") or {}).get("papers") or [])}
    data["reuse"] = reuse(repo, C, scores)
    lean_prs = {x["pr"] for x in (data["quality"] or {}).get("lean_prs", [])}
    prinfo = {r["number"]: dict(r, lean=r["number"] in lean_prs) for r in prs}
    tasks = events = None
    if issue_comments is not None:
        events, reports, w = nights(issue_comments)
        data["warnings"] += w
        data["cost"] = cost(events, reports, prinfo, mg["prs"])
        tasks = data["cost"].pop("_tasks")
        # Acceptance: the loop's merges, all of them (merge trailers), not only the nights with events.
        data["cost"]["by_stage"]["acceptance"]["merges"] = mg["by_the_loop"]
        data["cost"]["milestones"] = milestones(data["production"], data["formalisation"], tasks)
        data["nights"] = {"with_events": sorted({e[0] for e in events if e[6] == "events"}),
                          "from_reports_only": sorted({e[0] for e in events if e[6] == "report"}
                                                      - {e[0] for e in events if e[6] == "events"})}
    else:
        data["cost"] = data["nights"] = None
    data["contributors"] = contributors(all_prs, data["formalisation"], tasks,
                                        (data["cost"] or {}).get("by_role")) if gh_ok else None
    if data["contributors"] is not None:
        data["contributors"]["models"] = (data["cost"] or {}).get("by_model")
    data["efficiency"] = efficiency(all_prs, src if gh_ok else None, tasks, events, data["warnings"]) if gh_ok else None
    data["lean"] = lean_history(repo)
    data["size"] = project_size(repo)
    data["literature"] = literature(repo)
    data["directions"] = directions(repo, C, prs if gh_ok else None)
    if gh_ok:
        data["github"]["calls"] = src.calls
    return data


# ---------------------------------------------------------------- HTML fragment
def fmt(x, nd=1):
    if x is None:
        return "–"
    if isinstance(x, float):
        return ("%%.%df" % nd) % x
    return str(x)


def hours(s):
    return fmt(round((s or 0) / 3600, 1))


def money(x):
    return "–" if x is None else "$%.0f" % x if x >= 100 else "$%.2f" % x


def cost_cell(usd, unpriced, estimated):
    """A cost with its sessions of unknown cost (cut sessions, models without a rate): never shown as $0;
    "≈" when it contains estimated sessions (cost()), with their number. `estimated` has no default: a
    caller cannot forget it."""
    est = " (≈, %d estimated)" % estimated if estimated else ""
    if not unpriced:
        return money(usd) + est
    if not usd:
        return "unpriced (%d)" % unpriced
    return "%s%s + %d unpriced" % (money(usd), est, unpriced)


def tokens_cell(tok):
    """In (cached) / out, in millions, when recorded."""
    if not tok or not any(tok.values()):
        return "–"
    return "%.2fM (+%.2fM cached) / %.2fM" % (tok["in"] / 1e6, tok["cached"] / 1e6, tok["out"] / 1e6)


def table(head, rows, num=()):
    e = html.escape
    out = ['<div class="scroll"><table><thead><tr>%s</tr></thead><tbody>'
           % "".join('<th%s>%s</th>' % (' class="n"' if i in num else "", e(h)) for i, h in enumerate(head))]
    for r in rows:
        out.append("<tr>%s</tr>" % "".join('<td%s>%s</td>' % (' class="n"' if i in num else "", c)
                                          for i, c in enumerate(r)))
    if not rows:
        out.append('<tr><td colspan="%d">(none)</td></tr>' % len(head))
    out.append("</tbody></table></div>")
    return "\n".join(out)


def bar(x, top):
    w = 0 if not top or not x else max(2, round(100 * x / top))
    return '<span class="bar" style="width:%dpx"></span>' % w


def pr_link(n):
    return '<a href="https://github.com/%s/pull/%d">#%d</a>' % (html.escape(REPO), n, n)


def fold(title, body, open_by_default=False, id_attr=None):
    attrs = ' id="%s"' % html.escape(id_attr) if id_attr else ""
    op = " open" if open_by_default else ""
    return '<details class="fold"%s%s><summary>%s</summary>%s</details>' % (attrs, op, html.escape(title), body)


def origin_pill(orig):
    o = orig or "unknown"
    cls = "pill-a" if o == "A" else "pill-c" if o == "C" else "pill-b" if o.startswith("B") else ""
    return '<span class="pill %s">%s</span>' % (cls, html.escape(o))


def level_pill(level, status):
    cls = ("pill-bad" if status in ("disputed", "withdrawn")
           else "pill-ok" if level >= 2 else "pill-warn" if level == 1 else "")
    return '<span class="pill %s">%d · %s</span>' % (cls, level, html.escape(status))


def progress_bar(required, covered, results_proved):
    """Stacked inline bar over the results of the paper (required > 0): proved (green: the green box
    of the PDF), frozen but not all proved (amber), not frozen (grey)."""
    w_done = round(100 * results_proved / required, 1)
    w_part = round(100 * (covered - results_proved) / required, 1)
    return ('<span class="prog"><span class="p-done" style="width:%s%%"></span>'
            '<span class="p-part" style="width:%s%%"></span></span>') % (w_done, w_part)


def lean_progress(required, covered, results_proved, percent=False):
    """The Lean progress of a paper, on the Statistics page and on the cards of the main page (site.py):
    counted in results of the paper (required_results; owner, 2026-12-04), not in frozen statements,
    which a result may have several of, or none. In counts on the cards, in percentages on the
    Statistics page, rounded down so that 100 % means all (owner, 2026-12-07). HTML."""
    if not required:
        return html.escape("no results (definitions only)")
    if percent:
        text = "%d %% proved, %d %% frozen, of %d results" % (
            100 * results_proved // required, 100 * covered // required, required)
    else:
        text = "%d/%d results proved, %d/%d frozen" % (results_proved, required, covered, required)
    return progress_bar(required, covered, results_proved) + html.escape(text)


def svg_stacked_rounds(by_round):
    """Stacked vertical bar chart of scope referee defects by round and severity class."""
    scope = (by_round or {}).get("referee-scope") or {}
    if not scope:
        return ""
    rounds = sorted(scope, key=lambda x: int(x) if x.isdigit() else 99)
    totals = [sum(scope[r].get(c, 0) for c in CLASSES) for r in rounds]
    ymax = max(totals) if totals else 0
    if ymax == 0:
        return ""
    colors = {"fatal": "#b42318", "gap": "#d97706", "error": "#205ca4", "unclear": "#7c3aed", "style": "#9ca3af"}
    W, H = 440, 220
    pad_l, pad_r, pad_t, pad_b = 38, 14, 28, 38
    pw, ph = W - pad_l - pad_r, H - pad_t - pad_b
    n = len(rounds)
    slot = pw / max(n, 1)
    bw = min(44, max(16, slot * 0.55))
    parts = ['<div class="fig-card"><svg viewBox="0 0 %d %d" role="img" aria-label="Scope referee defects by round">' % (W, H)]
    parts.append('<text x="%d" y="16" font-size="12" font-weight="700" fill="var(--fg)">Scope referee defects by round</text>' % pad_l)
    # Horizontal grid lines
    for k in range(5):
        val = round(ymax * k / 4)
        y = pad_t + ph - (ph * k / 4)
        parts.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="var(--line)" stroke-width="1"/>' % (pad_l, y, W - pad_r, y))
        parts.append('<text x="%d" y="%.1f" font-size="10" text-anchor="end" fill="var(--muted)">%d</text>' % (pad_l - 6, y + 3, val))
    for i, r in enumerate(rounds):
        cx = pad_l + slot * (i + 0.5)
        x = cx - bw / 2
        y_cur = pad_t + ph
        for cls in CLASSES:
            v = scope[r].get(cls, 0)
            if not v:
                continue
            bh = ph * v / ymax
            y_cur -= bh
            parts.append('<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"><title>Round %s · %s: %d</title></rect>'
                         % (x, y_cur, bw, bh, colors[cls], html.escape(r), cls, v))
        tot = totals[i]
        parts.append('<text x="%.1f" y="%.1f" font-size="10" font-weight="600" text-anchor="middle" fill="var(--fg)">%d</text>'
                     % (cx, y_cur - 4, tot))
        parts.append('<text x="%.1f" y="%d" font-size="10.5" text-anchor="middle" fill="var(--muted)">Round %s</text>'
                     % (cx, H - 20, html.escape(r)))
    # Legend at bottom
    lx = pad_l
    for cls in CLASSES:
        parts.append('<rect x="%d" y="%d" width="9" height="9" rx="2" fill="%s"/>' % (lx, H - 11, colors[cls]))
        parts.append('<text x="%d" y="%d" font-size="9.5" fill="var(--muted)">%s</text>' % (lx + 12, H - 3, cls))
        lx += 58 if cls != "unclear" else 64
    parts.append('</svg><p class="fig-cap">Each defect counted once by ID; blocking defects (fatal, gap, error, unclear) vanish across revision rounds.</p></div>')
    return "".join(parts)


def svg_hbar(items, title, caption="", fmt_val=str, color="var(--accent)"):
    """Horizontal bar chart SVG for [(label, value, extra_text)] sorted descending."""
    items = [(l, v, ex) for l, v, ex in items if v and v > 0]
    if not items:
        return ""
    vmax = max(v for _, v, _ in items)
    row_h = 22
    pad_l, pad_r, pad_t, pad_b = 115, 76, 28, 10
    W = 440
    H = pad_t + row_h * len(items) + pad_b
    pw = W - pad_l - pad_r
    parts = ['<div class="fig-card"><svg viewBox="0 0 %d %d" role="img" aria-label="%s">' % (W, H, html.escape(title))]
    parts.append('<text x="8" y="16" font-size="12" font-weight="700" fill="var(--fg)">%s</text>' % html.escape(title))
    for i, (lab, val, ex) in enumerate(items):
        y = pad_t + i * row_h
        bw = max(3, pw * val / vmax)
        parts.append('<text x="%d" y="%d" font-size="10.5" text-anchor="end" fill="var(--fg)">%s</text>'
                     % (pad_l - 8, y + 13, html.escape(lab)))
        parts.append('<rect x="%d" y="%d" width="%.1f" height="13" rx="3" fill="%s" opacity="0.88"/>'
                     % (pad_l, y + 3, bw, color))
        txt = fmt_val(val) + (" " + ex if ex else "")
        parts.append('<text x="%.1f" y="%d" font-size="10" fill="var(--muted)">%s</text>'
                     % (pad_l + bw + 6, y + 13, html.escape(txt)))
    parts.append("</svg>")
    if caption:
        parts.append('<p class="fig-cap">%s</p>' % html.escape(caption))
    parts.append("</div>")
    return "".join(parts)


def axis_ticks(top):
    """Round ticks from 0 to at least `top`, at most five."""
    step = 1
    while step * 4 < top:
        step = next(m * 10 ** k for k in range(12) for m in (1, 2, 5) if m * 10 ** k > step)
    return [step * k for k in range(-(-max(top, 1) // step) + 1)]


def tick_label(v, top):
    """In thousands on an axis that reaches 10,000 (its ticks are then multiples of 1,000: axis_ticks)."""
    return "%dk" % (v // 1000) if top >= 10000 and v else "{:,}".format(v)


def svg_project_size(series):
    """Lines over time: Lean, LaTeX, infrastructure (its parts stacked). Three plots side by side, each with
    its own scale, over the same dates (a day without a commit keeps its place on the axis)."""
    if len(series) < 2:
        return ""
    day = [datetime.date.fromisoformat(r["day"]).toordinal() for r in series]
    W, H, PW, GAP, L, T, B = 960, 250, 300, 30, 40, 66, 24
    ph = H - T - B
    panels = (("Lean", "library and frozen statements", (("lean", "Lean", "var(--s1)"),)),
              ("LaTeX", "papers", (("latex", "LaTeX", "var(--s1)"),)),
              ("Infrastructure", "what runs the loop", tuple(
                  (k, n, "var(--s%d)" % (i + 1)) for i, (k, n) in enumerate(INFRA_PARTS))))
    out = ['<div class="fig-card wide"><svg viewBox="0 0 %d %d" role="img" aria-label="Lines of Lean, LaTeX and '
           'infrastructure over time">' % (W, H)]

    def text(x, y, s, size=10, anchor="start", fill="var(--muted)", extra=""):
        out.append('<text x="%.1f" y="%.1f" font-size="%s" text-anchor="%s" fill="%s"%s>%s</text>'
                   % (x, y, size, anchor, fill, extra, html.escape(s)))
    for n, (title, sub, parts) in enumerate(panels):
        x0 = n * (PW + GAP)
        pw = PW - L - 6
        total = [sum(r[k] for k, _, _ in parts) for r in series]
        ticks = axis_ticks(max(total))

        def px(i):
            return x0 + L + pw * (day[i] - day[0]) / (day[-1] - day[0])

        def py(v):
            return T + ph - ph * v / ticks[-1]
        text(x0, 14, title, 12, fill="var(--fg)", extra=' font-weight="700"')
        text(x0 + PW - 6, 14, "{:,} lines".format(total[-1]), 12, "end", "var(--fg)")
        if len(parts) == 1:
            text(x0, 30, sub)
        else:
            for i, (k, name, col) in enumerate(parts):   # the legend, with the values of the last day
                x = x0 + (0, 92, 172)[i]
                out.append('<rect x="%d" y="22" width="9" height="9" rx="2" fill="%s"/>' % (x, col))
                text(x + 13, 30, name)
                text(x + 13, 43, "{:,}".format(series[-1][k]))
        for v in ticks:
            out.append('<line x1="%d" y1="%.1f" x2="%d" y2="%.1f" stroke="var(--line)"/>' % (x0 + L, py(v), x0 + L + pw, py(v)))
            text(x0 + L - 6, py(v) + 3, tick_label(v, ticks[-1]), anchor="end")
        base = [0] * len(series)
        for k, _, col in parts:
            upper = [b + r[k] for b, r in zip(base, series)]
            line = " ".join("%.1f,%.1f" % (px(i), py(v)) for i, v in enumerate(upper))
            back = " ".join("%.1f,%.1f" % (px(i), py(base[i])) for i in reversed(range(len(series))))
            out.append('<polygon points="%s %s" fill="%s" fill-opacity="%s"/>'
                       % (line, back, col, "0.12" if len(parts) == 1 else "0.35"))
            out.append('<polyline points="%s" fill="none" stroke="%s" stroke-width="2" stroke-linejoin="round"/>' % (line, col))
            base = upper
        for i, anchor in ((0, "start"), (len(series) - 1, "end")):
            text(px(i), H - 8, series[i]["day"][5:], anchor=anchor)
        for i, r in enumerate(series):   # the values of a day, on hover (the page has no script)
            a = px(i) if i == 0 else (px(i - 1) + px(i)) / 2
            b = px(i) if i == len(series) - 1 else (px(i) + px(i + 1)) / 2
            tip = ["%s: %s lines" % (r["day"], "{:,}".format(total[i]))]
            if len(parts) > 1:
                tip += ["%s: %s" % (name, "{:,}".format(r[k])) for k, name, _ in parts]
            out.append('<rect class="hit" x="%.1f" y="%d" width="%.1f" height="%d"><title>%s</title></rect>'
                       % (a, T, max(b - a, 1), ph, html.escape("\n".join(tip))))
    out.append("</svg></div>")
    return "".join(out)


def html_size(size):
    """The section "Size of the project"."""
    if not size or not size["series"]:
        return ""
    e, out = html.escape, []
    z = size["series"][-1]
    out.append('<section><h2 id="size">Size of the project</h2>'
               "<p>Lines on <code>main</code> (comments and blank lines included), at the end of each day with a "
               "commit. The infrastructure is what runs "
               "the loop: the scripts and workflows, their tests, and the rules and role files the agents follow "
               "(not counted: roadmaps, literature, catalogue, and the copy of Tau Ceti's rubrics). Each plot has its "
               "own scale. Today: one line of infrastructure for %s lines of Lean and LaTeX, and %s lines of tests "
               "for 100 lines of scripts.</p>"
               % ("%.1f" % ((z["lean"] + z["latex"]) / z["infrastructure"]) if z["infrastructure"] else "–",
                  round(100 * z["tests"] / z["scripts"]) if z["scripts"] else "–"))
    out.append(svg_project_size(size["series"]))
    out.append("<p>Size alone does not tell whether the infrastructure is well built; long files and long "
               "functions are where it gets hard to change.</p>")
    out.append(table(["Longest functions of the scripts", "File", "Lines"],
                     [["<code>%s</code>" % e(x["name"]), e(x["file"]), fmt(x["lines"])]
                      for x in size["longest_functions"]], num=(2,)))
    z_det = [table(["Longest files of the infrastructure", "Lines"],
                   [[e(x["file"]), fmt(x["lines"])] for x in size["longest_files"]], num=(1,)),
             table(["Day", "Lean", "LaTeX", "Infrastructure"] + [n for _, n in INFRA_PARTS],
                   [[e(r["day"]), fmt(r["lean"]), fmt(r["latex"]), fmt(r["infrastructure"])]
                    + [fmt(r[k]) for k, _ in INFRA_PARTS] for r in size["series"]], num=range(1, 7))]
    out.append(fold("Longest files, and lines per day", "".join(z_det)))
    out.append("</section>")
    return "\n".join(out)


def html_fragment(d):
    e = html.escape
    out = []
    p, q, f, c = d.get("production"), d.get("quality"), d["formalisation"], d.get("cost")
    ru, interest_d, lean = d.get("reuse"), d.get("interest"), d.get("lean")
    gh = d["github"]
    if not gh["available"]:
        out.append('<p class="warn">GitHub could not be read (%s): production, quality and cost are not shown.</p>'
                   % e(gh["reason"] or "?"))

    # ---- 0. KPI summary cards + reading legend
    n_papers = len(f["papers"])
    n_res = sum(1 for x in f["papers"] if x["kind"] != "definitions")
    n_set = n_papers - n_res
    n_lv2 = sum(1 for x in f["papers"] if x["level"] >= 2)
    kpis = [
        ("Papers on main", str(n_papers), "%d research · %d setting%s"
         % (n_res, n_set, " · %d in review" % p["in_review"] if p and p["in_review"] else "")),
        ("Lean-verified (L2+)", "%d / %d" % (n_lv2, n_papers),
         "%d frozen · %d proved" % (f["frozen"], f["proved"])),
    ]
    if q:
        tot_def = sum(sum(v.values()) for v in q["defects"].values())
        blk_def = sum(q["defects"][r][cl] for r in REFEREES for cl in ("fatal", "gap", "error", "unclear"))
        kpis.append(("Referee defects", str(tot_def), "%d blocking · %d style" % (blk_def, tot_def - blk_def)))
        pi = q["paper_issues"]
        pi_paper = sum(pi["by_type"]["paper"].values())
        pi_form = sum(pi["by_type"]["formalisation"].values())
        kpis.append(("Lean paper issues", "%d paper" % pi_paper,
                     "%d formalisation · %d PRs tracked" % (pi_form, pi["prs"]["none"] + pi["prs"]["some"])))
    if c:
        n_est = (c.get("estimated") or {}).get("sessions", 0)
        kpis.append(("Loop cost (API-eq.)", ("≈ " if n_est else "") + money(c["usd"]),
                     "%d sessions · %sh%s%s" % (c["sessions"], hours(c["seconds"]),
                                                " · %d estimated" % n_est if n_est else "",
                                                " · +%d unpriced" % c["unpriced"] if c["unpriced"] else "")))
    if ru:
        share_pct = "%d%%" % round(100 * ru["share_citing"]) if ru["share_citing"] is not None else "–"
        kpis.append(("Library reuse", share_pct + " citing",
                     "%d citations · %d Lean cross-uses" % (ru["edges"], ru["lean_edges"])))
    out.append('<div class="kpis">' + "".join(
        '<div class="kpi"><div class="k-label">%s</div><div class="k-val">%s</div><div class="k-sub">%s</div></div>'
        % (e(l), e(v), e(s)) for l, v, s in kpis) + "</div>")
    out.append('<div class="legend-box"><b>How to read this page:</b> the certification '
               '<a href="how-it-works.html#levels">levels</a>, the <a href="how-it-works.html#origins">origins</a> of the papers '
               'and the <a href="how-it-works.html#interest">interest scale</a> are defined on the page '
               '<a href="how-it-works.html">How it works</a>.</div>')

    # ---- 1. Papers & Lean coverage (unified main table)
    out.append('<section><h2 id="formalisation">Papers &amp; Lean coverage</h2>')
    out.append("<p>Every paper on <code>main</code> with its origin, scope-referee interest score, certification level, "
               "and Lean progress counted in <b>results</b> of the paper (each theorem, proposition, corollary and lemma, "
               "cited results excepted): green = proved (all its frozen statements proved: the green box of the PDF), "
               "amber = frozen but not all proved, grey = not frozen yet (%d frozen statements, %d proved in all). "
               "Level 2 requires every claim of every result frozen and proved.</p>" % (f["frozen"], f["proved"]))
    int_map = {x["paper"]: x for x in (interest_d or {}).get("papers", [])}
    ru_map = (ru or {}).get("papers") or {}
    ms_map = (c or {}).get("milestones") or {}
    paper_rows = []
    for x in f["papers"]:
        pid = x["paper"]
        title = x.get("title") or x["dir"]
        if len(title) > 58:
            title = title[:57] + "…"
        kind_tag = ' <span class="pill">setting</span>' if x["kind"] == "definitions" else ""
        orig = ru_map.get(pid, {}).get("origin", "–")
        ix = int_map.get(pid)
        iscore = ('<a href="%s">%d/10</a>' % (e(ix["url"]), ix["score"])) if ix and ix.get("score") is not None else "–"
        prog = lean_progress(x["required"], x["covered"], x["results_proved"], percent=True)
        ms = ms_map.get(pid)
        tot_cost = cost_cell(ms["usd_total"], ms["unpriced_total"], ms.get("estimated_total", 0)) if ms else "–"
        link = '<a href="%s.pdf"><b>%s</b></a>' % (e(pid), e(pid))
        paper_rows.append([link, '<span class="wrap">%s%s</span>' % (e(title), kind_tag), origin_pill(orig),
                           iscore, level_pill(x["level"], x["status"]), prog, tot_cost])
    out.append(table(["Paper", "Title", "Origin", "Interest", "Level", "Lean progress", "Loop cost"],
                     paper_rows, num=(3, 6)))

    # Detailed production & formalisation timeline folded
    prod_parts = []
    if p:
        prod_parts.append('<h3 id="production">All paper submissions</h3><p>%d papers written (%d by the agents, %d by the owner): '
                          "%d accepted, %d rejected, %d in review. Accepted papers: median %s days from submission to acceptance, "
                          "%s revision rounds on average. New versions of accepted papers: %d opened, %d merged. Merges by the loop: %d.</p>"
                          % (p["written"], p["by"]["agents"]["written"], p["by"]["owner"]["written"], p["accepted"],
                             p["rejected"], p["in_review"], fmt(p["days_to_accept_median"]), fmt(p["revision_rounds_mean"]),
                             p["new_versions"]["opened"], p["new_versions"]["merged"], d["merges"]["by_the_loop"]))
        prod_parts.append(table(["Paper", "Pull request", "By", "State", "Submitted", "Accepted", "Days",
                                 "Revision rounds", "Repairs", "Scope reports", "Proofs reports"],
                                [[e(x["paper"] or "?"), pr_link(x["pr"]), e(x["by"]), e(x["state"]), e(x["submitted"]),
                                  e(x["accepted"] or "–"), fmt(x["days_to_accept"]), fmt(x["revision_rounds"]),
                                  fmt(x["repairs"]), fmt(x["scope_reports"]), fmt(x["proofs_reports"])]
                                 for x in p["papers"]], num=(6, 7, 8, 9, 10)))
    else:
        prod_parts.append('<h3 id="production">Merges by role</h3>')
    prod_parts.append(table(["Role", "Pull requests merged by the loop"],
                            [[e(r), fmt(n)] for r, n in d["merges"]["by_role"].items()], num=(1,)))
    if interest_d:
        prod_parts.append('<h3 id="interest">Interest distribution</h3><p>Scope referee score out of 10 on the submission PR: '
                          "median %s, mean %s.</p>" % (fmt(interest_d["median"]), fmt(interest_d["mean"])))
        top_i = max(interest_d["distribution"].values(), default=0)
        prod_parts.append(table(["Score", "Papers", ""],
                                [[e(s), fmt(n), bar(n, top_i)] for s, n in interest_d["distribution"].items()], num=(1,)))
    tl = f["timeline"]
    if tl:
        papers_tl = list(tl)
        dates = sorted({x[0] for v in tl.values() for x in v})
        rows = []
        for dt in dates:
            row = [e(dt)]
            for pp in papers_tl:
                last = [x for x in tl[pp] if x[0] <= dt]
                row.append("%d / %d" % (last[-1][2], last[-1][1]) if last else "–")
            rows.append(row)
        prod_parts.append("<h3>Formalisation timeline</h3><p>Proved / frozen statements on the day they reached <code>main</code>.</p>")
        prod_parts.append(table(["Day"] + papers_tl, rows, num=range(1, len(papers_tl) + 1)))
    prod_parts.append("<h3>Errata &amp; statement corrections</h3>")
    prod_parts.append(table(["Paper", "Version", "Roadmap", "Level", "Frozen", "Proved", "Refuted",
                             "Errata (open)", "Statement corrections, claims added (resolved)"],
                            [[e(x["paper"]), fmt(x["version"]), e(x["roadmap"] or "–"), e("%d %s" % (x["level"], x["status"])),
                              fmt(x["frozen"]), fmt(x["proved"]), fmt(x["refuted"]), "%d (%d)" % (x["errata"], x["errata_open"]),
                              "%d (%d)" % (x["corrections"], x["corrections_resolved"])] for x in f["papers"]],
                            num=(1, 4, 5, 6, 7, 8)))
    out.append(fold("Detailed submission history, interest distribution & formalisation timeline", "".join(prod_parts)))
    out.append("</section>")

    # ---- 2. Verification & defects caught
    if q:
        out.append('<section><h2 id="quality">Verification &amp; defects caught</h2>')
        out.append("<p>Every paper goes through two AI referees (<em>scope</em>, then <em>proofs</em>), followed by Lean "
                   "formalisation and independent re-checks. Defect classes: <b>fatal</b> (false/known/out of scope), "
                   "<b>gap</b> (unjustified step), <b>error</b> (local fix), <b>unclear</b> (blocks reading), "
                   "<b>style</b> (polish; blocks only by accumulation, once per PR).</p>")
        # Visual pair: stacked defects by round + top defect criteria
        crit_items = [(cr, sum(v.values()), "") for cr, v in q["defects_by_criterion"].items() if cr != "unspecified"]
        crit_items.sort(key=lambda t: -t[1])
        unspec_n = sum(q["defects_by_criterion"].get("unspecified", {}).values())
        unspec_cap = ("%d older defects did not name a criterion (reports since 2026-12-01 require one)." % unspec_n
                      if unspec_n else "Every defect names its criterion.")
        c1 = svg_stacked_rounds(q["defects_by_round"])
        c2 = svg_hbar(crit_items[:10], "Top criteria catching defects", unspec_cap)
        if c1 or c2:
            out.append('<div class="charts-grid">%s%s</div>' % (c1, c2))

        out.append(table(["Referee"] + list(CLASSES) + ["Total"],
                         [[e(k)] + [fmt(q["defects"][k][x]) for x in CLASSES] + [fmt(sum(q["defects"][k].values()))]
                          for k in REFEREES], num=range(1, 7)))

        pi = q["paper_issues"]
        out.append("<h3>What formalisation finds</h3><p>Issues reported in <code>## Paper issues</code> by Lean and garden "
                   "pull requests (and their fix rounds, AGENTS.md §6.6, since 2026-12-02): <b>%d</b> report none, "
                   "<b>%d</b> report issues, <b>%d</b> malformed, %d older PRs without the section. "
                   "<em>paper</em> = the paper itself had a flaw; <em>formalisation</em> = Lean mistranslated the paper.</p>"
                   % (pi["prs"]["none"], pi["prs"]["some"], pi["prs"]["malformed"], pi["prs"]["unknown"]))
        types = ISSUE_TYPES + ("other",)
        out.append(table(["Where"] + list(types),
                         [[e(w)] + [fmt(pi["by_type"][w][t]) for t in types] for w in pi["by_type"]],
                         num=range(1, len(types) + 1)))

        q_det = []
        vs = ("accept", "major", "reject")
        q_det.append("<h3>Referee verdicts</h3>")
        q_det.append(table(["Referee"] + ["%s (all)" % v for v in vs] + ["%s (first report)" % v for v in vs],
                           [[e(k)] + [fmt(q["referee_verdicts"][k].get(v, 0)) for v in vs]
                            + [fmt(q["referee_first_round"][k].get(v, 0)) for v in vs] for k in REFEREES],
                           num=range(1, 7)))
        q_det.append("<h3>Defects by criterion (full)</h3>")
        q_det.append(table(["Criterion"] + list(CLASSES) + ["Total"],
                           [[e(cr)] + [fmt(v[x]) for x in CLASSES] + [fmt(sum(v.values()))]
                            for cr, v in q["defects_by_criterion"].items()], num=range(1, 7)))
        q_det.append("<h3>Defects by refereeing round</h3>")
        q_det.append(table(["Referee", "Round"] + list(CLASSES),
                           [[e(k), e(n)] + [fmt(v[x]) for x in CLASSES]
                            for k in REFEREES for n, v in q["defects_by_round"][k].items()], num=range(2, 7)))
        q_det.append("<h3>Lean PR reviews &amp; rubrics</h3>")
        rv = ("approve", "request_changes", "reject")
        q_det.append(table(["Review"] + list(rv), [[e(k)] + [fmt(q["review_verdicts"][k].get(v, 0)) for v in rv]
                                                   for k in REVIEWS], num=(1, 2, 3)))
        q_det.append(table(["Rubric (Tau Ceti)", "approve", "request_changes", "block"],
                           [[e(k)] + [fmt(v[x]) for x in ("approve", "request_changes", "block")]
                            for k, v in q["rubric_verdicts"].items()], num=(1, 2, 3)))
        q_det.append("<p>Fix rounds per merged Lean pull request: %s on average.</p>" % fmt(q["fix_rounds_mean"]))
        lp = (c or {}).get("per_lean_pr", {})
        q_det.append(table(["Pull request", "Paper", "Role", "State", "Fix rounds", "Reviews", "Changes requested",
                            "Rubric reports", "Blocks", "Cost: writing", "reviews", "rubrics"],
                           [[pr_link(x["pr"]), e(x["paper"] or "–"), e(x["role"] or "?"), e(x["state"]),
                             fmt(x["fix_rounds"]), fmt(x["reviews"]), fmt(x["changes_requested"]),
                             fmt(x["rubric_reports"]), fmt(x["blocks"])]
                            + ([cost_cell(lp[str(x["pr"])][k]["usd"], lp[str(x["pr"])][k]["unpriced"],
                                          lp[str(x["pr"])][k].get("estimated", 0))
                                for k in ("writing", "reviews", "rubrics")]
                               if str(x["pr"]) in lp else ["–", "–", "–"])
                            for x in q["lean_prs"]], num=range(4, 12)))
        out.append(fold("Detailed referee verdicts, criteria breakdown, rubrics & Lean PRs", "".join(q_det)))
        out.append("</section>")

    # ---- 3. Cost & models
    if c:
        out.append('<section><h2 id="cost">Cost &amp; models</h2>')
        out.append("<p><b>%d sessions</b> (%s hours), <b>%s</b> at API-equivalent prices (sessions run on consumer "
                   "subscriptions; sessions without a reported cost or token count stay <em>unpriced</em>, never $0; "
                   "interactive sessions writing origin B/C papers are not counted here). %s%s</p>"
                   % (c["sessions"], hours(c["seconds"]),
                      cost_cell(c["usd"], c["unpriced"], (c.get("estimated") or {}).get("sessions", 0)),
                      "Of which ≈ %s for %d sessions recorded with neither cost nor tokens, estimated from their "
                      "duration at the tokens per hour of the sessions of the same price family that recorded "
                      "them (%s), at each session's date's rate. "
                      % (money(c["estimated"]["usd"]), c["estimated"]["sessions"],
                         e(", ".join("%s: %d sessions, %s h" % (f, b["sessions"], fmt(b["hours"]))
                                     for f, b in c["estimated"]["basis"].items())))
                      if (c.get("estimated") or {}).get("sessions") else "",
                      "About %s per point of Claude weekly usage." % money(c["usd_per_weekly_point"])
                      if c["usd_per_weekly_point"] else ""))
        st = c["by_stage"]
        stage_items = [(k, v["usd"], "(%d sess.%s)" % (v["sessions"], ", ≈ %d estimated" % v["estimated"]
                                                         if v["estimated"] else ""))
                       for k, v in st.items() if v["usd"]]
        stage_items.sort(key=lambda t: -t[1])
        out.append('<div id="stages">' + svg_hbar(
            stage_items, "API-equivalent cost by pipeline stage",
            "Reviews and fix rounds count in the stage of the pull request they work on.",
            fmt_val=money, color="var(--ok)") + "</div>")

        k_con = d.get("contributors") or {}
        if k_con.get("models"):
            pricing_note = ", ".join(
                "%s ($%.2f / $%.3g / $%.2f per 1M in / cached / out)" % (pr, sched[0][1][0], sched[0][1][1], sched[0][1][2])
                for pr, sched in API_PRICING)
            out.append("<h3>Models</h3><p>Gemini costs are computed from recorded transcript tokens (sessions "
                       "that recorded none: estimated, ≈, see above) using dated "
                       "Google AI Studio / Vertex AI Paid Tier rates (current as of %s: %s).</p>"
                       % (e(API_PRICING_DATE), e(pricing_note)))
            out.append(table(["Model", "Sessions", "Hours", "Cost (API-eq.)", "Tokens: in (cached) / out"],
                             [[e(n), fmt(v["sessions"]), hours(v["seconds"]), cost_cell(v["usd"], v.get("unpriced", 0), v.get("estimated", 0)),
                               tokens_cell(v.get("tokens"))]
                              for n, v in k_con["models"].items()], num=(1, 2, 3)))

        c_det = []
        top_r = max([r["usd"] for r in c["by_role"].values()], default=0)
        c_det.append("<h3>By role</h3>")
        c_det.append(table(["Role", "Sessions", "ok", "fail", "skip", "Hours", "Cost", "", "Cost/session"],
                           [[e(k), fmt(r["sessions"]), fmt(r["ok"]), fmt(r["fail"]), fmt(r["skip"]), hours(r["seconds"]),
                             cost_cell(r["usd"], r["unpriced"], r.get("estimated", 0)), bar(r["usd"], top_r),
                             ("≈ " if r.get("estimated") else "")
                             + money(r["usd"] / (r["sessions"] - r["unpriced"]) if r["sessions"] > r["unpriced"] else None)]
                            for k, r in c["by_role"].items()], num=(1, 2, 3, 4, 5, 6, 8)))
        ms = c.get("milestones") or {}
        c_det.append("<h3>Per paper (acceptance &amp; Lean verification milestones)</h3>")
        c_det.append(table(["Paper", "Accepted", "To acceptance", "Lean-verified", "To verification", "Total", "Sessions"],
                           [[e(k), e((v["accepted_at"] or "–")[:10]),
                             cost_cell(v["usd_to_acceptance"], v["unpriced_to_acceptance"],
                                       v.get("estimated_to_acceptance") or 0),
                             e((v["verified_at"] or "–")[:10]),
                             cost_cell(v["usd_to_verification"], v["unpriced_to_verification"],
                                       v.get("estimated_to_verification") or 0),
                             cost_cell(v["usd_total"], v["unpriced_total"], v.get("estimated_total", 0)),
                             fmt(v["sessions"])] for k, v in ms.items()], num=(2, 4, 5, 6)))
        c_det.append("<h3>Per paper (writing vs reviews vs rubrics)</h3>")
        c_det.append(table(["Paper", "Writing", "Reviews", "Rubrics", "Total", "Sessions"],
                           [[e(k)] + [cost_cell(v[x]["usd"], v[x]["unpriced"], v[x]["estimated"])
                                      for x in ("writing", "reviews", "rubrics")]
                            + [cost_cell(sum(v[x]["usd"] for x in v), sum(v[x]["unpriced"] for x in v),
                                         sum(v[x]["estimated"] for x in v)),
                               fmt(sum(v[x]["sessions"] for x in v))]
                            for k, v in c["per_paper"].items()], num=(1, 2, 3, 4, 5)))
        top_n = max([n["usd"] for n in c["per_night"].values()], default=0)
        qc = c["quota"]
        c_det.append("<h3>By night</h3><p>Quota: %d sessions cut by a limit, %d rate limits, %d stops at the weekly cap; waits %s.</p>"
                     % (qc["sessions_cut"], qc["rate_limits"], qc["weekly_cap_stops"],
                        e(", ".join("%s %d min" % kv for kv in sorted(qc["wait_min"].items())) or "none")))
        c_det.append(table(["Night", "Sessions", "Hours", "Cost", "", "Merges", "Quota waits (min)", "Idle (min)",
                            "Cut", "Weekly usage", "Points", "Stopped"],
                           [[e(k), fmt(n["sessions"]), hours(n["seconds"]), cost_cell(n["usd"], n["unpriced"], n.get("estimated", 0)),
                             bar(n["usd"], top_n), fmt(n["merges"]),
                             fmt(sum(n["quota_wait_min"].values()) if n["quota_wait_min"] is not None else None),
                             fmt(n["idle_min"]), fmt(n["quota_cuts"] + n["rate_limits"]),
                             "%s → %s %%" % (fmt(n["usage_start"], 0), fmt(n["usage_end"], 0)),
                             fmt(n["usage_points"], 0), e("; ".join(r["stopped"] or "?" for r in n["runs"]) or "–")]
                            for k, n in c["per_night"].items()], num=(1, 2, 3, 5, 6, 7, 8, 10)))
        out.append(fold("Detailed cost by role, per paper, and by night", "".join(c_det)))
        out.append("</section>")

    # ---- 4. Origin, reuse & Lean library
    if ru:
        out.append('<section><h2 id="reuse">Origin &amp; reuse across papers</h2>'
                   "<p>Measures whether papers build cumulatively on earlier papers in the library: <b>%d</b> citations "
                   "(%s of papers cite at least one library paper) and <b>%d</b> cross-paper Lean declaration uses.</p>"
                   % (ru["edges"], "%d%%" % round(100 * ru["share_citing"]) if ru["share_citing"] is not None else "–",
                      ru["lean_edges"]))
        out.append(table(["Origin", "Papers", "Citing a library paper", "Cited by one", "Interest (mean)"],
                         [[origin_pill(o), fmt(v["papers"]), fmt(v["citing"]), fmt(v["cited"]), fmt(v["interest_mean"])]
                          for o, v in ru["by_origin"].items()], num=(1, 2, 3, 4)))
        out.append(table(["Paper", "Origin", "Cites", "Cited by", "Uses in Lean", "Used in Lean by"],
                         [[e(k), origin_pill(v["origin"]), e(", ".join(v["depends_on"]) or "–"),
                           e(", ".join(v["cited_by"]) or "–"), e(", ".join(v["lean_uses"]) or "–"),
                           e(", ".join(v["lean_used_by"]) or "–")]
                          for k, v in ru["papers"].items()]))
        out.append("</section>")

    out.append(html_size(d.get("size")))

    if lean and lean["series"]:
        last_l = lean["series"][-1]
        pf = lean["proofs"]
        out.append('<section><h2 id="lean">Lean library</h2>'
                   "<p>Currently on <code>main</code>: <b>%d</b> library files (%s lines, <b>%d</b> theorems/lemmas, "
                   "%d definitions) and <b>%d</b> frozen statement files (%d statements). Proof length: median %s lines, "
                   "longest %s lines.</p>"
                   % (last_l["Incognita"]["files"], "{:,}".format(last_l["Incognita"]["lines"]),
                      last_l["Incognita"]["theorems"], last_l["Incognita"]["defs"],
                      last_l["Statements"]["files"], last_l["Statements"]["theorems"],
                      fmt(pf["median"]), fmt(pf["max"])))
        l_det = []
        rows = []
        for r in lean["series"]:
            a, s = r["Incognita"], r["Statements"]
            rows.append([e(r["day"]), fmt(a["files"]), fmt(a["lines"]), fmt(a["theorems"]), fmt(a["defs"]),
                         fmt(a["deprecated"]), fmt(s["files"]), fmt(s["lines"]), fmt(s["theorems"])])
        l_det.append(table(["Day", "Library files", "lines", "theorems", "defs", "deprecated",
                            "Statement files", "lines", "statements"], rows, num=range(1, 9)))
        l_det.append("<h3>Proof length distribution</h3>")
        l_det.append(table(["Lines", "Theorems and lemmas"], [[e(b), fmt(n)] for b, n in pf["buckets"].items()], num=(1,)))
        l_det.append(table(["Longest", "File", "Lines"],
                           [["<code>%s</code>" % e(x["name"]), e(x["file"]), fmt(x["lines"])] for x in pf["longest"]],
                           num=(2,)))
        out.append(fold("Daily Lean history & proof length distribution", "".join(l_det)))
        out.append("</section>")

    # ---- 5. Operational & reference tables (folded for external visitors)
    out.append(html_more(d))
    notes = []
    if d.get("nights"):
        notes.append("Nights with raw events: %s; from the night reports only: %s."
                     % (", ".join(d["nights"]["with_events"]) or "none", ", ".join(d["nights"]["from_reports_only"]) or "none"))
    for w in d.get("warnings") or []:
        notes.append("Warning: %s." % w)
    if notes:
        out.append('<p class="sub">%s</p>' % e(" ".join(notes)))
    return "\n".join(out)


def html_more(d):
    """Operational & reference tables folded under #details: contributors, loop efficiency, literature & directions."""
    e = html.escape
    out = ['<section><h2 id="details">Operational &amp; reference details</h2>']
    k = d.get("contributors")
    if k:
        parts = ["<h3>Humans</h3>",
                 table(["GitHub account", "Pull requests merged (human)", "Papers submitted (owner/* branches)"],
                       [[e(n), fmt(v["prs_merged"]), fmt(v["owner_papers"])] for n, v in k["humans"].items()], num=(1, 2)),
                 table(["Human author (META.toml)", "Papers"],
                       [[e(n), e(", ".join(v))] for n, v in k["human_authors"].items()]),
                 "<h3>Agents by role</h3>",
                 table(["Role", "Pull requests opened", "merged", "Sessions", "Hours", "Cost"],
                       [[e(n), fmt(v["prs_opened"]), fmt(v["prs_merged"]), fmt(v.get("sessions")), fmt(v.get("hours")),
                         cost_cell(v.get("usd"), v.get("unpriced", 0), v.get("estimated", 0)) if "usd" in v else "–"]
                        for n, v in k["agents_by_role"].items()], num=(1, 2, 3, 4, 5))]
        out.append(fold("Contributors (humans & agent roles)", "".join(parts), id_attr="contributors"))
    ef = d.get("efficiency")
    if ef:
        parts = [table(["Kind of pull request", "Merged", "Open to merge, median (h)", "mean (h)",
                        "CI runs", "Build and check, median (min)", "mean (min)"],
                       [[e(kk), fmt(ef["open_to_merge_hours"][kk]["count"]), fmt(ef["open_to_merge_hours"][kk]["median"]),
                         fmt(ef["open_to_merge_hours"][kk]["mean"]), fmt(ef["ci_minutes"][kk]["count"]),
                         fmt(ef["ci_minutes"][kk]["median"]), fmt(ef["ci_minutes"][kk]["mean"])]
                        for kk in ef["open_to_merge_hours"]], num=range(1, 7))]
        t = ef.get("tasks")
        if t:
            parts.append("<p>%d tasks: %d failed (%s), %d skipped (%s). Parked targets: %s. Loop restarts: %d; outputs "
                         "refused: %d.</p>"
                         % (t["total"], t["fail"], e(", ".join("%s %d" % kv for kv in t["fail_by_role"].items()) or "none"),
                            t["skip"], e(", ".join("%s %d" % kv for kv in t["skip_reasons"].items()) or "none"),
                            e(", ".join(t["parked"]) or "none"), t["loop_restarts"], t["refused"]))
        out.append(fold("Loop efficiency (merge latency, CI duration, failures & skips)", "".join(parts), id_attr="efficiency"))
    lit, dr = d.get("literature"), d.get("directions")
    lit_parts = []
    if lit:
        tc = lit["to_be_checked"]
        lit_parts.append("<p>%s references in <code>literature/bibliography.json</code>, %d source notes. Marked "
                         '"(to be checked)": %d in the Lean files (%d files), %d in the papers (%d papers).</p>'
                         % (fmt(lit["references"]), lit["source_notes"], tc["lean"]["occurrences"], len(tc["lean"]["files"]),
                            tc["papers"]["occurrences"], len(tc["papers"]["files"])))
    if dr:
        lit_parts.append("<p>Candidate directions (<code>roadmaps/*/directions.md</code>): taken = an open paper PR "
                         "names it; done = a paper on <code>main</code> serves it.</p>")
        lit_parts.append(table(["Roadmap", "Total", "Open", "Taken", "Done", "Dropped"],
                               [[e(r)] + [fmt(v[x]) for x in ("total", "open", "taken", "done", "dropped")]
                                for r, v in dr.items()], num=range(1, 6)))
    out.append(fold("Literature & candidate directions", "".join(lit_parts), id_attr="literature"))
    out.append("</section>")
    return "\n".join(out)


# ---------------------------------------------------------------- command line
def main(argv):
    if argv and argv[0] == "events-block":
        ap = argparse.ArgumentParser(prog="stats.py events-block")
        ap.add_argument("--night", required=True)
        ap.add_argument("--out", required=True)
        ap.add_argument("--budget", type=int, default=60000)
        ap.add_argument("--log", action="append", default=[], help="the night's log: models of older task lines")
        ap.add_argument("files", nargs="+")
        a = ap.parse_args(argv[1:])
        parts = events_block(a.night, a.files, a.budget, a.log)
        os.makedirs(a.out, exist_ok=True)
        for k, text in enumerate(parts, 1):
            with open(os.path.join(a.out, "part-%d.md" % k), "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        print(len(parts))
        return 0
    if argv and argv[0] == "verdict-check":
        # stats.py verdict-check <role> <declared> <accumulation 1|0> < report: "<verdict>\t<reason>".
        role, declared, allowed = argv[1], argv[2], argv[3] == "1"
        v, why = enforce_verdict(sys.stdin.read(), role, declared, allowed)
        sys.stdout.write("%s\t%s\n" % (v, why))
        return 0
    if argv and argv[0] == "events-read":
        for path in argv[1:]:
            with open(path, encoding="utf-8") as f:
                for night, _p, _t, _n, rows in read_blocks(f.read()):
                    for line in rows:
                        sys.stdout.write("%s\t%s\n" % (night, line))
        return 0
    ap = argparse.ArgumentParser(prog="stats.py")
    ap.add_argument("--repo", default=".")
    ap.add_argument("--fixtures", default=None)
    ap.add_argument("--json", default=None)
    ap.add_argument("--html", default=None)
    a = ap.parse_args(argv)
    d = collect(a.repo, a.fixtures)
    if a.json:
        text = json.dumps(d, indent=1, ensure_ascii=False, sort_keys=False)
        if a.json == "-":
            sys.stdout.write(text + "\n")
        else:
            with open(a.json, "w", encoding="utf-8") as f:
                f.write(text + "\n")
    if a.html:
        with open(a.html, "w", encoding="utf-8") as f:
            f.write(html_fragment(d) + "\n")
    if not a.json and not a.html:
        print("github: %s; sessions: %s; papers written: %s" % (
            "read" if d["github"]["available"] else "not read (%s)" % d["github"]["reason"],
            d["cost"]["sessions"] if d["cost"] else "?", d["production"]["written"] if d["production"] else "?"))
    for w in d["warnings"]:
        print("warning: %s" % w, file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
