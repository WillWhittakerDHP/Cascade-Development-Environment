"""Reading a tree at a pin and counting who uses which name (names stage, CE-35).

Two kinds of tree: `GitTree` reads the blobs of one commit (the working copy's uncommitted edits never enter), and
`DirTree` reads a directory as it is (the tests' synthetic fixtures). Both give sorted paths and bytes, nothing else,
so the scan is the same function of either. Standard library only."""
import bisect
import hashlib
import os
import pathlib
import re
import subprocess

import names_table as T

MAX_TEXT = 16 * 1024 * 1024        # a text file larger than this is counted as unread, never half-read
LOCS = 3                           # representative locations kept per name and consumer category


# ------------------------------------------------------------------------------------------------------- trees

class DirTree:
    """A directory as it stands. Its pin is a digest of every path and content, so a fixture has an exact pin too."""

    def __init__(self, root, label=""):
        self.root = pathlib.Path(root)
        self.label = label
        self._paths = None

    def paths(self):
        if self._paths is None:
            out = []
            for d, dirs, files in os.walk(self.root):
                dirs[:] = sorted(x for x in dirs if x != ".git")
                for f in files:
                    p = pathlib.Path(d, f)
                    if p.is_file() and not p.is_symlink():
                        out.append(p.relative_to(self.root).as_posix())
            self._paths = sorted(out)
        return self._paths

    def read(self, path):
        try:
            return (self.root / path).read_bytes()
        except OSError:
            return None

    def pin(self):
        h = hashlib.sha256()
        for p in self.paths():
            h.update(p.encode() + b"\0" + hashlib.sha256(self.read(p) or b"").digest())
        return "dir:" + h.hexdigest()[:16]

    def close(self):
        pass


class GitTree:
    """The blobs of one commit. `skipped` lists what the commit holds that is not a file (links, nested checkouts)."""

    def __init__(self, repo, rev):
        self.repo = str(repo)
        p = self._git("rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}")
        if p.returncode:
            raise LookupError(f"{rev}: not a commit here ({p.stderr.decode(errors='replace').strip() or 'not found'})")
        self.commit = p.stdout.decode().strip()
        self._blobs, self.skipped = {}, []
        out = self._git("ls-tree", "-r", "-z", self.commit).stdout
        for row in out.split(b"\0"):
            if not row:
                continue
            meta, path = row.split(b"\t", 1)
            mode, kind, sha = meta.decode().split()
            path = path.decode("utf-8", "surrogateescape")
            if kind == "blob" and mode in ("100644", "100755"):
                self._blobs[path] = sha
            else:
                self.skipped.append((path, "symbolic link" if mode == "120000" else "nested checkout" if kind == "commit" else kind))
        self._cat = None

    def _git(self, *args):
        return subprocess.run(["git", "-C", self.repo, *args], capture_output=True)

    def paths(self):
        return sorted(self._blobs)

    def read(self, path):
        sha = self._blobs.get(path)
        if sha is None:
            return None
        if self._cat is None:
            self._cat = subprocess.Popen(["git", "-C", self.repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                                         stdout=subprocess.PIPE)
        self._cat.stdin.write(sha.encode() + b"\n")
        self._cat.stdin.flush()
        head = self._cat.stdout.readline().split()
        if len(head) != 3:
            return None
        data = self._cat.stdout.read(int(head[2]))
        self._cat.stdout.read(1)
        return data

    def pin(self):
        return self.commit

    def close(self):
        if self._cat is not None:
            self._cat.stdin.close()
            self._cat.stdout.close()
            self._cat.wait()
            self._cat = None


def text_of(data):
    """(text, None) or (None, why it was not read). A file with a NUL in its head is binary."""
    if data is None:
        return None, "unreadable"
    if b"\0" in data[:8192]:
        return None, "binary"
    if len(data) > MAX_TEXT:
        return None, "larger than the scan reads"
    return data.decode("utf-8", "replace"), None


# -------------------------------------------------------------------------------------------------- classing

_RULES = [(re.compile(rx), cat, standing, why) for rx, cat, standing, why in T.PATH_RULES]


def classify(path):
    """(consumer category, standing, why) of a path: the first rule of names_table.PATH_RULES that fits."""
    for rx, cat, standing, why in _RULES:
        if rx.search(path):
            return cat, standing, why
    return "config", "live", ""


def excluded(path):
    return path.startswith(T.EXCLUDE_PREFIXES)


def _components(path):
    parts = path.split("/")
    out = [p + "/" for p in parts[:-1]]
    out.append(parts[-1])
    stem = parts[-1].rsplit(".", 1)[0]
    if stem and stem != parts[-1]:
        out.append(stem)
    return out


# --------------------------------------------------------------------------------------------------- tools

TOOL_RX = re.compile(r"@\w+\.tool\([^\n]*\)[ \t]*\n(?:[ \t]*@[^\n]*\n)*[ \t]*(?:async[ \t]+)?def[ \t]+(\w+)[ \t]*\(")


def discover_tools(tree, prefix="CascadeServer/gateway/"):
    """MCP tool names as the gateway registers them: {name: path}. Empty when the tree has no gateway."""
    tools = {}
    for p in tree.paths():
        if p.startswith(prefix) and p.endswith(".py"):
            text, _ = text_of(tree.read(p))
            for m in TOOL_RX.finditer(text or ""):
                tools.setdefault(m.group(1), p)
    return tools


def tool_families(tools):
    """{family: sorted tool names}. A family is the tool's first word; `lab` alone is the package's tool, while
    lab_status and lab_usage report on the server and are kept apart as `lab_`."""
    fam = {}
    for t in sorted(tools):
        head = t.split("_")[0]
        key = "lab_" if head == "lab" and t != "lab" else head
        fam.setdefault(key, []).append(t)
    return fam


def tool_names(families):
    """Name rows (as names_table.NAMES) for the tool families that belong to a §13 referent."""
    rows = []
    for fam, names in sorted(families.items()):
        ref = T.TOOL_FAMILY_REFERENT.get(fam)
        if fam in ("lab", "lab_") or ref is None or len(names) < 1:
            continue
        rx = r"(?<![\w])(?:" + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True)) + r")(?![\w])"
        rows.append((f"tools.{fam}", ref, f"{fam}_* ({len(names)} MCP tools)", rx, ""))
    return rows


# ------------------------------------------------------------------------------------------- literal hints
# Most files contain none of a name's letters. A pattern's hints are literals of which every match must contain at
# least one (compared in lower case), so a file without any of them is skipped for that pattern. A pattern the
# parser cannot bound gets no hints and is always run; `scan(prefilter=False)` gives the same result without them.

_ESCAPED_LITERALS = set(".-/()[]{}+*?|^$\"'` <>:=!@#&,;~%_")


def _close(src, i):
    """Index of the parenthesis closing the one at src[i]."""
    depth, cls, j = 0, False, i
    while j < len(src):
        ch = src[j]
        if ch == "\\":
            j += 2
            continue
        if cls:
            cls = ch != "]"
        elif ch == "[":
            cls = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise ValueError("unbalanced pattern")


def _split_top(src):
    parts, depth, cls, i, start = [], 0, False, 0, 0
    while i < len(src):
        ch = src[i]
        if ch == "\\":
            i += 2
            continue
        if cls:
            cls = ch != "]"
        elif ch == "[":
            cls = True
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "|" and depth == 0:
            parts.append(src[start:i])
            start = i + 1
        i += 1
    parts.append(src[start:])
    return parts


def _branch_hints(b):
    """Literals one of which every match of this alternation-free branch contains, or None."""
    b = re.sub(r"^\(\?[aiLmsux]+\)", "", b)
    runs, groups, cur, i = [], [], "", 0
    while i < len(b):
        ch = b[i]
        if ch == "\\":
            e = b[i + 1] if i + 1 < len(b) else ""
            i += 2
            if e in _ESCAPED_LITERALS:
                cur += e
            else:
                runs.append(cur)
                cur = ""
        elif ch == "(":
            j = _close(b, i)
            runs.append(cur)
            cur = ""
            if not b.startswith(("(?<!", "(?<=", "(?!", "(?="), i):
                optional = b[j + 1:j + 2] in ("?", "*", "{")
                groups.append(None if optional else b[i:j + 1])
            i = j + 1
        elif ch == "[":
            j = i + 1
            while j < len(b) and b[j] != "]":
                j += 2 if b[j] == "\\" else 1
            runs.append(cur)
            cur = ""
            i = j + 1
        elif ch in ".^$":
            runs.append(cur)
            cur = ""
            i += 1
        elif ch in "?*":
            runs.append(cur[:-1])
            cur = ""
            i += 1
        elif ch == "+":
            runs.append(cur)
            cur = ""
            i += 1
        elif ch == "{":
            runs.append(cur[:-1])
            cur = ""
            i = b.index("}", i) + 1
        else:
            cur += ch
            i += 1
    runs.append(cur)
    best = max(runs, key=len)
    if len(best) >= 3:
        return [best.lower()]
    for g in groups:                       # no literal outside: a required group may bound it
        if g is None:
            continue
        inner = re.sub(r"^\((?:\?[aiLmsux]*:)?", "", g)[:-1]
        alts = [_branch_hints(x) for x in _split_top(inner)]
        if all(a is not None for a in alts):
            return [h for a in alts for h in a]
    return None


def hints(rx):
    try:
        alts = [_branch_hints(b) for b in _split_top(rx)]
    except (ValueError, IndexError):
        return None
    if any(a is None for a in alts):
        return None
    return tuple(sorted({h for a in alts for h in a}))


# ---------------------------------------------------------------------------------------------------- scan

def _excerpt(text, a, b):
    lo = max(text.rfind("\n", 0, a) + 1, a - 70)
    hi = text.find("\n", b)
    hi = min(len(text) if hi < 0 else hi, b + 70)
    return " ".join(text[lo:hi].split())[:180]


def _line(starts, pos):
    return bisect.bisect_right(starts, pos)


def _context(text, pos, base):
    """lean / python lines that import or open a name are their own consumer category."""
    lo = text.rfind("\n", 0, pos) + 1
    head = text[lo:lo + 12].lstrip()
    if base == "lean":
        if head.startswith("import "):
            return "lean:import"
        if head.startswith(("namespace ", "open ", "end ")):
            return "lean:namespace"
    elif base == "python" and head.startswith(("import ", "from ")):
        return "python:import"
    return base


class Cell:
    __slots__ = ("n", "files", "locs")

    def __init__(self):
        self.n, self.files, self.locs = 0, set(), []

    def add(self, path, line, excerpt, k=1):
        self.n += k
        self.files.add(path)
        if len(self.locs) < LOCS and line is not None:
            self.locs.append((path, line, excerpt))


def scan(tree, names, atlas=None, collisions=T.COLLISIONS, discover=T.DISCOVER, prefilter=True):
    """Count every name by consumer category and standing over `tree` (and the atlas branch's tree, if given).

    Returns {"names": {id: {(category, standing): Cell}}, "senses": {(word, i): {"hard": Cell, "live": Cell, "other":
    Cell}} (live code and configuration, live prose, everything else),
    "tokens": {token: [count, files, live count, kind]}, "titles": [(where, title)], "files": {...}}."""
    hint = hints if prefilter else (lambda rx: None)
    rxs = [(nid, re.compile(rx), hint(rx)) for nid, _ref, _label, rx, _flags in names]
    senses = []
    for c in collisions:
        for i, (_label, rx, where, _cite) in enumerate(c["senses"]):
            senses.append(((c["word"], i), re.compile(rx), where, hint(rx)))
    disc = [(kind, re.compile(rx), hint(rx)) for kind, rx in discover]
    title_rx = re.compile(r"<title>([^<{]{1,120})</title>")
    out = {"names": {nid: {} for nid, _, _ in rxs},
           "senses": {key: {"hard": Cell(), "live": Cell(), "other": Cell()} for key, _, _, _ in senses},
           "tokens": {}, "titles": [],
           "files": {"scanned": 0, "excluded": 0, "unread": {}, "by_standing": {"live": 0, "generated": 0, "immutable": 0}}}

    def one(tr, path, shown, cat, standing, is_atlas):
        # the path itself is a consumer: a rename moves it
        comps = _components(path)
        for nid, rx, _h in rxs:
            if any(rx.search(c) for c in comps):
                out["names"][nid].setdefault(("path", standing), Cell()).add(shown, 0, shown)
        for key, rx, where, _h in senses:
            if where == "@atlas-paths" and is_atlas and rx.search(path):
                out["senses"][key]["hard"].add(shown, 0, shown)
        text, why = text_of(tr.read(path))
        if text is None:
            out["files"]["unread"][why] = out["files"]["unread"].get(why, 0) + 1
            return
        out["files"]["scanned"] += 1
        out["files"]["by_standing"][standing] += 1
        starts = None
        split = cat in ("lean", "python")
        low = text.lower() if prefilter else ""
        for nid, rx, h in rxs:
            if h and not any(x in low for x in h):
                continue
            cells = out["names"][nid]
            for m in rx.finditer(text):
                c = _context(text, m.start(), cat) if split else cat
                cell = cells.get((c, standing))
                if cell is None:
                    cell = cells[(c, standing)] = Cell()
                if len(cell.locs) < LOCS:
                    if starts is None:
                        starts = [0] + [x.start() + 1 for x in re.finditer("\n", text)]
                    cell.add(shown, _line(starts, m.start()), _excerpt(text, m.start(), m.end()))
                else:
                    cell.add(shown, None, None)
        for key, rx, where, h in senses:
            if where == "@atlas-paths" or is_atlas:
                continue
            if where is not None and not path.startswith(where):
                continue
            if h and not any(x in low for x in h):
                continue
            cell = out["senses"][key]["other" if standing != "live" else "live" if cat in T.SOFT else "hard"]
            for m in rx.finditer(text):
                if len(cell.locs) < LOCS:
                    if starts is None:
                        starts = [0] + [x.start() + 1 for x in re.finditer("\n", text)]
                    cell.add(shown, _line(starts, m.start()), _excerpt(text, m.start(), m.end()))
                else:
                    cell.add(shown, None, None)
        for kind, rx, h in disc:
            if h and not any(x in low for x in h):
                continue
            for m in rx.finditer(text):
                tok = m.group(0).rstrip("-_")
                row = out["tokens"].get(tok)
                if row is None:
                    row = out["tokens"][tok] = [0, set(), 0, kind]
                row[0] += 1
                row[1].add(shown)
                row[2] += standing != "immutable"
        if standing == "live" and cat != "tests" and path.endswith((".html", ".py", ".tmpl")):     # a test's fixture is no page
            for m in title_rx.finditer(text):
                out["titles"].append((shown, " ".join(m.group(1).split())))

    for path in tree.paths():
        if excluded(path):
            out["files"]["excluded"] += 1
            continue
        cat, standing, _why = classify(path)
        one(tree, path, path, cat, standing, False)
    if atlas is not None:
        for path in atlas.paths():
            one(atlas, path, "atlas:" + path, "atlas-branch", "live", True)
    out["titles"].sort()
    return out


# ------------------------------------------------------------------------------------------------- summaries

def name_summary(cells):
    """Totals of one name: live hard, live soft, generated, immutable occurrences; live files; categories.
    `paths` are tracked paths a rename would move; paths under history never move and are `paths_immutable`."""
    s = {"hard": 0, "soft": 0, "generated": 0, "immutable": 0, "paths": 0, "paths_immutable": 0, "imports": 0}
    live_files, all_files, cats = set(), set(), {}
    for (cat, standing), cell in cells.items():
        all_files |= cell.files
        cats[f"{cat}|{standing}"] = cell.n
        if cat == "path":
            s["paths_immutable" if standing == "immutable" else "paths"] += cell.n
        if standing == "immutable":
            s["immutable"] += cell.n
        elif standing == "generated":
            s["generated"] += cell.n
        else:
            if cat != "path":
                live_files |= cell.files
            s["soft" if cat in T.SOFT else "hard"] += cell.n
            if cat in ("lean:import", "python:import"):
                s["imports"] += cell.n
    s["live"] = s["hard"] + s["soft"]
    s["live_files"] = len(live_files)
    s["files"] = len(all_files)
    s["categories"] = dict(sorted(cats.items()))
    return s


def assign(token):
    for prefix, ref in T.ASSIGN:
        if token.startswith(prefix):
            return ref
    return None
