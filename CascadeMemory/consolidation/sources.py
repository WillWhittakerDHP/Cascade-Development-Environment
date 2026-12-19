#!/usr/bin/env python3
"""Sources of research Lean beyond the pinned Git population (CE-36): Lab workspaces and alternate versions.

    sources.py workspaces                    list every workspace the server knows (live and retired)
    sources.py sweep [--only WS ...]         walk each live workspace's files and read every research .lean file
                                             (resumable: one JSON per workspace under $CASCADE_CONSOLIDATION_SWEEP)
    sources.py include [--cards FILE]        place workspace-only research Lean in the successor tree and write
                                             population.workspaces.json
    sources.py alternates                    classify every alternate version; add the divergent ones beside the
                                             chosen file; write alternates.json
    sources.py results                       fold the workspace build's result for every added file into both JSON files

    sources.py citations --objects F --status F [--cards-out F]
                                             what the cards cite and what the server's experimental index could not
                                             compile, as coverage.inputs.json (from CE-35's objects.json for a memory
                                             snapshot and a saved `status` reply)
    sources.py added                         the files this stage added to the tree

To rerun: workspaces, sweep, citations --cards-out C, include --cards C, alternates,
`tree.py build --only $(sources.py added)`, results, then coverage.py. `results` reads the build's STATUS.json
from $CASCADE_CONSOLIDATION_BUILD, as tree.py does.

Only `workspaces` and `sweep` use the network, and they only read: workspace_list, file_list, file_read (and
`status`, `research_get`, `sweep_candidates(state="all")`, which nothing here marks). A workspace's last-use time is
not moved by a listing or a read (gateway `core.read_file`, `core.list_dir`). Use the authorized session proxy
or the same preconfigured CASCADE_LAB_TOKEN as the CLI at the production Lab API.

What a sweep reads. A workspace is a checkout of this repository at its base, plus what its researchers wrote. The
walk lists every directory except the groups `population.json` excludes from the Git population (the same prefixes,
`assemble.EXCLUDED`) and build directories, and reads every `.lean` file it finds. A file is "in Git" when its Git
blob id is reachable from the pinned Git population's refs; otherwise it is workspace-only and its
text is kept beside the sweep record.

Declarations are compared by a text reading, not by Lean: comments removed, whitespace collapsed, a declaration is a
command that starts in column 0 with a declaration keyword, named within the enclosing `namespace`s. It is enough to
say that one version holds something another lacks; it is not an equivalence check."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import assemble  # noqa: E402
import tree as T  # noqa: E402

REPO = HERE.parents[1]
ROOT = REPO / "CascadeMemory" / "Successor"
LAB_API = "https://api.cascadelab.dev/api/v1"
API = os.environ.get("CASCADE_LAB_API", LAB_API)
SWEEP = pathlib.Path(os.environ.get("CASCADE_CONSOLIDATION_SWEEP", T.DATA / "sweep"))
POPULATION = HERE / "population.json"
WORKSPACES_JSON = HERE / "population.workspaces.json"
ALTERNATES_JSON = HERE / "alternates.json"
COVERAGE_INPUTS = HERE / "coverage.inputs.json"
SKIP_DIRS = {".git", ".lake", ".work", "lake-packages", "node_modules", "__pycache__"}
LIST_CAP = 2000                       # the gateway returns at most this many entries of one directory
SECRET = re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----|\bgh[pousr]_[A-Za-z0-9]{30,}|\bsk-[A-Za-z0-9_-]{30,}|"
                    r"\bAKIA[0-9A-Z]{16}\b|(?i:authorization:\s*bearer\s+[A-Za-z0-9._-]{20,})")


# ------------------------------------------------------------------------------------------------ the Lab

class LabError(Exception):
    def __init__(self, message, status=None):
        super().__init__(message)
        self.status = status


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Lab:
    """The Lab's REST interface, as CE-35's `pull.Lab`: a bounded number of calls at once, retries with backoff,
    and read-only by the list of tools it accepts (`return_file`, the engineer's own return, is the one write).
    `transport(tool, body) -> (status, payload)` is replaced by tests."""

    READS = {"workspace_list", "ws_list", "file_list", "file_read", "status", "research_get", "sweep_candidates",
             "commission_status"}
    WRITES = {"return_file"}

    def __init__(self, api=API, transport=None, tries=5, pause=time.sleep, timeout=120, concurrent=4,
                 commission=None, participant_id=None):
        if bool(commission) != bool(participant_id):
            raise LabError("supply both commission and participant_id")
        self.attribution = {"commission": commission, "participant_id": participant_id} if commission else {}
        self.api, self.tries, self.pause, self.timeout = api.rstrip("/"), tries, pause, timeout
        self.transport = transport or self._http
        self.calls = {}
        self._lock = threading.Lock()
        self._gate = threading.BoundedSemaphore(concurrent)

    def _http(self, tool, body):
        token = os.environ.get("CASCADE_LAB_TOKEN")
        if token and self.api != LAB_API:
            raise LabError("CASCADE_LAB_TOKEN requires the production Lab API endpoint")
        req = urllib.request.Request(f"{self.api}/{tool}", json.dumps(body).encode("utf-8"),
                                     {"content-type": "application/json"})
        if token:
            req.add_unredirected_header("Authorization", f"Bearer {token}")
        try:
            with urllib.request.build_opener(NoRedirect()).open(req, timeout=self.timeout) as r:
                return r.status, json.loads(r.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            raw = e.read().decode("utf-8", "replace")
            try:
                return e.code, json.loads(raw)
            except ValueError:
                return e.code, {"ok": False, "error": raw[:300]}

    UNATTRIBUTED = {"workspace_list", "ws_list"}       # these pass every argument on, and take no attribution

    def call(self, tool, body=None, write=False):
        if tool not in self.READS and not (write and tool in self.WRITES):
            raise LabError(f"{tool} is not a call this stage may make")
        body = dict(body or {})
        if tool == "sweep_candidates" and body.get("state") != "all":
            raise LabError("sweep_candidates is only read with state='all' (any other listing may mark the ledger)")
        if write and not self.attribution:
            raise LabError("a return needs explicit commission and participant_id")
        if tool not in self.UNATTRIBUTED:
            body.update(self.attribution)
        with self._lock:
            self.calls[tool] = self.calls.get(tool, 0) + 1
        err = None
        for attempt in range(self.tries):
            try:
                with self._gate:
                    status, payload = self.transport(tool, body)
            except (OSError, ValueError) as e:              # network, proxy, truncated or non-JSON reply
                err = LabError(f"{type(e).__name__}: {e}")
            else:
                if isinstance(payload, dict) and payload.get("ok"):
                    return payload.get("result")
                msg = str((payload or {}).get("error") if isinstance(payload, dict) else payload)[:300]
                err = LabError(msg, status)
                if status and 400 <= status < 500 and status not in (408, 429):
                    raise err                               # a refusal is an answer: do not repeat it
            if attempt + 1 < self.tries:
                self.pause(min(30, 2 ** attempt))
        raise err


def list_workspaces(lab, page=500):
    """Every workspace the server lists, live first (the server's order), each as `ws_list` has it."""
    rows, offset, total, live = [], 0, None, None
    while offset is not None:
        res = lab.call("workspace_list", {"limit": page, "offset": offset, "full": True})
        rows += res["workspaces"]
        total, live, offset = res["total"], res["live"], res.get("next_offset")
    if len(rows) != total or len({r["ws"] for r in rows}) != total:
        raise LabError(f"workspace listing changed while paging: {len(rows)} rows, total {total}")
    return {"total": total, "live": live, "workspaces": rows}


# ------------------------------------------------------------------------------------------------ Git

def blob_id(data):
    """The Git blob id of `data` (bytes)."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, repo=REPO, binary=False):
    p = subprocess.run(["git", "-C", str(repo), *args], capture_output=True)
    if p.returncode:
        raise SystemExit(f"git {' '.join(args)}: {p.stderr.decode()[-400:]}")
    return p.stdout if binary else p.stdout.decode("utf-8", "replace")


def population_commits(pop):
    pins = sorted(set(pop["refs"].values()))
    if not pins or any(not re.fullmatch(r"[0-9a-f]{40}", sha) for sha in pins):
        raise SystemExit("the population needs full Git ref pins")
    return pins


def known_blobs(pop, repo=REPO):
    """Reachable object ids from the pinned Git population (file contents already have blob ids)."""
    if git("rev-parse", "--is-shallow-repository", repo=repo).strip() != "false":
        raise SystemExit("sweep needs the full Git history of the pinned population")
    p = subprocess.run(["git", "-C", str(repo), "rev-list", "--objects", "--no-object-names", "--stdin"],
                       input="\n".join(population_commits(pop)) + "\n", capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"could not read the pinned Git objects: {p.stderr.strip()}")
    return set(p.stdout.splitlines())


def blob_paths(pop, repo=REPO):
    """blob id -> every path a commit on a pinned ref has written it to."""
    out = git("log", "--format=", "--raw", "--no-abbrev", "-m", "--root", "--no-renames", *population_commits(pop),
              repo=repo)
    paths = {}
    for line in out.splitlines():
        if line.startswith(":"):
            meta, path = line.split("\t", 1)
            new = meta.split()[3]
            if set(new) != {"0"}:
                paths.setdefault(new, set()).add(path)
    return paths


def population_blobs(pop):
    """blob id -> [(path, 'chosen' | 'alternate')] for the pinned population."""
    out = {}
    for path, f in pop["files"].items():
        out.setdefault(f["blob"], []).append((path, "chosen"))
        for a in f["alternates"]:
            out.setdefault(a["blob"], []).append((path, "alternate"))
    return out


# ------------------------------------------------------------------------------------------------ the sweep

def skipped(path, is_dir=True):
    """Why the walk does not enter `path` (a workspace-relative directory), or None."""
    name = path.rsplit("/", 1)[-1]
    if name in SKIP_DIRS:
        return "build or tool directory"
    prefix = assemble.excluded(path + "/" if is_dir else path)
    return f"excluded group {prefix}" if prefix else None


def walk(lab, ws, pool):
    """Every file of the workspace outside the skipped directories: ({path: bytes}, skipped dirs, errors)."""
    files, skips, errors, level = {}, {}, [], [""]
    while level:
        def one(d):
            try:
                return d, lab.call("file_list", {"workspace": ws, "path": d}), None
            except LabError as e:
                return d, [], str(e)
        nxt = []
        for d, rows, err in pool.map(one, level):
            if err:
                errors.append({"dir": d, "error": err})
                continue
            if len(rows) >= LIST_CAP:
                errors.append({"dir": d, "error": f"listing truncated at {LIST_CAP} entries"})
            for r in rows:
                path = f"{d}/{r['name']}" if d else r["name"]
                if r["kind"] == "dir":
                    why = skipped(path)
                    if why:
                        skips[path] = why
                    else:
                        nxt.append(path)
                elif r["kind"] == "file":
                    files[path] = r.get("bytes")
                else:
                    errors.append({"path": path, "error": f"not a regular file ({r['kind']})"})
        level = nxt
    return files, skips, errors


def sweep_one(lab, meta, known, pool, store):
    """Walk one live workspace and read every `.lean` file outside the skipped groups."""
    ws = meta["ws"]
    doc = {"ws": ws, "kind": meta.get("kind"), "commission": meta.get("commission"), "branch": meta.get("branch"),
           "last_used_at": meta.get("last_used_at"), "created_at": meta.get("created_at"),
           "purpose": meta.get("purpose"), "build_id": meta.get("build_id"),
           "acquired_by": lab.attribution, "read_started_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    if meta.get("kind") == "release":
        try:
            top = lab.call("file_list", {"workspace": ws, "path": ""})
        except LabError as e:
            return {**doc, "state": "unreadable", "error": str(e)}
        return {**doc, "state": "not_walked", "why": "release workspace: a checkout of the foundation repository",
                "top": [r["name"] for r in top]}
    files, skips, errors = walk(lab, ws, pool)
    if errors and not files:
        return {**doc, "state": "unreadable", "error": errors[0]["error"], "errors": errors}
    lean = sorted(p for p in files if p.endswith(".lean"))

    def read(path):
        try:
            text = lab.call("file_read", {"workspace": ws, "path": path})["content"]
        except LabError as e:
            return path, None, str(e)
        return path, text, None
    rows = []
    for path, text, err in pool.map(read, lean):
        if err:
            rows.append({"path": path, "bytes": files[path], "state": "unreadable", "error": err})
            continue
        data = text.encode("utf-8")
        row = {"path": path, "bytes": files[path], "sha256": sha256(data), "blob": blob_id(data),
               "state": "in_git" if blob_id(data) in known else "workspace_only"}
        if len(data) != files[path]:
            row["size_mismatch"] = len(data)        # not valid UTF-8 (replaced on the way out), or edited meanwhile
        if row["state"] == "workspace_only":
            (store / f"{row['sha256']}.lean").write_bytes(data)
        rows.append(row)
    return {**doc, "state": "examined", "files": len(files), "skipped_dirs": skips, "errors": errors, "lean": rows}


def sweep(lab, listing, known, out=SWEEP, only=(), workers=4, log=print):
    out.mkdir(parents=True, exist_ok=True)
    store = out / "blobs"
    store.mkdir(exist_ok=True)
    live = [w for w in listing["workspaces"] if not w.get("retired_at")]
    if only:
        live = [w for w in live if w["ws"] in set(only)]
    done = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        for i, meta in enumerate(live):
            dest = out / "ws" / f"{meta['ws']}.json"
            if dest.is_file():
                continue
            doc = sweep_one(lab, meta, known, pool, store)
            dest.parent.mkdir(exist_ok=True)
            T.write_json(dest, doc)
            done += 1
            n = sum(1 for r in doc.get("lean", []) if r["state"] == "workspace_only")
            log(f"[{i + 1}/{len(live)}] {meta['ws']}: {doc['state']}, {len(doc.get('lean', []))} lean, "
                f"{n} workspace-only", flush=True)
    return done


# ------------------------------------------------------------------------------------------------ declarations

def strip_comments(text):
    """`text` without comments (strings kept)."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; i += 2
            elif text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif string:
            if text[i] == "\\":
                out.append(text[i:i + 2]); i += 2
            else:
                string = text[i] != '"'
                out.append(text[i]); i += 1
        elif text.startswith("/-", i):
            depth = 1; i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            string = text[i] == '"'
            out.append(text[i]); i += 1
    return "".join(out)


def squash(text):
    return " ".join(text.split())


PROVED = ("theorem", "lemma", "example")          # an instance can carry data: its whole text is its statement
DECL = ("theorem", "lemma", "def", "abbrev", "structure", "inductive", "class", "instance", "example", "axiom",
        "opaque", "alias", "irreducible_def")
NOTATION = ("notation", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax", "elab",
            "elab_rules", "declare_syntax_cat", "notation3", "binder_predicate", "initialize", "register_simp_attr")
MODIFIER = ("private", "protected", "noncomputable", "unsafe", "partial", "nonrec", "public", "meta", "scoped",
            "local", "@[")
CONTEXT = ("namespace", "section", "end", "open", "variable", "universe", "set_option", "attribute", "export",
           "omit", "include", "mutual", "import", "deriving", "#", "suppress_compilation", "unseal", "seal",
           "termination_by", "decreasing_by", "run_cmd", "library_note", "add_decl_doc", "module", "prelude")
_WORD = re.compile(r"[A-Za-z_#@][A-Za-z0-9_'!?.\[]*")
_NAME = re.compile(r"(?:«[^»]+»|[A-Za-z_\u0370-\uffff][A-Za-z0-9_'!?\u0370-\uffff]*)(?:\.(?:«[^»]+»|[A-Za-z_\u0370-\uffff]"
                   r"[A-Za-z0-9_'!?\u0370-\uffff]*))*")


def _head(line):
    """(kind, rest) for a column-0 line that starts a command: kind is a DECL/NOTATION keyword, 'context', or None
    (a continuation of the command before it)."""
    rest = line
    seen_modifier = False
    while True:
        rest = rest.lstrip()
        if rest.startswith("@["):
            depth, j = 0, 1
            while j < len(rest):
                depth += rest[j] == "["
                depth -= rest[j] == "]"
                j += 1
                if depth == 0:
                    break
            rest, seen_modifier = rest[j:], True
            continue
        m = _WORD.match(rest)
        word = m[0] if m else ""
        if word in MODIFIER:
            rest, seen_modifier = rest[len(word):], True
            continue
        if word in DECL or word in NOTATION:
            return word, rest[len(word):]
        if word in CONTEXT or rest.startswith("#") or word.startswith("#"):
            return "context", rest
        return ("modifier" if seen_modifier and not rest.strip() else None), rest


def _signature(text):
    """A declaration up to its body: the first `:=` outside brackets (else `where` or `|`)."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth <= 0 and text.startswith(":=", i):
            return text[:i]
    m = re.search(r"\swhere\b|\n\s*\|", text)
    return text[:m.start()] if m else text


def declarations(text):
    """[{name, kind, text, statement}] for every declaration command of a Lean file, by the text reading above.
    `text` and `statement` are whitespace-collapsed and comment-free; a nameless command (an anonymous instance, an
    `example`, a notation) is named by its kind and a digest of its statement."""
    lines = strip_comments(text).split("\n")
    commands, cur = [], None          # [kind, [lines], namespace]
    scope = []                        # ("namespace", name) | ("section", name) | ("mutual", "")
    pending = []                      # attribute/modifier-only lines that belong to the next command

    def namespace():
        return ".".join(n for k, n in scope if k == "namespace" and n)
    for line in lines:
        if not line.strip():
            continue
        if line[0] in " \t":
            if cur:
                cur[1].append(line)
            continue
        kind, rest = _head(line)
        if kind is None:
            if cur:
                cur[1].append(line)
            continue
        if kind == "modifier":
            pending.append(line); cur = None
            continue
        if kind == "context":
            word = (_WORD.match(rest) or [""])[0]
            arg = rest[len(word):].strip()
            if word in ("namespace", "section", "mutual"):
                scope.append((word, arg.split()[0] if arg else ""))
            elif word == "end" and scope:
                scope.pop()
            elif word in ("termination_by", "decreasing_by", "deriving") and cur:
                cur[1].append(line)
                continue
            if word in ("open", "set_option", "omit", "include", "attribute", "unseal") and re.search(r"\bin\s*$", rest):
                pending.append(line)      # `open X in` / `set_option … in` prefixes the next command
            cur = None
            continue
        cur = [kind, pending + [line], namespace()]
        pending = []
        commands.append(cur)
    out = []
    for kind, body, ns in commands:
        full = squash("\n".join(body))
        # the declared name: the first name after the keyword (skipping attribute and priority brackets)
        after = re.split(r"\b%s\b" % re.escape(kind), "\n".join(body), maxsplit=1)[-1].lstrip()
        if kind == "class" and after.startswith(("inductive ", "abbrev ")):
            after = after.split(None, 1)[1]
        while after.startswith(("(priority", "(prio", "@[", "(name")) and kind == "instance":
            after = after[after.index(")" if after[0] == "(" else "]") + 1:].lstrip()
        m = _NAME.match(after) if kind in DECL and kind != "example" else None
        signature = squash(_signature("\n".join(body)))
        statement = signature if kind in PROVED else full
        if m and not (kind == "instance" and after[m.end():].lstrip()[:1] not in (":", "(", "[", "{", "")
                      and not after[m.end():].lstrip().startswith(":")):
            name = m[0]
            name = name[len("_root_."):] if name.startswith("_root_.") else (f"{ns}.{name}" if ns else name)
        else:
            digest = hashlib.sha256(signature.encode("utf-8")).hexdigest()[:10]
            name = f"{ns + '.' if ns else ''}«{kind} {digest}»"
        out.append({"name": name, "kind": kind, "text": full, "statement": statement})
    return out


def compare(chosen, other):
    """How `other` (an alternate or a workspace version) stands to `chosen`, declaration by declaration."""
    c, o = declarations(chosen), declarations(other)
    same_text = squash(strip_comments(chosen)) == squash(strip_comments(other))

    def index(ds):
        by = {}
        for d in ds:
            by.setdefault(d["name"], []).append(d)
        return by
    cb, ob = index(c), index(o)
    only_other = sorted(n for n in ob if n not in cb)
    only_chosen = sorted(n for n in cb if n not in ob)
    statement_differs, proof_differs = [], []
    for n in sorted(set(cb) & set(ob)):
        cs, os_ = sorted(d["statement"] for d in cb[n]), sorted(d["statement"] for d in ob[n])
        if cs != os_:
            statement_differs.append(n)
        elif sorted(d["text"] for d in cb[n]) != sorted(d["text"] for d in ob[n]):
            proof_differs.append(n)
    if same_text:
        cls = "identical"
    elif not only_other and not statement_differs:
        cls = "earlier" if (only_chosen or proof_differs) else "identical_declarations"
    else:
        cls = "divergent"
    return {"class": cls, "declarations": {"chosen": len(c), "other": len(o)},
            "only_in_other": only_other, "only_in_chosen": only_chosen,
            "statement_differs": statement_differs, "proof_differs": proof_differs,
            **({"shape": "superset" if not only_chosen else "both_sides"} if cls == "divergent" else {})}


# ------------------------------------------------------------------------------------------------ placing files

def slug(name):
    return re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_")


def beside(path, tag, name):
    """`<dir>/<stem>__<tag>_<slug>.lean`: a second file beside `path`, with a module name that needs no quoting."""
    p = pathlib.PurePosixPath(path)
    return (p.parent / f"{p.stem}__{tag}_{slug(name)}.lean").as_posix()


def rewrite_imports(text, rel, available, target_of):
    """`text` with every local import replaced by the one module name of the file it resolves to. `available`: the
    paths of the importing file's own source (a workspace, a ref); `target_of(path)`: the successor path of that
    source's file, or None when the tree has no file for it. Returns (text, unresolved local imports)."""
    out, last, loose = [], 0, []
    for start, end, name in T.import_spans(text):
        dep = T.resolve(rel, name, available)
        if not dep:
            continue
        target = target_of(dep)
        if target is None:
            loose.append(name)
            continue
        canon = T.module_of(target)
        if canon != name:
            out.append(text[last:start]); out.append(canon); last = end
    out.append(text[last:])
    return "".join(out), loose


def write_json(path, doc):
    pathlib.Path(path).write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n", encoding="utf-8")


def read_json(path):
    return json.loads(pathlib.Path(path).read_text(encoding="utf-8"))


def blob_text(blob):
    return git("cat-file", "blob", blob, binary=True).decode("utf-8", "replace")


# Workspaces whose Lean is a tooling experiment, not research Lean (not placed in the tree).
NOT_RESEARCH = {
    "reuse-blind": "proof-reuse experiment (ended; its known answers were published on 7 December 2026 as D3 "
                   "retrieval fixtures): tooling trial, restated foundation statements",
    "reuse-blind-chatgpt": "preregistered blind proof-reuse experiment (ended; its known answers were published on "
                           "7 December 2026 as D3 retrieval fixtures): tooling trial, copies of foundation modules",
}
SCRATCH_STEMS = {"Ping", "Tick"}


def engineering(meta):
    """Why a workspace is an engineering or trial workspace and not a research one, or None."""
    cid, name = meta.get("commission") or "", meta.get("ws") or ""
    if cid == "CE-22" or (not cid and name.startswith("ce22-")):
        return ("CE-22 trial workspace: competing implementation trials, kept apart as the population keeps `ce22/` "
                "(#456)")
    if name in NOT_RESEARCH:
        return NOT_RESEARCH[name]
    if re.fullmatch(r"CE-\d+", cid):
        return f"engineering workspace ({cid}): tooling, tests or generated files, not research Lean"
    if not cid and re.match(r"(eng|e2e|ops|probe|test|l\d)-", name):
        return "engineering workspace (no commission; named as a test or probe): not research Lean"
    return None


def scratch(path, decls):
    """Why a file is scratch and not copied, or None."""
    if not decls:
        return "no declarations (scratch)"
    if all(d["kind"] == "example" for d in decls):
        return "no declaration but anonymous examples (scratch)"
    if pathlib.PurePosixPath(path).stem in SCRATCH_STEMS:
        return "a connectivity check (scratch)"
    return None


def inherited_roles(repo=REPO):
    """CascadeMemory path -> the maintained subject that holds it as its inherited source."""
    roles = {}
    for s in sorted((repo / "CascadeMemory" / "subjects").glob("*/subject.json")):
        for module, role in (read_json(s).get("modules") or {}).items():
            if role == "inherited":
                roles[module.replace(".", "/") + ".lean"] = s.parent.name
    return roles


def include(sweep_dir=SWEEP, root=ROOT, pop_path=POPULATION, out_path=WORKSPACES_JSON, cards=None, write=True,
            paths_of=None, roles=None, read_blob=None):
    """Place every workspace-only research Lean file in the tree and write population.workspaces.json."""
    pop = read_json(pop_path)
    popblobs = population_blobs(pop)
    paths_of = blob_paths(pop) if paths_of is None else paths_of
    roles = inherited_roles() if roles is None else roles
    listing = read_json(sweep_dir / "workspaces.json")
    meta = {w["ws"]: w for w in listing["workspaces"]}
    docs = [read_json(p) for p in sorted((sweep_dir / "ws").glob("*.json"))]
    previous = read_json(out_path) if pathlib.Path(out_path).is_file() else {"files": []}
    added_before = {f["successor"] for f in previous["files"] if f.get("successor")}
    tree_files = set(T.files(root)) - added_before          # the tree as the Git population made it
    origin_of = {T.moved(p): p for p in pop["files"]}      # successor path -> population path
    tree_dirs = {str(pathlib.PurePosixPath(T.moved(p)).parent) for p in pop["files"]}
    cards = cards or {}

    # every workspace Lean file that is not a file of the population, by content
    contents = {}                 # sha256 -> {"text", "holders": [(ws, path)], ...}
    per_ws = {}
    for d in docs:
        row = {k: d.get(k) for k in ("commission", "last_used_at", "branch", "state", "kind")}
        row.update({"lean": 0, "in_population": 0, "in_git_history": 0, "in_git_elsewhere": 0, "workspace_only": 0,
                    "unreadable": 0})
        if d["state"] != "examined":
            row["why"] = d.get("why") or d.get("error")
            per_ws[d["ws"]] = row
            continue
        row["dir_errors"] = len(d.get("errors") or [])
        for f in d["lean"]:
            row["lean"] += 1
            if f["state"] == "unreadable":
                row["unreadable"] += 1
                continue
            where = "workspace_only"
            if f["blob"] in popblobs:
                where = "in_population"
            elif f["state"] == "in_git":
                at = paths_of.get(f["blob"], set())
                where = "in_git_history" if f["path"] in at else "in_git_elsewhere"
            row[where] += 1
            if where in ("workspace_only", "in_git_elsewhere"):
                c = contents.setdefault(f["sha256"], {"sha256": f["sha256"], "blob": f["blob"], "bytes": f["bytes"],
                                                      "holders": [], "where": where})
                c["holders"].append((d["ws"], f["path"]))
                if where == "in_git_elsewhere":
                    c["git_paths"] = sorted(paths_of.get(f["blob"], set()))
        per_ws[d["ws"]] = row

    # a saved sweep may withhold a file it may not publish (withheld.json): its recorded declaration count stands in
    # for its text, and it must not be one the tree would take
    withheld = {w["sha256"]: w for w in (read_json(sweep_dir / "withheld.json")["files"]
                                         if (sweep_dir / "withheld.json").is_file() else [])}

    def text_of(c):
        if c["where"] == "workspace_only" and c["sha256"] in withheld:
            w = withheld[c["sha256"]]
            if w["blob"] != c["blob"] or w["bytes"] != c["bytes"]:
                raise SystemExit(f"withheld sweep file {c['sha256']} does not match its receipt")
            return None
        if c["where"] == "workspace_only":
            raw = (sweep_dir / "blobs" / f"{c['sha256']}.lean").read_bytes()
            if sha256(raw) != c["sha256"] or blob_id(raw) != c["blob"]:
                raise SystemExit(f"sweep blob {c['sha256']} does not match its receipt")
            return raw.decode("utf-8")
        saved = sweep_dir / "git-blobs" / c["blob"]       # Git objects the clone may lack, saved with the sweep
        if read_blob is None and saved.is_file():
            raw = saved.read_bytes()
            if blob_id(raw) != c["blob"]:
                raise SystemExit(f"saved Git blob {c['blob']} does not match its id")
            return raw.decode("utf-8", "replace")
        return (read_blob or blob_text)(c["blob"])

    def recency(ws):
        return meta.get(ws, {}).get("last_used_at") or ""

    files, placed = [], {}        # placed: successor path -> sha256
    by_target = {}
    for c in contents.values():
        c["text"] = text_of(c)
        c["decls"] = (declarations(c["text"]) if c["text"] is not None
                      else [None] * withheld[c["sha256"]]["declarations"])
        c["holders"].sort()
        c["holders"].sort(key=lambda h: recency(h[0]), reverse=True)
        c["holders"].sort(key=lambda h: bool(engineering(meta.get(h[0], {}))))
        c["ws"], c["path"] = c["holders"][0]             # a research workspace first, the most recently used
        by_target.setdefault(T.moved(c["path"]), []).append(c)

    for target in sorted(by_target):
        # the version with most declarations takes the path; between equals, the most recently used workspace's
        group = sorted(by_target[target], key=lambda c: c["sha256"])
        group.sort(key=lambda c: recency(c["ws"]), reverse=True)
        group.sort(key=lambda c: -len(c["decls"]))
        primary, beside_tree = None, []
        for c in group:
            entry = {"workspace": c["ws"], "path": c["path"], "sha256": c["sha256"], "blob": c["blob"],
                     "bytes": c["bytes"], "last_used_at": recency(c["ws"]),
                     "commission": meta.get(c["ws"], {}).get("commission"),
                     "also_held_by": [{"workspace": w, "path": p} for w, p in c["holders"][1:]],
                     "declarations": len(c["decls"]), "successor": None}
            c["entry"] = entry
            files.append(entry)
            if c["where"] == "in_git_elsewhere":
                entry["git_copies"] = c["git_paths"]
                role = [roles[p[len("CascadeMemory/"):]] if p.startswith("CascadeMemory/") and
                        p[len("CascadeMemory/"):] in roles else roles.get(p) for p in c["git_paths"]]
                role = [r for r in role if r]
                if role:
                    entry["why_not_copied"] = (f"the same bytes are the inherited source of the maintained subject "
                                               f"`{role[0]}` ({c['git_paths'][0]})")
                    continue
                if not all(assemble.excluded(p) for p in c["git_paths"]):
                    entry["why_not_copied"] = "the same bytes are in Git at another research path: " + \
                                              ", ".join(p for p in c["git_paths"] if not assemble.excluded(p))[:300]
                    continue
            eng = engineering(meta.get(c["ws"], {}))
            if eng:
                # an engineering commission's file is taken only where the Git population already holds research
                # Lean in the same directory (a critic's audit beside the bridge it audits)
                entry["engineering_workspace"] = True
                same_dir = str(pathlib.PurePosixPath(target).parent) in tree_dirs
                if not same_dir or not re.fullmatch(r"CE-\d+", meta[c["ws"]].get("commission") or "") \
                        or meta[c["ws"]].get("commission") == "CE-22":
                    entry["why_not_copied"] = eng
                    continue
            if c["text"] is None:
                raise SystemExit(f"withheld sweep file {c['sha256']} ({c['ws']}: {c['path']}) would be placed in the "
                                 "tree; restore it from its source before replaying")
            if SECRET.search(c["text"]):
                entry["why_not_copied"] = "looks like it holds a credential: not copied, listed for the Owner"
                continue
            if scratch(c["path"], c["decls"]):
                entry["why_not_copied"] = scratch(c["path"], c["decls"])
                continue
            if target in tree_files:
                rel = compare((root / target).read_text(encoding="utf-8"), c["text"])
                entry["against_tree"] = {"tree_path": target, **rel}
                if rel["class"] != "divergent":
                    entry["why_not_copied"] = f"{rel['class']} to the tree's file at this path, by declarations"
                    entry["covered_by"] = target
                    continue
                cover = next(((o, r) for o in beside_tree for r in [compare(o["text"], c["text"])]
                              if r["class"] != "divergent"), None)
                if cover:                    # another workspace's version, already placed, holds all of this one
                    entry["against_primary"] = {"workspace": cover[0]["ws"],
                                                "successor": cover[0]["entry"]["successor"], **cover[1]}
                    entry["why_not_copied"] = (f"{cover[1]['class']} to the version in workspace {cover[0]['ws']}, "
                                               "by declarations")
                    entry["covered_by"] = cover[0]["entry"]["successor"]
                    continue
                beside_tree.append(c)
                dest = beside(target, "ws", c["ws"])
            elif primary is None:
                dest, primary = target, c
            else:
                rel = compare(primary["text"], c["text"])
                entry["against_primary"] = {"workspace": primary["ws"], "successor": primary["entry"]["successor"],
                                            **rel}
                if rel["class"] != "divergent":
                    entry["why_not_copied"] = (f"{rel['class']} to the version in workspace {primary['ws']}, "
                                               "by declarations")
                    entry["covered_by"] = primary["entry"]["successor"]
                    continue
                dest = beside(target, "ws", c["ws"])
            if dest in placed or dest in tree_files:
                dest = beside(dest[:-len(".lean")] + ".lean", "v", c["sha256"][:8])
            entry["successor"] = dest
            placed[dest] = c["sha256"]

    # imports: each added file resolves in its own workspace, then to the tree
    ws_lean = {d["ws"]: {f["path"]: f for f in d.get("lean", [])} for d in docs}
    successor_of = {(w, p): e["successor"] or e.get("covered_by") for e in files
                    if e["successor"] or e.get("covered_by")
                    for w, p in [(e["workspace"], e["path"])] + [(h["workspace"], h["path"]) for h in e["also_held_by"]]}
    by_sha = {e["sha256"]: e["successor"] for e in files if e["successor"]}
    pop_successor = {}
    for path, f in pop["files"].items():
        pop_successor.setdefault(f["blob"], T.moved(path))
    for e in files:
        if not e["successor"]:
            continue
        ws, rel = e["workspace"], e["path"]
        avail = ws_lean[ws]

        def target_of(dep, ws=ws, avail=avail):
            f = avail[dep]
            if (ws, dep) in successor_of:
                return successor_of[(ws, dep)]
            if f.get("sha256") in by_sha:
                return by_sha[f["sha256"]]
            if T.moved(dep) in tree_files:
                return T.moved(dep)
            return pop_successor.get(f.get("blob"))
        text, loose = rewrite_imports(contents[e["sha256"]]["text"], rel, set(avail), target_of)
        e["unresolved_imports"] = loose
        # imports that resolve to a tree file holding another version than the workspace's own copy of it
        other = []
        for _, _, name in T.import_spans(contents[e["sha256"]]["text"]):
            dep = T.resolve(rel, name, set(avail))
            target = target_of(dep) if dep else None
            if not target:
                continue
            held = placed.get(target) or (pop["files"].get(origin_of.get(target)) or {}).get("blob")
            if held not in (avail[dep].get("sha256"), avail[dep].get("blob")):
                other.append({"import": T.module_of(target), "workspace_path": dep})
        e["imports_other_version"] = other
        e["workspace_build"] = meta.get(ws, {}).get("build_id")
        e["successor_sha256"] = sha256(text.encode("utf-8"))
        e["imports_rewritten"] = text != contents[e["sha256"]]["text"]
        if write:
            dest = root / e["successor"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text, encoding="utf-8")
    if write:
        for old in sorted(added_before - set(placed)):
            if (root / old).is_file():
                (root / old).unlink()
    for e in files:
        cited = sorted({c for w, p in [(e["workspace"], e["path"])] +
                        [(h["workspace"], h["path"]) for h in e["also_held_by"]]
                        for c in cards.get(f"{w}\t{p}", [])})
        e["cited_by"] = cited
    retired = [w for w in listing["workspaces"] if w.get("retired_at")]
    doc = {
        "schema": "CASCADE-CONSOLIDATION-WORKSPACES-1",
        "listing": {"total": listing["total"], "live": listing["live"], "retired": len(retired),
                    "read_at": listing.get("read_at")},
        "method": ("every live workspace walked with file_list outside the groups population.json excludes; every "
                   ".lean file read with file_read and compared by Git blob id with every blob of the clone"),
        "counts": {
            "examined": sum(1 for r in per_ws.values() if r["state"] == "examined"),
            "not_walked": sum(1 for r in per_ws.values() if r["state"] == "not_walked"),
            "unreadable": sum(1 for r in per_ws.values() if r["state"] == "unreadable"),
            "not_reached": listing["live"] - len(per_ws),
            "lean_files_read": sum(r["lean"] - r["unreadable"] for r in per_ws.values()),
            "lean_files_unreadable": sum(r["unreadable"] for r in per_ws.values()),
            "workspaces_with_lean_outside_population": len({h[0] for c in contents.values() for h in c["holders"]}),
            "workspaces_with_added_lean": len({w for e in files if e["successor"]
                                               for w in [e["workspace"]] + [h["workspace"] for h in e["also_held_by"]]}),
            "distinct_files_outside_population": len(files),
            "added_to_tree": sum(1 for e in files if e["successor"]),
            "not_copied": sum(1 for e in files if not e["successor"]),
        },
        "files": sorted(files, key=lambda e: (e["workspace"], e["path"], e["sha256"])),
        "workspaces": per_ws,
        "not_reached": sorted(w["ws"] for w in listing["workspaces"] if not w.get("retired_at") and w["ws"] not in per_ws),
        "retired": {"count": len(retired),
                    "note": "the server lists a retired workspace's metadata only; its files cannot be listed or read "
                            "through the Lab (kept on the server under .retired)",
                    "by_kind": _count(w.get("kind") or "research" for w in retired),
                    "by_commission": _count(w.get("commission") or "-" for w in retired),
                    "research_without_branch_in_git": sum(
                        1 for w in retired if (w.get("kind") or "research") == "research"
                        and not engineering(w) and w.get("branch") not in pop.get("refs", {})),
                    "preserved_in_git": sorted(w["ws"] for w in retired if any(
                        p.startswith(f"COMMISSIONS/CE-02/preserved/{w['ws']}/") for p in pop["files"])),
                    "workspaces": [{"ws": w["ws"], "kind": w.get("kind") or "research",
                                    "commission": w.get("commission"), "retired_at": w.get("retired_at"),
                                    "last_used_at": w.get("last_used_at"), "purpose": w.get("purpose"),
                                    "engineering": bool(engineering(w)),
                                    "branch_in_git": w.get("branch") in pop.get("refs", {})}
                                   for w in sorted(retired, key=lambda w: w["ws"])],
                    "published_branch_in_git": sum(1 for w in retired if w.get("branch") in pop.get("refs", {}))},
        "live_published_branch_in_git": sum(1 for w in listing["workspaces"]
                                            if not w.get("retired_at") and w.get("branch") in pop.get("refs", {})),
    }
    for k in ("results",):
        if k in previous:
            doc[k] = previous[k]
    if write:
        write_json(out_path, doc)
    return doc


def _count(items):
    out = {}
    for i in items:
        out[i] = out.get(i, 0) + 1
    return dict(sorted(out.items()))


# ------------------------------------------------------------------------------------------------ alternates

def short_ref(refs):
    """The ref an alternate is named after: a branch before a tag, the shortest name first."""
    names = sorted(refs, key=lambda r: (r.startswith("refs/tags/") or r.startswith("tag:"), len(r), r))
    return names[0].replace("refs/tags/", "tag:")


def ref_tree(ref):
    name = "refs/tags/" + ref[4:] if ref.startswith("tag:") else \
        ref if ref.startswith("refs/") else "refs/remotes/origin/" + ref
    out = git("ls-tree", "-r", name)
    files = {}
    for line in out.splitlines():
        m, path = line.split("\t", 1)
        if path.endswith(".lean"):
            files[path] = m.split()[2]
    return files


def alternates(root=ROOT, pop_path=POPULATION, out_path=ALTERNATES_JSON, write=True, ws_path=None):
    """Classify every alternate version against the chosen one; add each divergent alternate beside the chosen file.
    Workspace versions of a tree path, which `include` compared and placed, are listed with them."""
    pop = read_json(pop_path)
    origin_of = {T.moved(p): p for p in pop["files"]}
    previous = read_json(out_path) if pathlib.Path(out_path).is_file() else {"paths": {}}
    rows, added = {}, {}          # added: (path, blob) -> successor path
    for path in sorted(pop["files"]):
        f = pop["files"][path]
        if not f["alternates"]:
            continue
        chosen = blob_text(f["blob"])
        alts = []
        for a in f["alternates"]:
            rel = compare(chosen, blob_text(a["blob"]))
            ref = short_ref(a["refs"])
            row = {"blob": a["blob"], "refs": a["refs"], "ref": ref, "written": a["written"], **rel, "successor": None}
            if rel["class"] == "divergent":
                dest = beside(T.moved(path), "alt", ref)
                if dest in added.values():
                    dest = beside(dest, "v", a["blob"][:8])
                row["successor"] = dest
                added[(path, a["blob"])] = dest
            alts.append(row)
        rows[path] = {"chosen": {"blob": f["blob"], "ref": f["ref"], "written": f["written"],
                                 "successor": T.moved(path)}, "alternates": alts}
    tree_files = set(T.files(root))
    for path, r in rows.items():
        for a in r["alternates"]:
            if not a["successor"]:
                continue
            at_ref = ref_tree(a["ref"])

            def target_of(dep, at_ref=at_ref):
                if (dep, at_ref[dep]) in added:
                    return added[(dep, at_ref[dep])]
                return T.moved(dep) if T.moved(dep) in tree_files and dep in pop["files"] else None
            text, loose = rewrite_imports(blob_text(a["blob"]), path, set(at_ref), target_of)
            a["unresolved_imports"] = loose
            a["imports_other_version"] = sorted(
                dep for _, _, name in T.import_spans(blob_text(a["blob"]))
                for dep in [T.resolve(path, name, set(at_ref))]
                if dep and dep in pop["files"] and at_ref[dep] != pop["files"][dep]["blob"] and (dep, at_ref[dep]) not in added)
            a["successor_sha256"] = sha256(text.encode("utf-8"))
            if write:
                dest = root / a["successor"]
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text(text, encoding="utf-8")
    # workspace versions of a path the tree already holds (placed and compared by `include`)
    ws_versions = {}
    if pathlib.Path(ws_path or WORKSPACES_JSON).is_file():
        for e in read_json(ws_path or WORKSPACES_JSON)["files"]:
            t = e.get("against_tree")
            if t:
                ws_versions.setdefault(origin_of.get(t["tree_path"], t["tree_path"]), []).append(
                    {"workspace": e["workspace"], "path": e["path"], "sha256": e["sha256"],
                     "last_used_at": e.get("last_used_at"), "successor": e.get("successor"),
                     **{k: v for k, v in t.items() if k != "tree_path"}})
    counts = _count(a["class"] for r in rows.values() for a in r["alternates"])
    doc = {"schema": "CASCADE-CONSOLIDATION-ALTERNATES-1",
           "method": ("declarations compared by name and comment-free, whitespace-collapsed text (sources.py "
                      "`compare`): identical (same text), identical_declarations (same declarations, other text "
                      "differs: imports, options), earlier (every declaration of the alternate is in the chosen file "
                      "with the same statement), divergent (the alternate holds a declaration or a statement the "
                      "chosen file lacks; shape `superset` when the chosen file holds nothing the alternate lacks)"),
           "counts": {"paths": len(rows), "alternates": sum(len(r["alternates"]) for r in rows.values()), **counts,
                      "added_to_tree": len(added),
                      "workspace_versions": _count(v["class"] for vs in ws_versions.values() for v in vs)},
           "paths": rows,
           "workspace_versions": dict(sorted(ws_versions.items()))}
    if "results" in previous:
        doc["results"] = previous["results"]
    if write:
        write_json(out_path, doc)
    return doc


# ------------------------------------------------------------------------------------------------ build results

def results(status_path=None):
    """Fold the current workspace build's result for added files into the two JSON files."""
    status_path = pathlib.Path(status_path or T.OUT / "STATUS.json")
    receipt, rows = T.checked_build(out=status_path.parent)

    def one(rel):
        r = rows.get(rel)
        if not r:
            return {"state": "not built"}
        out = {"state": r.get("state") or ("ok" if r["ok"] else "failed")}
        if out["state"] == "failed":
            e = (r.get("errors") or [{}])[0]
            out["first_error"] = squash(str(e.get("data", "")))[:400]
            out["error_line"] = (e.get("pos") or {}).get("line")
            out["errors"] = r.get("error_count")
        if out["state"] == "blocked":
            out["blocked_by"] = r.get("blocked_by")
        if r.get("sorry"):
            out["sorry"] = r["sorry"]
        return out
    summary = {}
    if WORKSPACES_JSON.is_file():
        doc = read_json(WORKSPACES_JSON)
        for e in doc["files"]:
            if e.get("successor"):
                e["build"] = one(e["successor"])
        doc["counts"]["build"] = _count(e["build"]["state"] for e in doc["files"] if e.get("successor"))
        doc["build_evidence"] = receipt
        write_json(WORKSPACES_JSON, doc)
        summary["workspaces"] = doc["counts"]["build"]
    if ALTERNATES_JSON.is_file():
        doc = read_json(ALTERNATES_JSON)
        for r in doc["paths"].values():
            for a in r["alternates"]:
                if a.get("successor"):
                    a["build"] = one(a["successor"])
        doc["counts"]["build"] = _count(a["build"]["state"] for r in doc["paths"].values() for a in r["alternates"]
                                        if a.get("successor"))
        doc["build_evidence"] = receipt
        write_json(ALTERNATES_JSON, doc)
        summary["alternates"] = doc["counts"]["build"]
    return summary


def citation_inputs(objects_path, status_path, out_path=None):
    """What the snapshot's cards cite and the server's experimental index could not compile, as coverage.py reads
    it: `objects.json` of CE-35's object stage (one status per citation) and a `status` reply. Written to
    coverage.inputs.json; `results` adds the local build's verdicts."""
    out_path = pathlib.Path(out_path or COVERAGE_INPUTS)
    obj = read_json(objects_path)
    cites = obj["citations"]
    by_status = _count(c["status"] for c in cites)
    ws, cards = {}, {}
    for c in cites:
        if c["status"] == "workspace_only":
            key = f"{c.get('workspace') or '?'}\t{c.get('path') or '?'}"
            ws.setdefault(key, {"workspace": c.get("workspace"), "path": c.get("path"), "citations": 0,
                                "cards": set(), "declarations": set()})
            ws[key]["citations"] += 1
            ws[key]["cards"].add(c["card"]); ws[key]["declarations"].add(c["decl"])
            cards.setdefault(key, set()).add(c["card"])
    archives = {}
    for c in cites:
        if c["status"] == "archive":
            a = archives.setdefault(c.get("source") or c.get("build"), {"citations": 0, "cards": set(), "declarations": set()})
            a["citations"] += 1; a["cards"].add(c["card"]); a["declarations"].add(c["decl"])
    missing = [{k: c.get(k) for k in ("card", "decl", "status", "commit", "path", "build") if c.get(k)}
               for c in cites if c["status"] in ("exp_commit_missing", "exp_unresolved_path",
                                                 "exp_decl_not_found_in_file", "pinless_not_in_history",
                                                 "other_release_unread", "not_found_anywhere")]
    by_name = [{k: c.get(k) for k in ("card", "decl", "status") if c.get(k)} for c in cites
               if c["status"].startswith("pinless_candidates") or c["status"] == "vendored_only"]
    status = read_json(status_path)
    exp = (status.get("result") or status)["structural_index"]["experimental"]
    doc = read_json(out_path) if out_path.is_file() else {}
    doc.update({
        "schema": "CASCADE-CONSOLIDATION-COVERAGE-INPUTS-1",
        "snapshot": obj.get("snapshot"),
        "input_digests": {"objects": T.file_sha(objects_path), "status": T.file_sha(status_path)},
        "citations": {"total": len(cites), "by_status": by_status},
        "workspace_citations": [{**v, "cards": sorted(v["cards"]), "declarations": len(v["declarations"])}
                                for _, v in sorted(ws.items())],
        "archive_citations": [{"archive": k, "citations": v["citations"], "cards": sorted(v["cards"]),
                               "declarations": sorted(v["declarations"])} for k, v in sorted(archives.items())],
        "missing_evidence": sorted(missing, key=lambda m: (m["status"], m["card"], m["decl"])),
        "by_name_only": sorted(by_name, key=lambda m: (m["status"], m["card"], m["decl"])),
        "experimental_index": {k: exp.get(k) for k in ("build", "units", "units_indexed", "units_not_compiled",
                                                       "units_to_retry", "pass_finished")} |
                              {"failures_listed": len(exp.get("failures") or []),
                               "failures": [{"source": f["source"], "path": f["path"], "state": f["state"],
                                             "error": squash(str(f.get("error") or ""))[:300]}
                                            for f in exp.get("failures") or []]},
    })
    write_json(out_path, doc)
    return {k: sorted(v) for k, v in cards.items()}


def experimental_results(root=ROOT, status_path=None, pop_path=POPULATION, out_path=None):
    """Each unit the server's experimental index could not compile: the tree's file for that path, whether it is
    the version the index tried, and what the local build made of it. Also the whole tree's build counts."""
    out_path = pathlib.Path(out_path or COVERAGE_INPUTS)
    doc = read_json(out_path)
    receipt, rows = T.checked_build(root=root, out=pathlib.Path(status_path or T.OUT / "STATUS.json").parent)
    pop = read_json(pop_path)
    tree_files = set(T.files(root))
    for f in doc["experimental_index"]["failures"]:
        target = T.moved(f["path"])
        f["excluded_group"] = assemble.excluded(f["path"])
        f["tree_path"] = target if target in tree_files else None
        f["refused_by_path"] = "COMMISSIONS/, RECOVERIES/, Res" in f["error"]
        if f["tree_path"]:
            commit = f["source"].split(":", 1)[-1]
            p = subprocess.run(["git", "-C", str(REPO), "rev-parse", "-q", "--verify", f"{commit}:{f['path']}"],
                               capture_output=True, text=True)
            blob = p.stdout.strip() or None
            chosen = (pop["files"].get(f["path"]) or {}).get("blob")
            f["same_version_as_tree"] = None if not blob else blob == chosen
            r = rows.get(target)
            f["local_build"] = (r.get("state") or ("ok" if r["ok"] else "failed")) if r else "not built"
            if r and f["local_build"] == "failed":
                f["local_first_error"] = squash(str((r.get("errors") or [{}])[0].get("data", "")))[:300]
    # do the files this stage added hold a declaration that a card cites and nothing else resolved?
    index, base = {}, set()
    mine = set(added_files())
    for rel in sorted(tree_files):
        for d in declarations((root / rel).read_text(encoding="utf-8")):
            if rel in mine:
                index.setdefault(d["name"], []).append(rel)
            else:
                base.add(d["name"])

    def found(decl):
        """Added files that hold `decl` when no file of the Git population's tree does."""
        if decl in base or any(n.endswith("." + decl) or decl.endswith("." + n) for n in base):
            return []
        hits = set(index.get(decl, []))
        for name, rels in index.items():
            if name.endswith("." + decl) or decl.endswith("." + name):
                hits.update(rels)
        return sorted(hits)
    for m in doc.get("missing_evidence", []) + doc.get("by_name_only", []):
        m.pop("in_added_files", None)
        hits = found(m["decl"])
        if hits:
            m["in_added_files"] = hits
    for a in doc.get("archive_citations", []):
        a["in_added_files"] = {d: found(d) for d in a["declarations"] if found(d)}
    doc["tree_build"] = {"modules": len(tree_files),
                         **_count((rows[r].get("state") or ("ok" if rows[r]["ok"] else "failed")) if r in rows
                                  else "not built" for r in tree_files)}
    doc["build_evidence"] = receipt
    write_json(out_path, doc)
    return doc["tree_build"]


def added_files():
    out = []
    if WORKSPACES_JSON.is_file():
        out += [e["successor"] for e in read_json(WORKSPACES_JSON)["files"] if e.get("successor")]
    if ALTERNATES_JSON.is_file():
        out += [a["successor"] for r in read_json(ALTERNATES_JSON)["paths"].values() for a in r["alternates"]
                if a.get("successor")]
    return sorted(out)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--sweep-dir", type=pathlib.Path, default=SWEEP, help="private acquisition or replay directory")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("workspaces")
    sp = sub.add_parser("sweep")
    sp.add_argument("--only", nargs="*", default=[])
    sp.add_argument("--workers", type=int, default=4)
    sp.add_argument("--commission")
    sp.add_argument("--participant-id")
    ip = sub.add_parser("include")
    ip.add_argument("--cards", help="JSON: {'<workspace>\\t<path>': [card ids]}")
    sub.add_parser("alternates")
    sub.add_parser("results")
    cp = sub.add_parser("citations")
    cp.add_argument("--objects", required=True, help="objects.json of CE-35's object stage for a snapshot")
    cp.add_argument("--status", required=True, help="a saved `status` reply")
    cp.add_argument("--cards-out", help="write {'<workspace>\\t<path>': [cards]} here, for `include --cards`")
    sub.add_parser("added")
    a = ap.parse_args(argv)
    if a.cmd == "workspaces":
        a.sweep_dir.mkdir(parents=True, exist_ok=True)
        target = a.sweep_dir / "workspaces.json"
        if target.is_file():
            raise SystemExit("workspace listing is already saved; choose a new --sweep-dir for a fresh reading")
        doc = list_workspaces(Lab())
        doc["read_at"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        write_json(target, doc)
        print(json.dumps({"total": doc["total"], "live": doc["live"]}))
    elif a.cmd == "sweep":
        lab = Lab(concurrent=a.workers, commission=a.commission, participant_id=a.participant_id)
        pop = read_json(POPULATION)
        listing = read_json(a.sweep_dir / "workspaces.json")
        pin = a.sweep_dir / "inputs.json"
        inputs = {"population": T.file_sha(POPULATION), "listing": T.digest_obj(listing)}
        if pin.is_file() and read_json(pin) != inputs:
            raise SystemExit("saved sweep inputs differ; replay their saved inputs or choose a new --sweep-dir")
        known = known_blobs(pop)
        write_json(pin, inputs)
        n = sweep(lab, listing, known, out=a.sweep_dir, only=a.only, workers=a.workers)
        print(json.dumps({"swept": n, "calls": lab.calls}))
    elif a.cmd == "include":
        pin = a.sweep_dir / "inputs.json"
        if pin.is_file():
            inputs = read_json(pin)
            if (inputs["population"] != T.file_sha(POPULATION)
                    or inputs["listing"] != T.digest_obj(read_json(a.sweep_dir / "workspaces.json"))):
                raise SystemExit("the saved sweep belongs to a different Git population or workspace listing")
        doc = include(sweep_dir=a.sweep_dir, cards=read_json(a.cards) if a.cards else None)
        print(json.dumps(doc["counts"]))
    elif a.cmd == "alternates":
        print(json.dumps(alternates()["counts"]))
    elif a.cmd == "results":
        print(json.dumps({**results(), "tree": experimental_results() if COVERAGE_INPUTS.is_file() else None}))
    elif a.cmd == "citations":
        cards = citation_inputs(a.objects, a.status)
        if a.cards_out:
            write_json(a.cards_out, cards)
        print(json.dumps({"workspace_files_cited": len(cards)}))
    else:
        print("\n".join(added_files()))


if __name__ == "__main__":
    sys.exit(main())
