"""The Lean population of the recovery map (CE-35): every `.lean` blob in the repository's history, the adopted
release tree, and the resolution of identifiers between them.

Three sources, none of them the network:
  * the repository's Git objects: every `.lean` blob reachable from HEAD, the remote-tracking refs and the tags;
  * the adopted foundation tree (`NATIVE/LEAN` of the release this session was provisioned with);
  * nothing else. A citation whose pin is not in these is reported by `objects.py` as unresolved, never guessed.

Identifiers are resolved textually: through the declaration's namespaces and `open`s, the file, the files it
imports at the commit that introduced it, and the adopted release. Each declaration then gets two hashes:

  same_hash    its statement with every resolved reference replaced by *which declaration it is*
               (adopted name, or research name + that definition's content hash). Equal `same_hash` means the
               same words about the same definitions.
  closed_hash  the same with every referenced definition replaced by its *content* alone, recursively. Equal
               `closed_hash` with different `same_hash` means the same words about textual copies of definitions.

Neither is an elaborated type. `objects.py` classes findings accordingly.
"""
import hashlib
import os
import pathlib
import re
import subprocess

import lean_read as LR

ZERO = "0" * 40
# Tiers of a file in history, in reporting precedence. `corpus`: the maintained research corpus. `experimental`:
# commission Lean. `sources`: the Book III preparation sources kept as history. `bridge`, `inherited`: the maintained
# memory's checks and unchanged copies. `tooling`: fixtures and tests of the engineering code. `vendored`: a copy of
# a foundation tree. The last two are indexed (a citation may point there) and left out of every comparison.
TIERS = ("corpus", "experimental", "sources", "bridge", "inherited", "tooling", "vendored")
OUTSIDE = ("tooling", "vendored")
EXTERNAL_ROOTS = ("Mathlib", "Std", "Lean", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
                  "LeanSearchClient", "ImportGraph", "Cli")


def sha(text, n=16):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:n]


def tier_of_path(path):
    """Where a file stands, by its path alone (the rule is the whole of it; nothing is inferred from content)."""
    if path.startswith("CascadeMemory/Corpus/") or path.startswith("Research/Memory/Corpus/"):
        return "corpus"
    if path.startswith("CascadeMemory/Inherited/") or path.startswith("Research/Memory/Inherited/"):
        return "inherited"
    if path.startswith("CascadeMemory/bridges/") or path.startswith("Research/Memory/bridges/"):
        return "bridge"
    if path.startswith("CASCADE/") or "NATIVE/LEAN/" in path:
        return "vendored"
    if path.split("/")[0] in ("CascadeLab", "CascadeServer", "CascadeRuntime", "ci", "scripts"):
        return "tooling"
    if path.startswith("sources/"):
        return "sources"
    return "experimental"


class Git:
    """Read-only access to one repository's objects."""

    def __init__(self, repo):
        self.repo = str(repo)
        self._trees, self._commits = {}, {}

    def run(self, *args, check=True):
        r = subprocess.run(["git", "-C", self.repo, *args], capture_output=True)
        if check and r.returncode:
            raise RuntimeError(f"git {' '.join(args)}: {r.stderr.decode('utf-8', 'replace').strip()}")
        return r.stdout.decode("utf-8", "replace")

    def head(self):
        return self.run("rev-parse", "HEAD").strip()

    def refs(self):
        """Remote-tracking refs and tags, with the commit each names. Local branches are left out on purpose:
        they move with every commit of the session that runs the stage; HEAD is indexed by itself."""
        out = []
        fmt = "%(refname)%09%(objectname)%09%(*objectname)%09%(objecttype)"
        for line in self.run("for-each-ref", "--format=" + fmt, "refs/remotes", "refs/tags").splitlines():
            name, obj, peeled, typ = (line.split("\t") + ["", "", ""])[:4]
            commit = peeled or obj
            if name.endswith("/HEAD") or (typ not in ("commit", "tag")):
                continue
            out.append((name, commit))
        return sorted(out)

    def lean_history(self, revs):
        """{blob: {path: (commit time, commit)}}: where each `.lean` blob first appears, per path."""
        sites, commit, when = {}, None, 0
        out = self.run("log", "--raw", "--no-abbrev", "--no-renames", "--root", "--diff-merges=first-parent",
                       "--format=C %H %ct", *revs, "--", "*.lean")
        for line in out.splitlines():
            if line.startswith("C "):
                _, commit, when = line.split()
                when = int(when)
            elif line.startswith(":"):
                meta, path = line.split("\t", 1)
                new = meta.split()[3]
                if new == ZERO or not path.endswith(".lean"):
                    continue
                cur = sites.setdefault(new, {}).get(path)
                if cur is None or (when, commit) < cur:
                    sites[new][path] = (when, commit)
        return sites

    def tree(self, commit):
        """{path: blob} of the `.lean` files at a commit."""
        if commit not in self._trees:
            t = {}
            for line in self.run("ls-tree", "-r", commit, check=False).splitlines():
                if line.endswith(".lean"):
                    meta, path = line.split("\t", 1)
                    t[path] = meta.split()[2]
            self._trees[commit] = t
        return self._trees[commit]

    def commit(self, rev):
        """The full commit id for a full or abbreviated one, or None when the repository does not hold it."""
        if rev not in self._commits:
            ok = re.fullmatch(r"[0-9a-f]{7,40}", rev or "")
            out = self.run("rev-parse", "-q", "--verify", rev + "^{commit}", check=False).strip() if ok else ""
            self._commits[rev] = out or None
        return self._commits[rev]

    def blobs(self, shas):
        """{blob: bytes} through one `cat-file --batch`."""
        shas = list(shas)
        if not shas:
            return {}
        p = subprocess.Popen(["git", "-C", self.repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE)
        data, _ = p.communicate(("\n".join(shas) + "\n").encode())
        out, i = {}, 0
        for s in shas:
            j = data.index(b"\n", i)
            head = data[i:j].split()
            if len(head) < 3:
                i = j + 1
                continue
            size = int(head[2])
            out[s] = data[j + 1:j + 1 + size]
            i = j + 1 + size + 1
        return out


def read_foundation(root):
    """{relative path: parsed file} for the adopted tree's own Lean (no `.lake`, no tests or benches)."""
    root = pathlib.Path(root)
    lean = root / "NATIVE" / "LEAN"
    files = {}
    for dp, dn, fn in os.walk(lean):
        dn[:] = sorted(d for d in dn if d not in (".lake", "tests", "bench", "scripts", "clients", "controls", "META"))
        for f in sorted(fn):
            if f.endswith(".lean"):
                p = pathlib.Path(dp) / f
                rel = p.relative_to(root).as_posix()
                raw = p.read_bytes()
                files[rel] = dict(LR.extract(raw.decode("utf-8", "replace")), sha256=hashlib.sha256(raw).hexdigest())
    return files


def find_foundation():
    """(root, tag) of the foundation this session holds: $CASCADE_FOUNDATION, else the lab-work copy."""
    env = os.environ.get("CASCADE_FOUNDATION")
    if env:
        p = pathlib.Path(env)
        return (p, p.name) if (p / "NATIVE" / "LEAN").is_dir() else (None, None)
    base = pathlib.Path.home() / ".cascade" / "lab-work" / "foundations"
    for p in sorted(base.glob("*")) if base.is_dir() else []:
        if (p / "NATIVE" / "LEAN").is_dir():
            return p, p.name
    return None, None


class Population:
    """Blobs, adopted files, names, environments and hashes. Built once per run; everything derived is memoized."""

    def __init__(self, git, foundation_root=None, foundation_tag=None, pins=(), log=lambda *a: None):
        """`pins`: commits the records cite. Those the repository holds are indexed with the refs, so a cited
        commit that no branch reaches any more is still read."""
        self.git = git
        self.ref_list = git.refs()
        self.head = git.head()
        self.pins = sorted({c for c in (git.commit(p) for p in sorted(set(pins))) if c})
        revs = sorted({c for _, c in self.ref_list} | {self.head} | set(self.pins))
        self.sites = git.lean_history(revs)                  # blob -> {path: (when, commit)}
        self.blobs, self.unread = {}, {}
        for s, raw in sorted(git.blobs(sorted(self.sites)).items()):
            paths = self.sites[s]
            path = min(paths, key=lambda p: (paths[p], p))
            when, commit = paths[path]
            try:
                parsed = LR.extract(raw.decode("utf-8"))
            except (UnicodeDecodeError, ValueError, IndexError, RecursionError) as e:
                self.unread[s] = {"path": path, "commit": commit, "why": type(e).__name__}
                continue
            self.blobs[s] = dict(parsed, path=path, commit=commit, when=when,
                                 paths=sorted(paths), tiers=sorted({tier_of_path(p) for p in paths}))
        log(f"blobs read {len(self.blobs)}, unread {len(self.unread)}")
        self.foundation_tag = foundation_tag
        self.adopted_files = read_foundation(foundation_root) if foundation_root else {}
        self.adopted = {}                                     # full name -> (file, decl)
        for rel, f in sorted(self.adopted_files.items()):
            for d in f["decls"]:
                if d["name"]:
                    self.adopted.setdefault(d["name"], (rel, d))
        self.adopted_modules = {rel[len("NATIVE/LEAN/"):-5].replace("/", ".") for rel in self.adopted_files}
        self.by_name = {}                                     # research full name -> [(blob, index)]
        for s, f in self.blobs.items():
            for i, d in enumerate(f["decls"]):
                if d["name"]:
                    self.by_name.setdefault(d["name"], []).append((s, i))
        self.def_suffixes = set()                             # every dotted suffix of a research definition's name
        for name, where in self.by_name.items():
            if any(self.blobs[s]["decls"][i]["kind"] in LR.OBJ_KINDS for s, i in where):
                parts = name.split(".")
                self.def_suffixes.update(".".join(parts[j:]) for j in range(len(parts)))
        self._env, self._res, self._hash, self._busy, self._tips, self._suffix = {}, {}, {}, set(), None, {}

    def tips(self):
        """[(ref name, commit)]: HEAD first, then the indexed refs."""
        return [("HEAD", self.head)] + list(self.ref_list)

    def tip_blobs(self):
        """Every `.lean` blob standing in the tree of HEAD or of an indexed ref tip."""
        if self._tips is None:
            self._tips = set()
            for commit in sorted({c for _, c in self.tips()}):
                self._tips.update(self.git.tree(commit).values())
        return self._tips

    # ---- environments -------------------------------------------------------------------------------------
    def env(self, blob):
        """{full name: (blob, decl)} visible from a research blob: its own declarations and those of the research
        files it imports, transitively, as they were at the commit that introduced it."""
        if blob in self._env:
            return self._env[blob]
        names, seen, stack = {}, set(), [blob]
        tree = self.git.tree(self.blobs[blob]["commit"])
        missing = []
        while stack:
            b = stack.pop()
            if b in seen:
                continue
            seen.add(b)
            f = self.blobs.get(b)
            if f is None:
                continue
            for d in f["decls"]:
                if d["name"] and d["name"] not in names:
                    names[d["name"]] = (b, d)
            for m in f["imports"]:
                m = m.replace("«", "").replace("»", "")
                if m.split(".")[0] in EXTERNAL_ROOTS or m in self.adopted_modules:
                    continue
                rel = m.replace(".", "/") + ".lean"
                hits = sorted(p for p in tree if (p == rel or p.endswith("/" + rel)) and tier_of_path(p) not in OUTSIDE)
                if not hits:
                    if not any(p.endswith("/" + rel) for p in tree):
                        missing.append(m)
                    continue
                here = self.blobs[blob]["path"].split("/")
                # several files answer to one module name: take the one nearest the importing file
                hits.sort(key=lambda p: (-_common(p.split("/"), here), p))
                stack.append(tree[hits[0]])
        self._env[blob] = (names, sorted(set(missing)))
        return self._env[blob]

    # ---- resolution ---------------------------------------------------------------------------------------
    def resolve(self, tok, d, blob, body=False):
        """A token to a declaration: ("X", name, blob, decl) for research, ("A", name, file, decl) for adopted,
        or None. `blob` None means the declaration is adopted and sees only the release."""
        key = (blob, d["name"], d["ns"], tok, body)
        if key in self._res:
            return self._res[key]
        local = self.env(blob)[0] if blob else {}
        out = None
        own_ns = d["name"].rsplit(".", 1)[0] if "." in d["name"] else ""
        scopes = list(dict.fromkeys(_prefixes(own_ns) + _prefixes(d["ns"])))
        opens = list(d.get("opens") or [])
        opens += [p + "." + o for o in opens for p in _prefixes(d["ns"])]
        parts = tok.split(".")
        for cut in range(len(parts), 0, -1):                 # `Foo.field`: fall back to the definition `Foo`
            head = ".".join(parts[:cut])
            for c in [p + "." + head for p in scopes] + [o + "." + head for o in opens] + [head]:
                if "." not in c and body and not (len(c) > 3 or c[:1].isupper()):
                    continue
                if c in local:
                    b, x = local[c]
                    out = ("X", c, b, x)
                elif c in self.adopted:
                    f, x = self.adopted[c]
                    out = ("A", c, f, x)
                if out:
                    break
            if out:
                if cut < len(parts) and out[3]["kind"] not in LR.OBJ_KINDS:
                    out = None                               # `thm.mp`-style access to a theorem: not a reference
                break
        self._res[key] = out
        return out

    def loose(self, tok, d, blob, body=False):
        """Is an unresolved token one the reader may have failed to connect? Yes when a definition reachable from
        this file answers to it under a namespace the declaration does not open, or when an import of this file
        was not found and some research definition answers to it. Everything else unresolved (Mathlib and core
        names, field names, local variables) is compared as written."""
        if blob is None:
            return False
        if body and not (len(tok) > 3 or tok[:1].isupper()):
            return False
        if blob not in self._suffix:
            names, missing = self.env(blob)
            suffixes = set()
            for name, (b, x) in names.items():
                if x["kind"] in LR.OBJ_KINDS:
                    parts = name.split(".")
                    suffixes.update(".".join(parts[j:]) for j in range(1, len(parts)))
            self._suffix[blob] = (suffixes, bool(missing))
        suffixes, missing = self._suffix[blob]
        return tok in suffixes or (missing and tok in self.def_suffixes)

    def refs(self, d, blob):
        """(statement references, body-only references, loose tokens). References are resolved declarations other
        than the declaration itself; for `loose` see above (for a definition the body's tokens count too)."""
        bound = set(d["bound"])
        srefs, loose = {}, set()
        for t in d["stmt_toks"]:
            if t.split(".")[0] in bound:
                continue
            r = self.resolve(t, d, blob)
            if r and r[1] != d["name"]:
                srefs[r[1]] = r
            elif not r and self.loose(t, d, blob):
                loose.add(t)
        brefs = {}
        bound |= set(d["body_bound"])
        for t in d["body_toks"]:
            if t.split(".")[0] in bound:
                continue
            r = self.resolve(t, d, blob, body=True)
            if r and r[1] != d["name"] and r[1] not in srefs:
                brefs[r[1]] = r
            elif not r and d["kind"] != "theorem" and self.loose(t, d, blob, body=True):
                loose.add(t)
        return srefs, brefs, sorted(loose)

    # ---- hashes -------------------------------------------------------------------------------------------
    def hashes(self, d, blob):
        """{same, closed, concl_same, concl_closed}: see the module docstring. For a definition the body enters both
        hashes; for a theorem only the statement does."""
        key = (blob, d["name"], d["line"])
        if key in self._hash:
            return self._hash[key]
        if key in self._busy:
            return None                                      # a cycle: the caller writes the reference by name
        self._busy.add(key)
        is_def = d["kind"] != "theorem"
        bound = set(d["bound"]) | set(d["body_bound"])
        memo = {}

        def sub(lexeme, body):
            k = (lexeme, body)
            if k in memo:
                return memo[k]
            out = (lexeme, lexeme)
            if re.match(rf"[{LR.ID_START}]", lexeme) and lexeme not in LR.KEYWORDS and \
                    lexeme.split(".")[0] not in bound:
                r = self.resolve(lexeme, d, blob, body=body)
                if r and r[1] == d["name"]:
                    out = ("SELF", "SELF")
                elif r:
                    tail = lexeme[len(lexeme) - _tail_len(lexeme, r[1]):] if not r[1].endswith(lexeme) else ""
                    h = self.hashes(r[3], r[2] if r[0] == "X" else None)
                    if h is None:
                        out = ("REC:" + r[1], "REC:" + r[1].rsplit(".", 1)[-1])
                    elif r[0] == "A":
                        out = ("A:" + r[1], ("D:" if r[3]["kind"] != "theorem" else "T:") + h["closed"])
                    elif r[3]["kind"] != "theorem":
                        out = ("X:" + r[1] + "@" + h["closed"], "D:" + h["closed"])
                    else:
                        out = ("X:" + r[1] + "@" + h["closed"], "T:" + h["closed"])
                    out = (out[0] + tail, out[1] + tail)
            memo[k] = out
            return out

        def both(text, body=False):
            pairs = [sub(x, body) for x in text.split(" ")] if text else []
            return " ".join(p[0] for p in pairs), " ".join(p[1] for p in pairs)

        stmt_same, stmt_closed = both((d["context"] + " ⊢ " if d["context"] else "") + d["stmt_norm"])
        if is_def:
            body_same, body_closed = both(LR.norm(d["body_raw"]), body=True)
            kind = "def" if d["kind"] in ("def", "abbrev", "instance", "opaque") else d["kind"]
            h = {"same": sha(kind + "|" + stmt_same + " := " + body_same),
                 "closed": sha(kind + "|" + stmt_closed + " := " + body_closed)}
        else:
            h = {"same": sha("thm|" + stmt_same), "closed": sha("thm|" + stmt_closed)}
            parts = LR.split_conclusion(d["stmt_raw"])
            if parts:
                hyps, concl = parts
                cs, cc = both(LR.norm(concl))
                h.update(concl_same=sha(cs), concl_closed=sha(cc), concl_len=len(LR.norm(concl)),
                         concl_refs=sum(1 for x in cc.split(" ") if x[:2] in ("D:", "T:")),
                         hyps=sorted([both(LR.norm(_unbracket(x)))[1], " ".join(x.split())] for x in hyps))
        self._busy.discard(key)
        self._hash[key] = h
        return h


def _unbracket(hyp):
    """A hypothesis without its binder brackets: `{C : List P}` and `(C : List P)` are one assumption."""
    h = hyp.strip()
    return h[1:-1] if h[:1] in "({⦃" and h[-1:] in ")}⦄" else h


def _prefixes(ns):
    parts = ns.split(".") if ns else []
    return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]


def _common(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


def _tail_len(lexeme, name):
    """Length of the part of `lexeme` after the resolved head (`Foo.field` resolved to `Ns.Foo` → `.field`)."""
    parts = lexeme.split(".")
    for cut in range(len(parts), 0, -1):
        if name == ".".join(parts[:cut]) or name.endswith("." + ".".join(parts[:cut])):
            return len(lexeme) - len(".".join(parts[:cut]))
    return 0
