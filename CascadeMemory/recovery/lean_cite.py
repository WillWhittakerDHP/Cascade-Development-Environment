"""Resolution of the Lean a card cites against the Lean population (CE-35), after CE-25 Stage I's `inventory.py`.

A citation is what the record says: a declaration name and, when the card gives them, a source (`exp:<commit>`,
`ws:<workspace>`, `lab/<workspace branch>`, `archive:<digest>`), a build, a path and a workspace. Each (card, citation) gets exactly one
status. The statuses are Stage I's, plus three it did not need:

  resolved      adopted                      the name is in the adopted release and the citation pins no commit
                exp_ok                       found under its full name in the cited file at the cited commit
                exp_ok_suffix                found there under a name that differs only in leading namespaces
                workspace_published          found on the workspace's published branch (`lab/<workspace>`) tip
  candidates    pinless_candidates_1|2|3+    no commit given; that many distinct files in history hold the name
                vendored_only                no commit given; only a vendored copy of a foundation holds the name
  missing       exp_commit_missing           the cited commit is not in this repository
                exp_unresolved_path          the commit is here; no file at it holds the declaration
                exp_decl_not_found_in_file   the cited file is there; the declaration is not in it
                pinless_not_in_history       a research path is cited without a commit and nothing in history holds it
                other_release_unread         cited against a release this session does not hold; not in the held one
                not_found_anywhere           no pin, and neither the release nor history holds the name
  elsewhere     workspace_only               cited from a workspace whose branch was never published
                archive                      cited from an archived original (`archive:<digest>`)

Nothing is dropped: a missing citation is evidence that is missing, and is reported as such.
"""
import re

RESOLVED = ("adopted", "exp_ok", "exp_ok_suffix", "workspace_published")
CANDIDATES = ("pinless_candidates_1", "pinless_candidates_2", "pinless_candidates_3+", "vendored_only")
MISSING = ("exp_commit_missing", "exp_unresolved_path", "exp_decl_not_found_in_file", "pinless_not_in_history",
           "other_release_unread", "not_found_anywhere")
ELSEWHERE = ("workspace_only", "archive")
STATUSES = RESOLVED + CANDIDATES + MISSING + ELSEWHERE
HEX = re.compile(r"(?:exp:)?([0-9a-f]{7,40})(?![0-9A-Za-z.+_-])")
RELEASE = re.compile(r"(\d+\.\d+\.\d+)")


def citation_fields(c):
    """The parts of a citation this stage reads, whatever the record calls them."""
    decl = c.get("decl") or c.get("name") or ""
    source = c.get("source") or ""
    build = c.get("build") or c.get("expected_build") or ""
    if not source and build.startswith("archive:"):
        source = build
    workspace = c.get("workspace") or (source[3:] if source.startswith("ws:") else
                                       source[4:] if source.startswith("lab/") else "")
    return decl.strip(), source.strip(), build.strip(), (c.get("path") or "").strip(), workspace.strip()


def _match(decls, decl):
    """Index of the declaration in a parsed file: exact name, else a name differing in leading namespaces."""
    for i, d in enumerate(decls):
        if d["name"] == decl:
            return i, "exact"
    short = decl.rsplit(".", 1)[-1]
    for i, d in enumerate(decls):
        n = d["name"]
        if n and n.rsplit(".", 1)[-1] == short and (decl.endswith("." + n) or n.endswith("." + decl) or
                                                    n.endswith("." + decl.split(".", 1)[-1])):
            return i, "suffix"
    return None, None


def _in_tree(pop, tree, decl):
    """Files of a tree holding the declaration: [(path, blob, index, how)], exact names first, vendored last."""
    hits = []
    for path in sorted(tree):
        f = pop.blobs.get(tree[path])
        if not f:
            continue
        i, how = _match(f["decls"], decl)
        if i is not None:
            hits.append((how != "exact", "LEAN/" in path, path, tree[path], i, how))
    return [(p, b, i, how) for _, _, p, b, i, how in sorted(hits)]


def resolve(pop, card, c, lab_refs):
    """One citation → a row. `lab_refs`: {workspace name: commit} of the published `lab/*` branches."""
    row = _resolve(pop, card, c, lab_refs)
    if "cands" in row:
        row["cands_total"] = len(row["cands"])
        row["cands"] = row["cands"][:6]
    return row


def _resolve(pop, card, c, lab_refs):
    decl, source, build, path, workspace = citation_fields(c)
    row = {"card": card, "decl": decl, "source": source or None, "build": build or None, "path": path or None}
    if workspace:
        row["workspace"] = workspace
    if not decl:
        row["status"] = "not_found_anywhere"
        row["why"] = "the citation names no declaration"
        return row
    commit = None
    if source.startswith("exp:"):
        commit = source[4:]
    elif not source and not workspace and HEX.match(build):
        commit = HEX.match(build).group(1)
        row["pin_from"] = "build"
    if commit is not None:
        full = pop.git.commit(commit)
        if not full:
            row["status"] = "exp_commit_missing"
            return _candidates(pop, row, decl)
        row["commit"] = full
        return _at_commit(pop, row, decl, path, full, ("exp_ok", "exp_ok_suffix"))
    if workspace:
        tip = lab_refs.get(workspace)
        if tip:
            row["commit"] = tip
            r = _at_commit(pop, row, decl, path, tip, ("workspace_published", "workspace_published"))
            if r["status"] == "workspace_published":
                r["pin_note"] = "branch tip, not the build the card cites"
                return r
            for k in ("blob", "index", "path_inferred", "found_elsewhere", "commit"):
                r.pop(k, None)
        row["status"] = "workspace_only"
        return _candidates(pop, row, decl)
    if source.startswith("archive:"):
        row["status"] = "archive"
        return _candidates(pop, row, decl)
    if decl in pop.adopted:
        row["status"] = "adopted"
        return row
    _candidates(pop, row, decl, path)
    files = {(pop.blobs[b]["path"]) for b, _ in row.get("cands", [])}
    research = [x for x in row.get("cands", []) if "vendored" not in pop.blobs[x[0]]["tiers"]]
    if research:
        n = len({pop.blobs[b]["path"] for b, _ in research})
        row["cands"] = research
        row["status"] = "pinless_candidates_" + ("3+" if n >= 3 else str(n))
    elif files:
        row["status"] = "vendored_only"
    elif path and "LEAN/" not in path:
        row["status"] = "pinless_not_in_history"
    else:
        cited = RELEASE.match(build)
        held = RELEASE.match(pop.foundation_tag or "")
        if cited and (not held or cited.group(1) != held.group(1)):
            row["status"] = "other_release_unread"
            row["why"] = f"cited against {cited.group(1)}; this session holds {held.group(1) if held else 'no release'}"
        else:
            row["status"] = "not_found_anywhere"
    return row


def _at_commit(pop, row, decl, path, commit, ok):
    tree = pop.git.tree(commit)
    blob = None
    if path:
        blob = tree.get(path)
        if blob is None:
            suffix = sorted(p for p in tree if p.endswith("/" + path))
            if len(suffix) == 1:
                blob, row["path"], row["path_inferred"] = tree[suffix[0]], suffix[0], "path suffix"
    if blob is not None and blob in pop.blobs:
        i, how = _match(pop.blobs[blob]["decls"], decl)
        if i is not None:
            row.update(blob=blob, index=i, status=ok[0] if how == "exact" else ok[1])
            return row
        hits = _in_tree(pop, tree, decl)
        row["status"] = "exp_decl_not_found_in_file"
        if hits:
            row["found_elsewhere"] = hits[0][0]
        return row
    hits = _in_tree(pop, tree, decl)
    if not hits:
        row["status"] = "exp_unresolved_path"
        if path:
            row["why"] = "no such file at the commit"
        return _candidates(pop, row, decl)
    p, b, i, how = hits[0]
    row.update(blob=b, index=i, status=ok[0] if how == "exact" else ok[1])
    if path and p != path:
        row["cited_path"] = path
    row["path"] = p
    row["path_inferred"] = how + ("" if len(hits) == 1 else f" (first of {len(hits)} files)")
    return row


def _candidates(pop, row, decl, path=None):
    """Where history holds the name when the pin does not lead to it: (blob, index), newest first."""
    where = list(pop.by_name.get(decl, ()))
    if not where:
        short = decl.rsplit(".", 1)[-1]
        tail = decl.split(".", 1)[-1]
        where = [w for n, ws in pop.by_name.items()
                 if n.rsplit(".", 1)[-1] == short and (n.endswith("." + decl) or decl.endswith("." + n) or
                                                       n.endswith("." + tail)) for w in ws]
    if path:
        same = [w for w in where if pop.blobs[w[0]]["path"] == path or pop.blobs[w[0]]["path"].endswith("/" + path)]
        where = same or where
    where.sort(key=lambda w: (-pop.blobs[w[0]]["when"], pop.blobs[w[0]]["path"], w[0]))
    if where:
        row["cands"] = where
    return row
