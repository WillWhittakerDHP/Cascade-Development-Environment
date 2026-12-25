"""The Atlas and the open lesson site through the gateway: no invitation needed, visitors, the page from the atlas
branch over the served corpus, previews, accepting a draft, an edit that survives a data refresh, and what any other
address answers. A real lessons service; a local Git repository stands in for GitHub.
    python3 CascadeServer/tests/atlas_test.py          (needs the gateway's requirements)
"""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="atlas-test-"))
HOST = "atlas.test"
os.environ.update(CASCADE_ROOT=str(T / "root"), CASCADE_GW_STATE=str(T / "gw"), CASCADE_LESSONS_HOSTNAME=HOST,
                  CASCADE_LESSONS_SOCKET=str(T / "lessons.sock"), CASCADE_RESEARCH_SOCKET=str(T / "no.sock"),
                  CASCADE_ATLAS_SOURCE_URL=(T / "origin.git").as_uri())
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""), flush=True)


def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, check=True, capture_output=True, text=True).stdout


# --- the services ------------------------------------------------------------------------------------------------
lessons = subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/lessons/cascade_lessons_service.py")],
                           env=dict(os.environ, CASCADE_LESSONS_STATE=str(T / "lessons")),
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(100):
    if (T / "lessons.sock").exists():
        break
    time.sleep(0.1)

# --- the page source: a local "GitHub" with an atlas branch -----------------------------------------------------------
# A stand-in for Atlas/app/index.html (which lives on the atlas branch, not here): what the tests look for.
STUB = "\n".join(["<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
                  "<title>Cascade map</title>", "", "", "", "<style>", ":root{", "--accent:#1f5fa8;", "", "", "",
                  "--in:#b4471f", "}", "</style>", "</head>", "<body>", "", "", "", "<h1>The map</h1>", "</body>",
                  "</html>", ""])
sh("git", "init", "-q", "--bare", "-b", "atlas", str(T / "origin.git"))
dev = T / "dev"; sh("git", "clone", "-q", str(T / "origin.git"), str(dev))
(dev / "Atlas/app").mkdir(parents=True); (dev / "Atlas/app/index.html").write_text(STUB)
(dev / "Other.md").write_text("not the atlas\n")
for k, v in (("user.name", "t"), ("user.email", "t@t")):
    sh("git", "config", k, v, cwd=dev)
sh("git", "checkout", "-q", "-b", "atlas", cwd=dev); sh("git", "add", "-A", cwd=dev)
sh("git", "commit", "-q", "-m", "page", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)

sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from starlette.testclient import TestClient  # noqa: E402
from cascade_gateway import app as A, atlas as AT, core as C  # noqa: E402

AT.REFETCH = 0          # look at the branch on every request in the test
client = TestClient(A.app, base_url=f"https://{HOST}")
OWNER = C.Principal("o", "owner", ["admin", "lean", "lessons"])
A.PRINCIPAL.set(OWNER)


def run(coro):
    import asyncio
    return asyncio.run(coro)


try:
    # --- the site is open (Owner, 9 Dec 2026) ------------------------------------------------------------------------
    r = client.get("/atlas/lean/")
    check(r.status_code == 200 and not client.cookies.get("cascade_reader"), "no invitation needed for the atlas")
    LESSON = {"lesson": "books-i-ii", "version": "v1"}
    r = client.get("/_lesson/state", params=LESSON)
    check(r.status_code == 200 and r.json()["answers"] == {}, "a visitor reads lesson state without an invitation", r.text)
    hdr = {"X-Lesson-Reader": "1"}
    r = client.post("/_lesson/answer", json=dict(LESSON, station="s1", answer="got"), headers=hdr)
    vtok = client.cookies.get("cascade_reader")
    check(r.status_code == 200 and vtok, "a visitor's first answer makes them an anonymous reader (cookie set)", r.text)
    r = client.get("/_lesson/state", params=LESSON)
    check(r.json()["answers"].get("s1", {}).get("answer") == "got", "the visitor sees their answer again", r.text)
    fb = run(A.LS.op_feedback(OWNER))
    check([a["invite"][:2] for a in fb["answers"]] == ["V-"] and fb["answers"][0]["reader"] == "visitor",
          "feedback names the visitor anonymously", fb["answers"])
    client.cookies.clear()
    inv = run(A.LS.op_invite(OWNER, "create", label="Will", code="willword"))
    w = client.get("/_lesson/word")
    check(w.status_code == 200 and "/_lesson/enter" in w.text, "any other path: the invitation-word page")
    r = client.post("/_lesson/enter", json={"token": "willword"})
    check(r.status_code == 200 and client.cookies.get("cascade_reader") == "willword", "an invitation word names its reader")
    client.post("/_lesson/answer", json=dict(LESSON, station="s2", answer="mostly"), headers=hdr)
    fb = run(A.LS.op_feedback(OWNER, reader="Will"))
    check(fb["total"] == 1 and fb["answers"][0]["invite"] == inv["id"], "a named reader's answers carry the name", fb)
    run(A.LS.op_invite(OWNER, "revoke", id=inv["id"]))
    r = client.post("/_lesson/answer", json=dict(LESSON, station="s3", answer="got"), headers=hdr)
    check(r.status_code == 200 and client.cookies.get("cascade_reader") != "willword",
          "a withdrawn invitation reads on as a visitor", r.text)
    lst = run(A.LS.op_invite(OWNER, "list"))
    check(all(x["id"].startswith("R-") for x in lst["invites"]) and lst["visitors"]["count"] == 2,
          "invite list keeps visitors apart, counted", lst)
    import cascade_gateway.lessons as LSM
    LSM._visitors.clear(); LSM.VISITORS = 1
    client.cookies.clear()
    client.post("/_lesson/answer", json=dict(LESSON, station="s4", answer="got"), headers=hdr)
    client.cookies.clear()
    r = client.post("/_lesson/answer", json=dict(LESSON, station="s4", answer="got"), headers=hdr)
    check(r.status_code == 429, "new anonymous readers are rate-limited per address", r.status_code)
    LSM.VISITORS = 20
    check(client.post("/_lesson/answer", json=dict(LESSON, station="s5", answer="got")).status_code == 400,
          "answers still need the same-site header")
    r = client.get("/atlas/lean/")
    check(r.status_code == 200 and 'id="atlas-config"' in r.text and "The map" in r.text, "the page, from the atlas branch")
    cfg = json.loads(r.text.split('<script id="atlas-config" type="application/json">')[1].split("</script>")[0])
    check(cfg["mode"] == "latest" and cfg["source"]["branch"] == "atlas" and len(cfg["source"]["commit"]) == 40,
          "config names the mode and the page's source commit", cfg)
    check(client.get("/atlas/lean/", headers={"host": "elsewhere.test"}).status_code == 404, "only on the lessons host")
    r = client.get("/atlas/", follow_redirects=False)
    check(r.status_code == 302 and r.headers["location"] == "/atlas/lean/", "/atlas/ leads to it")
    for x in ("e/" + "a" * 40 + "/", "data/latest", "data/" + "a" * 40 + ".json", "api/card?id=x", "api/editions", "digests", "nothing/here"):
        r = client.get("/atlas/" + x, follow_redirects=False)
        check(r.status_code == 410 and f"https://{HOST}/atlas/lean/" in r.text and len(r.text) < 400, f"/atlas/{x[:24]}: gone, with the present address", (r.status_code, r.text))
    check(client.get("/atlas/digests", headers={"host": "elsewhere.test"}).status_code == 404, "that too only on the lessons host")
    check(client.get("/atlas", follow_redirects=False).status_code == 308, "/atlas redirects to /atlas/")

    # --- a visual edit (Claude Code's path: push to the branch) survives the data refresh ---------------------------
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    p = dev / "Atlas/app/index.html"
    p.write_text(p.read_text().replace("--in:#b4471f", "--in:#d4380d"))
    sh("git", "commit", "-qam", "brighter incoming arrows", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    r = client.get("/atlas/lean/")
    check("--in:#d4380d" in r.text, "a pushed edit is served at the bookmark (no deploy)")
    # --- a draft workspace: preview, then accept (ChatGPT's path) ---------------------------------------------------
    ws = "atlas-draft"
    gd, wt = C.ws_gitdir(ws), C.WS_ROOT / ws / "repo"
    gd.parent.mkdir(parents=True, exist_ok=True); wt.parent.mkdir(parents=True, exist_ok=True)
    sh("git", "clone", "-q", "--separate-git-dir", str(gd), "-b", "atlas", str(T / "origin.git"), str(wt))
    sh("git", "checkout", "-q", "-b", f"lab/{ws}", cwd=wt)
    (C.STATE / "workspaces").mkdir(parents=True, exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "branch": f"lab/{ws}", "base": "atlas", "build_id": "x"})
    pg = wt / "Atlas/app/index.html"
    pg.write_text(pg.read_text().replace("<h1>The map</h1>", "<h1>The map · draft</h1>"))
    r = client.get(f"/atlas/preview/{ws}/")
    check(r.status_code == 200 and "The map · draft" in r.text and '"mode": "preview"' in r.text,
          "the preview serves the workspace's working copy")
    check("The map · draft" not in client.get("/atlas/lean/").text, "the bookmark is untouched until accepted")
    pushed = {}

    def fake_push(w_, branch):      # the server pushes with its deploy key over SSH; here, to the local origin
        out = subprocess.run(["git", f"--git-dir={C.ws_gitdir(w_)}", "push", str(T / "origin.git"),
                              f"HEAD:refs/heads/{branch}"], capture_output=True, text=True)
        pushed[branch] = out.returncode == 0
        return {"pushed": out.returncode == 0, "detail": out.stderr}
    C.push_branch = fake_push
    _git = C.git

    def git_allowing_local_origin(w_, *a, **k):     # workspaces refuse file:// remotes; the real origin is GitHub
        if a and a[0] == "fetch":
            out = subprocess.run(["git", f"--git-dir={C.ws_gitdir(w_)}", *a], capture_output=True, text=True)
            return out.stdout
        return _git(w_, *a, **k)
    C.git = git_allowing_local_origin
    (wt / "Other.md").write_text("changed outside Atlas\n")
    (wt / "Atlas/NOTES.md").write_text("a report written before accepting\n")
    # meanwhile Claude Code pushes another edit: the draft is replayed onto it
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    p.write_text(p.read_text().replace("<title>Cascade map</title>", "<title>Cascade atlas</title>"))
    sh("git", "commit", "-qam", "shorter title", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    res = AT.accept(OWNER, ws)
    check(res["accepted"] and res["replayed_onto_newer_branch"] and res["files"] == ["Atlas/app/index.html"],
          "accept: commits the page and fast-forwards the branch, replaying onto a newer tip", res)
    check((wt / "Atlas/NOTES.md").exists() and (wt / "Other.md").read_text() == "changed outside Atlas\n",
          "whatever else is in the workspace stays there, under Atlas/ too")
    r = client.get("/atlas/lean/").text
    check("The map · draft" in r and "<title>Cascade atlas</title>" in r and "--in:#d4380d" in r,
          "the bookmark now has the accepted edit and both earlier ones")
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    check("The map · draft" in p.read_text() and "Cascade-Atlas-Accepted-By: o" in sh("git", "log", "-1", cwd=dev),
          "Claude Code's checkout sees the same change, with ordinary history")
    check(AT.accept(OWNER, ws)["accepted"] is False, "accepting an unchanged draft does nothing")
    # a conflicting draft is refused whole
    pg.write_text(pg.read_text().replace("--accent:#1f5fa8", "--accent:#000001"))
    p.write_text(p.read_text().replace("--accent:#1f5fa8", "--accent:#000002"))
    sh("git", "commit", "-qam", "accent", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    try:
        AT.accept(OWNER, ws)
        check(False, "conflicting edits are refused")
    except C.GatewayError as e:
        check("conflict" in str(e) and "--accent:#000002" in client.get("/atlas/lean/").text, "conflicting edits are refused; the branch keeps its tip", e)
    other = "not-atlas"
    C.atomic_json(C.ws_meta_path(other), {"ws": other, "branch": "lab/x", "base": "research/book-iii", "build_id": "x"})
    check(client.get(f"/atlas/preview/{other}/").status_code == 400, "a workspace not made from atlas has no preview")
    info = run(AT.info())
    check(info["source"]["page"] == "Atlas/app/index.html" and "atlas_accept" in info["source"]["edit"], "atlas_info", info)
    # --- the Lean corpus on the same page: its data is the served corpus edition -------------
    check(client.get("/atlas/lean/data/latest").status_code == 400, "no corpus edition: the map says so")
    sys.path.insert(0, str(REPO / "CascadeMemory/consolidation"))
    import views as V
    REVN = "c" * 40
    ed = T / "root/shared/corpus/editions/corpus--one"
    (ed / "facts").mkdir(parents=True)
    row = lambda n, m, tier, uses=(), **kw: {
        "name": n, "kind": "theorem", "module": m, "file": m.replace(".", "/") + ".lean", "line": 1, "end": 2, "tier": tier,
        "refs": {"statement": list(uses), "proof": []}, "size": [1, 1], "established": "proved", "sig": n + " : True",
        "digests": {"statement": "s" + n, "closure": "c" + n, "gloss": None}, **kw}
    rows = [row("Cascade.Pan.holds", "Cascade.Pan", "foundation", doc="It holds."),
            row("Cascade.Stove.heats", "CascadeMemory.Stove.Heat", "maintained", ["Cascade.Pan.holds"])]
    (ed / "facts/facts.jsonl").write_text("".join(json.dumps(x) + "\n" for x in rows))
    (ed / "facts/wanted.json").write_text("{}")
    import hashlib
    (ed / "facts/FACTS.json").write_text(json.dumps({"schema": "CASCADE-FACTS-1", "files": {
        n: hashlib.sha256((ed / "facts" / n).read_bytes()).hexdigest() for n in ("facts.jsonl", "wanted.json")}}))
    V.build(ed / "facts", ed / "views", log=lambda m: None)
    (ed / "EDITION.json").write_text(json.dumps({"schema": "CASCADE-CORPUS-EDITION-1", "revision": REVN,
                                                 "foundation_build": "1.0.1+x", "built_at": "2026-12-22T00:00:00Z"}))
    (T / "root/shared/corpus/current").symlink_to("editions/corpus--one")
    cfg = json.loads(client.get("/atlas/lean/").text.split('type="application/json">')[1].split("</script>")[0])
    check(cfg["base"] == "/atlas/lean/" and cfg["mode"] == "latest", "the page is told to read the corpus", cfg)
    d = client.get("/atlas/lean/data/latest").json()
    check(d["commit"] == REVN and [x["id"] for x in d["cards"]] == ["Cascade.Pan", "CascadeMemory.Stove.Heat"]
          and d["arcs"][0][:3] == [1, 0, "rests on"], "an edition is a corpus revision, a card a module", d)
    check(client.get(f"/atlas/lean/data/{REVN}.json").json() == d and client.get("/atlas/lean/e/ccccccc/").status_code == 200
          and client.get("/atlas/lean/e/ddddddd/").status_code == 404, "permalinks by revision; one not kept is refused")
    r = client.get("/atlas/lean/api/card", params={"id": "Cascade.Pan", "at": REVN}).json()
    check("It holds." in r["body"] and "Cascade.Pan.holds : True" in r["body"] and r["lean"] == ["Cascade.Pan.holds"],
          "a module opens to its statements", r)
    r = client.get(f"/atlas/lean/data/{REVN}/citations.json").json()
    check(r["cards"]["CascadeMemory.Stove.Heat"] == {"Cascade.Stove.heats": 2}, "adopted and research are told apart", r)
    r = client.get("/atlas/lean/api/editions").json()
    check(r["head"] == REVN and len(r["editions"]) == 1, "the kept editions are listed", r)
finally:
    lessons.terminate()
print(f"{P} passed, {F} failed")
sys.exit(1 if F else 0)
