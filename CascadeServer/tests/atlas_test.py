"""The card atlas and the open lesson site through the gateway: no invitation needed, visitors, the page from the atlas branch, editions, previews, accepting a
draft, and an edit that survives a data refresh. Real research and lessons services; a local Git repository stands
in for GitHub.
    python3 CascadeServer/tests/atlas_test.py          (needs the gateway's requirements)
"""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="atlas-test-"))
HOST = "atlas.test"
os.environ.update(CASCADE_ROOT=str(T / "root"), CASCADE_GW_STATE=str(T / "gw"), CASCADE_LESSONS_HOSTNAME=HOST,
                  CASCADE_LESSONS_SOCKET=str(T / "lessons.sock"), CASCADE_RESEARCH_SOCKET=str(T / "research.sock"),
                  CASCADE_ATLAS_SOURCE_URL=(T / "origin.git").as_uri())
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""), flush=True)


def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, check=True, capture_output=True, text=True).stdout


# --- the services ------------------------------------------------------------------------------------------------
vj = T / "versions.json"; vj.write_text(json.dumps({"cascade": {"active_release": "1.0.1", "releases": {"1.0.1": {}}}}))
renv = dict(os.environ, CASCADE_RESEARCH_ROOT=str(T / "research"), CASCADE_RESEARCH_SOCKET=str(T / "research.sock"),
            CASCADE_RESEARCH_REMOTE="", CASCADE_VERSIONS_JSON=str(vj),
            CASCADE_RESEARCH_FORMAT=str(REPO / "CascadeServer/research/FORMAT.md"), CASCADE_RESEARCH_ORGANIZATION="1")
# seed a small memory: three clusters, a bridge, an isolated card, a body that contains markup
sys.path.insert(0, str(REPO / "CascadeServer/research"))
seed = f"""
import importlib.util, os
spec = importlib.util.spec_from_file_location("svc", {str(REPO / 'CascadeServer/research/cascade_research_service.py')!r})
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.init_repo(); m.ensure_skeleton()
cards = {{}}
for g in range(3):
    for i in range(12):
        cards[f"2026-12-0{{g+1}}-c{{g}}-{{i}}"] = [f"2026-12-0{{g+1}}-c{{g}}-{{(i+1)%12}}", f"2026-12-0{{g+1}}-c{{g}}-{{(i+5)%12}}"]
cards["2026-12-01-c0-0"].append("2026-12-02-c1-0")
cards["2026-12-04-alone"] = []
for rid, outs in cards.items():
    rels = [{{"relates" if k else "refines": t, **({{"note": "why", "part": "§2"}} if k == 0 else {{}})}} for k, t in enumerate(outs)]
    fm = {{"id": rid, "kind": "finding", "version": "1.0.1", "concepts": ["c" + rid[-3]], "relations": rels}}
    (m.REPO / m.RECS / f"{{rid}}.md").write_text(m.render(fm, f"# Card {{rid}}\\n\\nclaim <em>example</em>\\n"))
m.git("add", "-A"); m.git("commit", "-q", "-m", "seed")
"""
subprocess.run([sys.executable, "-I", "-c", seed], env=renv, check=True)
research = subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/research/cascade_research_service.py")],
                            env=renv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
lessons = subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/lessons/cascade_lessons_service.py")],
                           env=dict(os.environ, CASCADE_LESSONS_ROOT=str(T / "lessons")),
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(100):
    if (T / "research.sock").exists() and (T / "lessons.sock").exists():
        break
    time.sleep(0.1)

# --- the page source: a local "GitHub" with an atlas branch -----------------------------------------------------------
# A stand-in for Atlas/app/index.html (which lives on the atlas branch, not here): what the tests look for.
STUB = "\n".join(["<!DOCTYPE html>", '<html lang="en">', "<head>", '<meta charset="utf-8">',
                  "<title>Cascade card atlas</title>", "", "", "", "<style>", ":root{", "--accent:#1f5fa8;", "", "", "",
                  "--in:#b4471f", "}", "</style>", "</head>", "<body>", "", "", "", "<h1>Card atlas</h1>", "</body>",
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
    r = client.get("/atlas/")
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
    r = client.get("/atlas/")
    check(r.status_code == 200 and 'id="atlas-config"' in r.text and "Card atlas" in r.text, "the page, from the atlas branch")
    cfg = json.loads(r.text.split('<script id="atlas-config" type="application/json">')[1].split("</script>")[0])
    check(cfg["mode"] == "latest" and cfg["source"]["branch"] == "atlas" and len(cfg["source"]["commit"]) == 40,
          "config names the mode and the page's source commit", cfg)
    check(client.get("/atlas/", headers={"host": "elsewhere.test"}).status_code == 404, "only on the lessons host")
    check(client.get("/atlas", follow_redirects=False).status_code == 308, "/atlas redirects to /atlas/")

    # --- data -----------------------------------------------------------------------------------------------------
    r = client.get("/atlas/data/latest")
    E = r.json()
    check(r.status_code == 200 and E["counts"]["cards"] == 37 and E["counts"]["isolated"] == 1,
          "latest edition: every current card, the isolated one included", E.get("counts"))
    c1 = E["commit"]
    raw1 = client.get(f"/atlas/data/{c1}.json").content
    check(raw1 == r.content and "immutable" in client.get(f"/atlas/data/{c1}.json").headers["cache-control"],
          "the permalink returns the same bytes, cacheable forever")
    check(client.get(f"/atlas/data/{c1[:10]}.json").headers.get("x-atlas-resolved") == c1, "a short commit resolves")
    check(client.get("/atlas/data/zzzz.json").status_code == 400, "a malformed edition name is refused")
    card = client.get("/atlas/api/card", params={"id": "2026-12-01-c0-0", "at": c1}).json()
    check("<em>example</em>" in card["body"], "a card's body comes back as written (markup is text)", card)
    eds = client.get("/atlas/api/editions").json()
    check([e["commit"] for e in eds["editions"]] == [c1] and eds["head"] == c1, "editions list", eds)
    page_e = client.get(f"/atlas/e/{c1}/")
    check(page_e.status_code == 200 and f'"edition": "{c1}"' in page_e.text, "edition page carries its commit")

    # --- the memory moves on: the bookmark answers at once, building the new edition behind -------------------------
    w = subprocess.run([sys.executable, "-I", "-c", seed.split("cards = {")[0] + """
f = m.REPO / m.RECS / "2026-12-04-alone.md"; fm, body = m.parse(f.read_text())
fm["relations"] = [{"relates": "2026-12-03-c2-0"}]; f.write_text(m.render(fm, body))
m.git("commit", "-qam", "link the isolated card")
"""], env=renv, capture_output=True, text=True)
    check(w.returncode == 0, "memory write", w.stderr[-300:])
    r = client.get("/atlas/data/latest")
    check(r.headers.get("x-atlas-building") and r.json()["commit"] == c1,
          "a new head: the newest built edition answers at once, X-Atlas-Building names the head", dict(r.headers))
    r = client.get("/atlas/data/latest", params={"wait": "1"})
    E2 = r.json(); c2 = E2["commit"]
    check(c2 != c1 and E2["counts"]["isolated"] == 0 and E2["layout"]["started_from"] == c1,
          "the new edition: warm-started from the previous one", E2["layout"])
    check(client.get(f"/atlas/data/{c1}.json").content == raw1, "the earlier edition is unchanged")
    AT._builds.clear(); AT.BUILDS = 0
    check(client.get(f"/atlas/data/{c1}.json").status_code == 200, "a built edition opens whatever the build limit")
    first = subprocess.run(["git", "-C", str(T / "research" / "repo"), "rev-list", "--max-parents=0", "HEAD"],
                           capture_output=True, text=True).stdout.strip()
    check(client.get(f"/atlas/data/{first}.json").status_code == 429, "a new edition past the per-address limit: 429")
    AT.BUILDS = 12

    # --- a visual edit (Claude Code's path: push to the branch) survives the data refresh ---------------------------
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    p = dev / "Atlas/app/index.html"
    p.write_text(p.read_text().replace("--in:#b4471f", "--in:#d4380d"))
    sh("git", "commit", "-qam", "brighter incoming arrows", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    r = client.get("/atlas/")
    check("--in:#d4380d" in r.text, "a pushed edit is served at the bookmark (no deploy)")
    check(client.get("/atlas/data/latest").json()["commit"] == c2 and "--in:#d4380d" in client.get(f"/atlas/e/{c1}/").text,
          "the edit holds at the new data and at an old edition alike")

    # --- a draft workspace: preview, then accept (ChatGPT's path) ---------------------------------------------------
    ws = "atlas-draft"
    gd, wt = C.ws_gitdir(ws), C.WS_ROOT / ws / "repo"
    gd.parent.mkdir(parents=True, exist_ok=True); wt.parent.mkdir(parents=True, exist_ok=True)
    sh("git", "clone", "-q", "--separate-git-dir", str(gd), "-b", "atlas", str(T / "origin.git"), str(wt))
    sh("git", "checkout", "-q", "-b", f"lab/{ws}", cwd=wt)
    (C.STATE / "workspaces").mkdir(parents=True, exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "branch": f"lab/{ws}", "base": "atlas", "build_id": "x"})
    pg = wt / "Atlas/app/index.html"
    pg.write_text(pg.read_text().replace("<h1>Card atlas</h1>", "<h1>Card atlas · draft</h1>"))
    r = client.get(f"/atlas/preview/{ws}/")
    check(r.status_code == 200 and "Card atlas · draft" in r.text and '"mode": "preview"' in r.text,
          "the preview serves the workspace's working copy")
    check("Card atlas · draft" not in client.get("/atlas/").text, "the bookmark is untouched until accepted")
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
    (wt / "notes.md").write_text("a report written before accepting\n")
    # meanwhile Claude Code pushes another edit: the draft is replayed onto it
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    p.write_text(p.read_text().replace("<title>Cascade card atlas</title>", "<title>Cascade atlas</title>"))
    sh("git", "commit", "-qam", "shorter title", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    res = AT.accept(OWNER, ws, "draft heading")
    check(res["accepted"] and res["replayed_onto_newer_branch"] and res["files"] == ["Atlas/app/index.html"],
          "accept: commits Atlas/ and fast-forwards the branch, replaying onto a newer tip", res)
    check(sorted(res["left_in_workspace"]) == ["Other.md", "notes.md"] and (wt / "notes.md").exists()
          and (wt / "Other.md").read_text() == "changed outside Atlas\n",
          "files outside Atlas/ are left in the workspace, untouched and listed", res["left_in_workspace"])
    r = client.get("/atlas/").text
    check("Card atlas · draft" in r and "<title>Cascade atlas</title>" in r and "--in:#d4380d" in r,
          "the bookmark now has the accepted edit and both earlier ones")
    sh("git", "pull", "-q", "origin", "atlas", cwd=dev)
    check("Card atlas · draft" in p.read_text() and "Cascade-Atlas-Accepted-By: o" in sh("git", "log", "-1", cwd=dev),
          "Claude Code's checkout sees the same change, with ordinary history")
    check(AT.accept(OWNER, ws, "again")["accepted"] is False, "accepting an unchanged draft does nothing")
    # a conflicting draft is refused whole
    pg.write_text(pg.read_text().replace("--accent:#1f5fa8", "--accent:#000001"))
    p.write_text(p.read_text().replace("--accent:#1f5fa8", "--accent:#000002"))
    sh("git", "commit", "-qam", "accent", cwd=dev); sh("git", "push", "-q", "origin", "atlas", cwd=dev)
    try:
        AT.accept(OWNER, ws, "accent")
        check(False, "conflicting edits are refused")
    except C.GatewayError as e:
        check("conflict" in str(e) and "--accent:#000002" in client.get("/atlas/").text, "conflicting edits are refused; the branch keeps its tip", e)
    other = "not-atlas"
    C.atomic_json(C.ws_meta_path(other), {"ws": other, "branch": "lab/x", "base": "research/book-iii", "build_id": "x"})
    check(client.get(f"/atlas/preview/{other}/").status_code == 400, "a workspace not made from atlas has no preview")
    info = run(AT.info())
    check(info["source"]["page"] == "Atlas/app/index.html" and "atlas_accept" in info["source"]["edit"], "atlas_info", info)
finally:
    research.terminate(); lessons.terminate()
print(f"{P} passed, {F} failed")
sys.exit(1 if F else 0)
