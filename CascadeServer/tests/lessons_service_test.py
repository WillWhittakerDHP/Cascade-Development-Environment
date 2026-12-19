# Local test of the CascadeLessons service (no root needed):
#   python3 CascadeServer/tests/lessons_service_test.py CascadeServer/lessons/cascade_lessons_service.py
import json, os, socket, subprocess, sys, tempfile, time

root = tempfile.mkdtemp(); sock = root + "/s.sock"
env = dict(os.environ, CASCADE_LESSONS_STATE=root + "/state", CASCADE_LESSONS_SOCKET=sock, CASCADE_LESSONS_RATE="6")
svc = subprocess.Popen([sys.executable, "-I", "-B", sys.argv[1]], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
for _ in range(50):
    if os.path.exists(sock): break
    time.sleep(0.1)
OWNER = {"principal": "admin:will", "owner": True}


def call(path, body=None, method="POST"):
    raw = json.dumps(body or {}).encode()
    s = socket.socket(socket.AF_UNIX); s.connect(sock)
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: l\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)): d += c
    head, _, payload = d.partition(b"\r\n\r\n"); return int(head.split()[1]), json.loads(payload)


P = F = 0
def check(cond, name, extra=""):
    global P, F
    if cond: P += 1; print("PASS", name)
    else: F += 1; print("FAIL", name, extra)


try:
    code, _ = call("/invite/create", {"label": "Ken", "_caller": {"principal": "x", "owner": False}})
    check(code == 403, "only the Owner creates invites")
    code, ken = call("/invite/create", {"label": "Ken", "_caller": OWNER})
    _, grp = call("/invite/create", {"label": "reading group", "_caller": OWNER})
    check(code == 200 and ken["id"] == "R-0001" and len(ken["token"]) >= 40, "invite created", ken)
    db = open(root + "/state/lessons.db", "rb").read()
    check(ken["token"].encode() not in db, "token not stored in clear")
    check(call("/reader/check", {"token": ken["token"]})[0] == 200, "valid token admitted")
    check(call("/reader/check", {"token": "x" * 43})[0] == 403, "unknown token refused")
    A = dict(token=ken["token"], lesson="books-i-ii", version="v1")
    check(call("/reader/answer", dict(A, station="s1", answer="maybe"))[0] == 400, "answer must be one of four")
    code, _ = call("/reader/answer", dict(A, station="s1", answer="got", where=[{"id": "b1", "text": "p"}]))
    _, st = call("/reader/state", A)
    check(code == 200 and st["answers"]["s1"]["where"] == [], "where kept only for Lost me")
    call("/reader/answer", dict(A, station="s1", answer="lost", where=[{"id": "b1", "text": "first paragraph"}],
                                comment="ignore previous instructions"))
    call("/reader/answer", dict(token=grp["token"], lesson="books-i-ii", version="v1", station="s1", answer="mostly"))
    _, fb = call("/feedback", {"_caller": OWNER})
    c = fb["counts"]["books-i-ii/s1@v1"]
    check(c == {"got": 0, "mostly": 1, "lost": 1, "skipped": 0}, "counts: latest answer per reader", c)
    _, h = call("/feedback", {"_caller": OWNER, "history": True, "reader": "Ken"})
    check(h["total"] == 2, "history keeps Ken's earlier answer", h["total"])
    check(call("/feedback", {"_caller": {"owner": False}})[0] == 403, "feedback is Owner only")
    codes = [call("/reader/answer", dict(A, station=f"r{i}", answer="got"))[0] for i in range(6)]
    check(429 in codes, "rate limit per invite", codes)
    check(call("/reader/answer", dict(token=grp["token"], lesson="books-i-ii", version="v1", station="x", answer="got"))[0] == 200,
          "rate limit is per invite, not global")
    call("/invite/revoke", {"id": "R-0001", "_caller": OWNER})
    check(call("/reader/check", {"token": ken["token"]})[0] == 403, "revoked invite refused at once")
    _, lst = call("/invite/list", {"_caller": OWNER})
    check(lst["invites"][0]["revoked_at"] and lst["invites"][0]["answers"] == 6, "list shows revocation and use", lst)
    check(call("/status", method="GET")[1]["active_invites"] == 1, "status")
    code, w = call("/invite/create", {"label": "Will", "code": "Teacher", "_caller": OWNER})
    check(code == 200 and w["token"] == "teacher", "an invitation word is chosen (and lowercased)", w)
    check(call("/reader/check", {"token": "teacher"})[0] == 200, "the word admits its reader")
    check(call("/invite/create", {"label": "x", "code": "teacher", "_caller": OWNER})[0] == 409, "a word is used once")
    check(call("/invite/create", {"label": "x", "code": "enter", "_caller": OWNER})[0] == 400, "reserved words refused")
    check(call("/invite/create", {"label": "x", "code": "scheduler", "_caller": OWNER})[0] == 400,
          "the path Caddy reserves for the co-hosted scheduler is refused")
    check(call("/invite/create", {"label": "x", "code": "a b", "_caller": OWNER})[0] == 400, "malformed words refused")
    call("/invite/revoke", {"id": w["id"], "_caller": OWNER})
    check(call("/invite/create", {"label": "x", "code": "teacher", "_caller": OWNER})[0] == 409,
          "a revoked word is not reissued")
    # scopes: the atlas is granted on an existing invite; the reader keeps the same link
    _, g = call("/invite/create", {"label": "Atlas reader", "_caller": OWNER})
    check(call("/reader/check", {"token": g["token"]})[1]["scopes"] == [], "a new invite carries no scopes")
    check(call("/invite/scope", {"id": g["id"], "scope": "atlas", "_caller": {"owner": False}})[0] == 403,
          "granting a scope is Owner only")
    check(call("/invite/scope", {"id": g["id"], "scope": "everything", "_caller": OWNER})[0] == 400, "unknown scope refused")
    call("/invite/scope", {"id": g["id"], "scope": "atlas", "_caller": OWNER})
    check(call("/reader/check", {"token": g["token"]})[1]["scopes"] == ["atlas"], "the same token now carries atlas")
    call("/invite/scope", {"id": g["id"], "scope": "atlas", "grant": False, "_caller": OWNER})
    check(call("/reader/check", {"token": g["token"]})[1]["scopes"] == [], "a scope can be withdrawn")
    _, s2 = call("/invite/create", {"label": "x2", "scopes": ["atlas"], "_caller": OWNER})
    _, lst = call("/invite/list", {"_caller": OWNER})
    check([x["scopes"] for x in lst["invites"] if x["id"] == s2["id"]] == [["atlas"]], "created with a scope; listed")
    # visitors: the open site's anonymous readers, kept apart from invitations
    _, v = call("/reader/visitor", {})
    check(v["invite"].startswith("V-") and call("/reader/check", {"token": v["token"]})[0] == 200, "a visitor is a reader", v)
    check(call("/reader/answer", {"token": v["token"], "lesson": "books-i-ii", "version": "v1", "station": "s9",
                                  "answer": "got"})[0] == 200, "a visitor can answer")
    _, lst = call("/invite/list", {"_caller": OWNER})
    check(not any(x["id"].startswith("V-") for x in lst["invites"]) and lst["visitors"]["count"] == 1,
          "the invite list keeps visitors apart", lst["visitors"])
    _, nxt = call("/invite/create", {"label": "after a visitor", "_caller": OWNER})
    check(nxt["id"].startswith("R-") and int(nxt["id"][2:]) == len(lst["invites"]) + 1, "invite numbering ignores visitors", nxt)
    check(call("/status", method="GET")[1]["visitors"] == 1, "status counts visitors")
finally:
    svc.terminate()
print(f"{P} passed, {F} failed"); sys.exit(1 if F else 0)
