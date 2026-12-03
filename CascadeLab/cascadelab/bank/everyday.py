"""Everyday case-bank commands — the living Gen 9 bank in one place.

  cascadelab bank                                  this help
  cascadelab bank draw families 5                  independent family draw from the current eligible population;
                                                   prints the reader packet (originals + neutral questions)
  cascadelab bank open ID --reason "regression"    retrieve a known case; the opening is recorded
  cascadelab bank add                              the authoring brief
  cascadelab bank add case.json   (or  - < case.json)   save a prepared case; prints its new ID
  cascadelab bank note ID --commission C --purpose "…"  record a use that happened outside the bank
  cascadelab bank flag ID "what is wrong"          flag a flaw (the case stays drawable)
  cascadelab bank retire ID --reason "…"           withdraw a case (and its corrections) from future draws
  cascadelab bank exposure [ID|FAMILY …]           known exposure and the ledger's gaps (no IDs: a summary)
  cascadelab bank status                           ledger head, open batches, unresolved history

Common options: --participant NAME (default $CASCADE_PARTICIPANT or "claude"), --commission CODE (default
$CASCADE_COMMISSION), --request-id ID (repeat a call safely: the same id never acts twice), --out FILE (draw/open).
Draw options: --purpose TEXT, --question Q (repeatable), --claim TEXT (a frozen claim for an evaluation draw).

Where it runs: with CASCADE_LAB_URL and CASCADE_LAB_TOKEN set, these commands use the authoritative server bank
(the ordinary case). With CASCADELAB_BANK_WD set instead, they act on that local working directory (the server's
own administration, or an isolated branch). The protected population never travels to the client: you receive only
what you open. Labels never say "fresh" or "unseen"; missing history is not evidence that a case is unseen.

Adding a case: start a new family (no "family"), add a sibling ("family": existing), or correct earlier wording
("corrects": ID). Optional fields need not exist on other cases. Original wording is never edited in place.
Lower-level portable-ledger commands (init, restore, branch, reconcile, …) remain: `cascadelab bank --help-ledger`.
"""
import json
import os
import sys
import urllib.error
import urllib.request
import uuid

EVERYDAY = ("draw", "add", "open", "note", "flag", "retire", "exposure", "help")


def is_everyday(argv):
    if not argv or argv[0] != "bank":
        return False
    if len(argv) == 1:
        return True
    if argv[1] == "status" and len(argv) == 2:
        return True
    return argv[1] in EVERYDAY


def _opt(a, name, default=None, many=False):
    vals, rest, i = [], [], 0
    while i < len(a):
        if a[i] == name and i + 1 < len(a):
            vals.append(a[i + 1]); i += 2
        else:
            rest.append(a[i]); i += 1
    a[:] = rest
    return vals if many else (vals[-1] if vals else default)


class Remote:
    def __init__(self, url, token):
        self.url, self.token = url.rstrip("/"), token

    def call(self, op, **args):
        req = urllib.request.Request(f"{self.url}/api/v1/{op}", method="POST",
                                     data=json.dumps({k: v for k, v in args.items() if v is not None}).encode(),
                                     headers={"Authorization": f"Bearer {self.token}", "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=900) as r:
                d = json.loads(r.read())
        except urllib.error.HTTPError as e:
            try:
                d = json.loads(e.read())
            except ValueError:
                d = {"ok": False, "error": f"HTTP {e.code}"}
        except urllib.error.URLError as e:
            d = {"ok": False, "error": f"cannot reach {self.url}: {e.reason} (is the host in this environment's "
                                       "network allowlist?)"}
        if not d.get("ok"):
            raise SystemExit(d.get("error", "request failed"))
        return d["result"]


class Local:
    def __init__(self, wd):
        self.wd = wd

    def call(self, op, **a):
        from . import living as LV, workflow as W
        if op == "bank_draw":
            return LV.draw(self.wd, a["request_id"], a["families"], a["participant_id"], a["commission"], a["purpose"],
                           claim=a.get("claim"), questions=a.get("questions"))
        if op == "bank_add":
            return LV.add(self.wd, a["case"], a["participant_id"]) if a.get("case") else LV.brief()
        if op == "bank_open":
            return LV.open_case(self.wd, a["case_id"], a["participant_id"], a["reason"], a.get("commission"), a.get("purpose"))
        if op == "bank_note":
            return LV.note_use(self.wd, a["case_id"], a["participant_id"], a["commission"], a["purpose"], a.get("reference"))
        if op == "bank_flag":
            return LV.flag(self.wd, a["case_id"], a["participant_id"], a["text"])
        if op == "bank_retire":
            return LV.retire(self.wd, a["case_id"], a["participant_id"], a["reason"])
        if op == "bank_exposure":
            return LV.exposure(self.wd, a.get("ids"))
        if op == "bank_status":
            st = W.status(self.wd)
            st.pop("cases", None)
            return st
        raise SystemExit(f"unknown operation {op}")


def target():
    url, tok = os.environ.get("CASCADE_LAB_URL"), os.environ.get("CASCADE_LAB_TOKEN")
    if url and tok:
        return Remote(url, tok)
    if os.environ.get("CASCADELAB_BANK_WD"):
        return Local(os.environ["CASCADELAB_BANK_WD"])
    raise SystemExit("no bank configured: set CASCADE_LAB_URL and CASCADE_LAB_TOKEN (the research server), or "
                     "CASCADELAB_BANK_WD for a local working directory")


def _print(x):
    print(json.dumps(x, indent=1, ensure_ascii=False))


def main(argv):
    a = list(argv[1:])
    if not a or a[0] in ("help", "-h", "--help"):
        print(__doc__); return 0
    cmd, a = a[0], a[1:]
    part = _opt(a, "--participant", os.environ.get("CASCADE_PARTICIPANT", "claude"))
    com = _opt(a, "--commission", os.environ.get("CASCADE_COMMISSION"))
    rid = _opt(a, "--request-id")
    out = _opt(a, "--out")
    try:
        t = target()
        if cmd == "draw":
            n = 5
            if a[:1] == ["families"] and len(a) > 1:
                n = int(a[1]); a = a[2:]
            elif a and a[0].isdigit():
                n = int(a[0]); a = a[1:]
            purpose = _opt(a, "--purpose", "exploratory family draw")
            qs = _opt(a, "--question", many=True) or None
            claim = _opt(a, "--claim")
            rid = rid or f"draw-{uuid.uuid4().hex[:20]}"
            print(json.dumps({"request_id": rid, "note": "repeat with --request-id to retry safely"}), file=sys.stderr)
            r = t.call("bank_draw", request_id=rid, families=n, participant_id=part, commission=com or "unspecified",
                        purpose=purpose, questions=qs, claim=claim)
        elif cmd == "add":
            src, raw = (a[0] if a else None), None
            if src == "-" or (src is None and not sys.stdin.isatty()):
                raw = sys.stdin.read()
                src = "-" if raw.strip() else None
            if src is None:
                r = t.call("bank_add", case=None)
                print(r["brief"]); return 0
            case = json.loads(raw if src == "-" else open(src, encoding="utf-8").read())
            r = t.call("bank_add", case=case, participant_id=part, request_id=rid)
        elif cmd == "open":
            if not a:
                raise SystemExit("bank open ID --reason TEXT")
            reason = _opt(a, "--reason") or "rereading"
            r = t.call("bank_open", case_id=a[0], reason=reason, participant_id=part, commission=com,
                       purpose=_opt(a, "--purpose"), request_id=rid)
        elif cmd == "note":
            pur = _opt(a, "--purpose"); ref = _opt(a, "--reference")
            if not a or not com or not pur:
                raise SystemExit("bank note ID --commission C --purpose TEXT [--reference R]")
            r = t.call("bank_note", case_id=a[0], commission=com, purpose=pur, reference=ref, participant_id=part,
                       request_id=rid)
        elif cmd == "flag":
            if len(a) < 2:
                raise SystemExit('bank flag ID "what is wrong"')
            r = t.call("bank_flag", case_id=a[0], text=" ".join(a[1:]), participant_id=part, request_id=rid)
        elif cmd == "retire":
            why = _opt(a, "--reason")
            if not a or not why:
                raise SystemExit("bank retire ID --reason TEXT")
            r = t.call("bank_retire", case_id=a[0], reason=why, participant_id=part, request_id=rid)
        elif cmd == "exposure":
            r = t.call("bank_exposure", ids=a or None)
        elif cmd == "status":
            r = t.call("bank_status")
        else:
            print(__doc__); return 2
    except SystemExit as e:
        print(json.dumps({"ok": False, "error": str(e)}), file=sys.stderr); return 3
    if out and cmd in ("draw", "open"):
        with open(out, "w", encoding="utf-8") as f:
            json.dump(r, f, indent=1, ensure_ascii=False)
        r = {"written": out, **({"provenance": r.get("provenance")} if cmd == "draw" else {"case_id": r.get("case_id")})}
    _print(r)
    return 0
