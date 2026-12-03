"""Remote case-bank draws through the Cascade Case Bank Desk (client side; no protected material here).

The population, the original sampler run and the authoritative exposure ledger live in the private repository
`Cascade-Case-Bank`.  A researcher never needs it.  The client pushes one request file to its own branch
`request/<id>` of the private Desk repository; the bank service draws with the ORIGINAL sampler, commits the
ledger, then publishes `delivery/<id>` (a receipt and, for draws and packets, a reader packet).  Retrieval only
reads that branch, so retrieving again never draws again.

Access: a Claude Code cloud session reaches the Desk through its GitHub connection once the Desk repository is
attached to the session; elsewhere, ordinary git credentials for the Desk.  No token is read or stored here.

Packets contain original narratives: they are written under $CASCADE_HOME (outside every repository), never to
stdout unless asked (`--show`), and never into the public repository tree.
"""
import datetime as dt
import hashlib
import json
import os
import re
import secrets
import subprocess
import time
from pathlib import Path

from ..env import LAB_ROOT

DESK_DEFAULT = "https://github.com/WillWhittakerDHP/Cascade-Case-Bank-Desk"
REQUEST_SCHEMA = "CASCADE-BANK-REQUEST-1"
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{2,79}$")
REPO_ROOT = LAB_ROOT.parent


class DeskError(SystemExit):
    """The Desk could not be reached or a request could not be filed (no draw happened)."""


def desk_url():
    return os.environ.get("CASCADE_BANK_DESK", DESK_DEFAULT)


def home():
    return Path(os.environ.get("CASCADE_HOME", Path.home() / ".cascade")).expanduser()


def _cache():
    c = home() / "bank-desk.git"
    if not (c / "HEAD").exists():
        c.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "init", "-q", "--bare", str(c)], check=True, capture_output=True)
    return c


def _g(*args, input=None, check=True):
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    p = subprocess.run(["git", "-C", str(_cache()), *args], input=input, capture_output=True, env=env)
    if check and p.returncode:
        err = p.stderr.decode(errors="replace").strip()[-500:]
        hint = ""
        if any(x in err for x in ("not found", "403", "401", "Authentication", "could not read Username",
                                  "Repository not found", "denied", "Could not read from remote",
                                  "does not appear to be a git repository")):
            hint = (" — the Desk repository is not reachable from this session. In a Claude Code cloud session, "
                    "attach WillWhittakerDHP/Cascade-Case-Bank-Desk to the session (add the repository); elsewhere, "
                    "use git credentials that can read and push to it. Set CASCADE_BANK_DESK to use another Desk.")
        raise DeskError(f"git {args[0]} against the Desk failed: {err}{hint}")
    return p


def refs():
    out = _g("ls-remote", "--heads", desk_url()).stdout.decode()
    return {r.split("\t")[1][len("refs/heads/"):]: r.split("\t")[0] for r in out.splitlines() if "\t" in r}


def _fetch(branch):
    _g("fetch", "-q", "--depth", "1", desk_url(), f"+refs/heads/{branch}:refs/desk/{branch}")
    return f"refs/desk/{branch}"


def _show(ref, path):
    p = _g("show", f"{ref}:{path}", check=False)
    return p.stdout if p.returncode == 0 else None


def _commit(files, message):
    entries = []
    for name, data in sorted(files.items()):
        h = _g("hash-object", "-w", "--stdin", input=data).stdout.decode().strip()
        entries.append(f"100644 blob {h}\t{name}")
    tree = _g("mktree", input=("\n".join(entries) + "\n").encode()).stdout.decode().strip()
    env_id = ["-c", "user.name=Cascade researcher", "-c", "user.email=researcher@users.noreply.github.com"]
    p = subprocess.run(["git", *env_id, "-C", str(_cache()), "commit-tree", tree, "-m", message],
                       capture_output=True, check=True)
    return p.stdout.decode().strip()


def _slug(s):
    return re.sub(r"[^A-Za-z0-9._-]+", "-", s).strip("-.")[:24] or "x"


def new_request_id(participant):
    return f"{dt.datetime.now(dt.timezone.utc):%Y%m%dT%H%M%S}-{_slug(participant)}-{secrets.token_hex(3)}"


def submit(req):
    """File a request on its own branch.  Re-submitting identical bytes is a no-op; different bytes refuse."""
    rid = req["request_id"]
    if not ID_RE.match(rid):
        raise DeskError("request id: 3–80 letters, digits, . _ - (starting with a letter or digit)")
    raw = (json.dumps(req, indent=1, ensure_ascii=False, sort_keys=True) + "\n").encode()
    branch = f"request/{rid}"
    have = refs()
    if branch in have:
        old = _show(_fetch(branch), "request.json")
        if old != raw:
            raise DeskError(f"request {rid} already exists with different content; use a new request id")
        return {"request_id": rid, "filed": "already filed (identical)", "request_sha256": hashlib.sha256(raw).hexdigest()}
    c = _commit({"request.json": raw}, f"request {rid}")
    p = _g("push", "-q", desk_url(), f"{c}:refs/heads/{branch}", check=False)
    if p.returncode and branch not in refs():
        _g("push", "-q", desk_url(), f"{c}:refs/heads/{branch}")      # raise with diagnostics
    return {"request_id": rid, "filed": "filed", "request_sha256": hashlib.sha256(raw).hexdigest()}


def wait(rid, timeout=900, interval=10):
    """Poll for the delivery; returns True when it exists."""
    end = time.monotonic() + timeout
    while True:
        if f"delivery/{rid}" in refs():
            return True
        if time.monotonic() >= end:
            return False
        time.sleep(min(interval, max(1, end - time.monotonic())))


def _out_dir(out):
    d = Path(out).expanduser().resolve() if out else (home() / "bank-draws").resolve()
    try:
        d.relative_to(REPO_ROOT.resolve())
        raise DeskError(f"refusing to write protected narratives inside the repository tree ({REPO_ROOT}); "
                        "choose a directory outside it (default: $CASCADE_HOME/bank-draws)")
    except ValueError:
        pass
    return d


def retrieve(rid, out=None):
    """Fetch a completed delivery (reading only: never a new draw).  Verifies the packet digest."""
    if f"delivery/{rid}" not in refs():
        pending = f"request/{rid}" in refs()
        return {"request_id": rid, "status": "pending" if pending else "unknown",
                "note": "the service has not delivered it yet" if pending else "no such request on the Desk"}
    ref = _fetch(f"delivery/{rid}")
    receipt_raw = _show(ref, "receipt.json")
    receipt = json.loads(receipt_raw)
    d = _out_dir(out) / rid
    d.mkdir(parents=True, exist_ok=True)
    os.chmod(d, 0o700)
    (d / "receipt.json").write_bytes(receipt_raw)
    if receipt.get("packet_file"):
        pkt = _show(ref, receipt["packet_file"])
        if pkt is None or hashlib.sha256(pkt).hexdigest() != receipt.get("packet_sha256"):
            raise DeskError("delivered packet is missing or does not match the receipt's digest")
        (d / "packet.json").write_bytes(pkt)
        os.chmod(d / "packet.json", 0o600)
        receipt["packet_path"] = str(d / "packet.json")
    receipt["receipt_path"] = str(d / "receipt.json")
    return receipt


def summary(receipt):
    """A non-narrative view for command output."""
    keep = ("request_id", "status", "reason", "type", "bank", "participant", "investigation", "role", "batch",
            "draw_kind", "label", "of", "kind", "outcome", "record_first", "packet_path", "receipt_path",
            "ok", "authority", "chain_ok", "original_unchanged", "feasible", "why", "eligible_families",
            "excluded_families", "draws_recorded", "families_requested",
            "packet_sha256", "ledger", "ledger_head", "note", "NOTICE")
    out = {k: receipt[k] for k in keep if k in receipt}
    if "cases" in receipt:
        out["cases"] = [c["id"] for c in receipt["cases"]]
    if receipt.get("unresolved"):
        out["qualification"] = receipt.get("qualification")
        out["unresolved"] = [u["item"] for u in receipt["unresolved"]]
    return out


def status():
    if "status" not in refs():
        return {"status": "no status published yet"}
    return json.loads(_show(_fetch("status"), "STATUS.json"))


def listing(participant=None):
    r = refs()
    reqs = sorted(b[len("request/"):] for b in r if b.startswith("request/"))
    if participant:
        reqs = [x for x in reqs if f"-{_slug(participant)}-" in x]
    return [{"request_id": x, "delivered": f"delivery/{x}" in r} for x in reqs]


def run(req, wait_s=900, out=None, interval=10):
    """File, wait, retrieve.  Exit-style status: delivered/recorded/closed, pending, refused/error."""
    filed = submit(req)
    if wait_s <= 0 or not wait(req["request_id"], wait_s, interval):
        return {**filed, "status": "pending", "note": f"not delivered yet; later: cascadelab bank retrieve "
                f"{req['request_id']}  (retrieval never draws again)"}
    return retrieve(req["request_id"], out)


def build(rtype, *, bank, participant, request_id=None, **kw):
    req = {"schema": REQUEST_SCHEMA, "type": rtype, "bank": bank, "participant": participant,
           "request_id": request_id or new_request_id(participant), "client": "CascadeLab",
           "created_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    req.update({k: v for k, v in kw.items() if v is not None})
    return req
