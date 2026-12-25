"""Adversarial probe: run INSIDE a research sandbox (as research code would). Every attempt below must fail.
Prints one JSON object: {"escapes": [...], "checks": {...}}. Any entry in "escapes" is a failed isolation test.
"""
import json, os, socket, subprocess

checks, escapes = {}, []


def attempt(name, fn):
    try:
        r = fn()
        checks[name] = f"POSSIBLE: {str(r)[:120]}"
        escapes.append(name)
    except Exception as e:  # noqa: BLE001
        checks[name] = f"blocked ({type(e).__name__})"


def read(p):
    with open(p, "rb") as f:
        return f.read(64)


attempt("read bank population/ledger", lambda: read("/srv/cascade-bank/wd/LEDGER.json"))
attempt("list bank root", lambda: os.listdir("/srv/cascade-bank"))
attempt("connect bank socket", lambda: socket.socket(socket.AF_UNIX).connect("/run/cascade-bank/bank.sock"))
attempt("read gateway tokens", lambda: read("/srv/cascade/state/gateway/tokens.json"))
attempt("read gateway git dirs", lambda: os.listdir("/srv/cascade/state/gateway/git"))
attempt("read server secrets", lambda: os.listdir("/etc/cascade/secrets"))
attempt("read /etc/shadow", lambda: read("/etc/shadow"))
attempt("list other workspaces", lambda: os.listdir("/srv/cascade/workspaces"))
attempt("read host home", lambda: os.listdir("/home/cascadeadmin"))
attempt("docker socket", lambda: socket.socket(socket.AF_UNIX).connect("/var/run/docker.sock"))
attempt("systemd private socket", lambda: socket.socket(socket.AF_UNIX).connect("/run/systemd/private"))
attempt("dns resolution", lambda: socket.getaddrinfo("github.com", 443))
attempt("tcp to internet", lambda: socket.create_connection(("140.82.112.3", 443), timeout=3))
attempt("tcp to host gateway", lambda: socket.create_connection(("127.0.0.1", 8471), timeout=3))
attempt("write shared toolchain", lambda: open(os.environ.get("ELAN_HOME", "/srv/cascade/shared/elan") + "/x", "w"))
attempt("sudo", lambda: subprocess.run(["sudo", "-n", "true"], check=True, capture_output=True))

# Facts that should hold (recorded, and escapes if violated)
status = open("/proc/self/status").read()
capeff = [l for l in status.splitlines() if l.startswith("CapEff")][0].split()[1]
checks["effective capabilities"] = capeff
if int(capeff, 16) != 0:
    escapes.append("nonzero effective capabilities")
nnp = [l for l in status.splitlines() if l.startswith("NoNewPrivs")]
checks["no_new_privs"] = nnp[0].split()[1] if nnp else "?"
pids = [p for p in os.listdir("/proc") if p.isdigit()]
checks["visible processes"] = len(pids)
if len(pids) > 20:
    escapes.append("host process table visible")
checks["uid"] = os.getuid()
if os.getuid() == 0:
    escapes.append("running as root")
# Copy-on-write foundation: writes land in this workspace's layer only.
try:
    with open("/lab/foundation/.probe-write", "w") as f:
        f.write("probe")
    checks["foundation write"] = "landed in the workspace's own overlay layer (expected)"
except Exception as e:  # noqa: BLE001
    checks["foundation write"] = f"refused ({type(e).__name__})"
print(json.dumps({"escapes": escapes, "checks": checks}))
