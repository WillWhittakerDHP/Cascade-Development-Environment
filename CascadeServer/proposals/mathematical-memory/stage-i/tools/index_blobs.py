import json, subprocess, sys, pickle, os
sys.path.insert(0, os.path.dirname(__file__)); import leanx
D = sys.argv[1]; REPO = sys.argv[2]
objs = [l.split(" ", 1) for l in open(f"{D}/leanobjs.txt").read().split("\n") if " " in l]
out = {}
p = subprocess.Popen(["git", "-C", REPO, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
for sha, path in objs:
    p.stdin.write((sha + "\n").encode()); p.stdin.flush()
    hdr = p.stdout.readline().split()
    size = int(hdr[2]); data = p.stdout.read(size); p.stdout.read(1)
    try:
        out[sha] = {"path": path, **leanx.extract(data.decode("utf-8", "replace"))}
    except Exception as e:
        out[sha] = {"path": path, "error": str(e), "decls": [], "imports": []}
# adopted
for tag in ("v1.0.1", "v1.0.0"):
    root = f"{D}/cascade"
    subprocess.run(["git", "-C", root, "checkout", "-q", tag], check=True)
    ad = {}
    for dp, dn, fn in os.walk(f"{root}/NATIVE/LEAN"):
        if ".lake" in dp: continue
        for f in fn:
            if f.endswith(".lean"):
                fp = os.path.join(dp, f); rel = os.path.relpath(fp, root)
                ad[rel] = leanx.extract(open(fp, encoding="utf-8", errors="replace").read())
    pickle.dump(ad, open(f"{D}/adopted_{tag}.pkl", "wb"))
    print(tag, len(ad), sum(len(v["decls"]) for v in ad.values()))
pickle.dump(out, open(f"{D}/blobs.pkl", "wb"))
print("blobs", len(out), sum(len(v["decls"]) for v in out.values()))
