import json, sys, time, urllib.request, concurrent.futures as F, os
D = sys.argv[1]
cit = json.load(open(f"{D}/cit.json"))["cards"]
ids = [k for k, v in cit.items() if v]
out = f"{D}/sources.jsonl"
done = set()
if os.path.exists(out):
    for l in open(out):
        try: done.add(json.loads(l)["id"])
        except Exception: pass
def get(i):
    body = json.dumps({"id": i, "section": "sources", "commission": "CE-25", "participant_id": "lead"}).encode()
    for a in range(4):
        try:
            r = urllib.request.urlopen(urllib.request.Request("https://api.cascadelab.dev/api/v1/research_get", body, {"content-type": "application/json"}), timeout=60)
            j = json.load(r)
            if j.get("ok"): return {"id": i, **j["result"]}
            err = j
        except Exception as e:
            err = str(e)
        time.sleep(2 * (a + 1))
    return {"id": i, "error": str(err)[:300]}
with open(out, "a") as fh, F.ThreadPoolExecutor(4) as ex:
    for r in ex.map(get, [i for i in ids if i not in done]):
        fh.write(json.dumps(r) + "\n"); fh.flush()
print("done", len(ids))
