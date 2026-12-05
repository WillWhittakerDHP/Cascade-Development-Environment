"""Run `lake ARGS…` in the current directory and record its cost.  run_lake.py RESULT.json ARG…

Writes RESULT.json: argv, exit, wall_s, cpu_user_s/cpu_sys_s (all descendants), max_rss_mib (the largest single
descendant process, from getrusage), cgroup_peak_mib (this unit's memory.peak: anonymous memory plus page cache,
so an upper bound), started/finished (UTC), and the last 40 lines of output (the output itself goes to the unit's log).
"""
import json, os, resource, subprocess, sys, time
from pathlib import Path


def cgroup_peak():
    try:
        rel = Path("/proc/self/cgroup").read_text().strip().split("::", 1)[1]
        return round(int(Path("/sys/fs/cgroup" + rel + "/memory.peak").read_text()) / 2**20)
    except Exception as e:  # memory.peak needs Linux 5.19+
        return f"unavailable: {e}"


out, args = Path(sys.argv[1]), sys.argv[2:]
started, t0 = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), time.monotonic()
tail = []
p = subprocess.Popen(["lake", *args], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
for line in p.stdout:
    sys.stdout.write(line); sys.stdout.flush()
    tail = (tail + [line.rstrip("\n")])[-40:]
rc = p.wait()
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
res = {"argv": ["lake", *args], "cwd": os.getcwd(), "exit": rc, "started": started,
       "finished": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "wall_s": round(time.monotonic() - t0, 1),
       "cpu_user_s": round(ru.ru_utime, 1), "cpu_sys_s": round(ru.ru_stime, 1),
       "max_rss_mib": round(ru.ru_maxrss / 1024), "cgroup_peak_mib": cgroup_peak(), "tail": tail}
out.write_text(json.dumps(res, indent=1) + "\n")
sys.exit(rc)
