"""lean_check's result without what the reader did not ask about: the files named (and, with connected=true, their
importers) in full but each message once, and imported modules that passed as a count. Nothing is judged here: `ok` and
every field kept are the check's own, and a report or a row of any other form is given as it is."""

SAID = "RESEARCH_AXIOMS:"                       # the admission audit's own line, already read into `axioms`
KEEP = ("path", "module", "sha256", "ok", "axioms", "replay", "forbidden_axioms")


def once(items):
    out = []
    for x in items:
        if x not in out:
            out.append(x)
    return out


def known(r):
    return (isinstance(r, dict) and isinstance(r.get("path"), str) and isinstance(r.get("ok"), bool)
            and all(isinstance(r.get(k), list) for k in ("diagnostics", "errors", "warnings"))
            and isinstance(r.get("axiom_audit", {}), dict) and isinstance(r.get("axiom_audit", {}).get("diagnostics", []), list))


def row(r):
    said = [*r["diagnostics"], *r.get("axiom_audit", {}).get("diagnostics", [])]
    rest = [d for d in said if d not in r["errors"] and d not in r["warnings"]
            and not (isinstance(d, dict) and str(d.get("data", "")).startswith(SAID))]
    out = {k: r[k] for k in KEEP if k in r}
    for name, items in (("errors", r["errors"]), ("warnings", r["warnings"]), ("messages", rest)):
        if items:
            out[name] = once(items)
    return out


def brief(result):
    """The result of a finished check, reduced; the same object when its form is not the one known here."""
    report = result.get("report") if isinstance(result, dict) else None
    if not isinstance(report, dict) or not isinstance(report.get("ok"), bool) or not isinstance(report.get("modules"), list):
        return result
    modules, passed = [], {}
    for m in report["modules"]:
        if not isinstance(m, dict) or not isinstance(m.get("rows"), list) or not isinstance(m.get("entry_point"), str):
            return result
        rows, failed = [], False
        for r in m["rows"]:
            if known(r) and r["ok"] and r["path"] != m["entry_point"]:
                passed[r["path"]] = len(once(r["warnings"]))
            elif known(r):
                rows.append(row(r)); failed = failed or bool(r["errors"])
            elif failed and isinstance(r, dict) and set(r) == {"entry_point", "refused"}:
                rows.append({**r, "refused": str(r["refused"]).split("\n", 1)[0]})      # the rest is the errors above
            else:
                rows.append(r)
        modules.append({**m, "rows": rows})
    if modules == report["modules"]:
        return result                       # nothing was left out
    return {**result, "report": {**report, "modules": modules, "left_out": {
        "imported_modules_passed": len(passed), "warnings_in_them": sum(passed.values()),
        "what": "imported modules that passed, and repeats of a message; detail=\"full\" with this check_id gives the whole "
                "report while the check is retained, and starts nothing"}}}
