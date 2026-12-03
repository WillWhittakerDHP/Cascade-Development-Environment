"""The capability index: one entry per advertised instrument.  `cascadelab capabilities` renders it;
`tests/run_tests.py` executes every `example` and checks `expect` (so the index cannot drift from code).

Fields: purpose, name, entry (runnable), example (shell, from the Lab root, after `export
CASCADELAB_WORK=...`), expect (substring of stdout), needs (python|lean), inputs/outputs, versions,
independent (alternative method), bound (cost/limit), lean_boundary, limits.
"""
from . import LAB_ID, foundation

# "N" in this index names the NATIVE source of whichever foundation is selected (VERSIONS.json adopted by default;
# `cascadelab --foundation ID`).  The versions string below is filled from that selection.
_F = foundation.current()
N = f"exact {_F['id']} ({_F['archive_sha256'][:8]}…), Lean 4.35.0, Mathlib 56a00585…"

CAPABILITIES = [
    {"purpose": "setup", "name": "One-command start (N + Lean + Mathlib via CascadeRuntime)", "entry": "bin/cascadelab up [--bundle DIR] [--network] [--minimal]",
     "example": None, "expect": None, "needs": "python",
     "inputs": "the selected foundation's archive (VERSIONS.json; standalone: INPUTS/ N archive); a CascadeRuntime kit (../CascadeRuntime or $CASCADE_RUNTIME_KIT); its bundles or --network",
     "outputs": "verified scratch N, verified toolchain, restored caches, readiness report (exit 0 = ready)",
     "versions": "CascadeRuntime 1.0.0 (separately versioned)", "independent": "-", "bound": "offline from bundles ≈2.5 min, 12 GB peak (full); ≈45 s, 5.3 GB (--minimal)",
     "lean_boundary": "cached oleans are accepted by Lake's trace check; N's proofs are not re-checked unless `cascade-runtime provision --fresh` or `verify --replay`",
     "limits": "Linux x86_64, glibc ≥ 2.17; --minimal cannot import Mathlib modules outside N's closure until expanded (same command without --minimal)"},
    {"purpose": "execute", "name": "N native CLI (polar/which)", "entry": "bin/cascadelab ask FILE.json [--strict|--reference]",
     "example": "bin/cascadelab ask tests/fixtures/book1_small.json", "expect": '"class": "answer"', "needs": "lean",
     "inputs": "N CLI JSON (N Cascade/Json.lean)", "outputs": "per query: answer+route | refusal (invalid/allDeclined, every route+reason) | parser_boundary | reference outcome; exec class; fatal file error",
     "versions": N, "independent": "book1 oracle", "bound": "N policy allowances; per-file process",
     "lean_boundary": "compiled N executable; answers carry N's soundness theorems (ask_sound_polar/which) for the PARSED input; the JSON adapter itself is unverified syntax",
     "limits": "polar and which only; other settings via Lean adapters; a bad file aborts the N driver (run files separately)"},
    {"purpose": "challenge", "name": "Book I independent oracle (N's parser is the authority)", "entry": "bin/cascadelab oracle FILE.json [--unvalidated]",
     "example": "bin/cascadelab oracle tests/fixtures/book1_small.json", "expect": '"native_authority": "accepted"', "needs": "lean",
     "inputs": "N CLI JSON", "outputs": "polar outcome+possible+witness refs; which status per description; invalid class; resource cap",
     "versions": "semantics transcribed from N Semantics.lean/Which.lean/Pipeline.lean", "independent": "N closure/search routes",
     "bound": "max_worlds (default 2e6; product of reference choices × 2^bits)", "lean_boundary": "none (Python); not an authority",
     "limits": "only queries N's own parser ACCEPTED are evaluated (others: not_evaluated + N's message, exit 4); `--unvalidated` skips N and labels every reply unvalidated (exploration only, never an answer about N's input); reduction argument for unread bits is argued, not proved; no requests/stand-ins/joint/etc.  NO KERNEL ROUTE for Book I polar/which: `Cascade.ask` on Book I inputs is not kernel-reducible (decide/rfl fail; observed CL-01) — #eval/#guard are compiled evaluation, not proof; prove semantic facts from N definitions instead"},
    {"purpose": "compare", "name": "Book I differential + representation changes", "entry": "bin/cascadelab book1-diff --small-seeds S... --files F... --transforms T:SEED... [--rows OUT.jsonl] [--modes default,strict]",
     "example": "bin/cascadelab book1-diff --small-seeds 1 2 --fuzz 0:20 --transforms relabel_bearers:1 permute_descriptions:2", "expect": '"failing": []', "needs": "lean",
     "inputs": "documents or seeds; transforms NAME:SEED or NAME:map:OLD=NEW,... (explicit maps checked injective)", "outputs": "run_dir/report.json: full-field comparisons with projection log, exact cmd/cwd; transform invariance with routes; --rows: one flat JSON row per (document, query, mode) — N answer/route/refusal/policy, oracle outcome/possible/witnesses, native authority, comparison status",
     "versions": N, "independent": "oracle vs N; transforms vs base", "bound": "oracle cap", "lean_boundary": "N compiled CLI",
     "limits": "transform expectations argued from semantics (not N theorems); route/cost may change"},
    {"purpose": "construct", "name": "Book I seeded generators", "entry": "bin/cascadelab gen local|house|small OUT.json [--seed ...]",
     "example": "bin/cascadelab gen small /tmp/cl_gen.json --seed 3", "expect": '"wrote"', "needs": "python",
     "inputs": "parameters/seed", "outputs": "N JSON + .meta.json (generator, args)", "versions": "ported gen_scale.py (planted families, pigeonhole, coupled houses)",
     "independent": "-", "bound": "-", "lean_boundary": "-", "limits": "generated experiments, never case-bank draws"},
    {"purpose": "construct", "name": "Full-grammar Book I fuzz generator (independent of the oracle)", "entry": "bin/cascadelab book1-diff --fuzz SEED0:COUNT",
     "example": "bin/cascadelab book1-diff --fuzz 100:10", "expect": '"failing": []', "needs": "lean",
     "inputs": "seed range", "outputs": "N vs oracle on documents covering every operator, policy, nested laws, which, invalid inputs",
     "versions": "contributed by the CL-01 critic", "independent": "does not use the oracle (unlike scale.local)", "bound": "oracle max_worlds",
     "lean_boundary": "N compiled CLI", "limits": "small sizes (≤6 blobs, ≤3 descriptions); generated experiments only"},
    {"purpose": "vary", "name": "Legacy Book I case converter", "entry": "bin/cascadelab legacy-convert OLD.json NEW.json [--budget-as-allowance]",
     "example": "bin/cascadelab legacy-convert tests/fixtures/legacy_c10_budget.json /tmp/cl_conv.json", "expect": "moved_to_sidecar", "needs": "python",
     "inputs": "old schema (budget, expect)", "outputs": "N JSON + translation log + sidecar expectations", "versions": "-",
     "independent": "-", "bound": "-", "lean_boundary": "-", "limits": "old budget ≠ N allowance; mapping only on request"},
    {"purpose": "execute", "name": "Relational setting via Lean (+kernel check)", "entry": "bin/cascadelab relational SPEC.json [--kernel] [--entry askWith|setting]",
     "example": "bin/cascadelab relational examples/relational_implication.json --kernel", "expect": '"kernel_checked"', "needs": "lean",
     "inputs": "relational spec (interval or listed family, constraints, polar question)", "outputs": "N full reply (verdict, route | refusal reasons); independent enumeration field + witnesses; comparison; kernel status + axioms",
     "versions": N, "independent": "finite.relational enumeration", "bound": "N open-tuple allowance (default 16); Python cap 2^20 members",
     "lean_boundary": "--kernel: theorem `q.verdict family.denote = v` proved by decide +kernel on the reply and Cascade.askWith_sound_relational; axioms printed; sorryAx = failure",
     "limits": "polar questions of the relational setting only; entries: askWith (policy with the spec allowance), ask (Cascade.ask, default policy, allowance must be 16), setting; `lean.relational.kernel_snippet` gives the kernel pattern for hand-written files"},
    {"purpose": "challenge", "name": "Relational family enumeration", "entry": "bin/cascadelab relational SPEC.json --no-lean",
     "example": "bin/cascadelab relational examples/relational_implication.json --no-lean", "expect": '"determined"', "needs": "python",
     "inputs": "relational spec", "outputs": "answer field, member count, witness members", "versions": "from N Language/Basic.lean, Table.lean definitions",
     "independent": "N listed/extremal/implication/enumerated routes", "bound": "2^open tuples ≤ 2^20", "lean_boundary": "none",
     "limits": "independent in SEMANTICS, not in ENCODING: it reads the same spec as N, so a wrong encoding of a reading is reproduced by both — check encodings with a structurally different method; specs are validated (naturals only, no coercion)"},
    {"purpose": "search", "name": "Update systems: words vs pairs vs descent", "entry": "bin/cascadelab history [--system F | --seed S --states n --labels k] --obs trace,final_key,each_key",
     "example": "bin/cascadelab history --seed 7 --states 4", "expect": '"agree": true', "needs": "python",
     "inputs": "partial deterministic labelled system + key map (+ optional separate grouping map)", "outputs": "per observation notion: equal-key classes agree?, shortest distinguishing word, descent test, method agreement; Python: key_classes_agree(group=…), coarsest_partition (Moore refinement)",
     "versions": "-", "independent": "three methods (enumeration, product BFS, one-step descent)", "bound": "words ≤ 2e5 (flag if below |S|^2)",
     "lean_boundary": "none directly; finite.history.listed_spec_from_runs encodes candidate runs for the relational adapter (one table PER RUN — not per distinct state; choose the encoding your claim needs)",
     "limits": "generic finite instrument; no Book III semantics adopted"},
    {"purpose": "execute", "name": "Lean client runner", "entry": "bin/cascadelab lean FILE.lean",
     "example": "bin/cascadelab lean tests/fixtures/client_smoke.lean", "expect": '"exec_class": "ok"', "needs": "lean",
     "inputs": "any Lean file importing N modules by name (e.g. `import Organization.Correspondence`, `import Cascade.Sufficiency`), kept outside N", "outputs": "exec class, LAB json lines, errors; axioms per declaration from a separate Lab-controlled check (CL-03)", "versions": N,
     "independent": "-", "bound": "timeout", "lean_boundary": "elaboration/kernel of the given file", "limits": "-"},
    {"purpose": "audit", "name": "N byte verification", "entry": "bin/cascadelab verify-n", "example": "bin/cascadelab verify-n", "expect": f'"checked": {_F["native_files"]}',
     "needs": "python", "inputs": "scratch source of the selected foundation", "outputs": f"{_F['native_files']} files vs its exact manifest", "versions": N, "independent": "-", "bound": "-",
     "lean_boundary": "-", "limits": "bytes only"},
    {"purpose": "audit", "name": "N README checks (Lab smoke, not closeout)", "entry": "python3 -c 'from cascadelab import nchecks; nchecks.run_all()'",
     "example": None, "expect": None, "needs": "lean", "inputs": "built scratch N", "outputs": "per check exit/time; controls must fail",
     "versions": N, "independent": "-", "bound": "~10 min", "lean_boundary": "elaboration of N tests/controls",
     "limits": "controls checked by exit status only; NOT the qualified N closeout rerun"},
    {"purpose": "audit", "name": "Lab source manifest / mutation detection", "entry": "bin/cascadelab verify-lab", "example": "bin/cascadelab verify-lab",
     "expect": '"ok": true', "needs": "python", "inputs": "Lab tree", "outputs": "changed/missing files vs MANIFEST.sha256", "versions": LAB_ID,
     "independent": "-", "bound": "-", "lean_boundary": "-", "limits": "-"},
    {"purpose": "case bank", "name": "Gen 9 working copy + ledger (original sampler)", "entry": "bin/cascadelab bank init|selftest|import-history|prereg|select|open-batch|close-batch|status WD [ARG]",
     "example": "D=$(mktemp -d) && bin/cascadelab bank init-synthetic $D/wd >/dev/null && bin/cascadelab bank status $D/wd", "expect": '"original_unchanged": true', "needs": "python",
     "inputs": "exact companion archive; partial known history", "outputs": "WD/original (read-only), WD/working/collection.json, WD/LEDGER.json",
     "versions": "collection 99b12c53…, sampler 9f354e50…", "independent": "-", "bound": "-", "lean_boundary": "-",
     "limits": "never reads narratives; exploratory-only while D1/D2/D3 and Mac ledger unresolved; no unseen/fresh claims"},
    {"purpose": "case bank", "name": "Portable ledger: snapshot, restore, branch, reconcile (CL-03)",
     "entry": "bin/cascadelab bank export WD OUT.json · restore SNAP NEWWD [--trust HEAD] · branch SNAP NEWWD --branch NAME · reconcile WD BRANCH.json · validate-snapshot SNAP · checkpoint WD",
     "example": "D=$(mktemp -d) && bin/cascadelab bank init-synthetic $D/a >/dev/null && bin/cascadelab bank export $D/a $D/s.json >/dev/null && bin/cascadelab bank validate-snapshot $D/s.json",
     "expect": '"ok": true', "needs": "python",
     "inputs": "a bank working directory (schema CASCADELAB-BANK-LEDGER-2) + the exact bank archive",
     "outputs": "one small JSON snapshot (hash-chained ledger, non-narrative collection delta, preregistration bytes, protected-artifact digests); restore reproduces the collection byte for byte",
     "versions": "collection 99b12c53…, sampler 9f354e50… (unchanged); snapshot schema CASCADELAB-BANK-SNAPSHOT-1",
     "independent": "-", "bound": "real snapshot ≈ 70 KB; restore ≈ 1 s", "lean_boundary": "-",
     "limits": "one authoritative writable ledger per commission; a branch is not a head until reconciled; reconcile flags duplicate families and collisions but cannot certify mutual exclusion; a fully re-hashed forgery is detected only against a checkpoint recorded elsewhere (--trust)"},
    {"purpose": "case bank", "name": "Independent draws by role; reader packets; record-first; history evidence (CL-03)",
     "entry": "bin/cascadelab bank rule WD --families 5 --seed S · prereg (role, participant_id, purpose, repair_of) · reader-packet WD BATCH --questions Q --participant P --out DIR · record WD BATCH --kind reading|formalization|… --participant P --file F · history-from-collection · history-evidence · review-retirement",
     "example": "D=$(mktemp -d) && bin/cascadelab bank init-synthetic $D/a >/dev/null && bin/cascadelab bank rule $D/a --families 3 --seed demo",
     "expect": '"slots"', "needs": "python",
     "inputs": "metadata index (sampler `index`, no descriptions); opened batch stage; questions JSON",
     "outputs": "stratified slot rules; packets with only id/original hash/original text + neutral questions; chained record digests; status per batch with role/participant/record-first",
     "versions": "-", "independent": "each role draws its own families through the original sampler", "bound": "-", "lean_boundary": "-",
     "limits": "the Lab cannot judge whether questions are neutral or a reading faithful; record-first is an ordering check of frozen records only"},
    {"purpose": "search", "name": "Source-bound directory of earlier mathematics (CL-03)",
     "entry": "bin/cascadelab dir build|check|find TERM|show NAME|module MOD|uses NAME|used-by NAME|cites TOKEN [--limit N] [--index DIR] [--allow-stale]",
     "example": "bin/cascadelab dir show Organization.Correspondence.cback_graph_iff --source-lines 3",
     "expect": '"typeHash"', "needs": "lean",
     "inputs": "verified N (or a later assembly with its own source identity) + its compiled build",
     "outputs": "$CASCADELAB_WORK/directory/<assembly>-<digest>/: declarations (name, kind, module, type, location, docstring line, DIRECT type/value references), modules (role, imports, book chapters), book citations; bounded JSON lookups",
     "versions": N + "; N's DeclMap.lean, modules.toml, docslib/gen_docs executed from verified bytes",
     "independent": "Lab DeclTrace cross-checked against N's DeclMap (0 disagreements); N's INDEX.md recomputed by N's own rule",
     "bound": "build ≈ 2 min; lookups < 2 s", "lean_boundary": "references read from compiled terms (direct, not transitive; not an axiom audit)",
     "limits": "a string hit is a lead, an import is not inheritance, a miss is not absence; stale indexes refused; same-name declarations of different assemblies reported as CONFLICT, never merged"},
    {"purpose": "audit", "name": "Inheritance traces (identity, not truth) (CL-03)", "entry": "bin/cascadelab trace validate|render FILE [--run] · trace template",
     "example": "bin/cascadelab trace template", "expect": "CASCADELAB-INHERITANCE-TRACE-1", "needs": "python",
     "inputs": "trace JSON (later claim + source digest, prior declarations + typeHash, relation, premises, limits, status, evidence, next discriminator)",
     "outputs": "validation: identities checked, errors (stale citations, missing declarations, unsupported checked status), Markdown rendering",
     "versions": "schema CASCADELAB-INHERITANCE-TRACE-1", "independent": "-", "bound": "-",
     "lean_boundary": "checked_theorem/counterexample need an indexed Lean declaration whose compiled term references every prior declaration, or a lean_file run here without sorryAx",
     "limits": "mechanical validation never establishes mathematical truth; optional records, not a mandatory form"},
]


def render():
    lines = [f"# {LAB_ID} — capability index (generated by `bin/cascadelab capabilities`)", "",
             "Every example below is executed by `bin/cascadelab selftest [--lean]` (exit status 0 and the expected",
             "output substring are both required).  CLI exit codes: 0 ok/agree · 1 disagreement or failing check ·",
             "2 execution failed or unperformed · 3 bank refusal/sampler failure, stale index · 4 invalid spec, not found.",
             "Paths in `entry`/`example` are relative to the Lab root (`cd CascadeLab` in the shared repository).", ""]
    for c in CAPABILITIES:
        lines += [f"## [{c['purpose']}] {c['name']}", f"- entry: `{c['entry']}`"]
        if c.get("example"):
            lines.append(f"- example: `{c['example']}`  → output contains `{c['expect']}`" if c["expect"] else f"- example: `{c['example']}`")
        for k in ("needs", "inputs", "outputs", "versions", "independent", "bound", "lean_boundary", "limits"):
            lines.append(f"- {k}: {c[k]}")
        lines.append("")
    return "\n".join(lines)
