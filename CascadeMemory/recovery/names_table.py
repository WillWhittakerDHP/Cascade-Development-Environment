"""The tables of the names stage (CE-35, design §13): referents, the names to look for, how a path is classed,
which words are suspected of naming two things, and the decisions the findings feed.

Data only. Every row cites what it rests on: `DESIGN` is CascadeServer/proposals/mathematical-memory/DESIGN.md on the
branch design/mathematical-memory, §13 ("Naming and versioning"); other citations are files of this repository, whose
line numbers names.py finds afresh on every run. Nothing here renames anything: these are the things a reader needs to
see together before deciding."""

DESIGN = "DESIGN §13"
DESIGN_PATH = "CascadeServer/proposals/mathematical-memory/DESIGN.md"
DESIGN_REF = "design/mathematical-memory"

# The recovery map's own code names every spelling by construction, so it is never counted as a consumer.
EXCLUDE_PREFIXES = ("CascadeMemory/recovery/",)

# ---------------------------------------------------------------------------------------------------------------
# Referents: the things §13 says to name before changing the names. `group` is the decision a finding feeds.

REFERENTS = [
    {"id": "cascade", "title": "Cascade: the mathematical system and its adopted Lean releases",
     "working": "Cascade", "group": "names:cascade",
     "design": f"{DESIGN} table row 1: keep release identity distinct from the environment and the evolving "
               "research corpus"},
    {"id": "environment", "title": "The development environment as a whole",
     "working": "CascadeDev", "group": "names:cascadedev",
     "design": f"{DESIGN} table row 2: decide whether the repository slug, public links and local paths need to "
               "change at all"},
    {"id": "research-store", "title": "Research memory: the store of records and its service",
     "working": "MemoryDeck (proposed when the subject was CascadeResearch)", "group": "names:memorydeck",
     "design": f"{DESIGN} table row 3: distinguish the store, the maintained mathematics and the inherited deck "
               "during transition"},
    {"id": "maintained-accounts", "title": "Research memory: the maintained accounts (subjects) and their corpus Lean",
     "working": "MemoryDeck? (the maintained accounts now live in CascadeMemory)", "group": "names:memorydeck",
     "design": f"{DESIGN} table row 3: decide what the name denotes after conversion"},
    {"id": "inherited-deck", "title": "Research memory: the inherited deck of cards",
     "working": "the deck (inherited)", "group": "names:memorydeck",
     "design": f"{DESIGN} table row 3: the old deck, beside which the maintained accounts now live"},
    {"id": "laboratory", "title": "Experimental and implementation facilities (the instrument package)",
     "working": "Laboratory; ToolBox (track 1, now Toy Box); Bench (track 2, implementation trials)",
     "group": "names:laboratory",
     "design": f"{DESIGN} table row 4: current CascadeLab; check existing commands, package and receipt names "
               "separately"},
    {"id": "library", "title": "External literature and its connections to Cascade",
     "working": "Library", "group": "names:library",
     "design": f"{DESIGN} table row 5: retain Library; drop redundant Cascade prefixes in the user-facing vocabulary"},
    {"id": "site", "title": "Website: card atlas, lessons, slides and books",
     "working": "Atlas or Lessons (umbrella left open)", "group": "names:site",
     "design": f"{DESIGN} table row 6: decide which labels help readers navigate one site; avoid a separate "
               "top-level identity for every presentation"},
    {"id": "runtime", "title": "Runtime: the provisioning package and its bundles",
     "working": "descriptive technical names", "group": "names:runtime",
     "design": f"{DESIGN} table row 7: CascadeRuntime still has a registry entry and setup dependencies"},
    {"id": "server", "title": "Server infrastructure: gateway, connectors, services, deploy",
     "working": "descriptive technical names", "group": "names:runtime",
     "design": f"{DESIGN} table row 7: identify what actually runs, what the server provides and what can be "
               "retired before removing any name or code"},
    {"id": "outside-13", "title": "Names in use that no §13 row covers",
     "working": "(none)", "group": "names:unplaced",
     "design": f"{DESIGN} has no row: found by scanning"},
]

# ---------------------------------------------------------------------------------------------------------------
# Names. (id, referent, spelling shown, regex, flags) ; flags: "p" proposed in §13 (not yet a name in use),
# "s" subset of another name's matches (shown, never added to a total), "i" prose whose sense the scan cannot tell.
# Boundaries are written out because one spelling is often the head of another (CascadeLab / CascadeLabCompare,
# cascadelab / cascadelab.dev, Cascade_Lab / mcp__Cascade_Lab__).

W = r"[A-Za-z0-9_]"
NAMES = [
    # -- Cascade, the mathematics
    ("cascade.lean-root", "cascade", "Cascade.* (Lean module and namespace root)", r"(?<![\w./])Cascade\.[A-Z]\w*", ""),
    ("cascade.repo", "cascade", "WillWhittakerDHP/Cascade (repository)", r"WillWhittakerDHP/Cascade(?![\w-])", ""),
    ("cascade.release-phrase", "cascade", "Cascade <version> (release named in prose)", r"\bCascade \d+\.\d+\.\d+", ""),
    ("cascade.word", "cascade", "Cascade (bare word)", r"(?<![\w/.-])Cascade(?!\w|[-_.][A-Za-z]| (?:Lab|Ops)\b)", "i"),
    # -- the environment as a whole
    ("env.slug", "environment", "Cascade-Development-Environment (repository slug, links, paths)",
     r"Cascade-Development-Environment", ""),
    ("env.slug-lower", "environment", "cascade-development-environment (lower-case slug)",
     r"(?<![\w-])cascade-development-environment", ""),
    ("env.vars", "environment", "CASCADE_* (environment variables)", r"(?<![\w-])CASCADE_[A-Z0-9_]+", ""),
    ("env.home", "environment", "~/.cascade (home of sessions and data)", r"(?<![\w-])\.cascade(?![\w.-])", ""),
    ("env.schema", "environment", "CASCADE-ENV-VERSIONS (registry schema id)", r"CASCADE-ENV-VERSIONS-\d+", ""),
    ("env.prose", "environment", "development environment (prose)", r"(?i)\bdevelopment environment\b", "i"),
    ("env.cascadedev", "environment", "CascadeDev", r"(?<![\w-])CascadeDev(?!\w)", "p"),
    # -- research memory: the store
    ("store.cascaderesearch", "research-store", "CascadeResearch", r"(?<![\w-])CascadeResearch(?!\w)", ""),
    ("store.prose", "research-store", "research memory (prose)", r"(?i)\bresearch memory\b", ""),
    ("store.repo", "research-store", "Cascade-Research-Memory (private repository)", r"Cascade-Research-Memory", ""),
    ("store.branch", "research-store", "research-memory (branch)", r"(?<![\w-])research-memory(?![\w-])", ""),
    ("store.service", "research-store", "cascade-research (service, user, unit)",
     r"(?<![\w-])cascade-research(?![\w-])", ""),
    ("store.service-variants", "research-store", "cascade-research-* (editions, pilot)",
     r"(?<![\w-])cascade-research-[a-z][a-z-]*", ""),
    ("store.module", "research-store", "cascade_research_service (Python module)", r"\bcascade_research_service\b", ""),
    ("store.trailers", "research-store", "Cascade-Research-* (commit trailers)",
     r"\bCascade-Research-(?!Memory)[A-Z][A-Za-z]+", ""),
    ("store.server-dir", "research-store", "CascadeServer/research (service code)", r"CascadeServer/research\b", ""),
    ("store.memorydeck", "research-store", "MemoryDeck", r"(?<![\w-])MemoryDeck(?!\w)", "p"),
    # -- research memory: the maintained accounts
    ("maint.cascadememory", "maintained-accounts", "CascadeMemory (directory and Lean module root)",
     r"(?<![\w-])CascadeMemory(?!\w)", ""),
    ("maint.lean-modules", "maintained-accounts", "CascadeMemory.Corpus / .Inherited (Lean module paths)",
     r"(?<![\w-])CascadeMemory\.[A-Z]\w*", "s"),
    ("maint.corpus-namespace", "maintained-accounts", "Corpus.* (Lean namespace of the maintained Lean)",
     r"(?<![\w./])Corpus\.[A-Z]\w*", ""),
    ("maint.prose-subjects", "maintained-accounts", "maintained subject(s) / maintained account(s) (prose)",
     r"(?i)\bmaintained (?:subjects?|accounts?)\b", ""),
    ("maint.prose-corpus", "maintained-accounts", "research corpus (prose and view status)",
     r"(?i)\bresearch corpus\b", ""),
    ("maint.prose-mathmem", "maintained-accounts", "mathematical memory (prose)", r"(?i)\bmathematical memory\b", ""),
    ("maint.tool", "maintained-accounts", "memory.py (the tool)", r"(?<![\w-])memory\.py\b", ""),
    ("maint.formats", "maintained-accounts", "MEMORY-*-n (file format ids)", r"\bMEMORY-[A-Z]+-\d+\b", ""),
    ("maint.field", "maintained-accounts", "`maintained` (the retrieval field)", r"[`\"']maintained[`\"']", ""),
    ("maint.card-index", "maintained-accounts", "cards.json / cards.md (card index of the subjects)",
     r"(?<![\w-])cards\.(?:json|md)\b", ""),
    ("maint.former-path", "maintained-accounts", "Research/Memory (the tree's path before CE-30)",
     r"(?<![\w/])Research/Memory\b", ""),
    # -- research memory: the inherited deck
    ("deck.word", "inherited-deck", "deck (the word)", r"(?i)(?<![\w-])decks?(?![\w-])", "i"),
    ("deck.cards", "inherited-deck", "card(s) (the word)", r"(?i)(?<![\w.-])cards?(?![\w.-])", "i"),
    ("deck.protocol", "inherited-deck", "ANSWERED-FROM-DECK / deck open (return protocol)",
     r"ANSWERED-FROM-DECK|\bdeck open\b", ""),
    ("deck.register-dir", "inherited-deck", "RESEARCH/ (the earlier register)", r"(?<![\w/])RESEARCH/", ""),
    ("deck.register-branch", "inherited-deck", "research/book-iii (branch of earlier sources)",
     r"research/book-iii\b", ""),
    # -- the Laboratory (instrument package)
    ("lab.cascadelab", "laboratory", "CascadeLab (directory, package name, receipts)",
     r"(?<![\w-])CascadeLab(?!\w)", ""),
    ("lab.derived-lean", "laboratory", "CascadeLab* (generated Lean module names)", r"(?<![\w-])CascadeLab[A-Z]\w*", ""),
    ("lab.python", "laboratory", "cascadelab (Python package and command)", r"(?<![\w.-])cascadelab(?!\w|\.dev)", ""),
    ("lab.schema", "laboratory", "CASCADELAB-* / CASCADELAB_* (schema ids, markers, variables)",
     r"\bCASCADELAB[-_ ][A-Z0-9][A-Z0-9_-]*", ""),
    ("lab.tool", "laboratory", "lab (the MCP tool that runs the package)",
     r"mcp__Cascade_Lab__lab(?![\w])|(?<![\w.])lab\(args|`lab`|`lab [a-z]", ""),
    ("lab.the-lab", "laboratory", "the Lab (prose: package or server, by context)", r"\b[Tt]he Lab\b", "i"),
    ("lab.toybox", "laboratory", "Toy Box / toybox / ToyBox", r"\bToy Box\b|(?<![\w-])[Tt]oy_?[Bb]ox\w*", ""),
    ("lab.toy-command", "laboratory", "cascadelab toy (command)", r"\bcascadelab toy\b|\[\"toy\"", ""),
    ("lab.trials", "laboratory", "implementation trial(s)", r"(?i)\bimplementation trials?\b", ""),
    ("lab.trial-command", "laboratory", "cascadelab trial (command), CascadeLab/trials, TRIAL.json",
     r"\bcascadelab trial\b|CascadeLab/trials\b|\bTRIAL\.json\b", ""),
    ("lab.laboratory", "laboratory", "Laboratory", r"(?<![\w-])Laboratory(?!\w)", "p"),
    ("lab.toolbox", "laboratory", "ToolBox", r"(?<![\w-])ToolBox(?!\w)", "p"),
    ("lab.bench", "laboratory", "Bench", r"(?<![\w-])Bench(?![\w])", "p"),
    # -- the Library
    ("lib.cascadelibrary", "library", "CascadeLibrary", r"(?<![\w-])CascadeLibrary(?!\w)", ""),
    ("lib.word", "library", "Library (capitalised)", r"(?<![\w-])Library(?!\w)", "i"),
    ("lib.service", "library", "cascade-library (service, user, unit, command)", r"(?<![\w-])cascade-library(?![\w-])", ""),
    ("lib.module", "library", "cascade_library_service (Python module)", r"\bcascade_library_service\b", ""),
    ("lib.server-dir", "library", "CascadeServer/library (service code)", r"CascadeServer/library\b", ""),
    ("lib.agent", "library", "cascade-librarian (specialist)", r"(?<![\w-])cascade-librarian(?![\w-])", ""),
    # -- the site
    ("site.lessons-dir", "site", "Lessons/ (directory)", r"(?<![\w/-])Lessons/", ""),
    ("site.lessons-word", "site", "Lessons / lessons (the word)", r"(?<![\w/.-])[Ll]essons(?![\w/-])", "i"),
    ("site.service", "site", "cascade-lessons (service, user, unit, command)", r"(?<![\w-])cascade-lessons(?![\w-])", ""),
    ("site.module", "site", "cascade_lessons_service (Python module)", r"\bcascade_lessons_service\b", ""),
    ("site.atlas-cap", "site", "Atlas (capitalised)", r"(?<![\w/.-])Atlas(?!\w)", ""),
    ("site.atlas-lower", "site", "atlas (branch, module, word)", r"(?<![\w/.-])atlas(?![\w/])", ""),
    ("site.card-atlas", "site", "card atlas (prose)", r"(?i)\bcard atlas\b", "s"),
    ("site.route-atlas", "site", "/atlas/ (route)", r"/atlas(?:/|\*|\b)", ""),
    ("site.route-slides", "site", "/slides/ (route)", r"(?<![\w.])/slides(?:/|\b)", ""),
    ("site.route-books", "site", "/books/ (route)", r"(?<![\w.])/books(?:/|\b)", ""),
    ("site.route-lesson", "site", "/_lesson/ (reader routes)", r"/_lesson/", ""),
    ("site.domain", "site", "cascadelab.dev (root domain: the open site)", r"(?<![\w.-])cascadelab\.dev\b", ""),
    ("site.agent", "site", "cascade-teacher (specialist)", r"(?<![\w-])cascade-teacher(?![\w-])", ""),
    # -- runtime
    ("rt.cascaderuntime", "runtime", "CascadeRuntime (directory and package)", r"(?<![\w-])CascadeRuntime(?!\w)", ""),
    ("rt.command", "runtime", "cascade-runtime (command, release tags)", r"(?<![\w-])cascade-runtime(?!\w)", ""),
    ("rt.python", "runtime", "cascade_runtime* (Python modules)", r"\bcascade_runtime\w*", ""),
    ("rt.lock", "runtime", "RUNTIME_LOCK / runtime lock", r"\bRUNTIME_LOCK\b|(?i:\bruntime lock\b)", ""),
    ("rt.fetch", "runtime", "fetch-runtime.sh (provisioning script)", r"\bfetch-runtime\.sh\b", ""),
    ("rt.word", "runtime", "runtime (the word)", r"(?i)(?<![\w-])runtime(?![\w-])", "i"),
    # -- server
    ("srv.connector-id", "server", "Cascade_Lab (MCP server name)", r"(?<!mcp__)Cascade_Lab(?!__)", ""),
    ("srv.tool-prefix", "server", "mcp__Cascade_Lab__* (tool names as agents list them)", r"mcp__Cascade_Lab__\w+", ""),
    ("srv.connector-name", "server", "Cascade Lab (connector, gateway, git author)", r"\bCascade Lab\b", ""),
    ("srv.ops-connector", "server", "Cascade Ops / Cascade_Ops (connector)", r"\bCascade[ _]Ops\b", ""),
    ("srv.api-host", "server", "api.cascadelab.dev (API host)", r"\bapi\.cascadelab\.dev\b", ""),
    ("srv.ssh-alias", "server", "cascade-lab (SSH alias, git author address)", r"(?<![\w-])cascade-lab(?![\w-])", ""),
    ("srv.cascadeserver", "server", "CascadeServer (directory)", r"(?<![\w-])CascadeServer(?!\w)", ""),
    ("srv.gateway", "server", "cascade-gw / cascade-gateway / cascade_gateway",
     r"(?<![\w-])cascade-gw(?![\w-])|(?<![\w-])cascade-gateway(?![\w-])|\bcascade_gateway\b", ""),
    ("srv.commands", "server", "cascade-admin / -job / -backup / -ops (server commands and users)",
     r"(?<![\w-])cascade-(?:admin|job|backup|ops)(?![\w])", ""),
    ("srv.lab-workspace", "server", "Lab workspace(s) (server workspaces)", r"\bLab workspaces?\b", ""),
    ("srv.lab-branches", "server", "lab/* (branches workspaces publish to)", r"(?<![\w/.-])lab/(?=[a-z0-9*<])", ""),
    ("srv.status-tools", "server", "lab_status / lab_usage (server state tools)", r"\blab_(?:status|usage)\b", ""),
    # -- in use, outside §13
    ("out.bank", "outside-13", "cascade-bank / Cascade-Case-Bank / case bank",
     r"(?<![\w-])cascade-bank(?![\w])|Cascade-Case-Bank|(?i:\bcase bank\b)", ""),
    ("out.agents", "outside-13", "cascade-<specialist> (agent names)",
     r"(?<![\w-])cascade-(?:architect|archivist|banker|critic|formalizer|lexicographer|migration-assistant)(?![\w-])", ""),
    ("out.ledger", "outside-13", "ledger / protected store", r"(?<![\w-])ledger/|(?i:\bprotected store\b)", ""),
]

# MCP tool families found in the gateway's registrations are added as names of the referent given here; a family
# not listed is shown under `outside-13`. `lab` alone is the package's tool; lab_status and lab_usage are the server's.
TOOL_FAMILY_REFERENT = {"research": "research-store", "library": "library", "lesson": "site", "atlas": "site",
                        "ops": "server", "workspace": "server", "release": "server", "job": "server",
                        "bank": "outside-13", "commission": "outside-13", "sweep": "research-store"}

# ---------------------------------------------------------------------------------------------------------------
# How a path is classed. First match wins. standing: immutable (must stay resolvable as written), generated
# (rewritten by a tool from live sources), live (a rename has to edit it). Each immutable rule says why.

RUNBOOK = ".claude/specialists/MIGRATION_RUNBOOK.md"
AGENT = ".claude/agents/cascade-migration-assistant.md"

PATH_RULES = [
    # (regex on the path, category, standing, reason)
    (r"^COMMISSIONS/", "history:commissions", "immutable",
     f"{RUNBOOK} Routine 1 step 5: COMMISSIONS/, RESEARCH/ and sources/ are historical, never rewritten"),
    (r"^RESEARCH/", "history:register", "immutable",
     "CLAUDE.md: the register files under RESEARCH/ are the earlier register, kept unchanged as history"),
    (r"^sources/", "history:sources", "immutable",
     "VERSIONS.json note: registered identities are never edited in place"),
    (r"^CascadeLab/receipts/", "receipt", "immutable", f"{RUNBOOK} Routine 3 Docs: never rewrite historical receipts"),
    (r"^CascadeLab/contracts/snapshots/", "receipt", "immutable", "contract snapshots are compared across builds as taken"),
    (r"^CascadeLab/INPUTS/", "receipt", "immutable", "registered inputs, pinned by digest in VERSIONS.json"),
    (r"^CascadeLab/INVESTIGATIONS/", "history:investigations", "immutable", "records of past investigations"),
    (r"^CascadeRuntime/(locks/|RUNTIME_LOCK\.json$)", "registry-lock", "immutable",
     "VERSIONS.json pins each lock by lock_sha256"),
    (r"^CascadeMemory/Inherited/", "inherited-lean", "immutable",
     "CascadeMemory/README.md layout: unchanged copies of inherited files"),
    (r"^CascadeMemory/subjects/[^/]+/seed\.json$", "inherited-cards", "immutable",
     "CascadeMemory/README.md layout: the inherited cards as pulled from research memory"),
    (r"^CascadeServer/MIGRATION_[^/]*\.md$", "history:migration", "immutable", "a build's recorded evidence in VERSIONS.json"),
    (r"(^|/)CHANGES\.md$", "history:changelog", "immutable", "a changelog records what each version was called"),
    (r"^CascadeServer/proposals/", "history:proposals", "immutable",
     "ENGINEERING.md §8: design proposals stay attached to the change they explain"),
    (r"^\.claude/specialists/TRIALS_", "history:trials", "immutable", "a dated record"),
    (r"^CascadeMemory/subjects/([^/]+/(views/|facts\.json$)|index\.html$|README\.md$|cards\.(json|md)$)", "generated-view",
     "generated", "CascadeMemory/README.md layout: generated by memory.py"),
    (r"^CascadeLab/(CAPABILITIES\.md|MANIFEST\.sha256)$", "generated-view", "generated", "generated by cascadelab; CI fails if it differs"),
    (r"^CascadeRuntime/MANIFEST\.sha256$", "generated-view", "generated", "a manifest of digests"),
    (r"(^|/)(lake-manifest\.json|package-lock\.json)$", "generated-view", "generated", "written by the package manager"),
    (r"^\.github/workflows/|^ci/", "ci", "live", ""),
    (r"^CascadeServer/(deploy|sbin|config)/", "deploy", "live", ""),
    (r"^(VERSIONS\.json|scripts/cascade_versions\.py|scripts/foundation\.py)$", "registry", "live", ""),
    (r"^(\.claude/hooks/|\.claude/settings\.json$|\.mcp\.json$)", "hooks-settings", "live", ""),
    (r"^\.claude/(agents|specialists|skills)/", "agents", "live", ""),
    (r"^(GUIDANCE/|[^/]+\.md$)", "guidance", "live", ""),
    (r"^Lessons/", "lessons", "live", ""),
    (r"(^|/)tests?/|_test\.py$|(^|/)test_[^/]*\.py$|(^|/)e2e[^/]*$", "tests", "live", ""),
    (r"\.lean$|\.lean\.in$", "lean", "live", ""),
    (r"(^|/)(lakefile\.toml|lean-toolchain|pyproject\.toml|setup\.cfg|requirements\.txt|VERSION)$", "package", "live", ""),
    (r"\.py$", "python", "live", ""),
    (r"\.sh$|(^|/)bin/[^/]+$", "shell", "live", ""),
    (r"\.(md|txt|html)$", "docs", "live", ""),
    (r"", "config", "live", ""),
]

# What a coordinated rename has to edit by hand and would break if it missed (hard), versus prose that would
# mislead (soft). Generated and immutable are their own columns.
HARD = ("path", "lean", "lean:import", "lean:namespace", "python", "python:import", "shell", "ci", "deploy", "registry",
        "hooks-settings", "package", "tests", "config", "atlas-branch")
SOFT = ("agents", "guidance", "docs", "lessons")

# ---------------------------------------------------------------------------------------------------------------
# Words suspected of naming two things. Each sense is (label, pattern, path prefixes or None, citation) and is found
# by its own pattern. A collision is reported only on evidence of two senses: two found in the tree, or one found
# and one the design proposes. A citation beginning `proposed:` is a use §13 proposes that is not in the tree yet;
# PROPOSED gives the words of §13 it rests on, which names.py looks for again whenever it reads the design, and a
# proposal no longer there counts for nothing. The pattern of a proposed sense counts whether the proposed
# spelling is already taken. A citation beginning `context:` marks a pattern that is counted and shown as
# evidence and is never a sense of the word: prose that does not say which thing it means, or the thing a
# proposed name would name, where the word itself does not occur.

COLLISIONS = [
    {"word": "Lab", "group": "names:laboratory",
     "question": "One word for the instrument package, for the whole research server and its connector, and for "
                 "server workspaces: does Laboratory name the package only?",
     "senses": [
         ("the instrument package (directory, Python package, command, version in the registry)",
          r"(?<![\w-])CascadeLab(?!\w)|(?<![\w.-])cascadelab(?!\w|\.dev)", None, ""),
         ("the research server as a whole (MCP server, connector, domain, SSH alias, git author)",
          r"Cascade_Lab|\bCascade Lab\b|cascadelab\.dev|(?<![\w-])cascade-lab(?![\w-])", None, ""),
         ("the package's own spelling used for the server (the CascadeLab research server)",
          r"\bCascadeLab (?:research )?server\b", None, "context: the server again, under the package's spelling"),
         ("workspaces on the server and the branches they publish to",
          r"\bLab workspaces?\b|(?<![\w/.-])lab/(?=[a-z0-9*<])", None, ""),
         ("the server's own state tools", r"\blab_(?:status|usage)\b", None,
          "context: the server again; lab_status and lab_usage report on the server, not on the package"),
         ("prose that does not say which (the Lab)", r"\b[Tt]he Lab\b", None,
          "context: not a thing of its own; each use means the package or the server"),
     ]},
    {"word": "Atlas / Lessons", "group": "names:site",
     "question": "Each is found inside the other: the Lessons site serves the atlas, and the atlas branch holds "
                 "lessons. Which is the name of the whole?",
     "senses": [
         ("the card atlas: one map of every memory card", r"(?i)\bcard atlas\b|\batlas_(?:accept|info)\b|/atlas/e/", None, ""),
         ("the atlas as a route of the Lessons site", r"/atlas",
          ("Lessons/", "CascadeServer/lessons/", "CascadeServer/deploy/files/lessons.caddy.tmpl",
           "CascadeServer/deploy/67-lessons.sh"), ""),
         ("lessons kept inside the Atlas tree (branch atlas)", r"^Atlas/lessons/|^Atlas/build_lessons", "@atlas-paths", ""),
         ("Lessons as the site and its service", r"(?<![\w-])cascade-lessons(?![\w-])|(?<![\w/-])Lessons/", None, ""),
         ("Atlas or Lessons as the name of the whole site", r"(?!x)x", None,
          f"proposed: {DESIGN} table row 6 (Will left the umbrella name open)"),
     ]},
    {"word": "Research / RESEARCH / research", "group": "names:memorydeck",
     "question": "Three trees and two branches differ only by case or position; RESEARCH/ and Research/ are one "
                 "directory on a case-insensitive file system.",
     "senses": [
         ("RESEARCH/: the earlier register, kept as history", r"(?<![\w/])RESEARCH/", None, ""),
         ("Research/: a workspace's directory of experimental work (Lean root Research.*, toys, trials, SQL "
          "experiments), where the maintained tree also lived until CE-30",
          r"(?<![\w/])Research/(?=[A-Z`])|\bimport Research\.", None, ""),
         ("CascadeServer/research: the store's service code", r"CascadeServer/research\b", None, ""),
         ("research/book-iii and research-memory: branches", r"research/book-iii\b|(?<![\w-])research-memory(?![\w-])", None, ""),
     ]},
    {"word": "memory", "group": "names:memorydeck",
     "question": "Research memory is the store of cards; CascadeMemory is the maintained accounts; the same word "
                 "is also the job limit. Which does a memory name denote after conversion?",
     "senses": [
         ("the store of records (research memory, CascadeResearch)",
          r"(?i:\bresearch memory\b)|(?<![\w-])CascadeResearch(?!\w)|Cascade-Research-Memory", None, ""),
         ("the maintained accounts (CascadeMemory, memory.py, mathematical memory)",
          r"(?<![\w-])CascadeMemory(?!\w)|(?<![\w-])memory\.py\b|(?i:\bmathematical memory\b)", None, ""),
         ("working memory of a job (limits and failures)",
          r"CASCADE_(?:RELEASE_)?JOB_MEM|(?i:\bjob memory\b|\bout of memory\b|\bmemory cap\b)", None, ""),
         ("MemoryDeck", r"(?<![\w-])MemoryDeck(?!\w)", None,
          f"proposed: {DESIGN} table row 3 (proposed when the subject was called CascadeResearch)"),
     ]},
    {"word": "deck", "group": "names:memorydeck",
     "question": "The deck is the inherited cards, a parsed word of the reuse protocol, and a slide deck of the site.",
     "senses": [
         ("the inherited deck of cards", r"(?i)\b(?:the|card|current|live) deck\b", None, ""),
         ("a parsed field of the reuse return protocol", r"ANSWERED-FROM-DECK|\bdeck open\b|f\[\"deck\"\]|f\.get\(\"deck\"", None, ""),
         ("a slide deck of the lessons", r"(?i)\bslide deck\b|\bnew deck\b", None, ""),
         ("MemoryDeck", r"(?<![\w-])MemoryDeck(?!\w)", None, f"proposed: {DESIGN} table row 3"),
     ]},
    {"word": "Bench", "group": "names:laboratory",
     "question": "Bench is proposed for implementation trials; the adopted foundation already has a BENCH package "
                 "of benchmarks, which the migration runbook pins.",
     "senses": [
         ("the foundation's benchmark package (NATIVE/BENCH, Bench*.lean)",
          r"NATIVE/BENCH\b|(?<![\w-])BENCH/|\bBench\w*\.lean\b", None, ""),
         ("implementation trials, the thing the name is proposed for",
          r"(?i:\bimplementation trials?\b)|\bcascadelab trial\b", None,
          "context: what Bench would name; the word Bench is not used for it anywhere in the tree"),
         ("Bench as the name of track 2", r"(?!x)x", None, f"proposed: {DESIGN} table row 4"),
     ]},
    {"word": "edition", "group": "release:version-policy",
     "question": "§13 speaks of a shared corpus edition and a coordinated CascadeDev edition; edition already "
                 "names a working copy of research memory and a layout of the atlas per memory commit.",
     "senses": [
         ("a working edition of research memory (a commission's store)",
          r"edition:<|store=\"edition|(?i:\bworking editions?\b)|cascade-research-editions?\b|editions\.txt", None, ""),
         ("an atlas edition: one layout per research-memory commit", r"atlas/editions|/atlas/e/", None, ""),
         ("a corpus edition or a CascadeDev edition", r"(?i)\b(?:corpus|CascadeDev) edition\b", None,
          f"proposed: {DESIGN} version policy table, rows 1 and 4"),
     ]},
    {"word": "runtime", "group": "names:runtime",
     "question": "The registry uses runtime for a package with a version and for each foundation's bundle and "
                 "lock; §13 uses it for what actually runs on the server.",
     "senses": [
         ("the CascadeRuntime package and its command", r"(?<![\w-])CascadeRuntime(?!\w)|(?<![\w-])cascade-runtime(?!\w)|\bcascade_runtime\w*", None, ""),
         ("a foundation's runtime lock and bundle", r"\bRUNTIME_LOCK\b|(?i:\bruntime lock\b)|CascadeRuntime/locks/", None, ""),
         ("what actually runs on the server", r"(?!x)x", None, f"proposed: {DESIGN} table row 7 (runtime and server infrastructure)"),
     ]},
    {"word": "Cascade", "group": "names:cascade",
     "question": "Cascade is the adopted mathematics, and the prefix of every part of the environment, including "
                 "a Lean module root (CascadeMemory.*) beside the adopted one (Cascade.*).",
     "senses": [
         ("the adopted mathematics: Lean root Cascade.* and the repository Cascade",
          r"(?<![\w./])Cascade\.[A-Z]\w*|WillWhittakerDHP/Cascade(?![\w-])", None, ""),
         ("research Lean whose module path begins CascadeMemory.*", r"(?<![\w-])CascadeMemory\.[A-Z]\w*", None, ""),
         ("the environment's parts (CascadeLab, CascadeRuntime, CascadeServer, CascadeResearch, CascadeLibrary)",
          r"(?<![\w-])Cascade(?:Lab|Runtime|Server|Research|Library)(?!\w)", None, ""),
         ("a version of the mathematics (Cascade 1.0.1)", r"\bCascade \d+\.\d+\.\d+", None, ""),
         ("a version of a part (CascadeLab 1.18.0, CascadeRuntime 1.1.3)", r"\bCascade(?:Lab|Runtime)[ -]\d+\.\d+\.\d+", None, ""),
     ]},
    {"word": "bridge", "group": "release:migration-support",
     "question": "The runbook's follow-through names library bridges only; the maintained corpus has bridges of "
                 "its own, and BRIDGE is a Formalizer routine.",
     "senses": [
         ("a Library bridge pinned to a Cascade tag", r"(?i)\blibrary bridges?\b|bridges whose `cascade` pin", None, ""),
         ("a corpus bridge checked against an inherited tree (CascadeMemory/bridges, memory.py bridge)",
          r"CascadeMemory/bridges|\bbridges/\*\.lean|memory\.py bridge|\"bridges\"", None, ""),
         ("the Formalizer's BRIDGE routine", r"(?<![\w-])BRIDGE(?![\w-])", None, ""),
     ]},
]

# The words of §13 each proposed sense rests on, by collision word (a pattern over the section's text).
PROPOSED = {
    "Atlas / Lessons": r"\*\*Atlas\*\* or \*\*Lessons\*\*",
    "memory": r"\*\*MemoryDeck\*\*",
    "deck": r"\*\*MemoryDeck\*\*",
    "Bench": r"\*\*Bench\*\* for track 2",
    "edition": r"(?i)\bcorpus edition\b|\bCascadeDev edition\b",
    "runtime": r"Runtime and server infrastructure",
}

# ---------------------------------------------------------------------------------------------------------------
# Discovery: tokens shaped like names of the environment, whatever the table lists. Each token found is assigned
# to a referent by the first prefix that fits; the rest are shown as unassigned, never dropped.

DISCOVER = [
    ("camel", r"(?<![\w-])Cascade[A-Z][A-Za-z0-9]+"),
    ("lower", r"(?<![\w-])cascade[-_][a-z0-9][a-z0-9_]*(?:-[a-z0-9_]+)*"),
    ("title", r"(?<![\w-])Cascade[-_][A-Z][A-Za-z]+(?:-[A-Z][A-Za-z]+)*"),
    ("host", r"(?<![\w-])(?:[a-z0-9-]+\.)*cascadelab\.dev\b"),
]
ASSIGN = [
    ("CascadeLab", "laboratory"), ("CascadeMemory", "maintained-accounts"), ("CascadeResearch", "research-store"),
    ("CascadeLibrary", "library"), ("CascadeLesson", "site"), ("CascadeRuntime", "runtime"),
    ("CascadeServer", "server"), ("CascadeDev", "environment"),
    ("Cascade-Development-Environment", "environment"), ("cascade-development-environment", "environment"),
    ("api.cascadelab.dev", "server"), ("cascadelab.dev", "site"),
    ("Cascade-Research", "research-store"), ("Cascade-Lab-", "server"), ("Cascade_Lab", "server"),
    ("Cascade-Atlas-", "site"), ("Cascade-WIP", "environment"), ("Cascade-Agent", "environment"),
    ("Cascade-Case-Bank", "outside-13"), ("CascadeBank", "outside-13"),
    ("cascade-research", "research-store"), ("cascade_research", "research-store"),
    ("cascade-librarian", "library"), ("cascade-library", "library"), ("cascade_library", "library"),
    ("cascade-lessons", "site"), ("cascade_lessons", "site"), ("cascade-lesson", "site"), ("cascade-teach", "site"),
    ("cascade-runtime", "runtime"), ("cascade_runtime", "runtime"),
    ("cascade-lab", "server"), ("cascade-gw", "server"), ("cascade-gateway", "server"), ("cascade_gateway", "server"),
    ("cascade-job", "server"), ("cascade_job", "server"), ("cascade-admin", "server"), ("cascade-backup", "server"),
    ("cascade-ops", "server"), ("cascade-bwrap", "server"), ("cascade-ws", "server"), ("cascade-w", "server"),
    ("cascade-ssh", "server"), ("cascade-deploy", "server"), ("cascade-native-check", "server"),
    ("cascade-reconcile", "server"), ("cascade-lean", "server"), ("cascade-loogle", "server"),
    ("cascade-lake-hashes", "server"), ("cascade-shelf-hashes", "server"), ("cascade-toolchains", "server"),
    ("cascade-hardening", "server"), ("cascade-e2e", "server"), ("cascade-release-key", "server"),
    ("cascade-recovery", "server"), ("cascade-run", "server"), ("cascade-h", "server"),
    ("cascade-eng", "environment"), ("cascade_home", "environment"), ("cascade_versions", "environment"),
    ("cascade_stop", "environment"), ("cascade-stop", "environment"), ("cascade-wip", "environment"),
    ("cascade_foundation", "environment"), ("cascade-verify", "environment"), ("cascade-integration", "environment"),
    ("cascade-paranoid-check", "environment"), ("cascade-release-verify", "environment"), ("cascade-docs", "environment"),
    ("cascade-setup", "environment"), ("cascade_setup", "environment"), ("cascade-check", "environment"),
    ("cascade-1", "cascade"), ("cascade-nr2", "cascade"), ("cascade-candidate", "cascade"), ("cascade_exe", "cascade"),
    ("cascade_ref", "cascade"), ("cascade_pins", "cascade"), ("cascade_commit", "cascade"),
    ("cascade-bank", "outside-13"), ("cascade_bank", "outside-13"),
    ("cascade-architect", "outside-13"), ("cascade-archivist", "outside-13"), ("cascade-critic", "outside-13"),
    ("cascade-formalizer", "outside-13"), ("cascade-lexicographer", "outside-13"),
    ("cascade-migration-assistant", "outside-13"),
]

# ---------------------------------------------------------------------------------------------------------------
# The decisions. `first` marks the four §13 names as its first deliverable. Options are stated with what each
# costs; names.py fills the numbers in from the scan (a {key} is replaced by a measured count).

DECISIONS = {
    "names:memorydeck": {
        "first": True, "question": "What will MemoryDeck name?",
        "options": [
            ("The store of records and its service (what CascadeResearch names now)",
             "{store_live} live occurrences of the store's names in {store_files} files to edit, among them a "
             "service, a user, a unit, a module, a private repository and {research_tools} tools; the maintained "
             "accounts keep CascadeMemory and the word memory goes on naming two things"),
            ("The maintained accounts (what CascadeMemory names now)",
             "{maint_paths} tracked paths move, and {maint_imports} live Lean import lines and {maint_generated} "
             "generated mentions of the module path change with them; every `exp:` citation and inherited pin "
             "written against the old path must still resolve; the corpus is no deck of cards, so the name "
             "describes what it replaces"),
            ("The inherited deck only, for as long as it exists",
             "no code changes: deck is already the prose word ({deck_live} live uses); the name retires with the "
             "deck, and the store and the accounts still need their own"),
            ("Nothing: keep research memory for the store and maintained subjects for the accounts, and do not "
             "introduce MemoryDeck", "no edits; MemoryDeck occurs {memorydeck} times in the tree today"),
        ],
        "waiting": "Recovery writes generated accounts and views in whatever words are current; each later rename "
                   "repeats across them. The memory/Research collisions stay in every instruction meanwhile."},
    "names:site": {
        "first": True, "question": "Which name do readers see for the site?",
        "options": [
            ("Atlas for the whole site", "the card atlas needs a second name (it is `/atlas/`, branch `atlas`, "
             "{atlas_tools} tools and a gateway module); {lessons_live} live uses of Lessons names stay as "
             "technical names or follow"),
            ("Lessons for the whole site", "matches the directory, service and step that exist; the atlas is then "
             "a page of Lessons although it holds every card and has its own branch"),
            ("Neither: the pages keep their own labels under the domain", "what readers meet today: page titles "
             "{titles}; the domain itself says cascadelab; no edit"),
        ],
        "waiting": "Low while the site is small: titles are a few files. Each new presentation added meanwhile "
                   "picks its own label."},
    "names:laboratory": {
        "first": False, "question": "Laboratory, ToolBox and Bench: which things take the new names, and does "
                                    "the server connector keep Lab?",
        "options": [
            ("Prose only: Laboratory, ToolBox and Bench in guidance and docs; commands, package, paths, receipts, "
             "connector unchanged", "{lab_soft} prose uses to edit; identifiers ({lab_hard} live hard uses) stay; "
             "readers then meet two names for one thing"),
            ("Rename the package and its commands too", "{lab_hard} live hard uses in {lab_files} files, "
             "{lab_paths} tracked paths, the registry key, CI and the `lab` tool; {lab_immutable} occurrences in "
             "receipts, snapshots and history keep CascadeLab for good and must stay resolvable"),
            ("Leave CascadeLab; decide only ToolBox and Bench", "Toy Box has {toybox_live} live uses; Bench "
             "already names the foundation's benchmark package ({bench_taken} uses)"),
        ],
        "waiting": "None for recovery: receipts keep their names whatever is decided."},
    "names:cascadedev": {
        "first": False, "question": "Does the repository slug change to CascadeDev, or only the name people say?",
        "options": [
            ("Name only: say CascadeDev, keep the slug Cascade-Development-Environment", "no link breaks; "
             "{slug_live} live uses of the slug stay correct"),
            ("Change the slug", "{slug_live} live uses in {slug_files} files to edit, among them registry release "
             "coordinates, CI and hooks; {slug_immutable} uses in receipts and history rely on the host's redirect "
             "of the old slug; release assets are published under the slug"),
        ],
        "waiting": "None: the slug works."},
    "names:runtime": {
        "first": False, "question": "Which runtime and server names are destinations people need, and which are "
                                    "only technical names?",
        "options": [
            ("Keep every technical name; stop presenting Runtime as a destination", "prose only"),
            ("Rename or retire CascadeRuntime", "{rt_hard} live hard uses in {rt_files} files; the registry keeps "
             "`runtime` for the package and for each foundation's bundle; locks and published bundles are immutable"),
        ],
        "waiting": "None for recovery."},
    "names:library": {
        "first": False, "question": "Library without the Cascade prefix: in prose only?",
        "options": [
            ("Prose only", "{lib_prefix} uses of CascadeLibrary to reword; tools are already `library_*`"),
            ("Leave as is", "no edit"),
        ],
        "waiting": "None."},
    "names:cascade": {
        "first": False, "question": "How is Cascade the mathematics kept distinct from the environment that "
                                    "carries the same prefix?",
        "options": [
            ("Reserve Cascade <version> and the Lean root Cascade.* for adopted mathematics; parts of the "
             "environment are named without implying a release", "prose rule; the research corpus's module root "
             "CascadeMemory.* sits beside Cascade.* in the same import lists ({maint_imports} import lines)"),
            ("Leave as is", "a reader meets Cascade 1.0.1, CascadeLab 1.18.0 and CascadeMemory.Corpus and must "
             "know which is adopted"),
        ],
        "waiting": "Bears on the public-interface decision: which names a release promises."},
    "names:unplaced": {
        "first": False, "question": "Do the case bank and the specialists' names belong in the §13 list?",
        "options": [("Add rows for them", "they are then decided with the rest"),
                    ("Leave them out", "they keep the cascade- prefix whatever is decided for the listed parts")],
        "waiting": "None."},
    "release:public-interface": {
        "first": True, "question": "What counts as a public mathematical interface?",
        "options": [
            ("Every declaration of every module of the release", "what the Migration Assistant compares today; "
             "any rename or changed statement anywhere is then a breaking change, and private helpers are promised"),
            ("What the foundation's declared public entry brings in (its lakefile's library roots)",
             "a rule a file already states; names.json says how much of the tree that closure covers and whether "
             "what the corpus uses lies inside it"),
            ("What something outside the release actually depends on: the corpus's references, the tools' "
             "fixtures, instrument contracts, lessons, population-wide dependents", "generated per release from "
             "the map; changes as research grows, so a name can become public by being used"),
        ],
        "waiting": "Without it no bump rule can be applied: Phase C cannot say whether a difference is a patch, "
                   "a minor or a breaking change."},
    "release:phase-c-recommendation": {
        "first": True, "question": "How does Phase C present a release recommendation to Will?",
        "options": [
            ("One generated comparison per candidate, in the §13 shape: against the adopted release, lost "
             "statements, changed hypotheses, affected callers, porting work, and keep / group / propose",
             "the parts exist as separate tools; the assembly, the bump class and the return format do not"),
            ("Leave it to each lead's prose", "no build; each recommendation is assembled by hand from five tools "
             "and Will reconstructs the comparison"),
        ],
        "waiting": "The first consolidation that finds a material difference has no agreed way to bring it."},
    "release:migration-support": {
        "first": False, "question": "Which of the missing supports for the maintained corpus are added to the "
                                    "runbook and the tool before the next release move?",
        "options": [("Add the smallest changes listed with each gap", "runbook and agent edits need the Owner's word"),
                    ("Leave until a move is proposed", "the first move after conversion meets them all at once")],
        "waiting": "Nothing breaks until a release or build moves; then each gap is met with a revision open."},
    "release:version-policy": {
        "first": False, "question": "Is a shared corpus edition or a CascadeDev edition needed, and under what word?",
        "options": [("No new counter: pin corpus work by commit, facts digest and release", "what the files do today"),
                    ("Introduce one", "edition already names two other things")],
        "waiting": "None until a compatibility question needs it."},
}
