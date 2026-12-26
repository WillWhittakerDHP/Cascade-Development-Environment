"""What an investigator reaches from the entry points, and whether it all exists.

    python3 -I -B scripts/check_guidance.py            # print the reachable set and check it
    python3 -I -B scripts/check_guidance.py --write    # rewrite GUIDANCE/reachable.json

Starting from README.md, CLAUDE.md, AGENTS.md, every skill and every agent, it follows Markdown links, pages named in
backquotes, and names of agents and skills. It fails when

  * a reachable page isn't in GUIDANCE/reachable.json, or the register lists a page that isn't reached;
  * a link or a named page doesn't exist, or a link's anchor doesn't;
  * a link leads to a file that is no page, or a page names one that is no program, and FILES doesn't list it;
  * a link leads to an engineering plan or decision page, or a removed directory, or a page names one;
  * a page, or a text of the gateway or of a hook, holds an address on GitHub other than the front page of one of
    REPOSITORIES and what its `main` now holds, however the address is written;
  * a page leads to a site that isn't in SITES;
  * a page or a tool's description names an issue or a pull request by number, or a command that reads Git's past;
  * a page or an agent's tool list names a tool the server doesn't register;
  * a call written out, `tool(argument=…)`, gives an argument the tool doesn't have. The server refuses such a call. This
    also reads the engineering pages, the session hooks and the text the gateway itself sends;
  * the Library's service takes a record that isn't in LIBRARY_RECORDS, or a page, the server's code or the Lab's bank
    names another kind of record, tool or route for what a publication says. That is Lean.

BOUNDARY pages belong to engineering. They are listed and must exist, but their own text and links aren't checked.
"""
import ast, html, json, posixpath, re, sys
from pathlib import Path
from urllib.parse import unquote

REGISTER = "GUIDANCE/reachable.json"
GATEWAY = "CascadeServer/gateway/cascade_gateway"
ENTRY = ("README.md", "CLAUDE.md", "AGENTS.md")
BOUNDARY = {"ENGINEERING.md", "CascadeServer/OPERATIONS.md", "CascadeServer/RECOVERY.md"}
CLOSED = ("RESEARCH/", "COMMISSIONS/", "RECOVERIES/", "CascadeServer/proposals/", "CascadeServer/research/")
CLOSED_NAME = re.compile(r"(^|/)(DECISIONS?|DESIGN)[^/]*\.md$")
# The repositories a text may lead to. A new one is a change to this file.
REPOSITORIES = {"willwhittakerdhp/cascade", "willwhittakerdhp/cascade-development-environment", "leanprover/lean4",
                "leanprover-community/mathlib4", "nomeata/loogle"}
# Any host of GitHub's, or before the owner's name; with or without a scheme.
ADDRESS = re.compile(r"(?:((?:[\w-]+\.)*github\w*\.[a-z]+|[\w.-]+\.[a-z]+(?=[/:]+WillWhittakerDHP/))\.?[/:\\]+|(?<![\w/.-])(?=WillWhittakerDHP/))"
                     r"([^\s#?<>()\[\]\"'`]*)([#?][^\s<>()\[\]\"'`]*)?", re.I)
BY_NUMBER = re.compile(r"(?<![\w&/#])(?:[\w.-]+/[\w.-]+)?#\d+\b(?!-)|(?<![\w/])(?:issues?|pull[- ]requests?|PRs?|GH)[\s/*_`#-]*(?:(?:nos?\.?|numbers?)\s*)?\d+\b"
                       r"|(?<![\w/])pulls?/\d+|\bgh\s+(?:pr|issue|search|api|browse|repo|run|release|workflow)\b", re.I)
SITE = re.compile(r"(?:https?:)?//(?:[^\s/@]*@)?([\w-]+(?:\.[\w-]+)+)", re.I)
# The sites a page may lead to. A new one is a change to this file.
SITES = {"github.com", "api.cascadelab.dev", "code.claude.com"}
GIT = (r"(?:log|shortlog|show|show-ref|show-branch|for-each-ref|blame|annotate|reflog|whatchanged|rev-list|format-patch|range-diff|cherry|cherry-pick"
       r"|revert|bisect|bundle|fast-export|cat-file|ls-remote|fetch|clone|archive|checkout|switch|restore)\b")
PAST = re.compile(rf"\bgit\s+(?:-\S+\s+(?:(?!{GIT}|-)(?:\"[^\"]*\"|'[^']*'|\S+)\s+)?)*{GIT}|\bgit\b[^\n`]*\b[0-9a-f]{{7,40}}\b" r"|\b(?:HEAD|main|master)[~^@]"
                  r"|\b(?:commit|revision)\s+`?[0-9a-f]{7,40}\b", re.I)
HERE = "cascade-development-environment"
# Still registered in the gateway, or only just gone; no instruction may name them.
REMOVED = {"return_file", "return_mark", "handoff_post", "commission_transcript", "commission_preservation",
           "commission_covers", "search_history", "library_rebuild", "library_export"}
REMOVED_PREFIX = "research_"
# The Library holds publications: what may be registered there, and in what code or page another kind may not be named.
LIBRARY = "CascadeServer/library/cascade_library_service.py"
LIBRARY_RECORDS = {"source", "delivery"}
SERVER_CODE = ("CascadeServer/library/*.py", "CascadeServer/gateway/cascade_gateway/*.py", "CascadeServer/bank/*.py", "CascadeServer/sandbox/*.py",
               "CascadeServer/research/cascade_research_service.py", "CascadeServer/sbin/*", "CascadeServer/config/surface.json", "CascadeLab/cascadelab/bank/*.py")
OTHER_RECORD = re.compile(r"\b(?:CARD|FRM|BRG)\b(?:-|\||\))|`(?:card|formalization|bridge)`|\bLibrary's\s(?:card|formalization|bridge)|\b(?:cards?|formalizations?|bridges?) in the Library\b|\bextraction cards?\b|\blibrary[\s_](?:cards?|formalizations?|bridges?|assessments?|rebuild|export)\b"
                          r"|\brecord_build\b|\blakebuild\b|\bv_(?:card|formalization|bridge|assessment)\b"
                          r"|\brecord_type\W{1,6}(?:card|formalization|bridge|assessment|review|question)\b|\blibrary_register:(?!source\b)[a-z]+", re.I)
# Named by the instructions before the gateway registers them. Delete an entry once it is registered.
COMING = set()
# Words with a tool family's prefix that are fields or arguments, not tools.
FIELDS = {"participant_id",
          "lean_sync"}  # a Lean Beam operation, reached through `beam`
# Pages of a Cascade release, which aren't in this repository.
RELEASE = "NATIVE/"
MENTION = re.compile(r"research/book-iii|(?<![\w/-])(?:RESEARCH|COMMISSIONS|RECOVERIES|proposals)/")
LINK = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)|^ {0,3}\[[^\]\n]+\]:\s*<?([^\s>]+)"
                  r"|<[a-z][^>]*?\b(?:href|src)\s*=\s*[\"']?([^\s\"'>]+)", re.M | re.I)
NAMED_PAGE = re.compile(r"`([\w.][\w./-]*\.md)`")
NAMED_FILE = re.compile(r"`([\w.][\w./-]*)`")
PROGRAM = (".py", ".sh", ".lean")
# What a page may send its reader to that is no page. A new one is a change to this file.
FILES = {"VERSIONS.json", ".git", ".mcp.json", "CascadeLab/VERSION", "scripts/cascade_versions.py", "scripts/foundation.py",
         ".github/workflows/cascade-integration.yml", ".github/workflows/cascade-release-verify.yml", ".github/workflows/lean-smoke.yml",
         ".github/workflows/foundation-publish.yml", "CascadeRuntime/RUNTIME_LOCK.json", "CascadeRuntime/locks/1.0.1.json",
         "CascadeLab/bin/cascadelab", "CascadeServer/sbin/cascade-job", "CascadeServer/deploy/steps.json",
         *(f"CascadeLab/examples/sql/{x}.json" for x in ("cells", "crossed", "diagonal", "halves_delete", "halves_insert", "leftjoin"))}
SNAKE = re.compile(r"(?<![\w./-])(?:mcp__Cascade_[A-Za-z]+__)?([a-z]+(?:_[a-z]+)+)\b(?![./]\w)")


def registered(root):
    """{name: its arguments} of the functions the gateway decorates with `….tool(…)`."""
    return {name: arguments for name, (arguments, _) in described(root).items()}


def described(root):
    """{name: (its arguments, what its description says)} of the same functions."""
    names = {}
    for p in sorted((root / GATEWAY).glob("*.py")):
        for node in ast.walk(ast.parse(p.read_text())):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for d in node.decorator_list:
                    f = d.func if isinstance(d, ast.Call) else d
                    if isinstance(f, ast.Attribute) and f.attr == "tool":
                        given = [k.value.value for k in getattr(d, "keywords", [])
                                 if k.arg == "name" and isinstance(k.value, ast.Constant)]
                        a = node.args
                        told = [n.value for n in ast.walk(d) if isinstance(n, ast.Constant) and isinstance(n.value, str)]
                        names[given[0] if given else node.name] = ({x.arg for x in (*a.posonlyargs, *a.args, *a.kwonlyargs)},
                                                                  "\n".join([ast.get_docstring(node) or "", *told]))
    return names


ANY_CALL = {"commission", "participant_id"}          # recorded with every call, whatever the tool


def wrong_arguments(text, tools):
    """(tool, argument) of every call written out in `text` with an argument the tool doesn't have."""
    out = []
    for m in re.finditer(r"(?<![\w./-])(?:mcp__Cascade_[A-Za-z]+__)?([a-z]\w*)\(", text):
        if m[1] not in tools:
            continue
        depth, i, given = 1, m.end(), ""
        while i < len(text) and depth and i < m.end() + 2000:
            c = text[i]
            if c in "\"'" and re.match(r"[=(,\[{: ]", text[i - 1]):           # a quoted value is not read
                j = text.find(c, i + 1)
                i = j if j > 0 else i
            depth += (c in "([{") - (c in ")]}")
            given += c if depth == 1 else " "
            i += 1
        out += [(m[1], a) for a in re.findall(r"(?:^|[(,\s])([a-z_]\w*)\s*=(?!=)", given) if not depth and a not in tools[m[1]] | ANY_CALL]
    return out


def said(path):
    """What a Python file says: its string constants."""
    return "\n".join(n.value for n in ast.walk(ast.parse(path.read_text())) if isinstance(n, ast.Constant) and isinstance(n.value, str))


def allowed_tools(root):
    return {t: a for t, a in registered(root).items() if t not in REMOVED and not t.startswith(REMOVED_PREFIX)} | dict.fromkeys(COMING, set())


def anchors(text):
    out, seen = set(re.findall(r"<a\s+(?:id|name)=\"([^\"]+)\"", text)), {}
    for h in re.findall(r"^#{1,6}\s+(.+?)\s*#*$", re.sub(r"^```.*?^```", "", text, flags=re.S | re.M), re.M):
        h = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", h).lower()
        slug = re.sub(r"[^\w\- ]", "", h).replace(" ", "-")
        n = seen.get(slug, 0)
        seen[slug] = n + 1
        out.add(f"{slug}-{n}" if n else slug)
    return out


def closed(path):
    return (path + "/").startswith(CLOSED) or bool(CLOSED_NAME.search(path))


def addresses(text):
    """[(address, why it may not stand or None, the page of this repository it names or None)]"""
    out = []
    for m in ADDRESS.finditer(unquote(html.unescape(text))):
        at = []
        for x in re.split(r"[/\\]+", m[2].rstrip(".,;:*")):
            at = at[:-1] if x == ".." else at if x in ("", ".") else [*at, x]
        rest, query = at[2:], (m[3] or "").startswith("?")
        now = (m[1] or "github.com").lower() in ("github.com", "www.github.com") and not query and (
            not at or "/".join(at[:2]).lower().removesuffix(".git") in REPOSITORIES and (not rest or rest[0] in ("blob", "tree", "raw") and rest[1:2] in ([], ["main"])))
        out.append((m[0], None if now else "is neither the front page of a repository (REPOSITORIES) nor what its main holds",
                    "/".join(rest[2:]) if now and len(rest) > 2 and at[1].lower() == HERE else None))
    return out


def past(text):
    """What in `text` sends its reader to Cascade's past: addresses, numbers of issues and pull requests, Git's history."""
    return [f"{a} {why}" for a, why, _ in addresses(text) if why] + \
           [f"`{m[0]}` leads to past work" for x in (BY_NUMBER, PAST) for m in x.finditer(html.unescape(text))] + \
           [f"{m[0]} is a site no page leads to (SITES)" for m in SITE.finditer(unquote(html.unescape(text))) if m[1].lower() not in SITES]


def registers(path):
    """The record types the Library's service takes: the keys of its table WRITES."""
    for n in ast.parse(path.read_text()).body:
        if isinstance(n, ast.Assign) and [getattr(t, "id", "") for t in n.targets] == ["WRITES"] and isinstance(n.value, ast.Dict):
            return {k.value for k in n.value.keys}
    return set()


def other_records(root, pages):
    """Where the Library takes, or a page or the server's code names, a record that is no publication."""
    out = []
    if (root / LIBRARY).is_file() and (got := registers(root / LIBRARY)) != LIBRARY_RECORDS:
        out.append(f"{LIBRARY}: it registers {', '.join(sorted(got)) or 'nothing that can be read'}, and the Library's records are {', '.join(sorted(LIBRARY_RECORDS))}")
    for p in dict.fromkeys([*sorted(pages), *(x.relative_to(root).as_posix() for g in SERVER_CODE for x in sorted(root.glob(g)) if x.is_file())]):
        out += [f"{p}: `{m[0]}` is no record, tool or route of the Library: what a publication says is stated in Lean"
                for m in OTHER_RECORD.finditer((root / p).read_text(errors="ignore"))]
    return out


def frontmatter_tools(text):
    m = re.match(r"---\n(.*?)\n---\n", text, re.S)
    return set(re.findall(r"mcp__Cascade_[A-Za-z]+__(\w+)", m[1])) if m else set()


def tool_names(text, tools):
    """Words in `text` that name a Cascade tool: a full MCP name, a removed tool, or a word with a tool family's prefix."""
    families = {t.split("_")[0] for t in tools if "_" in t} & {
        "bank", "commission", "file", "lean", "library", "ops", "release", "workspace", "atlas", "lesson", "participant"}
    found = {n for n in re.findall(r"mcp__Cascade_[A-Za-z]+__([a-z]\w*)", text)}
    for m in SNAKE.finditer(text):
        n = m[1]
        called = text[m.end():m.end() + 1] == "(" or (text[m.start() - 1:m.start()] == "`" and text[m.end():m.end() + 1] == "`")
        if n in REMOVED or n.startswith(REMOVED_PREFIX) and called or n.split("_")[0] in families and called:
            found.add(n)
    if "research_*" in text:
        found.add("research_*")
    return found - FIELDS


def walk(root):
    """(reached pages in order, problems)."""
    root = Path(root)
    tools = allowed_tools(root)
    skills = {p.parent.name: p.relative_to(root).as_posix() for p in root.glob(".claude/skills/*/SKILL.md")}
    agents = {p.stem: p.relative_to(root).as_posix() for p in root.glob(".claude/agents/*.md")}
    names = {**skills, **agents}
    by_name = re.compile(r"(?<![\w/-])(" + "|".join(map(re.escape, sorted(names, key=len, reverse=True))) + r")(?![\w-])") \
        if names else None
    queue = [(e, "an entry point") for e in ENTRY] + [(p, "an entry point") for p in sorted(names.values())]
    reached, problems, texts = {}, [], {}

    def add(target, page, anchor=""):
        target = posixpath.normpath(target)
        if closed(target):
            problems.append(f"{page}: {target} is not a page for investigators")
        elif target.startswith("..") or not (root / target).exists():
            problems.append(f"{page}: {target} does not exist")
        else:
            if anchor and target.endswith(".md"):
                t = texts.setdefault(target, (root / target).read_text())
                if anchor.lower() not in anchors(t):
                    problems.append(f"{page}: {target} has no anchor #{anchor}")
            if target.endswith(".md"):
                queue.append((target, page))
            elif target not in FILES and not (root / target).is_dir():
                problems.append(f"{page}: {target} is no page, and not a file a page may lead to (FILES)")

    while queue:
        page, source = queue.pop(0)
        if page in reached:
            continue
        if not (root / page).is_file():
            problems.append(f"{source}: {page} does not exist")
            continue
        reached[page] = source
        if page in BOUNDARY:
            continue
        text = texts.setdefault(page, (root / page).read_text())
        here = posixpath.dirname(page)
        problems += [f"{page}: {x}" for x in past(text)]
        for _, _, local in addresses(text):
            if local:
                add(local, page)
        for link in ("".join(x) for x in LINK.findall(text)):
            if re.match(r"[a-z][a-z+.-]*:|//", link, re.I):
                continue
            path, _, anchor = link.partition("#")
            add(posixpath.join(here, path) if path else page, page, anchor)
        for name in NAMED_PAGE.findall(text):
            tries = [posixpath.normpath(posixpath.join(b, name)) for b in (here, "", posixpath.dirname(here))]
            hit = next((t for t in tries if (root / t).is_file()), None)
            if hit or closed(name):
                add(hit or name, page)
            elif "/" in name and not name.startswith(RELEASE):
                problems.append(f"{page}: `{name}` does not exist")
        for name in NAMED_FILE.findall(text):
            hit = next((t for t in (posixpath.normpath(posixpath.join(b, name)) for b in (here, "")) if (root / t).is_file()), None)
            if hit and not hit.endswith((".md", *PROGRAM)):
                add(hit, page)
        if by_name:
            for name in by_name.findall(text):
                add(names[name], page)
        for m in sorted(set(MENTION.findall(text))):
            problems.append(f"{page}: names the removed directory {m}")
        for t in sorted((tool_names(text, tools) | frontmatter_tools(text)) - set(tools)):
            problems.append(f"{page}: names the tool {t}, which the server doesn't have")
    code = [p for p in (*root.glob(".claude/hooks/*.py"), *root.glob(GATEWAY + "/*.py"))]
    for page, text in [(p, (root / p).read_text()) for p in sorted(reached)] + [(p.relative_to(root).as_posix(), said(p)) for p in sorted(code)]:
        if page not in reached:
            problems += [f"{page}: {a} {why}" for a, why, _ in addresses(text) if why]
        problems += [f"{page}: {t}({a}=…), and {t} takes no `{a}`" for t, a in wrong_arguments(text, tools)]
    problems += [f"the description of {t}: {x}" for t, (_, says) in described(root).items() for x in past(says)]
    problems += other_records(root, reached)
    return reached, list(dict.fromkeys(problems))


def check(root):
    reached, problems = walk(root)
    register = Path(root) / REGISTER
    listed = set(json.loads(register.read_text())) if register.is_file() else set()
    problems += [f"{p}: reached from {reached[p]}, not in {REGISTER}" for p in sorted(set(reached) - listed)]
    problems += [f"{p}: in {REGISTER}, not reached" for p in sorted(listed - set(reached))]
    return reached, problems


def main(argv):
    root = Path(__file__).resolve().parents[1]
    if "--write" in argv:
        (root / REGISTER).write_text(json.dumps(sorted(walk(root)[0]), indent=2) + "\n")
    reached, problems = check(root)
    for page in sorted(reached):
        print(page + ("  (engineering: listed, not checked)" if page in BOUNDARY else ""))
    print(f"\n{len(reached)} pages")
    for p in problems:
        print("PROBLEM", p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
