"""What check_guidance follows and what it refuses, on a small tree; then the repository itself.

    python3 -I -B scripts/tests/check_guidance_test.py
"""
import json, sys, tempfile, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_guidance as G  # noqa: E402

APP = '''
@mcp.tool(annotations=READ)
async def lab_status(): ...

def register(mcp):
    @mcp.tool(
        description="x")
    def bank_draw(families: int, *, casebook: str = ""): ...

    @mcp.tool(name="workspace_list")
    def listing(): ...

@mcp.tool()
def return_file(): ...

@mcp.tool()
def research_on(): ...

def bank_helper(): ...
'''
BLOB = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/"


class Tree(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        for name, text in {
            "README.md": "[guide](GUIDANCE/A.md#one-heading) and [server](https://api.cascadelab.dev/x)",
            "CLAUDE.md": "Start with `README.md`.", "AGENTS.md": "x",
            "GUIDANCE/A.md": "# One heading\n\nUse `lab_status`. Ask cascade-critic.",
            ".claude/agents/cascade-critic.md": "---\ntools: Read, mcp__Cascade_Lab__bank_draw\n---\nSee `../specialists/B.md`.",
            ".claude/skills/phase-a/SKILL.md": "x", ".claude/specialists/B.md": "x",
            "ENGINEERING.md": "[plan](CascadeServer/proposals/P.md)", "CascadeServer/proposals/P.md": "x",
            "COMMISSIONS/X.md": "x", "CascadeServer/gateway/cascade_gateway/app.py": APP}.items():
            self.put(name, text)
        self.register()

    def put(self, name, text):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def register(self):
        self.put(G.REGISTER, json.dumps(sorted(G.walk(self.root)[0])))

    def problems(self, text, page="GUIDANCE/A.md"):
        """The problems after `page` gets one more line, with the register brought up to date."""
        p = self.root / page
        p.write_text(p.read_text() + "\n" + text)
        self.register()
        return G.check(self.root)[1]

    def refused(self, text, words, page="GUIDANCE/A.md"):
        got = self.problems(text, page)
        self.assertEqual(len(got), 1, got)
        self.assertIn(words, got[0])

    def test_follows_links_names_and_quoted_pages(self):
        reached, problems = G.check(self.root)
        self.assertEqual(problems, [])
        self.assertEqual(set(reached), {"README.md", "CLAUDE.md", "AGENTS.md", "GUIDANCE/A.md",
                                        ".claude/agents/cascade-critic.md", ".claude/skills/phase-a/SKILL.md",
                                        ".claude/specialists/B.md"})

    def test_register_must_match(self):
        self.put("GUIDANCE/New.md", "x")
        (self.root / "GUIDANCE/A.md").write_text("# One heading\n[new](New.md)")
        self.assertTrue(any("New.md: reached from GUIDANCE/A.md, not in" in p for p in G.check(self.root)[1]))
        self.register()
        self.assertEqual(G.check(self.root)[1], [])
        (self.root / "GUIDANCE/A.md").write_text("# One heading\n")
        self.assertTrue(any("not reached" in p for p in G.check(self.root)[1]))

    def test_engineering_is_listed_not_followed(self):
        self.assertEqual(self.problems("[engineering](../ENGINEERING.md)"), [])
        self.assertIn("ENGINEERING.md", G.walk(self.root)[0])

    def test_plan(self):
        self.refused("[plan](../CascadeServer/proposals/P.md)", "not a page for investigators")

    def test_removed_directory(self):
        self.assertTrue(self.problems("[old](../COMMISSIONS/X.md)"))

    def test_removed_directory_named(self):
        self.refused("Read COMMISSIONS/B3-A01.", "removed directory")

    def test_quoted_plan(self):
        self.assertTrue(self.problems("See `CascadeServer/proposals/P.md`."))

    def test_other_branch(self):
        self.refused(f"[a]({BLOB}blob/atlas/README.md)", "what its main holds")

    def test_past_work_however_it_is_addressed(self):
        for where in ("pull/7", "issues/7", "issues", "commit/abc1234", "commits/main", "compare/a...b", "wiki", "discussions/7", "actions/runs/7",
                      "releases", "blob/8af7a75c/README.md", "tree/v1/GUIDANCE", "raw/refs/heads/x/README.md", "blame/main/README.md",
                      "anything-new/7", "?q=route"):
            at = BLOB + where
            for text in (f"[a]({at})", f"<{at}>", f"see {at}.", f"[a][1]\n\n[1]: {at}", f"[1]: <{at}> 'said'", f'<a href="{at}">a</a>', f"<a href={at}>a</a>",
                         at.removeprefix("https://"), f"`{at}`", at.replace("/", "%2F") if "?" not in at else at, at.replace(":", "&#58;").upper()):
                with self.subTest(text=text):
                    self.refused(text, "what its main holds")
                    self.setUp()
        for at in ("https://raw.githubusercontent.com/WillWhittakerDHP/Cascade/abc1234/README.md", "https://api.github.com/repos/WillWhittakerDHP/Cascade/pulls",
                   "git@github.com:WillWhittakerDHP/Cascade.wiki.git", "WillWhittakerDHP/Cascade/pull/7"):
            with self.subTest(at=at):
                self.assertIn("what its main holds", self.problems(at)[0])
                self.setUp()

    def test_past_work_by_a_way_around(self):
        for at in ("WillWhittakerDHP/Cascade/blob/main/../../pull/9", "WillWhittakerDHP/Cascade/blob/main/%2e%2e/%2E%2E/pull/9", "WillWhittakerDHP/Cascade/tree/main/..//./../issues",
                   "WillWhittakerDHP/Cascade\\pull\\9", "leanprover/lean4/../../WillWhittakerDHP/Cascade/pulls", "WillWhittakerDHP/Cascade/blob/main@{yesterday}/README.md",
                   "search?q=user%3AWillWhittakerDHP+lattice&type=pullrequests", "pulls?q=user%3AWillWhittakerDHP", "issues", "WillWhittakerDHP?tab=repositories", "WillWhittakerDHP",
                   "someone/Cascade/pull/3", "someone/Cascade", "orgs/x/repositories", "leanprover/lean4/pull/7", "WillWhittakerDHP/another"):
            for text in (f"https://github.com/{at}", f"[a](https://www.github.com/{at})", f"[a](//GitHub.com./{at})", f"github.com/{at}"):
                with self.subTest(text=text):
                    self.assertIn("what its main holds", " ".join(self.problems(text)))
                    self.setUp()
        for at in ("https://codeload.github.com/WillWhittakerDHP/Cascade/zip/main", "ssh.github.com:WillWhittakerDHP/Cascade", "https://willwhittakerdhp.github.io/x"):
            with self.subTest(at=at):
                self.assertIn("what its main holds", " ".join(self.problems(at)))
                self.setUp()

    def test_a_file_that_is_no_page(self):
        for name in ("GUIDANCE/leads.json", "GUIDANCE/WHAT_WE_LEARNED.yml", "GUIDANCE/story.txt", ".claude/skills/phase-a/notes.html"):
            self.put(name, "we first tried this")
            for text in (f"[a](../{name})", f"[a]({BLOB}blob/main/{name})", f"Read `{name}`."):
                with self.subTest(text=text):
                    self.refused(text, "is no page")
                    self.setUp(); self.put(name, "we first tried this")
        self.put("GUIDANCE/notes.py", "x")
        self.refused("[a](notes.py)", "is no page")
        self.put("VERSIONS.json", "{}")
        self.assertEqual(self.problems("[a](../VERSIONS.json), `VERSIONS.json`, [b](../GUIDANCE)", "GUIDANCE/A.md")[1:], [])

    def test_past_work_by_number_or_command(self):
        for text in ("See #712.", "WillWhittakerDHP/Cascade#712", "pull request 712 has it", "PR 712", "Run `gh pr view`.", "`git log -p`", "git -C x show abc",
                     "`git diff HEAD~3`", "at commit `8af7a75c`", "git fetch origin ce40-prose",
                     "`git --no-pager log -p`", "git -c a=b --git-dir x --no-pager show y", "git -C 'a b' log", "git annotate README.md", "git format-patch main",
                     "git shortlog", "git diff 8af7a75c", "PR-548", "GH-547", "issue-3", "PR548", "pull-request 12", "pull/9", "PR no. 12", "PR&nbsp;548", "pull request **548**", "git worktree add x 8af7a75c", "gh repo view", "gh browse 12"):
            with self.subTest(text=text):
                self.assertIn("leads to past work", " ".join(self.problems(text)))
                self.setUp()

    def test_another_site(self):
        for at in ("https://tinyurl.com/x", "https://github.com@example.org/x", "[a](//example.org/x)", "<https://claude.ai/share/x>"):
            with self.subTest(at=at):
                self.refused(at, "no page leads to")
                self.setUp()

    def test_front_pages_and_other_sites_pass(self):
        self.assertEqual(self.problems("https://github.com/WillWhittakerDHP/Cascade#releases, https://github.com/leanprover/lean4, `git -C x status`, a pull request, 12 issues, the digit 7, "
                                       f"{BLOB}tree/main/GUIDANCE, [a](A.md#one-heading), `git status`, git diff"), [])

    def test_what_a_tool_or_the_gateway_says(self):
        self.put("CascadeServer/gateway/cascade_gateway/say.py", f'NEXT = "read {BLOB}pull/7"\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])
        self.put("CascadeServer/gateway/cascade_gateway/say.py", '@mcp.tool()\ndef lab_other():\n    """Read #712 first."""\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])

    def test_reference_and_html_links_are_followed(self):
        for text in ("[a][1]\n\n[1]: Gone.md", '<a class="x" href="Gone.md">a</a>', "[a](Gone.md 'said')"):
            with self.subTest(text=text):
                self.refused(text, "does not exist")
                self.setUp()

    def test_main_is_followed(self):
        self.put("GUIDANCE/C.md", "x")
        self.assertEqual(self.problems(f"[a]({BLOB}blob/main/GUIDANCE/C.md)"), [])
        self.assertIn("GUIDANCE/C.md", G.walk(self.root)[0])

    def test_missing_page_and_anchor(self):
        self.refused("[a](Gone.md)", "does not exist")

    def test_missing_anchor(self):
        self.refused("[a](../README.md#nowhere)", "no anchor")

    def test_tools(self):
        self.assertEqual(set(G.allowed_tools(self.root)) - set(G.COMING), {"lab_status", "bank_draw", "workspace_list"})

    def test_unknown_tool(self):
        self.refused("Call `bank_borrow(x)`.", "bank_borrow")

    def test_the_library_holds_publications(self):
        self.put(G.LIBRARY, 'WRITES = {"source": f, "delivery": g}\n')
        self.assertEqual(self.problems("The Library holds sources; a bridge between two theories is a theorem."), [])
        self.put(G.LIBRARY, 'WRITES = {"source": f, "delivery": g, "extract": h}\n')
        self.assertIn("it registers delivery, extract, source", " ".join(G.check(self.root)[1]))
        self.put(G.LIBRARY, "WRITES = table()\n")
        self.assertIn("nothing that can be read", " ".join(G.check(self.root)[1]))
        self.setUp()
        for text in ("CARD-0001", "an extraction card", "a Library bridge", "a `bridge` record", "the Library's cards", 'record_type="formalization"', "`library_rebuild`", "library_register:review", "FRM-0001"):
            with self.subTest(text=text):
                self.assertTrue(self.problems(f"See {text}."))
                self.setUp()
        for place in ("bank/x.py", "sandbox/x.py", "library/x.py", "gateway/cascade_gateway/x.py"):
            with self.subTest(place=place):
                self.put(f"CascadeServer/{place}", 'RE = r"(SRC|CARD)-[0-9]+"\n')
                self.assertIn("is no record, tool or route of the Library", " ".join(G.check(self.root)[1]))
                self.setUp()

    def test_unknown_argument(self):
        self.assertEqual(self.problems("Call `bank_draw(families=2, casebook=…, commission=…)`."), [])
        self.refused("Call `bank_draw(families=2, population=…)`.", "population")

    def test_unknown_argument_in_what_the_server_says(self):
        self.put("CascadeServer/gateway/cascade_gateway/say.py", 'NEXT = "call bank_draw(purpose=…)"\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])

    def test_unknown_argument_in_a_hook(self):
        self.put(".claude/hooks/stop.py", 'NEXT = "call bank_draw(purpose=…)"\n')
        self.assertEqual(len(G.check(self.root)[1]), 1, G.check(self.root)[1])

    def test_removed_tool_though_registered(self):
        self.refused("Then return_file it.", "return_file")

    def test_removed_family(self):
        self.refused("Start with `research_on`.", "research_on")

    def test_tool_list(self):
        self.put(".claude/agents/cascade-critic.md", "---\ntools: mcp__Cascade_Lab__return_file\n---\nx")
        self.register()
        self.assertEqual(len(G.check(self.root)[1]), 1)


class Repository(unittest.TestCase):
    def test_guidance(self):
        self.assertEqual(G.check(Path(__file__).resolve().parents[2])[1], [])

    def test_what_every_investigator_is_told_of_the_stores_and_of_git(self):
        said = " ".join((Path(__file__).resolve().parents[2] / "GUIDANCE/README.md").read_text(encoding="utf-8").split())
        for rule in ("do not mine Git's past revisions", "No declaration is created merely to record a relationship to existing mathematics",
                     "Declarations, `Wanted` statements, comments, glosses, bank notes and Library records", "never containers for how someone thought"):
            self.assertIn(rule, said)


if __name__ == "__main__":
    unittest.main()
