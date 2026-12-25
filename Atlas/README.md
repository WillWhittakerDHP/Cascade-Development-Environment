# The Cascade card atlas

The inherited cards of the research memory on one map, at a public address. They were frozen when Lean became the sole
maintained source of Cascade's mathematics (CE-40.3), and are kept as history. The same page draws the Lean corpus,
one point a module, at `/atlas/lean/`. The cards' address:

**https://cascadelab.dev/atlas/**

It is open: anyone can read it, with no invitation (Owner, 9 Dec 2026). Laying out an edition that hasn't been built
yet is limited per address, which only matters to someone requesting many old commits at once.

## What is where

| | |
|---|---|
| The page | `Atlas/app/index.html` on this branch, `atlas`. This is the only copy. It is one HTML file, no build step, no libraries. |
| The research data | An *edition* per research-memory commit, built by the research service on first request and kept unchanged (`/srv/cascade-research/atlas/editions/<commit>.json`). The page fetches it. The page holds no data. |
| The Lean graph | A separately versioned [release index](lean/1.0.1/) fetched on demand. |
| The serving code | `CascadeServer/gateway/cascade_gateway/atlas.py` and the atlas section of `CascadeServer/research/cascade_research_service.py`, on `main`. |

Because the page holds no data, a data refresh never touches a visual edit, and an edit applies to every edition at
once, old ones included.

## Addresses

- `/atlas/`: the latest memory. If the memory has moved since the last edition was built, the newest finished
  edition opens at once, and a banner offers a refresh when the new one is laid out (a few seconds).
- `/atlas/e/<memory commit>/`: a fixed address for one memory edition.
- `/atlas/preview/<workspace>/`: a draft of the page from a Lab workspace (see below), shown against live data.
- After `#`: `card=<card id>` selects a card; `view=overview|neighbourhood`; `relates=0` hides relates;
  `all=1` draws every relation; `colour=kind`; `compare=<commit>` compares with another edition.
  Example: `https://cascadelab.dev/atlas/e/ed7088d3a21051cd2b96a5441c0d03d3f93c1976/#card=…&view=neighbourhood`.

The page also reads `/atlas/data/latest`, `/atlas/data/<commit>.json`, `/atlas/api/card?id=&at=`,
`/atlas/api/editions`, `/atlas/api/changes?focus=` and `/atlas/api/source`.

## Reading a card

Select a card on the map or from search. The four reading modes share the card selection and the map behind it. Open the expand control to read at full width. Escape or **Map** returns to the same place. A filled dot indicates material, a ring marks an empty view. Open a view for the reason. A loading or fetch failure leaves availability unresolved.

- **Cards** reads the body, connections and history. The card body and Lean list are requested together at the selected edition. Recorded changes use the existing history service.
- **Lean** shows citations supplied by the card endpoint (up to 60). These are names. A separate prepared walkthrough can explain a specific proof and cite its adopted sources.
- **Book** is for teaching entries limited to adopted mathematics.
- **Slides** is for prepared teaching sequences. Neither teaching view infers missing material from card prose.

Add `&reader=lean`, `&reader=book` or `&reader=slides` to a card hash. Add `&expand=1` to open it wide. [Try the first slide sequence](https://cascadelab.dev/atlas/#card=wc6w95nz&reader=slides&expand=1). A fixed memory URL fixes the research data. Authored teaching examples identify their own source release and can change with the page.

The gateway serves one HTML file. Edit the versioned sources in `Atlas/lessons/`, then run `python3 Atlas/build_lessons.py` to assemble the reader for preview. The tree-cut manifest names each revision and its source file. Link with `#lesson=tree-cut&reader=slides&expand=1` for the current lesson, or add `&revision=1` to revisit the original. Only trusted project code supplies teaching HTML. A missing teaching item leaves its tab visible.

## Moving between editions

The header arrows and picker navigate saved editions in order of memory commit time. **Latest** returns to the most recent completed map and watches for an announced build. A new edition is offered above the map. Opening an edition keeps the old map visible until the new data arrives. Failed requests leave it in place. The most recent choice wins if replies arrive out of order.

The card map interpolates positions by card identity, including available former IDs. Other cards fade in or out. Overview uses a crossfade. The browser’s reduced-motion setting skips these transitions. A fixed address retains the edition’s data and coordinates. It still uses the current reader, group labels, Lean index and teaching content. Only editions that have been built appear in the picker.

Neighbourhood membership and layout come from the service. The page ranks terms from titles and concept lists by local support and distinctiveness, counting a term once per card. A second term must add coverage. The sidebar shows how many cards mention at least one displayed term. Below 40% combined coverage the map uses a neutral group number. Numbers belong to that edition. Treat terms as browsing suggestions. Original labels remain readable in old links.

## Lean relationships

The **Cards / Lean** switch follows the current map, neighbourhood or card. The scope buttons let readers change scale explicitly. Every listed declaration that resolves uniquely in the indexed release starts a trace, and the diagram merges shared dependencies. Select a module to inspect its witnesses, or a starting declaration to follow one proof. Empty and unresolved scopes show their coverage. The three worked examples remain available under **Subjects**.

The reader loads one immutable citation index at `/atlas/data/<full memory commit>/citations.json` when Lean is first opened. Card, neighbourhood and whole-Atlas traces share the same request. The index includes every named citation on each card in that saved edition. The 60-entry limit applies only to the individual card reader. Coverage identifies cards with no citations, names absent from the release (including those cited from experimental work), and ambiguous names. An unavailable index offers a retry. A name match identifies a declaration in the indexed release; the recorded experimental proof can belong to a different build.

Use **Subjects** for the three worked examples, the namespace browser and the comparison of Amalg with join. Search includes module names, declaration names and the worked subjects’ keywords. The three examples use the original mock-up’s coordinates when all displayed links match its geometry. The page computes the links, counts and declaration witnesses from the index. Other graphs use dependency levels. In graphs of over 36 modules the drawing shows up to 12 direct neighbours. The complete direct list and full traversal counts remain available.

Select a circle to inspect its module in place. The warm circle starts the traversal. The ring marks the selection. Arrows run from a user to its dependency. The core counts direct connections and the outer area counts distinct reachable modules, with a minimum and cap for visibility. **Used by** explores the reverse direction. **Compiled use** combines type and value references. **Statements** follows types. **Proofs & bodies** follows values. **Module imports** follows file imports, including when a declaration is the starting point. A declaration graph is restricted to references actually reached from that declaration, grouped by owning module. Whole-module traversal combines all declarations in each encountered module.

The release index covers 281 project modules and 17,481 declaration entries in Cascade 1.0.1. Experimental Lean, Mathlib and core are outside its scope. Changing a research edition changes the selected card and its citations. The compiled graph remains tied to its own build. The page fetches the fixed public asset from GitHub on demand, verifies SHA-256 and decompresses it in the browser. No card content or query is sent. See [the generator and coverage](lean/1.0.1/README.md). When updating the index, verify any numbered focus links and examples against the new build.

Add `layer=lean` to the hash, with optional `focus=d1343` (declaration) or `focus=m23` (module), `edge=type|body|imports`, `dir=up`, or `subjects=all`. These indices belong to this build.

## Editing the page

There is one source, this branch. There are two ways to change it.

**Claude Code** (has the repository):

```
git fetch origin atlas && git worktree add ../atlas atlas     # or: git checkout atlas
# edit Atlas/app/index.html; check it against real data if you like (below)
git commit -am "…" && git push origin atlas
```

The served page follows within a minute. No deploy is needed.

**ChatGPT, or any client with the Cascade Lab tools** (workspace permission):

1. `workspace_create(workspace="atlas-<something>", base="atlas")`
2. `file_read` / `file_write` (or `file_edit`) `Atlas/app/index.html`
3. Open the preview: `https://cascadelab.dev/atlas/preview/atlas-<something>/` (same `#card=…` hash as the live page).
4. When it looks right: `atlas_accept(workspace="atlas-<something>", message="what changed")`. This commits the
   workspace's `Atlas/` changes and fast-forwards this branch. The bookmark shows it on the next load, and Claude
   Code sees it on its next `git pull`. If the branch moved meanwhile, the draft is replayed onto it. Conflicting
   edits are refused whole, and nothing changes.
5. Retire the workspace when done (`workspace_retire`).

`atlas_info` returns all of this from inside a session.

## Keeping it working

- Read the server's config from `<script id="atlas-config">` (mode, edition, base, source), and fetch everything
  else. Don't embed data.
- Escape everything from a card before showing it. Card text is text, even when it contains markup.
- The layout (`fr-discs/2`) is computed by the research service. Neighbourhoods are discs whose area follows card
  count. Cards settle inside them. Each edition starts from the previous one, so persisting cards keep their place.
  Changing the layout means changing the service on `main`, not this page.
