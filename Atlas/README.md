# The Cascade card atlas

Every current card in CascadeResearch on one map, at a public address:

**https://cascadelab.dev/atlas/**

It is open: anyone can read it, with no invitation (Owner, 9 Dec 2026). Laying out an edition that hasn't been built
yet is limited per address, which only matters to someone requesting many old commits at once.

## What is where

| | |
|---|---|
| The page | `Atlas/app/index.html` on this branch, `atlas`. This is the only copy. It is one HTML file, no build step, no libraries. |
| The data | An *edition* per research-memory commit, built by the research service on first request and kept unchanged (`/srv/cascade-research/atlas/editions/<commit>.json`). The page fetches it. The page holds no data. |
| The serving code | `CascadeServer/gateway/cascade_gateway/atlas.py` and the atlas section of `CascadeServer/research/cascade_research_service.py`, on `main`. |

Because the page holds no data, a data refresh never touches a visual edit, and an edit applies to every edition at
once, old ones included.

## Addresses

- `/atlas/`: the latest memory. If the memory has moved since the last edition was built, the newest finished
  edition opens at once, and a banner offers a refresh when the new one is laid out (a few seconds).
- `/atlas/e/<memory commit>/`: one edition, unchanged forever (a permalink).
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

The gateway serves one HTML file. The page's `teaching` map associates a card ID with a function producing the available guide, entry and slides. See `treeCut` for an example. Keep the research data on the service. Only trusted page code supplies HTML. Always escape card and citation text. A missing teaching item leaves its tab visible with a plain explanation.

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
