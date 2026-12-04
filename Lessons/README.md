# Lessons

Teaching pages for Cascade, served at `https://cascadelab.dev`. A lesson is a teaching page, not a research record.

## Layout

```
Lessons/
  build.py                  builds every lesson into one static directory
  books-i-ii/               "Cascade Books I and II: an interactive lesson", served at /
    lesson.json             title, what it teaches (foundation), and the files below in load order
    shell.html              the page frame
    engine/                 machinery: styles, the reasoning core, the UI and the widgets
    content/                stations and questions (slides_*.js) and the case readings (cases.json)
```

A revision of the teaching changes `content/` and leaves `engine/` alone. The stations are still JavaScript (`S({...})` calls with HTML in template strings), not a pure data format. They are kept separate from the engine, which is what a revision needs.

## Case-bank originals are not in Git

The lesson shows six original case narratives from the bank. This repository is public, so they are kept on the server in `/srv/cascade-lessons/private/books-i-ii.originals.json` (root only, included in `cascade-backup`). `cases.json` records each original's sha256, and the build refuses an original that doesn't match it.

To place or replace the file (once; it persists across deploys):

```sh
scp books-i-ii.originals.json cascade-lab:/tmp/
ssh cascade-lab 'sudo install -D -m 600 -o root -g root /tmp/books-i-ii.originals.json /srv/cascade-lessons/private/books-i-ii.originals.json && rm /tmp/books-i-ii.originals.json'
```

## Build

```sh
python3 Lessons/build.py --out /tmp/site --originals DIR   # the deployed page
python3 Lessons/build.py --out /tmp/site --no-originals    # for checks; case boxes say the text is not included
python3 Lessons/build.py --out /tmp/site --originals DIR --raw   # no version stamp
```

With `--raw` and the originals, the build reproduces the source artifact byte for byte (sha256 `fa4e6a1f…`). The deployed page carries its version in the header ("teaches Version N · build abc1234"), in `<meta name="cascade-teaches">` and `<meta name="lesson-build">`, and in `/version.json`.

## Deploy

Deploy step `67-lessons` builds `Lessons/` at the deployed commit into `/srv/cascade-lessons/builds/…`, switches `/srv/cascade-lessons/site` to it, and writes the Caddy site block for `CASCADE_LESSONS_HOSTNAME` (in `/etc/cascade/server.env`). It runs no process of its own.

```sh
cd /opt/cascade/src && sudo git fetch -q origin main && sudo CascadeServer/deploy/apply.sh <commit> 60-services 67-lessons
```

`60-services` is needed once, to add the `import /etc/caddy/sites/*.caddy` line to the Caddyfile. After that, `67-lessons` alone redeploys a lesson.

## Retired

The earlier Book I-only lesson (claude.ai artifact, 29 November) is not hosted. Books I–II covers it.
