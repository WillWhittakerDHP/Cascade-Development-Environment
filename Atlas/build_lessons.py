"""Bundle trusted Atlas teaching sources for the single-file preview gateway."""
import json
import re
from pathlib import Path

atlas = Path(__file__).resolve().parent
page = atlas / "app/index.html"
start, end = "// BEGIN BUILT LESSONS", "// END BUILT LESSONS"
entries, sources = [], []
for path in sorted((atlas / "lessons").glob("*/lesson.json")):
    item = json.loads(path.read_text())
    factories = []
    for rev in item["revisions"]:
        factory = rev["factory"]
        if not re.fullmatch(r"[A-Za-z_$][A-Za-z0-9_$]*", factory):
            raise ValueError(factory)
        sources.append((path.parent / rev["file"]).read_text().rstrip())
        factories.append(f'{json.dumps(rev["id"])}:{factory}')
    if item["current"] not in [rev["id"] for rev in item["revisions"]]:
        raise ValueError("Missing current lesson revision")
    meta = json.dumps({key: item[key] for key in ["id", "cards", "current"]})
    entries.append(meta[:-1] + ',"factories":{' + ",".join(factories) + '}}')
registry = "const lessonList=[" + ",\n".join(entries) + "];"
original = page.read_text()
before, marker, tail = original.partition(start)
old, closer, after = tail.partition(end)
if not marker or not closer:
    raise ValueError("Missing lesson section in Atlas/app/index.html")
runtime = (atlas / "lessons/reader.js").read_text().rstrip()
page.write_text(before + marker + "\n" + "\n\n".join([*sources, registry, runtime]) + "\n" + closer + after)
