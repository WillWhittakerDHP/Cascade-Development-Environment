#!/usr/bin/env python3
"""Read-only views and structural validation for the Cascade Research Register."""
import argparse
from pathlib import Path
import re
import sys
import tomllib

KINDS = ('idea', 'opportunity', 'obligation')
STATUSES = ('open', 'deferred', 'resolved', 'retired')
LINKS = ('requires', 'enables', 'refines', 'supersedes', 'related')
ID = re.compile(r'R-[A-Za-z0-9][A-Za-z0-9-]*\Z')
ROOT = Path(__file__).resolve().parents[1] / 'RESEARCH' / 'records'


def load(root):
    records, errors, aliases = {}, [], {}
    if not root.is_dir():
        return {}, [f'{root}: missing record directory'], {}
    for p in sorted(root.glob('*.md')):
        try:
            raw = p.read_text(encoding='utf-8')
            lines = raw.splitlines()
            if not lines or lines[0] != '+++':
                raise ValueError('expected TOML header beginning with +++')
            end = lines.index('+++', 1)
            data = tomllib.loads('\n'.join(lines[1:end]))
            body = '\n'.join(lines[end + 1:]).strip()
            heading = next((line[2:].strip() for line in body.splitlines() if line.startswith('# ')), '')
            rid = data.get('id')
            if not isinstance(rid, str) or not ID.fullmatch(rid) or rid != p.stem:
                raise ValueError('id must match the filename and use R-...')
            if rid in records:
                raise ValueError(f'duplicate id {rid}')
            if data.get('kind') not in KINDS or data.get('status') not in STATUSES:
                raise ValueError('invalid kind or status')
            if not heading:
                raise ValueError('missing Markdown title')
            for key in ('targets', 'sources', 'aliases', *LINKS):
                value = data.get(key, [] if key not in ('targets', 'sources') else None)
                if not isinstance(value, list) or any(not isinstance(x, str) or not x.strip() for x in value):
                    raise ValueError(f'{key} must be a list of nonempty strings')
                if len(value) != len(set(value)):
                    raise ValueError(f'duplicate {key} value')
                if key == 'sources' and not value:
                    raise ValueError('at least one source anchor required')
            disposition = data.get('disposition', '')
            if data['status'] != 'open' and (not isinstance(disposition, str) or not disposition.strip()):
                raise ValueError('non-open status requires disposition')
            for alias in data.get('aliases', []):
                if alias in aliases:
                    errors.append(f'{p.name}: alias {alias!r} already used by {aliases[alias]}')
                aliases[alias] = rid
            records[rid] = (data, heading, raw)
        except (OSError, ValueError, TypeError) as exc:
            errors.append(f'{p.name}: {exc}')
    for alias, owner in aliases.items():
        if alias in records:
            errors.append(f'{owner}: alias {alias!r} is also a record id')
    for rid, (data, _, _) in records.items():
        for field in LINKS:
            for ref in data.get(field, []):
                if ref not in records:
                    errors.append(f'{rid}: dangling {field} link {ref}')
                elif ref == rid:
                    errors.append(f'{rid}: self {field} link')
    return records, errors, aliases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT, help='alternate record directory (e.g. test fixture)')
    sub = parser.add_subparsers(dest='command', required=True)
    listing = sub.add_parser('list', help='show filtered records, default live')
    listing.add_argument('--status', choices=('live', 'all', *STATUSES), default='live')
    listing.add_argument('--kind', choices=KINDS)
    listing.add_argument('--target', help='exact target label, case insensitive')
    listing.add_argument('--text', help='substring anywhere in record, case insensitive')
    show = sub.add_parser('show')
    show.add_argument('id', help='stable record ID or a qualified alias (old ID)')
    sub.add_parser('check')
    args = parser.parse_args()
    records, errors, aliases = load(args.root)
    if errors:
        print('\n'.join(errors), file=sys.stderr)
        return 1
    if args.command == 'check':
        print(f'{len(records)} records structurally valid; mathematical standing and completeness NOT checked')
        return 0
    if args.command == 'show':
        rid = args.id
        if rid not in records and rid in aliases:
            rid = aliases[rid]
            print(f'({args.id} is a qualified alias of {rid})', file=sys.stderr)
        if rid not in records:
            print(f'Unknown record: {args.id}', file=sys.stderr)
            return 1
        print(records[rid][2], end='\n' if not records[rid][2].endswith('\n') else '')
        return 0
    count = 0
    for rid, (data, heading, raw) in records.items():
        status = data['status']
        if args.status == 'live' and status not in ('open', 'deferred'):
            continue
        if args.status not in ('live', 'all') and status != args.status:
            continue
        if args.kind and data['kind'] != args.kind:
            continue
        if args.target and args.target.casefold() not in (t.casefold() for t in data['targets']):
            continue
        if args.text and args.text.casefold() not in raw.casefold():
            continue
        print(f'{rid}\t{data["kind"]}\t{status}\t{", ".join(data["targets"]) or "unplaced"}\t{heading}')
        count += 1
    print(f'{count} matching record(s)', file=sys.stderr)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
