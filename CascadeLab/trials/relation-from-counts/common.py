"""Shared by the check only (never by an alternative): the counts of a family of pairs."""
from collections import Counter


def counts(rows, i):
    return sorted([k, n] for k, n in Counter(r[i] for r in rows).items())
