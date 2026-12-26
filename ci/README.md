# Cascade CI files

`commission-labels.json` is the list of commission labels a corpus module or namespace may not carry (read by
`CascadeMemory/consolidation/integrity.py`). `tree.json` is the register, read by
`scripts/check_tree.py`, of the directories and, by name, of every file that is neither code nor data.
