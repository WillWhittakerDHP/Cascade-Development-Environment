+++
id = "R-20261201-json-adapter-spec"
kind = "obligation"
status = "open"
targets = ["execution"]
sources = ["CascadeLab/docs/MATH_RETURN.md O-4 (repository commit 7947b53; Lab 1.0.0 manifest 4789a058…)"]
aliases = ["CL-02:O-4"]
+++
# Specify which JSON number and key forms N's adapter intends to accept

N's CLI accepts `3e0`, `0.3e1`, `-0` as naturals, rejects `3.0`; duplicate keys are last-wins; `2^70` bearer indices are accepted. N documents the adapter as unverified syntax. A future adapter specification (or N repair) must decide which forms are intended before any claim relies on adapter behaviour. The Lab treats N's parser as the authority meanwhile.
