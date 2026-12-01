| class | status | question-directed route | gap | reference fallback (not coverage) |
| --- | --- | --- | --- | --- |
| polar: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| polar, free family: one description | answers or stops at an allowance or a missing or defective supply | `polar/one-description` | — | `polar/reference` |
| polar, free family: mention fragment | answers or stops at an allowance or a missing or defective supply | `polar/mentioned-descriptions` | — | `polar/reference` |
| polar, free family: with a law call | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, free family: with exists_ | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, free family: some/every, unary | answers or stops at an allowance or a missing or defective supply | `polar/unary-quantifier` | — | `polar/reference` |
| polar, free family: some/every, qualified | answers or stops at an allowance or a missing or defective supply | `polar/qualified-quantifier` | — | `polar/reference` |
| polar, free family: other quantified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: one description | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: mention fragment | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: with a law call | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: with exists_ | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: some/every, unary | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: some/every, qualified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: other quantified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| which: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| which, free family, unary reference body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, free family, other body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, coupled family, unary reference body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, coupled family, other body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| request: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| request: direct shape | answers or stops at an allowance or a missing or defective supply | `request/prepared-closure` | — | `request/prepared` |
| request: other shape | answers or stops at an allowance or a missing or defective supply | `request/prepared-closure` | — | `request/prepared` |
| stand-ins, named endpoints: refused by validation (anonymous slot named, world input malformed or out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| stand-ins, named endpoints: endpoints known present, ungated | answers or stops at an allowance or a missing or defective supply | `standins/union` | — | — |
| stand-ins, named endpoints: endpoint of unsettled existence, or gated edges | answers or stops at an allowance or a missing or defective supply | `standins/union` | — | — |
| stand-ins, candidate endpoints: refused by validation (anonymous slot named, world input malformed or out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| stand-ins, candidate endpoints | answers or stops at an allowance or a missing or defective supply | `standins/candidates` | — | — |
| listed organizations: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| listed organizations | answers or stops at an allowance or a missing or defective supply | `orgs/listed` | — | — |
| presentation: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| presentation, Boolean | **answers** | `presentation/boolean` | — | — |
| leaf claims: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| leaf claims, positive existential body | **answers** | `leaf/extremal` | — | — |
| leaf claims, universal body over a positive existential matrix | **answers** | `leaf/extremal` | — | — |
| leaf claims, any other body (negation, alternating quantifiers, combinations of universal claims) | gap | — | `leaf-body` (unfinished mathematics) | — |
| split: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| split: endpoints inside the split, resolved presentation | **answers** | `split/inside` | — | — |
| split: endpoints inside the split, unresolved presentation | **answers** | `split/whole` | — | — |
| split: an endpoint above a holder outside the split, or of unsettled existence | **answers** | `split/whole` | — | — |
| joint: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| joint: slot-free constraints | answers or stops at an allowance or a missing or defective supply | `joint/progress` | — | — |
| joint: constraints with domain slots | answers or stops at an allowance or a missing or defective supply | `joint/completion-relative` | — | — |
| relational: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| relational, listed family | **answers** | `relational/listed` | — | — |
| relational, interval supply, polarity-consistent, no constraints | **answers** | `relational/extremal` | — | — |
| relational, interval supply, implications between ground atoms crossing no condition's orientation | **answers** | `relational/implication` | — | — |
| relational, interval supply | answers or stops at an allowance; answers under every large enough allowance (open tuples, `RelationalPolicy.le`) | `relational/enumerated` | — | — |
| supplied: refused by validation (family not admitted, input malformed, law missing, vocabulary out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| supplied structural relations | answers or stops at an allowance; answers under every large enough allowance (states per search and relevant open entries, `SuppliedPolicy.le`) | `supplied/evaluator` | — | — |
| tree family: refused by validation (the path names no node) | refused by validation | — | `invalid` (out of scope) | — |
| tree family, one node | **answers** | `tree/local-field` | — | — |

52 classes, of which 13 are validation refusals; of the 39 classes of questions, 10 are answered by a question-directed route that never declines them, 28 are answered or stopped at an allowance or for a missing or defective supply (2 of them proved answered under every large enough allowance), and 1 is a named gap (`Cascade.Answer.coverage_counts`).
