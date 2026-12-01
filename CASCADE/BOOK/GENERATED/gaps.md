| gap | kind | why | rests on |
| --- | --- | --- | --- |
| `invalid` | out of scope | not a question of the language: malformed input or vocabulary out of scope; refused by validation with its reason | `Cascade.Reference.run_malformed_reason`, `Cascade.Reference.run_outOfScope_reason`, `Cascade.Answer.dispatch_invalid`, `Cascade.Answer.Setting.askWith_invalid` |
| `leaf-body` | unfinished mathematics | leaf claims with negation, alternating quantifiers or combinations of universal claims: a semantics and an exact translation into the completion signature, no procedure; refused as unsupported | `Form.LeafClaim.Claim.ask_refuses_unsupported`, `Cascade.Answer.leafClaim_declines_unsupported`, `Cascade.Language.Completions.tr_correct` |
