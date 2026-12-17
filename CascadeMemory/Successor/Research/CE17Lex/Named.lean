import Research.CE17Lex.Bridges

/-! CE-18: named statements of the CE-17 lexicographer's anonymous bridges in `Bridges.lean` (the `example`s on
Sandwich/Routes against `Form.Pres`), so research records can cite them by declaration.

CE-36: four of the named bridges stated exactly an adopted lemma of `Cascade.Language.Completions` (each was
checked against it by a `rfl` on the two types).  They are cited by the adopted name; the derivation each one
gave is the corresponding `example` of `Bridges.lean`, which is unchanged:

* `possNo_iff_via_sat` is `Cascade.Language.Completions.possNo_iff_of_hom`: it is `Form.Pres.possNo_iff` with its
  right side rewritten by `ans_iff_sat`.
* `possYes_iff_via_sat` is `Cascade.Language.Completions.possYes_iff_of_hom`: it follows from
  `Form.Pres.possYes_iff` and `ans_iff_sat`.
* `ans_of_ans_bot_of_struct` is `Cascade.Language.Completions.ans_of_ans_bot`: it follows from
  `ans_of_ans_bot_struct` by dropping `hr`.
* `ans_top_of_completes_top` is `Cascade.Language.Completions.ans_top_of_hom`: it is `Form.Pres.ans_top` with an
  extra hypothesis that its statement does not need (the release proof of `ans_top_of_hom` uses `htop`; the
  example shows the statement holds without it).

What remains named here is the identity of two adopted statements, which only a change of the foundation can
consolidate. -/

namespace CE17Lex.Bridges
open Cascade.Language Cascade.Language.Completions Form Form.Pres

/-- `ans_of_ans_bot` and `Form.Pres.bot_ans` have one statement. -/
theorem ans_of_ans_bot_type_eq : type_of% @ans_of_ans_bot = type_of% @Form.Pres.bot_ans := rfl

end CE17Lex.Bridges
