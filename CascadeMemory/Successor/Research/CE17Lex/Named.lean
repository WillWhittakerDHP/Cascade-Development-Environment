import Research.CE17Lex.Bridges

/-! CE-18: named statements of the CE-17 lexicographer's anonymous bridges in `Bridges.lean` (the `example`s on
Sandwich/Routes against `Form.Pres`), so research records can cite them by declaration. Statements and proofs are
the examples' own; `Bridges.lean` is unchanged from workspace ce17-lex1-detect. -/

namespace CE17Lex.Bridges
open Cascade.Language Cascade.Language.Completions Form Form.Pres

/-- `ans_of_ans_bot` and `Form.Pres.bot_ans` have one statement. -/
theorem ans_of_ans_bot_type_eq : type_of% @ans_of_ans_bot = type_of% @Form.Pres.bot_ans := rfl

/-- `ans_of_ans_bot` follows from `ans_of_ans_bot_struct` by dropping `hr`. -/
theorem ans_of_ans_bot_of_struct {P : Pres} {G : Comp} (hs : P.struct = true) (_hr : P.resolved = true)
    (hG : P.Completes G) {S T : List ℕ} {ℓ : ℕ} (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ :=
  ans_of_ans_bot_struct hs hG h

/-- `possNo_iff_of_hom` is `Form.Pres.possNo_iff` with its right side rewritten by `ans_iff_sat`. -/
theorem possNo_iff_via_sat {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ ¬ P.Ans G S T ℓ) ↔
      ¬ Cascade.Language.sat (compInterp P P.bot) Assign.empty (routeFml S T ℓ) := by
  rw [← ans_iff_sat (P.bot_completes hr)]
  exact P.possNo_iff hs hr S T ℓ

/-- `ans_top_of_hom` is `Form.Pres.ans_top` with an extra hypothesis that its statement does not need (the release
proof of `ans_top_of_hom` uses `htop`; this proof shows the statement holds without it). -/
theorem ans_top_of_completes_top {P : Pres} {G : Comp} (hG : P.Completes G) (_htop : P.Completes P.top)
    {S T : List ℕ} {ℓ : ℕ} (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ :=
  P.ans_top hG h

/-- `possYes_iff_of_hom` follows from `Form.Pres.possYes_iff` and `ans_iff_sat`. -/
theorem possYes_iff_via_sat (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true) (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔
      Cascade.Language.sat (compInterp P P.top) Assign.empty (routeFml S T ℓ) := by
  rw [← ans_iff_sat (P.top_completes h1 h2), P.possYes_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩

/-! ### The named statements are the release declarations' statements

Each theorem below is `rfl` on the two declarations' types, so the identification of the bridges above with the
release's `Cascade.Language.Completions` lemmas is checked by the kernel rather than by reading. -/

/-- `possNo_iff_via_sat` states exactly `possNo_iff_of_hom`. -/
theorem possNo_iff_of_hom_type_eq : type_of% @possNo_iff_of_hom = type_of% @possNo_iff_via_sat := rfl

/-- `possYes_iff_via_sat` states exactly `possYes_iff_of_hom`. -/
theorem possYes_iff_of_hom_type_eq : type_of% @possYes_iff_of_hom = type_of% @possYes_iff_via_sat := rfl

/-- `ans_top_of_completes_top` states exactly `ans_top_of_hom`. -/
theorem ans_top_of_hom_type_eq : type_of% @ans_top_of_hom = type_of% @ans_top_of_completes_top := rfl

/-- `ans_of_ans_bot_of_struct` states exactly `ans_of_ans_bot`. -/
theorem ans_of_ans_bot_type_eq' : type_of% @ans_of_ans_bot = type_of% @ans_of_ans_bot_of_struct := rfl

end CE17Lex.Bridges
