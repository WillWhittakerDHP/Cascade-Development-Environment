import Cascade.Reference
import Cascade.Answer.Field
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Prod

/-!
# Reports and questions about different occasions

One interpretation for each occasion is one interpretation in which every description and every bearer carries its
occasion (`joinOccasions`); bearers of different occasions are different there.  Reports and questions of one occasion
are translated into the same language (`Report.at`, `Question.at`).  A report keeps its meaning (`reportHolds_at`),
and so does a question (`answerOfA_at`).  Over the product of nonempty families, one for each occasion, a question
about one occasion has the same possible answers as over the family of that occasion (`field_at`).
-/

set_option autoImplicit false

namespace Cascade.Reference.DatedDesignation

open Cascade

/-- The description `Nat.pair o d` is `d` on the occasion `o`, and the bearer `Nat.pair o b` is `b` on that occasion.
Attributes keep their names, since the bearer carries the occasion. -/
def joinOccasions (W : ℕ → World) : World where
  ref d := ((W d.unpair.1).ref d.unpair.2).map (Nat.pair d.unpair.1)
  ex b := (W b.unpair.1).ex b.unpair.2
  val a b := (W b.unpair.1).val a b.unpair.2

/-- Each occasion may have its own organization of the wholes; their names are kept. -/
def joinAtoms (A : ℕ → Atoms) : Atoms where
  constituent X b := (A b.unpair.1).constituent X b.unpair.2
  member X b := (A b.unpair.1).member X b.unpair.2
  inComponent X c b := (A b.unpair.1).inComponent X c b.unpair.2
  reaches b Y ℓ := (A b.unpair.1).reaches b.unpair.2 Y ℓ

/-- The report `r`, made of the occasion `o`. -/
def _root_.Cascade.Report.at (r : Report) (o : ℕ) : Report := { r with desc := Nat.pair o r.desc }

/-- The formula `φ`, said of the occasion `o`, for `n` descriptions, the laws `L` and the values `env` of the variables.
Quantifiers are written out over the `n` descriptions of the occasion, and laws by their bodies. -/
def _root_.Cascade.Fml.at (n o : ℕ) : List Law → List ℕ → Fml → Fml
  | _, _, .tt => .tt
  | _, _, .ff => .ff
  | L, env, .not p => .not (p.at n o L env)
  | L, env, .and p q => .and (p.at n o L env) (q.at n o L env)
  | L, env, .or p q => .or (p.at n o L env) (q.at n o L env)
  | _, env, .denotes t => .denotes (.d (Nat.pair o (t.eval env)))
  | _, _, .exists_ b => .exists_ (Nat.pair o b)
  | _, env, .refIs t b => .refIs (.d (Nat.pair o (t.eval env))) (Nat.pair o b)
  | _, env, .coref t u => .coref (.d (Nat.pair o (t.eval env))) (.d (Nat.pair o (u.eval env)))
  | _, env, .attrIs a t v => .attrIs a (.d (Nat.pair o (t.eval env))) v
  | _, env, .constituent X t => .constituent X (.d (Nat.pair o (t.eval env)))
  | _, env, .member X t => .member X (.d (Nat.pair o (t.eval env)))
  | _, env, .inComponent X c t => .inComponent X c (.d (Nat.pair o (t.eval env)))
  | _, env, .reaches t Y ℓ => .reaches (.d (Nat.pair o (t.eval env))) Y ℓ
  | L, env, .law i args =>
      match _hL : L[i]? with
      | some lw => lw.body.at n o (L.take i) (args.map (Tm.eval env))
      | none => .ff
  | L, env, .allQ κ p =>
      (List.range n).foldr (fun x ψ => .and (.or (.not (κ.at n o L (x :: env))) (p.at n o L (x :: env))) ψ) .tt
  | L, env, .someQ κ p =>
      (List.range n).foldr (fun x ψ => .or (.and (κ.at n o L (x :: env)) (p.at n o L (x :: env))) ψ) .ff
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp _hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The question `q` of the input `I`, asked of the occasion `o`. -/
def _root_.Cascade.Question.at (q : Question) (I : InputA) (o : ℕ) : Question :=
  ⟨q.presup.at I.nDesc o I.laws [], q.body.at I.nDesc o I.laws []⟩

theorem reportHolds_at (W : ℕ → World) (r : Report) (o : ℕ) (p : Policy) :
    reportHolds (joinOccasions W) (r.at o) p ↔ reportHolds (W o) r p := by
  cases p <;> simp [reportHolds, joinOccasions, Report.at]

private theorem fsemA_foldr_and (A : Atoms) (m : ℕ) (W : World) (L : List Law) (f : ℕ → Fml) (l : List ℕ) :
    fsemA A m W L [] (l.foldr (fun x ψ => .and (f x) ψ) .tt) ↔ ∀ x ∈ l, fsemA A m W L [] (f x) := by
  induction l <;> simp_all [fsemA]

private theorem fsemA_foldr_or (A : Atoms) (m : ℕ) (W : World) (L : List Law) (f : ℕ → Fml) (l : List ℕ) :
    fsemA A m W L [] (l.foldr (fun x ψ => .or (f x) ψ) .ff) ↔ ∃ x ∈ l, fsemA A m W L [] (f x) := by
  induction l <;> simp_all [fsemA]

theorem fsemA_at (A : ℕ → Atoms) (W : ℕ → World) (n m o : ℕ) (L' L : List Law) (env : List ℕ) (φ : Fml) :
    fsemA (joinAtoms A) m (joinOccasions W) L' [] (φ.at n o L env) ↔ fsemA (A o) n (W o) L env φ := by
  fun_induction Fml.at n o L env φ
  case case15 L env i args lw hL ih => rw [fsemA]; split <;> simp_all
  case case16 L env i args hL => rw [fsemA, fsemA]; split <;> simp_all
  case case17 L env κ p h1 h2 => simp [fsemA_foldr_and, fsemA, h1, h2, imp_iff_not_or]
  case case18 L env κ p h1 h2 => simp [fsemA_foldr_or, fsemA, h1, h2]
  all_goals simp_all [fsemA, joinOccasions, joinAtoms, Tm.eval, Nat.pair_eq_pair]

theorem answerOfA_at (A : ℕ → Atoms) (W : ℕ → World) (I J : InputA) (q : Question) (o : ℕ) :
    answerOfA (joinAtoms A) J (q.at I o) (joinOccasions W) = answerOfA (A o) I q (W o) := by
  unfold answerOfA Question.at
  split_ifs <;> simp_all [fsemA_at]

theorem field_at (A : ℕ → Atoms) {Γ : ℕ → Set World} (hΓ : ∀ o, (Γ o).Nonempty) (I J : InputA) (q : Question)
    (o : ℕ) :
    Answer.Field (joinOccasions '' Set.univ.pi Γ) (answerOfA (joinAtoms A) J (q.at I o)) =
      Answer.Field (Γ o) (answerOfA (A o) I q) := by
  have h : answerOfA (joinAtoms A) J (q.at I o) ∘ joinOccasions = answerOfA (A o) I q ∘ Function.eval o :=
    funext fun W => answerOfA_at A W I J q o
  rw [← Answer.Field.comp, h, Answer.Field.comp, Set.eval_image_univ_pi (Set.univ_pi_nonempty_iff.2 hΓ)]

end Cascade.Reference.DatedDesignation
