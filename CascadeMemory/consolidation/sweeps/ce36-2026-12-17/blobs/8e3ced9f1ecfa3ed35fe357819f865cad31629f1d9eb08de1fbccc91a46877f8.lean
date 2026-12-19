import Cascade.Reference.Supplier

/-!
# Cascade.Reference.Locality — what a formula can see of an interpretation

Under any atom supplier, a formula's meaning depends on an interpretation only through the references
of descriptions, the existence flags, and attribute values **at bearers some description refers to**
(`fsemA_local`).  Hence changing an attribute of a bearer that no description refers to preserves
admissibility and the answer of every polar question (`unreferred_invisibleA`): such an attribute is
invisible to every question.  (Supplier locality — agreement of two suppliers at the keys a question
reads — is `fsemA_congr`; this module is the interpretation side.)
-/

namespace Cascade.Reference

-- REUSE whole-goal probe: Cascade.Reference.fsemA_local
set_option maxHeartbeats 80000 in
#time example {A : Atoms} {nDesc : Nat} {W W' : World} (href : ∀ d, W'.ref d = W.ref d)
    (hex : W'.ex = W.ex) (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), fsemA A nDesc W' L env φ ↔ fsemA A nDesc W L env φ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Reference.fsemA_local
/-- **Locality (interpretation side).** -/
theorem fsemA_local {A : Atoms} {nDesc : Nat} {W W' : World} (href : ∀ d, W'.ref d = W.ref d)
    (hex : W'.ex = W.ex) (hval : ∀ a d b, W.ref d = some b → W'.val a b = W.val a b) :
    ∀ (L : List Law) (env : List Nat) (φ : Fml), fsemA A nDesc W' L env φ ↔ fsemA A nDesc W L env φ
  | L, env, .tt => by rw [fsemA, fsemA]
  | L, env, .ff => by rw [fsemA, fsemA]
  | L, env, .not p => by rw [fsemA, fsemA, fsemA_local href hex hval L env p]
  | L, env, .and p q => by
    rw [fsemA, fsemA, fsemA_local href hex hval L env p, fsemA_local href hex hval L env q]
  | L, env, .or p q => by
    rw [fsemA, fsemA, fsemA_local href hex hval L env p, fsemA_local href hex hval L env q]
  | L, env, .denotes t => by rw [fsemA, fsemA, href]
  | L, env, .exists_ b => by rw [fsemA, fsemA, hex]
  | L, env, .refIs t b => by rw [fsemA, fsemA, href]
  | L, env, .coref t u => by rw [fsemA, fsemA, href, href]
  | L, env, .attrIs a t v => by
    rw [fsemA, fsemA, href]
    exact exists_congr fun b => and_congr_right fun hb => by rw [hval a _ b hb]
  | L, env, .constituent X t => by rw [fsemA, fsemA, href]
  | L, env, .member X t => by rw [fsemA, fsemA, href]
  | L, env, .inComponent X c t => by rw [fsemA, fsemA, href]
  | L, env, .reaches t Y ℓ => by rw [fsemA, fsemA, href]
  | L, env, .law i args => by
    rw [fsemA, fsemA]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact fsemA_local href hex hval (L.take i) _ lw.body
    · exact Iff.rfl
  | L, env, .allQ κ p => by
    rw [fsemA, fsemA]
    exact forall_congr' fun x => imp_congr_right fun _ => imp_congr
      (fsemA_local href hex hval L _ κ) (fsemA_local href hex hval L _ p)
  | L, env, .someQ κ p => by
    rw [fsemA, fsemA]
    exact exists_congr fun x => and_congr_right fun _ => and_congr
      (fsemA_local href hex hval L _ κ) (fsemA_local href hex hval L _ p)
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- The interpretation `W` with attribute `a` of bearer `b` set to `v`. -/
def setAttr (W : World) (a b : Nat) (v : Bool) : World :=
  { W with val := fun a' b' => if a' = a ∧ b' = b then v else W.val a' b' }

-- REUSE whole-goal probe: Cascade.Reference.unreferred_invisibleA
set_option maxHeartbeats 80000 in
#time example (A : Atoms) (I : InputA) (q : Question) (W : World)
    (a b : Nat) (v : Bool) (hb : ∀ d, W.ref d ≠ some b) :
    (AdmissibleA A I (setAttr W a b v) ↔ AdmissibleA A I W) ∧
      answerOfA A I q (setAttr W a b v) = answerOfA A I q W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Reference.unreferred_invisibleA
/-- **Unreferred bearers are invisible.**  Changing an attribute of a bearer that no description
refers to preserves admissibility and the answer of every polar question. -/
theorem unreferred_invisibleA (A : Atoms) (I : InputA) (q : Question) (W : World)
    (a b : Nat) (v : Bool) (hb : ∀ d, W.ref d ≠ some b) :
    (AdmissibleA A I (setAttr W a b v) ↔ AdmissibleA A I W) ∧
      answerOfA A I q (setAttr W a b v) = answerOfA A I q W := by
  have hval : ∀ a' d b', W.ref d = some b' → (setAttr W a b v).val a' b' = W.val a' b' := by
    intro a' d b' hd
    have : b' ≠ b := fun h => hb d (h ▸ hd)
    simp [setAttr, this]
  have hloc := fun L env φ =>
    fsemA_local (A := A) (nDesc := I.nDesc) (W := W) (W' := setAttr W a b v)
      (fun _ => rfl) rfl hval L env φ
  have hrep : ∀ r : Report, ∀ p : Policy, reportHolds (setAttr W a b v) r p ↔ reportHolds W r p := by
    intro r p
    cases p with
    | record => exact Iff.rfl
    | ifDenotes =>
      exact forall_congr' fun b' => imp_congr_right fun hd => by
        rw [show (setAttr W a b v).val r.attr b' = W.val r.attr b' from hval _ _ _ hd]
    | strict =>
      exact exists_congr fun b' => and_congr_right fun hd => by
        rw [show (setAttr W a b v).val r.attr b' = W.val r.attr b' from hval _ _ _ hd]
  refine ⟨⟨fun h => ⟨h.dom, h.exist, fun c hc => (hloc _ _ c).1 (h.cons c hc),
      fun r hr => (hrep r _).1 (h.rep r hr)⟩,
    fun h => ⟨h.dom, h.exist, fun c hc => (hloc _ _ c).2 (h.cons c hc),
      fun r hr => (hrep r _).2 (h.rep r hr)⟩⟩, ?_⟩
  have hp := hloc I.laws [] q.presup
  have hq := hloc I.laws [] q.body
  unfold answerOfA
  by_cases h1 : fsemA A I.nDesc W I.laws [] q.presup
  · have h1' := hp.2 h1
    by_cases h2 : fsemA A I.nDesc W I.laws [] q.body
    · rw [if_pos h1', if_pos h1, if_pos (hq.2 h2), if_pos h2]
    · rw [if_pos h1', if_pos h1, if_neg (fun h => h2 (hq.1 h)), if_neg h2]
  · rw [if_neg (fun h => h1 (hp.1 h)), if_neg h1]

end Cascade.Reference
