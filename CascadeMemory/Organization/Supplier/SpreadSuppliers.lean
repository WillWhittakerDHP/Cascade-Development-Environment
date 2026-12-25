import CascadeMemory.Organization.Supplier.Splicing
import CascadeMemory.Reference.Locality.AtomMaps
import Mathlib.Data.Nat.Pairing

/-!
# Questions about any supplier are questions about an organization

A supplier of the structural relations obeys no law, an organization's obeys five.  One fixed renaming of the wholes
in a formula removes the difference: each structural atom is asked of a whole of its own (`own`).  Any supplier
becomes one with the laws when its atoms are put at these wholes (`spread`, `organizational_spread`), and the renamed
question has there, under the renamed constraints and laws, the answer that the question had
(`semanticAnswerA_spread`).  So for any finite list of questions about an arbitrary supplier there is a well-formed
organization that gives the renamed questions the same answers (`exists_org_question`).  The renaming depends on
neither the supplier nor the question.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.SpreadSuppliers

open Reference Realization

/-- Each structural atom is asked of a whole of its own.  Nothing depends on the supplier, the input or the question. -/
def own : Fml → Fml
  | .not p => .not (own p)
  | .and p q => .and (own p) (own q)
  | .or p q => .or (own p) (own q)
  | .allQ p q => .allQ (own p) (own q)
  | .someQ p q => .someQ (own p) (own q)
  | .constituent X t => .constituent (Nat.pair 0 X) t
  | .member X t => .member (Nat.pair 1 X) t
  | .inComponent X c t => .inComponent (Nat.pair 2 (Nat.pair X c)) 0 t
  | .reaches t Y ℓ => .reaches t (Nat.pair 3 (Nat.pair Y ℓ)) 1
  | φ => φ

/-- Any supplier as one with the laws, each of its atoms at a whole of its own. -/
def spread (A : Atoms) : Atoms :=
  let S : ℕ → ℕ → Prop := fun Y b => (Y.unpair.1 = 0 ∧ A.constituent Y.unpair.2 b) ∨ (Y.unpair.1 = 1 ∧
    A.member Y.unpair.2 b) ∨
    (Y.unpair.1 = 2 ∧ A.inComponent Y.unpair.2.unpair.1 Y.unpair.2.unpair.2 b)
  ⟨S, fun Y b => Y.unpair.1 = 1 ∧ A.member Y.unpair.2 b,
    fun Y c b => Y.unpair.1 = 2 ∧ c = 0 ∧ A.inComponent Y.unpair.2.unpair.1 Y.unpair.2.unpair.2 b,
    fun b Y ℓ => S Y b ∨ (Y.unpair.1 = 3 ∧ 1 ≤ ℓ ∧ A.reaches b Y.unpair.2.unpair.1 Y.unpair.2.unpair.2)⟩

theorem organizational_spread (A : Atoms) : Organizational (spread A) := by
  refine ⟨fun Y b => ⟨fun h => h.resolve_right (by omega), .inl⟩, fun Y b ℓ => Or.imp_right fun h => ⟨h.1, by omega,
    h.2.2⟩,
    fun Y b h => .inr (.inl h), ?_, fun Y b c₁ c₂ _ h₁ h₂ _ => .inl (h₁.2.1.trans h₂.2.1.symm)⟩
  rintro Y ⟨c, b₀, h2, -⟩ b
  refine ⟨fun h => by have := h.1; omega, ?_, fun ⟨_, h⟩ => .inr (.inr ⟨h2, h.2.2⟩)⟩
  rintro (h | h | h)
  · omega
  · omega
  · exact ⟨0, h2, rfl, h.2⟩

theorem fsemA_own (A : Atoms) (n : ℕ) (W : World) (L : List Law) (env : List ℕ) (φ : Fml) :
    fsemA (spread A) n W (L.map fun lw => { lw with body := own lw.body }) env (own φ) ↔ fsemA A n W L env φ := by
  refine fsemA_atomMap (T := own) (P := fun _ => True) (D := Eq) {} (fun _ => rfl)
    (fun a ha _ env env' he L L' => ?_) L env env φ (fun _ _ _ lw _ => atomwise_true lw.body)
    (fun _ => rfl) (atomwise_true φ)
  cases a <;> simp only [Atomic] at ha <;> simp [own, fsemA, he, spread]

/-- The input with every constraint and law asked at wholes of its own. -/
def ownInput (I : InputA) : InputA :=
  { I with constraints := I.constraints.map own, laws := I.laws.map fun lw => { lw with body := own lw.body } }

/-- The question asked at wholes of its own. -/
def ownQ (q : Question) : Question := ⟨own q.presup, own q.body⟩

theorem semanticAnswerA_spread (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerA (spread A) (ownInput I) (ownQ q) = semanticAnswerA A I q := by
  have hf W φ := fsemA_own A I.nDesc W I.laws [] φ
  have ha W : AdmissibleA (spread A) (ownInput I) W ↔ AdmissibleA A I W :=
    ⟨fun h => ⟨h.dom, h.exist, fun c hc => (hf W c).1 (h.cons _ (List.mem_map_of_mem hc)), h.rep⟩,
      fun h => ⟨h.dom, h.exist, fun c hc => by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
        exact (hf W c).2 (h.cons c hc'), h.rep⟩⟩
  have hw W : answerOfA (spread A) (ownInput I) (ownQ q) W = answerOfA A I q W := by
    simp only [answerOfA, ownQ]; congr 1
    · exact propext (hf W _)
    · congr 1; exact propext (hf W _)
  have hp a : PossibleAnsA (spread A) (ownInput I) (ownQ q) a ↔ PossibleAnsA A I q a :=
    exists_congr fun W => and_congr (ha W) (by rw [hw])
  unfold semanticAnswerA possSemA
  congr 2 <;> exact decide_eq_decide.2 (hp _)

theorem exists_org_question (A : Atoms) (I : InputA) (qs : List Question) : ∃ J : Input, J.org.wellFormed = true ∧
    J.toA = ownInput I ∧ ∀ q ∈ qs, semanticAnswer J (ownQ q) = semanticAnswerA A I q := by
  obtain ⟨O, hO, -, -, h⟩ := exists_org_agree (organizational_spread A)
    (qs.flatMap fun q => relevantKeys (ownInput I) (ownQ q)) (ownInput I).candBearers 0
  let I' := ownInput I
  refine ⟨⟨I'.nDesc, I'.cands, O, I'.reports, I'.policy, I'.constraints, I'.laws⟩, hO, rfl, fun q hq => ?_⟩
  rw [_root_.Organization.Atoms.semanticAnswer_eq, ← semanticAnswerA_spread A I q]
  exact semanticAnswerA_congr fun k hk b hb => h k (List.mem_flatMap.2 ⟨q, hq, hk⟩) b hb

end Cascade.Organization.Supplier.SpreadSuppliers
