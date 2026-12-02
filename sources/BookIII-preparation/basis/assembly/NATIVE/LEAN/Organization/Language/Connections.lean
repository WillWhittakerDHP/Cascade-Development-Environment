import Cascade.Language.Routes

/-!
# Organization.Language.Connections — adding a connection to a complete structure

A complete leaf graph is an interpretation of the completion signature
(`Cascade.Language.Completions.compInterp`).  Adding one connection keeps the leaves and the
owners, so the identity of leaves is a homomorphism into the extended structure
(`addEdge_hom`): every positive existential sentence true before the addition — every route
question in particular (`Cascade.Language.Completions.routeFml_posEx`) — stays true after it
(`addEdge_posEx`).  A completion family that contains a structure together with all its licensed
extensions therefore cannot determine a sentence in which the connection symbol occurs negatively
unless the extensions agree on it.  The sentence "every leaf has at most one outgoing connection"
(`atMostOneOut`) is such a sentence: true of a structure with one connection and false once a
second connection from the same leaf is added (`AtMostOne.broken_by_addition`).  This is the
obstruction met by presentations as rivals of an organization that carries an at-most-one
constraint.
-/

namespace Organization.Language

open Cascade.Language Cascade.Language.Completions Form

/-- The structure with one more connection. -/
def addEdge (G : Comp) (e : Edge) : Comp := ⟨G.leaves, G.owner, e :: G.E⟩

/-- **Adding a connection is a homomorphism** of the interpretations (the identity on leaves). -/
def addEdge_hom (P : Pres) (G : Comp) (e : Edge) :
    Hom (compInterp P G) (compInterp P (addEdge G e)) where
  toFun := fun a => a
  dom _ _ h := h
  const _ _ h := by cases h
  holds r es h := by
    match r, es, h with
    | .edge, [a, b], h => exact List.mem_cons_of_mem _ h
    | .den x, [a], h => exact h

/-- **Positive existential sentences survive the addition of a connection.** -/
theorem addEdge_posEx (P : Pres) (G : Comp) (e : Edge) {φ : Formula compSig} (hφ : φ.PosEx)
    (h : sat (compInterp P G) Assign.empty φ) : sat (compInterp P (addEdge G e)) Assign.empty φ :=
  (addEdge_hom P G e).sentence_of_posEx hφ h

/-- **Route answers survive the addition of a connection.** -/
theorem addEdge_ans (P : Pres) {G : Comp} (hG : P.Completes G) {e : Edge}
    (hG' : P.Completes (addEdge G e)) {S T : List ℕ} {ℓ : ℕ} (h : P.Ans G S T ℓ) :
    P.Ans (addEdge G e) S T ℓ := by
  rw [ans_iff_sat hG] at h
  rw [ans_iff_sat hG']
  exact addEdge_posEx P G e (routeFml_posEx S T ℓ) h

/-- "Every leaf has at most one outgoing connection": the connection symbol occurs negatively. -/
def atMostOneOut : Formula compSig :=
  .all 0 CSort.leaf (.all 1 CSort.leaf (.all 2 CSort.leaf
    (.or (.not (.rel CRel.edge [.var 0, .var 1]))
      (.or (.not (.rel CRel.edge [.var 0, .var 2])) (.eq (.var 1) (.var 2))))))

namespace AtMostOne

/-- The empty presentation (no referent); only the connection symbol matters here. -/
def P : Pres := ⟨[], [], [], [], [], [], [], []⟩

/-- Three leaves and one connection `0 → 1`. -/
def G : Comp := ⟨[0, 1, 2], fun _ => none, [(0, 1)]⟩

/-- **The at-most-one sentence holds before the addition and fails after it.** -/
theorem broken_by_addition :
    sat (compInterp P G) Assign.empty atMostOneOut ∧
      ¬ sat (compInterp P (addEdge G (0, 2))) Assign.empty atMostOneOut := by
  constructor
  · intro a _ b _ c _
    simp only [sat, Term.evalList, Term.eval, Function.update, compInterp, compHolds, G]
    by_cases hb : (a, b) = (0, 1)
    · by_cases hc : (a, c) = (0, 1)
      · right; right
        simp only [Prod.mk.injEq] at hb hc
        exact ⟨c, by simp [hb.2, hc.2], by simp [hc.2]⟩
      · right; left
        rintro ⟨es, hes, h⟩
        simp at hes; subst hes
        simp at h; exact hc (by simp [h.1, h.2])
    · left
      rintro ⟨es, hes, h⟩
      simp at hes; subst hes
      simp at h; exact hb (by simp [h.1, h.2])
  · intro h
    have := h 0 (by simp [compInterp, addEdge, G]) 1 (by simp [compInterp, addEdge, G])
      2 (by simp [compInterp, addEdge, G])
    simp only [sat, Term.evalList, Term.eval, Function.update, compInterp, compHolds, addEdge, G] at this
    rcases this with h1 | h1 | h1
    · exact h1 ⟨[0, 1], by simp, by simp⟩
    · exact h1 ⟨[0, 2], by simp, by simp⟩
    · obtain ⟨e, h1, h2⟩ := h1
      simp at h1 h2
      omega

end AtMostOne

end Organization.Language
