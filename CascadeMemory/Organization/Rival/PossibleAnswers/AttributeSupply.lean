import Organization.Language.RivalTranslation

/-!
# Attributes supplied by owner

`Organization.Language.RivalTranslation.rivalFam` attributes the completions of the translated presentation freely.
Here the attribution must give attribute 0 to every leaf of certain owners (`Supplies`).  The landing is then certainly
in `S` iff these include every owner the landing may have (`certain_iff_owners`); under the full premises this is
owner 4 alone (`full_iff`).
-/
namespace Cascade.Organization.Rival.PossibleAnswers.AttributeSupply
open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

/-- Every leaf of an owner in `K` has attribute 0. -/
def Supplies (K : Nat → Prop) (G : Comp) (α : Nat → Nat → Prop) : Prop :=
  ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → K o → α 0 a

theorem lands_iff (P : Pres) (G : Comp) (α : Nat → Nat → Prop) :
    sat (attrInterp P G α) Assign.empty landsInS ↔
    ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, (a,b) ∈ G.E ∧ P.den G 1 a ∧ α 0 b := by
  simp only [landsInS,sat,Term.evalList,Term.eval,Function.update,attrInterp]
  simp [attrHolds,compHolds]
  constructor
  · rintro ⟨a,ha,b,hb,e,⟨_,d⟩,_,u⟩; exact ⟨a,ha,b,hb,e,d,u⟩
  · rintro ⟨a,ha,b,hb,e,d,u⟩; exact ⟨a,ha,b,hb,e,⟨ha,d⟩,hb,u⟩

theorem certain_iff_owners (T : Prem) (K : Nat → Prop) :
    (∀ G, (τ T).Completes G → ∀ α, Supplies K G α → sat (attrInterp (τ T) G α) Assign.empty landsInS) ↔
    ∀ n < 3, (τ T).lic (some 1) (some (refOf n)) = true → K (refOf n) := by
  constructor
  · intro h n hn hlic
    let G := Gl (leafOf n) (refOf n)
    let α := fun (_ : Nat) a => ∃ o, G.owner a = some o ∧ K o
    have hG : (τ T).Completes G := Gl_completes _ _ (leaf_ref n) hlic
    have hα : Supplies K G α := fun _ _ o ho hk => ⟨o,ho,hk⟩
    obtain ⟨a,ha,b,hb,e,_,o,ho,hk⟩ := (lands_iff _ _ _).mp (h G hG α hα)
    have he : (a,b) = (1,leafOf n) := List.mem_singleton.mp e
    have eb := congrArg Prod.snd he
    change b = leafOf n at eb
    rw [eb] at ho
    have howner : G.owner (leafOf n) = some (refOf n) := Gl_owner_leaf n
    exact Option.some.inj (ho.symm.trans howner) ▸ hk
  · intro hk G hG α hα
    obtain ⟨f1,f3,_,_,hkn,_,_,_,_⟩ := variant_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
    obtain ⟨f,hf,⟨o,ho,h1⟩,⟨o',ho',h2⟩⟩ := hG.kn _ hkn
    have hl := hG.edges f hf
    have hoH := (hG.own f.1 hl.1 o ho).1
    have ho'H := (hG.own f.2 hl.2 o' ho').1
    have hq : o = 1 := f1 o ((τ T).mem_refs_of_isHolder hoH) h1
    subst hq
    have hlic := hG.lic f hf
    rw [ho,ho'] at hlic
    apply (lands_iff _ _ _).mpr
    refine ⟨f.1,hl.1,f.2,hl.2,hf,⟨1,ho,h1⟩,hα f.2 hl.2 o' ho' ?_⟩
    rcases f3 o' ((τ T).mem_refs_of_isHolder ho'H) ho'H h2 with rfl | rfl | rfl
    · exact hk 0 (by decide) hlic
    · exact hk 1 (by decide) hlic
    · exact hk 2 (by decide) hlic

theorem full_iff (K : Nat → Prop) :
    (∀ G, (τ full).Completes G → ∀ α, Supplies K G α →
       sat (attrInterp (τ full) G α) Assign.empty landsInS) ↔ K 4 := by
  rw [certain_iff_owners]
  constructor
  · intro h; exact h 1 (by decide) (by decide)
  · intro h n hn hl
    have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases e with rfl | rfl | rfl
    · exact absurd hl (by decide)
    · exact h
    · exact absurd hl (by decide)

end Cascade.Organization.Rival.PossibleAnswers.AttributeSupply
