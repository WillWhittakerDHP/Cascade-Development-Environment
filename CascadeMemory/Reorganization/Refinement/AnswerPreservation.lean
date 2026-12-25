import CascadeMemory.Reorganization.Refinement.Directional

/-!
# Correspondences keep answers

`fsem_org` at the level of answers.  If constituency, and each further kind of organizational atom that the constraints
and the question use, correspond on bearers that include every candidate, and no law reads the organization, then the
input with the new organization and its constraints renamed by `Fml.mapOrg` answers the renamed question as before.
On the old bearers `Refines` gives the first, and the others follow under further premises
(`Refines.memberCorrespondence`, `Refines.atomCorrespondence_of_tree`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

theorem semanticAnswer_org {I : Input} {O' : Org} {g : ℕ → ℕ} {bs : ℕ → Prop} {m ic r : Bool}
    (hb : ∀ b, I.candidateBearer b → bs b) (hcc : ConstituencyCorrespondence I.org O' g bs)
    (hm : m = true → MemberCorrespondence I.org O' g bs) (hic : ic = true → InComponentCorrespondence I.org O' g bs)
    (hr : r = true → ReachCorrespondence I.org O' g bs) (hc : ∀ c ∈ I.constraints, c.orgOK m ic r = true)
    (hL : LawsOrgFree I.laws) {q : Question} (hq : q.presup.orgOK m ic r = true ∧ q.body.orgOK m ic r = true) :
    semanticAnswer { I with org := O', constraints := I.constraints.map (Fml.mapOrg g) }
      ⟨q.presup.mapOrg g, q.body.mapOrg g⟩ = semanticAnswer I q := by
  classical
  set I' : Input := { I with org := O', constraints := I.constraints.map (Fml.mapOrg g) }
  have hfs W (hd : ∀ d, W.ref d ∈ I.candOf d) φ (hφ : φ.orgOK m ic r = true) :
      fsem I' W I'.laws [] (φ.mapOrg g) ↔ fsem I W I.laws [] φ :=
    fsem_org I I' rfl g bs m ic r hcc hm hic hr W (fun d b e => hb b ⟨d, e ▸ hd d⟩) I.laws [] φ hL hφ
  have hadm W : Admissible I' W ↔ Admissible I W :=
    ⟨fun h => ⟨h.dom, h.exist, fun c hm => (hfs W h.dom c (hc c hm)).1 (h.cons _ (List.mem_map_of_mem hm)), h.rep⟩,
      fun h => ⟨h.dom, h.exist, fun c hm => by
        obtain ⟨c, hm', rfl⟩ := List.mem_map.1 hm
        exact (hfs W h.dom c (hc c hm')).2 (h.cons c hm'), h.rep⟩⟩
  have hp a : PossibleAns I' ⟨q.presup.mapOrg g, q.body.mapOrg g⟩ a ↔ PossibleAns I q a :=
    exists_congr fun W => by
      rw [hadm W]
      exact and_congr_right fun h =>
        iff_of_eq (congrArg (· = a) (if_congr (hfs W h.dom _ hq.1) (if_congr (hfs W h.dom _ hq.2) rfl rfl) rfl))
  refine congrArg Verdict.ofPoss ?_
  simp only [possSem, Poss.mk.injEq, decide_eq_decide]
  exact ⟨hp _, hp _, hp _⟩

end Cascade.Reorganization.Refinement
