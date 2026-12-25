import Cascade.Bracket
import Cascade.Language.Canonical
import Cascade.Language.Sandwich
import CascadeMemory.Organization.Rival.PossibleAnswers.ShapeCriterion

/-!
# When one presentation settles all that another does

Let two presentations be sound in containment and resolved.  Every positive existential sentence that holds in all
completions of the first holds in all completions of the second iff the least completion of the first maps into that of
the second (`certain_imp_iff`).

Let each of two presentations have a completion.  Every such sentence that holds in some completion of the first holds
in some completion of the second iff the greatest completion of the first maps into that of the second
(`possible_imp_iff`).  Each is thus one search for a homomorphism between two finite structures.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form Cascade.Language Cascade.Language.Completions
open Cascade.Organization.Rival.PossibleAnswers (compTable table_exact)

/-- The relation symbols and the sort that a completion uses. -/
def compSupport (P : Pres) (G : Comp) : (compTable P G).Support where
  sorts := [CSort.leaf]
  rels := CRel.edge :: (G.leaves.flatMap fun a => ((G.owner a).map P.ups).getD []).map CRel.den
  names := []
  sorts_cover s _ _ := by cases s; exact List.mem_singleton_self _
  rels_cover r es h := by
    cases r with
    | edge => exact List.mem_cons_self
    | den x =>
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, ?_, rfl⟩)
      have h' : es ∈ (G.leaves.filter fun a => P.denB G x a).map (fun a => [a]) := h
      obtain ⟨a, ha, -⟩ := List.mem_map.1 h'
      obtain ⟨hl, hd⟩ := List.mem_filter.1 ha
      obtain ⟨o, ho, hx⟩ := P.denB_iff.1 hd
      exact List.mem_flatMap.2 ⟨a, hl, by simpa [ho] using hx⟩
  names_cover _ _ h := by cases h

theorem compTable_visible {P : Pres} {G : Comp} (hG : P.Completes G) : (compTable P G).toInterp.Visible := by
  rw [table_exact]
  intro r es h a ha
  refine .inl ⟨CSort.leaf, ?_⟩
  change a ∈ G.leaves
  match r, es, h, ha with
  | .edge, [u, v], h, ha =>
    rcases List.mem_pair.1 ha with rfl | rfl
    exacts [(hG.edges _ h).1, (hG.edges _ h).2]
  | .den x, [u], h, ha => rw [List.mem_singleton.1 ha]; exact h.1

variable {P Q : Pres}

theorem certain_imp_iff (hsP : P.struct = true) (hrP : P.resolved = true) (hsQ : Q.struct = true)
    (hrQ : Q.resolved = true) :
    (∀ φ : Formula compSig, φ.PosEx → (∀ I ∈ completions P, sat I Assign.empty φ) →
        ∀ I ∈ completions Q, sat I Assign.empty φ) ↔ HomLE (compInterp P P.bot) (compInterp Q Q.bot) := by
  have hv := compTable_visible (P.bot_completes hrP)
  have hb := Bracket.bottoms_of_mem (le := HomLE) (bot_mem hrP) (bot_maps hsP)
  have h := table_exact P P.bot
  rw [← h] at hb ⊢
  refine Iff.trans (forall₂_congr fun φ hφ => ?_) (Table.hom_iff_posEx (compSupport P _) hv _).symm
  rw [Bracket.forall_iff hb (posEx_mono hφ),
    Bracket.forall_iff (Bracket.bottoms_of_mem (bot_mem hrQ) (bot_maps hsQ)) (posEx_mono hφ)]

theorem possible_imp_iff (hP : ∃ G, P.Completes G) (hQ : ∃ G, Q.Completes G) :
    (∀ φ : Formula compSig, φ.PosEx → (∃ I ∈ completions P, sat I Assign.empty φ) →
        ∃ I ∈ completions Q, sat I Assign.empty φ) ↔ HomLE (compInterp P P.top) (compInterp Q Q.top) := by
  have top {P : Pres} (h : ∃ G, P.Completes G) : P.Completes P.top :=
    P.top_completes (P.nonempty_iff.1 h).1 (P.nonempty_iff.1 h).2
  have ht := Bracket.tops_of_mem (le := HomLE) (Γ := completions P) ⟨_, top hP, rfl⟩ (top_maps (P := P))
  have hq := Bracket.tops_of_mem (le := HomLE) (Γ := completions Q) ⟨_, top hQ, rfl⟩ (top_maps (P := Q))
  have h := table_exact P P.top
  rw [← h] at ht ⊢
  refine Iff.trans (forall₂_congr fun φ hφ => ?_)
    (Table.hom_iff_posEx (compSupport P _) (compTable_visible (top hP)) _).symm
  rw [Bracket.exists_iff ht (posEx_mono hφ),
    Bracket.exists_iff hq (posEx_mono hφ)]

end Cascade.Form.Pres
