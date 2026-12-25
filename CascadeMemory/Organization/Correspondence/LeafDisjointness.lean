import Cascade.Correspondence.Harel
import CascadeMemory.FinHigraph.Descendants.Cyclic
import CascadeMemory.Organization.Correspondence.SpuriousTuples

/-!
# The disjointness check after grafting cells

The old nodes come from sources with no containment between them, and new childless cells are put below old nodes, each
below at most one node of every source.  The grafted scheme passes Harel's printed disjointness check iff the old one
does and no node that receives a cell is, or lies below, two differently labelled children of one parent
(`graft_disjoint_iff`).  The labels on the cells are arbitrary.
Reflexive disjointness of the sources is sufficient (`graft_disjoint_of_reflexive`) but not necessary:
`Hgap` fails it, and grafted passes the printed check iff no cell is put below its blob 1 (`Hgap_graft_disjoint_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.JoinTranslation
open Relation FinHigraph FinHigraph.Separations

/-- Children of one parent with different labels have no common strict descendant, for the child relation `child`. -/
def PrintedDisjoint {N L : Type*} (child : N → N → Prop) (label : N → N → L) : Prop :=
  ∀ x y z, child x y → child x z → label x y ≠ label x z → ∀ a, ¬ (TransGen child y a ∧ TransGen child z a)

variable {N K S L : Type*} {child : N → N → Prop} {att : K → N → Prop} {src : N → S} {label : N → N → L}
  {label' : N ⊕ K → N ⊕ K → L}

theorem graft_disjoint_iff (hs : ∀ a b, child a b → src a = src b)
    (hatt : ∀ k a b, att k a → att k b → src a = src b → a = b)
    (hl : ∀ a b, label' (.inl a) (.inl b) = label a b) :
    PrintedDisjoint (graft child att) label' ↔ PrintedDisjoint child label ∧
      ∀ x y z, child x y → child x z → label x y ≠ label x z →
        ∀ k a, att k a → ¬ (ReflTransGen child y a ∧ ReflTransGen child z a) := by
  have key {x y z} (hy : child x y) (hz : child x z) (e : N ⊕ K) :=
    graft_common_descendant_iff (child := child) hs hatt ((hs x y hy).symm.trans (hs x z hz)) (x := e)
  constructor
  · refine fun h => ⟨fun x y z hy hz hn a ha => ?_, fun x y z hy hz hn k a hk ha => ?_⟩
    · exact h (.inl x) (.inl y) (.inl z) hy hz (by simpa only [hl]) _ ((key hy hz _).2 (.inl ⟨a, rfl, ha⟩))
    · exact h (.inl x) (.inl y) (.inl z) hy hz (by simpa only [hl]) _ ((key hy hz _).2 (.inr ⟨k, a, rfl, hk, ha⟩))
  · rintro ⟨h1, h2⟩ (x | x) (y | y) (z | z) hy hz hn a ha
    · obtain ⟨b, -, hb⟩ | ⟨k, b, -, hk, hb⟩ := (key hy hz a).1 ha
      · exact h1 x y z hy hz (by simpa only [hl] using hn) b hb
      · exact h2 x y z hy hz (by simpa only [hl] using hn) k b hk hb
    all_goals first
      | exact hy.elim
      | obtain ⟨_, h, _⟩ := (TransGen.head'_iff).1 ha.1; exact h.elim
      | obtain ⟨_, h, _⟩ := (TransGen.head'_iff).1 ha.2; exact h.elim

theorem graft_disjoint_of_reflexive (hs : ∀ a b, child a b → src a = src b)
    (hatt : ∀ k a b, att k a → att k b → src a = src b → a = b)
    (hl : ∀ a b, label' (.inl a) (.inl b) = label a b)
    (h : ∀ x y z, child x y → child x z → label x y ≠ label x z →
      ∀ a, ¬ (ReflTransGen child y a ∧ ReflTransGen child z a)) : PrintedDisjoint (graft child att) label' :=
  (graft_disjoint_iff hs hatt hl).2
    ⟨fun x y z hy hz hn a ha => h x y z hy hz hn a ⟨ha.1.to_reflTransGen, ha.2.to_reflTransGen⟩,
      fun x y z hy hz hn _ a _ => h x y z hy hz hn a⟩

theorem Hgap_graft_disjoint_iff {att : K → Fin 3 → Prop} {label' : Fin 3 ⊕ K → Fin 3 ⊕ K → ℕ}
    (hatt : ∀ k a b, att k a → att k b → a = b) (hl : ∀ a b, label' (.inl a) (.inl b) = Hgap.comp a b) :
    Hgap.disjointStar = false ∧ (PrintedDisjoint (graft Hgap.SubRel att) label' ↔ ∀ k, ¬ att k 1) := by
  have hd {x y} : TransGen Hgap.SubRel x y ↔ y ∈ Hgap.desc x := (Descendants.mem_desc Hgap).symm
  have hr {x y} : ReflTransGen Hgap.SubRel x y ↔ y ∈ x :: Hgap.desc x := (Descendants.mem_cons_desc Hgap).symm
  refine ⟨by decide, (graft_disjoint_iff (src := fun _ => ()) (fun _ _ _ => rfl) (fun k a b h h' _ => hatt k a b h h')
    hl).trans ⟨fun h k hk => ?_, fun h => ⟨?_, ?_⟩⟩⟩
  · exact h.2 0 1 2 (show 1 ∈ Hgap.sub 0 by decide) (show 2 ∈ Hgap.sub 0 by decide) (by decide) k 1 hk
      (by simp only [hr]; decide)
  · have key : ∀ x, ∀ y ∈ Hgap.sub x, ∀ z ∈ Hgap.sub x, Hgap.comp x y ≠ Hgap.comp x z →
        ∀ a, ¬ (a ∈ Hgap.desc y ∧ a ∈ Hgap.desc z) := by decide
    exact fun x y z hy hz hn a ha => key x y hy z hz hn a (by simpa only [hd] using ha)
  · have key : ∀ x, ∀ y ∈ Hgap.sub x, ∀ z ∈ Hgap.sub x, Hgap.comp x y ≠ Hgap.comp x z →
        ∀ a, a ∈ y :: Hgap.desc y ∧ a ∈ z :: Hgap.desc z → a = 1 := by decide
    exact fun x y z hy hz hn k a hk ha => h k (key x y hy z hz hn a (by simpa only [hr] using ha) ▸ hk)

end Cascade.Organization.Correspondence.JoinTranslation
