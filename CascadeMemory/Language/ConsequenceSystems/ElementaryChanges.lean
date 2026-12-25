import CascadeMemory.Language.ConsequenceSystems.ClosedSets
import Mathlib.Order.Hom.Lattice

/-!
# Changes that are elementary identifications

A consequence system `cl` says what else each set of facts brings with it.  `embeds_elementary_iff` says when finitely
many facts can be read as identifications of the points of a nonempty carrier, faithfully in the order of closed sets
and so that granting one fact merges at most two blocks: exactly when each fact is itself the identification of a pair
and consequence is what those identifications generate over some initial identification.

Undirected links qualify, both as a set of links, whether links are added or deleted (`exists_link_identifications`),
and as the grouping they generate (`eqvGen_setoid_add`).  Among three or more vertices the lattice of what reaches
what along directed arcs is isomorphic to no upper modular lattice (`reachability_not_iso`), and so neither to the
lattice of identifications of a type (`setoid_isUpperModularLattice`) nor to a distributive lattice.
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems.ElementaryChanges

open Cascade.Language.Identifications.DistributiveEncoding (pairSetoid pair_rel)

variable {E M V : Type*}

theorem pairSetoid_le_iff {r : Setoid M} {a b : M} : pairSetoid a b ≤ r ↔ r a b := by
  refine ⟨fun h => h (pair_rel a b), ?_⟩
  rintro h x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [r.refl' _, h, r.symm' h]

theorem embeds_elementary_iff [Finite E] [Nonempty M] {cl : Set E → Set E} (h : IsConsequence cl) :
    (∃ Φ : h.toClosureOperator.Closeds ↪o Setoid M, ∀ S e, Φ (h.closed S) ⩿ Φ (h.closed (insert e S))) ↔
      ∃ (p : Setoid M) (u v : E → M), ∀ S e, e ∈ cl S ↔ (p ⊔ ⨆ i ∈ S, pairSetoid (u i) (v i)) (u e) (v e) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    have pair : ∀ e, ∃ u v, Φ (h.closed {e}) = Φ (h.closed ∅) ⊔ pairSetoid u v := fun e => by
      have hw := hΦ ∅ e
      rw [insert_empty_eq] at hw
      by_cases hle : Φ (h.closed {e}) ≤ Φ (h.closed ∅)
      · obtain ⟨m⟩ := ‹Nonempty M›
        exact ⟨m, m, (hle.antisymm hw.1).trans (sup_eq_left.2 (pairSetoid_le_iff.2 (Setoid.refl' _ m))).symm⟩
      · obtain ⟨u, v, h1, h2⟩ : ∃ u v, Φ (h.closed {e}) u v ∧ ¬ Φ (h.closed ∅) u v := by
          by_contra hn; push Not at hn; exact hle fun x y => hn x y
        refine ⟨u, v, (hw.eq_or_eq le_sup_left (sup_le hw.1 (pairSetoid_le_iff.2 h1))).elim (fun heq => ?_) Eq.symm⟩
        exact (h2 (pairSetoid_le_iff.1 (sup_eq_left.1 heq))).elim
    choose u v huv using pair
    have gen : ∀ S : Set E, Φ (h.closed S) = Φ (h.closed ∅) ⊔ ⨆ i ∈ S, pairSetoid (u i) (v i) := fun S => by
      induction S, S.toFinite using Set.Finite.induction_on with
      | empty => simp
      | @insert e S _ _ ih =>
        rw [iSup_insert, sup_left_comm, ← ih, ← sup_eq_right.2 (Φ.monotone (h.closed_le.2 (Set.empty_subset _)) :
          Φ (h.closed ∅) ≤ Φ (h.closed S)), ← sup_assoc, sup_comm (pairSetoid _ _), ← huv]
        have hS : h.closed S ≤ h.closed (insert e S) := h.mono (Set.subset_insert _ _)
        have he : h.closed {e} ≤ h.closed (insert e S) := h.mono (by simp)
        refine ((hΦ S e).eq_or_eq le_sup_right (sup_le (Φ.monotone he) (Φ.monotone hS))).elim (fun heq => ?_) Eq.symm
        have : h.closed {e} ≤ h.closed S := Φ.le_iff_le.1 (sup_eq_right.1 heq)
        rw [heq, ← Set.singleton_union, ← h.closed_sup, sup_eq_right.2 this]
    refine ⟨Φ (h.closed ∅), u, v, fun S e => ?_⟩
    rw [← gen, ← pairSetoid_le_iff,
      ← sup_le_iff.trans (and_iff_right (Φ.monotone (h.closed_le.2 (Set.empty_subset _)))),
      ← huv, Φ.le_iff_le, h.closed_le, Set.singleton_subset_iff]
    rfl
  · rintro ⟨p, u, v, H⟩
    let g : Set E → Setoid M := fun S => p ⊔ ⨆ i ∈ S, pairSetoid (u i) (v i)
    have hg : ∀ S T, g S ≤ g T ↔ S ⊆ cl T := fun S T => by
      simp only [g, sup_le_iff, le_sup_left, true_and, iSup₂_le_iff, pairSetoid_le_iff]
      exact forall₂_congr fun e _ => (H T e).symm
    have hcl : ∀ S, g (cl S) = g S := fun S =>
      ((hg _ _).2 subset_rfl).antisymm ((hg _ _).2 ((h.ext _).trans (h.ext _)))
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => g x) fun x y => (hg _ _).trans ?_, fun S e => ?_⟩
    · rw [show cl y = y from congrArg Subtype.val (h.closed_coe y)]; rfl
    · change g (cl S) ⩿ g (cl (insert e S))
      rw [hcl, hcl]
      simp only [g, iSup_insert]
      rw [sup_left_comm, sup_comm (pairSetoid _ _)]
      exact setoid_wcovBy_sup_pair _ _ _

theorem exists_link_identifications (L : Type*) : ∃ p : Set L → Setoid (Option L), Function.Injective p ∧
    (∀ E l, p (insert l E) = p E ⊔ pairSetoid none (some l)) ∧ (∀ E, ∀ l ∉ E, p E ⋖ p (insert l E)) ∧
    ∀ E, ∀ l ∈ E, p Eᶜ ⋖ p (E \ {l})ᶜ := by
  classical
  let p : Set L → Setoid (Option L) := fun E => ⨆ l ∈ E, pairSetoid none (some l)
  have mem : ∀ E l, p E none (some l) ↔ l ∈ E := fun E l => by
    refine ⟨fun h => ?_, fun h => (le_iSup₂ (f := fun l (_ : l ∈ E) => pairSetoid none (some l)) l h) (pair_rel _ _)⟩
    have : p E ≤ Setoid.ker fun x => ∃ l ∉ E, x = some l :=
      iSup₂_le fun l hl => pairSetoid_le_iff.2 (by simp [Setoid.ker_def, hl])
    simpa [Setoid.ker_def] using this h
  have ins : ∀ E l, p (insert l E) = p E ⊔ pairSetoid none (some l) := fun E l => by
    simp only [p, iSup_insert, sup_comm]
  have cov : ∀ E, ∀ l ∉ E, p E ⋖ p (insert l E) := fun E l hl =>
    (ins E l ▸ setoid_wcovBy_sup_pair _ _ _ : p E ⩿ p (insert l E)).covBy_of_ne fun h =>
      hl ((mem E l).1 (h ▸ (mem _ l).2 (Set.mem_insert _ _)))
  refine ⟨p, fun E F h => Set.ext fun l => by rw [← mem, h, mem], ins, cov, fun E l hl => ?_⟩
  rw [show (E \ {l})ᶜ = insert l Eᶜ by ext x; simp [or_comm, imp_iff_not_or]]
  exact cov _ l (by simpa using hl)

theorem eqvGen_setoid_add (R : V → V → Prop) (u v : V) :
    Relation.EqvGen.setoid (fun x y => R x y ∨ x = u ∧ y = v) = Relation.EqvGen.setoid R ⊔ pairSetoid u v ∧
      Relation.EqvGen.setoid R ⩿ Relation.EqvGen.setoid (fun x y => R x y ∨ x = u ∧ y = v) := by
  have h : Relation.EqvGen.setoid (fun x y => R x y ∨ x = u ∧ y = v) = Relation.EqvGen.setoid R ⊔ pairSetoid u v :=
    eq_of_forall_ge_iff fun s => by
      rw [sup_le_iff, pairSetoid_le_iff]
      refine (Setoid.gi.gc _ _).trans
        ⟨fun h => ⟨(Setoid.gi.gc _ _).2 fun x y hxy => h x y (.inl hxy), h u v (.inr ⟨rfl, rfl⟩)⟩, ?_⟩
      rintro ⟨h1, h2⟩ x y (hxy | ⟨rfl, rfl⟩)
      exacts [(Setoid.gi.gc _ _).1 h1 x y hxy, h2]
  exact ⟨h, h ▸ setoid_wcovBy_sup_pair _ _ _⟩

theorem reachability_not_iso {L : Type*} [Lattice L] [IsUpperModularLattice L] {a b c : V} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) : IsEmpty ((ReachR.isConsequence (V := V)).toClosureOperator.Closeds ≃o L) :=
  ⟨fun e => ReachR.not_isUpperModularLattice hab hbc hac
    (isUpperModularLattice_of_map_covBy (e : LatticeHom _ L) e.injective fun _ _ h => (apply_covBy_apply_iff e).2 h)⟩

end Cascade.Language.ConsequenceSystems.ElementaryChanges
