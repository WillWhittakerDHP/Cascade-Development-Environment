import CascadeMemory.Language.Identifications.CoherentAssignment

/-!
# Potentials on a network

Let every edge of a network carry an element `d e` of a group, commutative or not, written additively.  These are the
differences `p (tgt e) - p (src e)` of values at the nodes iff left translation by them has identity holonomy
(`exists_potential_iff_holonomy`); in an abelian group, iff they sum to zero around every closed walk, an edge walked
backwards counting negatively.  On a connected network one closed walk for each edge off a spanning tree suffices
(`holonomy_iff_fundamental`, in `NetworkGauges`).
Loops and parallel edges are allowed, and the network need not be connected.  On simple graphs it is enough to test
cycles (`Records.Determination.OverlapCycles.exists_potential_iff_cycles`).

The differences determine the values up to one constant, added on the right, iff the network is connected
(`potential_unique_iff_connected`).
-/

set_option autoImplicit false

universe u w

namespace Cascade.Language.Identifications.CoherentAssignment.Network

variable {ι A : Type u} {Ed : Type w} {src tgt : Ed → ι} [AddGroup A]

theorem exists_potential_iff_holonomy (d : Ed → A) :
    (∃ p : ι → A, ∀ e, d e = p (tgt e) - p (src e)) ↔
      ∀ i (c : Walk src tgt i i), c.transport (X := fun _ => A) (fun e => Equiv.addLeft (d e)) = Equiv.refl A := by
  constructor
  · rintro ⟨p, hp⟩ i c
    have : ∀ {i j} (c : Walk src tgt i j) (x : A),
        c.transport (X := fun _ => A) (fun e => Equiv.addLeft (d e)) x = p j - p i + x := by
      intro i j c
      induction c with
      | nil => simp [Walk.transport]
      | fwd e c ih => exact fun x => (ih _).trans (by simp [hp, ← add_assoc])
      | bwd e c ih => exact fun x => (ih _).trans (by simp [hp, ← add_assoc])
    exact Equiv.ext fun x => by simp [this]
  · intro h
    obtain ⟨I, f, hf⟩ := (exists_ident_iff_holonomy (X := fun _ : ι => A) fun e => Equiv.addLeft (d e)).2 h
    let s : Setoid ι := ⟨fun i j => Nonempty (Walk src tgt i j),
      fun i => ⟨.nil i⟩, fun ⟨a⟩ => ⟨a.reverse⟩, fun ⟨a⟩ ⟨b⟩ => ⟨a.append b⟩⟩
    -- the value at `i` is the element of `i` identified with `0` at the base node of its component
    let r : ι → ι := fun i => (Quotient.mk s i).out
    have reach : ∀ i, ∃ x : A, f ⟨i, x⟩ = f ⟨r i, 0⟩ := fun i => by
      obtain ⟨c⟩ := Quotient.mk_out (s := s) i
      exact ⟨_, (eq_of_eqvGen hf.1 ((eqvGen_iff_exists_walk _ (0 : A) _).2 ⟨c, rfl⟩)).symm⟩
    choose p hp using reach
    refine ⟨p, fun e => ?_⟩
    have hr : r (src e) = r (tgt e) := congrArg Quotient.out (Quotient.sound (s := s) ⟨.fwd e (.nil _)⟩)
    have he : f ⟨tgt e, d e + p (src e)⟩ = f ⟨tgt e, p (tgt e)⟩ :=
      (hf.1 _ _ ⟨e, p (src e), rfl, rfl⟩).symm.trans (by rw [hp, hp, hr])
    by_contra hne
    exact hf.2 ⟨tgt e, d e + p (src e)⟩ ⟨tgt e, p (tgt e)⟩ ⟨rfl, fun h' =>
      hne (eq_sub_of_add_eq (sigma_mk_injective h'))⟩ he

theorem potential_unique_iff_connected [Nontrivial A] :
    (∀ p q : ι → A, (∀ e, p (tgt e) - p (src e) = q (tgt e) - q (src e)) → ∃ a, ∀ i, p i = q i + a) ↔
      ∀ i j, Nonempty (Walk src tgt i j) := by
  classical
  constructor
  · intro h i j
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨b, hb⟩ := h (fun k => if Nonempty (Walk src tgt i k) then a else 0) 0 fun e => by
      have : Nonempty (Walk src tgt i (tgt e)) ↔ Nonempty (Walk src tgt i (src e)) :=
        ⟨fun ⟨c⟩ => ⟨c.append (.bwd e (.nil _))⟩, fun ⟨c⟩ => ⟨c.append (.fwd e (.nil _))⟩⟩
      simp [this]
    by_contra hj
    have hi := hb i
    have hj' := hb j
    rw [if_pos ⟨.nil i⟩] at hi
    rw [if_neg hj] at hj'
    exact ha (hi.trans hj'.symm)
  · intro hc p q h
    have step : ∀ e, -q (src e) + p (src e) = -q (tgt e) + p (tgt e) := fun e => by
      rw [← sub_add_cancel (p (tgt e)) (p (src e)), h e]
      simp [sub_eq_add_neg, add_assoc]
    have walk : ∀ {i j}, Walk src tgt i j → -q i + p i = -q j + p j := by
      intro i j c
      induction c with
      | nil => rfl
      | fwd e _ ih => exact (step e).trans ih
      | bwd e _ ih => exact (step e).symm.trans ih
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨o⟩⟩
    · exact ⟨0, fun i => (hι.false i).elim⟩
    · exact ⟨-q o + p o, fun i => by rw [← walk (hc i o).some]; simp⟩

end Cascade.Language.Identifications.CoherentAssignment.Network
