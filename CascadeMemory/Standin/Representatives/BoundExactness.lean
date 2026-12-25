import CascadeMemory.Standin.Representatives.WitnessFamilies

/-!
# When the join of a carrier, or its join-closure, answers for the carrier

In a join-semilattice, the join of a finite nonempty join-closed carrier witnesses every up-set question
(`sup_witness`).  For any finite nonempty carrier, a no at the join to an up-set question is a no at every member
(`sup_no_sound`), and the join-closure answers up-set questions as the join does (`supClosure_decides`).  Both answer as
the carrier does exactly when the join is a member (`sup_mem_tfae`); a join outside the carrier says yes to an up-set
question that no member satisfies (`bound_outside`).  The join can be a member of a carrier that is not join-closed
(`sup_mem_not_supClosed`).  A join that is a member survives up-set evidence that leaves some member (`sup_restrict`);
one that is not can move (`sup_moves`).

For one carrier and any evidence, a larger family answers every up-set question of a preorder exactly when each
surviving case of the family lies below a surviving member (`superset_exact_iff`).  A question of any shape is answered
exactly by the join-closure of every carrier exactly when the cases failing it are join-closed
(`forall_supClosure_exact_iff`).  In a product of finitely many linear orders, at least one, the join-closure is
described by the members, coordinate by coordinate (`mem_supClosure_pi_iff`).

In a product of linear orders, giving some coordinates the dual order makes the join the maximum on the others and the
minimum on these, and the up-set questions those that are monotone in the others and antitone in these.
-/

set_option autoImplicit false

namespace Cascade.Standin.Representatives.WitnessFamilies

open Set
open Cascade.Representatives (Poss Decides)

section Semilattice
variable {M Q : Type*} [SemilatticeSup M] {sat : M → Q → Prop} {Qs : Set Q}

theorem sup_witness (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) {G : Finset M} (h : G.Nonempty)
    (hG : SupClosed (G : Set M)) : Witness sat Qs (G : Set M) {G.sup' h id} :=
  greatest_witness hup ⟨hG.finsetSup'_mem h fun _ hx => hx, fun _ hx => Finset.le_sup' id hx⟩

theorem sup_no_sound {q : Q} (hup : IsUpperSet {x | sat x q}) (G : Finset M) (h : G.Nonempty)
    (hno : ¬ sat (G.sup' h id) q) : ¬ Poss sat (G : Set M) q :=
  fun ⟨_, hx, hq⟩ => hno (hup (Finset.le_sup' id hx) hq)

theorem supClosure_decides (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) (G : Finset M) (h : G.Nonempty) :
    Decides sat (supClosure (G : Set M)) Qs (sat (G.sup' h id)) := fun q hq =>
  ⟨fun ⟨_, hx, hxq⟩ => hup q hq ((upperBounds_supClosure (G : Set M)).ge (fun _ hy => Finset.le_sup' id hy) hx) hxq,
    fun hs => ⟨_, finsetSup'_mem_supClosure h fun _ hx => hx, hs⟩⟩

theorem sup_mem_tfae (G : Finset M) (h : G.Nonempty) :
    List.TFAE [G.sup' h id ∈ G, ∃ g, IsGreatest (G : Set M) g,
      Decides (· ∈ ·) (G : Set M) {U : Set M | IsUpperSet U} (G.sup' h id ∈ ·),
      Same (· ∈ ·) {U : Set M | IsUpperSet U} (supClosure (G : Set M)) (G : Set M)] := by
  have hd := supClosure_decides (sat := (· ∈ ·)) (Qs := {U : Set M | IsUpperSet U}) (fun _ hU => hU) G h
  tfae_have 1 → 2 := fun hb => ⟨_, hb, fun _ hx => Finset.le_sup' id hx⟩
  tfae_have 2 → 1 := fun ⟨g, hg, hb⟩ => le_antisymm (Finset.sup'_le h id hb) (Finset.le_sup' id hg) ▸ hg
  tfae_have 1 → 3 := fun hb U hU => ⟨fun ⟨x, hx, hxU⟩ => hU (Finset.le_sup' id hx) hxU, fun hq => ⟨_, hb, hq⟩⟩
  tfae_have 3 ↔ 4 := forall₂_congr fun U hU => by rw [hd U hU]; exact Iff.comm
  tfae_have 3 → 2 := fun hD => by
    obtain ⟨g, hg, hbg⟩ := (hD (Ici (G.sup' h id)) (isUpperSet_Ici _)).2 self_mem_Ici
    exact ⟨g, hg, fun _ hx => (Finset.le_sup' id hx).trans hbg⟩
  tfae_finish

theorem sup_restrict {G H : Finset M} {e : Set M} (hG : G.Nonempty) (hb : G.sup' hG id ∈ G) (he : IsUpperSet e)
    (hH : ∀ x, x ∈ H ↔ x ∈ G ∧ x ∈ e) (h : H.Nonempty) : H.sup' h id = G.sup' hG id := by
  obtain ⟨x, hx⟩ := id h
  exact le_antisymm (Finset.sup'_le h id fun y hy => Finset.le_sup' id ((hH y).1 hy).1)
    (Finset.le_sup' id ((hH _).2 ⟨hb, he (Finset.le_sup' id ((hH x).1 hx).1) ((hH x).1 hx).2⟩))

theorem forall_supClosure_exact_iff {q : Q} :
    (∀ G : Set M, Poss sat (supClosure G) q ↔ Poss sat G q) ↔ SupClosed {x | ¬ sat x q} := by
  constructor
  · intro h x hx y hy hq
    obtain ⟨z, rfl | rfl, hz⟩ := (h {x, y}).1 ⟨_, sup_mem_supClosure (by simp) (by simp), hq⟩
    exacts [hx hz, hy hz]
  · refine fun h G => ⟨fun ⟨x, hx, hq⟩ => ?_, Poss.mono subset_supClosure⟩
    by_contra hG
    exact supClosure_min (t := {x | ¬ sat x q}) (fun y hy hyq => hG ⟨y, hy, hyq⟩) h hx hq

theorem bound_outside (G : Finset M) (h : G.Nonempty) (hb : G.sup' h id ∉ G) :
    IsUpperSet (Ici (G.sup' h id)) ∧ G.sup' h id ∈ Ici (G.sup' h id) ∧
      ¬ Poss (· ∈ ·) (G : Set M) (Ici (G.sup' h id)) :=
  ⟨isUpperSet_Ici _, self_mem_Ici, fun ⟨x, hx, hq⟩ => hb (le_antisymm hq (Finset.le_sup' id hx) ▸ hx)⟩

end Semilattice

theorem superset_exact_iff {M : Type*} {r : M → M → Prop} (hr : ∀ x, r x x) (ht : ∀ {x y z}, r x y → r y z → r x z)
    {G K : Set M} (hK : G ⊆ K) (e : Set M) :
    Same (· ∈ ·) {U : Set M | ∀ x y, r x y → x ∈ U → y ∈ U} (K ∩ e) (G ∩ e) ↔ ∀ x ∈ K ∩ e, ∃ g ∈ G ∩ e, r x g :=
  ⟨fun h x hx => (h {y | r x y} fun _ _ hxy hz => ht hz hxy).1 ⟨x, hx, hr x⟩,
    fun h _ hU => ⟨fun ⟨x, hx, hq⟩ => let ⟨g, hg, hb⟩ := h x hx; ⟨g, hg, hU _ _ hb hq⟩,
      Poss.mono (inter_subset_inter_left _ hK)⟩⟩

theorem mem_supClosure_pi_iff {ι : Type*} [Finite ι] [Nonempty ι] {α : ι → Type*} [∀ i, LinearOrder (α i)]
    {G : Set (∀ i, α i)} {x : ∀ i, α i} : x ∈ supClosure G ↔ ∀ i, ∃ g ∈ G, g ≤ x ∧ g i = x i := by
  constructor
  · refine fun hx => supClosure_min (t := {x | ∀ i, ∃ g ∈ G, g ≤ x ∧ g i = x i})
      (fun g hg i => ⟨g, hg, le_rfl, rfl⟩) ?_ hx
    intro x hx y hy i
    rcases max_choice (x i) (y i) with h | h
    · obtain ⟨g, hg, hl, he⟩ := hx i
      exact ⟨g, hg, hl.trans le_sup_left, he.trans h.symm⟩
    · obtain ⟨g, hg, hl, he⟩ := hy i
      exact ⟨g, hg, hl.trans le_sup_right, he.trans h.symm⟩
  · intro h
    choose g hg hl he using h
    have := Fintype.ofFinite ι
    have : Finset.univ.sup' Finset.univ_nonempty g = x :=
      le_antisymm (Finset.sup'_le _ _ fun i _ => hl i) fun i =>
        (he i).ge.trans (Finset.le_sup' g (Finset.mem_univ i) i)
    exact this ▸ finsetSup'_mem_supClosure _ fun i _ => hg i

theorem sup_mem_not_supClosed :
    let G : Finset (Fin 3 → Bool) := {![true, false, false], ![false, true, false], ![true, true, true]}
    G.sup' (by decide) id ∈ G ∧ ¬ SupClosed (G : Set (Fin 3 → Bool)) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (a := ![true, false, false]) (by decide) (b := ![false, true, false]) (by decide)
  revert this; decide

theorem sup_moves :
    let G : Finset (Fin 2 → Bool) := {![true, false], ![false, true]}
    let H := G.filter (fun x => x 1 = true)
    G.sup' (by decide) id = ![true, true] ∧ ![true, true] ∉ G ∧ H.sup' (by decide) id = ![false, true] := by
  decide

end Cascade.Standin.Representatives.WitnessFamilies
