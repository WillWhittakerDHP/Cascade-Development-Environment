import Organization.Lift

/-!
# Quantifier lifts of a relation among any number of wholes

A relation among the members of several wholes is lifted by quantifying once over each whole, in some order.  Two such
lifts agree on every relation and every choice of wholes exactly when they quantify each whole alike and put every
universal and existential quantifier in the same order; the order among like quantifiers does not matter.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.QuantifierWords

open Function List

variable {ι : Type} [DecidableEq ι]

/-- The lift of `R` to the wholes `U` by a word of quantifiers, `(i, true)` for "every member of `U i`" and `(i, false)`
for "some member of `U i`".  A whole not named in the word keeps the member that `x` gives it.  For two wholes the words
give six lifts: `Ex`, `All`, `Cov`, `CovR`, and the two that ask for one member of a whole related to every member of
the other. -/
def lift {A : ι → Type} (U : ∀ i, Set (A i)) : List (ι × Bool) → ((∀ i, A i) → Prop) → (∀ i, A i) → Prop
  | [], R, x => R x
  | (i, true) :: w, R, x => ∀ a ∈ U i, lift U w R (update x i a)
  | (i, false) :: w, R, x => ∃ a ∈ U i, lift U w R (update x i a)

section Invariance

variable {A : ι → Type} {U : ∀ i, Set (A i)} {R : (∀ i, A i) → Prop}

theorem lift_cons_congr {c : ι × Bool} {w w' : List (ι × Bool)} (h : ∀ x, lift U w R x ↔ lift U w' R x)
    (x : ∀ i, A i) : lift U (c :: w) R x ↔ lift U (c :: w') R x := by
  rcases c with ⟨i, _ | _⟩ <;> simp only [lift, h]

theorem lift_swap {i j : ι} (hij : i ≠ j) (b : Bool) (w : List (ι × Bool)) (x : ∀ i, A i) :
    lift U ((i, b) :: (j, b) :: w) R x ↔ lift U ((j, b) :: (i, b) :: w) R x := by
  cases b <;> simp only [lift, update_comm hij]
  · exact ⟨fun ⟨a, ha, c, hc, h⟩ => ⟨c, hc, a, ha, h⟩, fun ⟨a, ha, c, hc, h⟩ => ⟨c, hc, a, ha, h⟩⟩
  · exact ⟨fun h a ha c hc => h c hc a ha, fun h a ha c hc => h c hc a ha⟩

theorem lift_middle {i : ι} {b : Bool} {t : List (ι × Bool)} : ∀ {s : List (ι × Bool)}, (∀ c ∈ s, c.1 ≠ i ∧ c.2 = b) →
    ∀ x, lift U (s ++ (i, b) :: t) R x ↔ lift U ((i, b) :: (s ++ t)) R x
  | [], _, _ => Iff.rfl
  | (j, _) :: s, h, x => by
    obtain ⟨⟨hj, rfl⟩, h⟩ := forall_mem_cons.1 h
    exact (lift_cons_congr (lift_middle h) x).trans (lift_swap hj _ _ x)

end Invariance

/-- Every universal and existential quantifier of `w` stand in the same order in `w'`. -/
def SameOrder (w w' : List (ι × Bool)) : Prop := ∀ i j b, [(i, b), (j, !b)] <+ w → [(i, b), (j, !b)] <+ w'

theorem not_reverse {α : Type} {a c : α} : ∀ {l : List α}, l.Nodup → [a, c] <+ l → ¬ [c, a] <+ l
  | [], _, h => by simp at h
  | d :: l, hl, h => fun h' => by
    have hd := (nodup_cons.1 hl).1
    rcases sublist_cons_iff.1 h with h1 | ⟨r, hr, h1⟩ <;> rcases sublist_cons_iff.1 h' with h2 | ⟨r', hr', h2⟩
    · exact not_reverse (nodup_cons.1 hl).2 h1 h2
    · cases hr'; exact hd (h1.subset (by simp))
    · cases hr; exact hd (h2.subset (by simp))
    · cases hr; cases hr'; exact hd (h1.subset (by simp))

theorem lift_congr {A : ι → Type} {U : ∀ i, Set (A i)} {R : (∀ i, A i) → Prop} {w w' : List (ι × Bool)}
    (hw : (w.map Prod.fst).Nodup) (hp : w ~ w') (ho : SameOrder w w') (x : ∀ i, A i) :
    lift U w R x ↔ lift U w' R x := by
  induction w generalizing w' x with
  | nil => rw [nil_perm.1 hp]
  | cons c w ih =>
    obtain ⟨i, b⟩ := c
    obtain ⟨s, t, rfl⟩ := append_of_mem (hp.subset mem_cons_self)
    have hp' : w ~ s ++ t := (perm_cons _).1 (hp.trans perm_middle)
    have hi : ∀ c ∈ w, c.1 ≠ i := fun c hc h => (nodup_cons.1 hw).1 (mem_map.2 ⟨c, hc, h⟩)
    have hs : ∀ c ∈ s, c.1 ≠ i ∧ c.2 = b := by
      rintro ⟨k, d⟩ hc
      have hk : (k, d) ∈ w := hp'.symm.subset (mem_append_left _ hc)
      refine ⟨hi _ hk, by_contra fun h => ?_⟩
      obtain rfl : d = !b := by cases b <;> cases d <;> simp_all
      exact not_reverse (hp.nodup_iff.1 hw.of_map) (ho i k b ((singleton_sublist.2 hk).cons₂ _))
        ((singleton_sublist.2 hc).append ((nil_sublist t).cons₂ (i, b)))
    rw [lift_middle hs]
    refine lift_cons_congr (ih (nodup_cons.1 hw).2 hp' fun j k d h => ?_) x
    have := (ho j k d (h.cons _)).erase (i, b)
    rwa [erase_append_right _ fun h => (hs _ h).1 rfl, erase_cons_head, erase_of_not_mem] at this
    exact fun hm => hi _ (h.subset hm) rfl

/-! ## Words told apart by relations on two-element wholes -/

theorem not_lift {A : ι → Type} {U : ∀ i, Set (A i)} {R : (∀ i, A i) → Prop} : ∀ {w : List (ι × Bool)} {x : ∀ i, A i},
    ¬ lift U w R x ↔ lift U (w.map (Prod.map id not)) (fun y => ¬ R y) x
  | [], _ => Iff.rfl
  | (_, true) :: w, x => by simp only [lift, not_forall, exists_prop, not_lift (w := w)]; rfl
  | (_, false) :: w, x => by simp only [lift, not_exists, not_and, not_lift (w := w)]; rfl

/-- Two-element wholes. -/
abbrev two (i : ι) : Set ((fun _ : ι => Bool) i) := .univ

theorem lift_cons_of_forall {c : ι × Bool} {w : List (ι × Bool)} {R : (ι → Bool) → Prop} {x : ι → Bool}
    (h : ∀ a, lift two w R (update x c.1 a)) : lift two (c :: w) R x := by
  rcases c with ⟨i, _ | _⟩
  exacts [⟨true, trivial, h _⟩, fun a _ => h a]

theorem lift_of_forall {R : (ι → Bool) → Prop} : ∀ {w : List (ι × Bool)} {x : ι → Bool},
    (∀ c ∈ w, ∀ y a, R y → R (update y c.1 a)) → R x → lift two w R x
  | [], _, _, h => h
  | _ :: _, _, hR, h =>
    lift_cons_of_forall fun a => lift_of_forall (forall_mem_cons.1 hR).2 ((forall_mem_cons.1 hR).1 _ a h)

theorem lift_eq_of_mem {j : ι} {f : (ι → Bool) → Bool} : ∀ {w : List (ι × Bool)} {x : ι → Bool},
    (w.map Prod.fst).Nodup → (j, false) ∈ w → (∀ c ∈ w, ∀ y a, f (update y c.1 a) = f y) →
      lift two w (fun y => y j = f y) x
  | c :: w, x, hw, hj, hf => by
    have hw := nodup_cons.1 hw
    obtain rfl | hj := mem_cons.1 hj
    · refine ⟨f x, trivial, lift_of_forall (fun c hc y a h => ?_) (by simp [(forall_mem_cons.1 hf).1])⟩
      rw [update_of_ne fun h => hw.1 (mem_map.2 ⟨c, hc, h.symm⟩), h, (forall_mem_cons.1 hf).2 c hc]
    · exact lift_cons_of_forall fun a => lift_eq_of_mem hw.2 hj (forall_mem_cons.1 hf).2

theorem lift_eq_of_sublist {i j : ι} (g : Bool → Bool) : ∀ {w : List (ι × Bool)} {x : ι → Bool},
    (w.map Prod.fst).Nodup → [(i, true), (j, false)] <+ w → lift two w (fun y => y j = g (y i)) x
  | [], _, _, h => by simp at h
  | c :: w, x, hw, h => by
    have hw := nodup_cons.1 hw
    refine lift_cons_of_forall fun a => ?_
    rcases sublist_cons_iff.1 h with h | ⟨r, hr, h⟩
    · exact lift_eq_of_sublist g hw.2 h
    · cases hr
      refine lift_eq_of_mem (f := fun y => g (y i)) hw.2 (h.subset (by simp)) fun c hc y a => ?_
      rw [update_of_ne fun h => hw.1 (mem_map.2 ⟨c, hc, h.symm⟩)]

theorem lift_iff_iff {w w' : List (ι × Bool)} (hw : (w.map Prod.fst).Nodup) (hw' : (w'.map Prod.fst).Nodup)
    (hc : ∀ i, i ∈ w.map Prod.fst ↔ i ∈ w'.map Prod.fst) :
    (∀ (A : ι → Type) (U : ∀ i, Set (A i)) (R : (∀ i, A i) → Prop) (x : ∀ i, A i), lift U w R x ↔ lift U w' R x) ↔
      w ~ w' ∧ SameOrder w w' := by
  refine ⟨fun h => ?_, fun h _ _ _ => lift_congr hw h.1 h.2⟩
  replace h := h (fun _ => Bool) two
  have hn {v : List (ι × Bool)} (hv : (v.map Prod.fst).Nodup) : ((v.map (Prod.map id not)).map Prod.fst).Nodup := by
    rwa [map_map, show Prod.fst ∘ Prod.map id not = (Prod.fst : ι × Bool → ι) from rfl]
  have mark {v v' : List (ι × Bool)} {i : ι} (hv : (v.map Prod.fst).Nodup) (hv' : (v'.map Prod.fst).Nodup)
      (h1 : (i, false) ∈ v) (h2 : (i, true) ∈ v') (h : ∀ R x, lift two v R x ↔ lift two v' R x) : False := by
    refine not_lift.2 ?_ ((h _ fun _ => true).1 (lift_eq_of_mem (f := fun _ => true) hv h1 fun _ _ _ _ => rfl))
    simpa using lift_eq_of_mem (f := fun _ => false) (hn hv') (mem_map_of_mem (f := Prod.map id not) h2)
      fun _ _ _ _ => rfl
  have order {v v' : List (ι × Bool)} {i j : ι} (hv : (v.map Prod.fst).Nodup) (hv' : (v'.map Prod.fst).Nodup)
      (h1 : [(i, true), (j, false)] <+ v) (h2 : [(j, false), (i, true)] <+ v')
      (h : ∀ R x, lift two v R x ↔ lift two v' R x) : False := by
    refine not_lift.2 ?_ ((h _ fun _ => true).1 (lift_eq_of_sublist id hv h1))
    simpa [eq_comm, Bool.eq_not] using lift_eq_of_sublist not (hn hv') (h2.map (Prod.map id not))
  have sub {v v' : List (ι × Bool)} (hv : (v.map Prod.fst).Nodup) (hv' : (v'.map Prod.fst).Nodup)
      (hc : ∀ i, i ∈ v.map Prod.fst → i ∈ v'.map Prod.fst) (h : ∀ R x, lift two v R x ↔ lift two v' R x) :
      ∀ c ∈ v, c ∈ v' := by
    rintro ⟨i, b⟩ hb
    obtain ⟨⟨_, b'⟩, hb', rfl⟩ := mem_map.1 (hc i (mem_map_of_mem hb))
    cases b <;> cases b' <;> first | exact hb' | exact (mark hv hv' hb hb' h).elim |
      exact (mark hv' hv hb' hb fun R x => (h R x).symm).elim
  have hs := sub hw hw' (fun i => (hc i).1) h
  refine ⟨(perm_ext_iff_of_nodup hw.of_map hw'.of_map).2 fun c =>
    ⟨hs c, sub hw' hw (fun i => (hc i).2) (fun R x => (h R x).symm) c⟩, fun i j b hb => ?_⟩
  have hi := hs _ (hb.subset (a := (i, b)) (by simp))
  have hj := hs _ (hb.subset (a := (j, !b)) (by simp))
  obtain ⟨s, t, rfl⟩ := append_of_mem hi
  rcases mem_append.1 hj with hj | hj
  · have hr : [(j, !b), (i, b)] <+ s ++ (i, b) :: t :=
      (singleton_sublist.2 hj).append ((nil_sublist t).cons₂ _)
    cases b
    · exact (order hw' hw hr hb fun R x => (h R x).symm).elim
    · exact (order hw hw' hb hr h).elim
  · have hj := (mem_cons.1 hj).resolve_left (by simp)
    exact ((singleton_sublist.2 hj).cons₂ _).trans (sublist_append_right _ _)

end Cascade.Organization.Lift.QuantifierWords
