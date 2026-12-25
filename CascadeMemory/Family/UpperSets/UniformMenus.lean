import CascadeMemory.Family.UpperSets.Boundary
import Cascade.Support

/-!
# Uniform menus of interval classes and of the families that meet a fixed set

A menu identifies every member of an interval class with bounds `L ⊆ H`, both upward closed, exactly when it
contains `H \ L` (`forall_determinesIn_interval_iff`).

When every valuation of the atoms is possible and each premise and the question is an atom, a set of premises suffices
exactly when one of its members is the question (`excludes_atom_iff`).  So the sufficient sets are those that meet a
fixed set `A`.  With at least two premises, "at least two premises" is not such a family (`meeting_ne_nontrivial`).
With three or more, among the upward-closed families with fixed replies to no premises, to all of them and to all but
one, those that meet a fixed set are a proper subclass (`meeting_ssubset`).

`determinesIn_meeting_iff` gives the certificates among all families that meet a fixed set `A`; the least size is the
number of points of `A`, plus one if `A` is not everything (`isLeast_meeting`).  Among the rivals with the fixed replies
(`ReportedMeeting`), `D` is a certificate exactly when `D` together with the sets replied to is one among all families
that meet a fixed set (`determinesIn_reported_iff`).  This changes the certificates only for a set `A` of two points,
whose points then need no comparison of their own (`determinesIn_reported_iff_points`, `isLeast_reported`).  The menus
that identify every member are those with every singleton, among all these families (`forall_determinesIn_meeting_iff`)
and, with three or more premises, among those with the fixed replies (`forall_determinesIn_reported_iff`).
-/

set_option autoImplicit false

namespace Cascade.Family.UpperSets.UniformMenus
open Boundary Cascade.Support

theorem forall_determinesIn_interval_iff {α : Type*} [PartialOrder α] {L H D : Set α} (hL : IsUpperSet L)
    (hH : IsUpperSet H) (hLH : L ⊆ H) :
    (∀ U ∈ Interval L H, DeterminesIn (Interval L H) D U) ↔ H \ L ⊆ D := by
  constructor
  · rintro h x ⟨hxH, hxL⟩
    by_contra hxD
    have hU : L ∪ Set.Ici x ∈ Interval L H := ⟨hL.union (isUpperSet_Ici x), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH hy hxH⟩
    have hV : L ∪ Set.Ioi x ∈ Interval L H := ⟨hL.union (isUpperSet_Ioi x), Set.subset_union_left,
      Set.union_subset hLH fun y hy => hH (le_of_lt hy) hxH⟩
    have := h _ hU _ hV <| by
      ext y
      by_cases hy : y = x
      · simp [hy, hxD]
      · simp [le_iff_lt_or_eq, Ne.symm hy]
    have hx : x ∈ L ∪ Set.Ioi x := this ▸ .inr le_rfl
    exact hx.elim hxL (lt_irrefl x)
  · rintro h U ⟨-, hLU, hUH⟩ V ⟨-, hLV, hVH⟩ he
    ext x
    by_cases hx : x ∈ H \ L
    · simpa [h hx] using Set.ext_iff.1 he x
    · exact ⟨fun hV => hLU (by_contra fun hn => hx ⟨hVH hV, hn⟩),
        fun hU => hLV (by_contra fun hn => hx ⟨hUH hU, hn⟩)⟩

section Atoms
variable {P T : Type}

theorem excludes_atom_iff (f : P → T) (t : T) (S : Set P) :
    Excludes Set.univ (fun p (m : T → Prop) => m (f p)) (fun m => m t) {False} S ↔
      (S ∩ {p | f p = t}).Nonempty := by
  constructor
  · intro h
    by_contra hn
    exact h (· ≠ t) ⟨trivial, fun p hp e => hn ⟨p, hp, e⟩⟩ (by simp)
  · rintro ⟨p, hp, rfl⟩ m hm hF
    exact (Set.mem_singleton_iff.1 hF).mp (hm.2 p hp)

theorem meeting_ne_nontrivial [Nontrivial P] (A : Set P) :
    {S : Set P | (S ∩ A).Nonempty} ≠ {S | S.Nontrivial} := fun h => by
  obtain ⟨p, -, hp⟩ := (Set.ext_iff.1 h Set.univ).2 Set.nontrivial_univ
  exact Set.not_nontrivial_singleton ((Set.ext_iff.1 h {p}).1 ⟨p, rfl, hp⟩)

/-- The families of the sets that meet a fixed set, among those with the replies "no" with no premises and "yes"
with all premises and with all but any one. -/
def ReportedMeeting (P : Type) : Set (Set (Set P)) :=
  {U | (∃ A, U = {S | (S ∩ A).Nonempty}) ∧ ∅ ∉ U ∧ Set.univ ∈ U ∧ ∀ p, {p}ᶜ ∈ U}

theorem meeting_ssubset (hP : ∀ p q : P, ∃ r, r ≠ p ∧ r ≠ q) [Nonempty P] :
    ReportedMeeting P ⊂
      {U | IsUpperSet U ∧ ∅ ∉ U ∧ Set.univ ∈ U ∧ ∀ p, {p}ᶜ ∈ U} := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨q, hq, -⟩ := hP p p
  have : Nontrivial P := ⟨q, p, hq⟩
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨⟨A, rfl⟩, h⟩
    exact ⟨fun S T hST hS => hS.mono (Set.inter_subset_inter_left A hST), h⟩
  · obtain ⟨⟨A, hA⟩, -⟩ := @h {S | S.Nontrivial} ⟨fun S T hST hS => Set.Nontrivial.mono hS hST,
      Set.not_nontrivial_empty, Set.nontrivial_univ, fun p => by
        obtain ⟨q, hq, -⟩ := hP p p
        obtain ⟨r, hr, hrq⟩ := hP p q
        exact ⟨q, hq, r, hr, hrq.symm⟩⟩
    exact meeting_ne_nontrivial A hA.symm

theorem determinesIn_meeting_iff (D : Set (Set P)) (A : Set P) :
    DeterminesIn (Set.range fun B : Set P => {S : Set P | (S ∩ B).Nonempty}) D {S | (S ∩ A).Nonempty} ↔
      (∀ p ∈ A, ∃ S ∈ D, S ∩ A = {p}) ∧ ∀ p ∉ A, ∃ S ∈ D, p ∈ S ∧ Disjoint S A := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> by_contra! hn
    · have := h _ ⟨A \ {p}, rfl⟩ <| by
        ext S
        refine and_congr_left fun hS => ⟨fun ⟨x, hx, hA⟩ => ⟨x, hx, hA.1⟩, fun ⟨x, hx, hA⟩ => ?_⟩
        by_contra hc
        have hall : ∀ y ∈ S ∩ A, y = p := fun y hy => by_contra fun hne => hc ⟨y, hy.1, hy.2, hne⟩
        exact hn S hS (Set.eq_singleton_iff_unique_mem.2 ⟨hall x ⟨hx, hA⟩ ▸ ⟨hx, hA⟩, hall⟩)
      obtain ⟨x, rfl, hx⟩ := (Set.ext_iff.1 this {p}).2 ⟨p, rfl, hp⟩
      exact hx.2 rfl
    · have := h _ ⟨insert p A, rfl⟩ <| by
        ext S
        refine and_congr_left fun hS => ⟨fun ⟨x, hx, hA⟩ => ?_, fun ⟨x, hx, hA⟩ => ⟨x, hx, .inr hA⟩⟩
        rcases hA with rfl | hA
        · exact Set.not_disjoint_iff_nonempty_inter.1 (hn S hS hx)
        · exact ⟨x, hx, hA⟩
      obtain ⟨x, rfl, hx⟩ := (Set.ext_iff.1 this {p}).1 ⟨p, rfl, .inl rfl⟩
      exact hp hx
  · rintro ⟨h1, h2⟩ _ ⟨B, rfl⟩ he
    have hD : ∀ S ∈ D, ((S ∩ B).Nonempty ↔ (S ∩ A).Nonempty) := fun S hS => by
      simpa [hS] using Set.ext_iff.1 he S
    suffices B = A by rw [this]
    have hBA : B ⊆ A := fun p hp => by
      by_contra hA
      obtain ⟨S, hS, hpS, hd⟩ := h2 p hA
      exact Set.not_disjoint_iff_nonempty_inter.2 ((hD S hS).1 ⟨p, hpS, hp⟩) hd
    refine hBA.antisymm fun p hp => ?_
    obtain ⟨S, hS, hSA⟩ := h1 p hp
    obtain ⟨x, hx, hxB⟩ := (hD S hS).2 (hSA ▸ Set.singleton_nonempty p)
    have : x = p := hSA.subset ⟨hx, hBA hxB⟩
    exact this ▸ hxB

theorem forall_determinesIn_meeting_iff (D : Set (Set P)) :
    (∀ A : Set P, DeterminesIn (Set.range fun B : Set P => {S : Set P | (S ∩ B).Nonempty}) D
      {S | (S ∩ A).Nonempty}) ↔ ∀ p, {p} ∈ D := by
  simp only [determinesIn_meeting_iff]
  refine ⟨fun h p => ?_, fun h A => ⟨fun p hp => ⟨{p}, h p, by simpa using hp⟩,
    fun p hp => ⟨{p}, h p, rfl, by simpa using hp⟩⟩⟩
  obtain ⟨S, hS, e⟩ := (h Set.univ).1 p trivial
  rw [Set.inter_univ] at e
  exact e ▸ hS

theorem determinesIn_reported_iff {U : Set (Set P)} (hU : U ∈ ReportedMeeting P) (D : Set (Set P)) :
    DeterminesIn (ReportedMeeting P) D U ↔
      DeterminesIn (Set.range fun B : Set P => {S : Set P | (S ∩ B).Nonempty})
        (D ∪ ({∅, Set.univ} ∪ Set.range fun p => {p}ᶜ)) U := by
  obtain ⟨-, h0, h1, h2⟩ := hU
  constructor
  · rintro h _ ⟨B, rfl⟩ he
    have key : ∀ S ∈ D ∪ ({∅, Set.univ} ∪ Set.range fun p : P => {p}ᶜ),
        (S ∈ {S : Set P | (S ∩ B).Nonempty} ↔ S ∈ U) := fun S hS =>
      ⟨fun hx => ((Set.ext_iff.1 he S).1 ⟨hx, hS⟩).1, fun hx => ((Set.ext_iff.1 he S).2 ⟨hx, hS⟩).1⟩
    refine h _ ⟨⟨B, rfl⟩, fun hx => h0 ((key ∅ (by simp)).1 hx), (key _ (by simp)).2 h1,
      fun p => (key _ (by simp)).2 (h2 p)⟩ ?_
    ext S
    exact and_congr_left fun hS => key S (.inl hS)
  · rintro h V ⟨⟨B, hB⟩, k0, k1, k2⟩ he
    refine h V ⟨B, hB.symm⟩ ?_
    ext S
    refine and_congr_left fun hS => ?_
    rcases hS with hS | (rfl | rfl) | ⟨p, rfl⟩
    · exact ⟨fun hx => ((Set.ext_iff.1 he S).1 ⟨hx, hS⟩).1, fun hx => ((Set.ext_iff.1 he S).2 ⟨hx, hS⟩).1⟩
    · exact iff_of_false k0 h0
    · exact iff_of_true k1 h1
    · exact iff_of_true (k2 p) (h2 p)

theorem determinesIn_reported_iff_points {A : Set P} (hA : {S | (S ∩ A).Nonempty} ∈ ReportedMeeting P)
    (D : Set (Set P)) :
    DeterminesIn (ReportedMeeting P) D {S | (S ∩ A).Nonempty} ↔
      (∀ p ∈ {p ∈ A | A.encard ≠ 2}, ∃ S ∈ D, S ∩ A = {p}) ∧ ∀ p ∉ A, ∃ S ∈ D, p ∈ S ∧ Disjoint S A := by
  rw [determinesIn_reported_iff hA, determinesIn_meeting_iff]
  obtain ⟨-, -, ⟨a, -, ha⟩, h2⟩ := hA
  refine and_congr ⟨fun h p hp => ?_, fun h p hp => ?_⟩ ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · obtain ⟨S, hS | (rfl | rfl) | ⟨q, rfl⟩, e⟩ := h p hp.1
    · exact ⟨S, hS, e⟩
    · simp at e
    · rw [Set.univ_inter] at e
      obtain ⟨x, hx, hx'⟩ := h2 p
      exact absurd (e.subset hx') hx
    · refine absurd ?_ hp.2
      have hpq : p ≠ q := fun h => (e.superset rfl).1 h
      obtain ⟨x, hx, hxA⟩ := h2 p
      have hxq : x = q := by_contra fun hne => hx (e.subset ⟨hne, hxA⟩)
      subst hxq
      rw [Set.encard_eq_two]
      refine ⟨p, x, hpq, Set.Subset.antisymm (fun y hy => ?_) ?_⟩
      · by_cases hyx : y = x
        · exact .inr hyx
        · exact .inl (e.subset ⟨hyx, hy⟩)
      · rintro y (rfl | rfl)
        exacts [hp.1, hxA]
  · by_cases hc : A.encard = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.1 hc
      rcases hp with rfl | rfl
      · exact ⟨{y}ᶜ, by simp, by ext z; simp; grind⟩
      · exact ⟨{x}ᶜ, by simp, by ext z; simp; grind⟩
    · obtain ⟨S, hS, e⟩ := h p ⟨hp, hc⟩
      exact ⟨S, .inl hS, e⟩
  · obtain ⟨S, hS | (rfl | rfl) | ⟨q, rfl⟩, hpS, hd⟩ := h p hp
    · exact ⟨S, hS, hpS, hd⟩
    · exact hpS.elim
    · exact (Set.disjoint_left.1 hd trivial ha).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.2 (h2 q) hd).elim
  · obtain ⟨S, hS, e⟩ := h p hp
    exact ⟨S, .inl hS, e⟩

open Classical in
theorem isLeast_separating {A B : Set P} (hB : B ⊆ A) :
    IsLeast {n | ∃ D : Set (Set P), D.encard = n ∧ (∀ p ∈ B, ∃ S ∈ D, S ∩ A = {p}) ∧
      ∀ p ∉ A, ∃ S ∈ D, p ∈ S ∧ Disjoint S A} (B.encard + if A = Set.univ then 0 else 1) := by
  constructor
  · have hi : ((fun p : P => ({p} : Set P)) '' B).encard = B.encard :=
      Set.singleton_injective.injOn.encard_image
    have hs : ∀ p ∈ B, ({p} : Set P) ∩ A = {p} := fun p hp => by simpa using hB hp
    split_ifs with h
    · exact ⟨(fun p : P => ({p} : Set P)) '' B, by rw [hi, add_zero], fun p hp => ⟨_, ⟨p, hp, rfl⟩, hs p hp⟩,
        fun p hp => (hp (h ▸ trivial)).elim⟩
    · refine ⟨insert Aᶜ ((fun p : P => ({p} : Set P)) '' B), ?_,
        fun p hp => ⟨_, .inr ⟨p, hp, rfl⟩, hs p hp⟩, fun p hp => ⟨_, .inl rfl, hp, disjoint_compl_left⟩⟩
      rw [Set.encard_insert_of_notMem, hi]
      rintro ⟨p, hp, e⟩
      exact (e.subset rfl : p ∈ Aᶜ) (hB hp)
  · rintro _ ⟨D, rfl, h1, h2⟩
    choose! f hf hfA using h1
    have hi : (f '' B).encard = B.encard := Set.InjOn.encard_image fun p hp q hq e =>
      Set.singleton_injective ((hfA p hp).symm.trans (e ▸ hfA q hq))
    have hD : f '' B ⊆ D := Set.image_subset_iff.2 hf
    split_ifs with h
    · rw [add_zero, ← hi]; exact Set.encard_le_encard hD
    · obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem A).1 h
      obtain ⟨S, hS, -, hd⟩ := h2 q hq
      rw [← hi, ← Set.encard_insert_of_notMem (a := S)]
      · exact Set.encard_le_encard (Set.insert_subset hS hD)
      · rintro ⟨p, hp, rfl⟩
        exact Set.disjoint_iff_inter_eq_empty.1 hd ▸ hfA p hp |>.superset rfl

open Classical in
theorem isLeast_meeting (A : Set P) :
    IsLeast {n | ∃ D : Set (Set P), D.encard = n ∧
      DeterminesIn (Set.range fun B : Set P => {S : Set P | (S ∩ B).Nonempty}) D {S | (S ∩ A).Nonempty}}
      (A.encard + if A = Set.univ then 0 else 1) := by
  simpa only [determinesIn_meeting_iff] using isLeast_separating (subset_refl A)

open Classical in
theorem isLeast_reported {A : Set P} (hA : {S | (S ∩ A).Nonempty} ∈ ReportedMeeting P) :
    IsLeast {n | ∃ D : Set (Set P), D.encard = n ∧
      DeterminesIn (ReportedMeeting P) D {S | (S ∩ A).Nonempty}}
      ((if A.encard = 2 then 0 else A.encard) + if A = Set.univ then 0 else 1) := by
  have h := isLeast_separating (A := A) (B := {p ∈ A | A.encard ≠ 2}) (Set.sep_subset _ _)
  have e : {p ∈ A | A.encard ≠ 2}.encard = if A.encard = 2 then 0 else A.encard := by
    split_ifs with hc <;> simp [hc]
  rw [e] at h
  simpa only [determinesIn_reported_iff_points hA] using h

theorem forall_determinesIn_reported_iff (hP : ∀ p q : P, ∃ r, r ≠ p ∧ r ≠ q) (D : Set (Set P)) :
    (∀ U ∈ ReportedMeeting P, DeterminesIn (ReportedMeeting P) D U) ↔ ∀ p, {p} ∈ D := by
  constructor
  · intro h p
    have hU : {S : Set P | (S ∩ Set.univ).Nonempty} ∈ ReportedMeeting P :=
      ⟨⟨_, rfl⟩, by simp, ⟨p, by simp⟩, fun x => by
        obtain ⟨r, hr, -⟩ := hP x x
        exact ⟨r, hr, trivial⟩⟩
    have hc : (Set.univ : Set P).encard ≠ 2 := fun hc => by
      obtain ⟨x, y, -, e⟩ := Set.encard_eq_two.1 hc
      obtain ⟨r, hx, hy⟩ := hP x y
      exact (e.subset (Set.mem_univ r)).elim hx hy
    obtain ⟨S, hS, e⟩ := ((determinesIn_reported_iff_points hU D).1 (h _ hU)).1 p ⟨trivial, hc⟩
    rw [Set.inter_univ] at e
    exact e ▸ hS
  · rintro h _ hU V hV he
    obtain ⟨A, rfl⟩ := hU.1
    obtain ⟨B, rfl⟩ := hV.1
    exact (forall_determinesIn_meeting_iff D).2 h A _ ⟨B, rfl⟩ he

end Atoms

end Cascade.Family.UpperSets.UniformMenus
