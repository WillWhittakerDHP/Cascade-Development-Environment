import Cascade.Support

/-!
# What a set of records establishes about membership

A record affirms one member, reports absence within a coverage, or claims that a list is complete.  What a set of
records establishes is the family of member sets that every record of an admitted source allows.  A record that was
not made, or whose source is only recorded, imposes nothing.  When some member set is allowed, membership of `a` is
settled only by a single admitted record that speaks of `a`: positively by an affirmation of `a` or a complete list
with `a` (`member_settled_iff`), negatively by an absence report covering `a` or a complete list without `a`
(`nonmember_settled_iff`).  In every other case it is open.
-/

set_option autoImplicit false

namespace Cascade.Supply
open Cascade.Answer Cascade.Support

variable {α σ : Type}

/-- A record about which things are members: `a` is one; none was found within the coverage `V`, where the finding is
taken to be reliable; the members are exactly those of `L`. -/
inductive MemberRecord (α : Type)
  | affirms (a : α)
  | absent (V : Set α)
  | complete (L : Set α)

/-- The member sets a record is compatible with. -/
def MemberRecord.Allows : MemberRecord α → Set α → Prop
  | affirms a, R => a ∈ R
  | absent V, R => ∀ a ∈ V, a ∉ R
  | complete L, R => R = L

/-- What the records `S`, each with its source, establish when the sources in `adm` are admitted. -/
def established (adm : Set σ) (S : Set (σ × MemberRecord α)) : Set (Set α) :=
  fam Set.univ (fun r => r.2.Allows) {r ∈ S | r.1 ∈ adm}

variable {adm : Set σ} {S : Set (σ × MemberRecord α)} {a : α}

theorem member_settled_iff (hne : (established adm S).Nonempty) :
    Field.Determined (established adm S) (fun R => a ∈ R) True ↔
      ∃ s ∈ adm, (s, .affirms a) ∈ S ∨ ∃ L, a ∈ L ∧ (s, .complete L) ∈ S := by
  constructor
  · rintro ⟨⟨R, hR⟩, h⟩
    by_contra! hc
    refine (of_eq_true (h (R \ {a}) ⟨trivial, ?_⟩)).2 rfl
    rintro ⟨s, b | V | L⟩ hr
    · exact ⟨hR.2 _ hr, fun e => (hc s hr.2).1 (e ▸ hr.1)⟩
    · exact fun b hb hbR => hR.2 _ hr b hb hbR.1
    · obtain rfl : R = L := hR.2 _ hr
      exact Set.diff_singleton_eq_self fun ha => (hc s hr.2).2 R ha hr.1
  · rintro ⟨s, hs, h | ⟨L, ha, h⟩⟩
    · exact ⟨hne, fun R hR => eq_true (hR.2 _ ⟨h, hs⟩)⟩
    · exact ⟨hne, fun R hR => eq_true ((hR.2 _ ⟨h, hs⟩ : R = L) ▸ ha)⟩

theorem nonmember_settled_iff (hne : (established adm S).Nonempty) :
    Field.Determined (established adm S) (fun R => a ∈ R) False ↔
      ∃ s ∈ adm, (∃ V, a ∈ V ∧ (s, .absent V) ∈ S) ∨ ∃ L, a ∉ L ∧ (s, .complete L) ∈ S := by
  constructor
  · rintro ⟨⟨R, hR⟩, h⟩
    by_contra! hc
    refine of_eq_false (h (insert a R) ⟨trivial, ?_⟩) (Set.mem_insert a R)
    rintro ⟨s, b | V | L⟩ hr
    · exact Set.mem_insert_of_mem a (hR.2 _ hr)
    · rintro b hb (rfl | hbR)
      exacts [(hc s hr.2).1 V hb hr.1, hR.2 _ hr b hb hbR]
    · obtain rfl : R = L := hR.2 _ hr
      exact Set.insert_eq_of_mem (by_contra fun ha => (hc s hr.2).2 R ha hr.1)
  · rintro ⟨s, hs, ⟨V, ha, h⟩ | ⟨L, ha, h⟩⟩
    · exact ⟨hne, fun R hR => eq_false (hR.2 _ ⟨h, hs⟩ a ha)⟩
    · exact ⟨hne, fun R hR => eq_false ((hR.2 _ ⟨h, hs⟩ : R = L) ▸ ha)⟩

end Cascade.Supply
