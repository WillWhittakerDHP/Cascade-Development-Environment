import CascadeMemory.Inquiry.ChangeVersusRevision.Change

/-!
# Replacing the rule in force

A case is a physical account with the rule by which it is judged.  Putting the rule `g` in place of whatever rule was
in force is a restriction of the cases themselves only if each physical account was already admitted under `g`.  On
cases that carry the earlier and the later rule, with the physical account fixed, it is the restriction "the later rule
is `g`", and it leaves the earlier cases as they were (`replaceRule_restriction`).  A verdict determined under the old
rule can be underdetermined after the replacement: in `replaceRule_reopens` the old rule is met in both physical
accounts and the new one only in one of them.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open Answer

variable {P G : Type}

theorem replaceRule_restriction (Γ : Set (P × G)) (g : G) :
    let replaced := (fun s : P × G => (s.1, g)) '' Γ
    let H := lawful (fun s s' : P × G => s'.1 = s.1) ∩ before Γ ∩ after {s | s.2 = g}
    ((∃ φ, revise Γ φ = replaced) ↔ ∀ s ∈ Γ, (s.1, g) ∈ Γ) ∧ present H = replaced ∧ Prod.fst '' H = Γ := by
  refine ⟨(revision_explains_iff _ _).trans Set.image_subset_iff, Set.ext fun s => ⟨?_, ?_⟩, Set.ext fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨h, ha⟩, hb⟩, rfl⟩; exact ⟨a, ha, Prod.ext h.symm hb.symm⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨(a, (a.1, g)), ⟨⟨rfl, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact hx.1.2
  · exact fun hs => ⟨(s, (s.1, g)), ⟨⟨rfl, hs⟩, rfl⟩, rfl⟩

theorem replaceRule_reopens :
    let Γ : Set (Bool × Bool) := {s | s.2 = false}
    let complies : Bool × Bool → Bool := fun s => s.1 || !s.2
    Field.Determined Γ complies true ∧ Field.Underdetermined ((fun s => (s.1, true)) '' Γ) complies := by
  refine ⟨⟨⟨(true, false), rfl⟩, ?_⟩, (true, true), ⟨(true, false), rfl, rfl⟩, (false, true),
    ⟨(false, false), rfl, rfl⟩,
    by decide⟩
  rintro ⟨a, b⟩ (rfl : b = false); simp

end Cascade.Inquiry.ChangeVersusRevision
