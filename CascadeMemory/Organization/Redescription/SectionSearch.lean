import CascadeMemory.Organization.Redescription.JointLimits
import Mathlib.Data.Fintype.Pi

/-!
# Searching for a section

Whether a coarsening has a `MultiSection` is decidable: it is enough to try the finitely many choices of a set of fine
holders for each coarse one, with every fine holder as an extra (`MultiSection.exists_iff`).  The same holds of the
sections with one holder for each coarse one (`MultiSection.exists_single_iff`).  A jointly conservative coarsening may
have no `MultiSection`, with two old referents (`JointLimits.OpenWhole.no_multiSection`) as with one
(`LiftClosure.no_multiSection`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint

section
variable {P Pc : Pres} {K : Coarsening P Pc}

theorem MultiSection.congr {fib fib' : Nat → List Nat} {ex ex' : List Nat}
    (hf : ∀ o ∈ Pc.holders, ∀ h, h ∈ fib o ↔ h ∈ fib' o) (he : ∀ h ∈ ex, h ∈ ex')
    (he' : ∀ h ∈ ex', P.isHolder h = true) (M : MultiSection K fib ex) : MultiSection K fib' ex' := by
  have ov : ∀ oa ∈ none :: Pc.holders.map some, ∀ h, h ∈ over fib oa ↔ h ∈ over fib' oa := by
    rintro (_ | o) ho h
    · rfl
    · have ho : o ∈ Pc.holders := by simpa using ho
      simp [over, hf o ho]
  refine ⟨fun o ho => ?_, he', fun x hx hu => ?_, fun oa ha oc hc hl h hh => ?_, fun e hk => ?_⟩
  · obtain ⟨h1, h2⟩ := M.chosen o ho
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ h1
    exact ⟨List.ne_nil_of_mem ((hf o ho g).1 hg), fun h hh => h2 h ((hf o ho h).2 hh)⟩
  · rcases M.pres x hx hu with ⟨h, hh, hx⟩ | ⟨y, hy, hyu, H⟩
    · exact .inl ⟨h, he h hh, hx⟩
    · exact .inr ⟨y, hy, hyu, fun o ho hyo => let ⟨h, hh, hx⟩ := H o ho hyo; ⟨h, (hf o ho h).1 hh, hx⟩⟩
  · obtain ⟨g, hg, hl'⟩ := M.lic oa ha oc hc hl h ((ov oa ha h).2 hh)
    exact ⟨g, (ov oc hc g).1 hg, hl'⟩
  · obtain ⟨e', he', H⟩ := M.kn e hk
    exact ⟨e', he', fun o ho o' ho' hx => let ⟨h, hh, h', hh', r⟩ := H o ho o' ho' hx
      ⟨h, (hf o ho h).1 hh, h', (hf o' ho' h').1 hh', r⟩⟩

theorem MultiSection.exists_iff : (∃ fib extras, MultiSection K fib extras) ↔
    ∃ f : {o // o ∈ Pc.holders} → Finset {h // h ∈ P.holders},
      MultiSection K (fun o => if ho : o ∈ Pc.holders then
        (P.holders.attach.filter (· ∈ f ⟨o, ho⟩)).map (·.1) else []) P.holders := by
  classical
  refine ⟨fun ⟨fib, extras, M⟩ => ⟨fun o => {h | h.1 ∈ fib o.1}, ?_⟩, fun ⟨_, M⟩ => ⟨_, _, M⟩⟩
  refine MultiSection.congr (fun o ho h => ?_) (fun h hh => P.mem_holders.2 (M.extra h hh))
    (fun h hh => P.mem_holders.1 hh) M
  simp only [ho, dif_pos, List.mem_map, List.mem_filter, List.mem_attach, true_and, Finset.mem_filter,
    Finset.mem_univ, decide_eq_true_eq, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
  exact ⟨fun hh => ⟨hh, P.mem_holders.2 ((M.chosen o ho).2 h hh).1⟩, fun hh => hh.1⟩

instance : Decidable (∃ fib extras, MultiSection K fib extras) := decidable_of_iff _ MultiSection.exists_iff.symm

theorem MultiSection.exists_single_iff :
    (∃ (sec : Nat → Nat) (extras : List Nat), MultiSection K (fun o => [sec o]) extras) ↔
    ∃ f : {o // o ∈ Pc.holders} → {h // h ∈ P.holders},
      MultiSection K (fun o => [if ho : o ∈ Pc.holders then (f ⟨o, ho⟩).1 else 0]) P.holders := by
  refine ⟨fun ⟨sec, extras, M⟩ => ⟨fun o => ⟨sec o, P.mem_holders.2 ((M.chosen o o.2).2 _ (by simp)).1⟩, ?_⟩,
    fun ⟨_, M⟩ => ⟨_, _, M⟩⟩
  exact M.congr (fun o ho h => by simp [ho]) (fun h hh => P.mem_holders.2 (M.extra h hh))
    fun h hh => P.mem_holders.1 hh

instance : Decidable (∃ (sec : Nat → Nat) (extras : List Nat), MultiSection K (fun o => [sec o]) extras) :=
  decidable_of_iff _ MultiSection.exists_single_iff.symm

end

theorem JointLimits.OpenWhole.no_multiSection (fib : Nat → List Nat) (extras : List Nat) :
    ¬ MultiSection JointLimits.OpenWhole.K fib extras := fun M =>
  absurd ⟨fib, extras, M⟩ (by decide : ¬ ∃ fib extras, MultiSection JointLimits.OpenWhole.K fib extras)

end Cascade.Organization.Redescription
