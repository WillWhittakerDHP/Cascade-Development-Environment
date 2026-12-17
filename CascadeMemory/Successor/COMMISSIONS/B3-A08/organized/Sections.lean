import Cascade.Assembly
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Basic

/-!
# Typed conditions over varying organizations: absence is not a value, regrouping is lossless
(B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.

Participants `b : B` carry heterogeneous condition types `St b`.  An organization supplies a
membership `m : Set B`; a **borne condition** of that organization is a dependent assignment
`Asg St m := ∀ b, b ∈ m → St b` — a non-member has *no* coordinate.  (This is the replay's
`ASIMath.Move.Asg`, re-stated on N-r2.)

* `sigma_equiv_padded` (the standard encoding, made explicit): organization-with-
  condition pairs `Σ m, Asg St m` are in bijection with option-padded total assignments
  `∀ b, Option (St b)`, *provided* the support of the padding is read as membership.  So absence can
  be encoded as a value — `none` — without loss, as long as the encoding is not confused with a value of
  the condition type itself.
* `Flatten.conflates`, `Flatten.membership_open`: when a condition type already has an absence-like
  value (a sensor that can report "no reading": `St b = Option V`), flattening `Option (Option V)` to
  `Option V` identifies *non-member* with *member reporting nothing*; the question "is `b` a member?"
  is then unsettled (N-r2 `Field.Underdetermined`) on two configurations with the same flattened value.
  Absence of a coordinate and absence of a reading are different facts.
* `res`, `res_id`, `res_comp`: restriction along an inclusion of memberships is functorial (a presheaf
  on memberships).  Organizational inclusion acts contravariantly on borne conditions.
* `regroup` (**nesting is lossless**): a total assignment over participants is equivalent to an
  assignment over groups of assignments over each group's members (Harel depth; Book II grouping).
  Regrouping creates and destroys no configuration *of a free product*; it carries no admissibility
  and does not route shared assignments (the replay's `valid3_iff_nested` is the substantive,
  wire-aware regrouping).  What a grouping changes is which criteria are conjunctions of group-local
  conditions.  Groupings are representational, but the *finest* conjunctive splitting of a criterion is
  a fact about the criterion (`Grouping.exists_finest`) — so a non-splitting verdict along one chosen
  grouping is not yet a fact about the whole.  (Reconciled after critic finding 10.)
* Not here: a gluing (sheaf) condition for borne conditions over overlapping memberships.  Its failure
  — compatible local conditions that do not glue into an admitted joint one — is where correlation lost
  by projecting first lives; N-r2's join trees give the positive case.
-/

set_option autoImplicit false

namespace B3A08.Sections

open Cascade.Answer

variable {B : Type} (St : B → Type)

/-- A borne condition of membership `m`: members only. -/
def Asg (m : Set B) : Type := ∀ b, b ∈ m → St b

/-- Option-padded total assignment. -/
def Padded : Type := ∀ b, Option (St b)

open Classical in
/-- Pad a borne condition with `none` outside its membership. -/
noncomputable def pad {m : Set B} (a : Asg St m) : Padded St :=
  fun b => if h : b ∈ m then some (a b h) else none

/-- Read membership and condition back from a padding. -/
def unpad (p : Padded St) : Σ m : Set B, Asg St m :=
  ⟨{b | (p b).isSome}, fun b h => (p b).get h⟩

theorem sigma_eq {m m' : Set B} (e : m' = m) (a' : Asg St m') (a : Asg St m)
    (h : ∀ b (hb : b ∈ m'), a' b hb = a b (e ▸ hb)) : (⟨m', a'⟩ : Σ m : Set B, Asg St m) = ⟨m, a⟩ := by
  subst e
  congr
  funext b hb
  exact h b hb

open Classical in
/-- **Absence encoded as `none`, with its support read as membership, loses nothing.** -/
noncomputable def sigma_equiv_padded : (Σ m : Set B, Asg St m) ≃ Padded St where
  toFun x := pad St x.2
  invFun := unpad St
  left_inv := by
    rintro ⟨m, a⟩
    have hm : {b | (pad St a b).isSome} = m := by
      ext b; by_cases h : b ∈ m <;> simp [pad, h]
    refine sigma_eq St hm _ _ fun b hb => ?_
    have hbm : b ∈ m := hm ▸ hb
    simp only [pad, dif_pos hbm, Option.get_some]
  right_inv := by
    intro p
    funext b
    change pad St (unpad St p).2 b = p b
    unfold pad unpad
    split
    next h => exact Option.some_get h
    next h => exact (Option.not_isSome_iff_eq_none.1 h).symm

/-! ## Absence of a coordinate versus absence of a reading -/

namespace Flatten

/-- One participant whose condition is itself optional (a reading that may be missing). -/
abbrev Reading := Option Bool

/-- Configurations: is the participant a member, and if so, its reading. -/
abbrev Cfg := Option Reading

/-- Flattening the two `Option` layers. -/
def flat : Cfg → Option Bool := Option.join

def nonMember : Cfg := none
def silentMember : Cfg := some none

/-- **Flattening conflates non-membership with a member reporting nothing.** -/
theorem conflates : flat nonMember = flat silentMember ∧ nonMember ≠ silentMember :=
  ⟨rfl, by simp [nonMember, silentMember]⟩

/-- **Membership is then unsettled** among configurations agreeing on the flattened value. -/
theorem membership_open :
    Field.Underdetermined {c : Cfg | flat c = none} (fun c => c.isSome) :=
  ⟨nonMember, rfl, silentMember, rfl, by simp [nonMember, silentMember]⟩

end Flatten

/-! ## Restriction along organizational inclusion -/

/-- Restrict a borne condition to a smaller membership. -/
def res {m m' : Set B} (h : m ⊆ m') (a : Asg St m') : Asg St m := fun b hb => a b (h hb)

theorem res_id {m : Set B} (a : Asg St m) : res St (subset_refl m) a = a := rfl

theorem res_comp {m m' m'' : Set B} (h : m ⊆ m') (h' : m' ⊆ m'') (a : Asg St m'') :
    res St h (res St h' a) = res St (h.trans h') a := rfl

/-! ## Regrouping -/

/-- **Nesting is lossless**: participants grouped by `g` — an assignment to all participants is an
assignment, to each group, of an assignment to its members. -/
def regroup {G : Type} (g : B → G) : (∀ b, St b) ≃ ∀ k : G, ∀ b : {b // g b = k}, St b where
  toFun x k b := x b
  invFun y b := y (g b) ⟨b, rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext k ⟨b, hb⟩
    subst hb
    rfl

end B3A08.Sections
