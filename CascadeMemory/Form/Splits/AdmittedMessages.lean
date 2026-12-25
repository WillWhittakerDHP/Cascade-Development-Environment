import CascadeMemory.Form.Splits.BlockProfiles
import CascadeMemory.Form.Splits.CutProfiles
import CascadeMemory.Form.Splits.ProfileOrder

/-!
# Messages that need be correct on admitted states only

A partial verdict `T` takes the value `none` at inadmissible states, so equality of response profiles
compares admission too.  Whatever rule combines messages of finitely many parts into the verdict on admitted states, the
messages can be chosen as functions of the parts' profiles (`exists_on_profiles`).  In a tree of gates this holds of the
leaves only: the value of an inner gate need not be a function of the profile of its block
(`inner_gate_not_on_profile`).

Agreement wherever both states are admitted need not be transitive (`compatible_not_trans`); `exists_node_decoder` has a
condition under which messages that suffice one at a time suffice together.  If all parts hold the same bit, their
messages determine it iff some part sends its bit (`same_bit_iff`).  Over a tree, a least total for an arbitrary
admitted family is attained by the profiles of some total verdict that extends the partial one (`exists_isScheme_iff`);
at one cut it is a chromatic number (`exists_decoder_iff`).

For the tables of a family of windows, if every entry extends to a whole, any one table tells whether there is a whole
with a property that every window shows (`tables_nonempty_iff`).  With at least one window and a property that
something has, the answer is not the same for all such families of tables (`tables_not_constant`).  When entries need
not extend and the windows, each with some state of its own, share nothing but a boundary, a message about one table
is adequate beside the other tables, for whether there is a whole with a given value at the boundary, iff it tells
whether that table shows the value (`boundary_message_iff`); with at least two windows it is adequate
for whether there is a whole at all iff it tells which boundary values that table shows (`whole_message_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

theorem exists_on_profiles {J O : Type*} [Finite J] [DecidableEq J] {Y M : J → Type*} (T : (∀ j, Y j) → Option O)
    (G : (∀ j, M j) → O) (f : ∀ j, Y j → M j) (h : ∀ y, ∀ o ∈ T y, G (fun j => f j (y j)) = o) :
    ∃ f' : ∀ j, Y j → M j, (∀ y, ∀ o ∈ T y, G (fun j => f' j (y j)) = o) ∧
      ∀ j a a', (∀ z, T (Function.update z j a) = T (Function.update z j a')) → f' j a = f' j a' := by
  let p j (a : Y j) z := T (Function.update z j a)
  let s j (a : Y j) : Y j := (⟨a, rfl⟩ : ∃ b, p j b = p j a).choose
  have hs j a : p j (s j a) = p j a := (⟨a, rfl⟩ : ∃ b, p j b = p j a).choose_spec
  refine ⟨fun j a => f j (s j a), fun y o ho => h (fun j => s j (y j)) o ?_, fun j a a' e => ?_⟩
  · rwa [eq_of_finite_ne (Q := T) (Set.toFinite _) fun j z => congrFun (hs j (y j)) z]
  · have : p j a = p j a' := funext e
    simp only [s, this]

theorem inner_gate_not_on_profile :
    let T : Fin 3 → Bool → Bool → Option Bool := fun a b c => if b && a != 1 then none else some (a != 2 && c)
    let Fits := fun (f : Fin 3 → Bool) (g h : Bool → Bool) => ∀ a b c, ∀ o ∈ T a b c, (f a && g b && h c) = o
    T 0 true = T 2 true ∧ (∃ f g h, Fits f g h) ∧
      ∀ f g h, Fits f g h → (f 0 && g true) ≠ (f 2 && g true) := by
  refine ⟨by decide, ⟨(· != 2), fun _ => true, id, by decide⟩, fun f g h H => ?_⟩
  have h1 := H 0 false true true rfl
  have h2 := H 1 true true true rfl
  have h3 := H 2 false true false rfl
  revert h1 h2 h3
  cases f 0 <;> cases f 1 <;> cases f 2 <;> cases g true <;> cases g false <;> simp

theorem compatible_not_trans :
    let T : Fin 3 → Bool → Option Bool := fun u v => if v = (u == 1) then some (u != 2) else none
    let R := fun u u' => ∀ v, ∀ o ∈ T u v, ∀ o' ∈ T u' v, o = o'
    R 0 1 ∧ R 1 2 ∧ ¬ R 0 2 := by
  decide

theorem same_bit_iff {J : Type*} {M : J → Type*} (m : ∀ j, Bool → M j) :
    (∃ d : (∀ j, M j) → Bool, ∀ b, d (fun j => m j b) = b) ↔ ∃ j, Function.Injective (m j) := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    by_contra! h
    have e : (fun j => m j true) = fun j => m j false := funext fun j => by
      simpa [Function.Injective, eq_comm] using h j
    exact Bool.noConfusion ((hd true).symm.trans ((congrArg d e).trans (hd false)))
  · rintro ⟨j, hj⟩
    exact ⟨fun μ => decide (μ j = m j true), fun b => by simp [hj.eq_iff]⟩

theorem tables_nonempty_iff {K X : Type*} {E : K → Type*} {r : ∀ k, X → E k} {T : ∀ k, Set (E k)}
    (hT : ∀ k, ∀ e ∈ T k, ∃ x, r k x = e ∧ ∀ l, r l x ∈ T l) {p : X → Prop} (k : K) {q : E k → Prop}
    (hq : ∀ x, p x ↔ q (r k x)) : {e ∈ T k | q e}.Nonempty ↔ ∃ x, p x ∧ ∀ l, r l x ∈ T l :=
  ⟨fun ⟨e, he, h⟩ => (hT k e he).imp fun x ⟨hx, hl⟩ => ⟨(hq x).2 (hx ▸ h), hl⟩,
    fun ⟨x, h, hx⟩ => ⟨_, hx k, (hq x).1 h⟩⟩

theorem tables_not_constant {K X : Type*} [Nonempty K] {E : K → Type*} (r : ∀ k, X → E k) {p : X → Prop}
    (hp : ∃ x, p x) :
    ¬ ∃ c : Prop, ∀ T : ∀ k, Set (E k), (∀ k, ∀ e ∈ T k, ∃ x, r k x = e ∧ ∀ l, r l x ∈ T l) →
      (c ↔ ∃ x, p x ∧ ∀ l, r l x ∈ T l) := by
  rintro ⟨c, hc⟩
  have h1 := hc (fun k => Set.range (r k)) (by rintro k _ ⟨x, rfl⟩; exact ⟨x, rfl, fun l => ⟨x, rfl⟩⟩)
  have h0 := hc (fun _ => ∅) (by simp)
  simp only [Set.mem_range_self, implies_true, and_true, hp, iff_true] at h1
  simp [h1] at h0

theorem boundary_message_iff {K B M : Type*} {F : K → Type*} [∀ k, Nonempty (F k)] (b : B) (k : K)
    (m : Set (B × F k) → M) :
    (∀ T T' : ∀ l, Set (B × F l), (∀ l ≠ k, T l = T' l) → m (T k) = m (T' k) →
      ((∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T l) ↔ ∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T' l)) ↔
    ∀ S S', m S = m S' → ((∃ c, (b, c) ∈ S) ↔ ∃ c, (b, c) ∈ S') := by
  classical
  have sk (T : ∀ l, Set (B × F l)) : (∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T l) ↔ ∀ l, ∃ c, (b, c) ∈ T l :=
    ⟨fun ⟨y, h⟩ l => ⟨y l, h l⟩, fun h => ⟨fun l => (h l).choose, fun l => (h l).choose_spec⟩⟩
  simp only [sk]
  constructor
  · intro h S S' e
    let U (S : Set (B × F k)) : ∀ l, Set (B × F l) := Function.update (fun _ => Set.univ) k S
    have key S : (∀ l, ∃ c, (b, c) ∈ U S l) ↔ ∃ c, (b, c) ∈ S := by
      refine ⟨fun H => by simpa [U] using H k, fun H l => ?_⟩
      by_cases hl : l = k
      · subst hl; simpa [U] using H
      · simp [U, hl]
    rw [← key S, ← key S']
    exact h (U S) (U S') (fun l hl => by simp [U, hl]) (by simpa [U] using e)
  · intro h T T' hT e
    refine forall_congr' fun l => ?_
    by_cases hl : l = k
    · subst hl; exact h _ _ e
    · rw [hT l hl]

theorem whole_message_iff {K B M : Type*} [Nontrivial K] {F : K → Type*} [∀ k, Nonempty (F k)] (k : K)
    (m : Set (B × F k) → M) :
    (∀ T T' : ∀ l, Set (B × F l), (∀ l ≠ k, T l = T' l) → m (T k) = m (T' k) →
      ((∃ b, ∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T l) ↔ ∃ b, ∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T' l)) ↔
    ∀ S S', m S = m S' → ∀ b, (∃ c, (b, c) ∈ S) ↔ ∃ c, (b, c) ∈ S' := by
  classical
  have sk (T : ∀ l, Set (B × F l)) (b) : (∃ y : ∀ l, F l, ∀ l, (b, y l) ∈ T l) ↔ ∀ l, ∃ c, (b, c) ∈ T l :=
    ⟨fun ⟨y, h⟩ l => ⟨y l, h l⟩, fun h => ⟨fun l => (h l).choose, fun l => (h l).choose_spec⟩⟩
  simp only [sk]
  constructor
  · intro h S S' e b
    obtain ⟨j, hj⟩ := exists_ne k
    let U (S : Set (B × F k)) : ∀ l, Set (B × F l) := Function.update (fun _ => {p | p.1 = b}) k S
    have key S : (∃ b', ∀ l, ∃ c, (b', c) ∈ U S l) ↔ ∃ c, (b, c) ∈ S := by
      constructor
      · rintro ⟨b', H⟩
        have h1 := H j
        have h2 := H k
        simp [U, hj] at h1 h2
        subst h1; exact h2
      · intro H
        refine ⟨b, fun l => ?_⟩
        by_cases hl : l = k
        · subst hl; simpa [U] using H
        · simp [U, hl]
    rw [← key S, ← key S']
    exact h (U S) (U S') (fun l hl => by simp [U, hl]) (by simpa [U] using e)
  · intro h T T' hT e
    refine exists_congr fun b => forall_congr' fun l => ?_
    by_cases hl : l = k
    · subst hl; exact h _ _ e b
    · rw [hT l hl]

end Cascade.Form.Splits.ProfileTrees
