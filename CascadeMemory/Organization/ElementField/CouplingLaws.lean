import CascadeMemory.Organization.ElementField.JoinWithLaws
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# When a law coupling bearers changes the field

Let `C y` be a class of values at each bearer `y`.  Bearer `y` is forced into the class if `A y ⊆ C y`, and able to be
in it if `A y` meets `C y`.  For any law on which bearers are in the class, `field_classLaw` gives the field from the
per-bearer sets.
For nonempty sets and a record that puts the answer in the class, a law that between `m` and `k` bearers are in it,
`m ≤ k`, removes just the answers `x` for which fewer than `m` bearers are able or more than `k` are forced, `x`
included (`field_window`).  So an at-most-`k` law (`m = 0`) is idle iff every licensed reach point passes the second
test; an existential law (`m = 1`, `k = ⊤`) always is.  `field_implication` treats an implication between two bearers.

In that setting an at-most-`k` law that removes an answer is, given the per-bearer sets, equivalent to per-bearer facts
(`atMost_absorbed`).  Likewise a separable law joined to an at-most-one law is separable if it forces some bearer into
the class (`separable_atMostOne`), as in both instances of `JoinWithLaws` where at-most-one changes the field.  Other
coupling laws can remove an answer without being so (`Examples.effective_not_absorbed`).

Idleness is relative to the question asked: the at-most-one law that is idle for the landing (`Join.amo_idle`) decides,
over the same family, whether portion `3` is in the class (`amo_settles_other_question`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField
open Cascade.Answer Set

section ClassLaws
variable {X V : Type} (A C : X → Set V) (Lic : X → Prop) (R : V → Prop)

theorem field_classLaw (P : Set X → Prop) :
    Field {p ∈ elementFamily A Lic R | P {y | p.2 y ∈ C y}} Prod.fst =
      {x | Lic x ∧ ∃ a ∈ A x, R a ∧ ∃ S, P S ∧ {y | A y ⊆ C y} ⊆ S ∧ S ⊆ {y | (A y ∩ C y).Nonempty} ∧
        (x ∈ S ↔ a ∈ C x)} := by
  classical
  ext x
  constructor
  · rintro ⟨⟨x, v⟩, ⟨⟨hl, hr, hv⟩, hP⟩, rfl⟩
    exact ⟨hl, v x, hv x, hr, _, hP, fun y hy => hy (hv y), fun y hy => ⟨v y, hv y, hy⟩, Iff.rfl⟩
  · rintro ⟨hl, a, ha, hr, S, hP, hF, hS, hx⟩
    have (y : X) : ∃ b ∈ A y, (y = x → b = a) ∧ (b ∈ C y ↔ y ∈ S) := by
      by_cases e : y = x
      · subst e; exact ⟨a, ha, fun _ => rfl, hx.symm⟩
      by_cases h : y ∈ S
      · obtain ⟨b, hb, hc⟩ := hS h
        exact ⟨b, hb, (absurd · e), iff_of_true hc h⟩
      · obtain ⟨b, hb, hc⟩ := not_subset.1 fun h' => h (hF h')
        exact ⟨b, hb, (absurd · e), iff_of_false hc h⟩
    choose v hv hvx hvS using this
    exact ⟨(x, v), ⟨⟨hl, by simpa only [hvx x rfl] using hr, hv⟩, by simpa only [hvS, setOf_mem_eq] using hP⟩, rfl⟩

variable {A C Lic R} (hA : ∀ y, (A y).Nonempty) (hR : ∀ x a, R a → a ∈ C x)
include hA hR

theorem field_window {m k : ℕ∞} (hmk : m ≤ k) :
    Field {p ∈ elementFamily A Lic R | m ≤ {y | p.2 y ∈ C y}.encard ∧ {y | p.2 y ∈ C y}.encard ≤ k} Prod.fst =
      Field (elementFamily A Lic R) Prod.fst ∩
        {x | m ≤ {y | (A y ∩ C y).Nonempty}.encard ∧ 1 + {y | y ≠ x ∧ A y ⊆ C y}.encard ≤ k} := by
  have hc (x : X) : (insert x {y | A y ⊆ C y}).encard = 1 + {y | y ≠ x ∧ A y ⊆ C y}.encard := by
    rw [show insert x {y | A y ⊆ C y} = insert x {y | y ≠ x ∧ A y ⊆ C y} by ext y; by_cases y = x <;> simp [*],
      encard_insert_of_notMem (by simp), add_comm]
  rw [field_classLaw A C Lic R fun S => m ≤ S.encard ∧ S.encard ≤ k, field_elementFamily A Lic R hA]
  ext x
  constructor
  · rintro ⟨hl, a, ha, hr, S, ⟨hm, hk⟩, hF, hS, hx⟩
    exact ⟨⟨hl, a, ha, hr⟩, hm.trans (encard_le_encard hS),
      hc x ▸ (encard_le_encard (insert_subset (hx.2 (hR x a hr)) hF)).trans hk⟩
  · rintro ⟨⟨hl, a, ha, hr⟩, hm, hk⟩
    have hsub : insert x {y | A y ⊆ C y} ⊆ {y | (A y ∩ C y).Nonempty} :=
      insert_subset ⟨a, ha, hR x a hr⟩ fun y hy => (hA y).imp fun b hb => ⟨hb, hy hb⟩
    obtain ⟨S, h₁, h₂, h₃⟩ := exists_superset_subset_encard_eq hsub (le_max_left _ m)
      (max_le (encard_le_encard hsub) hm)
    exact ⟨hl, a, ha, hr, S, h₃ ▸ ⟨le_max_right _ _, max_le (hc x ▸ hk) hmk⟩, (subset_insert _ _).trans h₁, h₂,
      iff_of_true (h₁ (mem_insert _ _)) (hR x a hr)⟩

theorem field_implication (b b' : X) :
    Field {p ∈ elementFamily A Lic R | p.2 b ∈ C b → p.2 b' ∈ C b'} Prod.fst =
      Field (elementFamily A Lic R) Prod.fst ∩ {x | x = b ∨ A b ⊆ C b → (A b' ∩ C b').Nonempty} := by
  refine (field_classLaw A C Lic R fun S => b ∈ S → b' ∈ S).trans ?_
  rw [field_elementFamily A Lic R hA]
  ext x
  constructor
  · rintro ⟨hl, a, ha, hr, S, hP, hF, hS, hx⟩
    exact ⟨⟨hl, a, ha, hr⟩, fun h => hS (hP (h.elim (fun e => e ▸ hx.2 (hR x a hr)) fun h => hF h))⟩
  · rintro ⟨⟨hl, a, ha, hr⟩, h⟩
    refine ⟨hl, a, ha, hr, {y | y = x ∨ A y ⊆ C y ∨ (y = b' ∧ (A b' ∩ C b').Nonempty)}, ?_,
      fun y hy => .inr (.inl hy), ?_, iff_of_true (.inl rfl) (hR x a hr)⟩
    · rintro (e | h' | ⟨rfl, h'⟩)
      exacts [.inr (.inr ⟨rfl, h (.inl e.symm)⟩), .inr (.inr ⟨rfl, h (.inr h')⟩), .inr (.inr ⟨rfl, h'⟩)]
    · rintro y (rfl | h' | ⟨rfl, h'⟩)
      exacts [⟨a, ha, hR _ a hr⟩, (hA y).imp fun b hb => ⟨hb, h' hb⟩, h']

omit hA hR in
theorem atMost_absorbed {k : ℕ} {x : X} (hx : ¬ 1 + {y | y ≠ x ∧ A y ⊆ C y}.encard ≤ k) :
    ∃ A' : X → Set V, ∀ v : X → V,
      ((∀ y, v y ∈ A y) ∧ {y | v y ∈ C y}.encard ≤ k) ↔ ∀ y, v y ∈ A' y := by
  have hsub (v : X → V) (hv : ∀ y, v y ∈ A y) : {y | A y ⊆ C y} ⊆ {y | v y ∈ C y} := fun y hy => hy (hv y)
  by_cases hF : {y | A y ⊆ C y}.encard ≤ k
  · refine ⟨fun y => {a ∈ A y | a ∈ C y → A y ⊆ C y}, fun v => ⟨fun ⟨hv, hk⟩ y => ⟨hv y, fun hy => ?_⟩, fun h =>
      ⟨fun y => (h y).1, (encard_le_encard fun y hy => (h y).2 hy).trans hF⟩⟩⟩
    have hf := finite_of_encard_le_coe hF
    have hle : (k : ℕ∞) ≤ {y | A y ⊆ C y}.encard :=
      (ENat.lt_add_one_iff hf.encard_lt_top.ne).1 <| (not_le.1 hx).trans_le <|
        (add_le_add_right (encard_le_encard fun _ h => And.right h) 1).trans_eq (add_comm _ _)
    have := hf.eq_of_subset_of_encard_le (hsub v hv) (hk.trans hle)
    exact this.ge hy
  · exact ⟨fun _ => ∅, fun v => ⟨fun ⟨hv, hk⟩ => absurd ((encard_le_encard (hsub v hv)).trans hk) hF,
      fun h => (h x).elim⟩⟩

end ClassLaws

section Laws
open Organization.Laws SeparableLaws Join
variable {β P Cl : Type}

theorem separable_atMostOne {L : Organization.Laws.Law β P Cl} {A : β → Set (P → Set Cl)}
    (hA : ∀ c, L c ↔ ∀ b, sigC c b ∈ A b) {p : P} {x : Cl} {b : β} (hb : A b ⊆ {s | x ∈ s p}) :
    Separable fun c => L c ∧ AtMostOneLaw p x c :=
  ⟨fun y => {s ∈ A y | x ∈ s p → y = b}, fun c =>
    ⟨fun ⟨hL, h⟩ y => ⟨(hA c).1 hL y, fun hy => h y b hy (hb ((hA c).1 hL b))⟩, fun h =>
      ⟨(hA c).2 fun y => (h y).1, fun _ _ hy hz => ((h _).2 hy).trans ((h _).2 hz).symm⟩⟩⟩

example : Separable coupled := separable_atMostOne sepL_iff (b := 3) fun _ h => h.1.2.2 (h.2 rfl)

example : Separable fun c : Classif (Fin 3) Unit Unit => c () 2 () ∧ AtMostOneLaw () () c :=
  separable_atMostOne (A := fun b => {s | b = 2 → () ∈ s ()}) (b := 2)
    (fun c => ⟨fun h b hb => by subst hb; exact h, fun h => h 2 rfl⟩) fun _ h => h rfl

open _root_.Organization.Integrated _root_.Organization.IntegratedLaws in
theorem amo_settles_other_question :
    Field (famL [perspLaw, interiorLaw, crossLaw]) (·.inS 3) = univ ∧
      Field (famL [amoS, perspLaw, interiorLaw, crossLaw]) (·.inS 3) = {false} := by
  have hs := famL_cons_sub _ _ sOnly_mem
  refine ⟨eq_univ_of_forall fun b => ?_, Subset.antisymm ?_ ?_⟩
  · cases b
    exacts [⟨sOnly, hs, rfl⟩, ⟨base, famL_all ▸ base_mem, rfl⟩]
  · rintro _ ⟨s, hs, rfl⟩
    have hl : s.land = 1 := amo_idle.subset ⟨s, hs, rfl⟩
    obtain ⟨-, ⟨-, hc⟩, ho, h⟩ := hs
    refine Bool.eq_false_iff.2 fun h3 => ?_
    have hS : s.inS s.land = true := hc ▸ ho
    exact absurd (mem_adm_none.1 h amoS (by simp) 1 3 (hl ▸ hS) h3) (by decide)
  · rintro _ rfl
    exact ⟨sOnly, sOnly_mem, rfl⟩

end Laws

namespace Examples

/-- Allowed values of three bearers. -/
def three : Fin 3 → Set (Fin 3) := ![univ, {1, 2}, {0}]

theorem effective_not_absorbed :
    Field (elementFamily three (fun _ => True) (· = 0)) Prod.fst = {0, 2} ∧
      Field {p ∈ elementFamily three (fun _ => True) (· = 0) | p.2 0 = p.2 1} Prod.fst = {2} ∧
      ¬ ∃ A' : Fin 3 → Set (Fin 3), ∀ v : Fin 3 → Fin 3,
        ((∀ y, v y ∈ three y) ∧ v 0 = v 1) ↔ ∀ y, v y ∈ A' y := by
  refine ⟨?_, ?_, fun ⟨A', h⟩ => ?_⟩
  · rw [field_elementFamily _ _ _ (by simp [Fin.forall_fin_succ, three])]
    ext x; fin_cases x <;> simp [reachSet, three]
  · ext x
    constructor
    · rintro ⟨⟨x, v⟩, ⟨⟨-, hr, hv⟩, h⟩, rfl⟩
      have h1 := hv 1
      fin_cases x <;> simp_all [three]
    · rintro rfl
      exact ⟨(2, ![1, 1, 0]), by simp [elementFamily, Fin.forall_fin_succ, three], rfl⟩
  · have h1 := (h ![1, 1, 0]).1 (by simp [Fin.forall_fin_succ, three])
    have h2 := (h ![2, 2, 0]).1 (by simp [Fin.forall_fin_succ, three])
    have := (h ![1, 2, 0]).2 (by simpa [Fin.forall_fin_succ] using ⟨h1 0, h2 1, h1 2⟩)
    simp at this

end Examples

end Cascade.Organization.ElementField
