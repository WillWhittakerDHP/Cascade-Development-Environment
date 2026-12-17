import Cascade.Support

/-!
# RR-13 Target A: the deletion filter reaches every support (Cascade 1.0.1)

Research corollaries, not adopted mathematics.

`Cascade.Support.shrink` returns one support, chosen by the order of the catalogue list.  Every support is
reached by some order: list the premises outside the support first, then the support.

* `shrink_skip`: premises examined while the premises still to come already pass the test are dropped.
* `shrink_reaches`: for a monotone test and a list `T` whose members form a minimal passing set, the filter
  run on `D ++ T` returns exactly the members of `T`.
* `shrink_reaches_support`: over a listed background, every support `S` of an exclusion within the members of
  `C` is the filter's output on the permutation `C.filter (· ∉ S) ++ C.filter (· ∈ S)` of `C`.
  No duplicate-freeness of `C` is needed.
* `essential_iff_mem_all_shrink`, `relevant_iff_mem_some_shrink`: a premise is essential iff it lies in every
  filter output over all orders, relevant iff in some.
-/

namespace RR13.ShrinkComplete
open Cascade.Support

section General
variable {P : Type}

/-- **Skipping**: while the premises still to come pass the test, each premise examined is dropped. -/
theorem shrink_skip {test : List P → Bool} (hm : Mono test) (T : List P) :
    ∀ (D kept : List P), test (kept ++ T) = true → shrink test kept (D ++ T) = shrink test kept T
  | [], _, _ => rfl
  | d :: D, kept, h => by
    have ht : test (kept ++ (D ++ T)) = true :=
      hm _ _ (fun x hx => by
        rcases List.mem_append.1 hx with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h1)) h
    simp only [List.cons_append, shrink, ht, ite_true]
    exact shrink_skip hm T D kept h

/-- **The filter reaches every minimal passing set.**  If the members of `T` pass the test and no list
with members inside `T` passes without containing all of them, the filter on `D ++ T` returns exactly
the members of `T`, whatever `D` is. -/
theorem shrink_reaches [DecidableEq P] {test : List P → Bool} (hm : Mono test) (D T : List P)
    (hT : test T = true)
    (hmin : ∀ L : List P, (∀ x ∈ L, x ∈ T) → test L = true → ∀ x ∈ T, x ∈ L) (x : P) :
    x ∈ shrink test [] (D ++ T) ↔ x ∈ T := by
  rw [shrink_skip hm T D [] (by simpa using hT)]
  obtain ⟨hs, hsub⟩ := shrink_sound hm hT
  exact ⟨hsub x, hmin _ hsub hs x⟩

end General

section Listed
variable {M A P : Type}

/-- Two lists with the same members give the same exclusion test. -/
theorem excludesB_congr (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool) {S T : List P}
    (h : ∀ p, p ∈ S ↔ p ∈ T) : excludesB bs prem q X S = excludesB bs prem q X T := by
  have hm := excludesB_mono bs prem q X
  cases hS : excludesB bs prem q X S <;> cases hT : excludesB bs prem q X T
  · rfl
  · exact absurd (hm T S (fun p hp => (h p).2 hp) hT) (by simp [hS])
  · exact absurd (hm S T (fun p hp => (h p).1 hp) hS) (by simp [hT])
  · rfl

variable [DecidableEq P]

/-- **The deletion filter reaches every support.**  Over a listed background, for any support `S` of
the exclusion within the members of `C`, the filter run on the order "premises outside `S`, then `S`"
— a permutation of `C` — returns exactly `S`.  (`C` need not be duplicate-free.) -/
theorem shrink_reaches_support (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    (C : List P) {S : Set P}
    (hS : IsSupport {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C} S) :
    ∃ C' : List P, C'.Perm C ∧ {p | p ∈ shrink (excludesB bs prem q X) [] C'} = S := by
  classical
  let T := C.filter (fun p => decide (p ∈ S))
  let D := C.filter (fun p => !decide (p ∈ S))
  have hmemT : ∀ p, p ∈ T ↔ p ∈ S := by
    intro p
    simp only [T, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS.1 h, h⟩⟩
  have hsetT : {p | p ∈ T} = S := Set.ext hmemT
  refine ⟨D ++ T, ?_, ?_⟩
  · exact List.perm_append_comm.trans (List.filter_append_perm _ C)
  · have hm := excludesB_mono bs prem q X
    have hT : excludesB bs prem q X T = true := by
      rw [excludesB_iff, hsetT]; exact hS.2.1
    refine Set.ext fun x => ?_
    rw [Set.mem_ofPred_eq, shrink_reaches hm D T hT ?_ x, hmemT]
    intro L hL hLt y hyT
    rw [excludesB_iff] at hLt
    have hsub : {p | p ∈ L} ⊆ S := fun p hp => (hmemT p).1 (hL p hp)
    by_contra hyL
    exact hS.2.2 _ (LE.le.ssubset_of_not_superset hsub fun h => hyL (h ((hmemT y).1 hyT))) hLt

/-- The filter on any reordering of `C` returns a support within the members of `C`. -/
theorem shrink_perm_isSupport (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    {C C' : List P} (hp : C'.Perm C) (h : excludesB bs prem q X C = true) :
    IsSupport {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C}
      {p | p ∈ shrink (excludesB bs prem q X) [] C'} := by
  have hmem : ∀ p, p ∈ C' ↔ p ∈ C := fun p => hp.mem_iff
  have h' : excludesB bs prem q X C' = true := by rw [excludesB_congr bs prem q X hmem]; exact h
  have e : {p | p ∈ C'} = {p | p ∈ C} := Set.ext hmem
  have := shrink_isSupport bs prem q X h'
  rwa [e] at this

/-- **An essential premise lies in every filter output**, over every order of the catalogue. -/
theorem essential_mem_shrink (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    {C C' : List P} (hp : C'.Perm C) (h : excludesB bs prem q X C = true) {p : P}
    (he : Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C} p) :
    p ∈ shrink (excludesB bs prem q X) [] C' :=
  he.mem_support (shrink_perm_isSupport bs prem q X hp h)

/-- **Essential = in every filter output, over all orders.** -/
theorem essential_iff_mem_all_shrink (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    {C : List P} (h : excludesB bs prem q X C = true) (p : P) :
    Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C} p ↔
      p ∈ C ∧ ∀ C' : List P, C'.Perm C → p ∈ shrink (excludesB bs prem q X) [] C' := by
  have e : ((C.toFinset : Finset P) : Set P) = {p | p ∈ C} := by ext; simp
  have hx : Excludes {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} ↑C.toFinset := by
    rw [e, ← excludesB_iff]; exact h
  have key := essential_iff_forall_support (C.toFinset) hx (p := p)
  rw [e] at key
  rw [key, List.mem_toFinset]
  constructor
  · rintro ⟨hpC, hall⟩
    exact ⟨hpC, fun C' hp => hall _ (shrink_perm_isSupport bs prem q X hp h)⟩
  · rintro ⟨hpC, hall⟩
    refine ⟨hpC, fun S hS => ?_⟩
    obtain ⟨C', hC', hset⟩ := shrink_reaches_support bs prem q X C hS
    rw [← hset]; exact hall C' hC'

/-- **Relevant = in some filter output, over some order.** -/
theorem relevant_iff_mem_some_shrink (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    {C : List P} (h : excludesB bs prem q X C = true) (p : P) :
    Relevant {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C} p ↔
      ∃ C' : List P, C'.Perm C ∧ p ∈ shrink (excludesB bs prem q X) [] C' := by
  constructor
  · rintro ⟨S, hS, hpS⟩
    obtain ⟨C', hC', hset⟩ := shrink_reaches_support bs prem q X C hS
    exact ⟨C', hC', by rw [← hset] at hpS; exact hpS⟩
  · rintro ⟨C', hC', hpC'⟩
    exact ⟨_, shrink_perm_isSupport bs prem q X hC' h, hpC'⟩

end Listed

/-! ## A small example: the two alternative supports are both reached

Situations `0, 1, 2`; premises `0` and `1` both say "not 2"; the answer set excluded is "the situation
is 2".  The catalogue order `[0, 1]` returns `[1]`; the order `[1, 0]` returns `[0]`. -/
namespace Example

def bs : List (Fin 3) := [0, 1, 2]
def prem : Fin 2 → Fin 3 → Bool := fun _ m => decide (m ≠ 2)
def q : Fin 3 → Fin 3 := id

theorem excl : excludesB bs prem q Cascade.Support.Alternatives.q [0, 1] = true := by decide
theorem order01 : shrink (excludesB bs prem q Cascade.Support.Alternatives.q) [] [0, 1] = [1] := by decide
theorem order10 : shrink (excludesB bs prem q Cascade.Support.Alternatives.q) [] [1, 0] = [0] := by decide
/-- Adverse case: the empty catalogue does not exclude, so the filter has nothing to reach. -/
theorem empty_not_excl : excludesB bs prem q Cascade.Support.Alternatives.q [] = false := by decide
/-- With a duplicate, the filter still reaches the support `{0}` (one copy survives). -/
theorem dup : shrink (excludesB bs prem q Cascade.Support.Alternatives.q) [] [1, 0, 0] = [0] := by decide
/-- Neither premise is essential, by the theorem: premise `0` is missing from the output of order `[0, 1]`. -/
theorem none_essential :
    ¬ Essential {m | m ∈ bs} (fun p m => prem p m = true) q {a | Cascade.Support.Alternatives.q a = true} {p | p ∈ ([0, 1] : List (Fin 2))} 0 := by
  rw [essential_iff_mem_all_shrink bs prem q Cascade.Support.Alternatives.q excl]
  rintro ⟨-, h⟩
  have := h [0, 1] (List.Perm.refl _)
  rw [order01] at this
  simp at this

end Example

end RR13.ShrinkComplete
