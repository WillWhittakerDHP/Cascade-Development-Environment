import CascadeMemory.Dynamics.Courses.BlockLaws
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Limits of the two criteria for laws given by blocks

* `Copies`: a coherent law of which no constraint is frozen, though it is frozen when given by one block.  Over its
  blocks no condition on the constraints one by one is equivalent to coherence (`Copies.no_blockwise_criterion`), and
  there is no weakest one that ensures it (`Copies.no_weakest_criterion`).  So `frozen_of_criterion` needs that the
  constraints with fixed values are admitted.
* `Exclusive`: a frozen constraint that changes with the present state although one of its coordinates is unaffected.
* `Outside`: frozen constraints, one of which reads the next state outside its block, and a law that is not coherent.
* `Path`: three blocks in a row, whose neighbours agree on the coordinate they share.  The middle block ties its two
  shared coordinates to each other, and the law is not coherent: `coherent_of_separators` needs
  `SeparatorsIndependent`.
* `Forced`: two blocks that do not agree on the shared coordinate, and a law that is not coherent.
* `Triangle`: six blocks on three coordinates, each block given twice.  Any two constraints agree on what they share and
  separators are independent, but there is no common solution: `exists_forall_of_separators` needs that no three blocks
  meet.
* `Cover`: two frozen block laws on the same blocks whose composite is no block law on them.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses.BlockLaws.Examples
open AffectedRegion

namespace Copies

/-- The one coordinate keeps its value. -/
def copy (c d : Unit → Bool) : Prop := d () = c ()

/-- The one coordinate becomes `false`. -/
def reset (_ d : Unit → Bool) : Prop := d () = false

/-- Two blocks, both the whole carrier. -/
abbrev B (_ : Bool) : Set Unit := Set.univ

theorem readsOnly (K : (Unit → Bool) → (Unit → Bool) → Prop) : ReadsOnly Set.univ K :=
  fun _ _ _ h hd => Set.eqOn_univ _ _ |>.1 h ▸ hd

theorem coherent : Coherent (fun _ _ => True) fun c d => ∀ _ : Bool, copy c d :=
  fun _ c' _ hd => ⟨c', fun _ => rfl, fun _ hy => (hy () trivial).symm.trans (hd true).symm⟩

theorem frozen_reset (i : Bool) : Frozen (fun _ _ => True) B i reset := frozen_of_fixed B i fun _ _ => rfl

theorem not_frozen (i : Bool) : ¬ Frozen (fun _ _ => True) B i copy := by
  have hs : B i ⊆ shared B := fun y _ =>
    show Set.Nontrivial {i | y ∈ B i} from ⟨true, trivial, false, trivial, by decide⟩
  rw [frozen_iff_of_subset_shared (B := B) (readsOnly _) hs]
  intro h
  exact Bool.noConfusion ((congrFun (h (fun _ => true) fun _ => false) fun _ => true).mp rfl)

theorem frozen_alone : Frozen (fun _ _ => True) (fun _ : Unit => (Set.univ : Set Unit)) () copy := by
  have h : Coherent (fun _ _ => True) copy := fun _ c' _ hd =>
    ⟨c', rfl, fun _ hy => (hy () trivial).symm.trans (Eq.symm hd)⟩
  exact (frozen_iff_coherent (B := fun _ : Unit => Set.univ) (readsOnly _)
    (by rw [shared_eq_empty]; exact Set.disjoint_empty _)).2 h

theorem not_coherent_mixed : ¬ Coherent (fun _ _ => True) fun c d => ∀ i : Bool, (if i then copy else reset) c d := by
  intro h
  obtain ⟨d, hd, -⟩ := h (fun _ => false) (fun _ => true) (fun _ => false) (by rintro (_ | _) <;> rfl)
  exact Bool.noConfusion ((hd true).symm.trans (hd false))

theorem no_blockwise_criterion : ¬ ∃ Φ : Bool → ((Unit → Bool) → (Unit → Bool) → Prop) → Prop,
    ∀ C : Bool → (Unit → Bool) → (Unit → Bool) → Prop, (∀ i, ReadsOnly (B i) (C i)) →
      (Coherent (fun _ _ => True) (fun c d => ∀ i, C i c d) ↔ ∀ i, Φ i (C i)) := by
  rintro ⟨Φ, h⟩
  have h1 := (h (fun _ => copy) fun _ => readsOnly _).1 coherent
  have h2 := (h (fun _ => reset) fun _ => readsOnly _).1 (coherent_of_frozen (fun _ => readsOnly _) frozen_reset)
  exact not_coherent_mixed ((h (fun i => if i then copy else reset) fun _ => readsOnly _).2
    (Bool.rec (h2 false) (h1 true)))

/-- `Φ` is sufficient: a law all of whose constraints it admits is coherent. -/
def Ensures (Φ : Bool → ((Unit → Bool) → (Unit → Bool) → Prop) → Prop) : Prop :=
  ∀ C : Bool → (Unit → Bool) → (Unit → Bool) → Prop, (∀ i, ReadsOnly (B i) (C i)) → (∀ i, Φ i (C i)) →
    Coherent (fun _ _ => True) fun c d => ∀ i, C i c d

theorem no_weakest_criterion : ¬ ∃ Φ, Ensures Φ ∧ ∀ Ψ, Ensures Ψ → ∀ i K, Ψ i K → Φ i K := by
  rintro ⟨Φ, h, hΦ⟩
  refine not_coherent_mixed (h (fun i => if i then copy else reset) (fun _ => readsOnly _) ?_)
  rintro (_ | _)
  · exact hΦ (Frozen (fun _ _ => True) B) (fun C hC => coherent_of_frozen hC) _ _ (frozen_reset _)
  · refine hΦ (fun _ K => K = copy) (fun C _ hC => ?_) _ _ rfl
    simpa only [hC] using coherent

end Copies

namespace Exclusive

/-- The coordinate `false` reads itself, the coordinate `true` nothing. -/
def D (x y : Bool) : Prop := x = false ∧ y = false

/-- One of the old value at `false`, the new value there and the new value at `true` is the sum of the others. -/
def K (c d : Bool → Bool) : Prop := d false = xor (c false) (d true)

theorem frozen : Frozen D (fun _ : Unit => Set.univ) () K := by
  refine (frozen_iff_coherent (fun _ _ _ h hd => Set.eqOn_univ _ _ |>.1 h ▸ hd)
    (by rw [shared_eq_empty]; exact Set.disjoint_empty _)).2 fun c c' d hd => ?_
  refine ⟨fun b => cond b (d true) (xor (c' false) (d true)), rfl, ?_⟩
  rintro (_ | _) hy
  · exact (congrArg (xor · (d true)) (hy false ⟨rfl, rfl⟩)).symm.trans (Eq.symm hd)
  · rfl

theorem changes : ∃ c c' : Bool → Bool, true ∈ Unaffected D c c' ∧ K c ≠ K c' := by
  refine ⟨fun _ => false, fun _ => true, fun _ h => Bool.noConfusion h.2, fun h => ?_⟩
  exact Bool.noConfusion ((congrFun h fun _ => false).mp rfl)

end Exclusive

namespace Outside

/-- The coordinate `true` reads itself, the coordinate `false` nothing. -/
def D (x y : Bool) : Prop := x = true ∧ y = true

/-- The constraint of the block `{true}` keeps the value there; that of `{false}` makes the two values equal. -/
def C (i : Bool) (c d : Bool → Bool) : Prop := if i then d true = c true else d false = d true

theorem frozen (i : Bool) : Frozen D (fun i : Bool => {i}) i (C i) := by
  have hs : shared (fun i : Bool => ({i} : Set Bool)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun y ⟨i, hi, j, hj, h⟩ => h (Eq.trans (Eq.symm hi) hj)
  intro c c' d hd
  cases i
  · exact ⟨d, hd, fun _ _ => rfl⟩
  · refine ⟨c', rfl, ?_⟩
    rintro _ ⟨rfl, h | h⟩
    · simp [hs] at h
    · exact (h true ⟨rfl, rfl⟩).symm.trans (Eq.symm hd)

theorem not_coherent : ¬ Coherent D fun c d => ∀ i, C i c d := by
  intro h
  obtain ⟨d, hd, hs⟩ := h (fun _ => false) (fun _ => true) (fun _ => false) (by rintro (_ | _) <;> rfl)
  have h0 := hs false fun _ h => Bool.noConfusion h.2
  exact Bool.noConfusion (h0.symm.trans ((hd false).trans (hd true)))

end Outside

namespace Path

def B : Fin 3 → Set (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

/-- The coordinates `1` and `2` read `1`; the others read nothing. -/
def D (x y : Fin 4) : Prop := x = 1 ∧ (y = 1 ∨ y = 2)

/-- The end blocks have equal values.  The values of the middle block are different if the old value at `1` is `true`,
and otherwise equal. -/
def C : Fin 3 → (Fin 4 → Bool) → (Fin 4 → Bool) → Prop :=
  ![fun _ d => d 0 = d 1, fun c d => d 2 = xor (c 1) (d 1), fun _ d => d 2 = d 3]

theorem readsOnly (i : Fin 3) : ReadsOnly (B i) (C i) := by
  intro c d e h hd
  fin_cases i <;> simp_all [B, C, Set.EqOn]

theorem unchanged (i : Fin 3) (c c' : Fin 4 → Bool) (h : (B i ∩ Unaffected D c c').Nonempty) : C i c = C i c' := by
  obtain ⟨y, hy, hu⟩ := h
  fin_cases i
  · rfl
  · have := hu 1 ⟨rfl, by simpa [B] using hy⟩
    simp [C, this]
  · rfl

theorem no_three (y : Fin 4) (i j k : Fin 3) (hi : y ∈ B i) (hj : y ∈ B j) (hk : y ∈ B k) :
    i = j ∨ i = k ∨ j = k := by
  revert hi hj hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases y <;> simp [B]

theorem agree (c : Fin 4 → Bool) (i j : Fin 3) (d : Fin 4 → Bool) (hd : C i c d) :
    ∃ e, C j c e ∧ Set.EqOn e d (B i ∩ B j) := by
  fin_cases j
  · refine ⟨![d 1, d 1, d 2, d 3], rfl, ?_⟩
    fin_cases i <;> rintro y ⟨h1, h2⟩ <;> fin_cases y <;> simp_all [B, C]
  · fin_cases i
    · refine ⟨![d 0, d 1, xor (c 1) (d 1), d 3], rfl, ?_⟩
      rintro y ⟨h1, h2⟩; fin_cases y <;> simp_all [B, C]
    · exact ⟨d, hd, fun _ _ => rfl⟩
    · refine ⟨![d 0, xor (c 1) (d 2), d 2, d 3], by simp [C], ?_⟩
      rintro y ⟨h1, h2⟩; fin_cases y <;> simp_all [B, C]
  · refine ⟨![d 0, d 1, d 2, d 2], rfl, ?_⟩
    fin_cases i <;> rintro y ⟨h1, h2⟩ <;> fin_cases y <;> simp_all [B, C]

theorem leftTotal (i : Fin 3) : Relator.LeftTotal (C i) := by
  intro c
  fin_cases i
  · exact ⟨fun _ => true, rfl⟩
  · exact ⟨![false, false, c 1, false], by simp [C]⟩
  · exact ⟨fun _ => true, rfl⟩

theorem not_coherent : ¬ Coherent D fun c d => ∀ i, C i c d := by
  intro h
  obtain ⟨d, hd, hs⟩ := h (fun _ => false) (fun _ => true) (fun _ => false) (by intro i; fin_cases i <;> rfl)
  have h0 := hs 0 fun _ h => by simp [D] at h
  have h3 := hs 3 fun _ h => by simp [D] at h
  have e0 : d 0 = d 1 := hd 0
  have e1 : d 2 = xor true (d 1) := hd 1
  have e2 : d 2 = d 3 := hd 2
  rw [e2, h3, ← e0, h0] at e1
  exact Bool.noConfusion e1

end Path

namespace Forced

def B : Bool → Set (Fin 3) := fun i => if i then {1, 2} else {0, 1}

/-- The coordinates `1` and `2` read `1`; the coordinate `0` reads nothing. -/
def D (x y : Fin 3) : Prop := x = 1 ∧ (y = 1 ∨ y = 2)

/-- One block has equal values; the other has the value `true` at `1` if that was so before. -/
def C (i : Bool) (c d : Fin 3 → Bool) : Prop := if i then c 1 = true → d 1 = true else d 0 = d 1

theorem readsOnly (i : Bool) : ReadsOnly (B i) (C i) := by
  intro c d e h hd
  cases i <;> simp_all [B, C, Set.EqOn]

theorem unchanged (i : Bool) (c c' : Fin 3 → Bool) (h : (B i ∩ Unaffected D c c').Nonempty) : C i c = C i c' := by
  obtain ⟨y, hy, hu⟩ := h
  cases i
  · rfl
  · have h1 : c 1 = c' 1 := hu 1 ⟨rfl, by simpa [B] using hy⟩
    funext d
    simp only [C, h1]

theorem separatorsIndependent (c : Fin 3 → Bool) : SeparatorsIndependent B (C · c) := by
  intro i σ h
  obtain ⟨e, he, hs⟩ := h (!i) (by simp)
  refine ⟨e, he, fun y hy => hs ⟨hy.1, ?_⟩⟩
  obtain ⟨j, hj, hji⟩ := Set.Nontrivial.exists_ne hy.2 i
  exact Bool.eq_not_of_ne hji ▸ hj

theorem leftTotal (i : Bool) : Relator.LeftTotal (C i) :=
  fun _ => ⟨fun _ => true, by cases i <;> simp [C]⟩

theorem not_coherent : ¬ Coherent D fun c d => ∀ i, C i c d := by
  intro h
  obtain ⟨d, hd, hs⟩ := h (fun _ => false) (fun _ => true) (fun _ => false) (by rintro (_ | _) <;> simp [C])
  have h0 := hs 0 fun _ h => by simp [D] at h
  have e0 : d 0 = d 1 := hd false
  have e1 : d 1 = true := by simpa [C] using hd true
  rw [← e0, h0] at e1
  exact Bool.noConfusion e1

end Forced

namespace Triangle

/-- The block of `(k, b)` consists of the two coordinates other than `k`. -/
def B (i : Fin 3 × Bool) : Set (Fin 3) := {i.1}ᶜ

/-- The two values in the block are different. -/
def K (i : Fin 3 × Bool) (d : Fin 3 → Bool) : Prop := d (i.1 + 1) ≠ d (i.1 + 2)

theorem reads (i : Fin 3 × Bool) (d e : Fin 3 → Bool) (h : Set.EqOn d e (B i)) (hd : K i d) : K i e := by
  have h1 : d (i.1 + 1) = e (i.1 + 1) := h (by simp [B])
  have h2 : d (i.1 + 2) = e (i.1 + 2) := h (by simp [B])
  rwa [K, ← h1, ← h2]

theorem agree (i j : Fin 3 × Bool) (d : Fin 3 → Bool) (hd : K i d) : ∃ e, K j e ∧ Set.EqOn e d (B i ∩ B j) := by
  obtain ⟨i, b⟩ := i
  obtain ⟨j, b'⟩ := j
  have key : ∀ (i j : Fin 3) (d : Fin 3 → Bool), d (i + 1) ≠ d (i + 2) →
      ∃ e : Fin 3 → Bool, e (j + 1) ≠ e (j + 2) ∧ ∀ y, y ≠ i ∧ y ≠ j → e y = d y := by decide
  obtain ⟨e, he, hs⟩ := key i j d hd
  exact ⟨e, he, fun y hy => hs y hy⟩

theorem separatorsIndependent : SeparatorsIndependent B K := by
  intro i σ h
  obtain ⟨e, he, hs⟩ := h (i.1, !i.2) fun h => by simpa using congrArg Prod.snd h
  exact ⟨e, he, fun y hy => hs ⟨hy.1, hy.1⟩⟩

theorem nonempty (i : Fin 3 × Bool) : ∃ d, K i d :=
  ⟨fun y => decide (y = i.1 + 1), by simp [K]⟩

theorem not_exists : ¬ ∃ d, ∀ i, K i d := by
  have : ¬ ∃ d : Fin 3 → Bool, ∀ i : Fin 3, d (i + 1) ≠ d (i + 2) := by decide
  exact fun ⟨d, hd⟩ => this ⟨d, fun i => hd (i, true)⟩

end Triangle

namespace Cover

/-- Two blocks that share the coordinate `none`. -/
def B (i : Bool) : Set (Option Bool) := {none, some i}

/-- First the coordinates that are not shared keep their values, and then they copy the shared one. -/
def C₁ (i : Bool) (c d : Option Bool → Bool) : Prop := d (some i) = c (some i)

def C₂ (i : Bool) (c d : Option Bool → Bool) : Prop := d (some i) = c none

theorem some_notMem_shared (i : Bool) : some i ∉ shared B := by
  rintro ⟨j, hj, k, hk, h⟩
  simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq, false_or] at hj hk
  exact h (hj.symm.trans hk)

theorem frozen₁ (i : Bool) : Frozen Eq B i (C₁ i) := by
  intro c c' d hd
  refine ⟨Function.update d (some i) (c' (some i)), by simp [C₁], ?_⟩
  rintro y ⟨rfl | rfl, h⟩
  · simp
  · have := (h.resolve_left (some_notMem_shared i)) _ rfl
    simpa [← this] using hd.symm

theorem frozen₂ (i : Bool) : Frozen (fun x _ => x = none) B i (C₂ i) := by
  intro c c' d hd
  refine ⟨Function.update d (some i) (c' none), by simp [C₂], ?_⟩
  rintro y ⟨rfl | rfl, h⟩
  · simp
  · have := (h.resolve_left (some_notMem_shared i)) _ rfl
    simpa [← this] using hd.symm

theorem comp_eq : Relation.Comp (fun c d => ∀ i, C₁ i c d) (fun c d => ∀ i, C₂ i c d) =
    fun _ e => e (some true) = e (some false) := by
  funext c e
  refine propext ⟨fun ⟨d, _, h⟩ => (h true).trans (h false).symm, fun h => ?_⟩
  refine ⟨fun y => y.elim (e (some false)) (c ∘ some), fun _ => rfl, ?_⟩
  rintro (_ | _)
  exacts [rfl, h]

theorem comp_not_blocks : ¬ ∃ C : Bool → (Option Bool → Bool) → (Option Bool → Bool) → Prop,
    (∀ i, ReadsOnly (B i) (C i)) ∧
      Relation.Comp (fun c d => ∀ i, C₁ i c d) (fun c d => ∀ i, C₂ i c d) = fun c d => ∀ i, C i c d := by
  rintro ⟨C, hC, h⟩
  rw [comp_eq] at h
  have key (c e : Option Bool → Bool) : e (some true) = e (some false) ↔ ∀ i, C i c e :=
    iff_of_eq (congrFun (congrFun h c) e)
  let c : Option Bool → Bool := fun _ => false
  let e : Option Bool → Bool := fun y => y.elim false id
  have h0 := (key c fun _ => false).1 rfl
  have h1 := (key c fun y => y.isSome).1 rfl
  refine Bool.noConfusion ((key c e).2 ?_)
  rintro (_ | _)
  · refine hC _ _ _ _ ?_ (h0 false)
    rintro _ (rfl | rfl) <;> rfl
  · refine hC _ _ _ _ ?_ (h1 true)
    rintro _ (rfl | rfl) <;> rfl

end Cover

end Cascade.Dynamics.Courses.BlockLaws.Examples
