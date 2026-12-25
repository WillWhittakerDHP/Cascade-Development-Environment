import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility

/-!
# One act in one presentation, a word in another

A word that expresses an act may pass through intermediate states.  `Expresses` says when the word stands for the act
for a given question, and `forall_expresses_iff` when it does so for every question that respects the links.

A press of the selector from `one` under wiring `A` is a two-step word on the switches, in either order
(`press_as_word`).  Closing the second switch first passes through a state with three pulses, whose report no other
case has; opening the first switch first passes through a state that reports as the selector's `off`.
`expressesPress_iff` gives the questions for which each word expresses the press, and `permission_expressesPress` the
case of a positive count.
-/

set_option autoImplicit false

namespace Cascade.Agreement.CommonQuestion

section Intermediate

variable {X β : Type*} (R : X → X → Prop) (D E : Set X) (m : X) (q : X → β)

/-- A word whose ends are `E` passes through `m`; the question `q` is asked at the cases `D`.  The word shows `q`
nothing beyond its ends if, wherever a case linked to `m` is asked, `q` answers there as at one of the ends.  If
`m` is hidden there is no such demand, and only the ends have to agree with those of the act. -/
def ShowsOnlyEnds : Prop := ∀ y ∈ D, Relation.EqvGen R m y → ∃ e ∈ E, q e = q y

theorem showsOnlyEnds_iff (hq : ∀ x y, R x y → q x = q y) :
    ShowsOnlyEnds R D E m q ↔ ((∃ y ∈ D, Relation.EqvGen R m y) → ∃ e ∈ E, q e = q m) := by
  have hm {y} (h : Relation.EqvGen R m y) := Language.Identifications.eq_of_eqvGen hq h
  exact ⟨fun h ⟨y, hy, hmy⟩ => hm hmy ▸ h y hy hmy, fun h y hy hmy => hm hmy ▸ h ⟨y, hy, hmy⟩⟩

theorem forall_showsOnlyEnds_iff [Nontrivial β] :
    (∀ q : X → β, (∀ x y, R x y → q x = q y) → ShowsOnlyEnds R D E m q) ↔
      ∀ y ∈ D, Relation.EqvGen R m y → ∃ e ∈ E, Relation.EqvGen R m e := by
  classical
  constructor
  · intro h y hy hmy
    obtain ⟨a, b, hab⟩ := exists_pair_ne β
    obtain ⟨e, he, hq⟩ := h (fun x => if Relation.EqvGen R m x then a else b) (fun x z hxz => by
      have : Relation.EqvGen R m x ↔ Relation.EqvGen R m z :=
        ⟨fun h => h.trans _ _ _ (.rel _ _ hxz), fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hxz))⟩
      simp only [this]) y hy hmy
    refine ⟨e, he, by_contra fun hn => hab ?_⟩
    simpa [hmy, hn] using hq.symm
  · intro h q hq y hy hmy
    obtain ⟨e, he, hme⟩ := h y hy hmy
    exact ⟨e, he, (Language.Identifications.eq_of_eqvGen hq hme).symm.trans
      (Language.Identifications.eq_of_eqvGen hq hmy)⟩

/-- `F` performs an act on the cases of one presentation and a word on those of another; `T x y` says that the act
is performed at `x` where the word is performed at `y`, and `M y` holds the states that the word from `y` passes
through and that can be observed.  The word expresses the act for `q` if their ends agree for `q` and no state in
`M y` shows `q` anything beyond the ends of the word.  With every intermediate hidden, `M y` is empty and only the
first demand remains. -/
def Expresses (T : X → X → Prop) (F : X → X) (M : X → Set X) : Prop :=
  ∀ x y, T x y → q (F x) = q (F y) ∧ ∀ m ∈ M y, ShowsOnlyEnds R D {y, F y} m q

theorem forall_expresses_iff [Nontrivial β] (T : X → X → Prop) (F : X → X) (M : X → Set X) :
    (∀ q : X → β, (∀ x y, R x y → q x = q y) → Expresses R D q T F M) ↔
      ∀ x y, T x y → Relation.EqvGen R (F x) (F y) ∧
        ∀ m ∈ M y, ∀ z ∈ D, Relation.EqvGen R m z → ∃ e ∈ ({y, F y} : Set X), Relation.EqvGen R m e := by
  constructor
  · refine fun h x y hxy => ⟨?_, fun m hm =>
      (forall_showsOnlyEnds_iff (β := β) R D _ m).1 fun q hq => (h q hq x y hxy).2 m hm⟩
    -- with the one case `F y` asked and `F x` as the only end, agreement of the ends is `ShowsOnlyEnds`
    obtain ⟨e, rfl, he⟩ := (forall_showsOnlyEnds_iff (β := β) R {F y} {F x} (F y)).1
      (fun q hq z hz _ => ⟨F x, rfl, hz ▸ (h q hq x y hxy).1⟩) (F y) rfl (.refl _)
    exact .symm _ _ he
  · exact fun h q hq x y hxy => ⟨Language.Identifications.eq_of_eqvGen hq (h x y hxy).1, fun m hm =>
      (forall_showsOnlyEnds_iff R D _ m).2 ((h x y hxy).2 m hm) q hq⟩

end Intermediate

/-! ## The press from `one` to `two` under wiring `A` -/

/-- Open (`false`) or close (`true`) the first switch. -/
def setX (b : Bool) (p : Bool × Bool) : Bool × Bool := (b, p.2)

/-- Open or close the second switch. -/
def setY (b : Bool) (p : Bool × Bool) : Bool × Bool := (p.1, b)

/-- The switches, the wired selector and the device side by side.  The device is known only by its output, which is
`0`, `1` or `2`. -/
abbrev Case := (Bool × Bool) ⊕ (Wiring × Pos) ⊕ Fin 3

/-- The pulse count reported in each presentation. -/
def report : Case → ℕ := Sum.elim pulses (Sum.elim (fun c => count c.1 c.2) Fin.val)

theorem press_as_word :
    let p := switches .A .one
    setX false (setY true p) = switches .A (press .one) ∧
    setY true (setX false p) = switches .A (press .one) ∧
    (∀ c, report c = report (.inl (setY true p)) → c = .inl (setY true p)) ∧
    ∀ w, report (.inr (.inl (w, .off))) = report (.inl (setX false p)) := by
  refine ⟨rfl, rfl, ?_, fun w => by cases w <;> rfl⟩
  rintro (⟨x, y⟩ | ⟨w, s⟩ | i)
  · cases x <;> cases y <;> decide
  · cases w <;> cases s <;> decide
  · revert i; decide

/-- The word that performs `g` and then `h` on the switches expresses, for `q`, the press from `one` under wiring
`A`, with the state after `g` observable, the questions asked at `D`, and equal reports as the links. -/
def ExpressesPress {β : Type*} (D : Set Case) (q : Case → β) (g h : Bool × Bool → Bool × Bool) : Prop :=
  Expresses (fun c d => report c = report d) D q
    (fun c d => c = .inr (.inl (.A, .one)) ∧ d = .inl (switches .A .one))
    (Sum.map (h ∘ g) (Sum.map (Prod.map id press) id))
    (Sum.elim (fun p => {.inl (g p)}) fun _ => ∅)

theorem expressesPress_iff {β : Type*} (D : Set Case) (q : Case → β)
    (hq : ∀ c d, report c = report d → q c = q d) :
    (ExpressesPress D q (setX false) (setY true) ↔ ((∃ c ∈ D, report c = 0) →
      q (.inl (true, false)) = q (.inl (false, false)) ∨ q (.inl (false, true)) = q (.inl (false, false)))) ∧
    (ExpressesPress D q (setY true) (setX false) ↔ (.inl (true, true) ∈ D →
      q (.inl (true, false)) = q (.inl (true, true)) ∨ q (.inl (false, true)) = q (.inl (true, true)))) := by
  have hR (c d : Case) : Relation.EqvGen (fun c d => report c = report d) c d ↔ report c = report d :=
    (Equivalence.comap (r := (· = ·)) eq_equivalence report).eqvGen_iff
  have h2 : q (.inr (.inl (.A, .two))) = q (.inl (false, true)) := hq _ _ rfl
  have h3 : (∃ c ∈ D, 3 = report c) ↔ .inl (true, true) ∈ D :=
    ⟨fun ⟨c, hc, h⟩ => press_as_word.2.2.1 c h.symm ▸ hc, fun h => ⟨_, h, rfl⟩⟩
  constructor
  · simp [ExpressesPress, Expresses, showsOnlyEnds_iff _ _ _ _ _ hq, hR, switches, setX, setY, press, h2,
      show report (.inl (false, false)) = 0 from rfl, eq_comm (a := 0),
      -Sum.exists]
  · simp [ExpressesPress, Expresses, showsOnlyEnds_iff _ _ _ _ _ hq, hR, switches, setX, setY, press, h2,
      show report (.inl (true, true)) = 3 from rfl, h3, -Sum.exists, -forall_exists_index]

theorem permission_expressesPress (D : Set Case) :
    (ExpressesPress D (fun c => 0 < report c) (setX false) (setY true) ↔ ∀ c ∈ D, 0 < report c) ∧
      ExpressesPress D (fun c => 0 < report c) (setY true) (setX false) := by
  have h := expressesPress_iff D (fun c => 0 < report c) fun c d h => by simp only [h]
  refine ⟨h.1.trans ?_, h.2.2 fun _ => .inl ?_⟩ <;>
    simp [report, pulses, Nat.pos_iff_ne_zero, -Sum.forall, -Sum.exists]

end Cascade.Agreement.CommonQuestion
