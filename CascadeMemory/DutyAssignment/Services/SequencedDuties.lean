import CascadeMemory.DutyAssignment.Services.Control
import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# Duties followed in an order of action

Give each part its decision window: its outputs and what it has read before acting.  When every setting is admitted, a
duty that reads only this window and is dischargeable can be followed, by a rule that sets the outputs from what has
been read (`exists_strategy`).  For a restricted family of settings there need not be such a rule
(`dischargeable_not_followable`).  If finitely many parts act in an order, so that none reads an output set later,
following all the duties completes every admitted setting of the coordinates no part controls
(`exists_compliant_of_order`).

An adequate and dischargeable division exists iff some admitted histories cover what is owed and satisfy the condition
of `controlled_division`, where `f j` is the response of the part `j` (`exists_adequate_dischargeable_iff`).  An
adequate division need not be dischargeable, even when every history is admitted and every setting of the uncontrolled
coordinates is owed (`adequate_not_followable`).  The example has one part that sets `x true` and reads nothing else,
a second that reads both coordinates and sets none, and the service `x true = x false`.  No sound division is
dischargeable there; without the second part none is adequate; and a single part that sets `x true` and reads
`x false` has an adequate and dischargeable one.

The fallback division of two pumps can be followed when A acts first and B reads A's delivery, and it is not local to
the windows `full`, which leave out the partner's delivery (`fallback_followable`), nor to any others from which B
cannot read A's delivery (`mem_of_windowLocal_fallback`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull Selection

section General

variable {ι J : Type} {X : ι → Type} {u c : J → Set ι} {D : J → Set (∀ i, X i)}

theorem exists_strategy (hD : WindowLocal u D) (hc : Dischargeable c Set.univ D) :
    ∃ f : J → (∀ i, X i) → ∀ i, X i, ∀ j, (∀ x, f j x ∈ D j ∧ AgreeOn (c j)ᶜ (f j x) x) ∧
      ∀ x x', AgreeOn (u j \ c j) x x' → AgreeOn (c j) (f j x) (f j x') := by
  classical
  choose! g hg hgc using hc
  let r (j : J) : Setoid (∀ i, X i) :=
    ⟨AgreeOn (u j \ c j), fun _ _ _ => rfl, fun h i hi => (h i hi).symm, fun h h' i hi => (h i hi).trans (h' i hi)⟩
  let rep (j : J) (x : ∀ i, X i) : ∀ i, X i := (Quotient.mk (r j) x).out
  have hrep : ∀ j x, AgreeOn (u j \ c j) (rep j x) x := fun j x => Quotient.exact (s := r j) (Quotient.out_eq _)
  refine ⟨fun j x => (c j).piecewise (g j (rep j x)) x, fun j =>
    ⟨fun x => ⟨(hD j _ _ fun i hi => ?_).1 (hg j (rep j x) trivial).2,
      fun i hi => Set.piecewise_eq_of_notMem _ _ _ hi⟩, fun x x' h i hi => ?_⟩⟩
  · by_cases h : i ∈ c j
    · simp [h]
    · simpa [h] using (hgc j (rep j x) trivial i h).trans (hrep j x i ⟨hi, h⟩)
  · have : rep j x = rep j x' := congrArg Quotient.out (Quotient.sound (s := r j) h)
    simp [hi, this]

theorem exists_compliant_of_order [LinearOrder J] [Finite J] (hu : ∀ j k, j < k → Disjoint (u j) (c k))
    {Γ : Set (∀ i, X i)} (hD : WindowLocal u D) (hc : Dischargeable c Γ D) {x : ∀ i, X i} (hx : x ∈ Γ) :
    ∃ y ∈ Γ ∩ ⋂ j, D j, AgreeOn (⋃ j, c j)ᶜ y x := by
  have := Fintype.ofFinite J
  suffices ∀ s : Finset J, ∃ y ∈ Γ, (∀ j ∈ s, y ∈ D j) ∧ AgreeOn (⋃ j, c j)ᶜ y x by
    obtain ⟨y, hy, h, hyx⟩ := this Finset.univ
    exact ⟨y, ⟨hy, Set.mem_iInter.2 fun j => h j (Finset.mem_univ j)⟩, hyx⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact ⟨x, hx, by simp, fun _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨y, hy, h, hyx⟩ := ih
    obtain ⟨z, ⟨hz, hza⟩, hzy⟩ := hc a y hy
    refine ⟨z, hz, fun j hj => ?_, fun i hi => (hzy i fun h' => hi (Set.mem_iUnion.2 ⟨a, h'⟩)).trans (hyx i hi)⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact hza
    · exact (hD j z y fun i hi => hzy i (Set.disjoint_left.1 (hu j a (ha j hj)) hi)).2 (h j hj)

theorem exists_adequate_dischargeable_iff {Cir : Type} (Γ W : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir)
    (Owed : Set Cir) :
    (∃ D, Adequate u Γ W circ Owed D ∧ Dischargeable c Γ D) ↔
      ∃ G ⊆ Γ, (∀ o ∈ Owed, ∃ g ∈ G, circ g = o) ∧
        ∃ f : J → (∀ i, X i) → ∀ i, X i, (∀ j, ∀ x ∈ Γ, f j x ∈ Γ ∧ AgreeOn (c j)ᶜ (f j x) x) ∧
          Γ ∩ ⋂ j, canon u (G ∪ f j '' Γ) j ⊆ W := by
  simp only [← controlled_division u c]
  constructor
  · rintro ⟨D, ⟨hD, hS, hC⟩, hc⟩
    exact ⟨Γ ∩ ⋂ j, D j, Set.inter_subset_left, hC, D, hD, hc, Set.inter_subset_right, hS⟩
  · rintro ⟨G, hG, hC, D, hD, hc, hGD, hS⟩
    exact ⟨D, ⟨hD, hS, fun o ho => (hC o ho).imp fun g hg => ⟨⟨hG hg.1, hGD hg.1⟩, hg.2⟩⟩, hc⟩

end General

theorem dischargeable_not_followable :
    let Γ : Set (Bool → Bool) := {x | x true = x false}
    let u : Unit → Set Bool := fun _ => {true}
    let D : Unit → Set (Bool → Bool) := fun _ => Set.univ
    WindowLocal u D ∧ Dischargeable u Γ D ∧
      ¬ ∃ f : Unit → (Bool → Bool) → Bool → Bool, ∀ j,
        (∀ x ∈ Γ, f j x ∈ Γ ∩ D j ∧ AgreeOn (u j)ᶜ (f j x) x) ∧
          ∀ x x', AgreeOn (u j \ u j) x x' → AgreeOn (u j) (f j x) (f j x') := by
  intro Γ u D
  refine ⟨fun _ _ _ _ => Iff.rfl, fun _ x hx => ⟨x, ⟨hx, trivial⟩, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨h, hl⟩ := hf ()
  have key : ∀ b : Bool, f () (fun _ => b) true = b := fun b =>
    ((h (fun _ => b) rfl).1.1 : f () (fun _ => b) true = f () (fun _ => b) false).trans
      ((h (fun _ => b) rfl).2 false (by simp [u]))
  have := hl (fun _ => true) (fun _ => false) (by simp [AgreeOn]) true rfl
  rw [key, key] at this
  cases this

theorem adequate_not_followable :
    let W : Set (Bool → Bool) := {x | x true = x false}
    let u : Bool → Set Bool := fun j => if j then Set.univ else {true}
    let c : Bool → Set Bool := fun j => if j then ∅ else {true}
    (∃ D, Adequate u Set.univ W (· false) Set.univ D) ∧
      (¬ ∃ D, WindowLocal u D ∧ Dischargeable c Set.univ D ∧ Sound Set.univ W D) ∧
      (¬ ∃ D, Adequate (fun _ : Unit => {true}) Set.univ W (· false) Set.univ D) ∧
      Adequate (fun _ : Unit => Set.univ) Set.univ W (· false) Set.univ (fun _ => W) ∧
      Dischargeable (fun _ : Unit => {true}) Set.univ (fun _ => W) := by
  intro W u c
  have hW : ∀ b : Bool, (fun _ => b) ∈ W := fun _ => rfl
  have hid : id ∉ W := by simp [W]
  refine ⟨⟨fun j => if j then W else Set.univ, ?_, fun x hx => ?_, fun b _ => ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (_ | _) x y h
    · simp
    · simp [funext fun i => h i trivial]
  · simpa using Set.mem_iInter.1 hx.2 true
  · exact ⟨fun _ => b, ⟨trivial, Set.mem_iInter.2 (by simp [hW])⟩, rfl⟩
  · rintro ⟨D, hD, hc, hS⟩
    have key : ∀ b, ∃ y ∈ ⋂ j, D j, y false = b := fun b => by
      obtain ⟨y, hy, h⟩ := exists_compliant_of_order (c := c) (by simp [u, c]) hD hc (Set.mem_univ fun _ => b)
      exact ⟨y, hy.2, h false (by simp [c])⟩
    obtain ⟨y, hy, hyf⟩ := key true
    obtain ⟨z, ⟨-, hz⟩, h⟩ := hc true (Function.update y false false) trivial
    obtain rfl : z = Function.update y false false := funext fun i => h i (by simp [c])
    have h1 : y true = true := (hS ⟨trivial, hy⟩ : y true = y false).trans hyf
    have : Function.update y false false ∈ W := hS ⟨trivial, Set.mem_iInter.2 fun
      | true => hz
      | false => (hD false y _ (by simp [u, AgreeOn])).1 (Set.mem_iInter.1 hy false)⟩
    simp [W, h1] at this
  · rintro ⟨D, hD, hS, hC⟩
    obtain ⟨y, hy, hyf⟩ := hC true trivial
    exact hid (hS ⟨trivial, mem_iInter_of_agree _ hD fun _ =>
      ⟨y, hy.2, by simpa [AgreeOn, hyf] using (hS hy : y true = y false).symm⟩⟩)
  · exact fun _ x y h => by rw [funext fun i => h i trivial]
  · exact fun x hx => Set.mem_iInter.1 hx.2 ()
  · exact fun b _ => ⟨fun _ => b, ⟨trivial, Set.mem_iInter.2 fun _ => hW b⟩, rfl⟩
  · exact fun _ x _ => ⟨fun _ => x false, ⟨trivial, rfl⟩, by simp [AgreeOn]⟩

end Cascade.DutyAssignment.Services.Division

namespace Cascade.DutyAssignment.Services.Selection.Examples.Pumps

open Division (WindowLocal)
open Form.Splits.LocalHull TwoPumps

/-- Each pump sets its own delivery. -/
def sets : Pump → Set Coord
  | .A => {.dA}
  | .B => {.dB}

theorem fallback_followable :
    (∃ f : Pump → Hist → Hist, ∀ j, (∀ x ∈ Γ, f j x ∈ Γ ∩ fallback j ∧ AgreeOn (sets j)ᶜ (f j x) x) ∧
      ∀ x x', AgreeOn (seq j \ sets j) x x' → AgreeOn (sets j) (f j x) (f j x')) ∧
      Disjoint (seq .A) (sets .B) ∧ ¬ WindowLocal full fallback := by
  refine ⟨⟨fun
    | .A => fun x => mk (x .rA) (x .rB) (x .rA) (x .dB)
    | .B => fun x => mk (x .rA) (x .rB) (x .dA) (x .rB && !x .dA), ?_⟩, by simp [seq, sets], fun h => ?_⟩
  · rintro (_ | _)
    · refine ⟨fun x hx => ⟨⟨⟨hx.1, id, hx.2.2⟩, by simp +contextual [fallback]⟩, ?_⟩, fun x x' h => ?_⟩
      · rintro (_ | _ | _ | _) <;> simp [sets]
      · have := h .rA (by simp [seq, sets])
        rintro (_ | _ | _ | _) <;> simp [sets, this]
    · refine ⟨fun x hx => ⟨⟨⟨hx.1, hx.2.1, by simp +contextual⟩, by simp [fallback]⟩, ?_⟩, fun x x' h => ?_⟩
      · rintro (_ | _ | _ | _) <;> simp [sets]
      · have hr := h .rB (by simp [seq, sets])
        have hd := h .dA (by simp [seq, sets])
        rintro (_ | _ | _ | _) <;> simp [sets, hr, hd]
  · simpa [fallback] using h .B (mk true true true false) (mk true true false false) (by agree_tac)

theorem mem_of_windowLocal_fallback {u : Pump → Set TwoPumps.Coord} (h : WindowLocal u fallback) : .dA ∈ u .B := by
  by_contra hn
  have := h .B (mk true true true false) (mk true true false false) fun i hi => by
    cases i <;> first | rfl | exact (hn hi).elim
  simp [fallback] at this

end Cascade.DutyAssignment.Services.Selection.Examples.Pumps
