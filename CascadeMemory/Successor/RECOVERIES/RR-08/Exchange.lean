import Cascade.Assembly

/-! First Draft critic P11 supplied a non-completion sharing a key.
    Here every ambient situation is admitted; the possible obstruction instead
    comes entirely from free variation of the two readouts. -/
namespace FirstDraftRecovery.Exchange
open Cascade.Assembly Cascade.Relational

variable {X Y : Type}

def rectangle (X Y : Type) : PreSurgery (Set.univ : Set (X × Y)) X Y Unit :=
  ⟨Prod.fst,Prod.snd,fun _ => (),fun _ => (),fun _ _ => rfl⟩

theorem rectangle_amalg : Amalg (rectangle X Y) := by
  rw [amalg_iff]
  intro a _ b _ _
  exact ⟨(a.1,b.2),Set.mem_univ _,rfl,rfl⟩

theorem rectangle_right {x : X} :
    RightSat (val (rectangle X Y)) (outRel (rectangle X Y)) ↔ Subsingleton Y := by
  constructor
  · intro h
    exact ⟨fun a b => (h (x,a) (x,b) b rfl ⟨Set.mem_univ _,rfl⟩).2⟩
  · intro h m m' y _ ho
    exact ⟨Set.mem_univ _,h.elim _ _⟩

theorem rectangle_left {y : Y} :
    LeftSat (insRel (rectangle X Y)) (val (rectangle X Y)) ↔ Subsingleton X := by
  constructor
  · intro h
    exact ⟨fun a b => (h b (b,y) (a,y) ⟨Set.mem_univ _,rfl⟩ rfl).2⟩
  · intro h x m m' _ _
    exact ⟨Set.mem_univ _,h.elim _ _⟩

end FirstDraftRecovery.Exchange
