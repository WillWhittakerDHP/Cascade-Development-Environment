import Cascade.Sufficiency
import Cascade.Observation

namespace B1B91.Gate
open Cascade.Observation Cascade.Sufficiency
variable {M V : Type}

theorem resolves_gate_iff {D : Set M} {α : M → V} {e : M → Prop} :
    Resolves D α (fun m => {v | v = α m ∧ e m}) ↔ Recognizes D α e := by
  constructor
  · intro h m hm m' hm' hα
    have hs : {v | v = α m ∧ e m} = {v | v = α m' ∧ e m'} := h m hm m' hm' hα
    constructor
    · intro he
      have : α m' ∈ {v | v = α m ∧ e m} := ⟨hα.symm, he⟩
      rw [hs] at this; exact this.2
    · intro he
      have : α m ∈ {v | v = α m' ∧ e m'} := ⟨hα, he⟩
      rw [← hs] at this; exact this.2
  · intro h m hm m' hm' hα
    ext v; constructor
    · rintro ⟨rfl, he⟩; exact ⟨hα, (h m hm m' hm' hα).1 he⟩
    · rintro ⟨rfl, he⟩; exact ⟨hα.symm, (h m hm m' hm' hα).2 he⟩

end B1B91.Gate
