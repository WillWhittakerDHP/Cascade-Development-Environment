import Cascade.Reorganization
open Cascade

namespace LexTrial

/-- Co-referring descriptions share every placement fact: placement is read through the bearer
(`fsem` of `constituent`), so co-reference never forces two blobs to coincide. -/
theorem coref_transfers_placement (I : Input) (W : World) (L : List Law) (env : List Nat)
    (X : Nat) (t u : Tm) (h : fsem I W L env (.coref t u)) :
    fsem I W L env (.constituent X t) ↔ fsem I W L env (.constituent X u) := by
  rw [fsem] at h
  obtain ⟨b, ht, hu⟩ := h
  simp only [fsem, ht, hu]

end LexTrial
