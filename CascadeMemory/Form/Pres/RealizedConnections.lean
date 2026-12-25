import Form.Witness

/-!
# Completions with fixed leaves need not be an interval of sets of connections

A known connection asks for some connection between leaves of its two ends, not for a particular one.  When an open
referent with two leaves is known to connect to a point, either leaf may carry the connection, and no completion on
these leaves has only the connections common to both (`no_least_connections`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

theorem no_least_connections :
    let P : Pres := ⟨[1, 2], [], [1], [], [], [(1, 2)], [], []⟩
    let G (E : List Edge) : Comp := ⟨[7, 8, 2], fun a => if a = 2 then some 2 else some 1, E⟩
    P.Completes (G [(7, 2)]) ∧ P.Completes (G [(8, 2)]) ∧
      ¬ ∃ E, P.Completes (G E) ∧ E ⊆ [(7, 2)] ∧ E ⊆ [(8, 2)] := by
  refine ⟨(completesB_iff _ _).1 (by decide), (completesB_iff _ _).1 (by decide), ?_⟩
  rintro ⟨E, h, h7, h8⟩
  obtain ⟨f, hf, -⟩ := h.kn (1, 2) (by simp)
  have := (List.mem_singleton.1 (h7 hf)).symm.trans (List.mem_singleton.1 (h8 hf))
  simp at this

end Cascade.Form.Pres
