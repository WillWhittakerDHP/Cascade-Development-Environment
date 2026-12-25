import Form.Identity

/-!
# Routes through a point compose

A point has one leaf, so a route into it and a route out of it join.  A referent with several leaves need not compose
its routes (`Organization.Redescription.Joint.Atomic.Gs_profile`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form _root_.Form.Pres

theorem ans_trans_of_point {P : Pres} {G : Comp} (hs : P.struct = true) (hG : P.Completes G) {p : ℕ}
    (hp : P.isPoint p = true) {S T : List ℕ} {k l : ℕ} (h : P.Ans G S [p] k) (h' : P.Ans G [p] T l) :
    P.Ans G S T (k + l) := by
  obtain ⟨a, b, i, ha, ⟨_, hb, hpb⟩, hi, hik, w⟩ := h
  obtain ⟨b', c, j, ⟨_, hb', hpb'⟩, hc, hj, hjl, w'⟩ := h'
  obtain rfl := List.mem_singleton.1 hb
  obtain rfl := List.mem_singleton.1 hb'
  obtain ⟨-, _, he⟩ := walk_ends w hi
  obtain ⟨⟨_, he'⟩, -⟩ := walk_ends w' hj
  obtain rfl := (P.point_leaf hs hG hp (hG.edges _ he).2 hpb).trans
    (P.point_leaf hs hG hp (hG.edges _ he').1 hpb').symm
  exact ⟨a, c, i + j, ha, hc, by omega, by omega, w.append w'⟩

end Cascade.Form.Pres
