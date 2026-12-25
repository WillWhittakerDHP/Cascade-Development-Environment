import Form.Pres

/-!
# How many leaves a referent has

When containment is sound, a point has no leaf but itself (`Form.Pres.point_leaf`).  To a holder that is not a point, or
to no referent, any number of leaves may be added, and to a point the point itself (`addLeaves_completes`), so a
presentation with a completion has completions of every larger size.  A referent all of whose holders are settled points
has exactly those leaves when containment is sound (`den_iff_of_points`).

When the boundary of every referent is closed and no referent contains another, the connections of the greatest
completion between distinct holders are the possible ones that are not excluded (`mem_topE_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

variable {P : Pres} {G : Comp}

/-- `G` with the leaves `L` added, all with owner `o` and without connections. -/
def addLeaves (G : Comp) (L : List ℕ) (o : Option ℕ) : Comp :=
  ⟨L ++ G.leaves, fun a => if a ∈ L then o else G.owner a, G.E⟩

theorem addLeaves_completes (hG : P.Completes G) {L : List ℕ} {o : Option ℕ} (hL : ∀ a ∈ L, a ∉ G.leaves)
    (ho : ∀ w, o = some w → P.isHolder w = true ∧ (P.isPoint w = true → ∀ a ∈ L, a = w)) :
    P.Completes (addLeaves G L o) := by
  have ow : ∀ a ∈ G.leaves, (addLeaves G L o).owner a = G.owner a := fun a ha => if_neg fun h => hL a h ha
  have hd : ∀ x, ∀ a ∈ G.leaves, P.den G x a → P.den (addLeaves G L o) x a := fun x a ha ⟨w, hw, h⟩ =>
    ⟨w, (ow a ha).trans hw, h⟩
  refine ⟨fun e he => (hG.edges e he).imp (List.mem_append_right _) (List.mem_append_right _), fun a ha w hw => ?_,
    fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : a ∈ L
    · exact (ho w ((if_pos h).symm.trans hw)).imp_right (· · a h)
    · have ha := (List.mem_append.1 ha).resolve_left h
      exact hG.own a ha w (ow a ha ▸ hw)
  · obtain ⟨a, ha, h⟩ := hG.pres x hx hu
    exact ⟨a, List.mem_append_right _ ha, hd x a ha h⟩
  · rw [ow _ (hG.edges e he).1, ow _ (hG.edges e he).2]; exact hG.lic e he
  · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
    exact ⟨f, hf, hd _ _ (hG.edges f hf).1 h1, hd _ _ (hG.edges f hf).2 h2⟩

theorem den_iff_of_points (hs : P.struct = true) (hG : P.Completes G) {x : ℕ}
    (hx : ∀ h, P.isHolder h = true → x ∈ P.ups h → P.isPoint h = true ∧ h ∉ P.unsettled) (a : ℕ) :
    a ∈ G.leaves ∧ P.den G x a ↔ P.isHolder a = true ∧ x ∈ P.ups a := by
  constructor
  · rintro ⟨ha, o, ho, h⟩
    obtain ⟨hh, hp⟩ := hG.own a ha o ho
    obtain rfl := hp (hx o hh h).1
    exact ⟨hh, h⟩
  · rintro ⟨hh, h⟩
    obtain ⟨hp, hu⟩ := hx a hh h
    obtain ⟨b, hb, hd⟩ := hG.pres a (P.mem_refs_of_isHolder hh) hu
    obtain rfl := P.point_leaf hs hG hp hb hd
    exact ⟨hb, P.den_up hs hG hb hd h⟩

theorem mem_topE_iff (hp : P.parent = []) (hc : ∀ x ∈ P.refs, x ∈ P.closedB) {x y : ℕ} (hx : P.isHolder x = true)
    (hy : P.isHolder y = true) (hxy : x ≠ y) : (x, y) ∈ P.topE ↔ (x, y) ∈ P.possible ∧ (x, y) ∉ P.excluded := by
  have hu : ∀ a b, a ∈ P.ups b ↔ a = b := fun a b => by
    unfold ups; cases P.refs.length <;> simp [upsF, parentOf, hp]
  have ho : ∀ {z}, P.isHolder z = true → P.topOwner z = some z := fun h => if_pos (P.mem_holders.2 h)
  simp only [mem_topE, ho hx, ho hy, lic_iff, topLeaves, List.mem_append, P.mem_holders.2 hx, P.mem_holders.2 hy,
    true_or, true_and, upsO, hu, Prod.exists]
  constructor
  · rintro ⟨he, h⟩
    obtain h | ⟨a, b, hd, rfl, rfl, -⟩ := h x (hc x (P.mem_refs_of_isHolder hx))
    · exact absurd (h.1 rfl) hxy
    · exact ⟨hd, fun h => he ⟨_, _, h, rfl, rfl⟩⟩
  · rintro ⟨hd, he⟩
    refine ⟨?_, fun z _ => ?_⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact he h
    · by_cases h : z = x ↔ z = y
      exacts [.inl h, .inr ⟨x, y, hd, rfl, rfl, h⟩]

end Cascade.Form.Pres
