import Form.Pres

/-!
# Which completions are the greatest completion of a presentation

The greatest completion of a presentation has one leaf for each holder, owned by it, and one leaf without owner, listed
last and numbered above the holders.  Its connections are the pairs of leaves that a relation allows, and the relation
allows the leaf without owner to be connected to itself and treats the two directions between it and a holder alike.
Every completion of this shape is the greatest completion of a presentation (`exists_top_eq_iff`).

Between holders the relation is arbitrary: every directed graph on a list of holders is the graph of licensed
connections of a presentation (`exists_top_graph`).  Between a holder and the exterior it is not: if some completion has
a connection from a leaf of `o` to a leaf without owner, some completion has one from a leaf without owner to a leaf of
`o` (`exists_entry_of_exit`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form _root_.Form.Pres

/-- The holders `H` with a leaf each, a leaf `h` above them without owner, and the connections that `r` allows, where
`r` allows `(h, h)` and treats the two directions between `h` and a holder alike. -/
def TopShape (G : Comp) : Prop :=
  ∃ (H : List Nat) (h : Nat) (r : Edge → Bool), 0 < h ∧ (∀ a ∈ H, a < h) ∧
    r (h, h) = true ∧ (∀ a ∈ H, r (a, h) = r (h, a)) ∧
    G.leaves = H ++ [h] ∧ G.owner = (fun a => if a ∈ H then some a else none) ∧
    G.E = (G.leaves.flatMap (fun a => G.leaves.map (fun c => (a, c)))).filter r

theorem lic_exterior_symm (P : Pres) (a : Nat) : P.lic (some a) none = P.lic none (some a) := by
  have h1 : P.excl (some a) none = false := by simp [Pres.excl, Pres.upsO]
  have h2 : P.excl none (some a) = false := by simp [Pres.excl, Pres.upsO]
  have h3 : ∀ x, P.sameSide x (some a) none = P.sameSide x none (some a) := by
    intro x; simp only [Pres.sameSide]; exact Bool.beq_comm
  have h4 : ∀ x, P.auth x (some a) none = false := by intro x; simp [Pres.auth, Pres.upsO]
  have h5 : ∀ x, P.auth x none (some a) = false := by intro x; simp [Pres.auth, Pres.upsO]
  simp [Pres.lic, h1, h2, h3, h4, h5]

theorem lic_exterior_self (P : Pres) : P.lic none none = true := by
  have h1 : P.excl none none = false := by simp [Pres.excl, Pres.upsO]
  have h2 : ∀ x, P.sameSide x none none = true := by intro x; simp [Pres.sameSide]
  simp [Pres.lic, h1, h2]

theorem topShape_top (P : Pres) : TopShape P.top := by
  refine ⟨P.holders, P.hub, fun e => P.lic (P.topOwner e.1) (P.topOwner e.2), ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold Pres.hub; omega
  · exact fun a ha => P.lt_hub (P.mem_refs_of_isHolder ((P.mem_holders).1 ha))
  · have : P.topOwner P.hub = none := by simp [Pres.topOwner, P.hub_not_holder]
    simp only [this]; exact lic_exterior_self P
  · intro a ha
    have h0 : P.topOwner P.hub = none := by simp [Pres.topOwner, P.hub_not_holder]
    have h1 : P.topOwner a = some a := by simp [Pres.topOwner, ha]
    simp only [h0, h1]; exact lic_exterior_symm P a

/-! ## A presentation with a given greatest completion -/

/-- All pairs of members of `H`. -/
def pairs (H : List Nat) : List Edge := H.flatMap (fun a => H.map (fun c => (a, c)))

theorem mem_pairs {H : List Nat} {e : Edge} : e ∈ pairs H ↔ e.1 ∈ H ∧ e.2 ∈ H := by
  obtain ⟨a, c⟩ := e; simp [pairs, List.mem_flatMap, List.mem_map]

/-- A presentation with the holders `H` in which `r` says what is licensed between two of them, and between a holder and
the exterior, for which `h` stands.  If `h - 1` is not a holder it is a referent that contains `h`. -/
def ofGraph (H : List Nat) (h : Nat) (r : Edge → Bool) : Pres where
  refs := H ++ (if h - 1 ∈ H then [] else [h - 1])
  parent := if h - 1 ∈ H then [] else [(h, h - 1)]
  openI := []
  closedB := H.filter (fun a => !r (a, h))
  unsettled := []
  known := []
  possible := (pairs H).filter r
  excluded := (pairs H).filter (fun e => !r e)

section
variable {H : List Nat} {h : Nat} {r : Edge → Bool} (hpos : 0 < h) (hlt : ∀ a ∈ H, a < h)
include hpos hlt

omit hpos in
theorem notMem_of_forall_lt : h ∉ H := fun m => Nat.lt_irrefl _ (hlt h m)

omit hpos in
theorem parentOf_ofGraph (a : Nat) (ha : a ∈ H) : (ofGraph H h r).parentOf a = none := by
  have hah : a ≠ h := fun e => notMem_of_forall_lt hlt (e ▸ ha)
  unfold Pres.parentOf ofGraph
  split <;> simp [hah.symm]

omit hpos in
theorem ups_ofGraph (a : Nat) (ha : a ∈ H) : (ofGraph H h r).ups a = [a] := by
  unfold Pres.ups
  cases (ofGraph H h r).refs.length with
  | zero => rfl
  | succ k => simp [Pres.upsF, parentOf_ofGraph hlt a ha]

omit hpos hlt in
theorem holders_ofGraph : (ofGraph H h r).holders = H := by
  have hH : ∀ a ∈ H, (ofGraph H h r).isHolder a = true := by
    intro a ha
    have hah : a ≠ h - 1 ∨ h - 1 ∈ H := by
      by_cases c : h - 1 ∈ H
      · exact Or.inr c
      · exact Or.inl (fun e => c (e ▸ ha))
    have nochild : (ofGraph H h r).hasChild a = false := by
      unfold Pres.hasChild ofGraph
      by_cases c : h - 1 ∈ H
      · simp [c]
      · rcases hah with x | x
        · simp [c, Ne.symm x]
        · exact absurd x c
    have inref : a ∈ (ofGraph H h r).refs := List.mem_append_left _ ha
    simp [Pres.isHolder, inref, nochild]
  unfold Pres.holders
  change (H ++ (if h - 1 ∈ H then [] else [h - 1])).filter (ofGraph H h r).isHolder = H
  rw [List.filter_append, List.filter_eq_self.2 hH]
  split
  · simp
  · rename_i c
    have : (ofGraph H h r).isHolder (h - 1) = false := by
      have child : (ofGraph H h r).hasChild (h - 1) = true := by
        unfold Pres.hasChild ofGraph; simp [c]
      have op : (ofGraph H h r).openI = [] := rfl
      simp [Pres.isHolder, child, op]
    simp [this]

theorem hub_ofGraph : (ofGraph H h r).hub = h := by
  have le : ∀ (l : List Nat), (∀ x ∈ l, x < h) → l.foldr max 0 ≤ h - 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have := hl x (by simp)
      have := ih (fun y hy => hl y (by simp [hy]))
      simp only [List.foldr_cons]; omega
  have upper : (ofGraph H h r).refs.foldr max 0 ≤ h - 1 := by
    apply le
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hlt x hx
    · split at hx
      · simp at hx
      · simp at hx; omega
  have mem : h - 1 ∈ (ofGraph H h r).refs := by
    change h - 1 ∈ H ++ (if h - 1 ∈ H then [] else [h - 1])
    by_cases c : h - 1 ∈ H
    · exact List.mem_append_left _ c
    · simp [c]
  have := (ofGraph H h r).lt_hub mem
  unfold Pres.hub at this ⊢; omega

omit hpos in
theorem lic_ofGraph (a c : Nat) (ha : a ∈ H) (hc : c ∈ H) :
    (ofGraph H h r).lic (some a) (some c) = r (a, c) := by
  have ua := ups_ofGraph (r := r) hlt a ha
  have uc := ups_ofGraph (r := r) hlt c hc
  rw [Bool.eq_iff_iff, Pres.lic_iff]
  simp only [Pres.upsO, ua, uc, List.mem_singleton]
  have hex : (∃ e ∈ (ofGraph H h r).excluded, e.1 = a ∧ e.2 = c) ↔ r (a, c) = false := by
    change (∃ e ∈ (pairs H).filter (fun e => !r e), e.1 = a ∧ e.2 = c) ↔ _
    constructor
    · rintro ⟨⟨x, y⟩, m, rfl, rfl⟩
      simpa using (List.mem_filter.1 m).2
    · intro k
      exact ⟨(a, c), List.mem_filter.2 ⟨mem_pairs.2 ⟨ha, hc⟩, by simp [k]⟩, rfl, rfl⟩
  rw [hex]
  constructor
  · intro k; simpa using k.1
  · intro k
    refine ⟨by simp [k], fun x hx => ?_⟩
    have hxH : x ∈ H := (List.mem_filter.1 hx).1
    by_cases s : x = a ↔ x = c
    · exact Or.inl s
    · refine Or.inr ⟨(a, c), List.mem_filter.2 ⟨mem_pairs.2 ⟨ha, hc⟩, k⟩, rfl, rfl, ?_⟩
      simpa [ua, uc] using s

omit hpos in
theorem lic_ofGraph_none (a : Nat) (ha : a ∈ H) : (ofGraph H h r).lic (some a) none = r (a, h) := by
  have ua := ups_ofGraph (r := r) hlt a ha
  rw [Bool.eq_iff_iff, Pres.lic_iff]
  simp only [Pres.upsO, ua, List.mem_singleton, List.not_mem_nil, false_and, and_false,
    exists_false, not_false_eq_true, true_and, iff_false, or_false]
  change (∀ x ∈ H.filter (fun a => !r (a, h)), ¬x = a) ↔ _
  constructor
  · intro k
    by_contra n
    exact k a (List.mem_filter.2 ⟨ha, by simpa using n⟩) rfl
  · intro k x hx e
    have := (List.mem_filter.1 hx).2
    subst e; simp [k] at this

end

theorem exists_top_eq_iff (G : Comp) : (∃ P : Pres, P.top = G) ↔ TopShape G := by
  constructor
  · rintro ⟨P, rfl⟩; exact topShape_top P
  · rintro ⟨H, h, r, hpos, hlt, hrh, hsym, hl, ho, hE⟩
    refine ⟨ofGraph H h r, ?_⟩
    have hh := holders_ofGraph (H := H) (h := h) (r := r)
    have hb := hub_ofGraph (r := r) hpos hlt
    have leaves : (ofGraph H h r).topLeaves = H ++ [h] := by rw [Pres.topLeaves, hh, hb]
    have own : (ofGraph H h r).topOwner = fun a => if a ∈ H then some a else none := by
      funext a; simp [Pres.topOwner, hh]
    have edges : (ofGraph H h r).topE = G.E := by
      rw [hE, hl]
      unfold Pres.topE
      rw [leaves]
      apply List.filter_congr
      rintro ⟨a, c⟩ m
      have hm : a ∈ H ++ [h] ∧ c ∈ H ++ [h] := by
        obtain ⟨x, hx, m'⟩ := List.mem_flatMap.1 m
        obtain ⟨y, hy, ee⟩ := List.mem_map.1 m'
        cases ee; exact ⟨hx, hy⟩
      have hn := notMem_of_forall_lt hlt
      have key : ∀ x ∈ H ++ [h], (x ∈ H) ∨ (x = h ∧ x ∉ H) := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl hx
        · simp at hx; subst hx; exact Or.inr ⟨rfl, hn⟩
      simp only [own]
      rcases key a hm.1 with A | ⟨rfl, A⟩ <;> rcases key c hm.2 with C | ⟨e, C⟩
      · simp only [A, C, ite_true]; exact lic_ofGraph hlt a c A C
      · subst e; simp only [A, C, ite_true, ite_false]; exact lic_ofGraph_none hlt a A
      · simp only [A, C, ite_true, ite_false]
        rw [← lic_exterior_symm, lic_ofGraph_none hlt c C]; exact hsym c C
      · subst e; simp only [A, ite_false]; rw [lic_exterior_self, hrh]
    change (⟨(ofGraph H h r).topLeaves, (ofGraph H h r).topOwner, (ofGraph H h r).topE⟩ : Comp) = G
    obtain ⟨gl, go, gE⟩ := G
    simp only at hl ho edges
    rw [leaves, own, edges, hl, ho]

theorem exists_entry_of_exit (P : Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true)
    (G : Comp) (hG : P.Completes G) (a b o : Nat) (e : (a, b) ∈ G.E) (ha : G.owner a = some o) (hb : G.owner b = none) :
    ∃ G' : Comp, P.Completes G' ∧ ∃ a' b', (b', a') ∈ G'.E ∧ G'.owner b' = none ∧ G'.owner a' = some o := by
  have la : a ∈ G.leaves := (hG.edges _ e).1
  have ho : P.isHolder o = true := (hG.own a la o ha).1
  have hoH : o ∈ P.holders := (P.mem_holders).2 ho
  have lic : P.lic (some o) none = true := by simpa [ha, hb] using hG.lic _ e
  have oh : P.topOwner o = some o := by simp [Pres.topOwner, hoH]
  have hh : P.topOwner P.hub = none := by simp [Pres.topOwner, P.hub_not_holder]
  refine ⟨P.top, P.top_completes h1 h2, o, P.hub, ?_, hh, oh⟩
  refine (P.mem_topE).2 ⟨by simp [Pres.topLeaves], by simp [Pres.topLeaves, hoH], ?_⟩
  simp only [hh, oh]; rw [← lic_exterior_symm]; exact lic

theorem exists_top_graph (H : List Nat) (R : Nat → Nat → Bool) :
    ∃ P : Pres, P.holders = H ∧ ∀ a ∈ H, ∀ c ∈ H, ((a, c) ∈ P.top.E ↔ R a c = true) := by
  let h := H.foldr max 0 + 1
  have hlt : ∀ a ∈ H, a < h := by
    intro a ha
    have : ∀ l : List Nat, a ∈ l → a ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro m; rcases List.mem_cons.1 m with rfl | m
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
    have := this H ha; omega
  have hpos : 0 < h := Nat.succ_pos _
  let r : Edge → Bool := fun e => if e.1 ∈ H ∧ e.2 ∈ H then R e.1 e.2 else true
  refine ⟨ofGraph H h r, holders_ofGraph, fun a ha c hc => ?_⟩
  change (a, c) ∈ (ofGraph H h r).topE ↔ _
  have m : ∀ x ∈ H, x ∈ (ofGraph H h r).topLeaves := fun x hx => by
    rw [Pres.topLeaves, holders_ofGraph]; exact List.mem_append_left _ hx
  have own : ∀ x ∈ H, (ofGraph H h r).topOwner x = some x := fun x hx => by
    simp [Pres.topOwner, holders_ofGraph (r := r), hx]
  rw [Pres.mem_topE]
  simp only [m a ha, m c hc, own a ha, own c hc, true_and]
  rw [lic_ofGraph hlt a c ha hc]; simp [r, ha, hc]

end Cascade.Form.Pres
