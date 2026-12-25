import Form.OpenGlue

/-!
# A sealed cut as the fibre product of halves with conditions of their own

`LocalHalf C nm b p` puts conditions on one part `p` alone: the owner of each leaf lies on the side that `nm` gives
the leaf, which is the half's side or the interface; its owners and connections are allowed; every settled referent of
its side or the interface has a leaf; and every known connection assigned to it is realized. A connection, known or
realized, is assigned to the inside if it has an end inside and to the outside otherwise, so one between two interface
referents is the outside's. No condition mentions the other half or a whole completion.

* Whatever is known, the pairs of parts of the completions named by `nm` are exactly the pairs of such halves with the
  same interface value (`image_eq_join`).  `SideFamilies.image_eq_join_sides_iff` describes each side by completions of
  a presentation with fewer demands instead; that product is the family only if no known connection joins an inside
  referent to an outside one or the product is empty.
* A half need not occur in any whole.  When a known connection joins an inside point to the interface, an outside half
  without interface leaves can satisfy all its conditions and be the outside of no completion
  (`Limits.localHalf_not_realized`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.LocalHalves
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open _root_.Form.Pres.Open.Cut

section Join

variable {R : Pres} (C : Cut R) (nm : Nat → Side)

/-- The tasks that the inside (`b = true`) or the outside may hold: its own and those at the interface. -/
def keep (b : Bool) (s : Side) : Prop :=
  if b then s ≠ .out else s ≠ .ins

/-- The connection has an end inside. -/
def atInside (side : Nat → Side) (e : Edge) : Prop :=
  side e.1 = .ins ∨ side e.2 = .ins

/-- In the part `p` the leaf `a` belongs to an owner at or below the referent `x`. -/
def denotes (R : Pres) (p : Part) (x a : Nat) : Prop :=
  ∃ o, p.owner a = some o ∧ x ∈ R.ups o

/-- The side of an owner; a leaf without an owner counts as outside. -/
def tag (C : Cut R) : Option Nat → Side
  | some o => C.side o
  | none => .out

/-- The conditions on the inside half (`b = true`) or the outside half: those of its own leaves, connections, referents
and known connections, a connection being the inside half's when it has an end inside. -/
structure LocalHalf (b : Bool) (p : Part) : Prop where
  leafList : ∃ l : List Nat, ∀ a, a ∈ l ↔ a ∈ p.leaves
  edgeList : ∃ l : List Edge, ∀ e, e ∈ l ↔ e ∈ p.E
  off : ∀ a, a ∉ p.leaves → p.owner a = none
  names : ∀ a ∈ p.leaves, tag C (p.owner a) = nm a
  side : ∀ a ∈ p.leaves, keep b (nm a)
  own : ∀ a ∈ p.leaves, ∀ o, p.owner a = some o →
    R.isHolder o = true ∧ (R.isPoint o = true → a = o)
  ends : ∀ e ∈ p.E, e.1 ∈ p.leaves ∧ e.2 ∈ p.leaves
  assign : ∀ e ∈ p.E, atInside nm e ↔ b = true
  lic : ∀ e ∈ p.E, R.lic (p.owner e.1) (p.owner e.2) = true
  pres : ∀ x ∈ R.refs, x ∉ R.unsettled → keep b (C.side x) →
    ∃ a ∈ p.leaves, denotes R p x a
  kn : ∀ e ∈ R.known, (atInside C.side e ↔ b = true) →
    ∃ f ∈ p.E, denotes R p e.1 f.1 ∧ denotes R p e.2 f.2

/-- The inside or the outside part of `G`. -/
def piece (b : Bool) (G : Comp) : Part := if b then C.ins G else C.out G

private theorem leaf (b : Bool) (G : Comp) (a : Nat) :
    a ∈ (piece C b G).leaves ↔ a ∈ G.leaves ∧ keep b (C.cls G a) := by
  cases b <;> rfl

private theorem owner (b : Bool) (G : Comp) {a : Nat} (ha : a ∈ (piece C b G).leaves) :
    (piece C b G).owner a = G.owner a := by
  cases b
  · exact ite_eq_left (show C.OutLeaf G a from ha)
  · exact ite_eq_left (show C.InLeaf G a from ha)

private theorem conn (b : Bool) (G : Comp) (e : Edge) :
    e ∈ (piece C b G).E ↔ e ∈ G.E ∧ (C.InEdge G e ↔ b = true) := by
  cases b <;> simp [piece, ins, out]

private theorem endpoint {G : Comp} (h : R.Completes G) (b : Bool)
    {e : Edge} (he : e ∈ (piece C b G).E) :
    e.1 ∈ (piece C b G).leaves ∧ e.2 ∈ (piece C b G).leaves := by
  obtain ⟨he', ht⟩ := (conn C b G e).mp he
  obtain ⟨h1,h2⟩ := h.edges _ he'
  have hs := C.sealed_edge h he'
  rw [leaf, leaf]
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · cases b
    · exact fun h1' => Bool.false_ne_true (ht.mp (Or.inl h1'))
    · rcases ht.mpr rfl with h1' | h2'
      · show C.cls G e.1 ≠ .out
        rw [h1']; decide
      · exact hs.2 h2'
  · cases b
    · exact fun h2' => Bool.false_ne_true (ht.mp (Or.inr h2'))
    · rcases ht.mpr rfl with h1' | h2'
      · exact hs.1 h1'
      · show C.cls G e.2 ≠ .out
        rw [h2']; decide

private theorem den_tag {G : Comp} (h : R.Completes G) {a x : Nat}
    (ha : a ∈ G.leaves) (hd : R.den G x a) : C.cls G a = C.side x := by
  have hs := C.den_side h ha hd
  cases hx : C.side x with
  | ins => exact hs.1 hx
  | out => exact hs.2.1 hx
  | face => rw [C.cls_some (hs.2.2 hx), hx]

private theorem project {G : Comp} (h : G ∈ C.fam nm) (b : Bool) :
    LocalHalf C nm b (piece C b G) := by
  classical
  obtain ⟨h,d⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ he => endpoint C h b he, ?_, ?_, ?_, ?_⟩
  · exact ⟨G.leaves.filter (fun a => decide (keep b (C.cls G a))),
      fun a => by simp [leaf]⟩
  · exact ⟨G.E.filter (fun e => decide (C.InEdge G e ↔ b = true)),
      fun e => by cases b <;> simp [conn]⟩
  · intro a ha
    cases b
    · exact ite_eq_right (show ¬ C.OutLeaf G a from ha)
    · exact ite_eq_right (show ¬ C.InLeaf G a from ha)
  · intro a ha
    rw [owner C b G ha]
    exact d a ((leaf C b G a).mp ha).1
  · intro a ha
    obtain ⟨hl,hs⟩ := (leaf C b G a).mp ha
    rwa [← d a hl]
  · intro a ha o ho
    rw [owner C b G ha] at ho
    exact h.own _ ((leaf C b G a).mp ha).1 o ho
  · intro e he
    obtain ⟨he,ht⟩ := (conn C b G e).mp he
    obtain ⟨hl,hr⟩ := h.edges e he
    unfold atInside
    rw [← d _ hl, ← d _ hr]
    exact ht
  · intro e he
    obtain ⟨hl,hr⟩ := endpoint C h b he
    rw [owner C b G hl, owner C b G hr]
    exact h.lic _ ((conn C b G e).mp he).1
  · intro x hx hu hk
    obtain ⟨a,ha,hd⟩ := h.pres x hx hu
    have hm := (leaf C b G a).mpr ⟨ha, by rwa [den_tag C h ha hd]⟩
    refine ⟨a, hm, ?_⟩
    unfold denotes
    rw [owner C b G hm]
    exact hd
  · intro e he ht
    obtain ⟨f,hf,hl,hr⟩ := h.kn e he
    obtain ⟨h1,h2⟩ := h.edges _ hf
    have hm : f ∈ (piece C b G).E := by
      apply (conn C b G f).mpr
      refine ⟨hf, ?_⟩
      unfold InEdge
      rw [den_tag C h h1 hl, den_tag C h h2 hr]
      exact ht
    obtain ⟨hm1,hm2⟩ := endpoint C h b hm
    refine ⟨f, hm, ?_⟩
    unfold denotes
    rw [owner C b G hm1, owner C b G hm2]
    exact ⟨hl,hr⟩

private theorem transfer {b : Bool} {p q : Part}
    (hp : LocalHalf C nm b p) (hf : C.face p = C.face q)
    {a : Nat} (ha : a ∈ p.leaves) (hs : nm a = .face) :
    a ∈ q.leaves ∧ p.owner a = q.owner a := by
  have ht := (hp.names a ha).trans hs
  cases ho : p.owner a with
  | none => rw [ho] at ht; cases ht
  | some o =>
    rw [ho] at ht
    have h : (a, o) ∈ C.face q := by rw [← hf]; exact ⟨ha, ho, ht⟩
    exact ⟨h.1, h.2.1.symm⟩

/-- The leaves, owners and connections of `p` are those of `G`. -/
private structure Included (p : Part) (G : Comp) : Prop where
  leaves : ∀ a ∈ p.leaves, a ∈ G.leaves
  owner : ∀ a ∈ p.leaves, G.owner a = p.owner a
  edges : ∀ e ∈ p.E, e ∈ G.E

section Inclusion
variable {G : Comp} {p : Part} {b : Bool}

private theorem present (hp : LocalHalf C nm b p) (hi : Included p G)
    {x : Nat} (hx : x ∈ R.refs) (hu : x ∉ R.unsettled) (hk : keep b (C.side x)) :
    ∃ a ∈ G.leaves, R.den G x a := by
  obtain ⟨a,ha,o,ho,hu'⟩ := hp.pres x hx hu hk
  exact ⟨a,hi.leaves _ ha,o,(hi.owner a ha).trans ho,hu'⟩

private theorem known (hp : LocalHalf C nm b p) (hi : Included p G)
    {e : Edge} (he : e ∈ R.known) (hk : atInside C.side e ↔ b = true) :
    ∃ f ∈ G.E, R.den G e.1 f.1 ∧ R.den G e.2 f.2 := by
  obtain ⟨f,hf,⟨o,ho,hu⟩,⟨o',ho',hu'⟩⟩ := hp.kn e he hk
  obtain ⟨h1,h2⟩ := hp.ends f hf
  exact ⟨f,hi.edges _ hf,⟨o,(hi.owner _ h1).trans ho,hu⟩,o',(hi.owner _ h2).trans ho',hu'⟩

private theorem readback (hg : G ∈ C.fam nm) (hp : LocalHalf C nm b p) (hi : Included p G)
    (hl : ∀ a ∈ G.leaves, keep b (nm a) → a ∈ p.leaves)
    (he : ∀ e ∈ G.E, (atInside nm e ↔ b = true) → e ∈ p.E) :
    piece C b G = p := by
  have hq := project C nm hg b
  have le : (piece C b G).leaves = p.leaves := by
    ext a
    rw [leaf]
    constructor
    · rintro ⟨ha,hk⟩
      rw [hg.2 a ha] at hk
      exact hl a ha hk
    · intro ha
      exact ⟨hi.leaves a ha, by rw [hg.2 a (hi.leaves a ha)]; exact hp.side a ha⟩
  apply Part.ext' le
  · funext a
    by_cases ha : a ∈ p.leaves
    · rw [owner C b G (show a ∈ (piece C b G).leaves by rwa [le]), hi.owner a ha]
    · rw [hq.off a (by rwa [le]), hp.off a ha]
  · ext e
    constructor
    · intro hf
      exact he _ ((conn C b G e).mp hf).1 (hq.assign e hf)
    · intro hf
      have h := hi.edges _ hf
      obtain ⟨hl',hr'⟩ := hg.1.edges e h
      apply (conn C b G e).mpr
      refine ⟨h, ?_⟩
      unfold InEdge
      rw [hg.2 _ hl', hg.2 _ hr']
      exact hp.assign e hf
end Inclusion

private theorem combine {x y : Part} (hx : LocalHalf C nm true x) (hy : LocalHalf C nm false y)
    (hf : C.face x = C.face y) :
    ∃ G ∈ C.fam nm, C.ins G = x ∧ C.out G = y := by
  classical
  obtain ⟨lx,hlx⟩ := hx.leafList
  obtain ⟨ly,hly⟩ := hy.leafList
  obtain ⟨ex,hex⟩ := hx.edgeList
  obtain ⟨ey,hey⟩ := hy.edgeList
  let G : Comp := ⟨lx ++ ly, fun a => if a ∈ x.leaves then x.owner a else y.owner a, ex ++ ey⟩
  have hl (a : Nat) : a ∈ G.leaves ↔ a ∈ x.leaves ∨ a ∈ y.leaves := by
    simp only [G, List.mem_append, hlx, hly]
  have he (e : Edge) : e ∈ G.E ↔ e ∈ x.E ∨ e ∈ y.E := by
    simp only [G, List.mem_append, hex, hey]
  have overlap (a : Nat) (hp : keep true (nm a)) (hq : keep false (nm a)) : nm a = .face := by
    cases h : nm a with
    | ins => exact absurd h hq
    | out => exact absurd h hp
    | face => rfl
  have ix : Included x G :=
    ⟨fun a ha => (hl a).mpr (Or.inl ha), fun _ ha => ite_eq_left ha, fun e h => (he e).mpr (Or.inl h)⟩
  have iy : Included y G := by
    refine ⟨fun a ha => (hl a).mpr (Or.inr ha), ?_, fun e h => (he e).mpr (Or.inr h)⟩
    intro a ha
    by_cases ha' : a ∈ x.leaves
    · rw [ix.owner a ha']
      exact (transfer C nm hx hf ha' (overlap a (hx.side a ha') (hy.side a ha))).2
    · exact ite_eq_right ha'
  have hd : C.Disc nm G := by
    intro a ha
    change tag C (G.owner a) = nm a
    rcases (hl a).mp ha with h | h
    · rw [ix.owner a h]; exact hx.names a h
    · rw [iy.owner a h]; exact hy.names a h
  have hc : R.Completes G := by
    constructor
    · intro e h
      rcases (he e).mp h with h | h
      · exact ⟨ix.leaves _ (hx.ends e h).1, ix.leaves _ (hx.ends e h).2⟩
      · exact ⟨iy.leaves _ (hy.ends e h).1, iy.leaves _ (hy.ends e h).2⟩
    · intro a ha o ho
      rcases (hl a).mp ha with h | h
      · rw [ix.owner a h] at ho; exact hx.own a h o ho
      · rw [iy.owner a h] at ho; exact hy.own a h o ho
    · intro x' hr hu
      by_cases h : C.side x' = .ins
      · exact present C nm hx ix hr hu (by simp [keep, h])
      · exact present C nm hy iy hr hu h
    · intro e h
      rcases (he e).mp h with h | h
      · rw [ix.owner _ (hx.ends e h).1, ix.owner _ (hx.ends e h).2]; exact hx.lic _ h
      · rw [iy.owner _ (hy.ends e h).1, iy.owner _ (hy.ends e h).2]; exact hy.lic _ h
    · intro e h
      by_cases ht : atInside C.side e
      · exact known C nm hx ix h (by simp [ht])
      · exact known C nm hy iy h (by simp [ht])
  have hg : G ∈ C.fam nm := ⟨hc, hd⟩
  refine ⟨G, hg, readback C nm hg hx ix ?_ ?_, readback C nm hg hy iy ?_ ?_⟩
  · intro a ha hk
    rcases (hl a).mp ha with h | h
    · exact h
    · exact (transfer C nm hy hf.symm h (overlap a hk (hy.side a h))).1
  · intro e h ht
    rcases (he e).mp h with h | h
    · exact h
    · exact absurd ((hy.assign e h).mp (ht.mpr rfl)) Bool.false_ne_true
  · intro a ha hk
    rcases (hl a).mp ha with h | h
    · exact (transfer C nm hx hf h (overlap a (hx.side a h) hk)).1
    · exact h
  · intro e h ht
    rcases (he e).mp h with h | h
    · exact absurd (ht.mp ((hx.assign e h).mpr rfl)) Bool.false_ne_true
    · exact h

theorem image_eq_join :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join {x | LocalHalf C nm true x} {y | LocalHalf C nm false y}
        (fun x y => C.face x = C.face y) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨G,hG,hpair⟩
    rw [← hpair]
    exact ⟨project C nm hG true, project C nm hG false, C.face_compat G⟩
  · rintro ⟨hx,hy,hf⟩
    obtain ⟨G,hG,h1,h2⟩ := combine C nm hx hy hf
    exact ⟨G,hG,Prod.ext h1 h2⟩

end Join

namespace Limits
open _root_.Form.Pres.Open.Unsettled

private theorem localHalf_out : LocalHalf Ca nm false (Ca.out Gno) := by
  have t : LocalHalf C nm false (C.out Gno) :=
    project C nm (G := Gno) ⟨Gno_completes, Gno_disc⟩ false
  refine ⟨t.leafList, t.edgeList, t.off, t.names, t.side, t.own, t.ends, t.assign,
    ?_, t.pres, ?_⟩
  · rintro e ⟨he,_⟩
    simp [Gno] at he
  · intro e he hk
    change e ∈ [(1,3)] at he
    rw [List.mem_singleton] at he
    subst e
    exact absurd (hk.mp (Or.inl (by decide))) Bool.false_ne_true

theorem localHalf_not_realized :
    Gyes ∈ Ca.fam nm ∧ LocalHalf Ca nm false (Ca.out Gno) ∧
    Ca.out Gno ∉ Ca.out '' Ca.fam nm ∧ Ca.out Gno ∈ C.out '' C.fam nm := by
  refine ⟨⟨(Ra.completesB_iff Gyes).1 (by decide), Gyes_disc⟩, localHalf_out,
    ?_, ⟨Gno, ⟨Gno_completes, Gno_disc⟩, rfl⟩⟩
  rintro ⟨G,hG,ho⟩
  apply anchored_forces_face G hG.1
  rw [← Ca.face_out, ho]
  exact noFace_Gno

end Limits

end Cascade.Form.OpenGlue.LocalHalves
