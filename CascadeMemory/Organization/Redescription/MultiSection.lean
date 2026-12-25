import CascadeMemory.Organization.Redescription.PortionCovers
import Mathlib.Data.Nat.Pairing
import Organization.Redescription
import Organization.Redescription.Joint
import Organization.Redescription.WithoutSection

/-!
# Sections choosing several fine holders

A section of a coarsening may choose several fine holders for each coarse holder, provided that every licensed coarse
connection lifts from each holder chosen for its source to some holder chosen for its target, and may add extra holders,
points included.  The lift of a coarse completion has a copy of each leaf for every holder chosen for its owner, and
every licensed connection between copies.  It is a completion for any numbering of the copies that keeps the points
(`liftBy_completes`), and answers every route question as the coarse completion does (`MultiSection.lift_agree`), so the
coarsening is jointly conservative (`MultiSection.jointConservative`).  If moreover connections lift backwards and no
extra holder is used, the lift covers the coarse completion (`MultiSection.lift_cover`), and the two presentations have
the same answer field for every question about old referents in the portion language (`MultiSection.qField_eq`).

A section in the sense of `Organization.Redescription.Gen.Section`, whose extras are not points, is the case of one
holder for each coarse holder (`MultiSection.ofSection`).  Two coarsenings have a `MultiSection` with one holder for
each and a point as extra, and no section (`MultiSection.withoutSection`, `SettledPoints.no_section`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open _root_.Cascade.Form.LeafClaim.PortionFormulas (QF LVal qField)
open Cascade.Agreement

/-- The owners chosen over an owner: an unowned leaf stays unowned. -/
def over (fib : Nat → List Nat) : Option Nat → List (Option Nat)
  | none => [none]
  | some o => (fib o).map some

/-- `fib o` lists the fine holders chosen for the coarse holder `o`, and each extra holder receives one unconnected
leaf.  The condition is decidable: every quantifier ranges over a finite list. -/
structure MultiSection {P Pc : Pres} (K : Coarsening P Pc) (fib : Nat → List Nat) (extras : List Nat) : Prop where
  chosen : ∀ o ∈ Pc.holders, fib o ≠ [] ∧ ∀ h ∈ fib o,
    P.isHolder h = true ∧ K.cmap h = o ∧ (P.isPoint h = true → Pc.isPoint o = true)
  extra : ∀ h ∈ extras, P.isHolder h = true
  pres : ∀ x ∈ P.refs, x ∉ P.unsettled → (∃ h ∈ extras, x ∈ P.ups h) ∨
    ∃ y ∈ Pc.refs, y ∉ Pc.unsettled ∧ ∀ o ∈ Pc.holders, y ∈ Pc.ups o → ∃ h ∈ fib o, x ∈ P.ups h
  lic : ∀ oa ∈ none :: Pc.holders.map some, ∀ oc ∈ none :: Pc.holders.map some, Pc.lic oa oc = true →
    ∀ h ∈ over fib oa, ∃ h' ∈ over fib oc, P.lic h h' = true
  kn : ∀ e ∈ P.known, ∃ e' ∈ Pc.known, ∀ o ∈ Pc.holders, ∀ o' ∈ Pc.holders,
    e'.1 ∈ Pc.ups o ∧ e'.2 ∈ Pc.ups o' ∧ Pc.lic (some o) (some o') = true →
      ∃ h ∈ fib o, ∃ h' ∈ fib o', e.1 ∈ P.ups h ∧ e.2 ∈ P.ups h' ∧ P.lic (some h) (some h') = true

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance {P Pc : Pres} (K : Coarsening P Pc) (fib : Nat → List Nat) (extras : List Nat) :
    Decidable (MultiSection K fib extras) :=
  @decidable_of_iff _ (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩ inferInstance

/-- The lift of `G` in which `copy a h` is the copy of the leaf `a` owned by `h`, the copies of `0` stand for the
extras, and `own` reads off the owner of a copy. -/
def liftBy (P : Pres) (fib : Nat → List Nat) (extras : List Nat) (copy : Nat → Option Nat → Nat)
    (own : Nat → Option Nat) (G : Comp) : Comp :=
  ⟨extras.map (fun h => copy 0 (some h)) ++ G.leaves.flatMap fun a => (over fib (G.owner a)).map (copy a), own,
    G.E.flatMap fun e => ((over fib (G.owner e.1)).product (over fib (G.owner e.2))).filterMap fun h =>
      if P.lic h.1 h.2 = true then some (copy e.1 h.1, copy e.2 h.2) else none⟩

section
variable {P Pc : Pres} {fib : Nat → List Nat} {extras : List Nat} {copy : Nat → Option Nat → Nat}
  {own : Nat → Option Nat}

theorem mem_edges_liftBy {G : Comp} {f : Edge} : f ∈ (liftBy P fib extras copy own G).E ↔
    ∃ e ∈ G.E, ∃ h ∈ over fib (G.owner e.1), ∃ h' ∈ over fib (G.owner e.2),
      P.lic h h' = true ∧ f = (copy e.1 h, copy e.2 h') := by
  simp only [liftBy, List.mem_flatMap, List.mem_filterMap, Prod.exists, List.pair_mem_product]
  grind

theorem liftBy_completes
    (chosen : ∀ o ∈ Pc.holders, ∀ h ∈ fib o, P.isHolder h = true)
    (extra : ∀ h ∈ extras, P.isHolder h = true)
    (pres : ∀ x ∈ P.refs, x ∉ P.unsettled → (∃ h ∈ extras, x ∈ P.ups h) ∨
      ∃ y ∈ Pc.refs, y ∉ Pc.unsettled ∧ ∀ o ∈ Pc.holders, y ∈ Pc.ups o → ∃ h ∈ fib o, x ∈ P.ups h)
    (kn : ∀ e ∈ P.known, ∃ e' ∈ Pc.known, ∀ o ∈ Pc.holders, ∀ o' ∈ Pc.holders,
      e'.1 ∈ Pc.ups o ∧ e'.2 ∈ Pc.ups o' ∧ Pc.lic (some o) (some o') = true →
        ∃ h ∈ fib o, ∃ h' ∈ fib o', e.1 ∈ P.ups h ∧ e.2 ∈ P.ups h' ∧ P.lic (some h) (some h') = true)
    {G : Comp} (hG : Pc.Completes G)
    (hx : ∀ h ∈ extras, own (copy 0 (some h)) = some h ∧ (P.isPoint h = true → copy 0 (some h) = h))
    (hc : ∀ a ∈ G.leaves, ∀ h ∈ over fib (G.owner a),
      own (copy a h) = h ∧ ∀ o, h = some o → P.isPoint o = true → copy a h = o) :
    P.Completes (liftBy P fib extras copy own G) := by
  have leaf {a h} (ha : a ∈ G.leaves) (hh : h ∈ over fib (G.owner a)) :
      copy a h ∈ (liftBy P fib extras copy own G).leaves :=
    List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hh⟩)
  refine ⟨fun f hf => ?_, fun b hb o ho => ?_, fun x hx' hu => ?_, fun f hf => ?_, fun e he => ?_⟩
  · obtain ⟨e, he, h, hh, h', hh', -, rfl⟩ := mem_edges_liftBy.1 hf
    exact ⟨leaf (hG.edges e he).1 hh, leaf (hG.edges e he).2 hh'⟩
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hb
      obtain rfl : h = o := Option.some.inj ((hx h hh).1.symm.trans ho)
      exact ⟨extra h hh, (hx h hh).2⟩
    · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hb
      obtain rfl : h = some o := (hc a ha h hh).1.symm.trans ho
      refine ⟨?_, (hc a ha _ hh).2 o rfl⟩
      cases hoa : G.owner a with
      | none => simp [hoa, over] at hh
      | some c => exact chosen c (Pc.mem_holders.2 (hG.own a ha c hoa).1) o (by simpa [hoa, over] using hh)
  · rcases pres x hx' hu with ⟨h, hh, hxh⟩ | ⟨y, hy, hyu, hall⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hh), h, (hx h hh).1, hxh⟩
    · obtain ⟨a, ha, o, ho, hyo⟩ := hG.pres y hy hyu
      obtain ⟨h, hh, hxh⟩ := hall o (Pc.mem_holders.2 (hG.own a ha o ho).1) hyo
      have hh : some h ∈ over fib (G.owner a) := ho ▸ List.mem_map_of_mem hh
      exact ⟨_, leaf ha hh, h, (hc a ha _ hh).1, hxh⟩
  · obtain ⟨e, he, h, hh, h', hh', hl, rfl⟩ := mem_edges_liftBy.1 hf
    simpa [liftBy, (hc _ (hG.edges e he).1 h hh).1, (hc _ (hG.edges e he).2 h' hh').1] using hl
  · obtain ⟨e', he', hall⟩ := kn e he
    obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h1'⟩⟩ := hG.kn e' he'
    have hm := hG.edges f hf
    obtain ⟨h, hh, h', hh', r1, r2, hl⟩ := hall o (Pc.mem_holders.2 (hG.own _ hm.1 o ho).1) o'
      (Pc.mem_holders.2 (hG.own _ hm.2 o' ho').1) ⟨h1, h1', by simpa [ho, ho'] using hG.lic f hf⟩
    have hh : some h ∈ over fib (G.owner f.1) := ho ▸ List.mem_map_of_mem hh
    have hh' : some h' ∈ over fib (G.owner f.2) := ho' ▸ List.mem_map_of_mem hh'
    exact ⟨_, mem_edges_liftBy.2 ⟨f, hf, _, hh, _, hh', hl, rfl⟩, ⟨h, (hc _ hm.1 _ hh).1, r1⟩,
      ⟨h', (hc _ hm.2 _ hh').1, r2⟩⟩

end

namespace MultiSection

/-! Leaves of the lift: a point is its own leaf, and any other owner `h` over `a` has a leaf above all referents. -/

/-- The copy of the leaf `a` owned by `h`. -/
def copy (P : Pres) (a : Nat) : Option Nat → Nat
  | none => P.refs.sum + 1 + Nat.pair a 0
  | some h => if P.isPoint h = true then h else P.refs.sum + 1 + Nat.pair a (h + 1)

def copyOwner (P : Pres) (b : Nat) : Option Nat :=
  if b < P.refs.sum + 1 then some b else match (Nat.unpair (b - (P.refs.sum + 1))).2 with
    | 0 => none
    | h + 1 => some h

def copyOf (P : Pres) (b : Nat) : Nat :=
  if b < P.refs.sum + 1 then b else (Nat.unpair (b - (P.refs.sum + 1))).1

/-- The lift for the numbering `copy`. -/
def lift (P : Pres) (fib : Nat → List Nat) (extras : List Nat) (G : Comp) : Comp :=
  liftBy P fib extras (copy P) (copyOwner P) G

theorem point_lt {P : Pres} {h : Nat} (hp : P.isPoint h = true) : h < P.refs.sum + 1 :=
  Nat.lt_succ_of_le (_root_.Organization.Redescription.le_sum_of_mem'
    (P.mem_refs_of_isHolder (P.isHolder_of_isPoint hp)))

theorem copyOwner_copy (P : Pres) (a : Nat) (h : Option Nat) : copyOwner P (copy P a h) = h := by
  cases h with
  | none => simp [copyOwner, copy]
  | some h =>
    by_cases hp : P.isPoint h = true
    · simp [copyOwner, copy, hp, point_lt hp]
    · simp [copyOwner, copy, hp]

variable {P Pc : Pres} {K : Coarsening P Pc} {fib : Nat → List Nat} {extras : List Nat}

theorem mem_edges {G : Comp} {f : Edge} : f ∈ (lift P fib extras G).E ↔ ∃ e ∈ G.E, ∃ h ∈ over fib (G.owner e.1),
    ∃ h' ∈ over fib (G.owner e.2), P.lic h h' = true ∧ f = (copy P e.1 h, copy P e.2 h') :=
  mem_edges_liftBy

theorem copy_mem {G : Comp} {a : Nat} {h : Option Nat} (ha : a ∈ G.leaves) (hh : h ∈ over fib (G.owner a)) :
    copy P a h ∈ (lift P fib extras G).leaves :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem hh⟩)

theorem owner_mem {G : Comp} (hG : Pc.Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    G.owner a ∈ none :: Pc.holders.map some := by
  cases h : G.owner a with
  | none => simp
  | some o => simpa using Pc.mem_holders.2 (hG.own a ha o h).1

variable (M : MultiSection K fib extras)
include M

theorem over_ne {G : Comp} (hG : Pc.Completes G) {a : Nat} (ha : a ∈ G.leaves) : ∃ h, h ∈ over fib (G.owner a) := by
  cases h : G.owner a with
  | none => exact ⟨none, by simp [over]⟩
  | some o =>
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (M.chosen o (Pc.mem_holders.2 (hG.own a ha o h).1)).1
    exact ⟨some g, List.mem_map_of_mem hg⟩

theorem copy_spec {G : Comp} (hG : Pc.Completes G) {a : Nat} (ha : a ∈ G.leaves) {h : Option Nat}
    (hh : h ∈ over fib (G.owner a)) :
    h.map K.cmap = G.owner a ∧ copyOf P (copy P a h) = a ∧ ∀ g, h = some g → P.isHolder g = true := by
  cases ho : G.owner a with
  | none =>
    obtain rfl : h = none := by simpa [ho, over] using hh
    simp [copyOf, copy]
  | some o =>
    simp only [ho, over, List.mem_map] at hh
    obtain ⟨g, hg, rfl⟩ := hh
    have hown := hG.own a ha o ho
    obtain ⟨h1, h2, h3⟩ := (M.chosen o (Pc.mem_holders.2 hown.1)).2 g hg
    refine ⟨by simp [h2], ?_, fun _ h => Option.some.inj h ▸ h1⟩
    by_cases hp : P.isPoint g = true
    · have hg' := ((K.holder g h1).2 (h2 ▸ h3 hp)).2
      simp [copyOf, copy, hp, point_lt hp, hown.2 (h3 hp), ← h2, hg']
    · simp [copyOf, copy, hp]

theorem lift_completes {G : Comp} (hG : Pc.Completes G) : P.Completes (lift P fib extras G) :=
  liftBy_completes (fun o ho h hh => ((M.chosen o ho).2 h hh).1) M.extra M.pres M.kn hG
    (fun h _ => ⟨copyOwner_copy .., fun hp => by simp [copy, hp]⟩)
    fun a _ h _ => ⟨copyOwner_copy .., by rintro o rfl hp; simp [copy, hp]⟩

theorem lift_agree {G : Comp} (hG : Pc.Completes G) :
    Agree (routeObs Pc) (K.coarsen (lift P fib extras G)) G := by
  refine agree_route_iff.2 (ans_iff_of_walk_lift Pc (copyOf P) (fun f hf => ?_) (fun f hf => ?_) fun k a c h1 w => ?_)
  · change f ∈ (lift P fib extras G).E at hf
    obtain ⟨e, he, h, hh, h', hh', -, rfl⟩ := mem_edges.1 hf
    simpa [(M.copy_spec hG (hG.edges e he).1 hh).2.1, (M.copy_spec hG (hG.edges e he).2 hh').2.1] using he
  · change f ∈ (lift P fib extras G).E at hf
    obtain ⟨e, he, h, hh, h', hh', -, rfl⟩ := mem_edges.1 hf
    have s := M.copy_spec hG (hG.edges e he).1 hh
    have s' := M.copy_spec hG (hG.edges e he).2 hh'
    simp only [Coarsening.coarsen, lift, liftBy, copyOwner_copy]
    exact ⟨by rw [s.1, s.2.1], by rw [s'.1, s'.2.1]⟩
  · have key : ∀ {k a c}, Walk G.E k a c → a ∈ G.leaves → ∀ h ∈ over fib (G.owner a), ∃ h' ∈ over fib (G.owner c),
        c ∈ G.leaves ∧ Walk (lift P fib extras G).E k (copy P a h) (copy P c h') := by
      intro k a c w
      induction w with
      | nil a => exact fun ha h hh => ⟨h, hh, ha, .nil _⟩
      | cons he _ ih =>
        intro ha h hh
        have hm := (hG.edges _ he).2
        obtain ⟨g, hg, hl⟩ := M.lic _ (owner_mem hG ha) _ (owner_mem hG hm) (hG.lic _ he) h hh
        obtain ⟨h', hh', hc, w'⟩ := ih hm g hg
        exact ⟨h', hh', hc, .cons (mem_edges.2 ⟨_, he, h, hh, g, hg, hl, rfl⟩) w'⟩
    obtain ⟨⟨_, he⟩, -⟩ := walk_ends w h1
    have ha := (hG.edges _ he).1
    obtain ⟨h, hh⟩ := M.over_ne hG ha
    obtain ⟨h', hh', hc, w'⟩ := key w ha h hh
    exact ⟨_, _, (M.copy_spec hG ha hh).2.1, (M.copy_spec hG hc hh').2.1, w'⟩

theorem jointConservative : JointConservative K :=
  (jointConservative_iff_lift K).2 fun _ hG => ⟨_, M.lift_completes hG, M.lift_agree hG⟩

omit M in
theorem _root_.Cascade.Organization.Redescription.PortionCover.of_coarsening (K : Coarsening P Pc) {H : Comp}
    (hH : P.Completes H) : PortionCover P Pc Pc.refs H (K.coarsen H) id :=
  ⟨hH.edges, fun _ h => h, fun a h => ⟨a, h, rfl⟩, fun _ hx _ hb => (K.den_coarsen hH hb hx).symm,
    fun _ h => h, fun _ _ a h => ⟨a, rfl, h⟩⟩

omit M in
theorem lift_cover (M : MultiSection K fib [])
    (back : ∀ oa ∈ none :: Pc.holders.map some, ∀ oc ∈ none :: Pc.holders.map some, Pc.lic oa oc = true →
      ∀ h' ∈ over fib oc, ∃ h ∈ over fib oa, P.lic h h' = true) {G : Comp} (hG : Pc.Completes G) :
    PortionCover P Pc Pc.refs (lift P fib [] G) G (copyOf P) := by
  have hH := M.lift_completes hG
  have leaf : ∀ b ∈ (lift P fib [] G).leaves, ∃ a ∈ G.leaves, ∃ h ∈ over fib (G.owner a), b = copy P a h := by
    intro b hb
    simp only [lift, liftBy, List.map_nil, List.nil_append, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨a, ha, h, hh, rfl⟩ := hb
    exact ⟨a, ha, h, hh, rfl⟩
  refine ⟨hH.edges, fun b hb => ?_, fun a ha => ?_, fun x hx b hb => ?_, fun f hf => ?_, fun b hb a he => ?_⟩
  · obtain ⟨a, ha, h, hh, rfl⟩ := leaf b hb
    rwa [(M.copy_spec hG ha hh).2.1]
  · obtain ⟨h, hh⟩ := M.over_ne hG ha
    exact ⟨_, copy_mem ha hh, (M.copy_spec hG ha hh).2.1⟩
  · rw [← K.den_coarsen hH hb hx]
    obtain ⟨a, ha, h, hh, rfl⟩ := leaf b hb
    simp only [Pres.den, Coarsening.coarsen, lift, liftBy, copyOwner_copy, M.copy_spec hG ha hh]
  · obtain ⟨e, he, h, hh, h', hh', -, rfl⟩ := mem_edges.1 hf
    simpa [(M.copy_spec hG (hG.edges e he).1 hh).2.1, (M.copy_spec hG (hG.edges e he).2 hh').2.1] using he
  · obtain ⟨c, hc, h', hh', rfl⟩ := leaf b hb
    rw [(M.copy_spec hG hc hh').2.1] at he
    have ha := (hG.edges _ he).1
    obtain ⟨h, hh, hl⟩ := back _ (owner_mem hG ha) _ (owner_mem hG hc) (hG.lic _ he) h' hh'
    exact ⟨_, (M.copy_spec hG ha hh).2.1, mem_edges.2 ⟨_, he, h, hh, h', hh', hl, rfl⟩⟩

omit M in
theorem qField_eq (M : MultiSection K fib [])
    (back : ∀ oa ∈ none :: Pc.holders.map some, ∀ oc ∈ none :: Pc.holders.map some, Pc.lic oa oc = true →
      ∀ h' ∈ over fib oc, ∃ h ∈ over fib oa, P.lic h h' = true)
    {s t : QF} (hs : ∀ x ∈ s.names, x ∈ Pc.refs) (ht : ∀ x ∈ t.names, x ∈ Pc.refs) :
    qField P s t = qField Pc s t := by
  ext b
  constructor
  · rintro ⟨H, w, hH, h1, h2⟩
    have C := PortionCover.of_coarsening K hH
    exact ⟨_, w, K.coarsen_completes hH, (C.holds hH.edges w s hs).1 h1, (C.holds hH.edges w t ht).symm.trans h2⟩
  · rintro ⟨G, w, hG, h1, h2⟩
    have C := M.lift_cover back hG
    exact ⟨_, _, M.lift_completes hG, (C.holds hG.edges w s hs).2 h1, (C.holds hG.edges w t ht).trans h2⟩

end MultiSection

theorem MultiSection.ofSection {P Pc : Pres} {K : Coarsening P Pc} (S : Section K) :
    MultiSection K (fun o => [S.sec o]) S.extras where
  chosen o ho := ⟨by simp, by simpa using S.sec_holder o (Pc.mem_holders.1 ho)⟩
  extra h hh := (S.extras_holder h hh).1
  pres x hx hu := (S.pres x hx hu).imp_right fun ⟨y, hy, hyu, h⟩ =>
    ⟨y, hy, hyu, fun o ho hyo => ⟨_, by simp, h o (Pc.mem_holders.1 ho) hyo⟩⟩
  lic oa ha oc hc hl := by
    have hopt : ∀ oa ∈ none :: Pc.holders.map some, HolderOpt Pc oa := by
      rintro oa h o rfl
      exact Pc.mem_holders.1 (by simpa using h)
    have := S.lic oa oc (hopt _ ha) (hopt _ hc) hl
    cases oa <;> cases oc <;> simpa [over] using this
  kn e he := by
    obtain ⟨e', he', h1, h2⟩ := S.kn e he
    refine ⟨e', he', fun o ho o' ho' ⟨hx, hx', hl⟩ => ⟨_, by simp, _, by simp, h1 o (Pc.mem_holders.1 ho) hx,
      h2 o' (Pc.mem_holders.1 ho') hx', ?_⟩⟩
    refine S.lic (some o) (some o') ?_ ?_ hl
    · rintro _ ⟨⟩; exact Pc.mem_holders.1 ho
    · rintro _ ⟨⟩; exact Pc.mem_holders.1 ho'

theorem MultiSection.withoutSection :
    MultiSection _root_.Organization.Redescription.WithoutSection.K (fun o => [o]) [9] ∧
      (Section _root_.Organization.Redescription.WithoutSection.K → False) :=
  ⟨by decide, _root_.Organization.Redescription.WithoutSection.no_section⟩

/-! ## An extra that is also a coarse point

Coarse: open settled `2` and a point `9` of unsettled existence.  Fine: the same, with `9` settled.  A coarse completion
may already contain the leaf `9`, owned by `9`, and the extra `9` is given the same leaf. -/

namespace SettledPoints

def Pc : Pres := ⟨[2, 9], [], [2], [], [9], [], [], []⟩
def Pf : Pres := ⟨[2, 9], [], [2], [], [], [], [], []⟩

theorem wd : Pc.wellDeclared = true ∧ Pf.wellDeclared = true := by decide

def K : Coarsening Pf Pc := Coarsening.ofCheck id (by decide)

theorem multiSection : MultiSection K (fun o => [o]) [9] := by decide

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 2 ∨ o = 9 := by
  have hm := Pf.mem_refs_of_isHolder h
  simpa [Pf] using hm

theorem no_section : Section K → False := by
  intro Sc
  obtain ⟨hh, hc, -⟩ := Sc.sec_holder 2 (by decide)
  have hs : Sc.sec 2 = 2 := hc
  rcases Sc.pres 9 (by decide) (by decide) with ⟨h, hmem, h9⟩ | ⟨y, hy, hyu, hall⟩
  · obtain ⟨hhol, hnp⟩ := Sc.extras_holder h hmem
    rcases Pf_holder hhol with rfl | rfl
    · exact absurd h9 (by decide)
    · exact absurd hnp (by decide)
  · have hy2 : y = 2 := by
      simp only [Pc, List.mem_cons, List.not_mem_nil, or_false] at hy hyu
      omega
    subst hy2
    have := hall 2 (by decide) (by decide)
    rw [hs] at this
    exact absurd this (by decide)

end SettledPoints

end Cascade.Organization.Redescription
