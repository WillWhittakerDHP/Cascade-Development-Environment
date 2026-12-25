import CascadeMemory.Organization.Redescription.MultiSection
import CascadeMemory.Organization.Redescription.PointSplit

/-!
# Subdividing referents, points included

A `Coarsening` fixes the points, so it does not cover the subdivision of a point.  Finitely many conditions on the
declarations (`Subdivides`), with closed boundaries, exclusions and known connections, relate every completion of a
presentation to one of its subdivision and conversely, by a projection of leaves that keeps referents and has the coarse
connections as its image (`Subdivides.exists_projects`).  For the point split of `PointSplit.Model` one numbering of the
leaves serves all completions (`PointSplit.Model.exists_projects`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres
open PointSplit.Model (endpointImage)

/-- `p` projects the leaves of `H` onto those of `G` and the connections onto the connections, and the leaves of a
coarse referent `x` are those over which the leaves of `ν x` lie.  A connection need not lift to a given leaf above its
end. -/
structure Projects (P Pc : Pres) (ν : Nat → Nat) (H G : Comp) (p : Nat → Nat) : Prop where
  leaves : ∀ a, a ∈ G.leaves ↔ ∃ b ∈ H.leaves, p b = a
  edges : ∀ e, e ∈ G.E ↔ ∃ f ∈ H.E, endpointImage p f = e
  den : ∀ x ∈ Pc.refs, ∀ b ∈ H.leaves, P.den H (ν x) b ↔ Pc.den G x (p b)

/-- `ν` names the coarse referents at the fine grain, `κ` sends each fine holder to a coarse one, possibly several to
one point, and `fib o` lists fine holders chosen over `o`.  The first four conditions send fine completions down;
`holder` with the last four sends coarse completions up. -/
structure Subdivides (P Pc : Pres) (ν κ : Nat → Nat) (fib : Nat → List Nat) : Prop where
  holder : ∀ h ∈ P.holders, Pc.isHolder (κ h) = true ∧ ∀ x ∈ Pc.refs, x ∈ Pc.ups (κ h) ↔ ν x ∈ P.ups h
  pres : ∀ x ∈ Pc.refs, x ∉ Pc.unsettled → ν x ∈ P.refs ∧ ν x ∉ P.unsettled
  lic : ∀ oa ∈ none :: P.holders.map some, ∀ oc ∈ none :: P.holders.map some, P.lic oa oc = true →
    Pc.lic (oa.map κ) (oc.map κ) = true
  kn : ∀ e ∈ Pc.known, (ν e.1, ν e.2) ∈ P.known ∧ e.1 ∈ Pc.refs ∧ e.2 ∈ Pc.refs
  chosen : ∀ o ∈ Pc.holders, fib o ≠ [] ∧ ∀ h ∈ fib o,
    P.isHolder h = true ∧ κ h = o ∧ (P.isPoint h = true → Pc.isPoint o = true)
  pres_up : ∀ x ∈ P.refs, x ∉ P.unsettled →
    ∃ y ∈ Pc.refs, y ∉ Pc.unsettled ∧ ∀ o ∈ Pc.holders, y ∈ Pc.ups o → ∃ h ∈ fib o, x ∈ P.ups h
  lic_up : ∀ oa ∈ none :: Pc.holders.map some, ∀ oc ∈ none :: Pc.holders.map some, Pc.lic oa oc = true →
    ∃ h ∈ over fib oa, ∃ h' ∈ over fib oc, P.lic h h' = true
  kn_up : ∀ e ∈ P.known, ∃ e' ∈ Pc.known, ∀ o ∈ Pc.holders, ∀ o' ∈ Pc.holders,
    e'.1 ∈ Pc.ups o ∧ e'.2 ∈ Pc.ups o' ∧ Pc.lic (some o) (some o') = true →
      ∃ h ∈ fib o, ∃ h' ∈ fib o', e.1 ∈ P.ups h ∧ e.2 ∈ P.ups h' ∧ P.lic (some h) (some h') = true

namespace Subdivides
variable {P Pc : Pres} {ν κ : Nat → Nat} {fib : Nat → List Nat} (S : Subdivides P Pc ν κ fib)
include S

theorem exists_image {H : Comp} (hH : P.Completes H) {p : Nat → Nat}
    (hp : ∀ b ∈ H.leaves, ∀ b' ∈ H.leaves, p b = p b' → (H.owner b).map κ = (H.owner b').map κ)
    (hpt : ∀ b ∈ H.leaves, ∀ o, H.owner b = some o → Pc.isPoint (κ o) = true → p b = κ o) :
    ∃ G, Pc.Completes G ∧ Projects P Pc ν H G p := by
  classical
  obtain ⟨own, key⟩ : ∃ own : Nat → Option Nat, ∀ b ∈ H.leaves, own (p b) = (H.owner b).map κ :=
    ⟨fun a => if h : ∃ b ∈ H.leaves, p b = a then (H.owner h.choose).map κ else none, fun b hb => by
      have h : ∃ b' ∈ H.leaves, p b' = p b := ⟨b, hb, rfl⟩
      simp only [dif_pos h]
      exact hp _ h.choose_spec.1 _ hb h.choose_spec.2⟩
  let G : Comp := ⟨H.leaves.map p, own, H.E.map (endpointImage p)⟩
  have den : ∀ x ∈ Pc.refs, ∀ b ∈ H.leaves, P.den H (ν x) b ↔ Pc.den G x (p b) := fun x hx b hb => by
    simp only [Pres.den, G, key b hb, Option.map_eq_some_iff]
    constructor
    · rintro ⟨o, ho, h⟩
      exact ⟨_, ⟨o, ho, rfl⟩, ((S.holder o (P.mem_holders.2 (hH.own b hb o ho).1)).2 x hx).2 h⟩
    · rintro ⟨_, ⟨o, ho, rfl⟩, h⟩
      exact ⟨o, ho, ((S.holder o (P.mem_holders.2 (hH.own b hb o ho).1)).2 x hx).1 h⟩
  refine ⟨G, ⟨?_, ?_, fun x hx hu => ?_, ?_, fun e he => ?_⟩, by simp [G], by simp [G], den⟩
  · simp only [G, List.forall_mem_map]
    exact fun e he => ⟨List.mem_map_of_mem (hH.edges e he).1, List.mem_map_of_mem (hH.edges e he).2⟩
  · simp only [G, List.forall_mem_map]
    intro b hb o ho
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.1 (key b hb ▸ ho)
    exact ⟨(S.holder h (P.mem_holders.2 (hH.own b hb h hh).1)).1, hpt b hb h hh⟩
  · obtain ⟨b, hb, hd⟩ := hH.pres _ (S.pres x hx hu).1 (S.pres x hx hu).2
    exact ⟨p b, List.mem_map_of_mem hb, (den x hx b hb).1 hd⟩
  · simp only [G, List.forall_mem_map]
    intro e he
    simp only [endpointImage, key _ (hH.edges e he).1, key _ (hH.edges e he).2]
    exact S.lic _ (MultiSection.owner_mem hH (hH.edges e he).1) _ (MultiSection.owner_mem hH (hH.edges e he).2)
      (hH.lic e he)
  · obtain ⟨hk, h1, h2⟩ := S.kn e he
    obtain ⟨f, hf, d1, d2⟩ := hH.kn _ hk
    exact ⟨_, List.mem_map_of_mem hf, (den _ h1 _ (hH.edges f hf).1).1 d1, (den _ h2 _ (hH.edges f hf).2).1 d2⟩

theorem exists_lift {G : Comp} (hG : Pc.Completes G) {p : Nat → Nat} {copy : Nat → Option Nat → Nat}
    {own : Nat → Option Nat} (hc : ∀ a ∈ G.leaves, ∀ h ∈ over fib (G.owner a), own (copy a h) = h ∧
      p (copy a h) = a ∧ ∀ o, h = some o → P.isPoint o = true → copy a h = o) :
    ∃ H, P.Completes H ∧ Projects P Pc ν H G p := by
  have leaf : ∀ b, b ∈ (liftBy P fib [] copy own G).leaves ↔
      ∃ a ∈ G.leaves, ∃ h ∈ over fib (G.owner a), copy a h = b := by
    simp [liftBy]
  have spec : ∀ a ∈ G.leaves, ∀ h ∈ over fib (G.owner a), h.map κ = G.owner a ∧ ∀ o, h = some o → P.isHolder o = true :=
    fun a ha h hh => by
      cases ho : G.owner a with
      | none => simp_all [over]
      | some o =>
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (show h ∈ (fib o).map some by simpa [ho, over] using hh)
        have := (S.chosen o (Pc.mem_holders.2 (hG.own a ha o ho).1)).2 g hg
        exact ⟨by simp [this.2.1], by rintro _ ⟨⟩; exact this.1⟩
  refine ⟨liftBy P fib [] copy own G, liftBy_completes (fun o ho h hh => ((S.chosen o ho).2 h hh).1) (by simp)
      (fun x hx hu => .inr (S.pres_up x hx hu)) S.kn_up hG (by simp)
      fun a ha h hh => ⟨(hc a ha h hh).1, (hc a ha h hh).2.2⟩,
    fun a => ⟨fun ha => ?_, ?_⟩, fun e => ⟨fun he => ?_, ?_⟩, fun x hx b hb => ?_⟩
  · obtain ⟨h, hh⟩ : ∃ h, h ∈ over fib (G.owner a) := by
      cases h : G.owner a with
      | none => exact ⟨none, by simp [over]⟩
      | some o =>
        obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (S.chosen o (Pc.mem_holders.2 (hG.own a ha o h).1)).1
        exact ⟨some g, List.mem_map_of_mem hg⟩
    exact ⟨_, (leaf _).2 ⟨a, ha, h, hh, rfl⟩, (hc a ha h hh).2.1⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, h, hh, rfl⟩ := (leaf b).1 hb
    rwa [(hc a ha h hh).2.1]
  · have hm := hG.edges e he
    obtain ⟨h, hh, h', hh', hl⟩ :=
      S.lic_up _ (MultiSection.owner_mem hG hm.1) _ (MultiSection.owner_mem hG hm.2) (hG.lic e he)
    exact ⟨_, mem_edges_liftBy.2 ⟨e, he, h, hh, h', hh', hl, rfl⟩,
      Prod.ext (hc _ hm.1 h hh).2.1 (hc _ hm.2 h' hh').2.1⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨e, he, h, hh, h', hh', -, rfl⟩ := mem_edges_liftBy.1 hf
    have hm := hG.edges e he
    simpa [endpointImage, (hc _ hm.1 h hh).2.1, (hc _ hm.2 h' hh').2.1] using he
  · obtain ⟨a, ha, h, hh, rfl⟩ := (leaf b).1 hb
    obtain ⟨c1, c2, -⟩ := hc a ha h hh
    obtain ⟨s1, s2⟩ := spec a ha h hh
    simp only [Pres.den, liftBy, c1, c2, ← s1]
    cases h with
    | none => simp
    | some h => simpa using ((S.holder h (P.mem_holders.2 (s2 h rfl))).2 x hx).symm

theorem exists_projects : (∀ H, P.Completes H → ∃ G p, Pc.Completes G ∧ Projects P Pc ν H G p) ∧
    ∀ G, Pc.Completes G → ∃ H p, P.Completes H ∧ Projects P Pc ν H G p := by
  constructor
  · intro H hH
    let N := Pc.refs.sum + 1
    have lt : ∀ o, Pc.isPoint o = true → o < N := fun o h => MultiSection.point_lt h
    let p : Nat → Nat := fun b => match H.owner b with
      | none => b + N
      | some o => if Pc.isPoint (κ o) = true then κ o else b + N
    obtain ⟨G, hG⟩ := S.exists_image hH (p := p) (fun b _ b' _ h => by
      simp only [p] at h
      cases ho : H.owner b <;> cases ho' : H.owner b' <;> simp only [ho, ho'] at h ⊢ <;> grind) (by
      intro b _ o ho hp
      simp [p, ho, hp])
    exact ⟨G, p, hG⟩
  · intro G hG
    let p : Nat → Nat := fun b => if b < P.refs.sum + 1 then κ b else MultiSection.copyOf P b
    have hn : ∀ n, ¬ P.refs.sum + 1 + n < P.refs.sum + 1 := by omega
    obtain ⟨H, hH⟩ := S.exists_lift hG (p := p) (copy := MultiSection.copy P) (own := MultiSection.copyOwner P)
      fun a ha h hh => by
        refine ⟨MultiSection.copyOwner_copy P a h, ?_, by rintro o rfl hp; simp [MultiSection.copy, hp]⟩
        cases h with
        | none => simp [p, MultiSection.copy, MultiSection.copyOf, hn]
        | some g =>
          by_cases hp : P.isPoint g = true
          · cases ho : G.owner a with
            | none => simp [ho, over] at hh
            | some o =>
              obtain ⟨h1, h2, h3⟩ := (S.chosen o (Pc.mem_holders.2 (hG.own a ha o ho).1)).2 g
                (by simpa [ho, over] using hh)
              simp [p, MultiSection.copy, hp, MultiSection.point_lt hp, h2, (hG.own a ha o ho).2 (h3 hp)]
          · simp [p, MultiSection.copy, MultiSection.copyOf, hp, hn]
    exact ⟨H, p, hH⟩

end Subdivides

namespace PointSplit.Model

/-- The coarse point `1` is the fine whole `3`. -/
def refine (x : Nat) : Nat := if x = 1 then 3 else x

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
theorem subdivides : Subdivides fine coarse refine project fun o => if o = 1 then [1, 2] else [o] := by
  constructor <;> decide

theorem owner_eq {P : Pres} (hs : P.struct = true) (hp : ∀ h ∈ P.holders, P.isPoint h = true ∧ h ∉ P.unsettled)
    {G : Comp} (hG : P.Completes G) {b : Nat} (hb : b ∈ G.leaves) :
    G.owner b = if b ∈ P.holders then some b else none := by
  have eq {o : Nat} (ho : G.owner b = some o) : o ∈ P.holders ∧ b = o :=
    have h := P.mem_holders.2 (hG.own b hb o ho).1
    ⟨h, (hG.own b hb o ho).2 (hp o h).1⟩
  split
  next h =>
    obtain ⟨a, ha, hd⟩ := hG.pres b (P.mem_refs_of_isHolder (P.mem_holders.1 h)) (hp b h).2
    obtain rfl := P.point_leaf hs hG (hp b h).1 ha hd
    obtain ⟨o, ho, -⟩ := hd
    rw [ho, ← (eq ho).2]
  next h =>
    cases ho : G.owner b with
    | none => rfl
    | some o => exact absurd ((eq ho).2 ▸ (eq ho).1) h

theorem exists_projects :
    (∀ H, fine.Completes H → ∃ G, coarse.Completes G ∧ Projects fine coarse refine H G project) ∧
      ∀ G, coarse.Completes G → ∃ H, fine.Completes H ∧ Projects fine coarse refine H G project := by
  constructor
  · intro H hH
    have own {b : Nat} (hb : b ∈ H.leaves) := owner_eq (by decide) (by decide) hH hb
    rw [show fine.holders = [0, 1, 2] by decide] at own
    refine subdivides.exists_image hH (fun b hb b' hb' h => ?_) fun b hb o ho _ => ?_
    · rw [own hb, own hb']
      rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;> simp_all [project]
    · rw [own hb] at ho
      grind
  · intro G hG
    refine subdivides.exists_lift hG (copy := fun a h => h.getD (a + 1))
      (own := fun b => if b < 3 then some b else none) fun a ha h hh => ?_
    rw [owner_eq (by decide) (by decide) hG ha, show coarse.holders = [0, 1] by decide] at hh
    rcases a with _ | _ | a <;> simp [over] at hh <;> rcases hh with rfl | rfl <;> simp [project]

end PointSplit.Model
end Cascade.Organization.Redescription
