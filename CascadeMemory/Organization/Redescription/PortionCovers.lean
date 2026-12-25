import CascadeMemory.Form.LeafClaim.PortionFormulas

/-!
# Claims carried by a projection of leaves

A projection of the leaves of one completion onto those of another carries every claim of the portion language, with
features and incidence, when it respects the named referents and the connections, and every connection into a leaf
lifts to one into each of its copies (`PortionCover.holds`).  Route answers alone need only that walks lift
(`ans_iff_of_walk_lift`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres
open _root_.Cascade.Form.LeafClaim.PortionFormulas (QF LVal Projection Incoming)

theorem ans_iff_of_walk_lift (P : Pres) {H G : Comp} (p : Nat → Nat)
    (hom : ∀ e ∈ H.E, (p e.1, p e.2) ∈ G.E)
    (own : ∀ e ∈ H.E, H.owner e.1 = G.owner (p e.1) ∧ H.owner e.2 = G.owner (p e.2))
    (lift : ∀ k a c, 1 ≤ k → Walk G.E k a c → ∃ b d, p b = a ∧ p d = c ∧ Walk H.E k b d)
    (S T : List Nat) (n : Nat) : P.Ans H S T n ↔ P.Ans G S T n := by
  have ends {k b d} (h1 : 1 ≤ k) (w : Walk H.E k b d) :
      H.owner b = G.owner (p b) ∧ H.owner d = G.owner (p d) :=
    let ⟨⟨_, hb⟩, ⟨_, hd⟩⟩ := walk_ends w h1
    ⟨(own _ hb).1, (own _ hd).2⟩
  unfold Pres.Ans RouteP Pres.den
  constructor
  · rintro ⟨b, d, k, hb, hd, h1, h2, w⟩
    rw [(ends h1 w).1] at hb
    rw [(ends h1 w).2] at hd
    exact ⟨p b, p d, k, hb, hd, h1, h2, w.map p hom⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain ⟨b, d, rfl, rfl, w'⟩ := lift k a c h1 w
    rw [← (ends h1 w').1] at ha
    rw [← (ends h1 w').2] at hc
    exact ⟨b, d, k, ha, hc, h1, h2, w'⟩

/-- `p` projects the leaves of `H` onto those of `G`, respecting the leaves of the referents in `V` and the
connections, and every connection into `p b` lifts to a connection into `b`. -/
structure PortionCover (P Pc : Pres) (V : List Nat) (H G : Comp) (p : Nat → Nat) : Prop where
  edges : ∀ e ∈ H.E, e.1 ∈ H.leaves ∧ e.2 ∈ H.leaves
  into : ∀ b ∈ H.leaves, p b ∈ G.leaves
  onto : ∀ a ∈ G.leaves, ∃ b ∈ H.leaves, p b = a
  den : ∀ x ∈ V, ∀ b ∈ H.leaves, P.den H x b ↔ Pc.den G x (p b)
  hom : ∀ e ∈ H.E, (p e.1, p e.2) ∈ G.E
  back : ∀ b ∈ H.leaves, ∀ a, (a, p b) ∈ G.E → ∃ b', p b' = a ∧ (b', b) ∈ H.E

namespace PortionCover
variable {P Pc : Pres} {V : List Nat} {H G : Comp} {p : Nat → Nat}

theorem walk (C : PortionCover P Pc V H G p) : ∀ {k a} {b : Nat}, b ∈ H.leaves → Walk G.E k a (p b) →
    ∃ b' ∈ H.leaves, p b' = a ∧ Walk H.E k b' b
  | 0, _, b, hb, w => by cases w; exact ⟨b, hb, rfl, .nil b⟩
  | k + 1, a, b, hb, w => by
    obtain ⟨m, w', he⟩ := w.unsnoc
    obtain ⟨m', rfl, he'⟩ := C.back b hb m he
    obtain ⟨b', hb', h, w''⟩ := C.walk (C.edges _ he').1 w'
    exact ⟨b', hb', h, w''.snoc he'⟩

theorem projection (C : PortionCover P Pc V H G p) : Projection P Pc V H G p := ⟨C.into, C.onto, C.den⟩

theorem incoming (C : PortionCover P Pc V H G p) : Incoming P Pc V H G p := by
  refine fun x hx b hb => ⟨?_, ?_⟩
  · rintro ⟨e, he, hd, rfl⟩
    exact ⟨_, C.hom e he, (C.den x hx _ (C.edges e he).1).1 hd, rfl⟩
  · rintro ⟨⟨a, _⟩, he, hd, rfl⟩
    obtain ⟨b', rfl, he'⟩ := C.back b hb a he
    exact ⟨_, he', (C.den x hx _ (C.edges _ he').1).2 hd, rfl⟩

theorem holds (C : PortionCover P Pc V H G p) (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (w : LVal) (t : QF)
    (hn : ∀ x ∈ t.names, x ∈ V) : t.holds P H (fun f b => w f (p b)) ↔ t.holds Pc G w := by
  refine C.projection.holds (fun _ _ _ => rfl) t (.inr fun S T n hS hT => ?_) (.inr C.incoming) hn
  simp only [Pres.Ans]
  rw [RouteP.restrict C.edges, RouteP.restrict hG]
  constructor
  · exact RouteP.map p C.hom (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨⟨x, hx, (C.den x (hS x hx) b hb).1 hd⟩, C.into b hb⟩)
      (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨⟨x, hx, (C.den x (hT x hx) b hb).1 hd⟩, C.into b hb⟩)
  · rintro ⟨a, c, k, ⟨⟨x, hx, hdx⟩, -⟩, ⟨⟨y, hy, hdy⟩, hc⟩, h1, h2, wk⟩
    obtain ⟨d, hd, rfl⟩ := C.onto c hc
    obtain ⟨b, hb, rfl, wk'⟩ := C.walk hd wk
    exact ⟨b, d, k, ⟨⟨x, hx, (C.den x (hS x hx) b hb).2 hdx⟩, hb⟩,
      ⟨⟨y, hy, (C.den y (hT y hy) d hd).2 hdy⟩, hd⟩, h1, h2, wk'⟩

end PortionCover
end Cascade.Organization.Redescription
