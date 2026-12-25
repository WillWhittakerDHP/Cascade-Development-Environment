import CascadeMemory.Abstraction.Bridges.BoundedMediation
import CascadeMemory.Form.Pres.DistanceProfile
import Organization.Redescription

/-!
# Mediation and directness under a change of referents

Mediation between two referents depends on the connections, on the leaves of the two referents and on which leaves
count as intermediaries. A coarsening of presentations keeps all three, so it preserves mediation within every bound
(`mediatedLe_coarsen`) and directness (`direct_coarsen`), with no condition on connectedness. If the coarsening has a
section, the lift of a coarse completion has the same mediated steps within every bound (`mediatedLe_lift`), and the two
families of completions give the same joint answers over all pairs and bounds (`mediatedLe_fields_equal`), whether the
intermediate leaf may be any leaf, must have an owner, or must lie in a given referent. A quotient of the graph
shortens routes and does not preserve the bounded question (`Cascade.Abstraction.Bridges.mediatedLe_not_reflected`).
Between two completions with the same leaves and connections, in which the two referents have the same leaves, a direct
step stops being direct exactly when a leaf that had no owner, inside a route between them that avoids both, gets one
(`not_direct_iff`); `direct_lost` is an instance, in which the leaf gets the added open referent `2` as its owner.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.Mediation

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen
open Cascade.Form.Pres (Direct)
open Abstraction.Bridges (StepIn RouteVia)
open Cascade.Form.Graph.Certificates.TranslatedObservation (NReach reflTransGen_iff_nreach)

/-- A connection to a leaf outside `x` and `y`. -/
def Inner (P : Pres) (G : Comp) (x y : ℕ) : ℕ → ℕ → Prop :=
  StepIn (fun a b => (a, b) ∈ G.E) {l | ¬ P.den G x l ∧ ¬ P.den G y l}

/-- A walk of at most `l` connections from a leaf of `x` to a leaf of `y`, outside `x` and `y` in between, passes in
between a leaf satisfying `M`. -/
def MediatedLe (P : Pres) (G : Comp) (x y : ℕ) (M : ℕ → Prop) (l : ℕ) : Prop :=
  ∃ a b d c, P.den G x a ∧ P.den G y c ∧ M b ∧ ¬ P.den G x b ∧ ¬ P.den G y b ∧
    ∃ m n, m + n < l ∧ NReach (Inner P G x y) m a b ∧ NReach (Inner P G x y) n b d ∧ (d, c) ∈ G.E

variable {P Q : Pres} {G H : Comp} {x y : ℕ} {M N : ℕ → Prop} {l : ℕ}

theorem direct_iff : Direct P G x y ↔
    P.Realizes G (x, y) ∧ ¬ ∃ l, MediatedLe P G x y (fun b => ∃ z ∈ P.refs, P.den G z b) l := by
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨a, b, c, ha, hc, hM, hx, hy, h₁, h₂⟩
    obtain rfl | ⟨d, h, hd⟩ := h₂
    · exact absurd hc hy
    obtain rfl | ⟨e, h', he⟩ := h₁
    · exact absurd ha hx
    obtain ⟨m, hm⟩ := reflTransGen_iff_nreach.1 (h'.tail ⟨he, hx, hy⟩)
    obtain ⟨n, hn⟩ := reflTransGen_iff_nreach.1 h
    exact ⟨_, a, b, d, c, ha, hc, hM, hx, hy, m, n, Nat.lt_succ_self _, hm, hn, hd⟩
  · rintro ⟨_, a, b, d, c, ha, hc, hM, hx, hy, m, n, -, hm, hn, hd⟩
    refine ⟨a, b, c, ha, hc, hM, hx, hy, ?_, .inr ⟨d, reflTransGen_iff_nreach.2 ⟨n, hn⟩, hd⟩⟩
    obtain h | ⟨e, h, he⟩ := (reflTransGen_iff_nreach.2 ⟨m, hm⟩).cases_tail
    exacts [.inl h.symm, .inr ⟨e, h, he.1⟩]

theorem mediatedLe_congr (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (hE : H.E = G.E)
    (hx : ∀ a ∈ G.leaves, Q.den H x a ↔ P.den G x a) (hy : ∀ a ∈ G.leaves, Q.den H y a ↔ P.den G y a)
    (hM : ∀ a ∈ G.leaves, M a ↔ N a) : MediatedLe Q H x y M l ↔ MediatedLe P G x y N l := by
  have hI : Inner Q H x y = Inner P G x y := by
    funext a b
    simp only [Inner, StepIn, hE, Set.mem_setOf_eq, eq_iff_iff]
    exact and_congr_right fun h => by rw [hx _ (hG _ h).2, hy _ (hG _ h).2]
  have leaf {m a b} (h : NReach (Inner P G x y) m a b) (hab : a ≠ b) : a ∈ G.leaves ∧ b ∈ G.leaves := by
    have h := reflTransGen_iff_nreach.2 ⟨m, h⟩
    obtain rfl | ⟨_, h₁, -⟩ := h.cases_head
    · exact absurd rfl hab
    obtain rfl | ⟨_, -, h₂⟩ := h.cases_tail
    · exact absurd rfl hab
    exact ⟨(hG _ h₁.1).1, (hG _ h₂.1).2⟩
  simp only [MediatedLe, hI, hE]
  constructor
  all_goals
    rintro ⟨a, b, d, c, ha, hc, hb, hbx, hby, m, n, hl, hm, hn, hd⟩
    obtain ⟨la, lb⟩ := leaf hm (by rintro rfl; exact hbx ha)
    have lc := (hG _ hd).2
    refine ⟨a, b, d, c, ?_, ?_, ?_, ?_, ?_, m, n, hl, hm, hn, hd⟩ <;> simp_all

theorem declared_iff (hG : P.Completes G) {b : ℕ} (hb : b ∈ G.leaves) :
    (∃ z ∈ P.refs, P.den G z b) ↔ G.owner b ≠ none := by
  constructor
  · rintro ⟨z, -, o, ho, -⟩; simp [ho]
  · intro h
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 h
    exact ⟨o, P.mem_refs_of_isHolder (hG.own b hb o ho).1, o, ho, P.self_mem_ups o⟩

theorem mediatedLe_coarsen (K : Coarsening P Q) (hG : P.Completes G) (hx : x ∈ Q.refs) (hy : y ∈ Q.refs)
    (hM : ∀ b ∈ G.leaves, M b ↔ N b) : MediatedLe Q (K.coarsen G) x y M l ↔ MediatedLe P G x y N l :=
  mediatedLe_congr hG.edges rfl (fun _ h => K.den_coarsen hG h hx) (fun _ h => K.den_coarsen hG h hy) hM

theorem mediatedLe_lift {K : Coarsening P Q} (S : Section K) (hG : Q.Completes G) (hx : x ∈ Q.refs) (hy : y ∈ Q.refs)
    (hM : ∀ b ∈ G.leaves, M b ↔ N b) : MediatedLe P (S.lift G) x y M l ↔ MediatedLe Q G x y N l := by
  have h {z} (hz : z ∈ Q.refs) (a) (ha : a ∈ G.leaves) : P.den (S.lift G) z a ↔ Q.den G z a := by
    rw [← K.den_coarsen (S.lift_completes hG) (List.mem_append_right _ ha) hz]
    simp only [den, S.coarsen_lift_owner hG ha]
  exact mediatedLe_congr hG.edges rfl (h hx) (h hy) hM

theorem mediatedLe_fields_equal {K : Coarsening P Q} (S : Section K) {T U : Option ℕ → Prop}
    (hT : ∀ o, HolderOpt P o → (T (o.map K.cmap) ↔ U o)) :
    {f : {z // z ∈ Q.refs} → {z // z ∈ Q.refs} → ℕ → Prop | ∃ G, Q.Completes G ∧
      ∀ x y l, f x y l ↔ MediatedLe Q G x.1 y.1 (fun b => T (G.owner b)) l} =
    {f | ∃ H, P.Completes H ∧ ∀ x y l, f x y l ↔ MediatedLe P H x.1 y.1 (fun b => U (H.owner b)) l} := by
  ext f
  constructor
  · rintro ⟨G, hG, hf⟩
    have hL := S.lift_completes hG
    refine ⟨S.lift G, hL, fun x y l => (hf x y l).trans (mediatedLe_lift S hG x.2 y.2 fun b hb => ?_).symm⟩
    rw [← hT _ fun o ho => (hL.own b (List.mem_append_right _ hb) o ho).1, ← S.coarsen_lift_owner hG hb]
    rfl
  · rintro ⟨H, hH, hf⟩
    exact ⟨K.coarsen H, K.coarsen_completes hH, fun x y l => (hf x y l).trans
      (mediatedLe_coarsen K hH x.2 y.2 fun b hb => hT _ fun o ho => (hH.own b hb o ho).1).symm⟩

theorem realizes_congr (hG : P.Completes G) (hE : H.E = G.E) (hx : ∀ a ∈ G.leaves, Q.den H x a ↔ P.den G x a)
    (hy : ∀ a ∈ G.leaves, Q.den H y a ↔ P.den G y a) : Q.Realizes H (x, y) ↔ P.Realizes G (x, y) := by
  simp only [Realizes, hE]
  exact exists_congr fun e => and_congr_right fun h => by rw [hx _ (hG.edges e h).1, hy _ (hG.edges e h).2]

theorem direct_coarsen (K : Coarsening P Q) (hG : P.Completes G) (hx : x ∈ Q.refs) (hy : y ∈ Q.refs) :
    Direct Q (K.coarsen G) x y ↔ Direct P G x y := by
  rw [direct_iff, direct_iff, realizes_congr (H := K.coarsen G) hG rfl (fun _ h => K.den_coarsen hG h hx)
    (fun _ h => K.den_coarsen hG h hy)]
  refine and_congr_right fun _ => not_congr (exists_congr fun l => mediatedLe_coarsen K hG hx hy fun b hb => ?_)
  rw [declared_iff (K.coarsen_completes hG) hb, declared_iff hG hb]
  simp [Coarsening.coarsen]

theorem not_direct_iff (hG : P.Completes G) (hH : Q.Completes H) (hL : H.leaves = G.leaves) (hE : H.E = G.E)
    (hx : ∀ a ∈ G.leaves, Q.den H x a ↔ P.den G x a) (hy : ∀ a ∈ G.leaves, Q.den H y a ↔ P.den G y a)
    (h : Direct P G x y) :
    ¬ Direct Q H x y ↔ ∃ l, MediatedLe P G x y (fun b => G.owner b = none ∧ H.owner b ≠ none) l := by
  rw [direct_iff] at h
  simp only [direct_iff, realizes_congr hG hE hx hy, h.1, true_and, not_not]
  refine exists_congr fun l => (mediatedLe_congr hG.edges hE hx hy
    fun b hb => declared_iff hH (hL ▸ hb)).trans ⟨?_, ?_⟩
  · rintro ⟨a, b, d, c, ha, hc, hb, r⟩
    refine ⟨a, b, d, c, ha, hc, ⟨by_contra fun hn => h.2 ⟨l, ?_⟩, hb⟩, r⟩
    exact (mediatedLe_congr hG.edges rfl (fun _ _ => .rfl) (fun _ _ => .rfl) fun b hb => declared_iff hG hb).2
      ⟨a, b, d, c, ha, hc, hn, r⟩
  · rintro ⟨a, b, d, c, ha, hc, hb, r⟩
    exact ⟨a, b, d, c, ha, hc, hb.2, r⟩

theorem direct_lost :
    let P : Pres := ⟨[1, 3], [], [], [], [], [], [], []⟩
    let Q : Pres := ⟨[1, 2, 3], [], [2], [], [], [], [], []⟩
    let G (o : Option ℕ) : Comp := ⟨[1, 3, 7], fun a => if a = 7 then o else some a, [(1, 3), (1, 7), (7, 3)]⟩
    P.Completes (G none) ∧ Q.Completes (G (some 2)) ∧ Direct P (G none) 1 3 ∧ ¬ Direct Q (G (some 2)) 1 3 ∧
      IsEmpty (Coarsening P Q) ∧ IsEmpty (Coarsening Q P) := by
  intro P Q G
  have hP : P.Completes (G none) := (P.completesB_iff _).1 (by decide)
  refine ⟨hP, (Q.completesB_iff _).1 (by decide), direct_iff.2 ⟨?_, ?_⟩, fun h => h.2 ?_,
    ⟨fun K => absurd (K.pres 2 (by decide) (by decide)).1 (by decide)⟩, ⟨fun K => ?_⟩⟩
  · simp only [Realizes, ← denB_iff]; decide
  · rintro ⟨l, a, b, d, c, -, -, ⟨z, hz, o, ho, h⟩, hx, hy, -⟩
    have hb : b ≠ 7 := by rintro rfl; simp [G] at ho
    have hu : ∀ o, P.ups o = [o] := fun o => by simp [ups, upsF, parentOf, P]
    simp only [den, hu, G, hb, if_false] at *
    simp_all [P]
    omega
  · simp only [← denB_iff]
    exact ⟨1, 7, 3, by decide, by decide, by decide, by decide, by decide, .inr ⟨1, .refl, by decide⟩,
      .inr ⟨7, .refl, by decide⟩⟩
  · have h := K.holder 2 (by decide)
    generalize K.cmap 2 = c at h
    have hc : c = 1 ∨ c = 3 := by simpa [P] using Pres.mem_refs_of_isHolder _ h.1
    rcases hc with rfl | rfl <;> exact absurd (h.2 (by decide)).2 (by decide)

end Cascade.Organization.Redescription.Mediation
