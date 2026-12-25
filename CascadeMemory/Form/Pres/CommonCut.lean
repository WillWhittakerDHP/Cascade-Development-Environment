import Form.Pres

/-!
# One cut for every completion

The top, into which every completion maps, is itself a completion whenever there is one (`Form.Pres.top_completes`), and
it alone decides whether some completion has a path from `S` to `T`, length zero included (`exists_reach_iff_top`).
Every cut in the top pulls back to a cut in every completion (`IsCut.toTop`), so if the top has no path, one set of its
leaves certifies this for all of them (`exists_common_cut`).  When no holder lies both in `S` and in `T`, paths of
length zero do not matter (`reach_iff_ans`).

When some connections may only be present under a joint condition, their union need not be a member of the family
(`Cascade.Form.Graph.Certificates.CutsAndBundles.B4_no_allowed_contains_walk`),
and a common cut exists only if that union has no path (`Cascade.Form.Graph.Certificates.CutsAndBundles.fixed_cut_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

/-- A path of any length, zero included, from a leaf of some referent in `S` to a leaf of some referent in `T`. -/
def Reach (P : Pres) (G : Comp) (S T : List ℕ) : Prop :=
  ∃ a ∈ G.leaves, ∃ c ∈ G.leaves, (∃ x ∈ S, P.den G x a) ∧ (∃ y ∈ T, P.den G y c) ∧ ∃ k, Walk G.E k a c

/-- A set closed under the connections of `G` that contains every leaf of a referent in `S` and no leaf of a referent
in `T`. -/
def IsCut (P : Pres) (G : Comp) (S T : List ℕ) (C : Set ℕ) : Prop :=
  (∀ e ∈ G.E, e.1 ∈ C → e.2 ∈ C) ∧
    ∀ a ∈ G.leaves, ((∃ x ∈ S, P.den G x a) → a ∈ C) ∧ ((∃ y ∈ T, P.den G y a) → a ∉ C)

variable {P : Pres} {G : Comp} {S T : List ℕ}

theorem reach_iff_ans (hG : P.Completes G)
    (h : ∀ o ∈ P.holders, (∃ x ∈ S, x ∈ P.ups o) → ¬ ∃ y ∈ T, y ∈ P.ups o) :
    Reach P G S T ↔ ∃ ℓ, P.Ans G S T ℓ := by
  constructor
  · rintro ⟨a, ha, c, -, hS, hT, k, w⟩
    refine ⟨k, a, c, k, hS, hT, Nat.pos_of_ne_zero ?_, le_rfl, w⟩
    rintro rfl
    cases w
    obtain ⟨x, hx, o, ho, hxo⟩ := hS
    obtain ⟨y, hy, o', ho', hyo⟩ := hT
    cases ho.symm.trans ho'
    exact h o (P.mem_holders.2 (hG.own a ha o ho).1) ⟨x, hx, hxo⟩ ⟨y, hy, hyo⟩
  · rintro ⟨ℓ, h⟩
    obtain ⟨a, c, k, ⟨hS, ha⟩, ⟨hT, hc⟩, -, -, w⟩ := (P.RouteP_leaves hG).1 h
    exact ⟨a, ha, c, hc, hS, hT, k, w⟩

theorem not_reach_iff_exists_cut (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) :
    ¬ Reach P G S T ↔ ∃ C ⊆ {a | a ∈ G.leaves}, IsCut P G S T C := by
  constructor
  · intro h
    refine ⟨{c | c ∈ G.leaves ∧ ∃ a ∈ G.leaves, (∃ x ∈ S, P.den G x a) ∧ ∃ k, Walk G.E k a c}, fun _ hc => hc.1,
      fun e he ⟨_, a, ha, hS, k, w⟩ => ⟨(hE e he).2, a, ha, hS, _, w.snoc he⟩,
      fun _ ha => ⟨fun hS => ⟨ha, _, ha, hS, 0, .nil _⟩, fun hT ⟨_, b, hb, hS, w⟩ => h ⟨b, hb, _, ha, hS, hT, w⟩⟩⟩
  · rintro ⟨C, -, hC, hl⟩ ⟨a, ha, c, hc, hS, hT, k, w⟩
    refine (hl c hc).2 hT ?_
    have := (hl a ha).1 hS
    clear hS hT ha hc
    induction w with
    | nil => exact this
    | cons he _ ih => exact ih (hC _ he this)

theorem IsCut.toTop {C : Set ℕ} (hC : IsCut P P.top S T C) (hG : P.Completes G) :
    IsCut P G S T (P.toTop G ⁻¹' C) :=
  ⟨fun _ he => hC.1 _ (P.toTop_edge hG he), fun _ ha =>
    ⟨fun ⟨x, hx, hd⟩ => (hC.2 _ (P.toTop_spec hG ha).1).1 ⟨x, hx, P.toTop_den hG ha hd⟩,
      fun ⟨y, hy, hd⟩ => (hC.2 _ (P.toTop_spec hG ha).1).2 ⟨y, hy, P.toTop_den hG ha hd⟩⟩⟩

theorem exists_common_cut (h : ¬ Reach P P.top S T) : ∃ C ⊆ {a | a ∈ P.topLeaves},
    IsCut P P.top S T C ∧ ∀ G, P.Completes G → IsCut P G S T (P.toTop G ⁻¹' C) :=
  have ⟨C, hs, hC⟩ := (not_reach_iff_exists_cut P.top_edges).1 h
  ⟨C, hs, hC, fun _ hG => hC.toTop hG⟩

theorem exists_reach_iff_top : (∃ G, P.Completes G ∧ Reach P G S T) ↔
    P.presOK = true ∧ P.knownOK = true ∧ Reach P P.top S T := by
  constructor
  · rintro ⟨G, hG, h⟩
    obtain ⟨h1, h2⟩ := P.nonempty_iff.1 ⟨G, hG⟩
    obtain ⟨a, ha, c, hc, ⟨x, hx, hS⟩, ⟨y, hy, hT⟩, k, w⟩ := h
    exact ⟨h1, h2, _, (P.toTop_spec hG ha).1, _, (P.toTop_spec hG hc).1, ⟨x, hx, P.toTop_den hG ha hS⟩,
      ⟨y, hy, P.toTop_den hG hc hT⟩, k, w.map (P.toTop G) fun _ he => P.toTop_edge hG he⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨_, P.top_completes h1 h2, h⟩

end Cascade.Form.Pres
