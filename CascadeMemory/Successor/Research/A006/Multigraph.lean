import Research.A006.Examples

/-!
# A006 (D): labelled (multigraph) quotient — no uniqueness clause

Keep the crossings: a coarse step `b ⟶ c` is labelled by a fine edge `p — q` with
`f p = b`, `f q = c`. The fine edge `e` is a *labelled-quotient bridge* if `f u` cannot reach
`f v` by coarse steps labelled by fine edges other than `e`.
-/

namespace A006

open Relation

universe u w
variable {V : Type u} {β : Type w}

/-- Coarse steps labelled by fine edges other than `e` (in-block edges give harmless loops). -/
def LabStep (G : SimpleGraph V) (f : V → β) (e : Sym2 V) (b c : β) : Prop :=
  ∃ p q, f p = b ∧ f q = c ∧ G.Adj p q ∧ s(p, q) ≠ e

/-- (D) With all blocks connected and `f u ≠ f v`, the fine edge is a bridge iff it is a bridge
of the labelled quotient. Direction `←` (labelled bridge ⇒ bridge) uses no hypothesis at all
beyond the statement; `→` uses block connectivity and `f u ≠ f v`. -/
theorem isBridge_iff_labelled {G : SimpleGraph V} {f : V → β} {u v : V}
    (hne : f u ≠ f v) (hall : ∀ b, BlockStrong G.Adj f b) :
    G.IsBridge s(u, v) ↔ ¬ ReflTransGen (LabStep G f s(u, v)) (f u) (f v) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · -- bridge ⇒ labelled bridge
    intro hb hl
    apply hb
    have hin : ∀ b p q, ReflTransGen (InBlock G.Adj f b) p q →
        ReflTransGen (G.deleteEdges {s(u, v)}).Adj p q := fun b p q h =>
      ReflTransGen.mono (fun a c hac => SimpleGraph.deleteEdges_adj.2 ⟨hac.1, by
        intro hm
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hac.2.1.trans hac.2.2.symm)
        · exact hne (hac.2.2.trans hac.2.1.symm)⟩) _ _ h
    have key : ∀ b, ReflTransGen (LabStep G f s(u, v)) (f u) b →
        ∀ w, f w = b → ReflTransGen (G.deleteEdges {s(u, v)}).Adj u w := by
      intro b hb
      induction hb with
      | refl => intro w hw; exact hin _ u w (hall _ u w rfl hw)
      | @tail b c _ hbc ih =>
        intro w hw
        obtain ⟨p, q, hp, hq, hpq, hneq⟩ := hbc
        have h2 : (G.deleteEdges {s(u, v)}).Adj p q :=
          SimpleGraph.deleteEdges_adj.2 ⟨hpq, by simpa using hneq⟩
        exact ((ih p hp).tail h2).trans (hin _ q w (hall c q w hq hw))
    exact key _ hl v rfl
  · -- labelled bridge ⇒ bridge
    intro hl hr
    apply hl
    exact ReflTransGen.lift (p := LabStep G f s(u, v)) f (fun a c h =>
      ⟨a, c, rfl, rfl, (SimpleGraph.deleteEdges_adj.1 h).1, by
        simpa using (SimpleGraph.deleteEdges_adj.1 h).2⟩) _ _ hr

/-- C1 again (triangle, blocks {0},{1,2}): the simple quotient's edge is a bridge, but the
labelled quotient sees the second crossing `0 — 2`, so the fine edge is not a labelled bridge. -/
theorem C1_labelled_not_bridge :
    ReflTransGen (LabStep (⊤ : SimpleGraph (Fin 3)) f1 s(0, 1)) (f1 0) (f1 1) :=
  ReflTransGen.single ⟨0, 2, rfl, by decide, by decide, by decide⟩

/-- C3 (blocks {0,2},{1}, edges 0—1, 2—1, endpoint block disconnected): the labelled quotient
also sees `2 — 1`, although the fine edge is a bridge; block connectivity is needed for `→`. -/
theorem C3_labelled_not_bridge :
    ReflTransGen (LabStep G3 f3 s(0, 1)) (f3 0) (f3 1) :=
  ReflTransGen.single ⟨2, 1, by decide, rfl, by decide, by decide⟩

end A006
