import Research.A006.Directness

/-!
# A006: controls and counterexamples (finite, checked by `decide` plus explicit routes)
-/

namespace A006

open Relation

/-! ## Tools -/

instance {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (x y : V) :
    DecidableRel (DelArc R x y) := fun a b => by unfold DelArc; infer_instance

instance {V β : Type*} [DecidableEq β] (R : V → V → Prop) [DecidableRel R] (f : V → β) (b : β) :
    DecidableRel (InBlock R f b) := fun p q => by unfold InBlock; infer_instance

instance {V β : Type*} [Fintype V] [DecidableEq β] (R : V → V → Prop) [DecidableRel R]
    (f : V → β) : DecidableRel (Coarse R f) := fun b c => by unfold Coarse; infer_instance

instance {V β : Type*} [Fintype V] [DecidableEq β] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → β) : DecidableRel (coarseGraph G f).Adj := fun b c =>
  inferInstanceAs (Decidable (Coarse G.Adj f b c))

instance {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β] (R : V → V → Prop)
    [DecidableRel R] (f : V → β) (u v : V) : Decidable (UniqueCrossing R f u v) := by
  unfold UniqueCrossing; infer_instance

/-- Unreachability from a set closed under the steps. -/
theorem not_rtg_of_closed {V : Type*} {r : V → V → Prop} {x y : V} (P : V → Prop)
    (hx : P x) (hy : ¬ P y) (hcl : ∀ a b, P a → r a b → P b) : ¬ ReflTransGen r x y := by
  intro h
  have : ∀ z, ReflTransGen r x z → P z := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ hab ih => exact hcl _ _ ih hab
  exact hy (this y h)

theorem blockStrong_of_complete {V β : Type*} {R : V → V → Prop} {f : V → β} {b : β}
    (h : ∀ p q, f p = b → f q = b → p = q ∨ R p q) : BlockStrong R f b := by
  intro p q hp hq
  rcases h p q hp hq with rfl | h
  · exact .refl
  · exact .single ⟨h, hp, hq⟩

/-- A simple graph on `Fin n` from a finite symmetric irreflexive arc set. -/
def finGraph {n : ℕ} (E : Finset (Fin n × Fin n)) (hs : ∀ a b, (a, b) ∈ E → (b, a) ∈ E)
    (hl : ∀ a, (a, a) ∉ E) : SimpleGraph (Fin n) where
  Adj a b := (a, b) ∈ E
  symm := ⟨fun a b h => hs a b h⟩
  loopless := ⟨fun a h => hl a h⟩

instance {n : ℕ} (E : Finset (Fin n × Fin n)) (hs hl) : DecidableRel (finGraph E hs hl).Adj :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ E))

/-! ## (A) Controls -/

/-- Path `0 — 1 — 2`. -/
def pathG : SimpleGraph (Fin 3) :=
  finGraph {(0, 1), (1, 0), (1, 2), (2, 1)} (by decide) (by decide)

instance : DecidableRel pathG.Adj := fun a b => by unfold pathG; infer_instance

/-- On the path, `0 — 1` is unmediated (endpoint-avoiding reading). -/
theorem path_adjUnmediated : AdjUnmediated pathG.Adj 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 3, a = 0 → DelArc pathG.Adj 0 1 a b → b = 0 := by decide
  exact this

/-- ... and the old non-avoiding reading wrongly calls it mediated (via `m = 2`). -/
theorem path_not_adjUnmediatedOld : ¬ AdjUnmediatedOld pathG.Adj 0 1 := by
  rintro ⟨_, _, h⟩
  apply h
  refine ⟨2, by decide, by decide, ?_, ?_⟩
  · exact (ReflTransGen.single (show pathG.Adj 0 1 by decide)).tail (show pathG.Adj 1 2 by decide)
  · exact ReflTransGen.single (show pathG.Adj 2 1 by decide)

/-- Hence `0 — 1` is a bridge of the path. -/
theorem path_isBridge : pathG.IsBridge s(0, 1) :=
  ((adjUnmediated_iff_isBridge pathG 0 1).1 path_adjUnmediated).2

/-- The literal reading ("every vertex after `a` in `S`") makes even the triangle's edges
unmediated; this is the degenerate reading `RouteVia` avoids. -/
theorem triangle_adjUnmediatedLit : AdjUnmediatedLit (⊤ : SimpleGraph (Fin 3)).Adj 0 1 :=
  (adjUnmediatedLit_iff _ _ _).2 ⟨by decide, by decide⟩

/-- On the triangle every edge is mediated. -/
theorem triangle_not_adjUnmediated (x y : Fin 3) :
    ¬ AdjUnmediated (⊤ : SimpleGraph (Fin 3)).Adj x y := by
  rintro ⟨_, _, hm⟩
  apply hm
  rw [mediated_iff_exists]
  have : ∀ x y : Fin 3, ∃ c, c ≠ x ∧ c ≠ y := by decide
  obtain ⟨c, hcx, hcy⟩ := this x y
  exact ⟨c, hcx, hcy, ReflTransGen.single ⟨(SimpleGraph.top_adj _ _).2 hcx.symm, hcx, hcy⟩,
    (SimpleGraph.top_adj _ _).2 hcy⟩

theorem triangle_not_isBridge (x y : Fin 3) : ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge s(x, y) := by
  intro hb
  by_cases hxy : x = y
  · subst hxy
    exact (SimpleGraph.isBridge_iff.1 hb) (SimpleGraph.Reachable.refl _)
  · exact triangle_not_adjUnmediated x y
      ((adjUnmediated_iff_isBridge _ x y).2 ⟨(SimpleGraph.top_adj _ _).2 hxy, hb⟩)

/-! ## (C) Counterexamples for the simple-graph quotient criterion -/

/-! ### C1. Triangle, blocks {0},{1,2}: all blocks connected, coarse edge a bridge,
fine edge mediated, uniqueness fails. Shows the uniqueness clause is needed. -/

/-- Blocks `{0}`, `{1,2}`. -/
def f1 : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1

theorem C1_blocks : ∀ b, BlockStrong (⊤ : SimpleGraph (Fin 3)).Adj f1 b := by
  intro b
  apply blockStrong_of_complete
  revert b
  decide

theorem C1_fine_not_bridge : ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge s(0, 1) :=
  triangle_not_isBridge 0 1

theorem C1_coarse_bridge : (coarseGraph (⊤ : SimpleGraph (Fin 3)) f1).IsBridge s(f1 0, f1 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = f1 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 2, a = f1 0 →
      DelArc (coarseGraph (⊤ : SimpleGraph (Fin 3)) f1).Adj (f1 0) (f1 1) a b → b = f1 0 := by
    decide
  exact this

theorem C1_not_unique : ¬ UniqueCrossing (⊤ : SimpleGraph (Fin 3)).Adj f1 0 1 := by decide

/-! ### C2. Disconnected intermediate block. Edges 0—1, 0—2, 3—1; blocks {0},{1},{2,3}.
Fine 0—1 is a bridge, uniqueness holds, endpoint blocks connected, coarse edge not a bridge. -/

def G2 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (0, 2), (2, 0), (3, 1), (1, 3)} (by decide) (by decide)

instance : DecidableRel G2.Adj := fun a b => by unfold G2; infer_instance

/-- Blocks `{0}`, `{1}`, `{2,3}`. -/
def f2 : Fin 4 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 1 else 2

theorem C2_fine_bridge : G2.IsBridge s(0, 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide,
    not_rtg_of_closed (fun z => z = 0 ∨ z = 2) (Or.inl rfl) (by decide) ?_⟩
  have : ∀ a b : Fin 4, (a = 0 ∨ a = 2) → DelArc G2.Adj 0 1 a b → (b = 0 ∨ b = 2) := by decide
  exact this

theorem C2_unique : UniqueCrossing G2.Adj f2 0 1 := by decide

theorem C2_endpoint_blocks : BlockStrong G2.Adj f2 (f2 0) ∧ BlockStrong G2.Adj f2 (f2 1) := by
  constructor <;> apply blockStrong_of_complete <;> decide

theorem C2_block2_disconnected : ¬ BlockStrong G2.Adj f2 2 := by
  intro h
  refine not_rtg_of_closed (r := InBlock G2.Adj f2 2) (fun z => z = 2) rfl (by decide) ?_
    (h 2 3 (by decide) (by decide))
  have : ∀ a b : Fin 4, a = 2 → InBlock G2.Adj f2 2 a b → b = 2 := by decide
  exact this

theorem C2_coarse_not_bridge : ¬ (coarseGraph G2 f2).IsBridge s(f2 0, f2 1) := by
  intro hb
  have hA : (coarseGraph G2 f2).Adj (f2 0) (f2 1) := by decide
  have h := (adjUnmediated_iff_isBridge _ _ _).2 ⟨hA, hb⟩
  rw [adjUnmediated_iff_not_rtg_delArc] at h
  apply h.2.2
  have h1 : DelArc (coarseGraph G2 f2).Adj (f2 0) (f2 1) (f2 0) 2 := by decide
  have h2 : DelArc (coarseGraph G2 f2).Adj (f2 0) (f2 1) 2 (f2 1) := by decide
  exact (ReflTransGen.single h1).tail h2

/-! ### C3. Disconnected endpoint block: blocks {0,2},{1}, edges 0—1, 2—1.
Fine 0—1 is a bridge, coarse edge a bridge, uniqueness fails. -/

def G3 : SimpleGraph (Fin 3) :=
  finGraph {(0, 1), (1, 0), (2, 1), (1, 2)} (by decide) (by decide)

instance : DecidableRel G3.Adj := fun a b => by unfold G3; infer_instance

/-- Blocks `{0,2}`, `{1}`. -/
def f3 : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0

theorem C3_fine_bridge : G3.IsBridge s(0, 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 3, a = 0 → DelArc G3.Adj 0 1 a b → b = 0 := by decide
  exact this

theorem C3_coarse_bridge : (coarseGraph G3 f3).IsBridge s(f3 0, f3 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = f3 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 2, a = f3 0 →
      DelArc (coarseGraph G3 f3).Adj (f3 0) (f3 1) a b → b = f3 0 := by decide
  exact this

theorem C3_not_unique : ¬ UniqueCrossing G3.Adj f3 0 1 := by decide

theorem C3_block0_disconnected : ¬ BlockStrong G3.Adj f3 0 := by
  intro h
  refine not_rtg_of_closed (r := InBlock G3.Adj f3 0) (fun z => z = 0) rfl (by decide) ?_
    (h 0 2 (by decide) (by decide))
  have : ∀ a b : Fin 3, a = 0 → InBlock G3.Adj f3 0 a b → b = 0 := by decide
  exact this

/-! ### C4. Disconnected endpoint block also breaks coarse preservation (B2b).
Edges 0—1, 2—3, 3—1; blocks {0,2},{1},{3}. Fine 0—1 a bridge, uniqueness holds,
coarse graph a triangle. Only block {0,2} (the block of `u`) is disconnected. -/

def G4 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (2, 3), (3, 2), (3, 1), (1, 3)} (by decide) (by decide)

instance : DecidableRel G4.Adj := fun a b => by unfold G4; infer_instance

/-- Blocks `{0,2}`, `{1}`, `{3}`. -/
def f4 : Fin 4 → Fin 3 := fun i => if i = 0 ∨ i = 2 then 0 else if i = 1 then 1 else 2

theorem C4_fine_bridge : G4.IsBridge s(0, 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 4, a = 0 → DelArc G4.Adj 0 1 a b → b = 0 := by decide
  exact this

theorem C4_unique : UniqueCrossing G4.Adj f4 0 1 := by decide

theorem C4_other_blocks : ∀ b, b ≠ f4 0 → BlockStrong G4.Adj f4 b := by
  intro b hb
  apply blockStrong_of_complete
  revert b
  decide

theorem C4_block0_disconnected : ¬ BlockStrong G4.Adj f4 (f4 0) := by
  intro h
  refine not_rtg_of_closed (r := InBlock G4.Adj f4 0) (fun z => z = 0) rfl (by decide) ?_
    (h 0 2 (by decide) (by decide))
  have : ∀ a b : Fin 4, a = 0 → InBlock G4.Adj f4 0 a b → b = 0 := by decide
  exact this

theorem C4_coarse_not_bridge : ¬ (coarseGraph G4 f4).IsBridge s(f4 0, f4 1) := by
  intro hb
  have hA : (coarseGraph G4 f4).Adj (f4 0) (f4 1) := by decide
  have h := (adjUnmediated_iff_isBridge _ _ _).2 ⟨hA, hb⟩
  rw [adjUnmediated_iff_not_rtg_delArc] at h
  apply h.2.2
  have h1 : DelArc (coarseGraph G4 f4).Adj (f4 0) (f4 1) (f4 0) 2 := by decide
  have h2 : DelArc (coarseGraph G4 f4).Adj (f4 0) (f4 1) 2 (f4 1) := by decide
  exact (ReflTransGen.single h1).tail h2

/-! ## (E) Directed counterexamples: weakly but not strongly connected blocks -/

/-- Symmetric closure, for stating weak connectivity of a block. -/
def symmClosure {V : Type*} (R : V → V → Prop) (a b : V) : Prop := R a b ∨ R b a

/-! ### D1. Preservation fails. Arcs 0→1, 0→2, 3→2, 3→1; blocks {0},{1},{2,3}.
Block {2,3} is weakly connected (3→2) but not strongly (2 cannot reach 3). -/

def D1 : Fin 4 → Fin 4 → Prop := fun a b => (a, b) ∈ ({(0, 1), (0, 2), (3, 2), (3, 1)} : Finset _)
instance : DecidableRel D1 := fun a b => by unfold D1; infer_instance

/-- Blocks `{0}`, `{1}`, `{2,3}`. -/
def g1 : Fin 4 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 1 else 2

theorem D1_adjUnmediated : AdjUnmediated D1 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide,
    not_rtg_of_closed (fun z => z = 0 ∨ z = 2) (Or.inl rfl) (by decide) ?_⟩
  have : ∀ a b : Fin 4, (a = 0 ∨ a = 2) → DelArc D1 0 1 a b → (b = 0 ∨ b = 2) := by decide
  exact this

theorem D1_unique : UniqueCrossing D1 g1 0 1 := by decide

theorem D1_coarse_mediated : ¬ AdjUnmediated (Coarse D1 g1) (g1 0) (g1 1) := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  rintro ⟨_, _, h⟩
  apply h
  have h1 : DelArc (Coarse D1 g1) (g1 0) (g1 1) (g1 0) 2 := by decide
  have h2 : DelArc (Coarse D1 g1) (g1 0) (g1 1) 2 (g1 1) := by decide
  exact (ReflTransGen.single h1).tail h2

theorem D1_block2_weak : BlockStrong (symmClosure D1) g1 2 := by
  apply blockStrong_of_complete
  unfold symmClosure
  decide

theorem D1_block2_not_strong : ¬ BlockStrong D1 g1 2 := by
  intro h
  refine not_rtg_of_closed (r := InBlock D1 g1 2) (fun z => z = 2) rfl (by decide) ?_
    (h 2 3 (by decide) (by decide))
  have : ∀ a b : Fin 4, a = 2 → InBlock D1 g1 2 a b → b = 2 := by decide
  exact this

theorem D1_other_blocks : ∀ b, b ≠ 2 → BlockStrong D1 g1 b := by
  intro b hb
  apply blockStrong_of_complete
  revert b
  decide

/-! ### D2. Uniqueness fails. Arcs 0→1, 2→1, 2→0; blocks {0,2},{1}.
Block {0,2} is weakly connected (2→0) but not strongly (0 cannot reach 2). -/

def D2 : Fin 3 → Fin 3 → Prop := fun a b => (a, b) ∈ ({(0, 1), (2, 1), (2, 0)} : Finset _)
instance : DecidableRel D2 := fun a b => by unfold D2; infer_instance

/-- Blocks `{0,2}`, `{1}`. -/
def g2 : Fin 3 → Fin 2 := fun i => if i = 1 then 1 else 0

theorem D2_adjUnmediated : AdjUnmediated D2 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 3, a = 0 → DelArc D2 0 1 a b → b = 0 := by decide
  exact this

theorem D2_not_unique : ¬ UniqueCrossing D2 g2 0 1 := by decide

theorem D2_block0_weak : BlockStrong (symmClosure D2) g2 0 := by
  apply blockStrong_of_complete
  unfold symmClosure
  decide

theorem D2_block0_not_strong : ¬ BlockStrong D2 g2 0 := by
  intro h
  refine not_rtg_of_closed (r := InBlock D2 g2 0) (fun z => z = 0) rfl (by decide) ?_
    (h 0 2 (by decide) (by decide))
  have : ∀ a b : Fin 3, a = 0 → InBlock D2 g2 0 a b → b = 0 := by decide
  exact this

end A006
