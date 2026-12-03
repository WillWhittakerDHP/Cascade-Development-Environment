import Cascade.Excursion
import Cascade.Observation

/-!
# B3-A11 · Passage — hiding a part, from either side, with weights

Nothing here is adopted.  This module imports locked N-r2 (`Cascade.Excursion`,
`Cascade.Observation`).  It is a **candidate development of Book I §10.2** (the excursion theorem,
read at organizations in Book II §7): it generalizes N-r2's excursion theorem, recovers the N-r2 statement as a specialization, turns it around so that the *inside* is
hidden and the endpoints are *outside*, and proves the organization-level consequence that a part may
be replaced by anything with the same port behaviour.

**1. Weighted passage** (`wsteps_iff_summary`).  N-r2's `Cascade.Excursion.steps_iff_summary` takes a
unit-step relation `E`.  Its conclusion is a *weighted* walk.  So the theorem cannot be iterated: after
one part is summarized, the summary is weighted, and the theorem no longer applies to it.  Here the
same theorem is proved for a weighted relation `F : ℕ → V → V → Prop` (zero weights allowed).  The
unit case is exactly N-r2's (`steps_iff_summary_via_weighted`, proved from the weighted theorem and
checked against N-r2's own statement).

**2. Orientation** (`sealed_dual`, `exterior_steps_iff`, `exterior_route_congr`).  N-r2 summarizes the
*outside* for questions with *inner* endpoints.  Will's exterior-traversal question has the opposite
orientation: endpoints outside, the interior hidden.  Sealing is symmetric between the inside and the
outside, so the N-r2 theorem applies to the complementary split.  This is **direct reuse** of the
N-r2 proof, not a new proof: `exterior_route_congr` *is* `Cascade.Excursion.route_congr_summary` at
the dual split.  What the outside can learn about the inside by traversal is carried by the
interior's **port behaviour**: its traversals between interface vertices, with lengths.

**3. Substitution of parts** (`plug`, `plug_congr`, `plug_two`).  For an organized whole written as a
context `Ctx` together with a part `P` whose passages stay inside its own interior and interface, every
walk between endpoints outside the part's interior is a walk of context steps and of the part's own
port traversals `Trav P Face`.  The port behaviour is a property of the part alone, not of the
context.  Consequently **two parts with the same port behaviour are interchangeable in every context**
(`plug_congr`), and the substitution iterates part by part (`plug_two`).

What this does not do: it does not say which port behaviour a physical part has, it does not supply
detection or coverage for an observation, and it does not make the port behaviour the *only* useful
summary.  `Interfaces.lean` determines which part of the port behaviour each class of exterior
question actually needs.
-/

set_option autoImplicit false

namespace B3A11.Passage

open Cascade.Excursion

variable {V : Type}

/-- A weighted passage relation: `F j x y` is one passage from `x` to `y` of weight `j`. -/
abbrev WRel (V : Type) := Nat → V → V → Prop

/-- A unit-weight relation. -/
def unit (E : V → V → Prop) : WRel V := fun j x y => j = 1 ∧ E x y

/-- Union of weighted relations: the passages of a whole made of two parts. -/
def union (F G : WRel V) : WRel V := fun j x y => F j x y ∨ G j x y

/-! ## Weighted walks: elementary laws -/

theorem steps_iff_unit {E : V → V → Prop} {k : Nat} {a b : V} :
    Steps E k a b ↔ WSteps (unit E) k a b := by
  constructor
  · intro w
    induction w with
    | nil a => exact .nil a
    | cons he _ ih =>
      have := WSteps.cons (F := unit E) (j := 1) ⟨rfl, he⟩ ih
      rwa [Nat.add_comm] at this
  · intro w
    induction w with
    | nil a => exact .nil a
    | cons hf _ ih =>
      obtain ⟨rfl, he⟩ := hf
      rw [Nat.add_comm]; exact .cons he ih

/-- **Flattening**: if every `G`-passage is a weighted walk of `F` of the same weight, then so is
every walk of `G`. -/
theorem flatten {F G : WRel V} (h : ∀ j x y, G j x y → WSteps F j x y) {k : Nat} {a b : V}
    (w : WSteps G k a b) : WSteps F k a b := by
  induction w with
  | nil a => exact .nil a
  | cons hg _ ih => exact (h _ _ _ hg).append ih

/-- A single passage is a walk. -/
theorem single {F : WRel V} {j : Nat} {a b : V} (h : F j a b) : WSteps F j a b := by
  have := WSteps.cons h (WSteps.nil (F := F) b)
  simpa using this

theorem wsteps_union_left {F G : WRel V} {k : Nat} {a b : V} (w : WSteps F k a b) :
    WSteps (union F G) k a b := w.mono fun _ _ _ h => Or.inl h

theorem wsteps_union_right {F G : WRel V} {k : Nat} {a b : V} (w : WSteps G k a b) :
    WSteps (union F G) k a b := w.mono fun _ _ _ h => Or.inr h

/-! ## 1. The weighted excursion theorem -/

/-- A **sealed** split of a weighted relation: no passage joins the inside to the outside. -/
structure WSealed (F : WRel V) (In Face : V → Prop) : Prop where
  fwd : ∀ j x y, F j x y → In x → In y ∨ Face y
  bwd : ∀ j x y, F j x y → In y → In x ∨ Face x

/-- Passages touching the inside. -/
def WIn (F : WRel V) (In : V → Prop) : WRel V := fun j x y => F j x y ∧ (In x ∨ In y)

/-- Passages touching no inside vertex. -/
def WOut (F : WRel V) (In : V → Prop) : WRel V := fun j x y => F j x y ∧ ¬ In x ∧ ¬ In y

/-- **A weighted excursion**: a nonempty walk of out-passages between interface vertices, with its
total weight. -/
def WExc (F : WRel V) (In Face : V → Prop) : WRel V := fun k x y =>
  Face x ∧ Face y ∧ ∃ j m r, k = j + r ∧ WOut F In j x m ∧ WSteps (WOut F In) r m y

/-- The weighted summary: in-passages and excursions. -/
def WSum (F : WRel V) (In Face : V → Prop) : WRel V := fun k x y =>
  WIn F In k x y ∨ WExc F In Face k x y

section Weighted
variable {F : WRel V} {In Face : V → Prop}

private theorem winvariant (hs : WSealed F In Face) {c : V} (hc : In c ∨ Face c) :
    ∀ {k : Nat} {a : V}, WSteps F k a c →
      ((In a ∨ Face a) → WSteps (WSum F In Face) k a c) ∧
      (¬ In a ∧ ¬ Face a → ∃ f j r, k = j + r ∧ Face f ∧ WSteps (WOut F In) j a f ∧
        WSteps (WSum F In Face) r f c) := by
  intro k a w
  induction w with
  | nil a =>
    exact ⟨fun _ => .nil a, fun ⟨h1, h2⟩ => absurd hc (by rintro (h | h) <;> contradiction)⟩
  | @cons j k a m b hf w ih =>
    obtain ⟨ih1, ih2⟩ := ih hc
    constructor
    · intro ha
      by_cases hin : In a ∨ In m
      · have hm : In m ∨ Face m := by
          rcases hin with h | h
          · exact hs.fwd j a m hf h
          · exact Or.inl h
        exact .cons (Or.inl ⟨hf, hin⟩) (ih1 hm)
      · rw [not_or] at hin
        have hfa : Face a := ha.resolve_left hin.1
        have hout : WOut F In j a m := ⟨hf, hin.1, hin.2⟩
        by_cases hfm : Face m
        · have hx : WExc F In Face j a m := ⟨hfa, hfm, j, m, 0, rfl, hout, .nil m⟩
          exact .cons (Or.inr hx) (ih1 (Or.inr hfm))
        · obtain ⟨f, j', r, hk, hff, ws, rest⟩ := ih2 ⟨hin.2, hfm⟩
          have hx : WExc F In Face (j + j') a f := ⟨hfa, hff, j, m, j', rfl, hout, ws⟩
          have := WSteps.cons (Or.inr hx) rest
          have e : j + j' + r = j + k := by omega
          rwa [e] at this
    · rintro ⟨hia, hfa⟩
      have him : ¬ In m := fun h => (hs.bwd j a m hf h).elim hia hfa
      have hout : WOut F In j a m := ⟨hf, hia, him⟩
      by_cases hfm : Face m
      · exact ⟨m, j, k, rfl, hfm, single hout, ih1 (Or.inr hfm)⟩
      · obtain ⟨f, j', r, hk, hff, ws, rest⟩ := ih2 ⟨him, hfm⟩
        exact ⟨f, j + j', r, by omega, hff, .cons hout ws, rest⟩

/-- Each summary passage is a weighted walk of the original relation. -/
theorem wsum_walk {j : Nat} {x y : V} (h : WSum F In Face j x y) : WSteps F j x y := by
  rcases h with ⟨hf, -⟩ | ⟨-, -, j₁, m, r, rfl, ⟨hf, -⟩, ws⟩
  · exact single hf
  · exact .cons hf (ws.mono fun _ _ _ h => h.1)

/-- **The weighted excursion theorem.**  For a sealed split of a weighted relation and endpoints
inside or on the interface, a walk of weight `k` exists iff a summary walk of weight `k` through
in-passages and weighted excursions exists.  Zero weights are allowed. -/
theorem wsteps_iff_summary (hs : WSealed F In Face) {k : Nat} {a c : V} (ha : In a ∨ Face a)
    (hc : In c ∨ Face c) : WSteps F k a c ↔ WSteps (WSum F In Face) k a c :=
  ⟨fun w => (winvariant hs hc w).1 ha, flatten fun _ _ _ h => wsum_walk h⟩

end Weighted

/-! ### N-r2's theorem as the unit specialization -/

section Specialization
variable {E : V → V → Prop} {In Face : V → Prop}

theorem wsealed_unit_iff : WSealed (unit E) In Face ↔ Sealed E In Face :=
  ⟨fun h => ⟨fun x y he hx => h.fwd 1 x y ⟨rfl, he⟩ hx, fun x y he hy => h.bwd 1 x y ⟨rfl, he⟩ hy⟩,
   fun h => ⟨fun _ x y ⟨_, he⟩ hx => h.fwd x y he hx, fun _ x y ⟨_, he⟩ hy => h.bwd x y he hy⟩⟩

theorem wout_unit {j : Nat} {x y : V} : WOut (unit E) In j x y ↔ unit (OutStep E In) j x y := by
  simp only [WOut, unit, OutStep]; tauto

theorem wexc_unit_iff {k : Nat} {x y : V} : WExc (unit E) In Face k x y ↔ Exc E In Face k x y := by
  have hw : ∀ {r : Nat} {m : V}, WSteps (WOut (unit E) In) r m y ↔ Steps (OutStep E In) r m y :=
    fun {_ _} => by
      rw [steps_iff_unit]
      exact ⟨fun w => w.mono fun _ _ _ h => wout_unit.1 h, fun w => w.mono fun _ _ _ h => wout_unit.2 h⟩
  constructor
  · rintro ⟨hx, hy, j, m, r, rfl, ⟨⟨rfl, he⟩, hix, him⟩, ws⟩
    exact ⟨hx, hy, by omega, by rw [Nat.add_comm]; exact .cons ⟨he, hix, him⟩ (hw.1 ws)⟩
  · rintro ⟨hx, hy, hk, w⟩
    cases w with
    | nil => omega
    | @cons k' _ m _ ho w' =>
      exact ⟨hx, hy, 1, m, k', by omega, ⟨⟨rfl, ho.1⟩, ho.2.1, ho.2.2⟩, hw.2 w'⟩

theorem wsum_unit_iff {k : Nat} {x y : V} :
    WSum (unit E) In Face k x y ↔ Summary (InStep E In) (Exc E In Face) k x y := by
  show (WIn (unit E) In k x y ∨ WExc (unit E) In Face k x y) ↔ _
  rw [wexc_unit_iff]
  simp only [WIn, unit, Summary, InStep]
  tauto

/-- **N-r2's excursion theorem, re-derived from the weighted theorem.**  The statement is literally
that of `Cascade.Excursion.steps_iff_summary`. -/
theorem steps_iff_summary_via_weighted (hs : Sealed E In Face) {k : Nat} {a c : V}
    (ha : In a ∨ Face a) (hc : In c ∨ Face c) :
    Steps E k a c ↔ WSteps (Summary (InStep E In) (Exc E In Face)) k a c := by
  rw [steps_iff_unit, wsteps_iff_summary (wsealed_unit_iff.2 hs) ha hc]
  exact ⟨fun w => w.mono fun _ _ _ h => wsum_unit_iff.1 h,
    fun w => w.mono fun _ _ _ h => wsum_unit_iff.2 h⟩

/-- The re-derivation and N-r2's own theorem state the same thing. -/
example (hs : Sealed E In Face) {k : Nat} {a c : V} (ha : In a ∨ Face a) (hc : In c ∨ Face c) :
    (Steps E k a c ↔ WSteps (Summary (InStep E In) (Exc E In Face)) k a c) :=
  Cascade.Excursion.steps_iff_summary hs ha hc

end Specialization

/-! ## 2. Orientation: hiding the inside from an exterior traversal -/

/-- The **outside** of a split: neither inside nor interface. -/
def Out (In Face : V → Prop) : V → Prop := fun x => ¬ In x ∧ ¬ Face x

theorem not_out {In Face : V → Prop} {x : V} : ¬ Out In Face x ↔ In x ∨ Face x := by
  unfold Out; tauto

/-- Not inside means outside or on the interface. -/
theorem out_or_face {In Face : V → Prop} {x : V} (h : ¬ In x) : Out In Face x ∨ Face x := by
  by_cases hf : Face x
  · exact Or.inr hf
  · exact Or.inl ⟨h, hf⟩

/-- **Sealing passes to the complementary split.**  (The converse needs the interface disjoint from
the inside: a vertex both inside and on the interface may step outward in the dual split.) -/
theorem sealed_dual {E : V → V → Prop} {In Face : V → Prop} (h : Sealed E In Face) :
    Sealed E (Out In Face) Face := by
  refine ⟨fun x y he hx => ?_, fun x y he hy => ?_⟩
  · by_contra hc
    have hy : In y := by unfold Out at hc; tauto
    rcases h.bwd x y he hy with h' | h'
    · exact hx.1 h'
    · exact hx.2 h'
  · by_contra hc
    have hx : In x := by unfold Out at hc; tauto
    rcases h.fwd x y he hx with h' | h'
    · exact hy.1 h'
    · exact hy.2 h'

/-- **The interior's port behaviour**: traversals through the inside between interface vertices —
excursions of the complementary split. -/
def Port (E : V → V → Prop) (In Face : V → Prop) : Nat → V → V → Prop := Exc E (Out In Face) Face

/-- **What an exterior traversal sees** (N-r2's excursion theorem, read from outside).  Between
endpoints not inside, a walk of `k` steps exists iff a weighted walk of exterior steps and interior
traversals exists. -/
theorem exterior_steps_iff {E : V → V → Prop} {In Face : V → Prop} (hs : Sealed E In Face)
    {k : Nat} {a c : V} (ha : ¬ In a) (hc : ¬ In c) :
    Steps E k a c ↔ WSteps (Summary (InStep E (Out In Face)) (Port E In Face)) k a c :=
  steps_iff_summary (sealed_dual hs) (out_or_face ha) (out_or_face hc)

/-- **Exterior route questions depend on the interior only through its port behaviour** — N-r2's
`route_congr_summary` at the complementary split. -/
theorem exterior_route_congr {E E' : V → V → Prop} {In Face : V → Prop}
    (hs : Sealed E In Face) (hs' : Sealed E' In Face)
    (hext : ∀ x y, InStep E (Out In Face) x y ↔ InStep E' (Out In Face) x y)
    (hport : ∀ j x y, Port E In Face j x y ↔ Port E' In Face j x y) {S T : V → Prop}
    (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) (ℓ : Nat) :
    Route E S T ℓ ↔ Route E' S T ℓ :=
  route_congr_summary (sealed_dual hs) (sealed_dual hs') hext hport
    (fun a h => out_or_face (hS a h)) (fun c h => out_or_face (hT c h)) ℓ

/-! ## 3. Organized wholes: substitution of a part with the same port behaviour -/

/-- A **part** with interior `In` and interface `Face`: its passages stay inside `In ∪ Face`. -/
def PartOf (P : WRel V) (In Face : V → Prop) : Prop :=
  ∀ j x y, P j x y → (In x ∨ Face x) ∧ (In y ∨ Face y)

/-- A **context** for that part: its passages avoid the interior. -/
def CtxOf (C : WRel V) (In : V → Prop) : Prop := ∀ j x y, C j x y → ¬ In x ∧ ¬ In y

/-- **The port behaviour of a part, by itself**: its nonempty walks between interface vertices,
with their weights.  This is defined from the part alone, without any context. -/
def Trav (P : WRel V) (Face : V → Prop) : WRel V := fun k x y =>
  Face x ∧ Face y ∧ ∃ j m r, k = j + r ∧ P j x m ∧ WSteps P r m y

theorem trav_walk {P : WRel V} {Face : V → Prop} {k : Nat} {x y : V} (h : Trav P Face k x y) :
    WSteps P k x y := by
  obtain ⟨-, -, j, m, r, rfl, hp, ws⟩ := h
  exact .cons hp ws

section Plug
variable {C P : WRel V} {In Face : V → Prop}

private theorem plug_invariant (hP : PartOf P In Face) (hC : CtxOf C In) {c : V} (hc : ¬ In c) :
    ∀ {k : Nat} {a : V}, WSteps (union C P) k a c →
      (¬ In a → WSteps (union C (Trav P Face)) k a c) ∧
      (In a → ∃ f j r, k = j + r ∧ Face f ∧ WSteps P j a f ∧
        WSteps (union C (Trav P Face)) r f c) := by
  intro k a w
  induction w with
  | nil a => exact ⟨fun _ => .nil a, fun h => absurd h hc⟩
  | @cons j k a m b hf w ih =>
    obtain ⟨ih1, ih2⟩ := ih hc
    constructor
    · intro ha
      rcases hf with hcx | hpx
      · exact .cons (Or.inl hcx) (ih1 (hC j a m hcx).2)
      · have hfa : Face a := (hP j a m hpx).1.resolve_left ha
        by_cases hm : In m
        · obtain ⟨f, j', r, hk, hff, ws, rest⟩ := ih2 hm
          have ht : Trav P Face (j + j') a f := ⟨hfa, hff, j, m, j', rfl, hpx, ws⟩
          have := WSteps.cons (Or.inr ht) rest
          have e : j + j' + r = j + k := by omega
          rwa [e] at this
        · have hfm : Face m := (hP j a m hpx).2.resolve_left hm
          have ht : Trav P Face j a m := ⟨hfa, hfm, j, m, 0, rfl, hpx, .nil m⟩
          exact .cons (Or.inr ht) (ih1 hm)
    · intro ha
      rcases hf with hcx | hpx
      · exact absurd ha (hC j a m hcx).1
      · by_cases hm : In m
        · obtain ⟨f, j', r, hk, hff, ws, rest⟩ := ih2 hm
          exact ⟨f, j + j', r, by omega, hff, .cons hpx ws, rest⟩
        · exact ⟨m, j, k, rfl, (hP j a m hpx).2.resolve_left hm, single hpx, ih1 hm⟩

/-- **Plug-in theorem.**  Between endpoints outside the part's interior, the walks of the whole
`C ∪ P` are exactly the walks of context passages and of the part's own port traversals. -/
theorem plug (hP : PartOf P In Face) (hC : CtxOf C In) {k : Nat} {a c : V} (ha : ¬ In a)
    (hc : ¬ In c) :
    WSteps (union C P) k a c ↔ WSteps (union C (Trav P Face)) k a c := by
  refine ⟨fun w => (plug_invariant hP hC hc w).1 ha, flatten ?_⟩
  rintro j x y (h | h)
  · exact single (Or.inl h)
  · exact wsteps_union_right (trav_walk h)

/-- **Parts with the same port behaviour are interchangeable in every context.** -/
theorem plug_congr {P' : WRel V} (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hC : CtxOf C In)
    (htrav : ∀ j x y, Trav P Face j x y ↔ Trav P' Face j x y) {k : Nat} {a c : V} (ha : ¬ In a)
    (hc : ¬ In c) : WSteps (union C P) k a c ↔ WSteps (union C P') k a c := by
  rw [plug hP hC ha hc, plug hP' hC ha hc]
  exact ⟨fun w => w.mono fun j x y h => h.imp id (htrav j x y).1,
    fun w => w.mono fun j x y h => h.imp id (htrav j x y).2⟩

end Plug

/-- Union is associative up to the pointwise equivalence of relations used by walks. -/
theorem wsteps_union_assoc {F G H : WRel V} {k : Nat} {a b : V} :
    WSteps (union (union F G) H) k a b ↔ WSteps (union F (union G H)) k a b := by
  constructor <;> intro w <;> refine w.mono fun _ _ _ h => ?_ <;> simp only [union] at h ⊢ <;> tauto

/-- **Two parts, replaced in turn.**  A whole made of a context and two parts with disjoint interiors
(neither interior meets the other part's interface) answers every walk question between endpoints
outside both interiors exactly as the context with the two parts' port traversals does. -/
theorem plug_two {C P₁ P₂ : WRel V} {In₁ Face₁ In₂ Face₂ : V → Prop}
    (h₁ : PartOf P₁ In₁ Face₁) (h₂ : PartOf P₂ In₂ Face₂) (hC₁ : CtxOf C In₁) (hC₂ : CtxOf C In₂)
    (h₁₂ : ∀ x, In₁ x ∨ Face₁ x → ¬ In₂ x) (h₂₁ : ∀ x, In₂ x ∨ Face₂ x → ¬ In₁ x)
    {k : Nat} {a c : V} (ha₁ : ¬ In₁ a) (ha₂ : ¬ In₂ a) (hc₁ : ¬ In₁ c) (hc₂ : ¬ In₂ c) :
    WSteps (union (union C P₂) P₁) k a c ↔
      WSteps (union (union C (Trav P₂ Face₂)) (Trav P₁ Face₁)) k a c := by
  -- first replace `P₁` in the context `C ∪ P₂`
  have hCP₂ : CtxOf (union C P₂) In₁ := by
    rintro j x y (h | h)
    · exact hC₁ j x y h
    · exact ⟨h₂₁ x (h₂ j x y h).1, h₂₁ y (h₂ j x y h).2⟩
  rw [plug h₁ hCP₂ ha₁ hc₁]
  -- then replace `P₂` in the context `C ∪ Trav P₁`
  have hCT₁ : CtxOf (union C (Trav P₁ Face₁)) In₂ := by
    rintro j x y (h | ⟨hx, hy, -⟩)
    · exact hC₂ j x y h
    · exact ⟨h₁₂ x (Or.inr hx), h₁₂ y (Or.inr hy)⟩
  have swap : ∀ {F G H : WRel V} {k a c},
      WSteps (union (union F G) H) k a c ↔ WSteps (union (union F H) G) k a c := by
    intro F G H k a c
    constructor <;> intro w <;> refine w.mono fun _ _ _ h => ?_ <;> simp only [union] at h ⊢ <;> tauto
  rw [swap, plug h₂ hCT₁ ha₂ hc₂, swap]

end B3A11.Passage
