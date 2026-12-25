import Cascade.Excursion
import Cascade.Observation
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod

/-!
# Passage: hiding a part, from either side, with weights

**1. Weighted passage** (`wsteps_iff_summary`).  The excursion theorem `Cascade.Excursion.steps_iff_summary` for a
weighted relation `F : ℕ → V → V → Prop` (zero weights allowed).  For unit
weights the sealing condition and the summary are those of the unit-step theorem (`wsealed_unit_iff`,
`wsum_unit_iff`).

**2. Orientation** (`sealed_dual`, `exterior_steps_iff`, `exterior_route_congr`).  Sealing passes to the complementary
split, so the excursion theorem also applies with endpoints outside and the interior hidden.  When the interface is
disjoint from the interior, the two splits are sealed together (`sealed_dual_iff`).  Walks and bounded routes
between exterior endpoints depend on the interior only through its **port behaviour** `Port`: its traversals
between interface vertices, with lengths.

**3. Substitution of parts** (`plug`, `plug_congr`).  For a whole written as a
context `C` together with a part `P` whose passages stay inside its own interior and interface, every
walk between endpoints outside the part's interior is a walk of context steps and of the part's own
port traversals `Trav P Face`.  So two parts with the same port behaviour are interchangeable in every context
(`plug_congr`), and any number of parts, none of whose interiors meets the interior or interface of
another, can be replaced together (`plug_family`).

**4. Lengths compared up to a relation** (`transport`, `replace_walk`).  Let `M` be a relation of lengths closed under
addition.  If every passage of `F` is matched along `M` by a walk of `G`, so is every walk of `F`.  With `M` reflexive,
if every port traversal of `P` is matched by a walk of the context with `P'`, so is every walk of the context with `P`
between endpoints outside the interior.  Three such relations are `sameLength`, `noLonger` and `staysPositive`.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.Passage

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

theorem flatten {F G : WRel V} (h : ∀ j x y, G j x y → WSteps F j x y) {k : Nat} {a b : V}
    (w : WSteps G k a b) : WSteps F k a b := by
  induction w with
  | nil a => exact .nil a
  | cons hg _ ih => exact (h _ _ _ hg).append ih

theorem single {F : WRel V} {j : Nat} {a b : V} (h : F j a b) : WSteps F j a b := by
  have := WSteps.cons h (WSteps.nil (F := F) b)
  simpa using this

theorem wsteps_union_left {F G : WRel V} {k : Nat} {a b : V} (w : WSteps F k a b) :
    WSteps (union F G) k a b := w.mono fun _ _ _ h => Or.inl h

theorem wsteps_union_right {F G : WRel V} {k : Nat} {a b : V} (w : WSteps G k a b) :
    WSteps (union F G) k a b := w.mono fun _ _ _ h => Or.inr h

/-- Equal lengths. -/
def sameLength : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | p.2 = p.1}
  zero_mem' := rfl
  add_mem' h h' := by simp_all

/-- The second length is no greater than the first, and positive if the first is. -/
def noLonger : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | p.2 ≤ p.1 ∧ (1 ≤ p.1 → 1 ≤ p.2)}
  zero_mem' := ⟨le_rfl, id⟩
  add_mem' h h' := by simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *; omega

/-- The second length is positive if the first is. -/
def staysPositive : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | 1 ≤ p.1 → 1 ≤ p.2}
  zero_mem' := id
  add_mem' h h' := by simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *; omega

theorem transport (M : AddSubmonoid (ℕ × ℕ)) {F G : WRel V}
    (h : ∀ j x y, F j x y → ∃ j', (j, j') ∈ M ∧ WSteps G j' x y) {k : ℕ} {a b : V} (w : WSteps F k a b) :
    ∃ k', (k, k') ∈ M ∧ WSteps G k' a b := by
  induction w with
  | nil a => exact ⟨0, M.zero_mem, .nil a⟩
  | cons hf _ ih =>
    obtain ⟨j', hj, w⟩ := h _ _ _ hf
    obtain ⟨k', hk, w'⟩ := ih
    exact ⟨j' + k', M.add_mem hj hk, w.append w'⟩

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

/-! ### The unit specialization -/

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

end Specialization

/-! ## 2. Orientation: hiding the inside from an exterior traversal -/

/-- The **outside** of a split: neither inside nor interface. -/
def Out (In Face : V → Prop) : V → Prop := fun x => ¬ In x ∧ ¬ Face x

theorem not_out {In Face : V → Prop} {x : V} : ¬ Out In Face x ↔ In x ∨ Face x := by
  unfold Out; tauto

theorem out_or_face {In Face : V → Prop} {x : V} (h : ¬ In x) : Out In Face x ∨ Face x := by
  by_cases hf : Face x
  · exact Or.inr hf
  · exact Or.inl ⟨h, hf⟩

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

theorem sealed_dual_iff {E : V → V → Prop} {In Face : V → Prop} (hd : ∀ x, Face x → ¬ In x) :
    Sealed E (Out In Face) Face ↔ Sealed E In Face := by
  refine ⟨fun h => ⟨fun x y he hx => ?_, fun x y he hy => ?_⟩, sealed_dual⟩
  · by_contra hc
    rcases h.bwd x y he (not_or.1 hc) with h' | h'
    · exact h'.1 hx
    · exact hd x h' hx
  · by_contra hc
    rcases h.fwd x y he (not_or.1 hc) with h' | h'
    · exact h'.1 hy
    · exact hd y h' hy

/-- **The interior's port behaviour**: traversals through the inside between interface vertices —
excursions of the complementary split. -/
def Port (E : V → V → Prop) (In Face : V → Prop) : Nat → V → V → Prop := Exc E (Out In Face) Face

theorem exterior_steps_iff {E : V → V → Prop} {In Face : V → Prop} (hs : Sealed E In Face)
    {k : Nat} {a c : V} (ha : ¬ In a) (hc : ¬ In c) :
    Steps E k a c ↔ WSteps (Summary (InStep E (Out In Face)) (Port E In Face)) k a c :=
  steps_iff_summary (sealed_dual hs) (out_or_face ha) (out_or_face hc)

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
with their weights.  It says which ports are joined by walks of which total weight, not how much flows. -/
def Trav (P : WRel V) (Face : V → Prop) : WRel V := fun k x y =>
  Face x ∧ Face y ∧ ∃ j m r, k = j + r ∧ P j x m ∧ WSteps P r m y

theorem trav_walk {P : WRel V} {Face : V → Prop} {k : Nat} {x y : V} (h : Trav P Face k x y) :
    WSteps P k x y := by
  obtain ⟨-, -, j, m, r, rfl, hp, ws⟩ := h
  exact .cons hp ws

/-- The passages of a context and of all the parts of a family. -/
def whole {ι : Type} (C : WRel V) (P : ι → WRel V) : WRel V := union C fun j x y => ∃ i, P i j x y

section Family
variable {ι : Type} {C : WRel V} {P : ι → WRel V} {In Face : ι → V → Prop}

private theorem plug_family_invariant (hP : ∀ i, PartOf (P i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) {k : ℕ} {a c : V}
    (w : WSteps (whole C P) k a c) (hc : ∀ i, ¬ In i c) :
    ((∀ i, ¬ In i a) → WSteps (whole C fun i => Trav (P i) (Face i)) k a c) ∧
      ∀ i, In i a → ∃ f j r, k = j + r ∧ Face i f ∧ WSteps (P i) j a f ∧
        WSteps (whole C fun i => Trav (P i) (Face i)) r f c := by
  have out : ∀ {i m}, Face i m → ¬ In i m → ∀ j, ¬ In j m := fun {i m} hf hm j => by
    by_cases h : i = j
    · exact h ▸ hm
    · exact hsep i j h m (.inr hf)
  induction w with
  | nil a => exact ⟨fun _ => .nil a, fun i h => absurd h (hc i)⟩
  | @cons j k a m b hf w ih =>
    obtain ⟨ih1, ih2⟩ := ih hc
    constructor
    · intro ha
      rcases hf with hf | ⟨i, hf⟩
      · exact .cons (.inl hf) (ih1 fun i => (hC i j a m hf).2)
      · have hfa := (hP i j a m hf).1.resolve_left (ha i)
        by_cases hm : In i m
        · obtain ⟨f, j', r, rfl, hff, ws, rest⟩ := ih2 i hm
          rw [← Nat.add_assoc]
          exact .cons (.inr ⟨i, hfa, hff, j, m, j', rfl, hf, ws⟩) rest
        · have hfm := (hP i j a m hf).2.resolve_left hm
          exact .cons (.inr ⟨i, hfa, hfm, j, m, 0, rfl, hf, .nil m⟩) (ih1 (out hfm hm))
    · intro i ha
      rcases hf with hf | ⟨i', hf⟩
      · exact absurd ha (hC i j a m hf).1
      · obtain rfl : i' = i := by_contra fun h => hsep i' i h a (hP i' j a m hf).1 ha
        by_cases hm : In i' m
        · obtain ⟨f, j', r, rfl, hff, ws, rest⟩ := ih2 i' hm
          exact ⟨f, j + j', r, (Nat.add_assoc ..).symm, hff, .cons hf ws, rest⟩
        · have hfm := (hP i' j a m hf).2.resolve_left hm
          exact ⟨m, j, k, rfl, hfm, single hf, ih1 (out hfm hm)⟩

theorem plug_family (hP : ∀ i, PartOf (P i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) {k : ℕ} {a c : V}
    (ha : ∀ i, ¬ In i a) (hc : ∀ i, ¬ In i c) :
    WSteps (whole C P) k a c ↔ WSteps (whole C fun i => Trav (P i) (Face i)) k a c := by
  refine ⟨fun w => (plug_family_invariant hP hC hsep w hc).1 ha, flatten ?_⟩
  rintro j x y (h | ⟨i, h⟩)
  · exact single (.inl h)
  · exact (trav_walk h).mono fun _ _ _ h => .inr ⟨i, h⟩

end Family

section Plug
variable {C P : WRel V} {In Face : V → Prop}

theorem plug (hP : PartOf P In Face) (hC : CtxOf C In) {k : Nat} {a c : V} (ha : ¬ In a)
    (hc : ¬ In c) :
    WSteps (union C P) k a c ↔ WSteps (union C (Trav P Face)) k a c := by
  have h := plug_family (ι := Unit) (fun _ => hP) (fun _ => hC) (fun _ _ h => absurd rfl h) (k := k)
    (fun _ => ha) fun _ => hc
  simpa only [whole, exists_const] using h

theorem plug_congr {P' : WRel V} (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hC : CtxOf C In)
    (htrav : ∀ j x y, Trav P Face j x y ↔ Trav P' Face j x y) {k : Nat} {a c : V} (ha : ¬ In a)
    (hc : ¬ In c) : WSteps (union C P) k a c ↔ WSteps (union C P') k a c := by
  rw [plug hP hC ha hc, plug hP' hC ha hc]
  exact ⟨fun w => w.mono fun j x y h => h.imp id (htrav j x y).1,
    fun w => w.mono fun j x y h => h.imp id (htrav j x y).2⟩

theorem replace_walk {P' : WRel V} (M : AddSubmonoid (ℕ × ℕ)) (hM : ∀ k, (k, k) ∈ M) (hP : PartOf P In Face)
    (hC : CtxOf C In) (h : ∀ j x y, Trav P Face j x y → ∃ j', (j, j') ∈ M ∧ WSteps (union C P') j' x y) {k : ℕ}
    {a b : V} (ha : ¬ In a) (hb : ¬ In b) (w : WSteps (union C P) k a b) :
    ∃ k', (k, k') ∈ M ∧ WSteps (union C P') k' a b :=
  transport M (fun j x y e => e.elim (fun e => ⟨j, hM j, single (.inl e)⟩) (h j x y)) ((plug hP hC ha hb).1 w)

end Plug

section Weighted
variable {F : WRel V} {In Face : V → Prop}

theorem wsum_walk {j : Nat} {x y : V} (h : WSum F In Face j x y) : WSteps F j x y :=
  h.elim (fun h => single h.1) fun h => (trav_walk (P := WOut F In) h).mono fun _ _ _ h => h.1

theorem wsteps_iff_summary (hs : WSealed F In Face) {k : Nat} {a c : V} (ha : In a ∨ Face a)
    (hc : In c ∨ Face c) : WSteps F k a c ↔ WSteps (WSum F In Face) k a c := by
  refine ⟨fun w => ?_, flatten fun _ _ _ => wsum_walk⟩
  refine (plug (C := WIn F In) (P := WOut F In) (In := Out In Face) (Face := Face)
    (fun j x y h => ⟨out_or_face h.2.1, out_or_face h.2.2⟩)
    (fun j x y ⟨h, hi⟩ => ⟨not_out.2 (hi.elim .inl (hs.bwd j x y h)), not_out.2 (hi.elim (hs.fwd j x y h) .inl)⟩)
    (not_out.2 ha) (not_out.2 hc)).1 (w.mono fun j x y h => ?_)
  simp only [union, WIn, WOut]; tauto

end Weighted

theorem wsteps_union_assoc {F G H : WRel V} {k : Nat} {a b : V} :
    WSteps (union (union F G) H) k a b ↔ WSteps (union F (union G H)) k a b := by
  constructor <;> intro w <;> refine w.mono fun _ _ _ h => ?_ <;> simp only [union] at h ⊢ <;> tauto

end Cascade.Excursion.Hiding.Passage
