import Cascade.Abstraction
import Cascade.Sufficiency

/-!
# Cascade.Relational — composites through identified middles

Many exactness results compare two ways of composing through a *middle*:

* through an actual middle witness `m` (an element, a situation, a path vertex), and
* through only the *value* `h m` of that witness (a coarse element, an interface value, a fibre).

Write `R ; S` for relational composition (diagrammatic order) and `ker h` for the kernel of a map
`h` (`ker h m m' ↔ h m = h m'`).  The composite through values is `R ; ker h ; S`
(`viaValue_iff`); it always contains the composite through witnesses `R ; S`
(`comp_le_viaValue`).  The **middle exchange** of `h` for `(R, S)` is the reverse inclusion
(`MiddleExchange`): *meeting at the same value implies meeting at a common witness*.

## Contents

* The definitions and the trivial direction.
* **Local sufficient conditions** (the kernel can be absorbed on one side): right saturation
  (`RightSat`; the *back* or zig-zag condition), left saturation (`LeftSat`; *forth*), absorption
  (`absorb_left`, `absorb_right`; e.g. fibres internally reachable).  None is necessary:
  `Separations.me_neither` has middle exchange with neither saturation.
* **Recognizing evidence through a view** is right saturation on the whole carrier
  (`recognizes_univ_iff_rightSat`, for `Cascade.Sufficiency.Recognizes`).
* **Quotients** (`push f R`, the zoom relation `Cascade.Abstraction.zoomRel R f` by definition,
  `push_eq_zoomRel`):
  - `push f (R ; R') = push f R ; push f R'` **iff** the middle exchange of `f` for
    `(f° ; R, R' ; f)` (`push_comp_exact_iff`, by unfolding); the back condition `Back f R'` is the
    right saturation of `R' ; f` (`back_iff_rightSat`), giving `push_comp_eq_of_back`.
  - `TransGen (push f R) ⊆ push f (TransGen R)` **iff** the exchange *into* `push f (TransGen R)`
    (`push_tc_exact_iff`) — strictly weaker than middle exchange
    (`Separations.closure_exact_without_ME`); the back condition still suffices
    (`push_tc_eq_of_back`), and it propagates to the closure (`back_tc`).
  - The zoom theorem `Cascade.Abstraction.zoom_exact` is re-derived by absorption
    (`zoom_exact_via_exchange`) and has an exact converse (`zoom_exact_iff`).
  - The spurious zoomed path `Cascade.Abstraction.zoom_spurious_path` is a failure of middle
    exchange (`spurious_not_exchange`).
* **The general shape** `ExchangeVia R K S T` for an arbitrary middle identification `K`
  (`exchangeInto_iff_via`, `middleExchange_iff_via`, `via_of_rightSat`).

The shape is common, the laws are not one theorem: composition is exactly middle exchange, closure
is an exchange into the closure, and other middle identifications (co-participation in a
correspondence, interface values of situations) enter through `ExchangeVia` with their own `K` and
`T`.  Several instance theorems are unfoldings of definitions; their content is the exact
equivalence and the local sufficient conditions.

Prior art: relational calculus and allegories (Freyd–Scedrov 1990: maps, kernels, tabulations);
the back condition is that of bounded (p-)morphisms in modal logic (van Benthem).  The name
"middle exchange" is Cascade's; no claim is made that it is a Beck–Chevalley condition in a
formalized allegory.
-/

namespace Cascade.Relational


variable {α β γ μ ν : Type}

/-- Relational composition in diagrammatic order: `comp R S a c ↔ ∃ b, R a b ∧ S b c`. -/
def comp {α β γ : Type} (R : α → β → Prop) (S : β → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ b, R a b ∧ S b c

/-- The kernel of a map: two middles with the same value. -/
def ker (h : μ → ν) (m m' : μ) : Prop := h m = h m'

/-- The composite through values: `a` reaches some middle `m`, `c` is reached from some middle
`m'`, and `h m = h m'`. -/
def viaValue (R : α → μ → Prop) (h : μ → ν) (S : μ → γ → Prop) (a : α) (c : γ) : Prop :=
  ∃ v, (∃ m, R a m ∧ h m = v) ∧ (∃ m', h m' = v ∧ S m' c)

theorem viaValue_iff {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} {a : α} {c : γ} :
    viaValue R h S a c ↔ comp (comp R (ker h)) S a c := by
  constructor
  · rintro ⟨v, ⟨m, hR, rfl⟩, ⟨m', hm', hS⟩⟩
    exact ⟨m', ⟨m, hR, hm'.symm⟩, hS⟩
  · rintro ⟨m', ⟨m, hR, hk⟩, hS⟩
    exact ⟨h m, ⟨m, hR, rfl⟩, ⟨m', hk.symm, hS⟩⟩

/-- Meeting at a common witness is meeting at a common value. -/
theorem comp_le_viaValue {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} {a : α} {c : γ}
    (hc : comp R S a c) : viaValue R h S a c := by
  obtain ⟨m, hR, hS⟩ := hc
  exact ⟨h m, ⟨m, hR, rfl⟩, ⟨m, rfl, hS⟩⟩

/-- **Middle exchange into a target `T`**: every composite through values is in `T`. -/
def ExchangeInto (R : α → μ → Prop) (h : μ → ν) (S : μ → γ → Prop) (T : α → γ → Prop) : Prop :=
  ∀ a c, viaValue R h S a c → T a c

/-- **Middle exchange**: meeting at a common value implies meeting at a common witness. -/
def MiddleExchange (R : α → μ → Prop) (h : μ → ν) (S : μ → γ → Prop) : Prop :=
  ExchangeInto R h S (comp R S)

/-- Under middle exchange the two composites are equal. -/
theorem viaValue_eq_comp {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop}
    (hx : MiddleExchange R h S) : viaValue R h S = comp R S := by
  funext a c; exact propext ⟨hx a c, comp_le_viaValue⟩

/-! ## Local sufficient conditions -/

/-- `S` is saturated on the left by the kernel of `h` (`ker h ; S ⊆ S`): the **back** condition. -/
def RightSat (h : μ → ν) (S : μ → γ → Prop) : Prop := ∀ m m' c, h m = h m' → S m' c → S m c

/-- `R` is saturated on the right by the kernel of `h` (`R ; ker h ⊆ R`): the **forth** condition. -/
def LeftSat (R : α → μ → Prop) (h : μ → ν) : Prop := ∀ a m m', R a m → h m = h m' → R a m'

theorem me_of_rightSat {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} (hs : RightSat h S) :
    MiddleExchange R h S := by
  rintro a c ⟨v, ⟨m, hR, rfl⟩, ⟨m', hm', hS⟩⟩
  exact ⟨m, hR, hs m m' c hm'.symm hS⟩

theorem me_of_leftSat {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} (hs : LeftSat R h) :
    MiddleExchange R h S := by
  rintro a c ⟨v, ⟨m, hR, rfl⟩, ⟨m', hm', hS⟩⟩
  exact ⟨m', hs a m m' hR hm'.symm, hS⟩

/-- **Absorption on the left**: if the kernel lies in a relation `K` and `R ; K ⊆ R`, then `R`
satisfies the forth condition (`LeftSat R h`). -/
theorem absorb_left {R : α → μ → Prop} {h : μ → ν} {K : μ → μ → Prop}
    (hk : ∀ m m', h m = h m' → K m m') (hR : ∀ a m m', R a m → K m m' → R a m') : LeftSat R h :=
  fun a m m' hr he => hR a m m' hr (hk m m' he)

/-- **Absorption on the right**: if the kernel lies in `K` and `K ; S ⊆ S`, then `S` satisfies the
back condition (`RightSat h S`). -/
theorem absorb_right {S : μ → γ → Prop} {h : μ → ν} {K : μ → μ → Prop}
    (hk : ∀ m m', h m = h m' → K m m') (hS : ∀ m m' c, K m m' → S m' c → S m c) : RightSat h S :=
  fun m m' c he hs => hS m m' c (hk m m' he) hs

/-- Right saturation is not necessary: with `R` reaching both middles, middle exchange holds although
`S` is not right saturated.  (This witness is left saturated; a witness where neither saturation holds
is `Separations.me_neither`.) -/
theorem me_not_rightSat :
    MiddleExchange (fun (_ : Unit) (_ : Bool) => True) (fun (_ : Bool) => ())
      (fun (m : Bool) (_ : Unit) => m = true) ∧
    ¬ RightSat (fun (_ : Bool) => ()) (fun (m : Bool) (_ : Unit) => m = true) := by
  refine ⟨fun a c _ => ⟨true, trivial, rfl⟩, fun h => ?_⟩
  have := h false true () rfl rfl
  exact Bool.noConfusion this

/-! ## Recognizing evidence through a view -/

/-- **Recognizing evidence on the whole carrier is right saturation**: a view `α` recognizes
evidence `e` on every situation (`Cascade.Sufficiency.Recognizes`) iff the relation `m ↦ e m` is
right saturated for `α`. -/
theorem recognizes_univ_iff_rightSat {M V : Type} (α : M → V) (e : M → Prop) :
    Cascade.Sufficiency.Recognizes Set.univ α e ↔ RightSat α (fun m (_ : Unit) => e m) := by
  constructor
  · intro h m m' _ hα he; exact (h m trivial m' trivial hα).2 he
  · intro h m _ m' _ hα; exact ⟨fun he => h m' m () hα.symm he, fun he => h m m' () hα he⟩

/-! ## Quotients: the image of a relation along a map -/

section Quotient
variable (f : α → β)

/-- The image of a relation along a map (the quotient relation). -/
def push (R : α → α → Prop) (x y : β) : Prop := ∃ a a', f a = x ∧ f a' = y ∧ R a a'

/-- The pullback of a relation along a map. -/
def pull (S : β → β → Prop) (a a' : α) : Prop := S (f a) (f a')

/-- `push` is the zoom relation `zoomRel` (arguments reordered), by definition. -/
theorem push_eq_zoomRel (R : α → α → Prop) : push f R = Cascade.Abstraction.zoomRel R f := rfl

/-- `push f ⊣ pull f` on relations. -/
theorem push_pull_gc (R : α → α → Prop) (S : β → β → Prop) :
    (∀ x y, push f R x y → S x y) ↔ (∀ a a', R a a' → pull f S a a') := by
  constructor
  · intro h a a' hr; exact h _ _ ⟨a, a', rfl, rfl, hr⟩
  · rintro h x y ⟨a, a', rfl, rfl, hr⟩; exact h a a' hr

/-- The left factor `f° ; R` of a pushed relation. -/
def coR (R : α → α → Prop) (x : β) (b : α) : Prop := ∃ a, f a = x ∧ R a b

/-- The right factor `R ; f` of a pushed relation. -/
def Rco (R : α → α → Prop) (b : α) (y : β) : Prop := ∃ c, R b c ∧ f c = y

theorem push_comp_iff (R R' : α → α → Prop) (x z : β) :
    push f (fun a c => comp R R' a c) x z ↔ comp (coR f R) (Rco f R') x z := by
  constructor
  · rintro ⟨a, c, rfl, rfl, b, hr, hr'⟩; exact ⟨b, ⟨a, rfl, hr⟩, ⟨c, hr', rfl⟩⟩
  · rintro ⟨b, ⟨a, rfl, hr⟩, ⟨c, hr', rfl⟩⟩; exact ⟨a, c, rfl, rfl, b, hr, hr'⟩

theorem comp_push_iff (R R' : α → α → Prop) (x z : β) :
    comp (push f R) (push f R') x z ↔ viaValue (coR f R) f (Rco f R') x z := by
  constructor
  · rintro ⟨y, ⟨a, b, rfl, rfl, hr⟩, ⟨b', c, hb', rfl, hr'⟩⟩
    exact ⟨f b, ⟨b, ⟨a, rfl, hr⟩, rfl⟩, ⟨b', hb', ⟨c, hr', rfl⟩⟩⟩
  · rintro ⟨v, ⟨b, ⟨a, rfl, hr⟩, rfl⟩, ⟨b', hb', ⟨c, hr', rfl⟩⟩⟩
    exact ⟨f b, ⟨a, b, rfl, rfl, hr⟩, ⟨b', c, hb', rfl, hr'⟩⟩

/-- **Quotient composition is exact iff the middle exchange of `f` for `(f° ; R, R' ; f)`.** -/
theorem push_comp_exact_iff (R R' : α → α → Prop) :
    (∀ x z, comp (push f R) (push f R') x z → push f (fun a c => comp R R' a c) x z) ↔
      MiddleExchange (coR f R) f (Rco f R') := by
  constructor
  · intro h x z hv
    exact (push_comp_iff f R R' x z).1 (h x z ((comp_push_iff f R R' x z).2 hv))
  · intro h x z hc
    exact (push_comp_iff f R R' x z).2 (h x z ((comp_push_iff f R R' x z).1 hc))

/-- The reverse inclusion always holds. -/
theorem push_comp_le (R R' : α → α → Prop) (x z : β)
    (h : push f (fun a c => comp R R' a c) x z) : comp (push f R) (push f R') x z :=
  (comp_push_iff f R R' x z).2 (comp_le_viaValue ((push_comp_iff f R R' x z).1 h))

/-- The back (zig-zag) condition of `f` for `R'`: whatever `R'` does from one member of a fibre,
it does — up to the fibre of the target — from every member. -/
def Back (R' : α → α → Prop) : Prop :=
  ∀ b b' c, f b = f b' → R' b' c → ∃ c', f c' = f c ∧ R' b c'

/-- **The back condition is right saturation** of `R' ; f` by the kernel of `f`. -/
theorem back_iff_rightSat (R' : α → α → Prop) : Back f R' ↔ RightSat f (Rco f R') := by
  constructor
  · rintro h b b' y hbb ⟨c, hr, rfl⟩
    obtain ⟨c', hc', hr'⟩ := h b b' c hbb hr
    exact ⟨c', hr', hc'⟩
  · intro h b b' c hbb hr
    obtain ⟨c', hr', hc'⟩ := h b b' (f c) hbb ⟨c, hr, rfl⟩
    exact ⟨c', hc', hr'⟩

/-- **Corollary**: under the back condition, push commutes with composition. -/
theorem push_comp_eq_of_back {R R' : α → α → Prop} (hb : Back f R') (x z : β) :
    push f (fun a c => comp R R' a c) x z ↔ comp (push f R) (push f R') x z :=
  ⟨push_comp_le f R R' x z,
    (push_comp_exact_iff f R R').2 (me_of_rightSat ((back_iff_rightSat f R').1 hb)) x z⟩

/-- **Transitive closure is exact iff the middle exchange into `push f (TransGen R)`** of `f`
for `(f° ; TransGen R, R ; f)`: a coarse path is fine exactly when every one-step extension of a
lifted path at the same fibre is again a lifted path. -/
theorem push_tc_exact_iff (R : α → α → Prop) :
    (∀ x y, Relation.TransGen (push f R) x y → push f (Relation.TransGen R) x y) ↔
      ExchangeInto (coR f (Relation.TransGen R)) f (Rco f R) (push f (Relation.TransGen R)) := by
  constructor
  · intro h x z hv
    obtain ⟨_, ⟨b, ⟨a, rfl, hab⟩, rfl⟩, ⟨b', hb', ⟨c, hr, rfl⟩⟩⟩ := hv
    have h1 : Relation.TransGen (push f R) (f a) (f b) := by
      clear hb' hr h
      induction hab with
      | single hr => exact .single ⟨_, _, rfl, rfl, hr⟩
      | tail _ hr ih => exact ih.tail ⟨_, _, rfl, rfl, hr⟩
    exact h _ _ (h1.tail ⟨b', c, hb', rfl, hr⟩)
  · intro hx x y hxy
    induction hxy with
    | single h => obtain ⟨a, c, rfl, rfl, hr⟩ := h; exact ⟨a, c, rfl, rfl, .single hr⟩
    | tail _ h ih =>
      obtain ⟨a, b, rfl, hb₁, hab⟩ := ih
      obtain ⟨b', c, hb₂, rfl, hr⟩ := h
      exact hx _ _ ⟨f b, ⟨b, ⟨a, rfl, hab⟩, rfl⟩, ⟨b', hb₂.trans hb₁.symm, ⟨c, hr, rfl⟩⟩⟩

/-- **Corollary**: under the back condition, push commutes with transitive closure. -/
theorem push_tc_eq_of_back {R : α → α → Prop} (hb : Back f R) (x y : β) :
    push f (Relation.TransGen R) x y ↔ Relation.TransGen (push f R) x y := by
  constructor
  · rintro ⟨a, c, rfl, rfl, h⟩
    induction h with
    | single hr => exact .single ⟨_, _, rfl, rfl, hr⟩
    | tail _ hr ih => exact ih.tail ⟨_, _, rfl, rfl, hr⟩
  · refine (push_tc_exact_iff f R).2 ?_ x y
    intro x z hv
    have hs := (back_iff_rightSat f R).1 hb
    obtain ⟨_, ⟨b, ⟨a, rfl, hab⟩, rfl⟩, ⟨b', hb', hS⟩⟩ := hv
    obtain ⟨c, hr, rfl⟩ := hs b b' z hb'.symm hS
    exact ⟨a, c, rfl, rfl, hab.tail hr⟩

/-- **Canonical `zoom_exact`, re-derived by absorption**: if every fibre is internally reachable,
the kernel of `f` is absorbed by reachability on the left, and every zoomed path lifts. -/
theorem zoom_exact_via_exchange {E : α → α → Prop}
    (hconn : ∀ u v, f u = f v → Relation.ReflTransGen E u v) {a b : α}
    (h : Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b)) :
    Relation.ReflTransGen E a b := by
  -- `R a m` : `a` reaches `m`.  The kernel is absorbed: `R ; ker f ⊆ R`.
  have hL : LeftSat (fun (a : α) (m : α) => Relation.ReflTransGen E a m) f :=
    absorb_left (K := Relation.ReflTransGen E) hconn (fun _ _ _ h1 h2 => h1.trans h2)
  have lift : ∀ y', Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) y' →
      ∃ y, f y = y' ∧ Relation.ReflTransGen E a y := by
    intro y' hy
    induction hy with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
      obtain ⟨y, hy, hay⟩ := ih
      obtain ⟨u, v, hu, hv, huv⟩ := hst
      -- exchange at the middle fibre: `a ⇝ y`, `f y = f u`, `u → v`
      obtain ⟨m, hm, hmv⟩ := me_of_leftSat (S := fun m (c : α) => E m c ∧ c = v) hL a v
        ⟨f y, ⟨y, hay, rfl⟩, ⟨u, hu.trans hy.symm, huv, rfl⟩⟩
      exact ⟨v, hv, hm.tail (hmv.2 ▸ hmv.1)⟩
  obtain ⟨y, hy, hay⟩ := lift _ h
  exact hL a y b hay hy

/-- The re-derivation proves exactly the statement of `Cascade.Abstraction.zoom_exact`. -/
example {E : α → α → Prop} (hconn : ∀ u v, f u = f v → Relation.ReflTransGen E u v) {a b : α}
    (h : Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b)) :
    Relation.ReflTransGen E a b := Cascade.Abstraction.zoom_exact E f hconn h

/-- **Zoom exactness has an exact converse**: zoomed reachability lifts for every pair iff every
fibre is internally reachable.  (The converse uses the zero-length zoomed path.) -/
theorem zoom_exact_iff {E : α → α → Prop} :
    (∀ a b, Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b) →
      Relation.ReflTransGen E a b) ↔ ∀ u v, f u = f v → Relation.ReflTransGen E u v := by
  constructor
  · intro h u v huv; exact h u v (huv ▸ Relation.ReflTransGen.refl)
  · intro hc a b; exact zoom_exact_via_exchange f hc

end Quotient

/-- **The spurious zoomed path is a failure of middle exchange**: in
`Cascade.Abstraction.Eroom`/`fRoom` the zoomed composite through the middle fibre of `1` and `2`
exists while no fine middle witness carries both steps. -/
theorem spurious_not_exchange :
    ¬ MiddleExchange (coR Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom)
        Cascade.Abstraction.fRoom (Rco Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom) := by
  intro h
  have hv : viaValue (coR Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom)
      Cascade.Abstraction.fRoom (Rco Cascade.Abstraction.fRoom Cascade.Abstraction.Eroom)
      (Cascade.Abstraction.fRoom 0) (Cascade.Abstraction.fRoom 3) := by
    refine ⟨Cascade.Abstraction.fRoom 1, ⟨1, ⟨0, rfl, ?_⟩, rfl⟩, ⟨2, ?_, ⟨3, ?_, rfl⟩⟩⟩ <;>
      simp [Cascade.Abstraction.Eroom, Cascade.Abstraction.fRoom]
  obtain ⟨b, ⟨a, ha, hab⟩, ⟨c, hbc, hc⟩⟩ := h _ _ hv
  revert ha hab hbc hc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [Cascade.Abstraction.Eroom, Cascade.Abstraction.fRoom]

/-! ## The general shape: exchange through an arbitrary middle identification

Middle exchange identifies middles by the kernel of a map.  A correspondence identifies them by
*co-participation*, which is the kernel of no map in general.  `ExchangeVia R K S T` states the common
shape: every composite `R ; K ; S` through the middle identification `K` lies in the target `T`.  It is
only a shape — with `K` the identity it is any inclusion `R ; S ⊆ T` — and its content in each use is the
choice of `K` and `T`. -/

/-- Composites through a middle identification `K` lie in `T`. -/
def ExchangeVia {α μ γ : Type} (R : α → μ → Prop) (K : μ → μ → Prop) (S : μ → γ → Prop)
    (T : α → γ → Prop) : Prop :=
  ∀ a c, comp (comp R K) S a c → T a c

theorem exchangeInto_iff_via {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} {T : α → γ → Prop} :
    ExchangeInto R h S T ↔ ExchangeVia R (ker h) S T :=
  ⟨fun hx a c hc => hx a c (viaValue_iff.2 hc), fun hx a c hv => hx a c (viaValue_iff.1 hv)⟩

theorem middleExchange_iff_via {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop} :
    MiddleExchange R h S ↔ ExchangeVia R (ker h) S (comp R S) := exchangeInto_iff_via

/-- Saturation is the common sufficient condition in the general shape. -/
theorem via_of_rightSat {R : α → μ → Prop} {K : μ → μ → Prop} {S : μ → γ → Prop}
    (hs : ∀ m m' c, K m m' → S m' c → S m c) : ExchangeVia R K S (comp R S) := by
  rintro a c ⟨m', ⟨m, hR, hK⟩, hS⟩; exact ⟨m, hR, hs m m' c hK hS⟩

/-! ## The back condition and closure -/

section Closure
variable (f : α → β)

/-- The back condition propagates to the transitive closure. -/
theorem back_tc {R : α → α → Prop} (hb : Back f R) : Back f (Relation.TransGen R) := by
  intro b b' c hbb h
  induction h generalizing b with
  | single hr => obtain ⟨c', hc', h⟩ := hb b _ _ hbb hr; exact ⟨c', hc', .single h⟩
  | @tail d c _ hr ih =>
    obtain ⟨d', hd', h⟩ := ih b hbb
    obtain ⟨c', hc', h'⟩ := hb d' d c hd' hr
    exact ⟨c', hc', h.tail h'⟩

/-- The image of the closure is below the closure of the image. -/
theorem push_tc_le {R : α → α → Prop} {x y : β} :
    push f (Relation.TransGen R) x y → Relation.TransGen (push f R) x y := by
  rintro ⟨a, c, rfl, rfl, h⟩
  induction h with
  | single hr => exact .single ⟨_, _, rfl, rfl, hr⟩
  | tail _ hr ih => exact ih.tail ⟨_, _, rfl, rfl, hr⟩

end Closure

/-! ## Separating examples

`closure_exact_without_ME`: closure exactness holds while the strict middle exchange for the same triple
fails, so quotient closure is an instance only of the weaker `ExchangeInto`.  `me_neither`: middle
exchange holds while *neither* local saturation holds (the `me_not_rightSat` witness is `LeftSat`,
`witness_is_leftSat`). -/

namespace Separations

/-! (a) Four points `0 = a`, `1 = b`, `2 = b'`, `3 = c`; `R = {a→b, b'→c, a→c}`; `f` identifies `b, b'`. -/
def f : Fin 4 → Fin 3 := fun x => if x = 0 then 0 else if x = 3 then 2 else 1
def R : Fin 4 → Fin 4 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3) ∨ (x = 0 ∧ y = 3)

/-- `TransGen R = R` here (no two-step composites). -/
theorem tg_eq (x y : Fin 4) : Relation.TransGen R x y ↔ R x y := by
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h2 ih =>
      rename_i b c
      unfold R at ih h2 ⊢
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · exact .single

/-- Closure exactness holds for `(f, R)`. -/
theorem closure_exact : ∀ x y, Relation.TransGen (push f R) x y → push f (Relation.TransGen R) x y := by
  refine (push_tc_exact_iff f R).2 ?_
  rintro x z ⟨_, ⟨b, ⟨a, rfl, hab⟩, rfl⟩, ⟨b', hb', ⟨c, hr, rfl⟩⟩⟩
  rw [tg_eq] at hab
  -- the only value composites: a ⇝ b, f b = f b', b' → c; and a ⇝ c (no R-step from c)
  revert hab hb' hr
  fin_cases a <;> fin_cases b <;> fin_cases b' <;> fin_cases c <;> intro hab hb' hr <;>
    (try simp [R, f] at hab hb' hr) <;> exact ⟨0, 3, rfl, rfl, .single (by simp [R])⟩

/-- …but the strict middle exchange for the same triple fails. -/
theorem not_middleExchange :
    ¬ MiddleExchange (coR f (Relation.TransGen R)) f (Rco f R) := by
  intro h
  have hv : viaValue (coR f (Relation.TransGen R)) f (Rco f R) (f 0) (f 3) :=
    ⟨f 1, ⟨1, ⟨0, rfl, .single (by simp [R])⟩, rfl⟩, ⟨2, by decide, ⟨3, by simp [R], rfl⟩⟩⟩
  obtain ⟨m, ⟨a, ha, hab⟩, ⟨c, hmc, hc⟩⟩ := h _ _ hv
  rw [tg_eq] at hab
  revert ha hab hmc hc
  fin_cases a <;> fin_cases m <;> fin_cases c <;> simp [R, f]

/-- So "quotient closure is an instance of the middle-exchange law" holds only for the weaker
`ExchangeInto` with target `push f (TransGen R)`. -/
theorem closure_exact_without_ME :
    (∀ x y, Relation.TransGen (push f R) x y → push f (Relation.TransGen R) x y) ∧
      ¬ MiddleExchange (coR f (Relation.TransGen R)) f (Rco f R) :=
  ⟨closure_exact, not_middleExchange⟩


/-- (b) The `me_not_rightSat` witness is `LeftSat` (its `R` is constantly `True`). -/
theorem witness_is_leftSat :
    LeftSat (fun (_ : Unit) (_ : Bool) => True) (fun (_ : Bool) => ()) :=
  fun _ _ _ _ _ => trivial

/-- A witness where middle exchange holds and *neither* local saturation holds. -/
def Rb : Unit → Fin 3 → Prop := fun _ m => m = 0 ∨ m = 1
def Sb : Fin 3 → Unit → Prop := fun m _ => m = 1 ∨ m = 2
def hb : Fin 3 → Unit := fun _ => ()

theorem me_neither :
    MiddleExchange Rb hb Sb ∧ ¬ LeftSat Rb hb ∧ ¬ RightSat hb Sb := by
  refine ⟨fun _ _ _ => ⟨1, Or.inr rfl, Or.inl rfl⟩, fun hl => ?_, fun hr => ?_⟩
  · have := hl () 0 2 (Or.inl rfl) rfl; simp [Rb] at this
  · have := hr 0 2 () rfl (Or.inr rfl); simp [Sb] at this

end Separations


end Cascade.Relational
