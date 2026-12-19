import Organization.Correspondence
import Organization.Lift
import Cascade.Abstraction
import A001.RegionRoute
import Cascade.Relational
import Research.A003.CoParticipation

/-!
# A003 — The closure law and zoom along a correspondence

For a correspondence `C : A → B → Prop` and a fine relation `R`, `Organization.Correspondence.transR`
transports `R` to the coarse carrier.  This file proves

1. **The closure law for correspondences** (`transR_tc_exact_iff`): over a covering correspondence,
   closure exactness `TransGen (transR C R) ⊆ transR C (TransGen R)` is
   `Cascade.Relational.ExchangeVia (coT C (TransGen R)) (ShareW C) (Tco C R) (transR C (TransGen R))`.
   Only the forward direction (exactness ⇒ exchange) uses covering (`tc_exact_of_exchange` needs no
   hypothesis), and covering can be weakened to "`R`-targets participate" (`transR_tc_exact_iff_of_tgt`).
   Without it the forward direction fails (`NoCover`).  For an arbitrary `R` the exact law is stated
   for the restriction `Rc C R` of `R` to participating targets (`transR_tc_exact_iff_restrict`).
2. **Zoom along a correspondence** (`zoom_corr_iff`, no covering) and its `TransGen` form
   (`zoom_corr_tc_iff`, with an exact local condition; `tc_lift_not_conn` separates it from
   co-participation connectivity).
3. **Instances**: the graph of a map (`push_tc_exact_iff'`, `push_tc_eq_of_back'`,
   `zoom_exact_iff'`) and region membership (`all_of_rtc_lift_iff'`, `all_transGen_of_tc_lift'`).
4. **Zoom by absorption** (`exchange_of_conn`, `all_tc_of_conn`): connectivity of co-participants is
   absorbed on the left by fine reachability, which gives the exchange of (1); the backward
   (hypothesis-free) half of (1) then lifts every coarse route.
-/

namespace A003.CorrClosure
open Cascade.Relational Organization.Incidence Organization.Correspondence

section General
variable {A B : Type} {C : A → B → Prop}


/-! ## 1. The closure law -/

/-- The last element of a nonempty `R`-route participates, if every `R`-target does. -/
theorem tgt_participates {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) {a b : A}
    (h : Relation.TransGen R a b) : ∃ y, C b y := by
  cases h with
  | single r => exact hR _ _ r
  | tail _ r => exact hR _ _ r

/-- A fine route whose targets participate is a coarse route between any regions of its ends. -/
theorem tc_transR_of_tc {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) {a b : A} {x y : B}
    (h : Relation.TransGen R a b) (hx : C a x) (hy : C b y) :
    Relation.TransGen (transR C R) x y := by
  induction h generalizing y with
  | single r => exact .single ⟨_, _, hx, hy, r⟩
  | @tail b' c h' r ih =>
    obtain ⟨w, hw⟩ := tgt_participates hR h'
    exact (ih hw).tail ⟨b', c, hw, hy, r⟩

/-- **Backward half of the closure law, with no hypothesis**: the exchange gives closure
exactness. -/
theorem tc_exact_of_exchange {R : A → A → Prop}
    (hx : ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
      (transR C (Relation.TransGen R))) :
    ∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y := by
  intro x y h
  induction h with
  | single h => obtain ⟨a, c, ha, hc, r⟩ := h; exact ⟨a, c, ha, hc, .single r⟩
  | tail _ h ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨b', c, hb', hc, r⟩ := h
    exact hx _ _ ⟨b', ⟨b, ⟨a, ha, hab⟩, ⟨_, hb, hb'⟩⟩, ⟨c, r, hc⟩⟩

/-- **The closure law, with the weakest hypothesis used**: if every `R`-target participates in
some coarse element, closure exactness is the exchange. -/
theorem transR_tc_exact_iff_of_tgt {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
        (transR C (Relation.TransGen R)) := by
  refine ⟨fun h => ?_, tc_exact_of_exchange⟩
  rintro x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
  exact h x z ((tc_transR_of_tc hR hab hx hb).tail ⟨b', c, hb', hz, r⟩)

/-- **The closure law for correspondences** (target 1): over a covering correspondence, closure
exactness of transport is `ExchangeVia` with co-participation as the middle identification. -/
theorem transR_tc_exact_iff (hc : Organization.Grain.Covers C) {R : A → A → Prop} :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
        (transR C (Relation.TransGen R)) :=
  transR_tc_exact_iff_of_tgt (fun _ b _ => hc b)

/-- The restriction of `R` to steps whose target participates. -/
def Rc (C : A → B → Prop) (R : A → A → Prop) (a b : A) : Prop := R a b ∧ ∃ y, C b y

theorem transR_Rc (R : A → A → Prop) : transR C (Rc C R) = transR C R := by
  funext x y; apply propext; constructor
  · rintro ⟨a, b, ha, hb, r, -⟩; exact ⟨a, b, ha, hb, r⟩
  · rintro ⟨a, b, ha, hb, r⟩; exact ⟨a, b, ha, hb, r, _, hb⟩

theorem Tco_Rc (R : A → A → Prop) : A003.CoParticipation.RightF C (Rc C R) = A003.CoParticipation.RightF C R := by
  funext b z; apply propext; constructor
  · rintro ⟨c, ⟨r, -⟩, hc⟩; exact ⟨c, r, hc⟩
  · rintro ⟨c, r, hc⟩; exact ⟨c, ⟨r, _, hc⟩, hc⟩

/-- **The exact closure law with no covering hypothesis**: for arbitrary `R`, the coarse closure
lands in the transport of the closure of `R` restricted to participating targets iff the
corresponding exchange holds. -/
theorem transR_tc_exact_iff_restrict {R : A → A → Prop} :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen (Rc C R)) x y) ↔
      ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen (Rc C R))) (ShareW C) (A003.CoParticipation.RightF C R)
        (transR C (Relation.TransGen (Rc C R))) := by
  have h := transR_tc_exact_iff_of_tgt (C := C) (R := Rc C R) (fun _ _ r => r.2)
  rwa [transR_Rc, Tco_Rc] at h

/-- Under the correspondence back condition the exchange holds. -/
theorem exchange_of_cback {R : A → A → Prop} (hb : CBack C R) :
    ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
      (transR C (Relation.TransGen R)) := by
  rintro x z ⟨b', ⟨b, ⟨a, hx, hab⟩, hs⟩, ⟨c, r, hz⟩⟩
  obtain ⟨c', r', hz'⟩ := hb b b' c z hs r hz
  exact ⟨a, c', hx, hz', hab.tail r'⟩


/-! ## 2. Zoom along a correspondence -/

/-- **Zoom along a correspondence** (target 2, no covering): every coarse reflexive route lifts
to a fine route between every pair of participants of its ends iff co-participants are
fine-connected. -/
theorem zoom_corr_iff {E : A → A → Prop} :
    (∀ a b x y, C a x → C b y → Relation.ReflTransGen (transR C E) x y →
      Relation.ReflTransGen E a b) ↔ ∀ u v, ShareW C u v → Relation.ReflTransGen E u v := by
  constructor
  · rintro h u v ⟨w, hu, hv⟩; exact h u v w w hu hv .refl
  · intro hc a b x y ha hb h
    induction h generalizing b with
    | refl => exact hc a b ⟨x, ha, hb⟩
    | tail _ st ih =>
      obtain ⟨p, q, hp, hq, e⟩ := st
      exact ((ih p hp).tail e).trans (hc q b ⟨_, hq, hb⟩)

/-- **The `TransGen` form, exactly**: nonempty coarse routes lift to nonempty fine routes between
every pair of participants of the ends iff every "co-participant, step, co-participant" pattern
`ShareW C ; E ; ShareW C` is a nonempty fine route. -/
theorem zoom_corr_tc_iff {E : A → A → Prop} :
    (∀ a b x y, C a x → C b y → Relation.TransGen (transR C E) x y → Relation.TransGen E a b) ↔
      ∀ u v, comp (comp (ShareW C) E) (ShareW C) u v → Relation.TransGen E u v := by
  constructor
  · rintro h u v ⟨q, ⟨p, ⟨x, hu, hp⟩, e⟩, ⟨y, hq, hv⟩⟩
    exact h u v x y hu hv (.single ⟨p, q, hp, hq, e⟩)
  · intro hl a b x y ha hb h
    induction h generalizing b with
    | single st =>
      obtain ⟨p, q, hp, hq, e⟩ := st
      exact hl a b ⟨q, ⟨p, ⟨_, ha, hp⟩, e⟩, ⟨_, hq, hb⟩⟩
    | tail _ st ih =>
      obtain ⟨p, q, hp, hq, e⟩ := st
      exact (ih p hp).trans (hl p b ⟨q, ⟨p, ⟨_, hp, hp⟩, e⟩, ⟨_, hq, hb⟩⟩)

/-! ## 4. Zoom by absorption, from the closure law -/

/-- Left absorption in the general shape: if `R ; K ⊆ R`, composites through `K` are composites. -/
theorem via_of_leftSat {α μ γ : Type} {R : α → μ → Prop} {K : μ → μ → Prop} {S : μ → γ → Prop}
    (hr : ∀ a m m', R a m → K m m' → R a m') : ExchangeVia R K S (comp R S) := by
  rintro a c ⟨m', ⟨m, hR, hK⟩, hS⟩; exact ⟨m', hr a m m' hR hK, hS⟩

/-- **Connectivity of co-participants gives the exchange of the closure law, by absorption**:
`A003.CoParticipation.LeftF C (TransGen E) ; ShareW C ⊆ A003.CoParticipation.LeftF C (TransGen E)` and `A003.CoParticipation.LeftF C (TransGen E) ; A003.CoParticipation.RightF C E` lies in
`transR C (TransGen E)`. -/
theorem exchange_of_conn {E : A → A → Prop}
    (hconn : ∀ u v, ShareW C u v → Relation.ReflTransGen E u v) :
    ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen E)) (ShareW C) (A003.CoParticipation.RightF C E)
      (transR C (Relation.TransGen E)) := by
  intro x z h
  obtain ⟨b, ⟨a, hx, hab⟩, ⟨c, e, hz⟩⟩ :=
    via_of_leftSat (S := A003.CoParticipation.RightF C E)
      (fun x m m' ⟨a, hx, h⟩ hK => ⟨a, hx, h.trans_left (hconn m m' hK)⟩) x z h
  exact ⟨a, c, hx, hz, hab.tail e⟩

/-- **Every-pair `TransGen` lifting, derived from the closure law by absorption** (the
correspondence analogue of A001's `all_transGen_of_tc_lift`): no covering hypothesis. -/
theorem all_tc_of_conn {E : A → A → Prop}
    (hconn : ∀ u v, ShareW C u v → Relation.ReflTransGen E u v) {a b : A} {x y : B}
    (ha : C a x) (hb : C b y) (h : Relation.TransGen (transR C E) x y) :
    Relation.TransGen E a b := by
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := tc_exact_of_exchange (exchange_of_conn hconn) x y h
  exact Relation.TransGen.trans_right (hconn a a₀ ⟨x, ha, ha₀⟩)
    (h₀.trans_left (hconn b₀ b ⟨y, hb₀, hb⟩))

/-- **The backward half of `zoom_corr_iff`, derived from the closure law** (zero-length routes by
connectivity, nonempty ones by `all_tc_of_conn`). -/
theorem zoom_corr_of_conn {E : A → A → Prop}
    (hconn : ∀ u v, ShareW C u v → Relation.ReflTransGen E u v) {a b : A} {x y : B}
    (ha : C a x) (hb : C b y) (h : Relation.ReflTransGen (transR C E) x y) :
    Relation.ReflTransGen E a b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h'
  · exact hconn a b ⟨_, ha, hb⟩
  · exact (all_tc_of_conn hconn ha hb h').to_reflTransGen

end General

/-! ## Separating examples -/

/-! **Without covering, closure exactness does not give the exchange** (the lead's candidate):
`m` participates in nothing; the fine route `a → m → b` is invisible coarsely. -/
namespace NoCover

inductive Fine | a | m | b | b' | c deriving DecidableEq
inductive Coarse | x | y | z deriving DecidableEq

open Fine Coarse

def C (p : Fine) (q : Coarse) : Prop :=
  (p = a ∧ q = x) ∨ (p = b ∧ q = y) ∨ (p = b' ∧ q = y) ∨ (p = c ∧ q = z)

def R (p q : Fine) : Prop := (p = a ∧ q = m) ∨ (p = m ∧ q = b) ∨ (p = b' ∧ q = c)

theorem not_covers : ¬ Organization.Grain.Covers C := by
  intro h; obtain ⟨q, hq⟩ := h m; simp [C] at hq

theorem transR_iff {p q : Coarse} : transR C R p q → p = y ∧ q = z := by
  rintro ⟨u, v, hu, hv, r⟩
  simp only [C, R] at hu hv r
  rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem tc_transR {p q : Coarse} (h : Relation.TransGen (transR C R) p q) : p = y ∧ q = z := by
  induction h with
  | single h => exact transR_iff h
  | tail _ h ih => exact ⟨ih.1, (transR_iff h).2⟩

/-- Closure exactness holds. -/
theorem exact : ∀ p q, Relation.TransGen (transR C R) p q →
    transR C (Relation.TransGen R) p q := by
  intro p q h
  obtain ⟨rfl, rfl⟩ := tc_transR h
  exact ⟨b', c, by simp [C], by simp [C], .single (by simp [R])⟩

theorem reach_a {p q : Fine} (h : Relation.TransGen R p q) (hp : p = a) : q = m ∨ q = b := by
  induction h with
  | single r => subst hp; simp [R] at r; simp [r]
  | tail _ r ih =>
    rcases ih with rfl | rfl <;> simp [R] at r <;> simp [r]

/-- The exchange fails: `a ⇝ b`, `b` and `b'` share `y`, `b' → c`, but no route from `x` to `z`. -/
theorem not_exchange :
    ¬ ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
      (transR C (Relation.TransGen R)) := by
  intro h
  have := h x z ⟨b', ⟨b, ⟨a, by simp [C], Relation.TransGen.tail (b := m) (.single (by simp [R])) (by simp [R])⟩,
    ⟨y, by simp [C], by simp [C]⟩⟩, ⟨c, by simp [R], by simp [C]⟩⟩
  obtain ⟨u, v, hu, hv, huv⟩ := this
  simp only [C] at hu hv
  have hu' : u = a := by rcases hu with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> simp_all
  have hv' : v = c := by rcases hv with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ <;> simp_all
  subst hv'
  rcases reach_a huv hu' with h | h <;> exact absurd h (by decide)

/-- **The forward half of `transR_tc_exact_iff` fails without covering.** -/
theorem forward_fails :
    ¬ Organization.Grain.Covers C ∧
    (∀ p q, Relation.TransGen (transR C R) p q → transR C (Relation.TransGen R) p q) ∧
    ¬ ExchangeVia (A003.CoParticipation.LeftF C (Relation.TransGen R)) (ShareW C) (A003.CoParticipation.RightF C R)
      (transR C (Relation.TransGen R)) :=
  ⟨not_covers, exact, not_exchange⟩

end NoCover

/-- **The `TransGen` lift does not need co-participant connectivity**: with no fine steps there is no
coarse route, so the lift is vacuous, while two co-participants are not connected. -/
theorem tc_lift_not_conn :
    (∀ (a b : Bool) (x y : Unit), (fun _ _ => True) a x → (fun _ _ => True) b y →
      Relation.TransGen (transR (fun (_ : Bool) (_ : Unit) => True) (fun _ _ => False)) x y →
      Relation.TransGen (fun (_ _ : Bool) => False) a b) ∧
    ¬ (∀ u v, ShareW (fun (_ : Bool) (_ : Unit) => True) u v →
      Relation.ReflTransGen (fun (_ _ : Bool) => False) u v) := by
  refine ⟨fun a b x y _ _ h => ?_, fun h => ?_⟩
  · cases h with
    | single h => obtain ⟨_, _, _, _, h⟩ := h; exact h.elim
    | tail _ h => obtain ⟨_, _, _, _, h⟩ := h; exact h.elim
  · have := h true false ⟨(), trivial, trivial⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 this with h | h
    · exact Bool.noConfusion h
    · cases h with
      | single h => exact h
      | tail _ h => exact h

/-! ## 3. Instances -/

/-! ### The graph of a map -/
section Graph
variable {α β : Type} (f : α → β)

theorem shareW_graph : ShareW (fun a b => f a = b) = ker f := by
  funext u v; apply propext; constructor
  · rintro ⟨w, hu, hv⟩; exact hu.trans hv.symm
  · intro h; exact ⟨f v, h, rfl⟩

theorem transR_graph_eq (R : α → α → Prop) : transR (fun a b => f a = b) R = push f R := by
  funext x y; exact propext (transR_graph f R x y)

theorem covers_graph : Organization.Grain.Covers (fun a b => f a = b) := fun a => ⟨f a, rfl⟩


example (R : α → α → Prop) :
    (∀ x y, Relation.TransGen (push f R) x y → push f (Relation.TransGen R) x y) ↔
      ExchangeInto (coR f (Relation.TransGen R)) f (Rco f R) (push f (Relation.TransGen R)) :=
  push_tc_exact_iff f R


example {E : α → α → Prop} :
    (∀ a b, Relation.ReflTransGen (Cascade.Abstraction.zoomRel E f) (f a) (f b) →
      Relation.ReflTransGen E a b) ↔ ∀ u v, f u = f v → Relation.ReflTransGen E u v :=
  zoom_exact_iff f

end Graph

/-! ### Region membership (A001) -/
section Regions
open Organization.Lift
variable {X : Type} (𝒱 : Set (Set X)) (R : X → X → Prop)

/-- Membership in a region of the family, as a correspondence. -/
def mem (x : X) (U : Set X) : Prop := x ∈ U ∧ U ∈ 𝒱

theorem transR_mem : transR (mem 𝒱) R = onRegions 𝒱 R := by
  funext U V; apply propext; constructor
  · rintro ⟨a, c, ⟨ha, hU⟩, ⟨hc, hV⟩, r⟩; exact ⟨hU, hV, a, ha, c, hc, r⟩
  · rintro ⟨hU, hV, a, ha, c, hc, r⟩; exact ⟨a, c, ⟨ha, hU⟩, ⟨hc, hV⟩, r⟩

theorem connected_iff_shareW :
    Connected 𝒱 R ↔ ∀ u v, ShareW (mem 𝒱) u v → Relation.ReflTransGen R u v := by
  constructor
  · rintro h u v ⟨V, ⟨hu, hV⟩, ⟨hv, -⟩⟩; exact h V hV u hu v hv
  · intro h V hV x hx y hy; exact h x y ⟨V, ⟨hx, hV⟩, ⟨hy, hV⟩⟩

variable {𝒱 R}

theorem src_mem {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) : U ∈ 𝒱 := by
  induction h with
  | single h => exact h.1
  | tail _ _ ih => exact ih

theorem tgt_mem {U W : Set X} (h : Relation.TransGen (onRegions 𝒱 R) U W) : W ∈ 𝒱 := by
  cases h with
  | single h => exact h.2.1
  | tail _ h => exact h.2.1


end Regions

end A003.CorrClosure
