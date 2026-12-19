import Organization.Correspondence
import Organization.Lift
import Cascade.Abstraction

/-! Copy of the statements and proofs under review from workspace a003-corr-closure,
`Research/A003/CorrClosure.lean` (sha256 555f2854...), sections 1, 2, 4 and the instances. -/

namespace A003.CorrClosure
open Cascade.Relational Organization.Incidence Organization.Correspondence

section General
variable {A B : Type} {C : A → B → Prop}

def coT (C : A → B → Prop) (T : A → A → Prop) (x : B) (b : A) : Prop := ∃ a, C a x ∧ T a b

def Tco (C : A → B → Prop) (R : A → A → Prop) (b : A) (z : B) : Prop := ∃ c, R b c ∧ C c z

theorem tgt_participates {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) {a b : A}
    (h : Relation.TransGen R a b) : ∃ y, C b y := by
  cases h with
  | single r => exact hR _ _ r
  | tail _ r => exact hR _ _ r

theorem tc_transR_of_tc {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) {a b : A} {x y : B}
    (h : Relation.TransGen R a b) (hx : C a x) (hy : C b y) :
    Relation.TransGen (transR C R) x y := by
  induction h generalizing y with
  | single r => exact .single ⟨_, _, hx, hy, r⟩
  | @tail b' c h' r ih =>
    obtain ⟨w, hw⟩ := tgt_participates hR h'
    exact (ih hw).tail ⟨b', c, hw, hy, r⟩

theorem tc_exact_of_exchange {R : A → A → Prop}
    (hx : ExchangeVia (coT C (Relation.TransGen R)) (ShareW C) (Tco C R)
      (transR C (Relation.TransGen R))) :
    ∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y := by
  intro x y h
  induction h with
  | single h => obtain ⟨a, c, ha, hc, r⟩ := h; exact ⟨a, c, ha, hc, .single r⟩
  | tail _ h ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    obtain ⟨b', c, hb', hc, r⟩ := h
    exact hx _ _ ⟨b', ⟨b, ⟨a, ha, hab⟩, ⟨_, hb, hb'⟩⟩, ⟨c, r, hc⟩⟩

theorem transR_tc_exact_iff_of_tgt {R : A → A → Prop} (hR : ∀ a b, R a b → ∃ y, C b y) :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (coT C (Relation.TransGen R)) (ShareW C) (Tco C R)
        (transR C (Relation.TransGen R)) := by
  refine ⟨fun h => ?_, tc_exact_of_exchange⟩
  rintro x z ⟨b', ⟨b, ⟨a, hx, hab⟩, ⟨y, hb, hb'⟩⟩, ⟨c, r, hz⟩⟩
  exact h x z ((tc_transR_of_tc hR hab hx hb).tail ⟨b', c, hb', hz, r⟩)

theorem transR_tc_exact_iff (hc : Organization.Grain.Covers C) {R : A → A → Prop} :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen R) x y) ↔
      ExchangeVia (coT C (Relation.TransGen R)) (ShareW C) (Tco C R)
        (transR C (Relation.TransGen R)) :=
  transR_tc_exact_iff_of_tgt (fun _ b _ => hc b)

def Rc (C : A → B → Prop) (R : A → A → Prop) (a b : A) : Prop := R a b ∧ ∃ y, C b y

theorem transR_Rc (R : A → A → Prop) : transR C (Rc C R) = transR C R := by
  funext x y; apply propext; constructor
  · rintro ⟨a, b, ha, hb, r, -⟩; exact ⟨a, b, ha, hb, r⟩
  · rintro ⟨a, b, ha, hb, r⟩; exact ⟨a, b, ha, hb, r, _, hb⟩

theorem Tco_Rc (R : A → A → Prop) : Tco C (Rc C R) = Tco C R := by
  funext b z; apply propext; constructor
  · rintro ⟨c, ⟨r, -⟩, hc⟩; exact ⟨c, r, hc⟩
  · rintro ⟨c, r, hc⟩; exact ⟨c, ⟨r, _, hc⟩, hc⟩

theorem transR_tc_exact_iff_restrict {R : A → A → Prop} :
    (∀ x y, Relation.TransGen (transR C R) x y → transR C (Relation.TransGen (Rc C R)) x y) ↔
      ExchangeVia (coT C (Relation.TransGen (Rc C R))) (ShareW C) (Tco C R)
        (transR C (Relation.TransGen (Rc C R))) := by
  have h := transR_tc_exact_iff_of_tgt (C := C) (R := Rc C R) (fun _ _ r => r.2)
  rwa [transR_Rc, Tco_Rc] at h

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

theorem via_of_leftSat {α μ γ : Type} {R : α → μ → Prop} {K : μ → μ → Prop} {S : μ → γ → Prop}
    (hr : ∀ a m m', R a m → K m m' → R a m') : ExchangeVia R K S (comp R S) := by
  rintro a c ⟨m', ⟨m, hR, hK⟩, hS⟩; exact ⟨m', hr a m m' hR hK, hS⟩

theorem exchange_of_conn {E : A → A → Prop}
    (hconn : ∀ u v, ShareW C u v → Relation.ReflTransGen E u v) :
    ExchangeVia (coT C (Relation.TransGen E)) (ShareW C) (Tco C E)
      (transR C (Relation.TransGen E)) := by
  intro x z h
  obtain ⟨b, ⟨a, hx, hab⟩, ⟨c, e, hz⟩⟩ :=
    via_of_leftSat (S := Tco C E)
      (fun x m m' ⟨a, hx, h⟩ hK => ⟨a, hx, h.trans_left (hconn m m' hK)⟩) x z h
  exact ⟨a, c, hx, hz, hab.tail e⟩

theorem all_tc_of_conn {E : A → A → Prop}
    (hconn : ∀ u v, ShareW C u v → Relation.ReflTransGen E u v) {a b : A} {x y : B}
    (ha : C a x) (hb : C b y) (h : Relation.TransGen (transR C E) x y) :
    Relation.TransGen E a b := by
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := tc_exact_of_exchange (exchange_of_conn hconn) x y h
  exact Relation.TransGen.trans_right (hconn a a₀ ⟨x, ha, ha₀⟩)
    (h₀.trans_left (hconn b₀ b ⟨y, hb₀, hb⟩))

end General

section Regions
open Organization.Lift
variable {X : Type} (𝒱 : Set (Set X)) (R : X → X → Prop)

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

theorem all_of_rtc_lift_iff' :
    (∀ U W, U ∈ 𝒱 → Relation.ReflTransGen (onRegions 𝒱 R) U W →
        All (fun a c => Relation.ReflTransGen R a c) U W) ↔ Connected 𝒱 R := by
  rw [connected_iff_shareW, ← zoom_corr_iff, transR_mem]
  constructor
  · intro h a b U W ha hb hr; exact h U W ha.2 hr a ha.1 b hb.1
  · intro h U W hU hr a ha b hb
    have hW : W ∈ 𝒱 := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with rfl | h'
      · exact hU
      · exact tgt_mem h'
    exact h a b U W ⟨ha, hU⟩ ⟨hb, hW⟩ hr

theorem all_transGen_of_tc_lift' (hconn : Connected 𝒱 R) {U W : Set X}
    (h : Relation.TransGen (onRegions 𝒱 R) U W) :
    All (fun a c => Relation.TransGen R a c) U W := by
  intro a ha c hc
  have h' : Relation.TransGen (transR (mem 𝒱) R) U W := by rw [transR_mem]; exact h
  exact all_tc_of_conn ((connected_iff_shareW 𝒱 R).1 hconn) ⟨ha, src_mem h⟩ ⟨hc, tgt_mem h⟩ h'

end Regions

end A003.CorrClosure
