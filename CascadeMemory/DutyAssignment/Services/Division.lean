import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.DutyAssignment.Services.Location

/-!
# Dividing a service into window-local duties

Histories `x : ∀ i, X i`; an admitted family `Γ`; a whole requirement (the service) `W`; windows `u : J → Set ι`, one
per component.  A duty assignment is `D : J → Set (∀ i, X i)`; it is *window-local* when each `D j` reads only `u j`
(`Cascade.Form.Splits.LocalHull.ReadsOnly`).

`Sound`, `Clears` and `Faithful` are defined for histories of any type:

* `Sound Γ W D`: `Γ ∩ ⋂ j, D j ⊆ W` (if all comply, the service holds).
* `Clears G D`: `G ⊆ ⋂ j, D j` (the intended histories meet every duty).
* `Faithful Γ W D`: `Γ ∩ W ⊆ ⋂ j, D j` (no duty is breached while the service holds).

`division`: a sound clearing window-local assignment exists iff `Γ ∩ H G ⊆ W`.  The conjunction of every clearing
window-local assignment contains `H G` (`hull_subset_of_clears`), which is that of the canonical assignment
(`iInter_canon`).  `exact_division`: a sound and faithful one exists iff `Γ ∩ W` is hull-closed in `Γ`, stated as `Γ ∩
H (Γ ∩ W) ⊆ W`; by `hullClosed_iff` this is the condition of `Cascade.Form.Splits.LocalHull.relLocal_iff`, whose local
tests `P j x` are read here as `x ∈ D j`.  Otherwise every sound window-local assignment breaches some duty in an
admitted history that has the service (`breach_without_loss`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull

section General

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Each duty `D j` depends only on the coordinates in its window `u j`.  A window is what the duty's test reads, not
what its bearer controls. -/
def WindowLocal (D : J → Set (∀ i, X i)) : Prop := ∀ j, ReadsOnly (u j) (fun x => x ∈ D j)

/-- Sound on `Γ`: every admitted history in which all components comply has the service. -/
def Sound {H J : Type*} (Γ W : Set H) (D : J → Set H) : Prop := Γ ∩ ⋂ j, D j ⊆ W

/-- Clears `G`: every history of `G` meets every duty. -/
def Clears {H J : Type*} (G : Set H) (D : J → Set H) : Prop := G ⊆ ⋂ j, D j

/-- Faithful on `Γ`: no duty is breached in an admitted history that has the service. -/
def Faithful {H J : Type*} (Γ W : Set H) (D : J → Set H) : Prop := Γ ∩ W ⊆ ⋂ j, D j

/-- The canonical assignment: component `j` must look, on its window, like some history of `G`. -/
def canon (G : Set (∀ i, X i)) (j : J) : Set (∀ i, X i) := {x | ∃ g ∈ G, AgreeOn (u j) x g}

theorem windowLocal_canon (G : Set (∀ i, X i)) : WindowLocal u (canon u G) := by
  intro j x y hxy
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).symm.trans (h i hi)⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).trans (h i hi)⟩

theorem iInter_canon (G : Set (∀ i, X i)) : (⋂ j, canon u G j) = H u G := by
  ext x; simp [canon, H]

theorem clears_canon (G : Set (∀ i, X i)) : Clears G (canon u G) := by
  rw [Clears, iInter_canon]; exact subset_hull u G

theorem localConj_iInter {D : J → Set (∀ i, X i)} (hD : WindowLocal u D) :
    LocalConj u (⋂ j, D j) :=
  ⟨fun j x => x ∈ D j, hD, fun _ => Set.mem_iInter⟩

theorem hull_subset_of_clears {G : Set (∀ i, X i)} {D : J → Set (∀ i, X i)}
    (hD : WindowLocal u D) (hG : Clears G D) : H u G ⊆ ⋂ j, D j :=
  hull_least u G _ (localConj_iInter u hD) hG

theorem division (Γ W G : Set (∀ i, X i)) :
    (∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Clears G D ∧ Sound Γ W D) ↔
      Γ ∩ H u G ⊆ W := by
  constructor
  · rintro ⟨D, hD, hG, hS⟩
    exact fun x ⟨hxΓ, hxH⟩ => hS ⟨hxΓ, hull_subset_of_clears u hD hG hxH⟩
  · intro h
    refine ⟨canon u G, windowLocal_canon u G, clears_canon u G, ?_⟩
    rw [Sound, iInter_canon]; exact h

theorem sound_and_faithful_iff (Γ W : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) :
    Sound Γ W D ∧ Faithful Γ W D ↔ Γ ∩ ⋂ j, D j = Γ ∩ W := by
  constructor
  · rintro ⟨hS, hF⟩
    exact Set.Subset.antisymm (fun x hx => ⟨hx.1, hS hx⟩) (fun x hx => ⟨hx.1, hF hx⟩)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [h] at hx; exact hx.2
    · rw [← h] at hx; exact hx.2

theorem exact_division (Γ W : Set (∀ i, X i)) :
    (∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Γ ∩ ⋂ j, D j = Γ ∩ W) ↔
      Γ ∩ H u (Γ ∩ W) ⊆ W := by
  rw [← division u Γ W (Γ ∩ W)]
  constructor
  · rintro ⟨D, hD, h⟩
    obtain ⟨hS, hF⟩ := (sound_and_faithful_iff Γ W D).2 h
    exact ⟨D, hD, hF, hS⟩
  · rintro ⟨D, hD, hF, hS⟩
    exact ⟨D, hD, (sound_and_faithful_iff Γ W D).1 ⟨hS, hF⟩⟩

theorem hullClosed_iff (Γ W : Set (∀ i, X i)) :
    Γ ∩ H u (W ∩ Γ) = W ∩ Γ ↔ Γ ∩ H u (Γ ∩ W) ⊆ W := by
  rw [Set.inter_comm W Γ]
  constructor
  · intro h x hx; rw [h] at hx; exact hx.2
  · intro h
    exact Set.Subset.antisymm (fun x hx => ⟨hx.1, h hx⟩)
      (fun x hx => ⟨hx.1, subset_hull u _ hx⟩)

theorem breach_without_loss {Γ W : Set (∀ i, X i)} {x : ∀ i, X i}
    (hxΓ : x ∈ Γ) (hxH : x ∈ H u (Γ ∩ W)) (hxW : x ∉ W)
    (D : J → Set (∀ i, X i)) (hD : WindowLocal u D) (hS : Sound Γ W D) :
    ∃ y ∈ Γ ∩ W, ∃ j, y ∉ D j := by
  by_contra hc
  have hF : Clears (Γ ∩ W) D := fun y hy => Set.mem_iInter.2 fun j =>
    Classical.byContradiction fun hn => hc ⟨y, hy, j, hn⟩
  exact hxW (hS ⟨hxΓ, hull_subset_of_clears u hD hF hxH⟩)

end General

/-! ## The lost call

The history `h3` (mark reached and sent, neither received nor delivered) agrees with `h1` on the controller window and
with `h2` on the pump window, so every window-local assignment clearing `{h1, h2}` is met by it, and it lacks the
service (`lost_call`). -/

/-- Coordinates: mark reached, sent, received, delivered. -/
inductive Coord | m | s | r | d
  deriving DecidableEq

abbrev Hist := Coord → Bool

/-- `mk a b c e` is the history `(m, s, r, d) = (a, b, c, e)`. -/
def mk (a b c e : Bool) : Hist
  | .m => a | .s => b | .r => c | .d => e

@[simp] theorem mk_m (a b c e : Bool) : mk a b c e .m = a := rfl
@[simp] theorem mk_s (a b c e : Bool) : mk a b c e .s = b := rfl
@[simp] theorem mk_r (a b c e : Bool) : mk a b c e .r = c := rfl
@[simp] theorem mk_d (a b c e : Bool) : mk a b c e .d = e := rfl

theorem eta (x : Hist) : x = mk (x .m) (x .s) (x .r) (x .d) := by
  funext i; cases i <;> rfl

/-- The service: if the mark is reached, delivery happens. -/
def W : Set Hist := {x | x .m = true → x .d = true}

def h1 : Hist := mk true true true true
def h2 : Hist := mk false false false false
def h3 : Hist := mk true true false false

/-- The intended histories. -/
def G : Set Hist := {h1, h2}

/-- The restricted admitted family. -/
def Γ3 : Set Hist := {h1, h2, h3}

inductive Two | controller | pump
  deriving DecidableEq

def win2 : Two → Set Coord
  | .controller => {.m, .s}
  | .pump => {.r, .d}

theorem G_sub_W : Division.G ⊆ W := by
  rintro x (rfl | rfl) <;> simp [W, h1, h2]

theorem h3_not_W : h3 ∉ W := by simp [W, h3]

theorem h3_mem_hull : h3 ∈ H win2 Division.G := by
  intro j
  cases j
  · refine ⟨h1, Or.inl rfl, ?_⟩
    intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨h2, Or.inr rfl, ?_⟩
    intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

theorem lost_call (D : Two → Set Hist) (hD : WindowLocal win2 D) (hG : Clears Division.G D) :
    (∀ j, h3 ∈ D j) ∧ h3 ∉ W :=
  ⟨fun j => Set.mem_iInter.1 (hull_subset_of_clears win2 hD hG h3_mem_hull) j, h3_not_W⟩

theorem lost_call_no_division_Γ3 :
    ¬ ∃ D : Two → Set Hist, WindowLocal win2 D ∧ Clears Division.G D ∧ Sound Γ3 W D := by
  rw [division]
  intro h
  exact h3_not_W (h ⟨by simp [Γ3], h3_mem_hull⟩)

/-! ## Remedies -/

/-- Duty "if `a` then `c`" on two coordinates. -/
def imp (a c : Coord) : Set Hist := {x | x a = true → x c = true}

theorem readsOnly_imp (a c : Coord) (s : Set Coord) (ha : a ∈ s) (hc : c ∈ s) :
    ReadsOnly s (fun x : Hist => x ∈ imp a c) := by
  intro x y hxy
  simp only [imp, Set.mem_setOf_eq, hxy a ha, hxy c hc]

/-! ### (b) a law guaranteeing transmission: `Γ = {s = r}`, windows as in the lost call -/

def ΓLaw : Set Hist := {x | x .s = x .r}

def dutyB : Two → Set Hist
  | .controller => imp .m .s
  | .pump => imp .r .d

theorem remedy_law :
    WindowLocal win2 dutyB ∧ Clears Division.G dutyB ∧ Sound ΓLaw W dutyB := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; cases j
    · exact readsOnly_imp _ _ _ (by simp [win2]) (by simp [win2])
    · exact readsOnly_imp _ _ _ (by simp [win2]) (by simp [win2])
  · rintro x (rfl | rfl) <;> simp [Set.mem_iInter, dutyB, imp, h1, h2] <;> intro j <;> cases j <;> simp
  · rintro x ⟨hΓ, hD⟩ hm
    have hc : x ∈ imp .m .s := Set.mem_iInter.1 hD .controller
    have hp : x ∈ imp .r .d := Set.mem_iInter.1 hD .pump
    simp only [ΓLaw, Set.mem_setOf_eq] at hΓ
    exact hp (hΓ ▸ hc hm)

/-! ### (c) transmission as an assigned duty: channel window `{s, r}`, full cube -/

inductive Three | controller | channel | pump
  deriving DecidableEq

def win3 : Three → Set Coord
  | .controller => {.m, .s}
  | .channel => {.s, .r}
  | .pump => {.r, .d}

/-- The chain duties `m → s`, `s → r`, `r → d`. -/
def chain : Three → Set Hist
  | .controller => imp .m .s
  | .channel => imp .s .r
  | .pump => imp .r .d

theorem windowLocal_chain : WindowLocal win3 chain := by
  intro j; cases j
  · exact readsOnly_imp _ _ _ (by simp [win3]) (by simp [win3])
  · exact readsOnly_imp _ _ _ (by simp [win3]) (by simp [win3])
  · exact readsOnly_imp _ _ _ (by simp [win3]) (by simp [win3])

theorem sound_chain : Sound Set.univ W chain := by
  rintro x ⟨-, hD⟩ hm
  have h1' : x ∈ imp .m .s := Set.mem_iInter.1 hD .controller
  have h2' : x ∈ imp .s .r := Set.mem_iInter.1 hD .channel
  have h3' : x ∈ imp .r .d := Set.mem_iInter.1 hD .pump
  exact h3' (h2' (h1' hm))

theorem remedy_channel :
    WindowLocal win3 chain ∧ Clears Division.G chain ∧ Sound Set.univ W chain := by
  refine ⟨windowLocal_chain, ?_, sound_chain⟩
  rintro x (rfl | rfl) <;> simp [Set.mem_iInter, chain, imp, h1, h2] <;> intro j <;> cases j <;> simp

/-! ### (a) one event for sending and receipt: coordinates `m, s, d`, windows `{m,s}`, `{s,d}` -/

inductive CoordA | m | s | d
  deriving DecidableEq

abbrev HistA := CoordA → Bool

def mkA (a b e : Bool) : HistA
  | .m => a | .s => b | .d => e

def WA : Set HistA := {x | x .m = true → x .d = true}
def GA : Set HistA := {mkA true true true, mkA false false false}

def winA : Two → Set CoordA
  | .controller => {.m, .s}
  | .pump => {.s, .d}

def dutyA : Two → Set HistA
  | .controller => {x | x .m = true → x .s = true}
  | .pump => {x | x .s = true → x .d = true}

theorem remedy_one_event :
    WindowLocal winA dutyA ∧ Clears GA dutyA ∧ Sound Set.univ WA dutyA := by
  refine ⟨?_, ?_, ?_⟩
  · intro j x y hxy; cases j
    · simp only [dutyA, Set.mem_setOf_eq, hxy .m (by simp [winA]), hxy .s (by simp [winA])]
    · simp only [dutyA, Set.mem_setOf_eq, hxy .s (by simp [winA]), hxy .d (by simp [winA])]
  · rintro x (rfl | rfl) <;> simp [Set.mem_iInter] <;> intro j <;> cases j <;> simp [dutyA, mkA]
  · rintro x ⟨-, hD⟩ hm
    have hc : x .m = true → x .s = «true» := Set.mem_iInter.1 hD .controller
    have hp : x .s = true → x .d = «true» := Set.mem_iInter.1 hD .pump
    exact hp (hc hm)

/-! ## No exact chain division

For the chain windows `(1,1,0,0)` lies in the hull of `W` and not in `W`, and for the one-event windows `(1,1,0)` lies
in the hull of `WA` and not in `WA`.  The chain duties are breached without loss of service by a spurious command: mark
not reached, sent and received, not delivered (`spurious_command`). -/

theorem chain_hull_witness : mk true true false false ∈ H win3 (Set.univ ∩ W) := by
  intro j; cases j
  · refine ⟨mk true true true true, ⟨trivial, by simp [W]⟩, ?_⟩
    intro i hi; simp only [win3, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨mk false true false false, ⟨trivial, by simp [W]⟩, ?_⟩
    intro i hi; simp only [win3, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨mk false false false false, ⟨trivial, by simp [W]⟩, ?_⟩
    intro i hi; simp only [win3, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

theorem no_exact_chain :
    ¬ ∃ D : Three → Set Hist, WindowLocal win3 D ∧ Set.univ ∩ ⋂ j, D j = Set.univ ∩ W := by
  rw [exact_division]
  intro h
  exact absurd (h ⟨trivial, chain_hull_witness⟩) (by simp [W])

theorem spurious_command :
    mk false true true false ∈ W ∧ mk false true true false ∉ chain .pump := by
  simp [W, chain, imp]

theorem oneEvent_hull_witness : mkA true true false ∈ H winA (Set.univ ∩ WA) := by
  intro j; cases j
  · refine ⟨mkA true true true, ⟨trivial, by simp [WA, mkA]⟩, ?_⟩
    intro i hi; simp only [winA, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨mkA false true false, ⟨trivial, by simp [WA, mkA]⟩, ?_⟩
    intro i hi; simp only [winA, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

theorem no_exact_oneEvent :
    ¬ ∃ D : Two → Set HistA, WindowLocal winA D ∧ Set.univ ∩ ⋂ j, D j = Set.univ ∩ WA := by
  rw [exact_division]
  intro h
  exact absurd (h ⟨trivial, oneEvent_hull_witness⟩) (by simp [WA, mkA])

/-! ## Violation without location -/

/-- Receipt unknown: the evidence with receipt withdrawn. -/
def Eunk : Set Hist := {mk true true true false, mk true true false false}

theorem located_channel_pump : LocatedTo Eunk chain {.channel, .pump} := by
  rintro v (rfl | rfl)
  · exact ⟨.pump, by simp, by simp [chain, imp]⟩
  · exact ⟨.channel, by simp, by simp [chain, imp]⟩

theorem not_located_singleton (j : Three) : ¬ LocatedTo Eunk chain {j} := by
  intro h
  cases j
  · obtain ⟨k, hk, hn⟩ := h (mk true true true false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk; simp [chain, imp] at hn
  · obtain ⟨k, hk, hn⟩ := h (mk true true true false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk; simp [chain, imp] at hn
  · obtain ⟨k, hk, hn⟩ := h (mk true true false false) (Or.inr rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk; simp [chain, imp] at hn

/-! ## Verdicts of a conditional duty "if `a` then `c`" on evidence `E` -/

section Verdicts

variable {α : Type}

/-! On empty evidence `NeverArose`, `Breached` and `Met` all hold. -/

/-- In no case of the evidence did the duty apply. -/
def NeverArose (E : Set α) (a : α → Prop) : Prop := ∀ x ∈ E, ¬ a x
/-- In every case of the evidence the duty applied and its criterion `c` failed. -/
def Breached (E : Set α) (a c : α → Prop) : Prop := ∀ x ∈ E, a x ∧ ¬ c x
/-- In every case of the evidence in which the duty applied, its criterion `c` was satisfied; so it holds vacuously
where the duty never arose. -/
def Met (E : Set α) (a c : α → Prop) : Prop := ∀ x ∈ E, a x → c x
/-- The evidence settles none of the three: it retains a breach together with a case where the duty never arose, a case
where it was met, or both (`undetermined_iff_field`). -/
def Undetermined (E : Set α) (a c : α → Prop) : Prop :=
  ¬ NeverArose E a ∧ ¬ Breached E a c ∧ ¬ Met E a c

theorem met_of_neverArose {E : Set α} {a : α → Prop} (c : α → Prop) (h : NeverArose E a) :
    Met E a c := fun x hx ha => absurd ha (h x hx)

theorem not_met_of_breached {E : Set α} {a c : α → Prop} (hne : E.Nonempty)
    (h : Breached E a c) : ¬ Met E a c := by
  obtain ⟨x, hx⟩ := hne
  exact fun hm => (h x hx).2 (hm x hx (h x hx).1)

end Verdicts

/-- The pump's antecedent and consequent. -/
def called (x : Hist) : Prop := x .r = true
def delivered (x : Hist) : Prop := x .d = true

theorem withdrawn_receipt :
    Undetermined Eunk called delivered ∧
      ∀ x ∈ Eunk, NeverArose {x} called ∨ Breached {x} called delivered := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h; exact h (mk true true true false) (Or.inl rfl) (by simp [called])
  · intro h; exact (h (mk true true false false) (Or.inr rfl)).1 |> fun hc => by simp [called] at hc
  · intro h; exact absurd (h (mk true true true false) (Or.inl rfl) (by simp [called])) (by simp [delivered])
  · rintro x (rfl | rfl)
    · right; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; simp [called, delivered]
    · left; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; simp [called]

/-- The actual history of a night with marks `a`, sending `b`, receipt `c`, under pump
disposition `f` (delivery as a function of receipt). -/
def night (f : Bool → Bool) (a b c : Bool) : Hist := mk a b c (f c)

theorem standby (f f' : Bool → Bool) (h0 : f false = false) (h0' : f' false = false)
    (h1 : f true ≠ f' true) (a b : Bool) :
    night f a b false = night f' a b false ∧
      Met {night f a b false} called delivered ∧ Met {night f' a b false} called delivered ∧
      (¬ Met {night f a b true} called delivered ∨ ¬ Met {night f' a b true} called delivered) := by
  refine ⟨by simp [night, h0, h0'], ?_, ?_, ?_⟩
  · exact met_of_neverArose _ (by rintro _ rfl; simp [called, night])
  · exact met_of_neverArose _ (by rintro _ rfl; simp [called, night])
  · have key : f true = false ∨ f' true = «false» := by
      cases hf : f true <;> cases hf' : f' true <;> simp_all
    rcases key with hk | hk
    · left; intro hm
      have := hm _ rfl (by simp [called, night])
      simp [delivered, night, hk] at this
    · right; intro hm
      have := hm _ rfl (by simp [called, night])
      simp [delivered, night, hk] at this

end Cascade.DutyAssignment.Services.Division

#print axioms Cascade.DutyAssignment.Services.Division.division
#print axioms Cascade.DutyAssignment.Services.Division.hull_subset_of_clears
#print axioms Cascade.DutyAssignment.Services.Division.exact_division
#print axioms Cascade.DutyAssignment.Services.Division.hullClosed_iff
#print axioms Cascade.DutyAssignment.Services.Division.breach_without_loss
#print axioms Cascade.DutyAssignment.Services.Division.lost_call
#print axioms Cascade.DutyAssignment.Services.Division.lost_call_no_division_Γ3
#print axioms Cascade.DutyAssignment.Services.Division.remedy_one_event
#print axioms Cascade.DutyAssignment.Services.Division.remedy_channel
#print axioms Cascade.DutyAssignment.Services.Division.no_exact_chain
#print axioms Cascade.DutyAssignment.Services.Division.spurious_command
#print axioms Cascade.DutyAssignment.Services.Division.no_exact_oneEvent
#print axioms Cascade.DutyAssignment.Services.Division.located_channel_pump
#print axioms Cascade.DutyAssignment.Services.Division.not_located_singleton
#print axioms Cascade.DutyAssignment.Services.Division.withdrawn_receipt
#print axioms Cascade.DutyAssignment.Services.Division.standby
