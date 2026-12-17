import Research.Organized.LocalHull

/-!
# Dividing a service into window-local duties (B055)

Histories `x : ∀ i, X i`; an admitted family `Γ`; a whole requirement (the service) `W`;
windows `u : J → Set ι`, one per component.  A duty assignment is `D : J → Set (∀ i, X i)`;
it is *window-local* when each `D j` reads only `u j` (`RR18.LocalHull.ReadsOnly`).

* `Sound Γ W D`    : `Γ ∩ ⋂ j, D j ⊆ W`       (all comply ⇒ service)
* `Clears G D`     : `G ⊆ ⋂ j, D j`           (the intended histories meet every duty)
* `Faithful Γ W D` : `Γ ∩ W ⊆ ⋂ j, D j`       (no duty is breached while the service holds)

Main results: `division` (a sound clearing window-local assignment exists iff
`Γ ∩ H G ⊆ W`), `exact_division` / `exact_division_iff_relLocal` (sound and faithful iff
`Γ ∩ W` is hull-closed in `Γ`).  The hull `H` and `relLocal_iff` are those of
`RR18.LocalHull` (card am6vc59s), imported unchanged.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace B055.DutyDivision

open RR18.LocalHull

section General

variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

/-- Each duty `D j` depends only on the coordinates in its window `u j`. -/
def WindowLocal (D : J → Set (∀ i, X i)) : Prop := ∀ j, ReadsOnly (u j) (fun x => x ∈ D j)

/-- Sound on `Γ`: every admitted history in which all components comply has the service. -/
def Sound (Γ W : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop := Γ ∩ ⋂ j, D j ⊆ W

/-- Clears `G`: every history of `G` meets every duty. -/
def Clears (G : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop := G ⊆ ⋂ j, D j

/-- Faithful on `Γ`: no duty is breached in an admitted history that has the service. -/
def Faithful (Γ W : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) : Prop := Γ ∩ W ⊆ ⋂ j, D j

/-- The canonical assignment: component `j` must look, on its window, like some history of `G`. -/
def canon (G : Set (∀ i, X i)) (j : J) : Set (∀ i, X i) := {x | ∃ g ∈ G, AgreeOn (u j) x g}

theorem windowLocal_canon (G : Set (∀ i, X i)) : WindowLocal u (canon u G) := by
  intro j x y hxy
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).symm.trans (h i hi)⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, fun i hi => (hxy i hi).trans (h i hi)⟩

/-- The canonical assignment's conjunction is the hull. -/
theorem iInter_canon (G : Set (∀ i, X i)) : (⋂ j, canon u G j) = H u G := by
  ext x; simp [canon, H]

theorem clears_canon (G : Set (∀ i, X i)) : Clears G (canon u G) := by
  rw [Clears, iInter_canon]; exact subset_hull u G

/-- The conjunction of a window-local assignment is a window-local conjunction. -/
theorem localConj_iInter {D : J → Set (∀ i, X i)} (hD : WindowLocal u D) :
    LocalConj u (⋂ j, D j) :=
  ⟨fun j x => x ∈ D j, hD, fun _ => Set.mem_iInter⟩

/-- **Every clearing window-local assignment demands no more than the hull**: its conjunction
contains `H G`.  So the canonical assignment is the strictest clearing one. -/
theorem hull_subset_of_clears {G : Set (∀ i, X i)} {D : J → Set (∀ i, X i)}
    (hD : WindowLocal u D) (hG : Clears G D) : H u G ⊆ ⋂ j, D j :=
  hull_least u G _ (localConj_iInter u hD) hG

/-- **Division theorem.**  A window-local assignment that clears `G` and is sound on `Γ`
exists iff `Γ ∩ H G ⊆ W`.  (No hypothesis `G ⊆ Γ ∩ W` is needed for the equivalence.) -/
theorem division (Γ W G : Set (∀ i, X i)) :
    (∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Clears G D ∧ Sound Γ W D) ↔
      Γ ∩ H u G ⊆ W := by
  constructor
  · rintro ⟨D, hD, hG, hS⟩
    exact fun x ⟨hxΓ, hxH⟩ => hS ⟨hxΓ, hull_subset_of_clears u hD hG hxH⟩
  · intro h
    refine ⟨canon u G, windowLocal_canon u G, clears_canon u G, ?_⟩
    rw [Sound, iInter_canon]; exact h

/-- Sound and faithful together say exactly `Γ ∩ ⋂ D = Γ ∩ W`. -/
theorem sound_and_faithful_iff (Γ W : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) :
    Sound Γ W D ∧ Faithful Γ W D ↔ Γ ∩ ⋂ j, D j = Γ ∩ W := by
  constructor
  · rintro ⟨hS, hF⟩
    exact Set.Subset.antisymm (fun x hx => ⟨hx.1, hS hx⟩) (fun x hx => ⟨hx.1, hF hx⟩)
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [h] at hx; exact hx.2
    · rw [← h] at hx; exact hx.2

/-- **Exact division, as a corollary of the division theorem** (`G := Γ ∩ W`; faithful is
clearing `Γ ∩ W`). -/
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

/-- Hull-closedness of `Γ ∩ W` in `Γ`, two ways (the other inclusion is `subset_hull`). -/
theorem hullClosed_iff (Γ W : Set (∀ i, X i)) :
    Γ ∩ H u (W ∩ Γ) = W ∩ Γ ↔ Γ ∩ H u (Γ ∩ W) ⊆ W := by
  rw [Set.inter_comm W Γ]
  constructor
  · intro h x hx; rw [h] at hx; exact hx.2
  · intro h
    exact Set.Subset.antisymm (fun x hx => ⟨hx.1, h hx⟩)
      (fun x hx => ⟨hx.1, subset_hull u _ hx⟩)

/-- **Exact division is am6vc59s's `relLocal_iff`**: derived from it by reading `P j x` as
`x ∈ D j`. -/
theorem exact_division_iff_relLocal (Γ W : Set (∀ i, X i)) :
    (∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Γ ∩ ⋂ j, D j = Γ ∩ W) ↔
      Γ ∩ H u (W ∩ Γ) = W ∩ Γ := by
  rw [← relLocal_iff u Γ W]
  constructor
  · rintro ⟨D, hD, h⟩
    refine ⟨fun j x => x ∈ D j, hD, fun x hxΓ => ?_⟩
    constructor
    · intro hxW
      have : x ∈ Γ ∩ ⋂ j, D j := h ▸ ⟨hxΓ, hxW⟩
      exact Set.mem_iInter.1 this.2
    · intro hx
      have : x ∈ Γ ∩ W := h ▸ ⟨hxΓ, Set.mem_iInter.2 hx⟩
      exact this.2
  · rintro ⟨P, hP, h⟩
    refine ⟨fun j => {x | P j x}, hP, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxΓ, hx⟩; exact ⟨hxΓ, (h x hxΓ).2 hx⟩
    · rintro ⟨hxΓ, hx⟩; exact ⟨hxΓ, (h x hxΓ).1 hx⟩

/-- Consistency of the two routes. -/
example (Γ W : Set (∀ i, X i)) :
    Γ ∩ H u (W ∩ Γ) = W ∩ Γ ↔ Γ ∩ H u (Γ ∩ W) ⊆ W := by
  rw [← exact_division_iff_relLocal, exact_division]

/-- If `W` is not hull-closed in `Γ`, every sound window-local assignment breaches some duty in
an admitted history that has the service. -/
theorem breach_without_loss {Γ W : Set (∀ i, X i)} {x : ∀ i, X i}
    (hxΓ : x ∈ Γ) (hxH : x ∈ H u (Γ ∩ W)) (hxW : x ∉ W)
    (D : J → Set (∀ i, X i)) (hD : WindowLocal u D) (hS : Sound Γ W D) :
    ∃ y ∈ Γ ∩ W, ∃ j, y ∉ D j := by
  by_contra hc
  have hF : Clears (Γ ∩ W) D := fun y hy => Set.mem_iInter.2 fun j =>
    Classical.byContradiction fun hn => hc ⟨y, hy, j, hn⟩
  exact hxW (hS ⟨hxΓ, hull_subset_of_clears u hD hF hxH⟩)

/-! ### Location (zm8cn8yf), for duties given as sets of histories -/

/-- Located to `K`: every case of the evidence `J` breaches some duty of a component in `K`.
This generalizes the coordinatewise `CoordLocatedTo` below (B008's critic notion, whose duties
are `D i = {v | v i ∈ P i}`); see `locatedTo_coord`. -/
def LocatedTo (E : Set (∀ i, X i)) (D : J → Set (∀ i, X i)) (K : Set J) : Prop :=
  ∀ v ∈ E, ∃ j ∈ K, v ∉ D j

/-- Coordinatewise location (first stated by B008's critic, exp:59337f38…; its one definition now
lives here, and `Research/CriticWarranted.lean` imports it): every case of `E` breaks the
requirement `P i` of some component `i ∈ K`. -/
def CoordLocatedTo (E : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) : Prop :=
  ∀ v ∈ E, ∃ i ∈ K, v i ∉ P i

/-- Bridge: the coordinatewise notion is the special case of coordinatewise duties. -/
theorem locatedTo_coord (E : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) :
    CoordLocatedTo E P K ↔ LocatedTo E (fun i => {v : ∀ i, X i | v i ∈ P i}) K := Iff.rfl

end General

/-! ## The lost call -/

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

theorem G_sub_W : G ⊆ W := by
  rintro x (rfl | rfl) <;> simp [W, h1, h2]

theorem h3_not_W : h3 ∉ W := by simp [W, h3]

/-- `h3` agrees with `h1` on the controller window and with `h2` on the pump window. -/
theorem h3_mem_hull : h3 ∈ H win2 G := by
  intro j
  cases j
  · refine ⟨h1, Or.inl rfl, ?_⟩
    intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl
  · refine ⟨h2, Or.inr rfl, ?_⟩
    intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> rfl

/-- **Lost call, raw form.** Any controller test on `(m, s)` and pump test on `(r, d)` that both
pass `h1` and `h2` also pass `h3`. -/
theorem lost_call_tests (c p : Bool → Bool → Prop)
    (hc1 : c (h1 .m) (h1 .s)) (hp2 : p (h2 .r) (h2 .d)) :
    c (h3 .m) (h3 .s) ∧ p (h3 .r) (h3 .d) := ⟨hc1, hp2⟩

/-- **Lost call, window-local form.** Every window-local assignment clearing `{h1, h2}` is met
by `h3`, which lacks the service. -/
theorem lost_call (D : Two → Set Hist) (hD : WindowLocal win2 D) (hG : Clears G D) :
    (∀ j, h3 ∈ D j) ∧ h3 ∉ W :=
  ⟨fun j => Set.mem_iInter.1 (hull_subset_of_clears win2 hD hG h3_mem_hull) j, h3_not_W⟩

/-- No sound clearing window-local assignment on the restricted family `{h1, h2, h3}`. -/
theorem lost_call_no_division_Γ3 :
    ¬ ∃ D : Two → Set Hist, WindowLocal win2 D ∧ Clears G D ∧ Sound Γ3 W D := by
  rw [division]
  intro h
  exact h3_not_W (h ⟨by simp [Γ3], h3_mem_hull⟩)

/-- No sound clearing window-local assignment on the full cube. -/
theorem lost_call_no_division_univ :
    ¬ ∃ D : Two → Set Hist, WindowLocal win2 D ∧ Clears G D ∧ Sound Set.univ W D := by
  rw [division]
  intro h
  exact h3_not_W (h ⟨Set.mem_univ _, h3_mem_hull⟩)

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
    WindowLocal win2 dutyB ∧ Clears G dutyB ∧ Sound ΓLaw W dutyB := by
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

theorem remedy_law_exists :
    ∃ D : Two → Set Hist, WindowLocal win2 D ∧ Clears G D ∧ Sound ΓLaw W D :=
  ⟨dutyB, remedy_law⟩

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
    WindowLocal win3 chain ∧ Clears G chain ∧ Sound Set.univ W chain := by
  refine ⟨windowLocal_chain, ?_, sound_chain⟩
  rintro x (rfl | rfl) <;> simp [Set.mem_iInter, chain, imp, h1, h2] <;> intro j <;> cases j <;> simp

/-- The same through the division theorem. -/
theorem remedy_channel_hull : Set.univ ∩ H win3 G ⊆ W :=
  (division win3 Set.univ W G).1 ⟨chain, remedy_channel⟩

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
    have hc : x .m = true → x .s = true := Set.mem_iInter.1 hD .controller
    have hp : x .s = true → x .d = true := Set.mem_iInter.1 hD .pump
    exact hp (hc hm)

/-! ## No exact chain division -/

/-- `(1,1,0,0)` lies in the hull of `W` for the chain windows, yet violates `W`. -/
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

/-- **`W` is not window-local for the chain windows**: no window-local assignment is exactly `W`. -/
theorem no_exact_chain :
    ¬ ∃ D : Three → Set Hist, WindowLocal win3 D ∧ Set.univ ∩ ⋂ j, D j = Set.univ ∩ W := by
  rw [exact_division]
  intro h
  exact absurd (h ⟨trivial, chain_hull_witness⟩) (by simp [W])

/-- **Every sound chain-window assignment can be breached without loss of service.** -/
theorem chain_breach_without_loss (D : Three → Set Hist) (hD : WindowLocal win3 D)
    (hS : Sound Set.univ W D) : ∃ y ∈ (Set.univ : Set Hist) ∩ W, ∃ j, y ∉ D j :=
  breach_without_loss win3 (Set.mem_univ _) chain_hull_witness (by simp [W]) D hD hS

/-- Witness for the natural chain duties: a spurious command (`m = 0, s = 1`), received but not
delivered: the service holds, the pump's duty `r → d` is breached. -/
theorem spurious_command :
    mk false true true false ∈ W ∧ mk false true true false ∉ chain .pump := by
  simp [W, chain, imp]

/-- Same for the one-event windows `{m,s}`, `{s,d}` on `m, s, d`: `(1,1,0)` is in the hull of
`WA` but not in `WA`. -/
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

theorem oneEvent_breach_without_loss (D : Two → Set HistA) (hD : WindowLocal winA D)
    (hS : Sound Set.univ WA D) : ∃ y ∈ (Set.univ : Set HistA) ∩ WA, ∃ j, y ∉ D j :=
  breach_without_loss winA (Set.mem_univ _) oneEvent_hull_witness (by simp [WA, mkA]) D hD hS

theorem oneEvent_spurious :
    mkA false true false ∈ WA ∧ mkA false true false ∉ dutyA .pump := by
  simp [WA, dutyA, mkA]

/-! ## Violation without location -/

/-- Any evidence inside `{m = 1, d = 0}` breaches some chain duty in each of its cases. -/
theorem violation_of_failure (E : Set Hist) (hE : E ⊆ {x | x .m = true ∧ x .d = false}) :
    E ∩ (⋂ j, chain j) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hD
  have := sound_chain ⟨Set.mem_univ x, hD⟩ (hE hx).1
  rw [(hE hx).2] at this; exact Bool.false_ne_true this

/-- Receipt unknown: the evidence with receipt withdrawn. -/
def Eunk : Set Hist := {mk true true true false, mk true true false false}

theorem Eunk_failure : Eunk ⊆ {x | x .m = true ∧ x .d = false} := by
  rintro x (rfl | rfl) <;> simp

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

/-- Without the channel duty: `(1,1,0,0)` in the evidence meets every assigned duty, yet the
service failed. -/
theorem no_channel_unlocated :
    mk true true false false ∈ Eunk ∧ (∀ j, mk true true false false ∈ dutyB j) ∧
      mk true true false false ∉ W := by
  refine ⟨Or.inr rfl, ?_, by simp [W]⟩
  intro j; cases j <;> simp [dutyB, imp]

/-! ## Verdicts of a conditional duty "if `a` then `c`" on evidence `E` -/

section Verdicts

variable {α : Type}

def NeverArose (E : Set α) (a : α → Prop) : Prop := ∀ x ∈ E, ¬ a x
def Breached (E : Set α) (a c : α → Prop) : Prop := ∀ x ∈ E, a x ∧ ¬ c x
def Met (E : Set α) (a c : α → Prop) : Prop := ∀ x ∈ E, a x → c x
def Undetermined (E : Set α) (a c : α → Prop) : Prop :=
  ¬ NeverArose E a ∧ ¬ Breached E a c ∧ ¬ Met E a c

theorem met_of_neverArose {E : Set α} {a : α → Prop} (c : α → Prop) (h : NeverArose E a) :
    Met E a c := fun x hx ha => absurd ha (h x hx)

/-- On nonempty evidence, breached excludes met. -/
theorem not_met_of_breached {E : Set α} {a c : α → Prop} (hne : E.Nonempty)
    (h : Breached E a c) : ¬ Met E a c := by
  obtain ⟨x, hx⟩ := hne
  exact fun hm => (h x hx).2 (hm x hx (h x hx).1)

end Verdicts

/-- The pump's antecedent and consequent. -/
def called (x : Hist) : Prop := x .r = true
def delivered (x : Hist) : Prop := x .d = true

/-- A lost command: if receipt is observed false throughout the evidence, the pump's duty
never arose, hence is (vacuously) met. -/
theorem lost_command (E : Set Hist) (hE : ∀ x ∈ E, x .r = false) :
    NeverArose E called ∧ Met E called delivered := by
  have h : NeverArose E called := fun x hx hc => by
    simp only [called, hE x hx] at hc; exact Bool.false_ne_true hc
  exact ⟨h, met_of_neverArose _ h⟩

/-- Withdrawing the evidence of receipt leaves the pump's duty undetermined; each case alone is
never-arose or breached. -/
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

/-- **Met says nothing about readiness.** Two dispositions that differ when called produce the
same actual history on a night without a call; on it the duty is met under both; yet on a night
with a call one of them breaches. -/
theorem standby (f f' : Bool → Bool) (h0 : f false = false) (h0' : f' false = false)
    (h1 : f true ≠ f' true) (a b : Bool) :
    night f a b false = night f' a b false ∧
      Met {night f a b false} called delivered ∧ Met {night f' a b false} called delivered ∧
      (¬ Met {night f a b true} called delivered ∨ ¬ Met {night f' a b true} called delivered) := by
  refine ⟨by simp [night, h0, h0'], ?_, ?_, ?_⟩
  · exact (lost_command _ (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; rfl)).2
  · exact (lost_command _ (by intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; rfl)).2
  · have key : f true = false ∨ f' true = false := by
      cases hf : f true <;> cases hf' : f' true <;> simp_all
    rcases key with hk | hk
    · left; intro hm
      have := hm _ rfl (by simp [called, night])
      simp [delivered, night, hk] at this
    · right; intro hm
      have := hm _ rfl (by simp [called, night])
      simp [delivered, night, hk] at this

end B055.DutyDivision

#print axioms B055.DutyDivision.division
#print axioms B055.DutyDivision.hull_subset_of_clears
#print axioms B055.DutyDivision.exact_division
#print axioms B055.DutyDivision.exact_division_iff_relLocal
#print axioms B055.DutyDivision.hullClosed_iff
#print axioms B055.DutyDivision.breach_without_loss
#print axioms B055.DutyDivision.locatedTo_coord
#print axioms B055.DutyDivision.lost_call_tests
#print axioms B055.DutyDivision.lost_call
#print axioms B055.DutyDivision.lost_call_no_division_Γ3
#print axioms B055.DutyDivision.lost_call_no_division_univ
#print axioms B055.DutyDivision.remedy_one_event
#print axioms B055.DutyDivision.remedy_law_exists
#print axioms B055.DutyDivision.remedy_channel
#print axioms B055.DutyDivision.remedy_channel_hull
#print axioms B055.DutyDivision.no_exact_chain
#print axioms B055.DutyDivision.chain_breach_without_loss
#print axioms B055.DutyDivision.spurious_command
#print axioms B055.DutyDivision.no_exact_oneEvent
#print axioms B055.DutyDivision.oneEvent_breach_without_loss
#print axioms B055.DutyDivision.oneEvent_spurious
#print axioms B055.DutyDivision.violation_of_failure
#print axioms B055.DutyDivision.located_channel_pump
#print axioms B055.DutyDivision.not_located_singleton
#print axioms B055.DutyDivision.no_channel_unlocated
#print axioms B055.DutyDivision.lost_command
#print axioms B055.DutyDivision.withdrawn_receipt
#print axioms B055.DutyDivision.standby
