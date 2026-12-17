import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Incidence
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.II.Applicable
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Layers

/-!
# Book II · What additional structure lets an account express adjacency or connection among organized
# candidate bearers (2March08)

STATUS: 2March08 Steward construction, proposed, **not seated** (review repairs r1, r2, r3). Imports Book II
`Incidence` (the `OrgAccount` field), Book II `Applicable` (2March07 `ProjStep`, used at its accepted generic
scope) and the new Book I `Layers` (generic relation lemmas). No location, boundary, contact, distance, role,
presence or physical law is **earned** here. Rivals B and C introduce an uninterpreted second incidence and
a contact primitive only as **named rival premises** under test. Every whole and member is a **candidate**
index of a declared type. A repeated constant names a candidate within one account; it is never evidence of
the same bearer in another account or at another grain.

## The question and why this test comes first

The current adjacency readings in `Incidence` (`AdjPrim`, `AdjSharedMember`, `AdjCoMem`, `AdjOverlap`,
`AdjOneStep g`, `AdjUnmediated g`) are functions of the account's fields (`mem`, `sub`, `lmm`, `lww`, `lmw`)
or steps of a route grammar built from them. The separations among co-membership, overlap, step, route and
reach are already proved (`Incidence.Examples`). The nearest consequential test is whether the current
account can express the smallest configuration that an adjacency distinct from connection must express:
`Row R A B C` (`R A B`, `R B C`, `¬ R A C`), with no two of the wholes joined. The answer decides whether
adjacency can be *derived* or must be *supplied*. It also decides whether the Owner's proposed conversion
between adjacency and connection (queue item 34) is expressible.

## Results

* **§1–§2 Obstruction at its scope.**
  - A reading is *label-free* when every account automorphism (bijections of members and wholes preserving
    all five fields) preserves its verdicts (`LabelFree`). Overlap, whole links, and reach in each grammar
    and in their union are label-free (`labelFree_overlap`, `labelFree_lww`, `labelFree_conn_*`).
  - **In any account with an automorphism fixing `A` and sending `B` to `C`, no label-free reading
    satisfies the row** (`no_labelFree_row_of_auto`). The same holds for an automorphism fixing `C` and
    sending `B` to `A` (`no_labelFree_row_of_auto'`, from review). A label-free row at `A, B, C` therefore
    rules out the first kind of automorphism (`labelFree_row_forces_asymmetry`); that is a necessary
    condition, not a sufficient one. The three-whole account `D3` with one
    member each has such an automorphism, and in it nothing joins any two wholes (`d3_unjoined`,
    `no_labelFree_row`).
  - If the orders `A B C` and `A C B` are both admitted as descriptions of one account, no function of the
    account matches both (`account_underdetermines_row`). This is pure logic: that both describe `D3` is the
    premise of the adverse description X1, not a theorem. Some pairs of row descriptions are compatible
    (`A B C` and `C B A`, `rows_compatible`).
  - **Escapes, reclassified.** Some accounts without such automorphisms admit label-free row readings: a
    self-mark (`marks_row`) or a second member of `B` alone (`count_row`, from review). Their first
    unsupported premise is that the asymmetry is evidence of adjacency. So, taking `D3` as a legitimate
    description of three wholes in a row and "derivation" as a label-free reading, no derivation of adjacency
    from the current fields serves every account. A row in an account with such an automorphism must be
    supplied.
* **Inside a grammar ⇒ connected.** Every reading contained in the steps of a grammar implies connection in
  it (Book I `Layers.linked_of_le_connected`). So "adjacent yet not connected" needs a relation outside the
  route grammar (`step_reading_connects`).
* **§3 Rival A — a supplied register.** A supplied relation outside every route grammar expresses the row
  with nothing joined (`register_row`) and breaks the `D3` symmetry (`register_breaks_swap`). Its warrant is
  external.
* **§4 Rival B — an uninterpreted second incidence `inc₂`.**
  - `SecondShared` (distinct wholes sharing an `inc₂`-element and no member) is derived from `inc₂` and
    expresses the row (`second_incidence_row`).
  - It is connection-free in the membership grammar and becomes connection when `inc₂` is admitted to the
    route grammar (`secondShared_conn_of_passable`).
  - That admission is grammar-wide, not pair-local: the non-row pair `A, C` becomes connected too
    (`passable_not_pairwise`).
  - Reading `inc₂` as a boundary is the deferred interface incidence (B2-R13, X-04).
* **§5 Rival C — a contact primitive (comparator).**
  - Under `Overlap ⇒ con`, contact is exactly contact without a shared member, or overlap (`con_split`). This
    is an excluded-middle identity under the premise.
  - Contact is blind to a joining link by construction (`con_blind_to_join`).
* **§6 Rival D — a register gated by a feature (Owner H).**
  - Under `Layers.Gated nbr fe lww`, a link is a register pair with the feature (`gate_link_iff`, a
    restatement), and register-with-feature is connection (`gate_conn`).
  - One account has three cells: a register pair unjoined; a register pair linked; a register pair without
    the feature yet connected through a third whole (`gate_triangle`).
  - A connected pair that is not a register pair occurs once a fifth whole is added (`L3_cell`, from review).
  - **The gate is always satisfiable by taking the feature to be the link itself**, for every register
    containing the links (`gated_trivial`). A gated formulation therefore has content only when register and
    feature are warranted independently of the links.
    A given register and feature need not gate the links (`gate_not_automatic`).
* **§7 Two wholes together (Owner F).**
  - Admitting a composite whole (members of `U` and `V`; `U, V` its subwholes) leaves every field on pairs of
    old candidates unchanged and keeps `U, V` distinct (`adjoin_keeps`).
  - It joins `U, V` in the incidence grammar (`adjoin_joins`, `adjoin_example`) and in the nesting grammar
    (`adjoin_nest`). In the example `E2` it does not join them in the link grammar (`adjoin_example`). A
    composite admitted to the account *is* a connection in those grammars, not independent evidence of one.
  - Across grains (2March07 `ProjStep`, generic scope):
    - reach projects (`reach_projects`);
    - a register pair projects at distinct images (`register_projects`);
    - a merged pair is invisible (`projStep_congr_offdiag`, `merge_forgets_register`);
    - a fine non-register pair can have images that are a coarse register pair, realized by another fine
      pair (`merge_nonregister_images`).
* **§8 Witnesses.**
  - A whole-level register realized at some representatives can hold in every account with no specified
    member pair common to all (`rep_every_no_common`).
  - A register and a feature recorded in different accounts pool to a link in neither
    (`pooled_register_feature`).
* **§9 Three explanations of a changed verdict.**
  - One distinction, two static accounts: register entailed, connection mixed (`static_family`).
  - A coarser distinction that forgets links identifies the two accounts (`forget_links_identifies`).
  - The four statuses ignore any reordering of the accounts (`Layers.status_swap`, `no_order_in_family`), so
    a before/after reading needs added structure (a Book III dependency).
* **§10 Labels.** The same constant can name candidates with different members in two accounts
  (`label_not_identity`).

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookII.AdjConn

open Cascade.QuestionStatus CascadeGen9.BookI CascadeGen9.BookI.OneStep CascadeGen9.BookI.Reach
  CascadeGen9.BookI.Layers CascadeGen9.BookII.Incidence

universe u v w

/-! ## §0 The union of the current route grammars -/

section Grammar

variable {M : Type u} {W : Type v}

/-- The union of the incidence, link and nesting grammars of one account. "Joined" below means
reach in this union unless a grammar is named. -/
def allSteps (X : OrgAccount M W) : M ⊕ W → M ⊕ W → Prop :=
  fun p q => X.inc p q ∨ X.links p q ∨ X.nest p q

/-- **Every reading inside the steps of a grammar connects** (Book I `Layers.linked_of_le_connected`).
"Adjacent yet not connected" in grammar `g` is therefore impossible for any reading that is a `g`-step. -/
theorem step_reading_connects {α : Type u} {A g : α → α → Prop} (hA : ∀ x y, A x y → Connected g x y)
    {x y : α} (h : A x y) : Conn g x y :=
  linked_of_le_connected hA h

end Grammar

/-! ## §1 Automorphisms and label-free readings -/

/-- **The row pattern** for a relation `R` on three candidates. -/
def Row {W : Type v} (R : W → W → Prop) (A B C : W) : Prop := R A B ∧ R B C ∧ ¬ R A C

section Auto

variable {M : Type u} {W : Type v}

/-- **An account automorphism**: bijections of members and wholes preserving all five fields. -/
structure Auto (X : OrgAccount M W) where
  e : M ≃ M
  f : W ≃ W
  mem : ∀ a w, X.mem (e a) (f w) ↔ X.mem a w
  sub : ∀ v w, X.sub (f v) (f w) ↔ X.sub v w
  lmm : ∀ a b, X.lmm (e a) (e b) ↔ X.lmm a b
  lww : ∀ v w, X.lww (f v) (f w) ↔ X.lww v w
  lmw : ∀ a w, X.lmw (e a) (f w) ↔ X.lmw a w

variable {X : OrgAccount M W}

/-- The automorphism on the two-sorted vertex type. -/
def Auto.sm (φ : Auto X) : M ⊕ W ≃ M ⊕ W := Equiv.sumCongr φ.e φ.f

@[simp] theorem Auto.sm_inl (φ : Auto X) (a : M) : φ.sm (.inl a) = .inl (φ.e a) := rfl
@[simp] theorem Auto.sm_inr (φ : Auto X) (w : W) : φ.sm (.inr w) = .inr (φ.f w) := rfl

theorem Auto.inc (φ : Auto X) (p q : M ⊕ W) : X.inc (φ.sm p) (φ.sm q) ↔ X.inc p q := by
  rcases p with a | v <;> rcases q with b | w
  · exact Iff.rfl
  · exact φ.mem a w
  · exact φ.mem b v
  · exact Iff.rfl

theorem Auto.links (φ : Auto X) (p q : M ⊕ W) : X.links (φ.sm p) (φ.sm q) ↔ X.links p q := by
  rcases p with a | v <;> rcases q with b | w
  · exact φ.lmm a b
  · exact φ.lmw a w
  · exact Iff.rfl
  · exact φ.lww v w

theorem Auto.nest (φ : Auto X) (p q : M ⊕ W) : X.nest (φ.sm p) (φ.sm q) ↔ X.nest p q := by
  rcases p with a | v <;> rcases q with b | w
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact or_congr (φ.sub v w) (φ.sub w v)

theorem Auto.allSteps (φ : Auto X) (p q : M ⊕ W) :
    allSteps X (φ.sm p) (φ.sm q) ↔ allSteps X p q :=
  or_congr (φ.inc p q) (or_congr (φ.links p q) (φ.nest p q))

/-- **A label-free reading** on wholes: every account automorphism preserves its verdicts. -/
def LabelFree (R : OrgAccount M W → W → W → Prop) : Prop :=
  ∀ (X : OrgAccount M W) (φ : Auto X) (v w : W), R X (φ.f v) (φ.f w) ↔ R X v w

theorem labelFree_overlap : LabelFree (fun (X : OrgAccount M W) v w => X.Overlap v w) := by
  intro X φ v w
  constructor
  · rintro ⟨a, h1, h2⟩
    exact ⟨φ.e.symm a, (φ.mem _ v).mp (by simpa using h1), (φ.mem _ w).mp (by simpa using h2)⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨φ.e a, (φ.mem a v).mpr h1, (φ.mem a w).mpr h2⟩

theorem labelFree_lww : LabelFree (fun (X : OrgAccount M W) v w => X.lww v w) :=
  fun _ φ v w => φ.lww v w

theorem labelFree_conn_inc : LabelFree (fun (X : OrgAccount M W) v w => Conn X.inc (.inr v) (.inr w)) :=
  fun _ φ v w => linked_map_iff φ.sm (φ.inc) (x := .inr v) (y := .inr w)

theorem labelFree_conn_links :
    LabelFree (fun (X : OrgAccount M W) v w => Conn X.links (.inr v) (.inr w)) :=
  fun _ φ v w => linked_map_iff φ.sm (φ.links) (x := .inr v) (y := .inr w)

theorem labelFree_conn_nest :
    LabelFree (fun (X : OrgAccount M W) v w => Conn X.nest (.inr v) (.inr w)) :=
  fun _ φ v w => linked_map_iff φ.sm (φ.nest) (x := .inr v) (y := .inr w)

theorem labelFree_conn_all :
    LabelFree (fun (X : OrgAccount M W) v w => Conn (allSteps X) (.inr v) (.inr w)) :=
  fun _ φ v w => linked_map_iff φ.sm (φ.allSteps) (x := .inr v) (y := .inr w)

/-- **The obstruction, general form.** If an account has an automorphism fixing `A` and sending `B` to `C`,
no label-free reading satisfies the row there. -/
theorem no_labelFree_row_of_auto (R : OrgAccount M W → W → W → Prop) (hR : LabelFree R)
    (φ : Auto X) {A B C : W} (hA : φ.f A = A) (hB : φ.f B = C) : ¬ Row (R X) A B C := by
  rintro ⟨hAB, -, hAC⟩
  have := (hR X φ A B).mpr hAB
  rw [hA, hB] at this
  exact hAC this

/-- **The obstruction, mirror form** (re-review 2 probe, adopted): an automorphism fixing `C` and sending `B`
to `A` also blocks the row. -/
theorem no_labelFree_row_of_auto' (R : OrgAccount M W → W → W → Prop) (hR : LabelFree R)
    (φ : Auto X) {A B C : W} (hC : φ.f C = C) (hB : φ.f B = A) : ¬ Row (R X) A B C := by
  rintro ⟨-, hBC, hAC⟩
  have := (hR X φ B C).mpr hBC
  rw [hB, hC] at this
  exact hAC this

/-- **Contrapositive** (re-review probe, adopted): a label-free row at `A, B, C` excludes every automorphism
fixing `A` and sending `B` to `C`. A necessary condition only: an account can lack such automorphisms and
still admit no label-free row (re-review 2 counterexample, via `no_labelFree_row_of_auto'`). -/
theorem labelFree_row_forces_asymmetry (R : OrgAccount M W → W → W → Prop) (hR : LabelFree R)
    {A B C : W} (h : Row (R X) A B C) : ¬ ∃ φ : Auto X, φ.f A = A ∧ φ.f B = C :=
  fun ⟨φ, hA, hB⟩ => no_labelFree_row_of_auto R hR φ hA hB h

end Auto

/-! ## §2 The row obstruction -/

namespace D3Ex

/-- Three candidate wholes. -/
inductive W3 | A | B | C
  deriving DecidableEq

instance : Fintype W3 := Fintype.ofList [.A, .B, .C] (by intro x; cases x <;> simp)

/-- Their members. -/
inductive M3 | a | b | c
  deriving DecidableEq

instance : Fintype M3 := Fintype.ofList [.a, .b, .c] (by intro x; cases x <;> simp)

open W3 M3

def memD : M3 → W3 → Bool
  | .a, .A | .b, .B | .c, .C => true
  | _, _ => false

/-- **`D3`**: three wholes with one member each; no nesting and no links. -/
def D3 : OrgAccount M3 W3 where
  mem x y := memD x y = true
  sub _ _ := False
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

def swW : W3 → W3
  | .A => .A | .B => .C | .C => .B

def swM : M3 → M3
  | .a => .a | .b => .c | .c => .b

theorem swW_inv (x : W3) : swW (swW x) = x := by cases x <;> rfl
theorem swM_inv (x : M3) : swM (swM x) = x := by cases x <;> rfl

/-- **Swapping `B` and `C` (with their members) is an automorphism of `D3`.** -/
def swapBC : Auto D3 where
  e := ⟨swM, swM, swM_inv, swM_inv⟩
  f := ⟨swW, swW, swW_inv, swW_inv⟩
  mem x y := by cases x <;> cases y <;> exact Iff.rfl
  sub _ _ := Iff.rfl
  lmm _ _ := Iff.rfl
  lww _ _ := Iff.rfl
  lmw _ _ := Iff.rfl

/-- **A label-free reading cannot tell `A, B` from `A, C` in `D3`.** -/
theorem labelFree_AB_iff_AC (R : OrgAccount M3 W3 → W3 → W3 → Prop) (hR : LabelFree R) :
    R D3 .A .B ↔ R D3 .A .C :=
  (hR D3 swapBC .A .B).symm

/-- **No label-free reading expresses the row** in `D3` (`no_labelFree_row_of_auto` at `swapBC`). -/
theorem no_labelFree_row (R : OrgAccount M3 W3 → W3 → W3 → Prop) (hR : LabelFree R) :
    ¬ Row (R D3) .A .B .C :=
  no_labelFree_row_of_auto R hR swapBC rfl rfl

/-- **Two incompatible row descriptions of one account.** If the orders `A B C` and `A C B` are both admitted
as descriptions of `D3`, no function of the account matches both. The statement is pure logic (it uses no
property of `D3`); that both orders describe `D3` is the premise of the adverse description X1. -/
theorem account_underdetermines_row (R : OrgAccount M3 W3 → W3 → W3 → Prop) :
    ¬ (Row (R D3) .A .B .C ∧ Row (R D3) .A .C .B) :=
  fun ⟨⟨hAB, _, _⟩, ⟨_, _, hnAB⟩⟩ => hnAB hAB

/-- Boolean table of `allSteps D3`. -/
def gD : M3 ⊕ W3 → M3 ⊕ W3 → Bool
  | .inl x, .inr y => memD x y
  | .inr y, .inl x => memD x y
  | _, _ => false

theorem gD_sound : ∀ p q, allSteps D3 p q → gD p q = true := by
  rintro (x | y) (x' | y') (h | h | h)
  all_goals first | exact h | exact h.elim | (rcases h with h | h <;> exact h.elim)

/-- The candidate pair `{a, A}` is closed under the undirected steps of `D3`. -/
def compA : M3 ⊕ W3 → Bool := fun p => p == .inl .a || p == .inr .A
def compB : M3 ⊕ W3 → Bool := fun p => p == .inl .b || p == .inr .B

theorem closed_of_table (S : M3 ⊕ W3 → Bool)
    (hS : ∀ p q, S p = true → (gD p q || gD q p) = true → S q = true) :
    ∀ p q, S p = true → Connected (allSteps D3) p q → S q = true := by
  intro p q hp h
  refine hS p q hp ?_
  rcases h with h | h
  · simp [gD_sound p q h]
  · simp [gD_sound q p h]

/-- **Nothing joins any two of the three wholes** in `D3`, in the union of all three grammars. -/
theorem d3_unjoined :
    ¬ Conn (allSteps D3) (.inr .A) (.inr .B) ∧ ¬ Conn (allSteps D3) (.inr .B) (.inr .C) ∧
      ¬ Conn (allSteps D3) (.inr .A) (.inr .C) :=
  ⟨not_linked_of_closed compA (closed_of_table compA (by decide)) rfl rfl,
    not_linked_of_closed compB (closed_of_table compB (by decide)) rfl rfl,
    not_linked_of_closed compA (closed_of_table compA (by decide)) rfl rfl⟩

/-- **The three readings proved label-free in §1 fail the row in `D3`** (instances of
`no_labelFree_row`; the other `Incidence` readings are covered once shown label-free). -/
theorem current_readings_fail_row :
    ¬ Row D3.Overlap .A .B .C ∧ ¬ Row D3.lww .A .B .C ∧
      ¬ Row (fun v w => Conn (allSteps D3) (.inr v) (.inr w)) .A .B .C :=
  ⟨no_labelFree_row _ labelFree_overlap, no_labelFree_row _ labelFree_lww,
    no_labelFree_row _ labelFree_conn_all⟩

/-- `D3` with one unary mark: a self-link on `B`. -/
def D3m : OrgAccount M3 W3 := { D3 with lww := fun v w => v = .B ∧ w = .B }

/-- The mark-parity reading: distinct wholes of which exactly one is marked. -/
def MarkParity (X : OrgAccount M3 W3) (v w : W3) : Prop := v ≠ w ∧ (X.lww v v ↔ ¬ X.lww w w)

theorem labelFree_markParity : LabelFree MarkParity := by
  intro X φ v w
  unfold MarkParity
  rw [φ.lww v v, φ.lww w w]
  exact and_congr ⟨fun h hvw => h (by rw [hvw]), fun h hvw => h (φ.f.injective hvw)⟩ Iff.rfl

/-- **Escape through a unary mark.** With a self-mark on `B`, the label-free mark-parity reading gives the
row while nothing joins `A, C`. The first unsupported premise is that the mark is evidence of adjacency
(read as a position it is a location premise, B2-R14). -/
theorem marks_row :
    Row (MarkParity D3m) .A .B .C ∧
      ¬ Conn (allSteps D3m) (.inr .A) (.inr .C) := by
  refine ⟨⟨⟨by decide, by simp [D3m]⟩, ⟨by decide, by simp [D3m]⟩, fun h => ?_⟩, ?_⟩
  · exact absurd h.2 (by simp [D3m, D3])
  · have hs : ∀ p q, allSteps D3m p q → gD p q = true ∨ (p = .inr .B ∧ q = .inr .B) := by
      rintro (x | y) (x' | y') (h | h | h)
      all_goals first
        | exact Or.inl h
        | exact h.elim
        | (rcases h with h | h <;> exact h.elim)
        | (right; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    refine not_linked_of_closed compA (fun p q hp h => ?_) rfl rfl
    have key : ∀ p q, compA p = true → allSteps D3m p q ∨ allSteps D3m q p → compA q = true := by
      intro p q hp h
      rcases h with h | h
      · rcases hs p q h with h | ⟨rfl, rfl⟩
        · exact (by decide : ∀ p q, compA p = true → gD p q = true → compA q = true) p q hp h
        · exact hp
      · rcases hs q p h with h | ⟨rfl, rfl⟩
        · exact (by decide : ∀ p q, compA p = true → gD q p = true → compA q = true) p q hp h
        · exact hp
    exact key p q hp h

/-- Two distinct members (a count of at least two). -/
def Two {M : Type u} {W : Type v} (X : OrgAccount M W) (w : W) : Prop :=
  ∃ x y, x ≠ y ∧ X.mem x w ∧ X.mem y w

/-- The count-parity reading: distinct wholes of which exactly one has two members. -/
def CountParity {M : Type u} {W : Type v} (X : OrgAccount M W) (v w : W) : Prop :=
  v ≠ w ∧ (Two X v ↔ ¬ Two X w)

theorem two_auto {M : Type u} {W : Type v} (X : OrgAccount M W) (φ : Auto X) (w : W) :
    Two X (φ.f w) ↔ Two X w := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    refine ⟨φ.e.symm x, φ.e.symm y, fun h => hxy (φ.e.symm.injective h), ?_, ?_⟩
    · exact (φ.mem _ w).mp (by simpa using hx)
    · exact (φ.mem _ w).mp (by simpa using hy)
  · rintro ⟨x, y, hxy, hx, hy⟩
    exact ⟨φ.e x, φ.e y, fun h => hxy (φ.e.injective h), (φ.mem x w).mpr hx, (φ.mem y w).mpr hy⟩

theorem labelFree_countParity {M : Type u} {W : Type v} :
    LabelFree (fun (X : OrgAccount M W) v w => CountParity X v w) := by
  intro X φ v w
  show CountParity X (φ.f v) (φ.f w) ↔ CountParity X v w
  unfold CountParity
  rw [two_auto X φ v, two_auto X φ w]
  exact and_congr ⟨fun h hvw => h (by rw [hvw]), fun h hvw => h (φ.f.injective hvw)⟩ Iff.rfl

/-- Members of `Q`: `B` has two. -/
inductive M4 | a | b | b' | c
  deriving DecidableEq

instance : Fintype M4 := Fintype.ofList [.a, .b, .b', .c] (by intro x; cases x <;> simp)

def memQB : M4 → W3 → Bool
  | .a, .A | .b, .B | .b', .B | .c, .C => true
  | _, _ => false

/-- **`Q`**: like `D3` but `B` has two members. No links, no nesting, no marks. -/
def Q : OrgAccount M4 W3 where
  mem x y := memQB x y = true
  sub _ _ := False
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

theorem two_B : Two Q .B := ⟨.b, .b', by decide, rfl, rfl⟩

theorem not_two_A : ¬ Two Q .A := by
  rintro ⟨x, y, hxy, hx, hy⟩
  change memQB x .A = true at hx; change memQB y .A = true at hy
  revert hxy hx hy; revert x y; decide

theorem not_two_C : ¬ Two Q .C := by
  rintro ⟨x, y, hxy, hx, hy⟩
  change memQB x .C = true at hx; change memQB y .C = true at hy
  revert hxy hx hy; revert x y; decide

def tQ : M4 ⊕ W3 → M4 ⊕ W3 → Bool
  | .inl x, .inr y => memQB x y
  | .inr y, .inl x => memQB x y
  | _, _ => false

theorem tQ_sound : ∀ p q, allSteps Q p q → tQ p q = true := by
  rintro (x | y) (x' | y') (h | h | h)
  all_goals first | exact h | exact h.elim | (rcases h with h | h <;> exact h.elim)

theorem closedQ (S : M4 ⊕ W3 → Bool)
    (hS : ∀ p q, S p = true → (tQ p q || tQ q p) = true → S q = true) :
    ∀ p q, S p = true → Connected (allSteps Q) p q → S q = true := by
  intro p q hp h
  refine hS p q hp ?_
  rcases h with h | h
  · simp [tQ_sound p q h]
  · simp [tQ_sound q p h]

def cA : M4 ⊕ W3 → Bool := fun p => p == .inl .a || p == .inr .A
def cB : M4 ⊕ W3 → Bool := fun p => p == .inl .b || p == .inl .b' || p == .inr .B

/-- **Escape through a membership count alone** (stage-2 review probe, adopted). A label-free reading of
the current fields gives the row with no two wholes joined, using no mark, link or nesting. Its first
unsupported premise is that a count asymmetry is evidence of adjacency. -/
theorem count_row :
    Row (CountParity Q) .A .B .C ∧
    ¬ Conn (allSteps Q) (.inr .A) (.inr .B) ∧ ¬ Conn (allSteps Q) (.inr .B) (.inr .C) ∧
    ¬ Conn (allSteps Q) (.inr .A) (.inr .C) :=
  ⟨⟨⟨by decide, ⟨fun h => absurd h not_two_A, fun h => absurd two_B h⟩⟩,
    ⟨by decide, ⟨fun _ => not_two_C, fun _ => two_B⟩⟩,
    fun ⟨_, h⟩ => not_two_A (h.mpr not_two_C)⟩,
   not_linked_of_closed cA (closedQ cA (by decide)) rfl rfl,
   not_linked_of_closed cB (closedQ cB (by decide)) rfl rfl,
   not_linked_of_closed cA (closedQ cA (by decide)) rfl rfl⟩

/-! ## §3 Rival A: a supplied register outside every grammar -/

/-- The row register: `A ~ B`, `B ~ C` (both orders). -/
def rowReg : W3 → W3 → Prop := fun v w =>
  (v = .A ∧ w = .B) ∨ (v = .B ∧ w = .A) ∨ (v = .B ∧ w = .C) ∨ (v = .C ∧ w = .B)

/-- **A supplied register expresses the row with nothing joined.** -/
theorem register_row :
    Row rowReg .A .B .C ∧ ¬ Conn (allSteps D3) (.inr .A) (.inr .B) ∧
      ¬ (∀ v w, rowReg v w → Connected (allSteps D3) (.inr v) (.inr w)) :=
  ⟨⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [rowReg]⟩, d3_unjoined.1,
    fun h => d3_unjoined.1 (.single (h _ _ (Or.inl ⟨rfl, rfl⟩)))⟩

/-- **Compatible row descriptions** (stage-2 re-review probe, adopted): the register is a row in both orders
`A B C` and `C B A`, so `account_underdetermines_row` concerns incompatible descriptions only. -/
theorem rows_compatible : Row rowReg .A .B .C ∧ Row rowReg .C .B .A :=
  ⟨⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [rowReg]⟩,
    ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [rowReg]⟩⟩

/-- **The register breaks the swap**: the `D3` automorphism does not preserve it. -/
theorem register_breaks_swap : ¬ (∀ v w, rowReg (swapBC.f v) (swapBC.f w) ↔ rowReg v w) := by
  intro h
  have := (h .A .B).mpr (Or.inl ⟨rfl, rfl⟩)
  simp [swapBC, swW, rowReg] at this

end D3Ex

/-! ## §4 Rival B: an uninterpreted second incidence -/

section SecondInc

variable {M : Type u} {W : Type v}

/-- **Second-incidence reading** (a rival, not a definition of adjacency): distinct wholes sharing an
element of a supplied second incidence `inc₂` and no member. `inc₂` is uninterpreted; reading it as a
boundary is the interpretation under test (the deferred interface incidence, B2-R13). -/
def SecondShared (X : OrgAccount M W) (inc₂ : M → W → Prop) (v w : W) : Prop :=
  v ≠ w ∧ (∃ m, inc₂ m v ∧ inc₂ m w) ∧ ¬ X.Overlap v w

/-- The incidence grammar in which `inc₂`-elements are passable. -/
def incPass (X : OrgAccount M W) (inc₂ : M → W → Prop) : M ⊕ W → M ⊕ W → Prop :=
  Reach.incStep (fun m w => X.mem m w ∨ inc₂ m w)

/-- **Admitting the shared element to the route grammar converts the reading into connection.** -/
theorem secondShared_conn_of_passable {X : OrgAccount M W} {inc₂ : M → W → Prop} {v w : W}
    (h : SecondShared X inc₂ v w) : Conn (incPass X inc₂) (.inr v) (.inr w) := by
  obtain ⟨-, ⟨m, hv, hw⟩, -⟩ := h
  have s1 : Connected (incPass X inc₂) (.inr v) (.inl m) := Or.inl (Or.inr hv)
  have s2 : Connected (incPass X inc₂) (.inl m) (.inr w) := Or.inl (Or.inr hw)
  exact (Relation.ReflTransGen.single s1).tail s2

end SecondInc

namespace BEx

open D3Ex

/-- Members `a b c` and second-incidence elements `p q`. -/
inductive M5 | a | b | c | p | q
  deriving DecidableEq

instance : Fintype M5 := Fintype.ofList [.a, .b, .c, .p, .q] (by intro x; cases x <;> simp)

def memB : M5 → W3 → Bool
  | .a, .A | .b, .B | .c, .C => true
  | _, _ => false

def inc₂B : M5 → W3 → Bool
  | .p, .A | .p, .B | .q, .B | .q, .C => true
  | _, _ => false

/-- **`B3`**: three wholes, one member each, no nesting, no links. -/
def B3 : OrgAccount M5 W3 where
  mem x y := memB x y = true
  sub _ _ := False
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

def i3 : M5 → W3 → Prop := fun x y => inc₂B x y = true

def tblI : M5 ⊕ W3 → M5 ⊕ W3 → Bool
  | .inl x, .inr y => memB x y
  | .inr y, .inl x => memB x y
  | _, _ => false

theorem inc_sound : ∀ p q, B3.inc p q → tblI p q = true := by
  rintro (x | y) (x' | y') h <;> first | exact h | exact h.elim

/-- **The second-incidence reading expresses the row, is connection-free in the membership grammar, and
becomes connection once second-incidence elements are passable.** -/
theorem second_incidence_row :
    Row (SecondShared B3 i3) .A .B .C ∧
      ¬ Conn B3.inc (.inr .A) (.inr .B) ∧ Conn (incPass B3 i3) (.inr .A) (.inr .B) := by
  have hov : ∀ v w : W3, v ≠ w → ¬ B3.Overlap v w := by
    rintro v w hvw ⟨x, h1, h2⟩
    change memB x v = true at h1
    change memB x w = true at h2
    revert hvw h1 h2; revert v w x; decide
  have hAB : SecondShared B3 i3 .A .B := ⟨by decide, ⟨.p, rfl, rfl⟩, hov _ _ (by decide)⟩
  refine ⟨⟨hAB, ⟨by decide, ⟨.q, rfl, rfl⟩, hov _ _ (by decide)⟩, ?_⟩, ?_,
    secondShared_conn_of_passable hAB⟩
  · rintro ⟨-, ⟨x, h1, h2⟩, -⟩
    change inc₂B x .A = true at h1
    change inc₂B x .C = true at h2
    revert h1 h2; revert x; decide
  · let S : M5 ⊕ W3 → Bool := fun p => p == .inl .a || p == .inr .A
    refine not_linked_of_closed S (fun p q hp h => ?_) rfl rfl
    have h' : (tblI p q || tblI q p) = true := by
      rcases h with h | h
      · simp [inc_sound p q h]
      · simp [inc_sound q p h]
    exact (by decide : ∀ p q, S p = true → (tblI p q || tblI q p) = true → S q = true) p q hp h'

/-- **Passability is grammar-wide, not pair-local** (stage-2 review probe, adopted): once second-incidence
elements are passable, the non-row pair `A, C` is connected too (through `B`). -/
theorem passable_not_pairwise :
    ¬ SecondShared B3 i3 .A .C ∧ Conn (incPass B3 i3) (.inr .A) (.inr .C) :=
  ⟨second_incidence_row.1.2.2, Relation.ReflTransGen.trans
    (secondShared_conn_of_passable second_incidence_row.1.1)
    (secondShared_conn_of_passable second_incidence_row.1.2.1)⟩

end BEx

/-! ## §5 Rival C: a contact primitive (region-connection comparator) -/

section Contact

variable {M : Type u} {W : Type v}

/-- Contact without a shared member (the comparator's "external connection"). -/
def ExtCon (X : OrgAccount M W) (con : W → W → Prop) (v w : W) : Prop := con v w ∧ ¬ X.Overlap v w

/-- **Under `Overlap ⇒ con`, contact is exactly external contact or overlap**: one primitive, two
versions, converted by a shared member. An excluded-middle identity under the premise; `con` is an
uninterpreted rival primitive (the region-connection comparator), not an earned contact. -/
theorem con_split {X : OrgAccount M W} {con : W → W → Prop} (hp : ∀ v w, X.Overlap v w → con v w)
    (v w : W) : con v w ↔ ExtCon X con v w ∨ X.Overlap v w := by
  constructor
  · intro h
    by_cases ho : X.Overlap v w
    · exact Or.inr ho
    · exact Or.inl ⟨h, ho⟩
  · rintro (h | h)
    · exact h.1
    · exact hp v w h

end Contact

namespace CEx

open D3Ex

/-- Two accounts with the same membership, differing only in a link `A → B`. -/
def withLink (j : Bool) : OrgAccount M3 W3 := { D3 with lww := fun v w => j = true ∧ v = .A ∧ w = .B }

/-- **Contact is blind to a joining link**, by construction (`ExtCon` does not read links): the same
contact relation and membership give the same external-contact verdict while link-connection differs. -/
theorem con_blind_to_join (con : W3 → W3 → Prop) :
    (ExtCon (withLink false) con .A .B ↔ ExtCon (withLink true) con .A .B) ∧
      ¬ Conn (withLink false).lww .A .B ∧ Conn (withLink true).lww .A .B := by
  refine ⟨Iff.rfl, ?_, conn_of_step (g := (withLink true).lww) ⟨rfl, rfl, rfl⟩⟩
  refine not_linked_of_closed (fun x => x == .A) (fun x y hx h => ?_) rfl rfl
  rcases h with h | h <;> exact absurd h.1 (by decide)

end CEx

/-! ## §6 Rival D: a register gated by a feature (Owner hypothesis H) -/

section GateSec

variable {M : Type u} {W : Type v}

/-- **Under the gate, a whole link is exactly a register pair with the feature.** -/
theorem gate_link_iff {X : OrgAccount M W} {nbr fe : W → W → Prop} (h : Gated nbr fe X.lww) (v w : W) :
    X.lww v w ↔ nbr v w ∧ fe v w :=
  h v w

/-- **The gate is always satisfiable by the links themselves** (stage-2 review): with the feature taken to
be the link relation, every account is gated by any register containing its links. A gated formulation
has content only when register and feature are warranted independently of the links. -/
theorem gated_trivial (X : OrgAccount M W) (J : W → W → Prop) (hJ : ∀ v w, X.lww v w → J v w) :
    Gated J X.lww X.lww :=
  fun v w => ⟨fun h => ⟨hJ v w h, h⟩, fun h => h.2⟩

/-- **Register with feature is connection** in the link grammar. -/
theorem gate_conn {X : OrgAccount M W} {nbr fe : W → W → Prop} (h : Gated nbr fe X.lww) {v w : W}
    (hn : nbr v w) (hf : fe v w) : Conn X.links (.inr v) (.inr w) :=
  conn_of_step (g := X.links) (show X.lww v w from h.of_and hn hf)

end GateSec

namespace GEx

/-- Four candidate wholes. -/
inductive W4 | A | B | C | D
  deriving DecidableEq

instance : Fintype W4 := Fintype.ofList [.A, .B, .C, .D] (by intro x; cases x <;> simp)

/-- Register: `A ~ B`, `B ~ C`, `C ~ A`, `C ~ D` (symmetric). -/
def nbrB : W4 → W4 → Bool
  | .A, .B | .B, .A | .B, .C | .C, .B | .C, .A | .A, .C | .C, .D | .D, .C => true
  | _, _ => false

/-- Feature: on `A B` and `B C` only (symmetric). -/
def feB : W4 → W4 → Bool
  | .A, .B | .B, .A | .B, .C | .C, .B => true
  | _, _ => false

def nbr : W4 → W4 → Prop := fun v w => nbrB v w = true
def fe : W4 → W4 → Prop := fun v w => feB v w = true

/-- The gated account: whole links are register pairs with the feature; one member per whole is
not needed, so there are no members (`Empty`). -/
def T : OrgAccount Empty W4 where
  mem _ _ := False
  sub _ _ := False
  lmm _ _ := False
  lww v w := nbr v w ∧ fe v w
  lmw _ _ := False

theorem T_gated : Gated nbr fe T.lww := fun _ _ => Iff.rfl

theorem T_no_lmw : ∀ a w, ¬ T.lmw a w := fun _ _ h => h

/-- **One account, three cells.** `C, D`: register pair, unjoined. `A, B`: register pair, linked.
`A, C`: register pair without the feature, not directly linked, connected through `B` (losing the
feature at one pair need not lose connection). The L3 cell (connected, not a register pair) is
`L3_cell`. -/
theorem gate_triangle :
    (nbr .C .D ∧ ¬ Conn T.links (.inr .C) (.inr .D)) ∧
    (nbr .A .B ∧ T.lww .A .B) ∧
    (nbr .A .C ∧ ¬ fe .A .C ∧ ¬ Connected T.lww .A .C ∧ Conn T.links (.inr .A) (.inr .C)) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, (by decide : ¬ (feB .A .C = true)), ?_, ?_⟩⟩
  · intro hc
    have hl := (T.conn_links_wholes T_no_lmw).mp hc
    refine not_linked_of_closed (fun x => x == .C || x == .A || x == .B) (fun x y hx h => ?_) rfl rfl hl
    have hb : (nbrB x y && feB x y || nbrB y x && feB y x) = true := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [show nbrB x y = true from h1, show feB x y = true from h2]
      · simp [show nbrB y x = true from h1, show feB y x = true from h2]
    exact (by decide : ∀ x y : W4, (x == .C || x == .A || x == .B) = true →
      (nbrB x y && feB x y || nbrB y x && feB y x) = true → (y == .C || y == .A || y == .B) = true) x y hx hb
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> simp [fe, feB] at h
  · have s1 : Connected T.lww .A .B := Or.inl ⟨rfl, rfl⟩
    have s2 : Connected T.lww .B .C := Or.inl ⟨rfl, rfl⟩
    exact (T.conn_links_wholes T_no_lmw).mpr ((Relation.ReflTransGen.single s1).tail s2)

/-- **A given register and feature need not gate the links**: an account whose link holds at a pair outside
the register fails this gate (it satisfies others, `gated_trivial`). -/
theorem gate_not_automatic :
    ¬ Gated nbr fe ({ T with lww := fun v w => v = .A ∧ w = .D } : OrgAccount Empty W4).lww := by
  intro h
  have := (h .A .D).mp ⟨rfl, rfl⟩
  simp [nbr, nbrB] at this

/-- Five wholes: `T` with a fifth whole `E` registered and featured with `B` only. -/
inductive W5 | A | B | C | D | E
  deriving DecidableEq

def nbr5B : W5 → W5 → Bool
  | .A, .B | .B, .A | .B, .C | .C, .B | .C, .A | .A, .C | .C, .D | .D, .C | .B, .E | .E, .B => true
  | _, _ => false

def fe5B : W5 → W5 → Bool
  | .A, .B | .B, .A | .B, .C | .C, .B | .B, .E | .E, .B => true
  | _, _ => false

def T5 : OrgAccount Empty W5 where
  mem _ _ := False
  sub _ _ := False
  lmm _ _ := False
  lww v w := nbr5B v w = true ∧ fe5B v w = true
  lmw _ _ := False

/-- **The L3 cell** (stage-2 review repair witness): `A, E` is not a register pair in either order, yet is
connected through `B`. -/
theorem L3_cell :
    nbr5B .A .E = false ∧ nbr5B .E .A = false ∧ Conn T5.links (.inr .A) (.inr .E) := by
  refine ⟨rfl, rfl, ?_⟩
  have h0 : ∀ a w, ¬ T5.lmw a w := fun _ _ h => h
  have s1 : Connected T5.lww .A .B := Or.inl ⟨rfl, rfl⟩
  have s2 : Connected T5.lww .B .E := Or.inl ⟨rfl, rfl⟩
  exact (T5.conn_links_wholes h0).mpr ((Relation.ReflTransGen.single s1).tail s2)

end GEx

/-! ## §7 Two wholes considered together (Owner hypothesis F) -/

section Adjoin

variable {M : Type u} {W : Type v}

/-- **A composite admitted to the account**: a new whole `none` whose immediate members are the members
of `U` and of `V`, with `U` and `V` as its immediate subwholes. Old fields are unchanged. -/
def adjoin (X : OrgAccount M W) (U V : W) : OrgAccount M (Option W) where
  mem := fun a w => match w with
    | some w => X.mem a w
    | none => X.mem a U ∨ X.mem a V
  sub := fun v w => match v, w with
    | some v, some w => X.sub v w
    | some v, none => v = U ∨ v = V
    | none, _ => False
  lmm := X.lmm
  lww := fun v w => match v, w with
    | some v, some w => X.lww v w
    | _, _ => False
  lmw := fun a w => match w with
    | some w => X.lmw a w
    | none => False

/-- **No erasure of fields**: every field on pairs of old candidates is unchanged and `U`, `V` stay
distinct. Derived connection does change (`adjoin_joins`, `adjoin_nest`). -/
theorem adjoin_keeps (X : OrgAccount M W) (U V : W) (hUV : U ≠ V) :
    (∀ a w, (adjoin X U V).mem a (some w) ↔ X.mem a w) ∧
    (∀ v w, (adjoin X U V).sub (some v) (some w) ↔ X.sub v w) ∧
    (∀ a b, (adjoin X U V).lmm a b ↔ X.lmm a b) ∧
    (∀ v w, (adjoin X U V).lww (some v) (some w) ↔ X.lww v w) ∧
    (∀ a w, (adjoin X U V).lmw a (some w) ↔ X.lmw a w) ∧
    (some U ≠ some V) ∧
    (∀ w, (adjoin X U V).LocallyConnectedIn (some w) ↔ X.LocallyConnectedIn w) :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun h => hUV (Option.some.inj h), fun _ => Iff.rfl⟩

/-- **The composite makes the members of `U` and `V` co-members and joins `U, V` in the incidence
grammar.** -/
theorem adjoin_joins (X : OrgAccount M W) {U V : W} {a b : M} (ha : X.mem a U) (hb : X.mem b V) :
    (adjoin X U V).CoMem a b ∧ Conn (adjoin X U V).inc (.inr (some U)) (.inr (some V)) := by
  refine ⟨⟨none, Or.inl ha, Or.inr hb⟩, ?_⟩
  have s1 : Connected (adjoin X U V).inc (.inr (some U)) (.inl a) := Or.inl (ha : X.mem a U)
  have s2 : Connected (adjoin X U V).inc (.inl a) (.inr none) :=
    Or.inl (Or.inl ha : X.mem a U ∨ X.mem a V)
  have s3 : Connected (adjoin X U V).inc (.inr none) (.inl b) :=
    Or.inl (Or.inr hb : X.mem b U ∨ X.mem b V)
  have s4 : Connected (adjoin X U V).inc (.inl b) (.inr (some V)) := Or.inl (hb : X.mem b V)
  exact (((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4

/-- **The composite also joins `U, V` in the nesting grammar** (stage-2 review). -/
theorem adjoin_nest (X : OrgAccount M W) (U V : W) :
    Conn (adjoin X U V).nest (.inr (some U)) (.inr (some V)) := by
  have s1 : Connected (adjoin X U V).nest (.inr (some U)) (.inr none) := Or.inl (Or.inl (Or.inl rfl))
  have s2 : Connected (adjoin X U V).nest (.inr none) (.inr (some V)) := Or.inl (Or.inr (Or.inr rfl))
  exact (Relation.ReflTransGen.single s1).tail s2

end Adjoin

namespace FEx

def memE : Bool → Bool → Bool := fun a w => a == w

/-- Two wholes `U = false`, `V = true` with one member each (`false ∈ U`, `true ∈ V`); no links. -/
def E2 : OrgAccount Bool Bool where
  mem a w := memE a w = true
  sub _ _ := False
  lmm _ _ := False
  lww _ _ := False
  lmw _ _ := False

def tblE : Bool ⊕ Bool → Bool ⊕ Bool → Bool
  | .inl x, .inr y => memE x y
  | .inr y, .inl x => memE x y
  | _, _ => false

theorem incE_sound : ∀ p q, E2.inc p q → tblE p q = true := by
  rintro (x | y) (x' | y') h <;> first | exact h | exact h.elim

/-- **Admitting the composite changes the incidence verdict and not the link verdict.** -/
theorem adjoin_example :
    ¬ Conn E2.inc (.inr false) (.inr true) ∧
      Conn (adjoin E2 false true).inc (.inr (some false)) (.inr (some true)) ∧
      ¬ Conn (adjoin E2 false true).links (.inr (some false)) (.inr (some true)) := by
  refine ⟨?_, (adjoin_joins E2 (show E2.mem false false from rfl) (show E2.mem true true from rfl)).2, ?_⟩
  · refine not_linked_of_closed (fun p => p == .inl false || p == .inr false)
      (fun p q hp h => ?_) rfl rfl
    have hb : (tblE p q || tblE q p) = true := by
      rcases h with h | h
      · simp [incE_sound p q h]
      · simp [incE_sound q p h]
    exact (by decide : ∀ p q : Bool ⊕ Bool, (p == .inl false || p == .inr false) = true →
      (tblE p q || tblE q p) = true → (q == .inl false || q == .inr false) = true) p q hp hb
  · intro hc
    have h0 : ∀ a w, ¬ (adjoin E2 false true).lmw a w := fun a w h => by
      cases w with
      | none => exact h
      | some w => exact h
    have hl := ((adjoin E2 false true).conn_links_wholes h0).mp hc
    refine not_linked_of_closed (fun x => x == some false) (fun x y hx h => ?_) rfl rfl hl
    exfalso
    rcases x with _ | x <;> rcases y with _ | y <;> rcases h with h | h <;> exact h

end FEx

section Merge

variable {V : Type u} {V' : Type v}

/-- **The 2March07 projection-derived relation sees only pairs with distinct images**: two fine
relations that agree on such pairs relate to the same coarse accounts. -/
theorem projStep_congr_offdiag {π : V → V'} {s s₂ : V → V → Prop}
    (h : ∀ x y, π x ≠ π y → (s x y ↔ s₂ x y)) (s' : V' → V' → Prop) :
    Applicable.ProjStep π s s' ↔ Applicable.ProjStep π s₂ s' := by
  have key : ∀ P Q, P ≠ Q → (Relation.Map s π π P Q ↔ Relation.Map s₂ π π P Q) := by
    intro P Q hPQ
    constructor
    · rintro ⟨x, y, hs, rfl, rfl⟩; exact ⟨x, y, (h x y hPQ).mp hs, rfl, rfl⟩
    · rintro ⟨x, y, hs, rfl, rfl⟩; exact ⟨x, y, (h x y hPQ).mpr hs, rfl, rfl⟩
  exact forall_congr' fun P => forall_congr' fun Q => imp_congr_right fun hPQ =>
    iff_congr Iff.rfl (key P Q hPQ)

/-- **Merging two wholes forgets whether they were registered or linked.** If `π U = π V`, a fine
relation with the pair `U, V` and one without it (agreeing elsewhere) relate to exactly the same coarse
accounts through `ProjStep`. -/
theorem merge_forgets_register {π : V → V'} {s : V → V → Prop} {U W' : V} (hm : π U = π W')
    (s' : V' → V' → Prop) :
    Applicable.ProjStep π (fun x y => s x y ∨ (x = U ∧ y = W')) s' ↔ Applicable.ProjStep π s s' := by
  refine projStep_congr_offdiag (fun x y hxy => ?_) s'
  constructor
  · rintro (h | ⟨rfl, rfl⟩)
    · exact h
    · exact absurd hm hxy
  · exact Or.inl

/-- **A register survives a declared projection at distinct images** (2March07
`Applicable.stepSound_of_projStep`, applied with the register as the step relation): a fine register pair
with distinct images is a coarse register pair. With equal images nothing is carried
(`merge_forgets_register`). Which fine pair realizes a coarse register pair is not determined
(2March07 `Merge.direct_some_not_chosen`). -/
theorem register_projects {π : V → V'} {nbr : V → V → Prop} {nbr' : V' → V' → Prop}
    (h : Applicable.ProjStep π nbr nbr') {x y : V} (hxy : nbr x y) (hne : π x ≠ π y) :
    nbr' (π x) (π y) :=
  (Applicable.stepSound_of_projStep h x y hxy).resolve_left hne

/-- **Reach projects across a declared projection** (calls 2March07 `Applicable.stepSound_of_projStep`):
undirected reach among fine candidates gives undirected reach among their images. -/
theorem reach_projects {π : V → V'} {s : V → V → Prop} {s' : V' → V' → Prop}
    (h : Applicable.ProjStep π s s') {x y : V} (hl : Reach.Linked s x y) :
    Reach.Linked s' (π x) (π y) := by
  have hs := Applicable.stepSound_of_projStep h
  induction hl with
  | refl => exact .refl
  | @tail b c _ hc ih =>
    rcases hc with hc | hc
    · rcases hs _ _ hc with he | he
      · rw [← he]; exact ih
      · exact ih.tail (Or.inl he)
    · rcases hs _ _ hc with he | he
      · rw [he]; exact ih
      · exact ih.tail (Or.inr he)

end Merge

namespace MEx

/-- The path `0 ~ 1 ~ 2` (both orders). -/
def pathB : Fin 3 → Fin 3 → Bool := fun x y => (x.val + 1 == y.val) || (y.val + 1 == x.val)

/-- Merge `1` and `2`. -/
def πB : Fin 3 → Bool := fun x => x.val != 0

/-- **A fine non-register pair can have registered images**: `0, 2` are not a register pair, yet their
images are a register pair of the coarse relation related by `ProjStep`. That coarse pair is realized by the
fine register pair `0, 1`, since `1` and `2` are merged. -/
theorem merge_nonregister_images :
    Applicable.ProjStep πB (fun x y => pathB x y = true) (fun P Q => P ≠ Q) ∧
      pathB 0 2 = false ∧ (fun P Q : Bool => P ≠ Q) (πB 0) (πB 2) ∧
      pathB 0 1 = true ∧ πB 1 = πB 2 := by
  refine ⟨?_, rfl, by decide, rfl, rfl⟩
  have key : ∀ P Q : Bool, P ≠ Q →
      (P ≠ Q ↔ ∃ x y : Fin 3, pathB x y = true ∧ πB x = P ∧ πB y = Q) := by decide
  exact key

end MEx

/-! ## §8 Representatives, common witnesses and pooling -/

namespace WEx

/-- Members `a₁ a₂` of `U` and `b₁ b₂` of `V`. -/
inductive M4 | a₁ | a₂ | b₁ | b₂
  deriving DecidableEq

def memR : M4 → Bool → Prop
  | .a₁, false | .a₂, false | .b₁, true | .b₂, true => True
  | _, _ => False

/-- A member-level register per account: `a₁ ~ b₁` in account `false`, `a₂ ~ b₂` in account `true`. -/
def regM : Bool → M4 → M4 → Prop
  | false, .a₁, .b₁ | true, .a₂, .b₂ => True
  | _, _, _ => False

/-- **Whole-level register realized at some representatives.** -/
def RepReg (s : Bool) (v w : Bool) : Prop := ∃ a b, memR a v ∧ memR b w ∧ regM s a b

/-- **Every account has a representative pair; no specified pair is common.** -/
theorem rep_every_no_common :
    Entailed (fun _ => True) (fun s => RepReg s false true) ∧
      ∀ a b, ¬ Entailed (fun _ => True) (fun s => regM s a b) := by
  refine ⟨⟨⟨false, trivial⟩, fun s _ => ?_⟩, ?_⟩
  · cases s
    · exact ⟨.a₁, .b₁, trivial, trivial, trivial⟩
    · exact ⟨.a₂, .b₂, trivial, trivial, trivial⟩
  · rintro a b ⟨-, h⟩
    have h0 := h false trivial
    have h1 := h true trivial
    cases a <;> cases b <;> simp_all [regM]

end WEx

namespace PEx

open GEx

/-- Two accounts of the gated form: account `false` records the register at `C, D` without the
feature; account `true` records the feature at `C, D` without the register. -/
def nbrS : Bool → W4 → W4 → Prop := fun s v w => s = false ∧ v = .C ∧ w = .D
def feS : Bool → W4 → W4 → Prop := fun s v w => s = true ∧ v = .C ∧ w = .D
def lwwS : Bool → W4 → W4 → Prop := fun s v w => nbrS s v w ∧ feS s v w

/-- **Register and feature recorded in different accounts pool to a link in neither** (Book I
`Layers.pooled_gate_not_account`). -/
theorem pooled_register_feature :
    (∃ s, nbrS s .C .D) ∧ (∃ s, feS s .C .D) ∧ ¬ lwwS false .C .D ∧ ¬ lwwS true .C .D :=
  pooled_gate_not_account (J := nbrS) (f := feS) (L := lwwS) (fun _ _ _ => Iff.rfl)
    (s₀ := false) (s₁ := true) ⟨rfl, rfl, rfl⟩ (by simp [feS]) ⟨rfl, rfl, rfl⟩ (by simp [nbrS])

end PEx

/-! ## §9 Three explanations of a changed verdict -/

namespace TEx

open D3Ex

/-- A two-account family at one distinction: both accounts carry the register `A ~ B`; account `true`
also carries the link `A → B`. -/
def Fam (j : Bool) : OrgAccount M3 W3 := CEx.withLink j

def F2 : Bool → Prop := fun _ => True

/-- A constant family of supplied registers set beside the two accounts (not a field of `OrgAccount`). -/
def regF : Bool → W3 → W3 → Prop := fun _ => rowReg

/-- **Static family**: register entailed, link-connection mixed. -/
theorem static_family :
    Entailed F2 (fun j => regF j .A .B) ∧ MixedAnswers F2 (fun j => Conn (Fam j).lww .A .B) := by
  have h := CEx.con_blind_to_join (fun _ _ => True)
  exact ⟨⟨⟨false, trivial⟩, fun _ _ => Or.inl ⟨rfl, rfl⟩⟩, ⟨⟨true, trivial, h.2.2⟩, ⟨false, trivial, h.2.1⟩⟩⟩

/-- A coarser distinction that drops the three link fields. -/
def forgetLinks {M : Type u} {W : Type v} (X : OrgAccount M W) : OrgAccount M W :=
  { X with lmm := fun _ _ => False, lww := fun _ _ => False, lmw := fun _ _ => False }

/-- **Changed distinction**: dropping links identifies the two accounts, so link-connection is not
readable at that distinction. -/
theorem forget_links_identifies :
    forgetLinks (Fam false) = forgetLinks (Fam true) ∧
      ¬ Conn (Fam false).lww .A .B ∧ Conn (Fam true).lww .A .B :=
  ⟨rfl, (CEx.con_blind_to_join (fun _ _ => True)).2⟩

/-- **No order in the statuses**: swapping the two accounts preserves every status, so the statuses cannot
say whether the link appeared or disappeared (Book I `Layers.status_swap`). -/
theorem no_order_in_family :
    MixedAnswers (F2 ∘ not) ((fun j => Conn (Fam j).lww .A .B) ∘ not) :=
  ((status_swap F2 (fun j => Conn (Fam j).lww .A .B)).2.2.1).mpr static_family.2

end TEx

/-! ## §10 A repeated constant is not a bearer identity -/

namespace LEx

open D3Ex

/-- `D3` with membership rotated: the constant `A` now has member `b`. -/
def D3r : OrgAccount M3 W3 :=
  { D3 with mem := fun x y => (x = .b ∧ y = .A) ∨ (x = .c ∧ y = .B) ∨ (x = .a ∧ y = .C) }

/-- **The same whole constant `A` has different members in two accounts.** Identifying "`A` in one
account" with "`A` in the other" needs a correspondence premise; the shared Lean constant does not
supply it. -/
theorem label_not_identity : D3.mem .a .A ∧ ¬ D3r.mem .a .A ∧ D3r.mem .b .A ∧ ¬ D3.mem .b .A := by
  refine ⟨rfl, ?_, Or.inl ⟨rfl, rfl⟩, (show ¬ (memD .b .A = true) by decide)⟩
  simp [D3r]

end LEx

end CascadeGen9.BookII.AdjConn
