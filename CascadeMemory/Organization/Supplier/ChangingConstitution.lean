import CascadeMemory.Organization.Supplier.Readings

/-!
# One unknown organization whose constitution changes from state to state

A state says what holds of each bearer and whole (`Atoms`).  The states of one organization share its form: which wholes
are divided into components (`Shaped`).  For the pairs of a whole and a bearer in a given relation `F`, the constitution,
that is constituents, members and components, is the same in every state; for the others it may be any lawful one, and
what reaches a whole may always differ (`Account`).  Nobody has described the organization; findings are readings, each
made in one of the states, and the states carry no order.

* **When findings fit** (`accountable_iff`).  Each state has a ledger: its own readings, the constitution that readings in
  any state show at the pairs in `F`, and the form that readings in any state show.  Some account gives all findings
  exactly when no ledger has one of the conflicts of `Readings.Conflict`.  So findings that no account gives contain three
  that no account gives (`accountable_iff_three`).
* **Which forms remain** (`forms_iff`).  Findings that fit leave every form in which the wholes seen with a component are
  divided and those seen with a member are not.
* **What findings settle.**  A key is settled true of a bearer in a state only by a true reading of the same whole and
  bearer that entails it, made there or carried there (`settles_true_iff`).  It is settled false by such a reading of what
  it entails, by two other components of the bearer, or by the form, which any bearer in any state reveals
  (`settles_false_iff`).
* **Moving and form.**  A bearer read in three components of a whole, in three states, fits if nothing is kept
  (`three_states_move`) and not if constitution is (`three_states_not_kept`).  A member of a whole in one state and a
  bearer in a component of it in another never fit, whatever is kept, though each reading does (`form_is_shared`,
  `form_is_shared_alone`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ChangingConstitution

open Cascade Cascade.Reference Realization Readings

/-! ## 1. Cells and form -/

/-- What holds of one bearer and one whole, in one state. -/
structure Cell where
  con : Prop
  mem : Prop
  comp : ℕ → Prop
  reach : ℕ → Prop

def cellOf (A : Atoms) (X b : ℕ) : Cell :=
  ⟨A.constituent X b, A.member X b, fun c => A.inComponent X c b, fun ℓ => A.reaches b X ℓ⟩

def ofCells (C : ℕ → ℕ → Cell) : Atoms :=
  ⟨fun X b => (C X b).con, fun X b => (C X b).mem, fun X c b => (C X b).comp c, fun b X ℓ => (C X b).reach ℓ⟩

def Cell.holds (c : Cell) : Key → Prop
  | .constituent _ => c.con
  | .member _ => c.mem
  | .inComponent _ i => c.comp i
  | .reaches _ ℓ => c.reach ℓ

/-- The laws of one cell of a whole that is divided (`d`) or not. -/
structure Cell.Lawful (d : Prop) (c : Cell) : Prop where
  zero : c.reach 0 ↔ c.con
  succ : ∀ ℓ, c.reach ℓ → c.reach (ℓ + 1)
  mem_con : c.mem → c.con
  divided : d → ¬ c.mem ∧ (c.con ↔ ∃ i, c.comp i)
  undivided : ¬ d → ∀ i, ¬ c.comp i
  two : ∀ i j k, c.comp i → c.comp j → c.comp k → i = j ∨ i = k ∨ j = k

/-- A state of form `D`: the wholes in `D` are divided into components, the others are not. -/
def Shaped (D : Set ℕ) (A : Atoms) : Prop := ∀ X b, (cellOf A X b).Lawful (X ∈ D)

theorem Shaped.organizational {D : Set ℕ} {A : Atoms} (h : Shaped D A) : Organizational A where
  reaches_zero X b := (h X b).zero
  reaches_succ X b ℓ := (h X b).succ ℓ
  constituent_of_member X b := (h X b).mem_con
  components X := by
    rintro ⟨c, b₀, hc⟩ b
    have hX : X ∈ D := by_contra fun hn => (h X b₀).undivided hn c hc
    exact (h X b).divided hX
  overlap X b := (h X b).two

theorem shaped_of {A : Atoms} (h : Organizational A) : Shaped {X | ∃ c b, A.inComponent X c b} A := fun X b =>
  ⟨h.reaches_zero X b, h.reaches_succ X b, h.constituent_of_member X b, fun hX => h.components X hX b,
    fun hn i hi => hn ⟨i, b, hi⟩, h.overlap X b⟩

theorem organizational_iff_shaped (A : Atoms) : Organizational A ↔ ∃ D, Shaped D A :=
  ⟨fun h => ⟨_, shaped_of h⟩, fun ⟨_, h⟩ => h.organizational⟩

theorem exists_shaped_iff (l : List ((Key × ℕ) × Bool)) : (∃ D A, Shaped D A ∧ Fits A l) ↔ ¬ Conflict l := by
  refine ⟨fun ⟨_, _, h, hl⟩ => not_conflict_of_fits h.organizational hl, fun h => ?_⟩
  obtain ⟨O, w, -, hl⟩ := (exists_fits_iff_not_conflict l 0).2 h
  obtain ⟨D, hD⟩ := (organizational_iff_shaped _).1 (organizational_atoms w)
  exact ⟨D, _, hD, hl⟩

/-- Keys that speak of constitution, not of routes. -/
def Constitutive : Key → Prop
  | .reaches _ ℓ => ℓ = 0
  | _ => True

open Classical in
noncomputable def upd (X b : ℕ) (c : Cell) (A : Atoms) : Atoms :=
  ofCells fun Y d => if Y = X ∧ d = b then c else cellOf A Y d

open Classical in
theorem holds_upd (X b : ℕ) (c : Cell) (A : Atoms) (k : Key) (d : ℕ) :
    (upd X b c A).holds k d ↔ if k.whole = X ∧ d = b then c.holds k else A.holds k d := by
  have h : (upd X b c A).holds k d ↔ (if k.whole = X ∧ d = b then c else cellOf A k.whole d).holds k := by
    cases k <;> rfl
  rw [h]
  split_ifs
  exacts [Iff.rfl, by cases k <;> rfl]

theorem shaped_upd {D : Set ℕ} {A : Atoms} {X b : ℕ} {c : Cell} (hA : Shaped D A) (hc : c.Lawful (X ∈ D)) :
    Shaped D (upd X b c A) := by
  classical
  intro Y d
  change Cell.Lawful _ (if Y = X ∧ d = b then c else cellOf A Y d)
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact hc
  · exact hA Y d

/-! ## 2. Accounts, and when findings have one -/

variable {σ : Type}

/-- States of one organization: a common form, and the constitution kept at the cells of `F`. -/
structure Account (F : ℕ → ℕ → Prop) (D : Set ℕ) (A : σ → Atoms) : Prop where
  shaped : ∀ s, Shaped D (A s)
  fixed : ∀ s t k b, F k.whole b → Constitutive k → ((A s).holds k b ↔ (A t).holds k b)

/-- A reading made in a state. -/
abbrev Finding (σ : Type) := σ × ((Key × ℕ) × Bool)

def Says (A : Atoms) (x : (Key × ℕ) × Bool) : Prop := A.holds x.1.1 x.1.2 ↔ x.2 = true

def Meets (A : σ → Atoms) (r : List (Finding σ)) : Prop := ∀ e ∈ r, Says (A e.1) e.2

def Accountable (F : ℕ → ℕ → Prop) (r : List (Finding σ)) : Prop :=
  ∃ (D : Set ℕ) (A : σ → Atoms), Account F D A ∧ Meets A r

/-- What a reading made in one state says about every state. -/
noncomputable def carry (F : ℕ → ℕ → Prop) : (Key × ℕ) × Bool → Option ((Key × ℕ) × Bool)
  | ((.reaches X 0, b), v) => open Classical in if F X b then some ((.constituent X, b), v) else none
  | ((.reaches X (_ + 1), b), v) =>
    open Classical in if F X b ∧ v = false then some ((.constituent X, b), false) else none
  | ((k, b), v) => open Classical in if F k.whole b then some ((k, b), v) else none

theorem carry_spec {F : ℕ → ℕ → Prop} {x y : (Key × ℕ) × Bool} (h : carry F x = some y) :
    y.1.2 = x.1.2 ∧ F y.1.1.whole y.1.2 ∧ Constitutive y.1.1 ∧
      (∀ A, Organizational A → Says A x → Says A y) ∧
      (∀ X c, y.1.1 = .inComponent X c → x = y) ∧ (∀ X, y.1.1 = .member X → x = y) := by
  obtain ⟨⟨k, b⟩, v⟩ := x
  cases k with
  | reaches X ℓ =>
    cases ℓ with
    | zero =>
      simp only [carry] at h
      split_ifs at h with hF
      cases h
      exact ⟨rfl, hF, trivial, fun A hA hx => (hA.reaches_zero X b).symm.trans hx, by simp, by simp⟩
    | succ ℓ =>
      simp only [carry] at h
      split_ifs at h with hF
      cases h
      obtain ⟨hF, rfl⟩ := hF
      refine ⟨rfl, hF, trivial, fun A hA hx => ?_, by simp, by simp⟩
      refine iff_of_false (fun hc => ?_) Bool.false_ne_true
      exact Bool.false_ne_true (hx.1 (reaches_mono hA (Nat.zero_le _) ((hA.reaches_zero X b).2 hc)))
  | _ =>
    simp only [carry] at h
    split_ifs at h with hF
    cases h
    exact ⟨rfl, hF, trivial, fun A _ hx => hx, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem carry_complete {F : ℕ → ℕ → Prop} {k : Key} {b : ℕ} {v : Bool} (hF : F k.whole b) (hk : Constitutive k) :
    ∃ y, carry F ((k, b), v) = some y ∧ ∀ A, Organizational A → Says A y → Says A ((k, b), v) := by
  cases k with
  | reaches X ℓ =>
    obtain rfl : ℓ = 0 := hk
    exact ⟨((.constituent X, b), v), by simp [carry, show F X b from hF],
      fun A hA h => (hA.reaches_zero X b).trans h⟩
  | _ => exact ⟨_, by simp only [carry, ite_eq_left hF], fun _ _ h => h⟩

noncomputable def own (r : List (Finding σ)) (s : σ) : List ((Key × ℕ) × Bool) :=
  open Classical in (r.filter fun e => e.1 = s).map Prod.snd

theorem mem_own {r : List (Finding σ)} {s : σ} {x : (Key × ℕ) × Bool} : x ∈ own r s ↔ (s, x) ∈ r := by
  classical
  simp only [own, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨e, ⟨he, hs⟩, hx⟩ => by rw [← hs, ← hx]; exact he, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩

/-- The mark a reading leaves on the form, at a bearer `β` nobody reads. -/
def mark (f β : ℕ) : (Key × ℕ) × Bool → Option ((Key × ℕ) × Bool)
  | ((.inComponent X _, _), true) => some ((.inComponent X f, β), true)
  | ((.member X, _), true) => some ((.member X, β), true)
  | _ => none

/-- The ledger of a state: its own readings, the constitution carried from all states, the form seen anywhere. -/
noncomputable def ledger (F : ℕ → ℕ → Prop) (f β : ℕ) (r : List (Finding σ)) (s : σ) : List ((Key × ℕ) × Bool) :=
  own r s ++ (r.filterMap fun e => carry F e.2) ++ r.filterMap fun e => mark f β e.2

theorem mem_ledger {F : ℕ → ℕ → Prop} {f β : ℕ} {r : List (Finding σ)} {s : σ} {x : (Key × ℕ) × Bool} :
    x ∈ ledger F f β r s ↔ (s, x) ∈ r ∨ (∃ e ∈ r, carry F e.2 = some x) ∨ ∃ e ∈ r, mark f β e.2 = some x := by
  simp only [ledger, List.mem_append, mem_own, List.mem_filterMap, or_assoc]

/-- `f` is a component label and `β` a bearer that no finding uses. -/
def Fresh (f β : ℕ) (r : List (Finding σ)) : Prop :=
  ∀ e ∈ r, e.2.1.2 ≠ β ∧ ∀ X c, e.2.1.1 = .inComponent X c → c ≠ f

def label : Key → ℕ
  | .inComponent _ c => c
  | _ => 0

theorem exists_fresh (r : List (Finding σ)) : ∃ f β, Fresh f β r := by
  refine ⟨(r.map fun e => label e.2.1.1).sum + 1, (r.map fun e => e.2.1.2).sum + 1, fun e he => ⟨?_, ?_⟩⟩
  · have : e.2.1.2 ≤ (r.map fun e => e.2.1.2).sum := List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, he, rfl⟩)
    omega
  · intro X c hk
    have : label e.2.1.1 ≤ (r.map fun e => label e.2.1.1).sum :=
      List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, he, rfl⟩)
    have e' : label e.2.1.1 = c := by rw [hk]; rfl
    omega

def SeenDivided (r : List (Finding σ)) (X : ℕ) : Prop := ∃ e ∈ r, e.2.2 = true ∧ ∃ c, e.2.1.1 = .inComponent X c

def SeenMember (r : List (Finding σ)) (X : ℕ) : Prop := ∃ e ∈ r, e.2.2 = true ∧ e.2.1.1 = .member X

/-- The same state seen with the form `D`; a constituent of a divided whole without a component gets the label `f`. -/
def divide (D : Set ℕ) (f : ℕ) (A : Atoms) : Atoms :=
  ⟨A.constituent, fun X b => X ∉ D ∧ A.member X b,
    fun X c b => X ∈ D ∧ (A.inComponent X c b ∨ c = f ∧ A.constituent X b ∧ ∀ c', ¬ A.inComponent X c' b),
    A.reaches⟩

theorem shaped_divide {D : Set ℕ} {f : ℕ} {A : Atoms} (h : Organizational A) : Shaped D (divide D f A) := by
  intro X b
  refine ⟨h.reaches_zero X b, h.reaches_succ X b, fun hm => h.constituent_of_member X b hm.2, fun hX => ?_,
    fun hn i hi => hn hi.1, ?_⟩
  · refine ⟨fun hm => hm.1 hX, fun hc => ?_, ?_⟩
    · by_cases he : ∃ c, A.inComponent X c b
      · obtain ⟨c, hc'⟩ := he; exact ⟨c, hX, .inl hc'⟩
      · exact ⟨f, hX, .inr ⟨rfl, hc, fun c hc' => he ⟨c, hc'⟩⟩⟩
    · rintro ⟨i, -, hi | ⟨-, hc, -⟩⟩
      exacts [(h.components X ⟨i, b, hi⟩ b).2.2 ⟨i, hi⟩, hc]
  · rintro i j k ⟨-, hi⟩ ⟨-, hj⟩ ⟨-, hk⟩
    rcases hi with hi | ⟨rfl, -, ni⟩
    · rcases hj with hj | ⟨-, -, nj⟩
      · rcases hk with hk | ⟨-, -, nk⟩
        exacts [h.overlap X b i j k hi hj hk, absurd hi (nk i)]
      · exact absurd hi (nj i)
    · rcases hj with hj | ⟨rfl, -, -⟩
      exacts [absurd hj (ni j), .inl rfl]

theorem says_divide {D : Set ℕ} {f : ℕ} {A : Atoms} {x : (Key × ℕ) × Bool} (h : Says A x)
    (hm : x.2 = true → ∀ X, x.1.1 = .member X → X ∉ D) (hd : x.2 = true → ∀ X c, x.1.1 = .inComponent X c → X ∈ D)
    (hf : ∀ X c, x.1.1 = .inComponent X c → c ≠ f) : Says (divide D f A) x := by
  obtain ⟨⟨k, b⟩, v⟩ := x
  cases k with
  | constituent X => exact h
  | reaches X ℓ => exact h
  | member X =>
    cases v
    · exact iff_of_false (fun h' => Bool.false_ne_true (h.1 h'.2)) Bool.false_ne_true
    · exact iff_of_true ⟨hm rfl X rfl, h.2 rfl⟩ rfl
  | inComponent X c =>
    cases v
    · refine iff_of_false (fun h' => ?_) Bool.false_ne_true
      rcases h'.2 with h' | ⟨h', -, -⟩
      exacts [Bool.false_ne_true (h.1 h'), hf X c rfl h']
    · exact iff_of_true ⟨hd rfl X c rfl, .inl (h.2 rfl)⟩ rfl

open Classical in
/-- Constitution from `C` at the kept cells; everything else from `B`. -/
noncomputable def mix (F : ℕ → ℕ → Prop) (C B : Atoms) : Atoms :=
  ofCells fun X b => if F X b then
    ⟨C.constituent X b, C.member X b, fun c => C.inComponent X c b,
      fun ℓ => C.constituent X b ∨ 0 < ℓ ∧ B.reaches b X ℓ⟩
  else cellOf B X b

theorem mix_fixed {F : ℕ → ℕ → Prop} {C B : Atoms} (hC : Organizational C) {k : Key} {b : ℕ} (hF : F k.whole b)
    (hk : Constitutive k) : (mix F C B).holds k b ↔ C.holds k b := by
  cases k with
  | reaches X ℓ =>
    obtain rfl : ℓ = 0 := hk
    have hF : F X b := hF
    simp [mix, ofCells, Atoms.holds, hF, hC.reaches_zero]
  | _ => simp only [Key.whole] at hF; simp [mix, ofCells, Atoms.holds, hF]

theorem mix_free {F : ℕ → ℕ → Prop} {C B : Atoms} {k : Key} {b : ℕ} (hF : ¬ F k.whole b) :
    (mix F C B).holds k b ↔ B.holds k b := by
  cases k <;> simp only [Key.whole] at hF <;> simp [mix, ofCells, Atoms.holds, hF] <;> rfl

theorem shaped_mix {F : ℕ → ℕ → Prop} {D : Set ℕ} {C B : Atoms} (hC : Shaped D C) (hB : Shaped D B) :
    Shaped D (mix F C B) := by
  classical
  intro X b
  change Cell.Lawful _ (if F X b then _ else cellOf B X b)
  split_ifs
  · refine ⟨by simp, ?_, (hC X b).mem_con, (hC X b).divided, (hC X b).undivided, (hC X b).two⟩
    rintro ℓ (h | ⟨-, h⟩)
    exacts [.inl h, .inr ⟨Nat.succ_pos _, (hB X b).succ ℓ h⟩]
  · exact hB X b

theorem glue (F : ℕ → ℕ → Prop) {r : List (Finding σ)} {D : Set ℕ} {f : ℕ} (s₀ : σ) (B : σ → Atoms)
    (hB : ∀ t, Organizational (B t)) (hown : ∀ e ∈ r, Says (B e.1) e.2)
    (h₀ : ∀ e ∈ r, ∀ y, carry F e.2 = some y → Says (B s₀) y)
    (hm : ∀ X, SeenMember r X → X ∉ D) (hd : ∀ X, SeenDivided r X → X ∈ D)
    (hf : ∀ e ∈ r, ∀ X c, e.2.1.1 = .inComponent X c → c ≠ f) :
    ∃ A : σ → Atoms, Account F D A ∧ Meets A r := by
  have hC : Shaped D (divide D f (B s₀)) := shaped_divide (hB s₀)
  refine ⟨fun t => mix F (divide D f (B s₀)) (divide D f (B t)),
    ⟨fun t => shaped_mix hC (shaped_divide (hB t)), fun s t k b hF hk => ?_⟩, ?_⟩
  · rw [mix_fixed hC.organizational hF hk, mix_fixed hC.organizational hF hk]
  rintro ⟨t, ⟨k, b⟩, v⟩ he
  have dv : ∀ A, Says A ((k, b), v) → Says (divide D f A) ((k, b), v) := fun A h =>
    says_divide h (fun hv X hk => hm X ⟨_, he, hv, hk⟩) (fun hv X c hk => hd X ⟨_, he, hv, c, hk⟩) (hf _ he)
  have ht := dv _ (hown _ he)
  by_cases hF : F k.whole b
  · by_cases hk : Constitutive k
    · obtain ⟨y, hy, himp⟩ := carry_complete (v := v) hF hk
      exact (mix_fixed hC.organizational hF hk).trans (dv _ (himp _ (hB s₀) (h₀ _ he y hy)))
    · cases k with
      | reaches X ℓ =>
        obtain ⟨ℓ, rfl⟩ : ∃ m, ℓ = m + 1 := Nat.exists_eq_succ_of_ne_zero hk
        have hF' : F X b := hF
        have e : (mix F (divide D f (B s₀)) (divide D f (B t))).holds (.reaches X (ℓ + 1)) b ↔
            (B s₀).constituent X b ∨ (B t).reaches b X (ℓ + 1) := by
          simp [mix, ofCells, Atoms.holds, hF', divide]
        refine e.trans ?_
        cases v
        · have hc : ¬ (B s₀).constituent X b := fun hc => Bool.false_ne_true
            ((h₀ _ he ((.constituent X, b), false) (by simp [carry, hF'])).1 hc)
          exact iff_of_false (fun h => h.elim hc fun h => Bool.false_ne_true ((hown _ he).1 h)) Bool.false_ne_true
        · exact iff_of_true (.inr ((hown _ he).2 rfl)) rfl
      | _ => exact absurd trivial hk
  · exact (mix_free hF).trans ht

/-- A state of form `D` with a bearer `β` that shows the form. -/
noncomputable def ghost (D : Set ℕ) (f β : ℕ) (A : Atoms) : Atoms :=
  open Classical in ofCells fun X b =>
    if b = β then ⟨True, X ∉ D, fun c => X ∈ D ∧ c = f, fun _ => True⟩ else cellOf A X b

theorem shaped_ghost {D : Set ℕ} {f β : ℕ} {A : Atoms} (h : Shaped D A) : Shaped D (ghost D f β A) := by
  classical
  intro X b
  change Cell.Lawful _ (if b = β then _ else cellOf A X b)
  split_ifs
  · refine ⟨Iff.rfl, fun _ _ => trivial, fun _ => trivial, fun hX => ⟨fun hn => hn hX, ?_⟩,
      fun hn i hi => hn hi.1, fun i j k hi hj _ => .inl (hi.2.trans hj.2.symm)⟩
    exact iff_of_true trivial ⟨f, hX, rfl⟩
  · exact h X b

theorem says_ghost {D : Set ℕ} {f β : ℕ} {A : Atoms} {x : (Key × ℕ) × Bool} (hx : x.1.2 ≠ β) :
    Says (ghost D f β A) x ↔ Says A x := by
  obtain ⟨⟨k, b⟩, v⟩ := x
  have hx : b ≠ β := hx
  cases k <;> simp [Says, ghost, ofCells, cellOf, Atoms.holds, hx]

theorem Account.carried {F : ℕ → ℕ → Prop} {D : Set ℕ} {A : σ → Atoms} {r : List (Finding σ)}
    (hA : Account F D A) (hm : Meets A r) (s : σ) :
    ∀ e ∈ r, ∀ y, carry F e.2 = some y → Says (A s) y := by
  intro e he y hy
  obtain ⟨-, hF, hk, himp, -, -⟩ := carry_spec hy
  exact (hA.fixed s e.1 _ _ hF hk).trans (himp _ (hA.shaped e.1).organizational (hm e he))

theorem Account.ghost_fits {F : ℕ → ℕ → Prop} {D : Set ℕ} {A : σ → Atoms} {r : List (Finding σ)} {f β : ℕ}
    (hA : Account F D A) (hm : Meets A r) (hfr : Fresh f β r) (s : σ) : Fits (ghost D f β (A s)) (ledger F f β r s) := by
  intro x hx
  change Says _ x
  rcases mem_ledger.1 hx with h | ⟨e, he, hc⟩ | ⟨e, he, hk⟩
  · exact (says_ghost (hfr _ h).1).2 (hm _ h)
  · exact (says_ghost (by rw [(carry_spec hc).1]; exact (hfr _ he).1)).2 (hA.carried hm s e he x hc)
  · obtain ⟨t, ⟨k, b⟩, v⟩ := e
    have ht := hm _ he
    cases k <;> cases v <;> simp only [mark, reduceCtorEq, Option.some.injEq] at hk <;> subst hk
    · rename_i X
      have hn : X ∉ D := fun hX => ((hA.shaped t X b).divided hX).1 (ht.2 rfl)
      exact iff_of_true (by simpa [ghost, ofCells, Atoms.holds] using hn) rfl
    · rename_i X c
      have hX : X ∈ D := by_contra fun hn => (hA.shaped t X b).undivided hn c (ht.2 rfl)
      exact iff_of_true (by simpa [ghost, ofCells, Atoms.holds] using hX) rfl

theorem forms_iff {F : ℕ → ℕ → Prop} {r : List (Finding σ)} (h : Accountable F r) (D : Set ℕ) :
    (∃ A : σ → Atoms, Account F D A ∧ Meets A r) ↔
      (∀ X, SeenMember r X → X ∉ D) ∧ ∀ X, SeenDivided r X → X ∈ D := by
  constructor
  swap
  · rintro ⟨hm, hd⟩
    obtain ⟨D', A, hA, hr⟩ := h
    obtain ⟨f, β, hf⟩ := exists_fresh r
    by_cases hs : Nonempty σ
    · obtain ⟨s₀⟩ := hs
      exact glue F s₀ A (fun t => (hA.shaped t).organizational) hr (hA.carried hr s₀) hm hd fun e he => (hf e he).2
    · exact ⟨A, ⟨fun s => absurd ⟨s⟩ hs, fun s => absurd ⟨s⟩ hs⟩, hr⟩
  rintro ⟨A, hA, hr⟩
  constructor
  · rintro X ⟨⟨t, ⟨k, b⟩, v⟩, he, hv, hk⟩ hX
    simp only at hv hk; subst hv hk
    exact ((hA.shaped t X b).divided hX).1 ((hr _ he).2 rfl)
  · rintro X ⟨⟨t, ⟨k, b⟩, v⟩, he, hv, c, hk⟩
    simp only at hv hk; subst hv hk
    exact by_contra fun hn => (hA.shaped t X b).undivided hn c ((hr _ he).2 rfl)

theorem accountable_iff (F : ℕ → ℕ → Prop) (r : List (Finding σ)) {f β : ℕ} (hfr : Fresh f β r) :
    Accountable F r ↔ ∀ s, ¬ Conflict (ledger F f β r s) := by
  constructor
  · rintro ⟨D, A, hA, hr⟩ s
    exact not_conflict_of_fits (shaped_ghost (hA.shaped s)).organizational (hA.ghost_fits hr hfr s)
  · intro h
    by_cases hs : Nonempty σ
    swap
    · have e : r = [] := List.eq_nil_iff_forall_not_mem.2 fun e _ => hs ⟨e.1⟩
      exact ⟨∅, fun s => absurd ⟨s⟩ hs, ⟨fun s => absurd ⟨s⟩ hs, fun s => absurd ⟨s⟩ hs⟩, by simp [e, Meets]⟩
    obtain ⟨s₀⟩ := hs
    have : ∀ s, ∃ B, Organizational B ∧ Fits B (ledger F f β r s) := fun s => by
      obtain ⟨O, hO, -, hB⟩ := (exists_fits_iff_not_conflict _ 0).2 (h s)
      exact ⟨_, organizational_atoms hO, hB⟩
    choose B hB hfit using this
    have marked : ∀ e ∈ r, ∀ y, mark f β e.2 = some y → Says (B s₀) y := fun e he y hy =>
      hfit s₀ y (mem_ledger.2 (.inr (.inr ⟨e, he, hy⟩)))
    have hm : ∀ X, SeenMember r X → ¬ SeenDivided r X := by
      rintro X ⟨⟨t, ⟨k, b⟩, v⟩, he, hv, hk⟩ ⟨⟨t', ⟨k', b'⟩, v'⟩, he', hv', c, hk'⟩
      simp only at hv hk hv' hk'; subst hv hk hv' hk'
      have h1 := (marked _ he ((.member X, β), true) rfl).2 rfl
      have h2 := (marked _ he' ((.inComponent X f, β), true) rfl).2 rfl
      exact ((hB s₀).components X ⟨f, β, h2⟩ β).1 h1
    obtain ⟨A, hA, hr⟩ := glue F s₀ B hB (D := {X | SeenDivided r X}) (f := f) (r := r)
      (fun e he => hfit e.1 e.2 (mem_ledger.2 (.inl he)))
      (fun e he y hy => hfit s₀ y (mem_ledger.2 (.inr (.inl ⟨e, he, hy⟩)))) hm (fun X h => h)
      fun e he => (hfr e he).2
    exact ⟨_, A, hA, hr⟩

theorem accountable_iff_three (F : ℕ → ℕ → Prop) (r : List (Finding σ)) :
    Accountable F r ↔ ∀ r', r' ⊆ r → r'.length ≤ 3 → Accountable F r' := by
  refine ⟨fun ⟨D, A, hA, hr⟩ r' h _ => ⟨D, A, hA, fun e he => hr e (h he)⟩, fun h => ?_⟩
  obtain ⟨f, β, hfr⟩ := exists_fresh r
  refine (accountable_iff F r hfr).2 fun s hc => ?_
  have origin : ∀ x ∈ ledger F f β r s, ∃ e ∈ r, ∀ r' : List (Finding σ), e ∈ r' → x ∈ ledger F f β r' s := by
    intro x hx
    rcases mem_ledger.1 hx with hx | ⟨e, he, hx⟩ | ⟨e, he, hx⟩
    · exact ⟨_, hx, fun r' h => mem_ledger.2 (.inl h)⟩
    · exact ⟨e, he, fun r' h => mem_ledger.2 (.inr (.inl ⟨e, h, hx⟩))⟩
    · exact ⟨e, he, fun r' h => mem_ledger.2 (.inr (.inr ⟨e, h, hx⟩))⟩
  have no : ∀ e₁ ∈ r, ∀ e₂ ∈ r, ∀ e₃ ∈ r, ¬ Conflict (ledger F f β [e₁, e₂, e₃] s) := by
    intro e₁ h₁ e₂ h₂ e₃ h₃
    have sub : [e₁, e₂, e₃] ⊆ r := by simp [h₁, h₂, h₃]
    exact (accountable_iff F _ fun e he => hfr e (sub he)).1 (h _ sub (by simp)) s
  rcases hc with ⟨x, hx, y, hy, hv, hb, hE⟩ | ⟨x, hx, y, hy, hv, hX⟩ | ⟨x, hx, y, hy, z, hz, hv, hb, hC⟩
  · obtain ⟨e₁, h₁, k₁⟩ := origin x hx
    obtain ⟨e₂, h₂, k₂⟩ := origin y hy
    exact no _ h₁ _ h₂ _ h₂ (.inl ⟨x, k₁ _ (by simp), y, k₂ _ (by simp), hv, hb, hE⟩)
  · obtain ⟨e₁, h₁, k₁⟩ := origin x hx
    obtain ⟨e₂, h₂, k₂⟩ := origin y hy
    exact no _ h₁ _ h₂ _ h₂ (.inr (.inl ⟨x, k₁ _ (by simp), y, k₂ _ (by simp), hv, hX⟩))
  · obtain ⟨e₁, h₁, k₁⟩ := origin x hx
    obtain ⟨e₂, h₂, k₂⟩ := origin y hy
    obtain ⟨e₃, h₃, k₃⟩ := origin z hz
    exact no _ h₁ _ h₂ _ h₃ (.inr (.inr ⟨x, k₁ _ (by simp), y, k₂ _ (by simp), z, k₃ _ (by simp), hv, hb, hC⟩))

/-! ## 3. What findings settle about a state -/

def Settles (F : ℕ → ℕ → Prop) (r : List (Finding σ)) (s : σ) (k : Key) (b : ℕ) (v : Bool) : Prop :=
  ∀ (D : Set ℕ) (A : σ → Atoms), Account F D A → Meets A r → ((A s).holds k b ↔ v = true)

/-- What is read in `s`, or carried there from a reading in any state. -/
def Known (F : ℕ → ℕ → Prop) (r : List (Finding σ)) (s : σ) (x : (Key × ℕ) × Bool) : Prop :=
  (s, x) ∈ r ∨ ∃ e ∈ r, carry F e.2 = some x

theorem settles_iff_ledger {F : ℕ → ℕ → Prop} {r : List (Finding σ)} (hr : Accountable F r) {s : σ} {k : Key}
    {b : ℕ} {v : Bool} {f β : ℕ} (hfr : Fresh f β ((s, (k, b), !v) :: r)) :
    Settles F r s k b v ↔ Conflict (((k, b), !v) :: ledger F f β r s) := by
  have hfr' : Fresh f β r := fun e he => hfr e (List.mem_cons_of_mem _ he)
  have hb : b ≠ β := (hfr _ List.mem_cons_self).1
  have flip : ∀ A : Atoms, Says A ((k, b), !v) ↔ ¬ (A.holds k b ↔ v = true) := fun A => by
    cases v <;> simp [Says]
  constructor
  · intro hs
    by_contra hc
    obtain ⟨O, hO, -, hfit⟩ := (exists_fits_iff_not_conflict _ 0).2 hc
    have led := fun t => (accountable_iff F r hfr').1 hr t
    have : ∀ t, ∃ B, Organizational B ∧ Fits B (ledger F f β r t) := fun t => by
      obtain ⟨O, hO, -, hB⟩ := (exists_fits_iff_not_conflict _ 0).2 (led t)
      exact ⟨_, organizational_atoms hO, hB⟩
    choose B hB hBfit using this
    classical
    let B' : σ → Atoms := fun t => if t = s then O.atoms else B t
    have hB' : ∀ t, Organizational (B' t) := fun t => by
      simp only [B']; split_ifs
      exacts [organizational_atoms hO, hB t]
    have Bs : B' s = O.atoms := ite_eq_left rfl
    have new : Says O.atoms ((k, b), !v) := hfit _ List.mem_cons_self
    have old : ∀ x ∈ ledger F f β r s, Says O.atoms x := fun x hx => hfit x (List.mem_cons_of_mem _ hx)
    have wm : ∀ X, SeenMember ((s, (k, b), !v) :: r) X → ∃ b', O.atoms.member X b' := by
      rintro X ⟨e, he, hv, hk⟩
      rcases List.mem_cons.1 he with rfl | he
      · simp only at hv hk; subst hk; exact ⟨b, new.2 hv⟩
      · obtain ⟨t, ⟨k', b'⟩, v'⟩ := e
        simp only at hv hk; subst hv hk
        exact ⟨β, (old ((.member X, β), true) (mem_ledger.2 (.inr (.inr ⟨_, he, rfl⟩)))).2 rfl⟩
    have wd : ∀ X, SeenDivided ((s, (k, b), !v) :: r) X → ∃ c b', O.atoms.inComponent X c b' := by
      rintro X ⟨e, he, hv, c, hk⟩
      rcases List.mem_cons.1 he with rfl | he
      · simp only at hv hk; subst hk; exact ⟨c, b, new.2 hv⟩
      · obtain ⟨t, ⟨k', b'⟩, v'⟩ := e
        simp only at hv hk; subst hv hk
        exact ⟨f, β, (old ((.inComponent X f, β), true) (mem_ledger.2 (.inr (.inr ⟨_, he, rfl⟩)))).2 rfl⟩
    obtain ⟨A, hA, hm⟩ := glue F (r := (s, (k, b), !v) :: r) (D := {X | SeenDivided ((s, (k, b), !v) :: r) X})
      (f := f) s B' hB'
      (by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact Bs ▸ new
        · by_cases ht : e.1 = s
          · rw [ht, Bs]; exact old _ (mem_ledger.2 (.inl (ht ▸ he)))
          · have : B' e.1 = B e.1 := ite_eq_right ht
            rw [this]; exact hBfit _ _ (mem_ledger.2 (.inl he)))
      (by
        intro e he y hy
        rw [Bs]
        rcases List.mem_cons.1 he with rfl | he
        · exact (carry_spec hy).2.2.2.1 _ (organizational_atoms hO) new
        · exact old y (mem_ledger.2 (.inr (.inl ⟨e, he, hy⟩))))
      (fun X h hd => by
        obtain ⟨b', hm⟩ := wm X h
        exact ((organizational_atoms hO).components X (wd X hd) b').1 hm)
      (fun X h => h) (fun e he => (hfr e he).2)
    have h1 := hs _ A hA fun e he => hm e (List.mem_cons_of_mem _ he)
    exact (flip _).1 (hm _ List.mem_cons_self) h1
  · intro hc D A hA hm
    by_contra hne
    refine not_conflict_of_fits (shaped_ghost (f := f) (β := β) (hA.shaped s)).organizational (fun x hx => ?_) hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (says_ghost (x := ((k, b), !v)) hb).2 ((flip _).2 hne)
    · exact hA.ghost_fits hm hfr' s x hx

theorem settles_reduce {F : ℕ → ℕ → Prop} {r : List (Finding σ)} (hr : Accountable F r) (s : σ) (k : Key)
    (b : ℕ) (v : Bool) : ∃ f β, Fresh f β ((s, (k, b), !v) :: r) ∧ ¬ Conflict (ledger F f β r s) ∧
      (Settles F r s k b v ↔
        ∀ O : Org, O.wellFormed = true → Fits O.atoms (ledger F f β r s) →
          (O.atoms.holds k b ↔ v = true)) := by
  obtain ⟨f, β, h⟩ := exists_fresh ((s, (k, b), !v) :: r)
  exact ⟨f, β, h, (accountable_iff F r fun e he => h e (List.mem_cons_of_mem _ he)).1 hr s,
    (settles_iff_ledger hr h).trans
      (Readings.settles_iff (ledger F f β r s) k b v).symm⟩

theorem known_of_ledger {F : ℕ → ℕ → Prop} {f β : ℕ} {r : List (Finding σ)} {s : σ} {k : Key} {b : ℕ} {v : Bool}
    (hb : b ≠ β) (h : ((k, b), v) ∈ ledger F f β r s) : Known F r s ((k, b), v) := by
  rcases mem_ledger.1 h with h | h | ⟨⟨t, ⟨k', b'⟩, v'⟩, -, hm⟩
  · exact .inl h
  · exact .inr h
  · cases k' <;> cases v' <;> simp only [mark, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hm <;>
      exact absurd hm.1.2.symm hb

theorem ledger_of_known {F : ℕ → ℕ → Prop} {f β : ℕ} {r : List (Finding σ)} {s : σ} {x : (Key × ℕ) × Bool}
    (h : Known F r s x) : x ∈ ledger F f β r s :=
  mem_ledger.2 (h.elim .inl fun h => .inr (.inl h))

theorem settles_true_iff {F : ℕ → ℕ → Prop} {r : List (Finding σ)} (hr : Accountable F r) (s : σ) (k : Key)
    (b : ℕ) : Settles F r s k b true ↔ ∃ k', Known F r s ((k', b), true) ∧ Entails k' k := by
  obtain ⟨f, β, hfr, hc, he⟩ := settles_reduce hr s k b true
  have hb : b ≠ β := (hfr _ List.mem_cons_self).1
  rw [he]
  simp only [iff_true]
  rw [Readings.settles_true_iff hc]
  exact exists_congr fun k' => and_congr_left fun _ => ⟨known_of_ledger hb, ledger_of_known⟩

theorem settles_false_iff {F : ℕ → ℕ → Prop} {r : List (Finding σ)} (hr : Accountable F r) (s : σ) (k : Key)
    (b : ℕ) : Settles F r s k b false ↔
      (∃ k', Known F r s ((k', b), false) ∧ Entails k k') ∨ (∃ e ∈ r, e.2.2 = true ∧ Excludes k e.2.1.1) ∨
        ∃ k₁ k₂, Known F r s ((k₁, b), true) ∧ Known F r s ((k₂, b), true) ∧ Crowds k k₁ k₂ := by
  obtain ⟨f, β, hfr, hc, he⟩ := settles_reduce hr s k b false
  have hb : b ≠ β := (hfr _ List.mem_cons_self).1
  rw [he]
  simp only [Bool.false_eq_true, iff_false]
  rw [Readings.settles_false_iff hc]
  refine or_congr (exists_congr fun k' => and_congr_left fun _ => ⟨known_of_ledger hb, ledger_of_known⟩)
    (or_congr ⟨?_, ?_⟩ (exists_congr fun k₁ => exists_congr fun k₂ =>
      and_congr ⟨known_of_ledger hb, ledger_of_known⟩ (and_congr_left fun _ => ⟨known_of_ledger hb, ledger_of_known⟩)))
  · rintro ⟨k', b', h, hX⟩
    rcases mem_ledger.1 h with h | ⟨e, he, h⟩ | ⟨⟨t, ⟨k₀, b₀⟩, v₀⟩, he, h⟩
    · exact ⟨_, h, rfl, hX⟩
    · have hs := carry_spec h
      have : e.2 = ((k', b'), true) := by
        cases k <;> cases k' <;> simp only [Excludes] at hX
        exacts [hs.2.2.2.2.1 _ _ rfl, hs.2.2.2.2.2 _ rfl]
      exact ⟨e, he, by rw [this], by rw [this]; exact hX⟩
    · refine ⟨_, he, ?_⟩
      cases k₀ <;> cases v₀ <;> simp only [mark, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
      all_goals obtain ⟨⟨rfl, -⟩, -⟩ := h
      all_goals exact ⟨rfl, by cases k <;> simp only [Excludes] at hX ⊢; exact hX⟩
  · rintro ⟨⟨t, ⟨k₀, b₀⟩, v₀⟩, he, hv, hX⟩
    simp only at hv hX; subst hv
    cases k with
    | member X =>
      cases k₀ <;> simp only [Excludes] at hX
      subst hX
      exact ⟨_, β, mem_ledger.2 (.inr (.inr ⟨_, he, rfl⟩)), rfl⟩
    | inComponent X c =>
      cases k₀ <;> simp only [Excludes] at hX
      subst hX
      exact ⟨_, β, mem_ledger.2 (.inr (.inr ⟨_, he, rfl⟩)), rfl⟩
    | _ => simp [Excludes] at hX

/-! ## 4. Separating examples -/

/-- One bearer read in three components of a whole, once in each of three states. -/
def threeStates : List (Finding (Fin 3)) :=
  [(0, (.inComponent 0 1, 0), true), (1, (.inComponent 0 2, 0), true), (2, (.inComponent 0 3, 0), true)]

theorem three_states_move : Accountable (fun _ _ => False) threeStates := by
  refine ⟨{0}, fun s => ofCells fun X _ => ⟨X = 0, False, fun c => X = 0 ∧ c = s.val + 1, fun _ => X = 0⟩,
    ⟨fun s X b => ?_, fun _ _ _ _ h => h.elim⟩, ?_⟩
  · refine ⟨Iff.rfl, fun _ h => h, False.elim, fun hX => ⟨id, fun h => ⟨_, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩,
      fun hn _ h => hn h.1, fun i j _ hi hj _ => .inl (hi.2.trans hj.2.symm)⟩
  · intro e he
    simp only [threeStates, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact iff_of_true ⟨rfl, rfl⟩ rfl

theorem three_states_not_kept : ¬ Accountable (fun _ _ => True) threeStates := by
  rintro ⟨D, A, hA, hm⟩
  have h : ∀ e ∈ threeStates, Says (A 0) e.2 := by
    intro e he
    have := hm e he
    simp only [threeStates, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> refine (hA.fixed 0 _ _ _ ?_ ?_).trans this <;> trivial
  exact not_conflict_of_fits (hA.shaped 0).organizational (r := threeStates.map Prod.snd)
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact h e he) (by decide)

theorem form_is_shared_alone (F : ℕ → ℕ → Prop) :
    Accountable F [((0 : Fin 2), (.member 0, 0), true)] ∧
      Accountable F [((1 : Fin 2), (.inComponent 0 1, 1), true)] := by
  constructor
  · refine ⟨∅, fun _ => ofCells fun _ _ => ⟨True, True, fun _ => False, fun _ => True⟩,
      ⟨fun _ _ _ => ⟨Iff.rfl, fun _ h => h, fun _ => trivial, False.elim, fun _ _ h => h,
        fun _ _ _ h => h.elim⟩, fun _ _ _ _ _ _ => Iff.rfl⟩, fun e he => ?_⟩
    rw [List.mem_singleton.1 he]
    exact iff_of_true trivial rfl
  · refine ⟨Set.univ, fun _ => ofCells fun _ _ => ⟨True, False, fun c => c = 1, fun _ => True⟩,
      ⟨fun _ X _ => ⟨Iff.rfl, fun _ h => h, False.elim, fun _ => ⟨id, iff_of_true trivial ⟨1, rfl⟩⟩,
        fun h => absurd (Set.mem_univ X) h, fun _ _ _ hi hj _ => .inl (hi.trans hj.symm)⟩,
        fun _ _ _ _ _ _ => Iff.rfl⟩, fun e he => ?_⟩
    rw [List.mem_singleton.1 he]
    exact iff_of_true rfl rfl

theorem form_is_shared (F : ℕ → ℕ → Prop) :
    ¬ Accountable F [((0 : Fin 2), (.member 0, 0), true), (1, (.inComponent 0 1, 1), true)] := by
  rintro ⟨D, A, hA, hm⟩
  have h1 : (A 0).member 0 0 := (hm (0, (.member 0, 0), true) (by simp)).2 rfl
  have h2 : (A 1).inComponent 0 1 1 := (hm (1, (.inComponent 0 1, 1), true) (by simp)).2 rfl
  have hD : (0 : ℕ) ∈ D := by_contra fun hn => (hA.shaped 1 0 1).undivided hn 1 h2
  exact ((hA.shaped 0 0 0).divided hD).1 h1

end Cascade.Organization.Supplier.ChangingConstitution
