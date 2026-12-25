import Mathlib

/-!
# Withdrawals that name only a pattern

Constituents may rest on several others, jointly or as alternatives.  A withdrawal that names only a pattern takes away
some constituent of that pattern, with all that falls with it, so a word of patterns has several possible outcomes.

* If the dependence has no cycle, so that whatever falls with a constituent has a greater rank, which patterns can
  remain after each word determines how many constituents have each pattern (`pattern_can_remain_iff`).
* The outcomes possible after each word, described by the patterns that remain, do not determine the dependence up to
  isomorphism, already for three constituents of one pattern (`outcomes_not_dependence`).
* Nor do the patterns seen after every single withdrawal, with each withdrawal in one description answered by one in the
  other for any number of steps (`alike_not_dependence`: two partial orders on eight constituents of one pattern).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.UnnamedWithdrawal

variable {P A : Type} [DecidableEq P] [DecidableEq A]

/-- What can remain of `S` after a word of patterns.  `drop S x` is what remains when `x` is withdrawn, and a pattern no
constituent has is passed over. -/
def outcomes (drop : Finset P → P → Finset P) (ℓ : P → A) : List A → Finset P → Finset (Finset P)
  | [], S => {S}
  | T :: w, S => if ∃ x ∈ S, ℓ x = T then (S.filter (ℓ · = T)).biUnion fun x => outcomes drop ℓ w (drop S x)
      else outcomes drop ℓ w S

theorem pattern_can_remain_iff (drop : Finset P → P → Finset P) (ℓ : P → A) (hd : ∀ S x, drop S x ⊆ S.erase x)
    (r : P → ℕ) (hr : ∀ S, ∀ x ∈ S, ∀ y ∈ S.erase x, y ∉ drop S x → r x < r y) (T : A) (k : ℕ) (S : Finset P) :
    (∃ S' ∈ outcomes drop ℓ (.replicate k T) S, ∃ x ∈ S', ℓ x = T) ↔ k < (S.filter (ℓ · = T)).card := by
  induction k generalizing S with
  | zero => simp [outcomes, Finset.card_pos, Finset.filter_nonempty_iff]
  | succ k ih =>
    rw [List.replicate_succ, outcomes]
    split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨S', ⟨x, ⟨hx, hT⟩, hS'⟩, h'⟩
        refine Nat.lt_of_le_of_lt ((ih _).1 ⟨S', hS', h'⟩) (Finset.card_lt_card ?_)
        exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset_filter _ ((hd S x).trans (Finset.erase_subset _ _)),
          fun e => Finset.notMem_erase x S (hd S x (Finset.mem_filter.1 (e ▸ Finset.mem_filter.2 ⟨hx, hT⟩)).1)⟩
      · intro hk
        -- withdraw a constituent of pattern `T` of greatest rank: no other of that pattern falls with it
        obtain ⟨x, hx, hmax⟩ := (S.filter (ℓ · = T)).exists_max_image r (Finset.card_pos.1 (by omega))
        have e : (S.filter (ℓ · = T)).erase x ⊆ (drop S x).filter (ℓ · = T) := fun y hy => by
          simp only [Finset.mem_erase, Finset.mem_filter] at hy hx hmax ⊢
          refine ⟨by_contra fun hn => ?_, hy.2.2⟩
          exact (hr S x hx.1 y (Finset.mem_erase.2 ⟨hy.1, hy.2.1⟩) hn).not_ge (hmax y hy.2)
        have := Finset.card_le_card e
        rw [Finset.card_erase_of_mem hx] at this
        obtain ⟨S', hS', h'⟩ := (ih (drop S x)).2 (by omega)
        exact ⟨S', ⟨x, Finset.mem_filter.1 hx, hS'⟩, h'⟩
    · have : S.filter (ℓ · = T) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx e => h ⟨x, hx, e⟩
      have := (ih S).not.2 (by simp [this])
      simp_all

/-- What remains when `x` falls with all that rests on it, directly or not: `le x y` says that `y` rests on `x`. -/
def dropAbove (le : P → P → Prop) [DecidableRel le] (S : Finset P) (x : P) : Finset P := S.filter (¬ le x ·)

/-- One constituent resting on two others jointly; or one resting on a second, beside an independent third. -/
def joint : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ y = 2
def beside : Fin 3 → Fin 3 → Prop := fun x y => x = y ∨ x = 0 ∧ y = 1

instance : DecidableRel joint := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel beside := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem outcomes_not_dependence :
    (∀ w : List Unit, (outcomes (dropAbove joint) (fun _ => ()) w .univ).image Finset.card =
      (outcomes (dropAbove beside) (fun _ => ()) w .univ).image Finset.card) ∧ IsEmpty (joint ≃r beside) := by
  -- a word at least as long as `S` leaves nothing
  have long (le : Fin 3 → Fin 3 → Prop) [DecidableRel le] (hle : ∀ x, le x x) (w : List Unit) (S : Finset (Fin 3))
      (h : S.card ≤ w.length) : outcomes (dropAbove le) (fun _ => ()) w S = {∅} := by
    induction w generalizing S with
    | nil => simpa [outcomes] using h
    | cons _ w ih =>
      rw [outcomes]
      split_ifs with hS
      · have (x) (hx : x ∈ S) : outcomes (dropAbove le) (fun _ => ()) w (dropAbove le S x) = {∅} := by
          refine ih _ (Nat.le_of_lt_succ ((Finset.card_lt_card ?_).trans_le h))
          exact Finset.filter_ssubset.2 ⟨x, hx, by simp [hle]⟩
        obtain ⟨x, hx, -⟩ := hS
        ext S'
        simp only [Finset.mem_biUnion, Finset.mem_filter, and_true]
        exact ⟨fun ⟨x, hx, h⟩ => this x hx ▸ h, fun h => ⟨x, hx, this x hx ▸ h⟩⟩
      · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => hS ⟨x, hx, rfl⟩
        exact ih S (by simp [this])
  refine ⟨fun w => ?_, ⟨fun e => ?_⟩⟩
  · match w with
    | [] => rfl
    | [_] | [_, _] => decide +revert
    | _ :: _ :: _ :: w => rw [long joint (by decide) _ _ (by simp), long beside (by decide) _ _ (by simp)]
  · have h : ∀ a b c, beside a c → beside b c → a ≠ c → b ≠ c → a = b := by decide
    have := h (e 0) (e 1) (e 2) (e.map_rel_iff.2 (by decide)) (e.map_rel_iff.2 (by decide))
    simp at this

/-- The second of two constituents rests on the first. -/
def onFirst : Fin 2 → Fin 2 → Prop := fun x y => x = y ∨ x = 0
instance : DecidableRel onFirst := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem counts_not_outcomes :
    (outcomes (dropAbove onFirst) (fun _ => ()) [()] .univ).image Finset.card = {0, 1} ∧
      (outcomes (dropAbove (P := Fin 2) Eq) (fun _ => ()) [()] .univ).image Finset.card = {1} := by
  decide

/-- Two finite descriptions with a dependence that is a partial order, constituents falling with any they rest on, look
alike for `n` steps if their patterns agree with multiplicity and each withdrawal in one is answered in the other by one
of the same pattern after which they look alike for the remaining steps. -/
def AlikeFor {P Q : Type} [DecidableEq P] [DecidableEq Q] (le : P → P → Prop) (le' : Q → Q → Prop) [DecidableRel le]
    [DecidableRel le'] (ℓ : P → A) (ℓ' : Q → A) : ℕ → Finset P → Finset Q → Prop
  | 0, S, S' => S.val.map ℓ = S'.val.map ℓ'
  | n + 1, S, S' => S.val.map ℓ = S'.val.map ℓ' ∧
      (∀ x ∈ S, ∃ y ∈ S', ℓ x = ℓ' y ∧ AlikeFor le le' ℓ ℓ' n (dropAbove le S x) (dropAbove le' S' y)) ∧
      ∀ y ∈ S', ∃ x ∈ S, ℓ x = ℓ' y ∧ AlikeFor le le' ℓ ℓ' n (dropAbove le S x) (dropAbove le' S' y)

/-- `y` rests on `x` when digit `y` of `u x` is one. -/
def RestsBy (u : Fin 8 → ℕ) (x y : Fin 8) : Prop := (u x).testBit y

instance (u : Fin 8 → ℕ) : DecidableRel (RestsBy u) := fun _ _ => inferInstanceAs (Decidable (_ = true))

/-- Constituents 2 and 3 rest on 0, 4 and 5 on 1, constituent 6 on 2, 3 and 4, and 7 on 2, 3 and 5. -/
def pairShared : Fin 8 → ℕ :=
  ![0b11001101, 0b11110010, 0b11000100, 0b11001000, 0b01010000, 0b10100000, 0b01000000, 0b10000000]

/-- The same, except that 7 rests on 2, 4 and 5. -/
def pairSplit : Fin 8 → ℕ :=
  ![0b11001101, 0b11110010, 0b11000100, 0b01001000, 0b11010000, 0b10100000, 0b01000000, 0b10000000]

theorem alike_not_dependence : IsPartialOrder _ (RestsBy pairShared) ∧ IsPartialOrder _ (RestsBy pairSplit) ∧
    (∀ n, AlikeFor (RestsBy pairShared) (RestsBy pairSplit) (fun _ => ()) (fun _ => ()) n .univ .univ) ∧
      IsEmpty (RestsBy pairShared ≃r RestsBy pairSplit) := by
  have po (u) (h : (∀ x, RestsBy u x x) ∧ (∀ x y z, RestsBy u x y → RestsBy u y z → RestsBy u x z) ∧
      ∀ x y, RestsBy u x y → RestsBy u y x → x = y) : IsPartialOrder _ (RestsBy u) :=
    { refl := h.1, trans := h.2.1, antisymm := h.2.2 }
  refine ⟨po _ (by decide +kernel), po _ (by decide +kernel), fun n => ?_, ⟨fun e => ?_⟩⟩
  · -- sets of constituents are the digits of numbers below 256
    let all := List.range 256
    let set (s : ℕ) : Finset (Fin 8) := Finset.univ.filter fun x => s.testBit x.val
    let left (u : Fin 8 → ℕ) (s : ℕ) (x : Fin 8) : ℕ := s &&& (u x ^^^ 255)
    let closed (u : Fin 8 → ℕ) (s : ℕ) : Bool := ∀ x y : Fin 8, s.testBit y → (u x).testBit y → s.testBit x
    let resting (u : Fin 8 → ℕ) (s d : ℕ) : ℕ := ((set s).filter fun x => (set (s &&& u x)).card = d).card
    let alike (s t : ℕ) : Bool := decide (∀ d : Fin 6, resting pairShared s d = resting pairSplit t d)
    have hleft (u s x) : dropAbove (RestsBy u) (set s) x = set (left u s x) := by
      ext y
      have : (255 : ℕ).testBit y = true := by revert y; decide
      simp [dropAbove, set, left, RestsBy, this]
    have step : ∀ s ∈ all, closed pairShared s → ∀ t ∈ all, closed pairSplit t → alike s t →
        (set s).card = (set t).card ∧
        (∀ x : Fin 8, s.testBit x → ∃ y : Fin 8, t.testBit y ∧ alike (left pairShared s x) (left pairSplit t y)) ∧
        ∀ y : Fin 8, t.testBit y → ∃ x : Fin 8, s.testBit x ∧ alike (left pairShared s x) (left pairSplit t y) := by
      decide +kernel
    have low : ∀ s ∈ all, ∀ x, (closed pairShared s → closed pairShared (left pairShared s x)) ∧
        (closed pairSplit s → closed pairSplit (left pairSplit s x)) := by decide +kernel
    have lt {u s x} (h : s ∈ all) : left u s x ∈ all :=
      List.mem_range.2 (Nat.and_le_left.trans_lt (List.mem_range.1 h))
    have main (n : ℕ) : ∀ s ∈ all, closed pairShared s → ∀ t ∈ all, closed pairSplit t → alike s t →
        AlikeFor (RestsBy pairShared) (RestsBy pairSplit) (fun _ => ()) (fun _ => ()) n (set s) (set t) := by
      induction n with
      | zero =>
        intro s hs cs t ht ct h
        simp [AlikeFor, (step s hs cs t ht ct h).1]
      | succ n ih =>
        intro s hs cs t ht ct h
        obtain ⟨h0, h1, h2⟩ := step s hs cs t ht ct h
        refine ⟨by simp [h0], fun x hx => ?_, fun y hy => ?_⟩
        · obtain ⟨y, hy, h⟩ := h1 x (by simpa [set] using hx)
          exact ⟨y, by simpa [set] using hy, rfl, by
            rw [hleft, hleft]; exact ih _ (lt hs) ((low s hs x).1 cs) _ (lt ht) ((low t ht y).2 ct) h⟩
        · obtain ⟨x, hx, h⟩ := h2 y (by simpa [set] using hy)
          exact ⟨x, by simpa [set] using hx, rfl, by
            rw [hleft, hleft]; exact ih _ (lt hs) ((low s hs x).1 cs) _ (lt ht) ((low t ht y).2 ct) h⟩
    have full : set 255 = .univ := by decide +kernel
    exact full ▸ main n 255 (by simp [all]) (by decide +kernel) 255 (by simp [all]) (by decide +kernel)
      (by decide +kernel)
  · -- in the first, two constituents that rest on one have two others resting on both
    have h : ∀ x y y', RestsBy pairSplit x y → RestsBy pairSplit x y' → x ≠ y → x ≠ y' → y ≠ y' →
        ∀ z z', RestsBy pairSplit y z → RestsBy pairSplit y' z → RestsBy pairSplit y z' → RestsBy pairSplit y' z' →
          z = z' := by decide +kernel
    have r {x y} (h : RestsBy pairShared x y) := e.map_rel_iff.2 h
    have := h (e 0) (e 2) (e 3) (r (by decide)) (r (by decide)) (by simp) (by simp) (by simp) (e 6) (e 7)
      (r (by decide)) (r (by decide)) (r (by decide)) (r (by decide))
    simp at this

end Cascade.Language.PatternSummaries.UnnamedWithdrawal
