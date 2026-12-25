import Cascade.Language.Horn
import Mathlib.Data.Finset.Card

/-!
# The deciding member of finitely many Horn clauses, by propagation

For finitely many clauses Horn along `pol` over an interval, `Clause.propagate` starts at the least member of
the interval along `pol` and, in each of as many rounds as there are clauses, makes true the rising literals of
the violated clauses.  The result is a member of the clause family iff the family is nonempty
(`Clause.nonempty_iff_propagate_mem`), and is then the pointwise meet at which necessity is decided
(`Clause.propagate_eq_meet`).  For dual Horn clauses take the opposite orientation: the result is the greatest
member along `pol`, at which possibility is decided.

The procedure keeps the list of the raised tuples (`Clause.run`), and `Clause.guard` tests at its end whether the
family is nonempty (`Clause.nonempty_iff_guard`).  Both count each comparison of a literal with the current extent,
and the guard counts one test for each raised tuple.  With `n` clauses and `m` literals in all, at most `m` tuples
are raised (`Clause.run_length_le`), the propagation makes at most `n * m` comparisons (`Clause.run_work_le`), and
with the guard the count is at most `(n + 2) * m` (`Clause.guard_work_le`).  Not counted: the search of the list of
raised tuples, at most `m` long, and of the known or possible tuples in each comparison; the selection of the
rising literals of the violated clauses and their insertion in the list; and the test that every known tuple is
possible, which does not involve the clauses.
-/

set_option autoImplicit false

namespace Cascade.Language.Clause

variable {σ : Signature} {E : Type} [DecidableEq σ.rel] [DecidableEq E]

/-- One round: a tuple takes the value `pol` gives its symbol when some violated clause has the rising literal
on that tuple; the other tuples keep their value. -/
def raise (pol : σ.rel → Bool) (Cs : List (Clause σ E)) (X : σ.rel → List E → Bool) : σ.rel → List E → Bool :=
  fun r es => if Cs.any fun c => c.all (fun l => X l.atom.1 l.atom.2 != l.sign) &&
      c.any (fun l => l.sign == pol r && l.atom == (r, es)) then pol r else X r es

/-- The least extent of the interval along `pol`. -/
abbrev start (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) : σ.rel → List E → Bool :=
  fun r es => if pol r then lo r es else up r es

/-- The extent `X` with the tuples of a list raised to the value `pol` gives their symbol. -/
def raised (pol : σ.rel → Bool) (X : σ.rel → List E → Bool) (A : List (σ.rel × List E)) : σ.rel → List E → Bool :=
  fun r es => if (r, es) ∈ A then pol r else X r es

/-- Whether the clause is violated, reading its literals up to the first that holds, and the number read. -/
def violated (X : σ.rel → List E → Bool) : Clause σ E → Bool × ℕ
  | [] => (true, 0)
  | l :: c => if X l.atom.1 l.atom.2 = l.sign then (false, 1) else
      let v := violated X c
      (v.1, v.2 + 1)

/-- The violated clauses of a list, and the number of literals read to find them. -/
def violations (X : σ.rel → List E → Bool) : List (Clause σ E) → List (Clause σ E) × ℕ
  | [] => ([], 0)
  | c :: Cs =>
      let v := violated X c
      let w := violations X Cs
      (if v.1 then c :: w.1 else w.1, v.2 + w.2)

/-- One round on the list of raised tuples and the count: the violated clauses are found once, and the tuples of
their rising literals are added. -/
def round (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) (Cs : List (Clause σ E))
    (s : List (σ.rel × List E) × ℕ) : List (σ.rel × List E) × ℕ :=
  let v := violations (raised pol (start lo up pol) s.1) Cs
  ((v.1.flatten.filter fun l => l.sign == pol l.atom.1).map (·.atom) ∪ s.1, s.2 + v.2)

/-- The raised tuples after as many rounds as there are clauses, and the number of literals read. -/
def run (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) (Cs : List (Clause σ E)) :
    List (σ.rel × List E) × ℕ :=
  (round lo up pol Cs)^[Cs.length] ([], 0)

/-- The extent after as many rounds as there are clauses, from the least extent of the interval along `pol`. -/
def propagate (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) (Cs : List (Clause σ E)) :
    σ.rel → List E → Bool :=
  raised pol (start lo up pol) (run lo up pol Cs).1

/-- Whether after propagation no clause is violated and every raised tuple stays in the interval, with the number
of literals read, those of the propagation included, and of raised tuples tested. -/
def guard (lo up : σ.rel → List E → Bool) (pol : σ.rel → Bool) (Cs : List (Clause σ E)) : Bool × ℕ :=
  let s := run lo up pol Cs
  let v := violations (raised pol (start lo up pol) s.1) Cs
  (v.1.isEmpty && s.1.all fun t => if pol t.1 then up t.1 t.2 else !lo t.1 t.2, s.2 + v.2 + s.1.length)

variable {pol : σ.rel → Bool} {Cs : List (Clause σ E)} {X : σ.rel → List E → Bool}

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem literal_holds_iff {l : Literal σ E} :
    l.Holds (fun r es => X r es = true) ↔ X l.atom.1 l.atom.2 = l.sign := by
  rcases l with ⟨_ | _, a⟩ <;> simp [Literal.Holds]

open Classical in
theorem raise_eq (r : σ.rel) (es : List E) : raise pol Cs X r es =
    if ∃ c ∈ Cs, ¬ c.Holds (fun r es => X r es = true) ∧ ⟨pol r, (r, es)⟩ ∈ c then pol r else X r es := by
  unfold raise
  congr 1
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, Holds,
    literal_holds_iff, not_exists, not_and, eq_iff_iff]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨⟨_, _⟩, hl, h1, h2⟩ => by cases h1; cases h2; exact hl, fun h => ⟨_, h, rfl, rfl⟩⟩

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem violated_iff {c : Clause σ E} : (violated X c).1 = true ↔ ¬ c.Holds (fun r es => X r es = true) := by
  induction c with
  | nil => simp [violated, Holds]
  | cons l c ih =>
    simp only [Holds, List.exists_mem_cons_iff, literal_holds_iff] at ih ⊢
    by_cases h : X l.atom.1 l.atom.2 = l.sign <;> simp [violated, h, ih]

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem mem_violations {c : Clause σ E} :
    c ∈ (violations X Cs).1 ↔ c ∈ Cs ∧ ¬ c.Holds (fun r es => X r es = true) := by
  induction Cs with
  | nil => simp [violations]
  | cons d Cs ih =>
    by_cases h : (violated X d).1 = true <;> have h' := h <;> rw [violated_iff] at h' <;>
      simp only [violations, h, if_true, Bool.false_eq_true, if_false, List.mem_cons, ih] <;> grind

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem violations_work_le : (violations X Cs).2 ≤ Cs.flatten.length := by
  have h (c : Clause σ E) : (violated X c).2 ≤ c.length := by
    induction c with
    | nil => simp [violated]
    | cons l c ih => simp only [violated]; split_ifs <;> simp [ih]
  induction Cs with
  | nil => simp [violations]
  | cons c Cs ih => simpa [violations] using Nat.add_le_add (h c) ih

theorem raised_round (lo up : σ.rel → List E → Bool) (s : List (σ.rel × List E) × ℕ) :
    raised pol (start lo up pol) (round lo up pol Cs s).1 = raise pol Cs (raised pol (start lo up pol) s.1) := by
  classical
  funext r es
  have h : (r, es) ∈ (round lo up pol Cs s).1 ↔ (∃ c ∈ Cs, ¬ c.Holds (fun r es =>
      raised pol (start lo up pol) s.1 r es = true) ∧ ⟨pol r, (r, es)⟩ ∈ c) ∨ (r, es) ∈ s.1 := by
    simp only [round, List.mem_union_iff, List.mem_map, List.mem_filter, List.mem_flatten, mem_violations,
      beq_iff_eq]
    refine or_congr_left ⟨?_, fun ⟨c, hc, hn, h⟩ => ⟨_, ⟨⟨c, ⟨hc, hn⟩, h⟩, rfl⟩, rfl⟩⟩
    rintro ⟨⟨_, _⟩, ⟨⟨c, ⟨hc, hn⟩, h⟩, hs⟩, rfl⟩
    obtain rfl : _ = pol r := hs
    exact ⟨c, hc, hn, h⟩
  rw [raise_eq, raised, ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)]
  by_cases h1 : (r, es) ∈ s.1 <;> simp [raised, h1]

theorem propagate_eq_iterate (lo up : σ.rel → List E → Bool) :
    propagate lo up pol Cs = (raise pol Cs)^[Cs.length] (start lo up pol) := by
  unfold propagate run
  generalize Cs.length = n
  induction n with
  | zero => funext r es; simp [raised]
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', raised_round, ih]

theorem run_length_le (lo up : σ.rel → List E → Bool) : (run lo up pol Cs).1.length ≤ Cs.flatten.length := by
  have h n : ((round lo up pol Cs)^[n] ([], 0)).1.Nodup ∧
      ((round lo up pol Cs)^[n] ([], 0)).1 ⊆ Cs.flatten.map (·.atom) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.union _, fun t ht => (List.mem_union_iff.1 ht).elim (fun ht => ?_) (ih.2 ·)⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
      obtain ⟨c, hc, hl⟩ := List.mem_flatten.1 (List.mem_filter.1 hl).1
      exact List.mem_map_of_mem (List.mem_flatten.2 ⟨c, (mem_violations.1 hc).1, hl⟩)
  exact ((h _).1.subperm (h _).2).length_le.trans_eq (List.length_map _)

theorem run_work_le (lo up : σ.rel → List E → Bool) :
    (run lo up pol Cs).2 ≤ Cs.length * Cs.flatten.length := by
  unfold run
  generalize Cs.length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact Nat.add_le_add ih violations_work_le

theorem guard_work_le (lo up : σ.rel → List E → Bool) :
    (guard lo up pol Cs).2 ≤ (Cs.length + 2) * Cs.flatten.length := by
  have h1 := run_work_le (pol := pol) (Cs := Cs) lo up
  have h2 := run_length_le (pol := pol) (Cs := Cs) lo up
  have h3 := violations_work_le (Cs := Cs) (X := raised pol (start lo up pol) (run lo up pol Cs).1)
  simp only [guard, Nat.add_mul]
  omega

theorem rises_holds_raise {l : Literal σ E} (hl : l.Rises pol)
    (h : l.Holds (fun r es => X r es = true) ∨
      ∃ c ∈ Cs, ¬ c.Holds (fun r es => X r es = true) ∧ l ∈ c) :
    l.Holds (fun r es => raise pol Cs X r es = true) := by
  rcases l with ⟨s, r, es⟩
  obtain rfl : s = pol r := hl
  rw [literal_holds_iff] at h ⊢
  rw [raise_eq]
  split_ifs with h'
  · rfl
  · exact h.resolve_right h'

variable {base : Interp σ E} {lo up : σ.rel → List E → Bool}

/-- The interpretation over `base` with a decidable extent. -/
abbrev ofBool (base : Interp σ E) (X : σ.rel → List E → Bool) : Interp σ E :=
  { base with holds := fun r es => X r es = true }

omit [DecidableEq σ.rel] [DecidableEq E] in
theorem falls_holds {J : Interp σ E} (h : PolLE pol (ofBool base X) J) {l : Literal σ E} (hl : ¬ l.Rises pol)
    (hJ : l.Holds J.holds) : l.Holds (fun r es => X r es = true) := by
  rcases l with ⟨s, r, es⟩
  cases s <;> cases hp : pol r <;> simp only [Literal.Rises, Literal.Holds, hp, not_true_eq_false] at hl hJ ⊢
  · exact fun h1 => hJ (h.up r hp es h1)
  · exact h.down r hp es hJ

theorem raise_le {J : Interp σ E} (hJ : ∀ c ∈ Cs, c.Holds J.holds) (hH : ∀ c ∈ Cs, c.Horn pol)
    (h : PolLE pol (ofBool base X) J) : PolLE pol (ofBool base (raise pol Cs X)) J := by
  have key (r es) (hr : raise pol Cs X r es ≠ X r es) :
      raise pol Cs X r es = pol r ∧ (⟨pol r, (r, es)⟩ : Literal σ E).Holds J.holds := by
    rw [raise_eq] at hr ⊢
    split_ifs at hr ⊢ with h'
    · obtain ⟨c, hc, hno, hl⟩ := h'
      obtain ⟨l, hlc, hlJ⟩ := hJ c hc
      have hrl : l.Rises pol := by_contra fun hrl => hno ⟨l, hlc, falls_holds h hrl hlJ⟩
      exact ⟨rfl, hH c hc l hlc _ hl hrl rfl ▸ hlJ⟩
    · exact (hr rfl).elim
  refine ⟨h.dom, h.const, fun r hr es h1 => ?_, fun r hr es h1 => ?_⟩ <;>
    by_cases he : raise pol Cs X r es = X r es
  · exact h.up r hr es (he.symm.trans h1)
  · simpa [Literal.Holds, hr] using (key r es he).2
  · exact he.trans (h.down r hr es h1)
  · exact absurd h1 (by simpa [Literal.Holds, hr] using (key r es he).2)

variable (hH : ∀ c ∈ Cs, c.Horn pol)
include hH

theorem iterate_raise_le {J : Interp σ E}
    (hJ : J ∈ family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}) (n : ℕ) :
    PolLE pol (ofBool base ((raise pol Cs)^[n] (start lo up pol))) J := by
  induction n with
  | zero => exact ⟨hJ.1.1.symm, hJ.1.2.1.symm, fun r hr es h => hJ.1.2.2.1 r es (by simpa [hr] using h),
      fun r hr es h => by simpa [hr] using hJ.1.2.2.2 r es h⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact raise_le hJ.2 hH ih

theorem nonempty_iff_propagate_mem :
    (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}).Nonempty ↔
      ofBool base (propagate lo up pol Cs) ∈
        family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs} := by
  classical
  refine ⟨fun ⟨J, hJ⟩ => ?_, fun h => ⟨_, h⟩⟩
  have hle := iterate_raise_le hH hJ
  rw [propagate_eq_iterate]
  set Y := fun n => (raise pol Cs)^[n] (start lo up pol) with hY
  have hs n : Y (n + 1) = raise pol Cs (Y n) := Function.iterate_succ_apply' _ _ _
  -- the clauses that have fired: one of their rising literals holds
  let W n := Cs.toFinset.filter fun c => ∃ l ∈ c, l.Rises pol ∧ l.Holds fun r es => Y n r es = true
  have hcount n : (∀ c ∈ Cs, c.Holds fun r es => Y n r es = true) ∨ n ≤ (W n).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases hall : ∀ c ∈ Cs, c.Holds fun r es => Y n r es = true
      · have : Y (n + 1) = Y n := by
          rw [hs]; funext r es; rw [raise_eq, if_neg]; exact fun ⟨c, hc, hno, _⟩ => hno (hall c hc)
        exact .inl (this ▸ hall)
      · refine .inr ((ih.resolve_left hall).trans_lt (Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩))
        · obtain ⟨hc, l, hl, hr, h⟩ := Finset.mem_filter.1 hc
          exact Finset.mem_filter.2 ⟨hc, l, hl, hr, hs n ▸ rises_holds_raise hr (.inl h)⟩
        · push Not at hall
          obtain ⟨c, hc, hno⟩ := hall
          obtain ⟨l, hl, hlJ⟩ := hJ.2 c hc
          have hr : l.Rises pol := by_contra fun hr => hno ⟨l, hl, falls_holds (hle n) hr hlJ⟩
          obtain ⟨-, l', hl', -, h⟩ := Finset.mem_filter.1 (hsub (Finset.mem_filter.2
            ⟨List.mem_toFinset.2 hc, l, hl, hr, hs n ▸ rises_holds_raise hr (.inr ⟨c, hc, hno, hl⟩)⟩))
          exact hno ⟨l', hl', h⟩
  have hin n r es : (pol r = true → lo r es = true → Y n r es = true) ∧
      (pol r = false → Y n r es = true → up r es = true) := by
    induction n with
    | zero => constructor <;> intro h <;> simp [hY, h]
    | succ n ih => rw [hs, raise_eq]; split_ifs <;> simp_all
  refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, fun c hc => ?_⟩
  · cases hr : pol r
    · exact (hle _).down r hr es (hJ.1.2.2.1 r es h)
    · exact (hin _ r es).1 hr h
  · cases hr : pol r
    · exact (hin _ r es).2 hr h
    · exact hJ.1.2.2.2 r es ((hle _).up r hr es h)
  · refine (hcount Cs.length).elim (· c hc) fun h => ?_
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ((List.toFinset_card_le Cs).trans h)
    obtain ⟨-, l, hl, -, h⟩ := Finset.mem_filter.1 (this ▸ List.mem_toFinset.2 hc)
    exact ⟨l, hl, h⟩

theorem nonempty_iff_guard :
    (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}).Nonempty ↔
      (∀ r es, lo r es = true → up r es = true) ∧ (guard lo up pol Cs).1 = true := by
  have hg : (guard lo up pol Cs).1 = true ↔ (∀ c ∈ Cs, c.Holds fun r es => propagate lo up pol Cs r es = true) ∧
      ∀ t ∈ (run lo up pol Cs).1, (if pol t.1 then up t.1 t.2 else !lo t.1 t.2) = true := by
    simp only [guard, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.eq_nil_iff_forall_not_mem,
      mem_violations, not_and, not_not, propagate]
  rw [nonempty_iff_propagate_mem hH, hg]
  constructor
  · rintro ⟨⟨-, -, hlo, hup⟩, hC⟩
    refine ⟨fun r es h => hup r es (hlo r es h), hC, fun t ht => ?_⟩
    have h1 := hlo t.1 t.2
    have h2 := hup t.1 t.2
    cases hp : pol t.1 <;> simp_all [propagate, raised]
  · rintro ⟨hlu, hC, hA⟩
    refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, hC⟩ <;> have h1 := hA (r, es) <;>
      have h2 := hlu r es <;> by_cases hm : (r, es) ∈ (run lo up pol Cs).1 <;> cases hp : pol r <;>
      simp_all [propagate, raised]

theorem propagate_eq_meet
    (hne : (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}).Nonempty) :
    ofBool base (propagate lo up pol Cs) =
      meet base pol (family base (fun r es => lo r es = true) (fun r es => up r es = true) {c | c ∈ Cs}) := by
  have h1 := meet_le (pol := pol) ((nonempty_iff_propagate_mem hH).1 hne)
  have h2 := iterate_raise_le hH (meet_mem hH hne) Cs.length
  rw [← propagate_eq_iterate] at h2
  refine congrArg (Interp.mk _ _) (funext₂ fun r es => propext ?_)
  cases hr : pol r
  · simpa only [meet, hr] using Iff.intro (h1.down r hr es) (h2.down r hr es)
  · simpa only [meet, hr] using Iff.intro (h2.up r hr es) (h1.up r hr es)

end Cascade.Language.Clause
