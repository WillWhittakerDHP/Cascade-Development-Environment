import BookIII.Records.OrderRecord
import BookIII.History.Cuts

/-!
# BookIII.Records.Constraint — a record as a set of constraints on histories

The first return's recorder (`BookIII.Records.Recorder`) reads a record as a list of entries with a POINT valid
time, an operation and a record time.  Here an entry is a **clause**. Its meaning is a predicate on a history together with an
assignment of the record's occurrence names to occurrences of that history.

**What was asserted** (`Clause`, eight constructors, each with a consumer below or in `Stamped`/`Regressions`):
* `occ n E` — the occurrence the record calls `n` is one of the history's occurrences, and its (valid time,
  operation) lies in `E`.  An exact dated entry is `E = {(t, o)}`; an onset bound is
  `E = {e | e.2 = o ∧ t₀ < e.1 ∧ e.1 ≤ t₁}`; an undated mention is `E = {e | e.2 = o}`.
* `precedes n m` — `n` comes before `m` in the history's own order of occurrences.  This is ORDER OF
  OCCURRENCE, so it can order two occurrences with one valid time (tie order).
* `distinct n m` — `n` and `m` are different occurrences (occurrence multiplicity).
* `covers S L` — every occurrence with valid time in `S` is one of those named in `L` (completeness, with its
  coverage window).
* `reading P t` — at time `t` a present satisfying `P` is visited (a point reading).
* `sometime P S` — at some time of `S` such a present is visited (an existential window reading).
* `throughout P S` — every present visited at a time of `S` satisfies `P` (a universal window reading).
* `timeIn P s e d` — the time spent in `P` over the window `[s, e]` is `d` (an aggregate; the time average is
  `d / (e - s)`).  Conventions for averages of a quantity are in `BookIII.Records.Aggregate`.

**Whose occurrence supplies the witness.**  `Sat R h` asks for ONE assignment `w : N → ℕ` of names to positions
of `h`'s timed log, used by every clause.  Two clauses about one name share its witness
(`sameName_forces_common`); clauses about different names may use different occurrences or the same one
(`sat_append_of_disjoint`, `duplicate_testimony`, `distinct_needs_two`).

**Laws and evidence.**  A law is the family `Γ` (which histories the model allows).  Evidence is `Sat R`.
`Admits Γ R = restrict Γ (Sat R)`, and the question asked of it is any function on histories: it is not part
of `R` or of `Γ` (`field_admits_antitone`).

General results:
* `sat_mono`, `admits_antitone`, `field_admits_antitone` — more clauses, fewer histories, a smaller answer field
  (omitted evidence leaves the larger field).
* `conflict_empties` — a universal window reading and a contrary point reading inside the window admit no
  history; the answer field of every question is then empty (`field_of_conflict`).
* `reading_imp_sometime` — a point reading inside a window entails the existential window reading.  The two
  converses fail: `BookIII.Records.Regressions`.
* `throughout_vacuous_off_span`, `sometime_false_off_span` — COVERAGE: outside the span of the history a
  universal reading is vacuously true and an existential one is false.  A window reading says something only
  on the part of its window the history covers.
* `sat_append_of_disjoint` — reports with disjoint names are satisfied separately.
* `sat_extend` and `sat_restrict` — ADMISSION AND LOCALITY: a report all of whose clauses speak about times
  strictly before `τ` is satisfied by a history over `[a, τ]` exactly when it is satisfied by any continuation
  of it.  What an account asserted about the past is not disturbed by how the history continues; a clause
  whose window reaches `τ` or beyond has no such guarantee (`Switch.covers_not_local` in `Regressions`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Record

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family Cascade.History

/-- **What an entry asserts.**  `N` are the record's own names for occurrences, `O` the operations and `V` the
presents of the model it is read in. -/
inductive Clause (N O V : Type) where
  /-- The occurrence named `n` has its (valid time, operation) in `E`. -/
  | occ (n : N) (E : Set (ℝ × O))
  /-- `n` comes before `m` in the history's own order of occurrences. -/
  | precedes (n m : N)
  /-- `n` and `m` are different occurrences. -/
  | distinct (n m : N)
  /-- Every occurrence with valid time in `S` is named in `L`. -/
  | covers (S : Set ℝ) (L : List N)
  /-- A present satisfying `P` is visited at `t`. -/
  | reading (P : V → Prop) (t : ℝ)
  /-- A present satisfying `P` is visited at some time of `S`. -/
  | sometime (P : V → Prop) (S : Set ℝ)
  /-- Every present visited at a time of `S` satisfies `P`. -/
  | throughout (P : V → Prop) (S : Set ℝ)
  /-- The time in `P` over `[s, e]` is `d`. -/
  | timeIn (P : V → Prop) (s e d : ℝ)

/-- A report: clauses, in the order written. -/
abbrev Report (N O V : Type) := List (Clause N O V)

section Semantics
variable {N O V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ}

/-- **The meaning of a clause** on a history, under an assignment of names to positions of its timed log. -/
def Clause.Holds (h : HistCase D Ev a c) (w : N → ℕ) : Clause N O V → Prop
  | .occ n E => ∃ e, h.ops[w n]? = some e ∧ e ∈ E
  | .precedes n m => w n < w m ∧ w m < h.ops.length
  | .distinct n m => w n ≠ w m
  | .covers S L => ∀ i e, h.ops[i]? = some e → e.1 ∈ S → ∃ n ∈ L, w n = i
  | .reading P t => ∃ v, h.hist.Visits t v ∧ P v
  | .sometime P S => ∃ t ∈ S, ∃ v, h.hist.Visits t v ∧ P v
  | .throughout P S => ∀ t ∈ S, ∀ v, h.hist.Visits t v → P v
  | .timeIn P s e d => h.hist.TimeIn P s e d

/-- **A history satisfies a report** when one assignment of the report's names to its occurrences makes every
clause hold. -/
def Sat (R : Report N O V) (h : HistCase D Ev a c) : Prop := ∃ w : N → ℕ, ∀ cl ∈ R, cl.Holds h w

/-- **The histories of a lawful family that a report admits.**  The law is `Γ`; the evidence is `R`. -/
def Admits (Γ : Set (HistCase D Ev a c)) (R : Report N O V) : Set (HistCase D Ev a c) := restrict Γ (Sat R)

theorem sat_nil (h : HistCase D Ev a c) : Sat ([] : Report N O V) h :=
  ⟨fun _ => 0, fun _ hcl => absurd hcl List.not_mem_nil⟩

/-- **More clauses, fewer histories.** -/
theorem sat_mono {R R' : Report N O V} (hsub : ∀ cl ∈ R, cl ∈ R') {h : HistCase D Ev a c} (hs : Sat R' h) :
    Sat R h := by
  obtain ⟨w, hw⟩ := hs
  exact ⟨w, fun cl hcl => hw cl (hsub cl hcl)⟩

theorem admits_antitone (Γ : Set (HistCase D Ev a c)) {R R' : Report N O V} (hsub : ∀ cl ∈ R, cl ∈ R') :
    Admits Γ R' ⊆ Admits Γ R := fun _ hh => ⟨hh.1, sat_mono hsub hh.2⟩

/-- **Omitted evidence leaves the larger answer field**, for every question: the question is not part of the
report or of the family. -/
theorem field_admits_antitone {A : Type} (Γ : Set (HistCase D Ev a c)) {R R' : Report N O V}
    (hsub : ∀ cl ∈ R, cl ∈ R') (q : HistCase D Ev a c → A) : Field (Admits Γ R') q ⊆ Field (Admits Γ R) q := by
  rintro x ⟨h, hh, rfl⟩
  exact ⟨h, admits_antitone Γ hsub hh, rfl⟩

/-- The empty report admits the whole lawful family. -/
theorem admits_nil (Γ : Set (HistCase D Ev a c)) : Admits Γ ([] : Report N O V) = Γ := by
  ext h
  exact ⟨fun hh => hh.1, fun hh => ⟨hh, sat_nil h⟩⟩

/-- **A point reading inside a window entails the existential window reading.** -/
theorem reading_imp_sometime {h : HistCase D Ev a c} {w : N → ℕ} {P : V → Prop} {t : ℝ} {S : Set ℝ}
    (ht : t ∈ S) (hr : (Clause.reading P t : Clause N O V).Holds h w) :
    (Clause.sometime P S : Clause N O V).Holds h w := by
  obtain ⟨v, hv, hP⟩ := hr
  exact ⟨t, ht, v, hv, hP⟩

/-- **An incompatible report admits nothing.**  "`P` throughout `S`" together with "not `P` at `t`", `t ∈ S`. -/
theorem conflict_empties {P : V → Prop} {S : Set ℝ} {t : ℝ} (ht : t ∈ S) {R : Report N O V}
    (h1 : Clause.throughout P S ∈ R) (h2 : Clause.reading (fun v => ¬ P v) t ∈ R) (h : HistCase D Ev a c) :
    ¬ Sat R h := by
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, hn⟩ := hw _ h2
  exact hn (hw _ h1 t ht v hv)

/-- On an incompatible report the answer field of every question is empty: no answer is offered. -/
theorem field_of_conflict {A : Type} {P : V → Prop} {S : Set ℝ} {t : ℝ} (ht : t ∈ S) {R : Report N O V}
    (h1 : Clause.throughout P S ∈ R) (h2 : Clause.reading (fun v => ¬ P v) t ∈ R)
    (Γ : Set (HistCase D Ev a c)) (q : HistCase D Ev a c → A) : Field (Admits Γ R) q = ∅ := by
  ext x
  constructor
  · rintro ⟨h, hh, -⟩
    exact absurd hh.2 (conflict_empties ht h1 h2 h)
  · intro hx
    exact absurd hx (Set.notMem_empty x)

/-- **Coverage, universal side.**  A universal window reading over a window that misses the span of the history
holds vacuously. -/
theorem throughout_vacuous_off_span {h : HistCase D Ev a c} {w : N → ℕ} {P : V → Prop} {S : Set ℝ}
    (hS : ∀ t ∈ S, t < a ∨ c < t) : (Clause.throughout P S : Clause N O V).Holds h w := by
  intro t ht v hv
  have hb := Hist.visits_time h.hist hv
  rcases hS t ht with h1 | h1
  · exact absurd hb.1 (not_le.2 h1)
  · exact absurd hb.2 (not_le.2 h1)

/-- **Coverage, existential side.**  An existential window reading over such a window is false. -/
theorem sometime_false_off_span {h : HistCase D Ev a c} {w : N → ℕ} {P : V → Prop} {S : Set ℝ}
    (hS : ∀ t ∈ S, t < a ∨ c < t) : ¬ (Clause.sometime P S : Clause N O V).Holds h w := by
  rintro ⟨t, ht, v, hv, -⟩
  have hb := Hist.visits_time h.hist hv
  rcases hS t ht with h1 | h1
  · exact absurd hb.1 (not_le.2 h1)
  · exact absurd hb.2 (not_le.2 h1)

/-! ## Names -/

/-- The names a clause speaks about. -/
def Clause.names : Clause N O V → List N
  | .occ n _ => [n]
  | .precedes n m => [n, m]
  | .distinct n m => [n, m]
  | .covers _ L => L
  | _ => []

/-- A clause reads the assignment only at its own names. -/
theorem Clause.holds_congr {h : HistCase D Ev a c} {w w' : N → ℕ} :
    ∀ (cl : Clause N O V), (∀ n ∈ cl.names, w n = w' n) → (cl.Holds h w ↔ cl.Holds h w')
  | .occ n E, hn => by
    have e : w n = w' n := hn n (by simp [Clause.names])
    simp only [Clause.Holds, e]
  | .precedes n m, hn => by
    have e1 : w n = w' n := hn n (by simp [Clause.names])
    have e2 : w m = w' m := hn m (by simp [Clause.names])
    simp only [Clause.Holds, e1, e2]
  | .distinct n m, hn => by
    have e1 : w n = w' n := hn n (by simp [Clause.names])
    have e2 : w m = w' m := hn m (by simp [Clause.names])
    simp only [Clause.Holds, e1, e2]
  | .covers S L, hn => by
    simp only [Clause.Holds]
    constructor
    · intro hc i e hi hS
      obtain ⟨n, hnL, hwn⟩ := hc i e hi hS
      exact ⟨n, hnL, (hn n hnL).symm.trans hwn⟩
    · intro hc i e hi hS
      obtain ⟨n, hnL, hwn⟩ := hc i e hi hS
      exact ⟨n, hnL, (hn n hnL).trans hwn⟩
  | .reading _ _, _ => Iff.rfl
  | .sometime _ _, _ => Iff.rfl
  | .throughout _ _, _ => Iff.rfl
  | .timeIn _ _ _ _, _ => Iff.rfl

open Classical in
/-- **Separate assertions take separate witnesses.**  Two reports that share no name are satisfied together
exactly when each is satisfied: nothing forces their occurrences to be the same, or to be different. -/
theorem sat_append_of_disjoint {R₁ R₂ : Report N O V}
    (hdis : ∀ cl₁ ∈ R₁, ∀ cl₂ ∈ R₂, ∀ n ∈ cl₁.names, n ∉ cl₂.names) (h : HistCase D Ev a c) :
    Sat (R₁ ++ R₂) h ↔ Sat R₁ h ∧ Sat R₂ h := by
  constructor
  · intro hs
    exact ⟨sat_mono (fun cl hcl => List.mem_append_left _ hcl) hs,
      sat_mono (fun cl hcl => List.mem_append_right _ hcl) hs⟩
  · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
    refine ⟨fun n => if ∃ cl ∈ R₁, n ∈ cl.names then w₁ n else w₂ n, fun cl hcl => ?_⟩
    rcases List.mem_append.1 hcl with hcl | hcl
    · refine (Clause.holds_congr cl fun n hn => ?_).2 (h₁ cl hcl)
      have : ∃ cl ∈ R₁, n ∈ cl.names := ⟨cl, hcl, hn⟩
      simp only [this, ite_true]
    · refine (Clause.holds_congr cl fun n hn => ?_).2 (h₂ cl hcl)
      have : ¬ ∃ cl' ∈ R₁, n ∈ cl'.names := by
        rintro ⟨cl', hcl', hn'⟩
        exact hdis cl' hcl' cl hcl n hn' hn
      simp only [this, ite_false]

/-- **Two clauses about one name share its witness**: the named occurrence has to satisfy both. -/
theorem sameName_forces_common {h : HistCase D Ev a c} {w : N → ℕ} {n : N} {E E' : Set (ℝ × O)}
    (h1 : (Clause.occ n E : Clause N O V).Holds h w) (h2 : (Clause.occ n E' : Clause N O V).Holds h w) :
    ∃ e, e ∈ h.ops ∧ e ∈ E ∧ e ∈ E' := by
  obtain ⟨e, he, hE⟩ := h1
  obtain ⟨e', he', hE'⟩ := h2
  have : e = e' := Option.some.inj (he.symm.trans he')
  subst this
  exact ⟨e, List.mem_of_getElem? he, hE, hE'⟩

/-- **Duplicate testimony.**  Two mentions under different names, with nothing said about their being
different, are satisfied by ONE occurrence. -/
theorem duplicate_testimony {h : HistCase D Ev a c} {e : ℝ × O} (he : e ∈ h.ops) (n m : N) :
    Sat ([Clause.occ n {e}, Clause.occ m {e}] : Report N O V) h := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
  refine ⟨fun _ => i, fun cl hcl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl <;> exact ⟨e, hi, rfl⟩

/-- **Occurrence multiplicity.**  The same two mentions declared `distinct` need two positions of the log
carrying that entry. -/
theorem distinct_needs_two {h : HistCase D Ev a c} {e : ℝ × O} {n m : N}
    (hs : Sat ([Clause.occ n {e}, Clause.occ m {e}, Clause.distinct n m] : Report N O V) h) :
    ∃ i j : ℕ, i ≠ j ∧ h.ops[i]? = some e ∧ h.ops[j]? = some e := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨e1, h1, rfl⟩ := hw (Clause.occ n {e}) (by simp)
  obtain ⟨e2, h2, he2⟩ := hw (Clause.occ m {e1}) (by simp)
  have hd : w n ≠ w m := hw (Clause.distinct n m) (by simp)
  have he2' : e2 = e1 := he2
  subst he2'
  exact ⟨w n, w m, hd, h1, h2⟩

end Semantics

/-! ## Admission and locality -/

section Locality
variable {N O V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

/-- **A clause speaks only about times strictly before `τ`** (within the report `R`, which is needed to anchor
a precedence: `precedes n m` is before `τ` when `R` dates `m` before `τ`). -/
def Clause.Before (R : Report N O V) (τ : ℝ) : Clause N O V → Prop
  | .occ _ E => ∀ e ∈ E, e.1 < τ
  | .precedes _ m => ∃ E, Clause.occ m E ∈ R ∧ ∀ e ∈ E, e.1 < τ
  | .distinct _ _ => True
  | .covers S _ => ∀ t ∈ S, t < τ
  | .reading _ t => t < τ
  | .sometime _ S => ∀ t ∈ S, t < τ
  | .throughout _ S => ∀ t ∈ S, t < τ
  | .timeIn _ _ _ _ => False

/-- Stamps of a history over `[τ, c]` are not before `τ`. -/
theorem not_before_of_mem_ops {τ c : ℝ} {y z : V} (r : Hist D Ev τ c y z) {e : ℝ × O} (he : e ∈ r.ops) :
    ¬ e.1 < τ := not_lt.2 (ops_bounds r he).1

/-- A position of the joined log whose stamp is before `τ` is a position of the prefix. -/
theorem getElem?_append_before {a τ c : ℝ} {x y z : V} (p : Hist D Ev a τ x y) (r : Hist D Ev τ c y z)
    {i : ℕ} {e : ℝ × O} (hi : (p.append r).ops[i]? = some e) (he : e.1 < τ) : p.ops[i]? = some e := by
  rw [append_ops] at hi
  by_cases hlt : i < p.ops.length
  · rwa [List.getElem?_append_left hlt] at hi
  · rw [List.getElem?_append_right (not_lt.1 hlt)] at hi
    exact absurd he (not_before_of_mem_ops r (List.mem_of_getElem? hi))

/-- A position of the prefix is the same position of the joined log. -/
theorem getElem?_append_of_prefix {a τ c : ℝ} {x y z : V} (p : Hist D Ev a τ x y) (r : Hist D Ev τ c y z)
    {i : ℕ} {e : ℝ × O} (hi : p.ops[i]? = some e) : (p.append r).ops[i]? = some e := by
  rw [append_ops, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
  exact hi

/-- **Extension.**  A report whose clauses all speak about times before `τ` and that a history over `[a, τ]`
satisfies is satisfied by every continuation of that history. -/
theorem sat_extend {a τ c : ℝ} {x y z : V} {R : Report N O V} (hR : ∀ cl ∈ R, cl.Before R τ)
    (p : Hist D Ev a τ x y) (r : Hist D Ev τ c y z) (hs : Sat R (⟨x, y, p⟩ : HistCase D Ev a τ)) :
    Sat R (⟨x, z, p.append r⟩ : HistCase D Ev a c) := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨w, fun cl hcl => ?_⟩
  have hb := hR cl hcl
  have hh := hw cl hcl
  cases cl with
  | occ n E =>
    obtain ⟨e, he, hE⟩ := hh
    exact ⟨e, getElem?_append_of_prefix p r he, hE⟩
  | precedes n m =>
    refine ⟨hh.1, ?_⟩
    show w m < (p.append r).ops.length
    rw [append_ops, List.length_append]
    exact Nat.lt_add_right _ hh.2
  | distinct n m => exact hh
  | covers S L =>
    intro i e hi hS
    exact hh i e (getElem?_append_before p r hi (hb e.1 hS)) hS
  | reading P t =>
    obtain ⟨v, hv, hP⟩ := hh
    exact ⟨v, (Hist.visits_append_iff p r t v).2 (Or.inl hv), hP⟩
  | sometime P S =>
    obtain ⟨t, ht, v, hv, hP⟩ := hh
    exact ⟨t, ht, v, (Hist.visits_append_iff p r t v).2 (Or.inl hv), hP⟩
  | throughout P S =>
    intro t ht v hv
    rcases (Hist.visits_append_iff p r t v).1 hv with hv | hv
    · exact hh t ht v hv
    · exact absurd (hb t ht) (not_lt.2 (Hist.visits_time r hv).1)
  | timeIn P s e d => exact absurd hb id

/-- **Restriction.**  Conversely, if a continuation satisfies such a report, the history up to `τ` already
did: the witnesses are occurrences of the prefix. -/
theorem sat_restrict {a τ c : ℝ} {x y z : V} {R : Report N O V} (hR : ∀ cl ∈ R, cl.Before R τ)
    (p : Hist D Ev a τ x y) (r : Hist D Ev τ c y z) (hs : Sat R (⟨x, z, p.append r⟩ : HistCase D Ev a c)) :
    Sat R (⟨x, y, p⟩ : HistCase D Ev a τ) := by
  obtain ⟨w, hw⟩ := hs
  refine ⟨w, fun cl hcl => ?_⟩
  have hb := hR cl hcl
  have hh := hw cl hcl
  cases cl with
  | occ n E =>
    obtain ⟨e, he, hE⟩ := hh
    exact ⟨e, getElem?_append_before p r he (hb e hE), hE⟩
  | precedes n m =>
    obtain ⟨E, hmem, hE⟩ := hb
    obtain ⟨e, he, heE⟩ := hw _ hmem
    have hp : p.ops[w m]? = some e := getElem?_append_before p r he (hE e heE)
    exact ⟨hh.1, (List.getElem?_eq_some_iff.1 hp).1⟩
  | distinct n m => exact hh
  | covers S L =>
    intro i e hi hS
    exact hh i e (getElem?_append_of_prefix p r hi) hS
  | reading P t =>
    obtain ⟨v, hv, hP⟩ := hh
    rcases (Hist.visits_append_iff p r t v).1 hv with hv | hv
    · exact ⟨v, hv, hP⟩
    · exact absurd hb (not_lt.2 (Hist.visits_time r hv).1)
  | sometime P S =>
    obtain ⟨t, ht, v, hv, hP⟩ := hh
    rcases (Hist.visits_append_iff p r t v).1 hv with hv | hv
    · exact ⟨t, ht, v, hv, hP⟩
    · exact absurd (hb t ht) (not_lt.2 (Hist.visits_time r hv).1)
  | throughout P S =>
    intro t ht v hv
    exact hh t ht v ((Hist.visits_append_iff p r t v).2 (Or.inl hv))
  | timeIn P s e d => exact absurd hb id

/-- **Locality of a past-directed report**: whether it is satisfied does not depend on the continuation. -/
theorem sat_local {a τ c : ℝ} {x y z z' : V} {R : Report N O V} (hR : ∀ cl ∈ R, cl.Before R τ)
    (p : Hist D Ev a τ x y) (r : Hist D Ev τ c y z) (r' : Hist D Ev τ c y z') :
    Sat R (⟨x, z, p.append r⟩ : HistCase D Ev a c) ↔ Sat R (⟨x, z', p.append r'⟩ : HistCase D Ev a c) :=
  ⟨fun hs => sat_extend hR p r' (sat_restrict hR p r hs), fun hs => sat_extend hR p r (sat_restrict hR p r' hs)⟩

end Locality

/-! ## Admission time -/

section Admission
variable {N O V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ}

/-- **A dated clause**: what is asserted, and when the account admitted it.  The valid times a clause speaks
about are inside the clause; the admission time is beside it.  The two are independent coordinates. -/
structure Dated (N O V : Type) where
  clause : Clause N O V
  admitted : ℝ

/-- A dated report. -/
abbrev DatedReport (N O V : Type) := List (Dated N O V)

open Classical in
/-- What the account holds as of admission time `τ`. -/
noncomputable def heldBy (τ : ℝ) (R : DatedReport N O V) : Report N O V :=
  (R.filter fun e => decide (e.admitted ≤ τ)).map Dated.clause

theorem mem_heldBy {τ : ℝ} {R : DatedReport N O V} {cl : Clause N O V} :
    cl ∈ heldBy τ R ↔ ∃ e ∈ R, e.admitted ≤ τ ∧ e.clause = cl := by
  simp only [heldBy, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨he, ht⟩, rfl⟩
    exact ⟨e, he, ht, rfl⟩
  · rintro ⟨e, he, ht, rfl⟩
    exact ⟨e, ⟨he, ht⟩, rfl⟩

/-- **What is held grows with admission time** (append-only). -/
theorem heldBy_mono {τ τ' : ℝ} (hτ : τ ≤ τ') (R : DatedReport N O V) : ∀ cl ∈ heldBy τ R, cl ∈ heldBy τ' R := by
  intro cl hcl
  obtain ⟨e, he, ht, rfl⟩ := mem_heldBy.1 hcl
  exact mem_heldBy.2 ⟨e, he, le_trans ht hτ, rfl⟩

/-- **So the admitted family shrinks, and every answer field with it**, as admission time advances. -/
theorem field_heldBy_antitone {A : Type} {τ τ' : ℝ} (hτ : τ ≤ τ') (R : DatedReport N O V)
    (Γ : Set (HistCase D Ev a c)) (q : HistCase D Ev a c → A) :
    Field (Admits Γ (heldBy τ' R)) q ⊆ Field (Admits Γ (heldBy τ R)) q :=
  field_admits_antitone Γ (heldBy_mono hτ R) q

/-- **Admission is local in admission time**: two dated reports with the same entries admitted by `τ` hold the
same clauses at `τ`, whatever was admitted later. -/
theorem heldBy_local {τ : ℝ} {R R' : DatedReport N O V}
    (h : ∀ e, e.admitted ≤ τ → (e ∈ R ↔ e ∈ R')) : ∀ cl, cl ∈ heldBy τ R ↔ cl ∈ heldBy τ R' := by
  intro cl
  rw [mem_heldBy, mem_heldBy]
  constructor
  · rintro ⟨e, he, ht, hc⟩
    exact ⟨e, (h e ht).1 he, ht, hc⟩
  · rintro ⟨e, he, ht, hc⟩
    exact ⟨e, (h e ht).2 he, ht, hc⟩

end Admission

end Cascade.Record
