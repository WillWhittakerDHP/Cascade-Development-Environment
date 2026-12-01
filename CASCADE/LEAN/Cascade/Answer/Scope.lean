import Cascade.Answer.Setting

/-!
# Cascade.Answer.Scope — what a reply rests on: warranted supply, added supply, and what was not analysed

A correct answer over a declared family can rest on premises that a reader of the record does not
accept: a modelling convention, a hypothesis added to make the question answerable.  The reply of a
setting does not say so; this module returns, beside the unchanged reply, a **scope report** that does.

**Statuses are supplied.**  Each premise of a question is tagged with a `Status` — `recorded`,
`justified` (independently of the record), `convention`, `hypothetical`, or `unknown` (no tag
supplied).  A tag is information given to Cascade, not a fact Cascade establishes: `recorded` does not
make the record true, and no tag makes the model exhaustive.  Recorded and justified premises are
**warranted**; conventions and hypotheses are **added**.

**Catalogues.**  A setting is analysed through a `Catalogue`: every question has premises numbered
`0 … size q - 1`, and `keep q K` is the same question with only the premises whose number satisfies
`K`.  Two laws are required: keeping every premise gives the question back (`keep_all`), and `keep`
reads `K` only below `size q` (`keep_congr`).

**The report** (`askScoped`).  The reply is exactly the setting's reply (`askScoped_reply`).  When it is
an answer `a`, the scope is one of:

* `onlyWarranted` — every premise is warranted; the answer uses no added supply
  (`scope_onlyWarranted`);
* `warranted` — the question with only its warranted premises receives the same answer `a`
  (`scope_warranted`): the added and unclassified premises are not needed for it;
* `restsOnAdded b` — with every added premise removed (unclassified ones kept) the question receives
  `b ≠ a` (`scope_restsOnAdded`); where answers are unique, `a` is then *not* the answer under the
  premises that were not added (`scope_restsOnAdded_not`);
* `dependsOnUnclassified b` — the warranted premises alone give `b ≠ a`, while the warranted and
  unclassified premises together give `a` (`scope_dependsOnUnclassified`): whether the answer rests on
  added supply depends on statuses that were not supplied;
* `notAnalysed` — a comparison run was refused; no dependence is claimed (`scope_notAnalysed`).

A refused reply has scope `noAnswer` (`scope_noAnswer_iff`).  For each premise that is not warranted —
added or untagged — the report also records what removing it **alone** does (`ablations`; one entry per
such premise, `ablations_cover`), so an untagged premise the answer needs is visible even when the scope
is `restsOnAdded`, which is decided first: `needed b` — the answer becomes `b ≠ a`
(`ablation_needed`); `dispensable` — the answer stays (`ablation_dispensable`); or `notRun` with the
refusal.  Single removals and the joint removal answer different questions: two added premises that
each exclude the same answers are each dispensable and jointly needed — alternative supports, in the
sense of `Cascade.Support` — so `restsOnAdded` with every ablation `dispensable` is consistent, and is
reported as such.

**What the report does not claim.**  It compares the setting's own answers under fewer premises.
Every statement is relative to the declared model — candidate lists, the structure supplied, the
definitional laws, and whatever the catalogue does not number — and to the supplied tags.  Recorded and
justified premises are never removed.  A `warranted` report is not a
claim that the answer is true of the world, and a `restsOnAdded` report is not a claim that any one
added premise is essential.  The theorems hold for every setting and every catalogue satisfying the
two laws; they are proved once, from `Setting.askWith_sound`.
-/

namespace Cascade.Answer

/-- **The supplied status of a premise.** -/
inductive Status where
  /-- stated in the record -/
  | recorded
  /-- justified independently of the record -/
  | justified
  /-- a convention of the model -/
  | convention
  /-- a hypothesis added for the inquiry -/
  | hypothetical
  /-- no status was supplied -/
  | unknown
  deriving DecidableEq, Repr, Inhabited

namespace Status

/-- Recorded or independently justified. -/
def warranted : Status → Bool
  | .recorded | .justified => true
  | _ => false

/-- A convention or a hypothesis: supply added to the record. -/
def added : Status → Bool
  | .convention | .hypothetical => true
  | _ => false

/-- Every status is warranted, added or unknown, and exactly one of them. -/
theorem trichotomy (s : Status) :
    (s.warranted = true ∧ s.added = false ∧ s ≠ .unknown) ∨
    (s.warranted = false ∧ s.added = true ∧ s ≠ .unknown) ∨
    (s.warranted = false ∧ s.added = false ∧ s = .unknown) := by
  cases s <;> simp [warranted, added]

end Status

/-- The status of premise `i` under a list of tags; an untagged premise is `unknown`. -/
def statusAt (tags : List Status) (i : Nat) : Status := tags.getD i .unknown

/-- The warranted premises. -/
def warrantedSet (tags : List Status) : Nat → Bool := fun i => (statusAt tags i).warranted

/-- The premises that were not added: warranted or unclassified. -/
def unaddedSet (tags : List Status) : Nat → Bool := fun i => !(statusAt tags i).added

/-- The premises other than `i`. -/
def allBut (i : Nat) : Nat → Bool := fun j => j != i

/-- **A catalogue of premises for a setting.** -/
structure Catalogue (S : Setting) where
  /-- the number of premises of a question -/
  size : S.Q → Nat
  /-- the question with only the premises whose number satisfies the test -/
  keep : S.Q → (Nat → Bool) → S.Q
  /-- keeping every premise gives the question back -/
  keep_all : ∀ q, keep q (fun _ => true) = q
  /-- `keep` reads the test only below `size` -/
  keep_congr : ∀ q (K K' : Nat → Bool), (∀ i < size q, K i = K' i) → keep q K = keep q K'

/-- **What the scope report says about an answer.** -/
inductive Scope (ι A : Type) where
  /-- every premise is warranted -/
  | onlyWarranted
  /-- the warranted premises alone give the same answer -/
  | warranted
  /-- with the added premises removed, the answer is `base`, a different one -/
  | restsOnAdded (base : A)
  /-- the warranted premises alone give `base`, a different answer; with the unclassified premises
  kept as well, the answer is the reply's -/
  | dependsOnUnclassified (base : A)
  /-- a comparison run was refused -/
  | notAnalysed (why : Refusal ι)
  /-- the reply was a refusal -/
  | noAnswer
  deriving Repr, DecidableEq

/-- **What removing one premise that is not warranted alone does.** -/
inductive Ablation (ι A : Type) where
  /-- the answer becomes `without`, a different one -/
  | needed (without : A)
  /-- the answer stays -/
  | dispensable
  /-- the run was refused -/
  | notRun (why : Refusal ι)
  deriving Repr, DecidableEq

/-- **A scope report**: the unchanged reply, its scope, and the single removals of the premises that are not
warranted (added or untagged). -/
structure ScopeReport (ι A : Type) where
  reply : Out ι A
  scope : Scope ι A
  ablations : List (Nat × Ablation ι A)
  deriving Repr, DecidableEq

namespace Setting

variable {S : Setting} [DecidableEq S.A]

/-- The scope of an answer `a` to `q`. -/
def scopeOf (C : Catalogue S) (p : S.Policy) (q : S.Q) (tags : List Status) (a : S.A) : Scope S.Id S.A :=
  if (List.range (C.size q)).all (warrantedSet tags) then .onlyWarranted
  else
    match S.askWith p (C.keep q (warrantedSet tags)) with
    | .refused r => .notAnalysed r
    | .answered b _ =>
      if b = a then .warranted
      else if (List.range (C.size q)).any (fun i => statusAt tags i == .unknown) then
        match S.askWith p (C.keep q (unaddedSet tags)) with
        | .refused r => .notAnalysed r
        | .answered c _ => if c = a then .dependsOnUnclassified b else .restsOnAdded c
      else .restsOnAdded b

/-- What removing premise `i` alone does to the answer `a`. -/
def ablate (C : Catalogue S) (p : S.Policy) (q : S.Q) (a : S.A) (i : Nat) : Ablation S.Id S.A :=
  match S.askWith p (C.keep q (allBut i)) with
  | .refused r => .notRun r
  | .answered b _ => if b = a then .dispensable else .needed b

/-- The single removals of the premises that are not warranted: the added ones and the untagged ones. -/
def ablations (C : Catalogue S) (p : S.Policy) (q : S.Q) (tags : List Status) (a : S.A) :
    List (Nat × Ablation S.Id S.A) :=
  ((List.range (C.size q)).filter (fun i => !(statusAt tags i).warranted)).map
    (fun i => (i, ablate C p q a i))

/-- **Ask a question and report what its answer rests on.** -/
def askScoped (C : Catalogue S) (p : S.Policy) (q : S.Q) (tags : List Status) : ScopeReport S.Id S.A :=
  match S.askWith p q with
  | .refused r => ⟨.refused r, .noAnswer, []⟩
  | .answered a r => ⟨.answered a r, scopeOf C p q tags a, ablations C p q tags a⟩

/-! ## The contract -/

variable {C : Catalogue S} {p : S.Policy} {q : S.Q} {tags : List Status}

/-- **The reply is the setting's reply, unchanged.** -/
theorem askScoped_reply : (askScoped C p q tags).reply = S.askWith p q := by
  unfold askScoped; split <;> simp_all

/-- The scope is `noAnswer` exactly when the reply is a refusal. -/
theorem scope_noAnswer_iff :
    (askScoped C p q tags).scope = .noAnswer ↔ ∃ r, S.askWith p q = .refused r := by
  unfold askScoped
  split
  · rename_i r h; simp [h]
  · rename_i a r h
    simp only [h, reduceCtorEq, exists_const, iff_false]
    unfold scopeOf
    split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · split
            · simp
            · split <;> simp
          · simp

/-- The scope of an answered reply is `scopeOf`. -/
theorem askScoped_scope_of_answered {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r) :
    (askScoped C p q tags).scope = scopeOf C p q tags a := by
  unfold askScoped; rw [h]

theorem askScoped_ablations_of_answered {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r) :
    (askScoped C p q tags).ablations = ablations C p q tags a := by
  unfold askScoped; rw [h]

/-- The warranted and the not-added premises coincide below `size` when no premise is unclassified. -/
theorem warranted_eq_unadded (h : ¬ (List.range (C.size q)).any (fun i => statusAt tags i == .unknown) = true) :
    ∀ i < C.size q, warrantedSet tags i = unaddedSet tags i := by
  intro i hi
  have hu : statusAt tags i ≠ .unknown := by
    intro he; apply h; simp only [List.any_eq_true, List.mem_range, beq_iff_eq]; exact ⟨i, hi, he⟩
  unfold warrantedSet unaddedSet
  rcases Status.trichotomy (statusAt tags i) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl
  · exact absurd h3 hu

/-- **Every premise is warranted.**  The reply then answers the warranted-only question as well. -/
theorem scope_onlyWarranted {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r)
    (hs : (askScoped C p q tags).scope = .onlyWarranted) :
    (∀ i < C.size q, (statusAt tags i).warranted = true) ∧ S.Correct q a ∧
      S.Correct (C.keep q (warrantedSet tags)) a := by
  rw [askScoped_scope_of_answered h] at hs
  unfold scopeOf at hs
  split at hs
  · rename_i hall
    have hw : ∀ i < C.size q, (statusAt tags i).warranted = true := by
      intro i hi
      have := List.all_eq_true.1 hall i (List.mem_range.2 hi)
      exact this
    refine ⟨hw, askWith_sound h, ?_⟩
    have hk : C.keep q (warrantedSet tags) = q := by
      rw [C.keep_congr q (warrantedSet tags) (fun _ => true) (fun i hi => hw i hi), C.keep_all]
    rw [hk]; exact askWith_sound h
  · split at hs
    · cases hs
    · split at hs
      · cases hs
      · split at hs
        · split at hs
          · cases hs
          · split at hs <;> cases hs
        · cases hs

/-- **The answer is warranted**: the question with only its warranted premises receives it too. -/
theorem scope_warranted {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r)
    (hs : (askScoped C p q tags).scope = .warranted) :
    S.Correct q a ∧ S.Correct (C.keep q (warrantedSet tags)) a := by
  rw [askScoped_scope_of_answered h] at hs
  unfold scopeOf at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rename_i b r' hb
      split at hs
      · rename_i hba
        subst hba
        exact ⟨askWith_sound h, askWith_sound hb⟩
      · split at hs
        · split at hs
          · cases hs
          · split at hs <;> cases hs
        · cases hs

/-- **The answer rests on added supply**: with every added premise removed (unclassified premises
kept), the question receives a different answer. -/
theorem scope_restsOnAdded {a b : S.A} {r : S.Id} (h : S.askWith p q = .answered a r)
    (hs : (askScoped C p q tags).scope = .restsOnAdded b) :
    S.Correct q a ∧ b ≠ a ∧ S.Correct (C.keep q (unaddedSet tags)) b := by
  rw [askScoped_scope_of_answered h] at hs
  unfold scopeOf at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rename_i b0 r0 hb0
      split at hs
      · cases hs
      · rename_i hne
        split at hs
        · rename_i hany
          split at hs
          · cases hs
          · rename_i c r1 hc
            split at hs
            · cases hs
            · rename_i hca
              cases hs
              exact ⟨askWith_sound h, hca, askWith_sound hc⟩
        · rename_i hnone
          cases hs
          refine ⟨askWith_sound h, hne, ?_⟩
          rw [← C.keep_congr q (warrantedSet tags) (unaddedSet tags) (warranted_eq_unadded hnone)]
          exact askWith_sound hb0

/-- Where answers are unique, an answer that rests on added supply is **not** the answer to the
question without the added premises. -/
theorem scope_restsOnAdded_not (hf : S.Functional) {a b : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) (hs : (askScoped C p q tags).scope = .restsOnAdded b) :
    ¬ S.Correct (C.keep q (unaddedSet tags)) a := by
  obtain ⟨-, hne, hb⟩ := scope_restsOnAdded h hs
  intro ha
  exact hne (hf _ _ _ hb ha)

/-- **The dependence turns on unclassified premises.** -/
theorem scope_dependsOnUnclassified {a b : S.A} {r : S.Id} (h : S.askWith p q = .answered a r)
    (hs : (askScoped C p q tags).scope = .dependsOnUnclassified b) :
    S.Correct q a ∧ b ≠ a ∧ S.Correct (C.keep q (warrantedSet tags)) b ∧
      S.Correct (C.keep q (unaddedSet tags)) a ∧
      ∃ i < C.size q, statusAt tags i = .unknown := by
  rw [askScoped_scope_of_answered h] at hs
  unfold scopeOf at hs
  split at hs
  · cases hs
  · split at hs
    · cases hs
    · rename_i b0 r0 hb0
      split at hs
      · cases hs
      · rename_i hne
        split at hs
        · rename_i hany
          split at hs
          · cases hs
          · rename_i c r1 hc
            split at hs
            · rename_i hca
              subst hca
              cases hs
              obtain ⟨i, hi, he⟩ := List.any_eq_true.1 hany
              exact ⟨askWith_sound h, hne, askWith_sound hb0, askWith_sound hc,
                i, List.mem_range.1 hi, beq_iff_eq.1 he⟩
            · cases hs
        · cases hs

/-- **Not analysed**: a comparison run was refused, and the report claims no dependence. -/
theorem scope_notAnalysed {a : S.A} {r : S.Id} {why : Refusal S.Id} (h : S.askWith p q = .answered a r)
    (hs : (askScoped C p q tags).scope = .notAnalysed why) :
    S.Correct q a ∧ (S.askWith p (C.keep q (warrantedSet tags)) = .refused why ∨
      S.askWith p (C.keep q (unaddedSet tags)) = .refused why) := by
  rw [askScoped_scope_of_answered h] at hs
  unfold scopeOf at hs
  refine ⟨askWith_sound h, ?_⟩
  split at hs
  · cases hs
  · split at hs
    · rename_i r0 hr0; cases hs; exact Or.inl hr0
    · split at hs
      · cases hs
      · split at hs
        · split at hs
          · rename_i r1 hr1; cases hs; exact Or.inr hr1
          · split at hs <;> cases hs
        · cases hs

/-- **A single removal that changes the answer.** -/
theorem ablation_needed {a b : S.A} {r : S.Id} {i : Nat} (h : S.askWith p q = .answered a r)
    (hm : (i, Ablation.needed b) ∈ (askScoped C p q tags).ablations) :
    (statusAt tags i).warranted = false ∧ i < C.size q ∧ b ≠ a ∧ S.Correct (C.keep q (allBut i)) b := by
  rw [askScoped_ablations_of_answered h] at hm
  unfold ablations at hm
  obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
  obtain ⟨hjr, hja⟩ := List.mem_filter.1 hj
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  refine ⟨by simpa using hja, List.mem_range.1 hjr, ?_⟩
  unfold ablate at he
  split at he
  · cases he
  · rename_i b' r' hb'
    split at he
    · cases he
    · rename_i hne
      cases he
      exact ⟨hne, askWith_sound hb'⟩

/-- **A single removal that keeps the answer.** -/
theorem ablation_dispensable {a : S.A} {r : S.Id} {i : Nat} (h : S.askWith p q = .answered a r)
    (hm : (i, Ablation.dispensable) ∈ (askScoped C p q tags).ablations) :
    (statusAt tags i).warranted = false ∧ i < C.size q ∧ S.Correct (C.keep q (allBut i)) a := by
  rw [askScoped_ablations_of_answered h] at hm
  unfold ablations at hm
  obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
  obtain ⟨hjr, hja⟩ := List.mem_filter.1 hj
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  refine ⟨by simpa using hja, List.mem_range.1 hjr, ?_⟩
  unfold ablate at he
  split at he
  · cases he
  · rename_i b' r' hb'
    split at he
    · rename_i hba; subst hba; exact askWith_sound hb'
    · cases he

/-- Every added premise below `size` has exactly one single-removal entry. -/
theorem ablations_cover {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r) :
    ((askScoped C p q tags).ablations.map Prod.fst) =
      (List.range (C.size q)).filter (fun i => !(statusAt tags i).warranted) := by
  rw [askScoped_ablations_of_answered h]; unfold ablations; simp [List.map_map, Function.comp_def]

end Setting

/-! ## Lists of premises -/

/-- The elements of a list whose position, counted from `n`, satisfies `K`. -/
def keepFrom {α : Type} (K : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | n, x :: xs => if K n then x :: keepFrom K (n + 1) xs else keepFrom K (n + 1) xs

theorem keepFrom_all {α : Type} : ∀ (n : Nat) (l : List α), keepFrom (fun _ => true) n l = l
  | _, [] => rfl
  | n, x :: xs => by simp [keepFrom, keepFrom_all (n + 1) xs]

theorem keepFrom_congr {α : Type} {K K' : Nat → Bool} :
    ∀ (n : Nat) (l : List α), (∀ i, n ≤ i → i < n + l.length → K i = K' i) →
      keepFrom K n l = keepFrom K' n l
  | _, [], _ => rfl
  | n, x :: xs, h => by
    have h0 : K n = K' n := h n (Nat.le_refl n) (by simp)
    have ih := keepFrom_congr (n + 1) xs (fun i h1 h2 => h i (by omega) (by simp at h2 ⊢; omega))
    simp only [keepFrom, h0, ih]

theorem mem_keepFrom {α : Type} {K : Nat → Bool} {x : α} :
    ∀ (n : Nat) (l : List α), x ∈ keepFrom K n l ↔ ∃ i, ∃ h : i < l.length, K (n + i) = true ∧ l[i] = x
  | _, [] => by simp [keepFrom]
  | n, y :: ys => by
    have ih := mem_keepFrom (K := K) (x := x) (n + 1) ys
    unfold keepFrom
    constructor
    · intro hx
      split at hx
      · rename_i hK
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨0, by simp, by simpa using hK, rfl⟩
        · obtain ⟨i, hi, hKi, hxi⟩ := ih.1 hx
          exact ⟨i + 1, by simp; omega, by rw [← hKi]; congr 1; omega, by simpa using hxi⟩
      · obtain ⟨i, hi, hKi, hxi⟩ := ih.1 hx
        exact ⟨i + 1, by simp; omega, by rw [← hKi]; congr 1; omega, by simpa using hxi⟩
    · rintro ⟨i, hi, hKi, hxi⟩
      cases i with
      | zero =>
        simp only [Nat.add_zero] at hKi
        simp only [List.getElem_cons_zero] at hxi
        rw [if_pos hKi]; exact List.mem_cons.2 (Or.inl hxi.symm)
      | succ i =>
        have hi' : i < ys.length := by simp at hi; omega
        have hK' : K (n + 1 + i) = true := by rw [← hKi]; congr 1; omega
        have hx' : x ∈ keepFrom K (n + 1) ys := ih.2 ⟨i, hi', hK', by simpa using hxi⟩
        split
        · exact List.mem_cons_of_mem _ hx'
        · exact hx'

/-- Every kept element is an element of the list. -/
theorem keepFrom_sublist {α : Type} {K : Nat → Bool} : ∀ (n : Nat) (l : List α), keepFrom K n l ⊆ l
  | _, [] => by simp [keepFrom]
  | n, y :: ys => by
    intro x hx
    unfold keepFrom at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keepFrom_sublist (n + 1) ys hx)
    · exact List.mem_cons_of_mem _ (keepFrom_sublist (n + 1) ys hx)

end Cascade.Answer
