import CascadeMemory.Histories.Records.Alignments

/-!
# What a record says about the past

A record whose clauses all speak about times before `τ` is satisfied by a history exactly when it is satisfied by any
history that agrees with it before `τ`, in particular by any continuation from `τ` on (`sat_congr_of_before`,
`SameBefore.append`).  The same holds of any record whose clauses are `Local` (`sat_congr_of_local`).  An entry is a
name, the dated occurrence it reports and the time it was admitted; if no entry is admitted before the time it reports,
the entries admitted before `τ` form a record of this kind (`before_of_admitted`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

variable {T Op V N : Type} [LinearOrder T]

/-- A history as its records read it: the log of dated occurrences, in order, and the states present at each time. -/
structure Timed (T Op V : Type) where
  log : List (T × Op)
  present : T → Set V

/-- The two histories have the same occurrences, at the same positions, and the same states at times before `τ`. -/
def SameBefore (τ : T) (h h' : Timed T Op V) : Prop :=
  (∀ (i : ℕ) (e : T × Op), e.1 < τ → (h.log[i]? = some e ↔ h'.log[i]? = some e)) ∧
    ∀ t < τ, h.present t = h'.present t

/-- Continue `p` by `r`. -/
def Timed.append (p r : Timed T Op V) : Timed T Op V := ⟨p.log ++ r.log, fun t => p.present t ∪ r.present t⟩

theorem SameBefore.append {τ : T} (p : Timed T Op V) {r : Timed T Op V} (hl : ∀ e ∈ r.log, τ ≤ e.1)
    (hr : ∀ t < τ, r.present t = ∅) : SameBefore τ p (p.append r) := by
  refine ⟨fun i e he => ?_, fun t ht => by simp [Timed.append, hr t ht]⟩
  rw [Timed.append, List.getElem?_append]
  split_ifs with hi
  · rfl
  · rw [List.getElem?_eq_none (not_lt.1 hi)]
    exact iff_of_false (by simp) fun h => absurd he (not_lt.2 (hl e (List.mem_of_getElem? h)))

/-- The occurrence called `n` is one of those in `E`. -/
def occurs (n : N) (E : Set (T × Op)) : Clause (Timed T Op V) N ℕ := fun h w => ∃ e ∈ E, h.log[w n]? = some e

/-- The clauses that speak about times before `τ` in the record `R`: a dated occurrence; one occurrence before another,
the later one being dated before `τ` in `R`;
two names of different occurrences; the names `L` cover the occurrences during `S`; a state satisfying `P` at some time
of `S` (at one time, for `S = {t}`); only such states during `S`. -/
inductive Before (R : List (Clause (Timed T Op V) N ℕ)) (τ : T) : Clause (Timed T Op V) N ℕ → Prop
  | occurs (n : N) (E : Set (T × Op)) : (∀ e ∈ E, e.1 < τ) → Before R τ (occurs n E)
  | precedes (n m : N) (E : Set (T × Op)) : Records.occurs m E ∈ R → (∀ e ∈ E, e.1 < τ) →
      Before R τ fun h w => w n < w m ∧ w m < h.log.length
  | distinct (n m : N) : Before R τ fun _ w => w n ≠ w m
  | covers (S : Set T) (L : List N) : (∀ t ∈ S, t < τ) →
      Before R τ fun h w => ∀ i e, h.log[i]? = some e → e.1 ∈ S → ∃ n ∈ L, w n = i
  | sometime (P : V → Prop) (S : Set T) : (∀ t ∈ S, t < τ) → Before R τ fun h _ => ∃ t ∈ S, ∃ v ∈ h.present t, P v
  | throughout (P : V → Prop) (S : Set T) : (∀ t ∈ S, t < τ) → Before R τ fun h _ => ∀ t ∈ S, ∀ v ∈ h.present t, P v

variable {R : List (Clause (Timed T Op V) N ℕ)} {τ : T}

/-- In a history that satisfies the record `R`, the clause `c` carries over, with the same assignment, to every history
that agrees with it before `τ`. -/
def Local (R : List (Clause (Timed T Op V) N ℕ)) (τ : T) (c : Clause (Timed T Op V) N ℕ) : Prop :=
  ∀ ⦃h h' w⦄, SameBefore τ h h' → (∀ d ∈ R, d h w) → c h w → c h' w

theorem sat_congr_of_local (hR : ∀ c ∈ R, Local R τ c) {h h' : Timed T Op V} (hh : SameBefore τ h h') :
    Sat R h ↔ Sat R h' :=
  ⟨fun ⟨w, hw⟩ => ⟨w, fun c hc => hR c hc hh hw (hw c hc)⟩, fun ⟨w, hw⟩ => ⟨w, fun c hc =>
    hR c hc ⟨fun i e he => (hh.1 i e he).symm, fun t ht => (hh.2 t ht).symm⟩ hw (hw c hc)⟩⟩

/-- `R` dates the occurrence called `n` before `τ`. -/
def Dated (R : List (Clause (Timed T Op V) N ℕ)) (τ : T) (n : N) : Prop :=
  ∃ E, occurs n E ∈ R ∧ ∀ e ∈ E, e.1 < τ

theorem Dated.carries {n : N} (hn : Dated R τ n) {h h' : Timed T Op V} {w : N → ℕ} (hh : SameBefore τ h h')
    (hw : ∀ d ∈ R, d h w) {e : T × Op} (he : h.log[w n]? = some e) : h'.log[w n]? = some e := by
  obtain ⟨E, hE, hτ⟩ := hn
  obtain ⟨e', he', hi⟩ := hw _ hE
  obtain rfl := Option.some.inj (he.symm.trans hi)
  exact (hh.1 _ _ (hτ _ he')).1 he

theorem Local.of_before {c : Clause (Timed T Op V) N ℕ} (hc : Before R τ c) (hcR : c ∈ R) : Local R τ c := by
  intro h h' w hh hw h1
  cases hc with
  | occurs n E hE => obtain ⟨e, he, hi⟩ := h1; exact ⟨e, he, (hh.1 _ e (hE e he)).1 hi⟩
  | precedes n m E hm hE =>
    obtain ⟨e, -, hi⟩ := hw _ hm
    exact ⟨h1.1, (List.getElem?_eq_some_iff.1 (Dated.carries ⟨E, hm, hE⟩ hh hw hi)).1⟩
  | distinct => exact h1
  | covers S L hS => exact fun i e hi he => h1 i e ((hh.1 i e (hS _ he)).2 hi) he
  | sometime P S hS => obtain ⟨t, ht, v, hv, hP⟩ := h1; exact ⟨t, ht, v, hh.2 t (hS t ht) ▸ hv, hP⟩
  | throughout P S hS => exact fun t ht v hv => h1 t ht v (hh.2 t (hS t ht) ▸ hv)

theorem sat_congr_of_before (hR : ∀ c ∈ R, Before R τ c) {h h' : Timed T Op V} (hh : SameBefore τ h h') :
    Sat R h ↔ Sat R h' :=
  sat_congr_of_local (fun c hc => .of_before (hR c hc) hc) hh

theorem before_of_admitted (X : List (N × (T × Op) × T)) (hX : ∀ x ∈ X, x.2.1.1 ≤ x.2.2) {σ τ : T} (hσ : σ < τ)
    (R : List (Clause (Timed T Op V) N ℕ)) :
    ∀ c ∈ (X.filter (·.2.2 ≤ σ)).map fun x => occurs x.1 {x.2.1}, Before R τ c := by
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨x, ⟨hx, hxσ⟩, rfl⟩
  exact .occurs _ _ fun e he => he ▸ ((hX x hx).trans hxσ).trans_lt hσ

end Cascade.Histories.Records
