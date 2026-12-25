import CascadeMemory.Withdrawal.Ledgers.GroundedLedgers

/-!
# Entry ledgers with rejections, caveats and dependent clauses

Add to the withdrawals and acceptances of a ledger any operations whose effect on the statuses depends on the statuses
alone, such as a caveat that returns an accepted clause to recorded.  Two states whose statuses are those of some
ledgers then have the same contents in force after all operations exactly when their statuses agree
(`fut_iff_of_status`). Remembered rejections are an instance (`fut_actReject_iff`).

When contents rest on grounds, each a set of clauses, one ledger does at least as well as another under all later
withdrawals and acceptances exactly when each ground of the other with no absent clause is matched by one that has no
absent clause either, uses no further document, and has as recorded clauses only recorded clauses of that ground
(`grounded_runOps_le_iff`).  A copy or derived report has the clause it rests on in its ground.  A quotation falls with
either document if its ground holds a clause of each, and only with both if each document gives a ground.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

theorem fut_iff_of_status {X E : Type*} (σ : X → P → D → Status) (act' : X → Op P D ⊕ E → X)
    (hl : ∀ x o, σ (act' x (.inl o)) = fun p d => stepAt o p d (σ x p d))
    (hr : ∀ e x y, σ x = σ y → σ (act' x (.inr e)) = σ (act' y (.inr e))) {x y : X} {S S' : State P D}
    (hx : σ x = status S) (hy : σ y = status S') :
    Fut act' (fun x => {p | ∃ d, σ x p d = .accepted}) Set.univ x y ↔ σ x = σ y := by
  constructor
  · intro h
    have run {x : X} {S : State P D} (hx : σ x = status S) (w : List (Op P D)) :
        {p | ∃ d, σ (runOps act' x (w.map .inl)) p d = .accepted} = inForce (runOps act S w) := by
      induction w generalizing x S with
      | nil => ext p; simp [runOps, hx, mem_inForce_iff_status]
      | cons o w ih => exact ih (by rw [hl, hx]; funext p d; rw [status_act])
    rw [hx, hy, ← fut_iff]
    exact fun w _ => by rw [← run hx, ← run hy]; exact h _ (by simp)
  · refine le_fut (fun x y => σ x = σ y) (fun x y h => by simp only [h]) ?_
    rintro x y (o | e) - h
    · rw [hl, hl, h]
    · exact hr e x y h

/-- Rejected clauses are remembered in `s.2`: they count as absent, and accepting them later has no effect. -/
def actReject (s : State P D × Set (P × D)) : Op P D ⊕ (P × D) → State P D × Set (P × D)
  | .inl o => (act s.1 o, s.2)
  | .inr k => (s.1, insert k s.2)

open Classical in
/-- The status of a clause, a rejected one being absent. -/
noncomputable def statusReject (s : State P D × Set (P × D)) (p : P) (d : D) : Status :=
  if (p, d) ∈ s.2 then .absent else status s.1 p d

theorem fut_actReject_iff (s s' : State P D × Set (P × D)) :
    Fut actReject (fun s => {p | ∃ d, statusReject s p d = .accepted}) Set.univ s s' ↔
      statusReject s = statusReject s' := by
  classical
  have rep (s : State P D × Set (P × D)) : ∃ S : State P D, statusReject s = status S :=
    ⟨s.1.filter fun e => (e.content, e.doc) ∉ s.2, by
      funext p d; by_cases h : (p, d) ∈ s.2 <;> simp [statusReject, status, h]⟩
  obtain ⟨_, h⟩ := rep s
  obtain ⟨_, h'⟩ := rep s'
  refine fut_iff_of_status statusReject actReject (fun s o => ?_) (fun k s s' h => ?_) h h'
  · funext p d
    by_cases h : (p, d) ∈ s.2
    · cases o <;> simp [statusReject, actReject, stepAt, h]
    · simp [statusReject, actReject, h, status_act]
  · funext p d
    have := congrFun₂ h p d
    by_cases hk : (p, d) = k <;> simp_all [statusReject, actReject]

theorem grounded_runOps_le_iff (G G' : Set (Set (P × D))) (S S' : State P D) :
    (∀ w, Grounded G (runOps act S w) → Grounded G' (runOps act S' w)) ↔
      ∀ A ∈ G, (∀ ℓ ∈ A, status S ℓ.1 ℓ.2 ≠ .absent) → ∃ B ∈ G', (∀ ℓ ∈ B, status S' ℓ.1 ℓ.2 ≠ .absent) ∧
        Prod.snd '' B ⊆ Prod.snd '' A ∧
          ∀ ℓ ∈ B, status S' ℓ.1 ℓ.2 = .recorded → ℓ ∈ A ∧ status S ℓ.1 ℓ.2 = .recorded := by
  classical
  simp only [grounded_runOps_iff, Set.disjoint_left]
  constructor
  · intro H A hA hS
    -- withdraw the documents `A` does not use, and accept what is only recorded in `A`
    let w : List (Op P D) := ((S'.map Entry.doc).filter (· ∉ Prod.snd '' A)).map .withdraw ++
      ((S.map label).filter fun ℓ => ℓ ∈ A ∧ status S ℓ.1 ℓ.2 = .recorded).map fun ℓ => .accept ℓ.1 ℓ.2
    have hw (d : D) : Op.withdraw d ∈ w ↔ d ∈ S'.map Entry.doc ∧ d ∉ Prod.snd '' A := by simp [w]
    have present {T : State P D} {ℓ : P × D} (h : status T ℓ.1 ℓ.2 ≠ .absent) : ∃ e ∈ T, label e = ℓ := by
      obtain ⟨b, hb⟩ := not_not.1 (status_eq_absent_iff.not.1 h); exact ⟨_, hb, rfl⟩
    have ha (ℓ : P × D) : Op.accept ℓ.1 ℓ.2 ∈ w ↔ ℓ ∈ A ∧ status S ℓ.1 ℓ.2 = .recorded := by
      have : Op.accept ℓ.1 ℓ.2 ∈ w ↔ ℓ ∈ (S.map label).filter fun ℓ => ℓ ∈ A ∧ status S ℓ.1 ℓ.2 = .recorded := by
        simp only [w, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or]
        exact ⟨fun ⟨k, hk, e⟩ => by cases k; cases ℓ; cases e; exact hk, fun h => ⟨ℓ, h, rfl⟩⟩
      rw [this, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      exact fun h => List.mem_map.2 (present (by rw [h.2]; decide))
    obtain ⟨B, hB, hd, hs⟩ := H w ⟨A, hA, fun d hd h => ((hw d).1 h).2 hd, fun ℓ hℓ => by
      cases h : status S ℓ.1 ℓ.2
      · exact absurd h (hS ℓ hℓ)
      · exact .inr ⟨rfl, (ha ℓ).2 ⟨hℓ, h⟩⟩
      · exact .inl rfl⟩
    have hp : ∀ ℓ ∈ B, status S' ℓ.1 ℓ.2 ≠ .absent := fun ℓ hℓ => by
      rcases hs ℓ hℓ with h | ⟨h, -⟩ <;> simp [h]
    refine ⟨B, hB, hp, ?_, fun ℓ hℓ hr => (ha ℓ).1 ((hs ℓ hℓ).resolve_left (by simp [hr])).2⟩
    rintro _ ⟨ℓ, hℓ, rfl⟩
    obtain ⟨e, he, rfl⟩ := present (hp ℓ hℓ)
    by_contra hn
    exact hd ⟨_, hℓ, rfl⟩ ((hw _).2 ⟨List.mem_map.2 ⟨e, he, rfl⟩, hn⟩)
  · rintro H w ⟨A, hA, hd, hs⟩
    obtain ⟨B, hB, hp, hBA, hr⟩ := H A hA fun ℓ hℓ => by rcases hs ℓ hℓ with h | ⟨h, -⟩ <;> simp [h]
    refine ⟨B, hB, fun d h => hd (hBA h), fun ℓ hℓ => ?_⟩
    cases h : status S' ℓ.1 ℓ.2
    · exact absurd h (hp ℓ hℓ)
    · obtain ⟨hA', h'⟩ := hr ℓ hℓ h
      exact .inr ⟨rfl, ((hs ℓ hA').resolve_left (by simp [h'])).2⟩
    · exact .inl rfl

end Cascade.Withdrawal.Ledgers.EntryLedger
