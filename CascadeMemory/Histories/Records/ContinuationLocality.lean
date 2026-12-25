import CascadeMemory.Histories.Records.PastLocality
import CascadeMemory.Histories.Time.QuestionScopes

/-!
# Clauses that no continuation can change

A record is satisfied by a history exactly when it is satisfied by any history that agrees with it before `τ`, if each
of its clauses is `Local` in it (`sat_congr_of_local`).  Local are the clauses of `Before`, any relation between
occurrences that the record dates before `τ`, any condition on the names alone, any condition on each
occurrence before `τ` and the names (for instance that it is not of a given kind, or that it is named in a list), and
the time spent in a condition over a window that ends at `τ` or before.  A history run on from its end is a case
(`SameBefore.hist_append`).  Claims about the end itself, about undated occurrences or about later times can change
(`continuation_changes`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set
open Time (SegmentLaw Hist Dur)

section Local
variable {T Op V N : Type} [LinearOrder T] {R : List (Clause (Timed T Op V) N ℕ)} {τ : T}

theorem Local.related {n m : N} (hn : Dated R τ n) (hm : Dated R τ m) (r : T × Op → T × Op → Prop) :
    Local R τ fun h w => ∃ e e', h.log[w n]? = some e ∧ h.log[w m]? = some e' ∧ r e e' :=
  fun _ _ _ hh hw ⟨e, e', he, he', hr⟩ => ⟨e, e', hn.carries hh hw he, hm.carries hh hw he', hr⟩

theorem Local.names (r : (N → ℕ) → Prop) : Local R τ fun _ w => r w := fun _ _ _ _ _ h => h

theorem Local.occurrences {S : Set T} (hS : ∀ t ∈ S, t < τ) (Q : ℕ → T × Op → (N → ℕ) → Prop) :
    Local R τ fun h w => ∀ i e, h.log[i]? = some e → e.1 ∈ S → Q i e w :=
  fun _ _ _ hh _ hc i e hi he => hc i e ((hh.1 i e (hS _ he)).2 hi) he

theorem Local.timeIn {Op V N : Type} {R : List (Clause (Timed ℝ Op V) N ℕ)} {τ : ℝ} (P : V → Prop) {s e : ℝ} (d : ℝ)
    (he : e ≤ τ) : Local R τ fun h _ => Dur {t | ∃ v ∈ h.present t, P v} s e d :=
  fun _ _ _ hh _ hc => hc.congr fun t _ ht => by simp only [mem_ofPred_eq, hh.2 t (ht.trans_le he)]

end Local

variable {O V : Type} {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {a b c : ℝ} {x y z : V}

/-- What the records read of a history: its occurrences, each with the states before and after it, and the states
visited at each time. -/
def Timed.ofHist (h : Hist D Ev a c x y) : Timed ℝ (O × V × V) V :=
  ⟨h.stepList.map fun s => (s.time, s.op, s.pre, s.post), fun t => {v | h.Visits t v}⟩

theorem SameBefore.hist_append (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) :
    SameBefore b (Timed.ofHist h) (Timed.ofHist (h.append r)) := by
  have e : Timed.ofHist (h.append r) = (Timed.ofHist h).append (Timed.ofHist r) := by
    simp only [Timed.ofHist, Timed.append, Hist.stepList_append, List.map_append, Hist.visits_append_iff]; rfl
  rw [e]
  refine .append _ (fun e he => ?_) fun t ht => eq_empty_of_forall_notMem fun v hv => ht.not_ge (r.visits_time hv).1
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  exact (r.stepList_time hs).1

theorem timeIn_append_iff (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) (P : V → Prop) {s e d : ℝ} (he : e ≤ b) :
    (h.append r).TimeIn P s e d ↔ h.TimeIn P s e d := by
  have H {k k' : Timed ℝ (O × V × V) V} (hk : SameBefore b k k') :=
    Local.timeIn (N := Unit) (R := []) (s := s) P d he (w := fun _ => 0) hk (by simp)
  have hh := SameBefore.hist_append h r
  exact ⟨H ⟨fun i e he => (hh.1 i e he).symm, fun t ht => (hh.2 t ht).symm⟩, H hh⟩

open Time in
theorem continuation_changes :
    let p : Steady Bool 0 2 false false := still zero_le_two false
    let stays : Steady Bool 2 4 false false := still (by norm_num) false
    let turns : Steady Bool 2 4 false true := .evt () trivial (still (by norm_num) true)
    let turnsLate : Steady Bool 2 4 false true := stays.append (.evt () trivial (.done 4 true trivial))
    (p.stepList = [] ∧ (p.append turns).stepList ≠ []) ∧
      ((p.append turnsLate).StepAt 4 ∧ ¬ (p.append stays).StepAt 4) ∧
      (p.Throughout (· = false) 0 2 ∧ ¬ (p.append turns).Throughout (· = false) 0 2) ∧
      ((¬ ∃ s ∈ p.stepList, s.post = true) ∧ ∃ s ∈ (p.append turns).stepList, s.post = true) := by
  refine ⟨⟨rfl, List.cons_ne_nil _ _⟩, ⟨⟨_, List.mem_singleton_self _, rfl⟩, fun ⟨s, hs, _⟩ => List.not_mem_nil hs⟩,
    ⟨?_, fun h => ?_⟩, fun ⟨s, hs, _⟩ => List.not_mem_nil hs, _, List.mem_singleton_self _, rfl⟩
  · rintro t v - - (⟨-, -, h⟩ | ⟨-, h⟩) <;> exact h
  · exact absurd (h 2 true zero_le_two le_rfl ((Hist.visits_append_iff _ _ _ _).2 (.inr (.inr (Hist.visits_start _)))))
      (by simp)

end Cascade.Histories.Records
