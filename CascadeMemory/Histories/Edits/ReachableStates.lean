import CascadeMemory.Histories.Edits.EditTargets
import Mathlib.Data.Set.Finite.Basic

/-!
# The states that a history can produce

A history can produce a state iff the state has the initial count, content and law at all but finitely many entries
(`exists_run_eq_iff`).  Assertions, withdrawals, readmissions and changes of law are enough: every history ends in the
same state as one without corrections and replies, whatever the two sets of justifications and the two policies for
corrections (`exists_plain_run_eq`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

variable {M E C A : Type}

/-- The state differs from the initial one at `e`. -/
def Touched (s : St M E C) (e : E) : Prop := s.cnt e ≠ 0 ∨ s.content e ≠ none ∨ s.law e ≠ fun _ _ => True

/-- The event is neither a correction nor a reply. -/
def Ev.Plain : Ev M E C A → Prop
  | .correct _ _ => False
  | .reply _ => False
  | _ => True

variable [DecidableEq E]

theorem exists_touched_step (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (v : Ev M E C A) :
    ∃ l : List E, ∀ e ∉ l, Touched (step S pol s v) e → Touched s e := by
  cases v with
  | reply a => exact ⟨[], fun _ _ h => h⟩
  | correct d c =>
    refine ⟨[d], fun e he h => ?_⟩
    have hne : e ≠ d := by simpa using he
    simp only [step, Touched, hne, ite_false] at h ⊢
    refine h.imp_right (Or.imp_left fun h k => h ?_)
    split <;> simp [k]
  | assert d _ _ | infer d _ _ | withdraw d | readmit d | relaw d _ =>
    refine ⟨[d], fun e he h => ?_⟩
    have : e ≠ d := by simpa using he
    simpa [step, Touched, this] using h

theorem finite_touched_run (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) :
    {e | Touched (run S pol h) e}.Finite := by
  suffices ∀ s : St M E C, {e | Touched s e}.Finite → {e | Touched (h.foldl (step S pol) s) e}.Finite from
    this _ (by simp [Touched, St.init])
  induction h with
  | nil => exact fun _ hs => hs
  | cons v h ih =>
    intro s hs
    obtain ⟨l, hl⟩ := exists_touched_step S pol s v
    refine ih _ ((hs.union l.finite_toSet).subset fun e he => ?_)
    by_cases m : e ∈ l
    exacts [.inr m, .inl (hl e m he)]

/-- Events that give the entry `e`, from the initial count and content, those it has in `s`, and the law. -/
private noncomputable def build (s : St M E C) (e : E) : List (Ev M E C A) :=
  List.replicate (s.cnt e) (.readmit e) ++ [.relaw e (s.law e)] ++
    match s.content e with
    | some c => [.assert e c (s.law e), .withdraw e]
    | none => []

private theorem foldl_readmit (S : Setup M E) (pol : Edits.Policy E C) (e : E) (n : ℕ) (t : St M E C) :
    (List.replicate n (Ev.readmit (M := M) (C := C) (A := A) e)).foldl (step S pol) t =
      { t with cnt := Function.update t.cnt e (t.cnt e + n) } := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [step, Function.update_idem, Nat.add_assoc, Nat.add_comm 1]

private theorem foldl_build (S : Setup M E) (pol : Edits.Policy E C) (s t : St M E C) (e : E)
    (h0 : t.cnt e = 0) (h1 : t.content e = none) :
    (build (A := A) s e).foldl (step S pol) t = ⟨Function.update t.cnt e (s.cnt e),
      Function.update t.content e (s.content e), Function.update t.law e (s.law e)⟩ := by
  have ht : Function.update t.content e none = t.content := by rw [← h1, Function.update_eq_self]
  cases hc : s.content e with
  | none => simp [build, hc, foldl_readmit, step, h0, ht]
  | some c => simp [build, hc, foldl_readmit, step, h0, Function.update_idem]

private theorem foldl_builds (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (l : List E) (hl : l.Nodup)
    (t : St M E C) (ht : ∀ e ∈ l, t.cnt e = 0 ∧ t.content e = none) (d : E) :
    let u := (l.flatMap (build (A := A) s)).foldl (step S pol) t
    let w := if d ∈ l then s else t
    u.cnt d = w.cnt d ∧ u.content d = w.content d ∧ u.law d = w.law d := by
  induction l generalizing t with
  | nil => simp
  | cons e l ih =>
    have nd := List.nodup_cons.1 hl
    simp only [List.flatMap_cons, List.foldl_append,
      foldl_build (A := A) S pol s t e (ht e (by simp)).1 (ht e (by simp)).2]
    have := ih nd.2 ⟨Function.update t.cnt e (s.cnt e), Function.update t.content e (s.content e),
      Function.update t.law e (s.law e)⟩ fun x hx => by
        have ne : x ≠ e := fun k => nd.1 (k ▸ hx)
        simpa [ne] using ht x (by simp [hx])
    by_cases dl : d ∈ l
    · simpa [dl] using this
    · by_cases de : d = e
      · subst de; simpa [dl] using this
      · simpa [dl, de] using this

theorem exists_plain_run_eq_of_finite (S : Setup M E) (pol : Edits.Policy E C) {s : St M E C}
    (hs : {e | Touched s e}.Finite) : ∃ h : History M E C A, (∀ v ∈ h, v.Plain) ∧ run S pol h = s := by
  refine ⟨hs.toFinset.toList.flatMap (build s), fun v hv => ?_, ?_⟩
  · obtain ⟨e, _, hv⟩ := List.mem_flatMap.1 hv
    simp only [build, List.mem_append, List.mem_replicate, List.mem_singleton] at hv
    rcases hv with (⟨-, rfl⟩ | rfl) | hv
    · trivial
    · trivial
    · cases hc : s.content e with
      | none => simp [hc] at hv
      | some c =>
        simp only [hc, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> trivial
  · have key d := foldl_builds (A := A) S pol s hs.toFinset.toList (Finset.nodup_toList _) St.init
      (fun _ _ => ⟨rfl, rfl⟩) d
    have all d : (run S pol (hs.toFinset.toList.flatMap (build (A := A) s))).cnt d = s.cnt d ∧
        (run S pol (hs.toFinset.toList.flatMap (build (A := A) s))).content d = s.content d ∧
        (run S pol (hs.toFinset.toList.flatMap (build (A := A) s))).law d = s.law d := by
      by_cases m : d ∈ hs.toFinset.toList
      · have := key d
        rwa [ite_eq_left m] at this
      · have nt : ¬ Touched s d := by simpa using m
        simp only [Touched, not_or, not_not] at nt
        rw [nt.1, nt.2.1, nt.2.2]
        have := key d
        rwa [ite_eq_right m] at this
    generalize run S pol (hs.toFinset.toList.flatMap (build (A := A) s)) = u at all
    obtain ⟨a, b, c⟩ := u
    obtain ⟨a', b', c'⟩ := s
    simp only [St.mk.injEq]
    exact ⟨funext fun d => (all d).1, funext fun d => (all d).2.1, funext fun d => (all d).2.2⟩

theorem exists_run_eq_iff (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) :
    (∃ h : History M E C A, run S pol h = s) ↔ {e | Touched s e}.Finite :=
  ⟨fun ⟨h, e⟩ => e ▸ finite_touched_run S pol h,
    fun hs => (exists_plain_run_eq_of_finite S pol hs).imp fun _ => And.right⟩

theorem exists_plain_run_eq (S S' : Setup M E) (pol pol' : Edits.Policy E C) (h : History M E C A) :
    ∃ h' : History M E C A, (∀ v ∈ h', v.Plain) ∧ run S' pol' h' = run S pol h :=
  exists_plain_run_eq_of_finite S' pol' (finite_touched_run S pol h)

end Cascade.Histories.Edits
