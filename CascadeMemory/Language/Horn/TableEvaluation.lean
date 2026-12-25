import Cascade.Language.Table
import CascadeMemory.Language.Horn.MeetClosure
import CascadeMemory.Language.Horn.Propagation

/-!
# Necessity under finitely many Horn clauses, evaluated on a table

Over a table, with the known and the possible tuples listed, necessity of a formula oriented by `pol` under
finitely many clauses Horn along `pol` with a nonempty family is one evaluation, on the table that propagation
computes in as many rounds as there are clauses (`Clause.forall_iff_eval`).  Rules with any number of premises are
the case of their clauses (`Rule.forall_iff_eval`).  Along the positive orientation propagation is forward chaining:
after as many rounds as there are rules it has reached their closure of the known tuples
(`Rule.propagate_iff_closure`), and the family is nonempty iff that closure stays among the possible tuples
(`Rule.guard_iff_nonempty`).  Along any orientation propagation itself decides nonemptiness
(`Clause.nonempty_iff_propagate_mem`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} [DecidableEq σ.rel] {T : Table σ} {lo up : σ.rel → List (List ℕ)} {pol : σ.rel → Bool}
  {Cs : List (Clause σ ℕ)}

/-- The table over `T` listing the possible tuples that hold after propagation. -/
def Clause.propagateTable (T : Table σ) (lo up : σ.rel → List (List ℕ)) (pol : σ.rel → Bool) (Cs : List (Clause σ ℕ)) :
    Table σ :=
  let X := Clause.propagate (fun r es => (lo r).contains es) (fun r es => (up r).contains es) pol Cs
  { T with holds := fun r => (up r).filter (X r) }

open Clause in
theorem Clause.forall_iff_eval (hH : ∀ c ∈ Cs, c.Horn pol)
    (hne : (family T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) {c | c ∈ Cs}).Nonempty)
    {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign ℕ) :
    (∀ J ∈ family T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) {c | c ∈ Cs}, sat J ρ φ) ↔
      φ.eval (propagateTable T lo up pol Cs) ρ = true := by
  have e (l : σ.rel → List (List ℕ)) : (fun r es => es ∈ l r) = fun r es => (l r).contains es = true := by simp
  rw [horn_forall_iff hH hne ho, Formula.eval_iff]
  rw [e lo, e up] at hne ⊢
  have hm := (nonempty_iff_propagate_mem hH).1 hne
  rw [← propagate_eq_meet hH hne]
  refine iff_of_eq (congrArg (sat · ρ φ) (congrArg (Interp.mk _ _) (funext₂ fun r es => propext ?_)))
  have h := hm.1.2.2.2 r es
  simp only [List.contains_iff_mem] at h
  simpa only [propagateTable, List.mem_filter] using (and_iff_right_of_imp h).symm

theorem Rule.forall_iff_eval {Rs : List (Rule σ ℕ)} (hH : ∀ r ∈ Rs, r.toClause.Horn pol)
    (hne : (Rule.family T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) {r | r ∈ Rs}).Nonempty)
    {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign ℕ) :
    (∀ J ∈ Rule.family T.toInterp (fun r es => es ∈ lo r) (fun r es => es ∈ up r) {r | r ∈ Rs}, sat J ρ φ) ↔
      φ.eval (Clause.propagateTable T lo up pol (Rs.map Rule.toClause)) ρ = true := by
  have e : Rule.toClause '' {r | r ∈ Rs} = {c | c ∈ Rs.map Rule.toClause} := by ext; simp
  rw [Rule.family_eq_clauses, e] at hne ⊢
  exact Clause.forall_iff_eval (List.forall_mem_map.2 hH) hne ho ρ

theorem Rule.propagate_iff_closure {E : Type} [DecidableEq E] (lo up : σ.rel → List E → Bool) (Rs : List (Rule σ E))
    (r : σ.rel) (es : List E) :
    Clause.propagate lo up (fun _ => true) (Rs.map Rule.toClause) r es = true ↔
      Rule.closure {ρ | ρ ∈ Rs} (fun r es => lo r es = true) r es := by
  let b : Interp σ E := ⟨fun _ => Set.univ, fun _ => none, fun _ _ => False⟩
  have hH : ∀ c ∈ Rs.map Rule.toClause, c.Horn fun _ => true :=
    List.forall_mem_map.2 fun ρ _ => Rule.horn_toClause ⟨rfl, fun _ _ => rfl⟩
  have e : {c | c ∈ Rs.map Rule.toClause} = Rule.toClause '' {ρ | ρ ∈ Rs} := by ext; simp
  have hne : (Rule.family b (fun r es => lo r es = true) (fun _ _ => (true : Bool) = true) {ρ | ρ ∈ Rs}).Nonempty :=
    Rule.guard_iff_nonempty.1 fun _ _ _ => rfl
  -- propagation from the positive start does not read the possible tuples, so all may be taken possible
  have h := Clause.propagate_eq_meet (base := b) (lo := lo) (up := fun _ _ => true) hH
    (by rw [e, ← Rule.family_eq_clauses]; exact hne)
  rw [e, ← Rule.family_eq_clauses] at h
  refine (show _ ↔ _ from iff_of_eq (congrFun₂ (congrArg Interp.holds h) r es)).trans
    ⟨fun h => ?_, fun h J hJ => h _ hJ.2 hJ.1.2.2.1⟩
  exact h { b with holds := Rule.closure {ρ | ρ ∈ Rs} fun r es => lo r es = true }
    ⟨⟨rfl, rfl, fun _ _ h _ _ hl => hl _ _ h, fun _ _ _ => rfl⟩, Rule.closure_closed⟩

end Cascade.Language
