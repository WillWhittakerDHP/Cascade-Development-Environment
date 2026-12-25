import CascadeMemory.Inquiry.Revision.AdmissionOrder

/-!
# Later entries in a list read by its last entry

Cut by date of admission at `τ ≤ τ'`, a list splits into the entries admitted by `τ` followed by those admitted after
`τ` and by `τ'` exactly when none of the latter is listed before one of the former (`window_split_iff`).
A list in the order of admission splits so (`window_split_of_pairwise`), and every list does up to order
(`window_split_perm`).

In a bitemporal log with no law linking the dates, further entries leave the answer about a date alone if none of them
admitted by the cut is about that date, whether or not anything is recorded about it (`field_append_of_ne`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

open Cascade.Answer

theorem window_split_iff {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') (l : List E) :
    l.filter (adm · ≤ τ') = l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ') ↔
      l.Pairwise fun x y => adm y ≤ τ → ¬ (τ < adm x ∧ adm x ≤ τ') := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons, ← ih]
    by_cases h1 : adm a ≤ τ
    · simp [h1, h1.trans h, h1.not_gt]
    · by_cases h2 : adm a ≤ τ'
      · have e : (a :: l).filter (adm · ≤ τ) = l.filter (adm · ≤ τ) := by simp [h1]
        have e' : (∀ y ∈ l, adm y ≤ τ → ¬ (τ < adm a ∧ adm a ≤ τ')) ↔ l.filter (adm · ≤ τ) = [] := by
          simp [not_le.1 h1, h2]
        rw [e, e']
        cases hl : l.filter (adm · ≤ τ) with
        | nil => simp [not_le.1 h1, h2]
        | cons y ys =>
          have hy : adm y ≤ τ := by simpa using List.of_mem_filter (hl ▸ List.mem_cons_self : y ∈ l.filter (adm · ≤ τ))
          simp only [h2, decide_true, List.filter_cons_of_pos, List.cons_append, List.cons.injEq, reduceCtorEq,
            false_and, iff_false, not_and]
          rintro rfl; exact absurd hy h1
      · simp [h1, h2]

theorem window_split_of_pairwise {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') {l : List E}
    (hl : l.Pairwise fun x y => adm x ≤ adm y) :
    l.filter (adm · ≤ τ') = l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ') :=
  (window_split_iff adm h l).2 (hl.imp fun hxy hy hx => (hxy.trans hy).not_gt hx.1)

theorem window_split_perm {E T : Type} [LinearOrder T] (adm : E → T) {τ τ' : T} (h : τ ≤ τ') (l : List E) :
    (l.filter (adm · ≤ τ')).Perm (l.filter (adm · ≤ τ) ++ l.filter (fun e => τ < adm e ∧ adm e ≤ τ')) := by
  have := (List.filter_append_perm (adm · ≤ τ) (l.filter (adm · ≤ τ'))).symm
  simp only [List.filter_filter] at this
  convert this using 3 <;> ext e <;> grind

theorem field_append_of_ne (k : ℕ) (log more : List Entry) (v : Fin 2) (h : ∀ e ∈ more, e.stage ≤ k → e.vt ≠ v) :
    Field (fam k (log ++ more)) (fun g => g v) = Field (fam k log) (fun g => g v) := by
  have key (l : List Entry) : Field (fam k l) (fun g => g v) = {b | ∀ b', current k l v = some b' → b = b'} := by
    ext b
    refine ⟨fun ⟨g, hg, e⟩ b' hb => e ▸ hg v b' hb, fun hb =>
      ⟨Function.update (fun u => (current k l u).getD false) v b, fun u b' hu => ?_, by simp⟩⟩
    by_cases e : u = v
    · subst e; simpa using hb b' hu
    · simp [e, hu]
  rw [key, key, current_append_of_ne k log more v h]

end Cascade.Inquiry.Revision.Bitemporal
