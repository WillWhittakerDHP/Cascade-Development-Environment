import CascadeMemory.Reports.FaultLedger.Ledger

/-!
# Effects of the order of arrival in an inquiry

Reports arrive one at a time.  What has arrived may decide

* which act is performed next (`next`), and the act may disturb what later acts read (`eff`);
* under which law a reading is filed (`law`);
* how a report is filed (`rep`): with which source it is labelled, and by which histories it is violated.

`entries` runs the inquiry and `file` gives the labelled reports and readings for the fault ledger.

* When reports and readings are filed in a way that ignores the order, two arrival orders of the same reports give the
  same ledger if the same acts were performed with the same results (`ledger_eq_of_performed_perm`), and so the same
  best explanations and answers after any further reports (`future_of_ledger_eq`).
* If a source is charged at a history under one order and not under the other (`exists_cause_of_charge`), then a report
  that charged it is given another source, or is not violated there, under the other order; or a reading that charged it
  is missing under the other order, or is filed there under a law that agrees with it.  Ledgers are equal exactly when
  the charges are (`OrderEffects.ledger_eq_iff_violSrc_eq`).
* In an inquiry without acts, suppose that each report has a fixed price whatever its label.  For each rule of labelling
  that depends on the order there is one that keeps the labels fixed and lets some reports not count as violated, with
  the same costs after every list of distinct reports (`exists_conflict_rule_of_labels`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.ArrivalEffects

variable {X E Y W H σ : Type*} (next : List X → Option E) (read : E → W → Y) (eff : E → W → W)

/-- The inquiry from the physical state `w`, after the arrivals `p`: each arrival with those before it, and the act it
led to, if any, with its result. -/
def entries : W → List X → List X → List (List X × X × Option (E × Y))
  | _, _, [] => []
  | w, p, x :: l => (p, x, (next (p ++ [x])).map fun e => (e, read e w)) ::
      entries ((next (p ++ [x])).elim w (eff · w)) (p ++ [x]) l

/-- The acts performed, with their results. -/
def performed (w : W) (p l : List X) : List (E × Y) := (entries next read eff w p l).filterMap (·.2.2)

variable [DecidableEq Y] (reader : E → σ)

/-- A reading filed under the law `θ` is violated by the histories in which `θ` gives another result. -/
def filed (θ : E → H → Y) (q : E × Y) : LReport H σ := ⟨reader q.1, fun h => θ q.1 h != q.2⟩

/-- The file of the inquiry, when the filing of a report and the law for a reading may depend on what has arrived. -/
def file (rep : List X → X → LReport H σ) (law : List X → E → H → Y) (w : W) (p l : List X) : List (LReport H σ) :=
  (entries next read eff w p l).flatMap fun a =>
    rep a.1 a.2.1 :: (a.2.2.map (filed reader (law (a.1 ++ [a.2.1])))).toList

theorem ledger_eq_of_performed_perm [DecidableEq σ] (b : H → ℕ) (cost : σ → ℕ) (s : X → LReport H σ) (θ : E → H → Y)
    (w : W) {l l' : List X} (hl : l.Perm l')
    (hp : (performed next read eff w [] l).Perm (performed next read eff w [] l')) :
    ledger b cost (file next read eff reader (fun _ => s) (fun _ => θ) w [] l) =
      ledger b cost (file next read eff reader (fun _ => s) (fun _ => θ) w [] l') := by
  have key (l : List X) : ∀ w p, (file next read eff reader (fun _ => s) (fun _ => θ) w p l).Perm
      (l.map s ++ (performed next read eff w p l).map (filed reader θ)) := by
    induction l with
    | nil => exact fun _ _ => .refl _
    | cons x l ih =>
      intro w p
      have := ih ((next (p ++ [x])).elim w (eff · w)) (p ++ [x])
      simp only [file, performed, entries, List.flatMap_cons, List.map_cons, List.cons_append] at this ⊢
      refine .cons _ ?_
      revert this
      cases next (p ++ [x]) with
      | none => exact fun this => by simpa using this
      | some e => exact fun this => by simpa using (this.cons _).trans List.perm_middle.symm
  exact ledger_perm b cost ((key l w []).trans (((hl.map _).append (hp.map _)).trans (key l' w []).symm))

theorem exists_cause_of_charge [DecidableEq σ] (rep : List X → X → LReport H σ) (law : List X → E → H → Y) (w : W)
    {l l' : List X} (hl : l.Perm l') {s : σ} {h : H} (hs : s ∈ violSrc (file next read eff reader rep law w [] l) h)
    (hs' : s ∉ violSrc (file next read eff reader rep law w [] l') h) :
    (∃ a ∈ entries next read eff w [] l, (rep a.1 a.2.1).src = s ∧ (rep a.1 a.2.1).viol h = true ∧
      ∃ a' ∈ entries next read eff w [] l', a'.2.1 = a.2.1 ∧
        ((rep a'.1 a.2.1).src ≠ s ∨ (rep a'.1 a.2.1).viol h = false)) ∨
    ∃ a ∈ entries next read eff w [] l, ∃ q ∈ a.2.2, reader q.1 = s ∧ law (a.1 ++ [a.2.1]) q.1 h ≠ q.2 ∧
      (q ∉ performed next read eff w [] l' ∨
        ∃ a' ∈ entries next read eff w [] l', q ∈ a'.2.2 ∧ law (a'.1 ++ [a'.2.1]) q.1 h = q.2) := by
  have mem (l : List X) : s ∈ violSrc (file next read eff reader rep law w [] l) h ↔
      ∃ a ∈ entries next read eff w [] l, ((rep a.1 a.2.1).src = s ∧ (rep a.1 a.2.1).viol h = true) ∨
        ∃ q ∈ a.2.2, reader q.1 = s ∧ law (a.1 ++ [a.2.1]) q.1 h ≠ q.2 := by
    simp only [violSrc, file, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_cons,
      Option.mem_toList, Option.mem_def, Option.map_eq_some_iff]
    constructor
    · rintro ⟨r, ⟨⟨a, ha, rfl | ⟨q, hq, rfl⟩⟩, hv⟩, rfl⟩
      · exact ⟨a, ha, .inl ⟨rfl, hv⟩⟩
      · exact ⟨a, ha, .inr ⟨q, hq, rfl, by simpa [filed] using hv⟩⟩
    · rintro ⟨a, ha, ⟨h₁, h₂⟩ | ⟨q, hq, h₁, h₂⟩⟩
      · exact ⟨_, ⟨⟨a, ha, .inl rfl⟩, h₂⟩, h₁⟩
      · exact ⟨_, ⟨⟨a, ha, .inr ⟨q, hq, rfl⟩⟩, by simpa [filed] using h₂⟩, h₁⟩
  have arr (l : List X) : ∀ w p, (entries next read eff w p l).map (·.2.1) = l := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons x l ih => exact fun w p => by simp only [entries, List.map_cons, ih]
  rw [mem] at hs hs'
  push Not at hs'
  obtain ⟨a, ha, ⟨h₁, h₂⟩ | ⟨q, hq, h₁, h₂⟩⟩ := hs
  · have m : a.2.1 ∈ (entries next read eff w [] l).map (·.2.1) := List.mem_map_of_mem ha
    have : a.2.1 ∈ (entries next read eff w [] l').map (·.2.1) := by
      rw [arr] at m ⊢
      exact hl.mem_iff.1 m
    obtain ⟨a', ha', e⟩ := List.mem_map.1 this
    refine .inl ⟨a, ha, h₁, h₂, a', ha', e, ?_⟩
    have := (hs' a' ha').1
    rw [e] at this
    by_cases c : (rep a'.1 a.2.1).src = s
    · exact .inr (by simpa using this c)
    · exact .inl c
  · refine .inr ⟨a, ha, q, hq, h₁, h₂, or_iff_not_imp_left.2 fun c => ?_⟩
    obtain ⟨a', ha', e⟩ := List.mem_filterMap.1 (not_not.1 c)
    exact ⟨a', ha', e, (hs' a' ha').2 q e h₁⟩

lemma file_snoc_of_no_act (rep : List X → X → LReport H σ) (law : List X → E → H → Y) (w : W) (x : X) (l p : List X) :
    file (fun _ => none) read eff reader rep law w p (l ++ [x]) =
      file (fun _ => none) read eff reader rep law w p l ++ [rep (p ++ l) x] := by
  induction l generalizing p with
  | nil => simp [file, entries]
  | cons y l ih =>
    have := ih (p ++ [y])
    simp only [file, entries, List.cons_append, List.flatMap_cons, Option.map_none, Option.elim_none] at this ⊢
    rw [this, List.append_assoc p]
    rfl

lemma violSrc_snoc [DecidableEq σ] (xs : List (LReport H σ)) (r : LReport H σ) (h : H) :
    violSrc (xs ++ [r]) h = if r.viol h then insert r.src (violSrc xs h) else violSrc xs h := by
  rw [violSrc_append, Finset.union_comm]
  by_cases c : r.viol h <;> simp [violSrc, c]

theorem exists_conflict_rule_of_labels {E' Y' W' : Type*} [DecidableEq Y'] [DecidableEq X] [DecidableEq σ]
    (read' : E' → W' → Y') (eff' : E' → W' → W') (reader' : E' → X) (law : List X → E → H → Y)
    (law' : List X → E' → H → Y') (w : W) (w' : W') (b : H → ℕ) (cost : σ → ℕ) (price : X → ℕ)
    (rep : List X → X → LReport H σ) (hc : ∀ p x, cost (rep p x).src = price x) :
    ∃ viol : List X → X → H → Bool, (∀ p x h, viol p x h = true → (rep p x).viol h = true) ∧ ∀ l : List X, l.Nodup →
      pcost b cost (file (fun _ => none) read eff reader rep law w [] l) =
        pcost b price (file (fun _ => none) read' eff' reader' (fun p x => ⟨x, viol p x⟩) law' w' [] l) := by
  let F := file (fun _ => none) read eff reader rep law w []
  refine ⟨fun p x h => (rep p x).viol h && decide ((rep p x).src ∉ violSrc (F p) h),
    fun _ _ _ e => (Bool.and_eq_true _ _ ▸ e).1, fun l hl => funext fun h => ?_⟩
  let G := file (fun _ => none) read' eff' reader'
    (fun p x => ⟨x, fun h => (rep p x).viol h && decide ((rep p x).src ∉ violSrc (F p) h)⟩) law' w' []
  suffices pcost b cost (F l) h = pcost b price (G l) h ∧ violSrc (G l) h ⊆ l.toFinset from this.1
  induction l using List.reverseRecOn with
  | nil => simp [F, G, file, entries, pcost, violSrc]
  | append_singleton l x ih =>
    obtain ⟨hl, -, hx⟩ := List.nodup_append.1 hl
    obtain ⟨ih, hsub⟩ := ih hl
    have hx : x ∉ l := fun m => hx x m x (by simp) rfl
    simp only [pcost, Nat.add_left_cancel_iff, F, G] at ih hsub ⊢
    rw [file_snoc_of_no_act, file_snoc_of_no_act, violSrc_snoc, violSrc_snoc]
    simp only [List.nil_append, Bool.and_eq_true, decide_eq_true_eq, List.toFinset_append]
    by_cases c : (rep l x).viol h
    · by_cases d : (rep l x).src ∈ violSrc (F l) h
      · have d' : (rep l x).src ∈ violSrc (file (fun _ => none) read eff reader rep law w [] l) h := d
        simp only [c, d', if_true, not_true, and_false, if_false, Finset.insert_eq_of_mem]
        exact ⟨ih, hsub.trans Finset.subset_union_left⟩
      · have d' : (rep l x).src ∉ violSrc (file (fun _ => none) read eff reader rep law w [] l) h := d
        simp only [c, d', if_true, not_false_eq_true, and_self]
        rw [Finset.sum_insert d', Finset.sum_insert fun m => hx (List.mem_toFinset.1 (hsub m)), ih, hc]
        exact ⟨rfl, Finset.insert_subset (by simp) (hsub.trans Finset.subset_union_left)⟩
    · simp only [c, false_and, if_false, Bool.false_eq_true]
      exact ⟨ih, hsub.trans Finset.subset_union_left⟩

end Cascade.Reports.FaultLedger.ArrivalEffects
