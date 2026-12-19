import Research.EntryLedger

/-!
# Entry ledgers at bounded depth

Commission B015 (formalizer-1). Agreement of the in-force record after every word of at most `h`
operations, characterized through a closed form of the status after a word.
-/

set_option linter.unusedSectionVars false

namespace EntryLedger

deriving instance DecidableEq for Op

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

/-- Closed form of one pair's status after a word: withdrawn if `d` is ever withdrawn; otherwise
accepted if it was present and `(p,d)` is ever accepted; otherwise unchanged. Order is irrelevant. -/
theorem foldl_stepAt_closed (p : P) (d : D) (w : List (Op P D)) (s : Status) :
    w.foldl (fun s o => stepAt o p d s) s =
      if Op.withdraw d ∈ w then .absent
      else if Op.accept p d ∈ w ∧ s ≠ .absent then .accepted else s := by
  induction w generalizing s with
  | nil => simp
  | cons o w ih =>
    rw [List.foldl_cons, ih]
    cases o with
    | withdraw d0 =>
      by_cases hd : d = d0
      · subst hd; simp [stepAt]
      · have hne : Op.withdraw (P := P) d ≠ Op.withdraw d0 := fun h => hd (Op.withdraw.inj h)
        simp only [stepAt, hd, if_false, List.mem_cons, hne, false_or, reduceCtorEq]
    | accept p0 d0 =>
      by_cases hpd : p = p0 ∧ d = d0
      · obtain ⟨rfl, rfl⟩ := hpd
        cases s <;> simp [stepAt]
      · have hne : Op.accept p d ≠ Op.accept p0 d0 := fun h => by
          injection h with h1 h2; exact hpd ⟨h1, h2⟩
        simp only [stepAt, hpd, if_false, List.mem_cons, hne, false_or, reduceCtorEq]

theorem status_runOps_closed (S : State P D) (w : List (Op P D)) (p : P) (d : D) :
    status (runOps act S w) p d =
      if Op.withdraw d ∈ w then .absent
      else if Op.accept p d ∈ w ∧ status S p d ≠ .absent then .accepted else status S p d := by
  rw [status_runOps, foldl_stepAt_closed]

/-- `p` can be put in force by withdrawing the documents in `W` and accepting `p` in those of `A`. -/
def reach (S : State P D) (p : P) (W A : Set D) : Prop :=
  ∃ d, d ∉ W ∧ (status S p d = .accepted ∨ (status S p d = .recorded ∧ d ∈ A))

/-- Documents withdrawn in a word. -/
def wdocs : List (Op P D) → List D
  | [] => []
  | .withdraw d :: w => d :: wdocs w
  | .accept _ _ :: w => wdocs w

/-- Documents in which `p` is accepted in a word. -/
def adocs (p : P) : List (Op P D) → List D
  | [] => []
  | .withdraw _ :: w => adocs p w
  | .accept p' d :: w => if p' = p then d :: adocs p w else adocs p w

theorem mem_wdocs (w : List (Op P D)) (d : D) : d ∈ wdocs w ↔ Op.withdraw d ∈ w := by
  induction w with
  | nil => simp [wdocs]
  | cons o w ih =>
    cases o with
    | withdraw d0 => simp [wdocs, ih]
    | accept p0 d0 => simp [wdocs, ih]

theorem mem_adocs (p : P) (w : List (Op P D)) (d : D) : d ∈ adocs p w ↔ Op.accept p d ∈ w := by
  induction w with
  | nil => simp [adocs]
  | cons o w ih =>
    cases o with
    | withdraw d0 => simp [adocs, ih]
    | accept p0 d0 =>
      by_cases h : p0 = p
      · subst h; simp [adocs, ih]
      · simp [adocs, h, ih, Ne.symm h]

theorem length_wdocs_adocs (p : P) (w : List (Op P D)) :
    (wdocs w).length + (adocs p w).length ≤ w.length := by
  induction w with
  | nil => simp [wdocs, adocs]
  | cons o w ih =>
    cases o with
    | withdraw d0 => simp only [wdocs, adocs, List.length_cons]; omega
    | accept p0 d0 =>
      simp only [wdocs, adocs, List.length_cons]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

/-- Closed form of the in-force record after a word. -/
theorem mem_inForce_runOps (S : State P D) (w : List (Op P D)) (p : P) :
    p ∈ inForce (runOps act S w) ↔
      reach S p {d | Op.withdraw d ∈ w} {d | Op.accept p d ∈ w} := by
  rw [mem_inForce_iff_status, reach]
  apply exists_congr
  intro d
  rw [status_runOps_closed]
  simp only [Set.mem_ofPred_eq]
  by_cases h1 : Op.withdraw d ∈ w
  · simp [h1]
  · by_cases h2 : Op.accept p d ∈ w
    · cases hs : status S p d <;> simp [h1, h2]
    · cases hs : status S p d <;> simp [h1, h2]

/-- Agreement of the in-force record after every word of at most `h` operations. -/
def FutUpTo (h : ℕ) (S S' : State P D) : Prop :=
  ∀ w : List (Op P D), w.length ≤ h → inForce (runOps act S w) = inForce (runOps act S' w)

/-- **Bounded depth.** Two ledgers agree after every word of at most `h` operations iff, for every
content `p` and every choice of `W` documents to withdraw and `A` documents in which to accept `p`
with `|W| + |A| ≤ h`, the content `p` can be put in force in the one exactly when in the other. -/
theorem futUpTo_iff (h : ℕ) (S S' : State P D) :
    FutUpTo h S S' ↔
      ∀ p (W A : Finset D), W.card + A.card ≤ h →
        (reach S p (W : Set D) (A : Set D) ↔ reach S' p (W : Set D) (A : Set D)) := by
  constructor
  · intro hS p W A hc
    let w : List (Op P D) := W.toList.map Op.withdraw ++ A.toList.map (Op.accept p)
    have hlen : w.length ≤ h := by simp [w, hc]
    have hW : {d | Op.withdraw d ∈ w} = (W : Set D) := by
      ext d; simp [w]
    have hA : {d | Op.accept p d ∈ w} = (A : Set D) := by
      ext d; simp [w]
    have := Set.ext_iff.1 (hS w hlen) p
    rwa [mem_inForce_runOps, mem_inForce_runOps, hW, hA] at this
  · intro hS w hw
    ext p
    have hc := length_wdocs_adocs p w
    have hW : {d | Op.withdraw d ∈ w} = (((wdocs w).toFinset : Finset D) : Set D) := by
      ext d; simp [mem_wdocs]
    have hA : {d | Op.accept p d ∈ w} = (((adocs p w).toFinset : Finset D) : Set D) := by
      ext d; simp [mem_adocs]
    rw [mem_inForce_runOps, mem_inForce_runOps, hW, hA]
    apply hS
    have := List.toFinset_card_le (wdocs w)
    have := List.toFinset_card_le (adocs p w)
    omega

/-- All depths together recover T1. -/
theorem forall_futUpTo_iff (S S' : State P D) :
    (∀ h, FutUpTo h S S') ↔ status S = status S' := by
  rw [← fut_iff]
  constructor
  · intro H w _; exact H w.length w le_rfl
  · intro H h w _; exact H w (fun _ _ => trivial)

/-- Depth is a real resource: `p` accepted in documents 0 and 1, versus in 0, 1 and 2. They agree
after any single operation but are separated by two withdrawals. -/
def depS : State Unit (Fin 3) := [⟨(), 0, true⟩, ⟨(), 1, true⟩]
def depS' : State Unit (Fin 3) := [⟨(), 0, true⟩, ⟨(), 1, true⟩, ⟨(), 2, true⟩]

theorem depth_example : FutUpTo 1 depS depS' ∧ ¬ FutUpTo 2 depS depS' := by
  constructor
  · rw [futUpTo_iff]
    intro p W A hc
    have hW : W.card ≤ 1 := by omega
    -- some document among 0, 1 survives a single withdrawal, in both ledgers
    have key : ∀ S : State Unit (Fin 3), (∀ d : Fin 3, d.val < 2 → status S () d = .accepted) →
        reach S p (W : Set (Fin 3)) (A : Set (Fin 3)) := by
      intro S hS
      by_cases h0 : (0 : Fin 3) ∈ W
      · have h1 : (1 : Fin 3) ∉ W := by
          intro h1
          have : ({0, 1} : Finset (Fin 3)) ⊆ W := by
            intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          simp at this; omega
        exact ⟨1, h1, Or.inl (hS 1 (by decide))⟩
      · exact ⟨0, h0, Or.inl (hS 0 (by decide))⟩
    have r1 := key depS (by
      intro d hd; fin_cases d
      · decide
      · decide
      · exact absurd hd (by decide))
    have r2 := key depS' (by
      intro d hd; fin_cases d
      · decide
      · decide
      · exact absurd hd (by decide))
    exact ⟨fun _ => r2, fun _ => r1⟩
  · intro h
    have := Set.ext_iff.1 (h [.withdraw 0, .withdraw 1] (by decide)) ()
    rw [mem_inForce_iff, mem_inForce_iff] at this
    have h2 : ∃ d, (⟨(), d, true⟩ : Entry Unit (Fin 3)) ∈ runOps act depS' [.withdraw 0, .withdraw 1] :=
      ⟨2, by decide⟩
    obtain ⟨d, hd⟩ := this.2 h2
    revert hd; fin_cases d <;> decide

#print axioms futUpTo_iff
#print axioms forall_futUpTo_iff
#print axioms mem_inForce_runOps
#print axioms depth_example

end EntryLedger
