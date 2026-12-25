import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Entry ledgers at bounded depth

The status of a clause after a word of operations has a closed form in which their order is irrelevant
(`foldl_stepAt_closed`).  Two ledgers have the same contents in force after every word of at most `h` operations exactly
when the same contents can be put in force by withdrawing and accepting in at most `h` documents counted together
(`futUpTo_iff`); at all depths together this is equality of status (`forall_futUpTo_iff`).  Two ledgers can agree at
depth 1 and differ at depth 2 (`depth_example`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

deriving instance DecidableEq for Op

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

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

omit [DecidableEq P] [DecidableEq D] in
theorem exists_word (W : Finset D) (A : Finset (P × D)) : ∃ w : List (Op P D),
    w.length = W.card + A.card ∧ (∀ d, Op.withdraw d ∈ w ↔ d ∈ W) ∧
      ∀ k : P × D, Op.accept k.1 k.2 ∈ w ↔ k ∈ A :=
  ⟨W.toList.map .withdraw ++ A.toList.map fun k => .accept k.1 k.2, by simp, by simp, by simp⟩

omit [DecidableEq P] [DecidableEq D] in
theorem card_add_card_le_length {w : List (Op P D)} {W : Finset D} {A : Finset (P × D)}
    (hW : ∀ d ∈ W, Op.withdraw d ∈ w) (hA : ∀ k ∈ A, Op.accept k.1 k.2 ∈ w) :
    W.card + A.card ≤ w.length := by
  have hn : (W.toList.map Op.withdraw ++ A.toList.map fun k : P × D => Op.accept k.1 k.2).Nodup := by
    refine List.nodup_append'.2 ⟨W.nodup_toList.map fun _ _ h => Op.withdraw.inj h,
      A.nodup_toList.map fun _ _ h => Prod.ext (Op.accept.inj h).1 (Op.accept.inj h).2, ?_⟩
    simp [List.disjoint_left]
  have hs : (W.toList.map Op.withdraw ++ A.toList.map fun k : P × D => Op.accept k.1 k.2) ⊆ w := by
    intro o ho
    simp only [List.mem_append, List.mem_map, Finset.mem_toList] at ho
    rcases ho with ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩
    exacts [hW d hd, hA k hk]
  simpa using (hn.subperm hs).length_le

theorem futUpTo_iff (h : ℕ) (S S' : State P D) :
    FutUpTo h S S' ↔
      ∀ p (W A : Finset D), W.card + A.card ≤ h →
        (reach S p (W : Set D) (A : Set D) ↔ reach S' p (W : Set D) (A : Set D)) := by
  constructor
  · intro hS p W A hc
    obtain ⟨w, hl, hW, hA⟩ := exists_word W (A.map ⟨(p, ·), Prod.mk_right_injective p⟩)
    have := Set.ext_iff.1 (hS w (by simpa [hl] using hc)) p
    rwa [mem_inForce_runOps, mem_inForce_runOps, show {d | Op.withdraw d ∈ w} = (W : Set D) from Set.ext hW,
      show {d | Op.accept p d ∈ w} = (A : Set D) from Set.ext fun d => (hA (p, d)).trans (by simp)] at this
  · intro hS w hw
    ext p
    let W := (w.filterMap fun | .withdraw d => some d | .accept _ _ => none).toFinset
    let A := (w.filterMap fun | .withdraw _ => none | .accept q d => if q = p then some d else none).toFinset
    have hW (d : D) : d ∈ W ↔ Op.withdraw d ∈ w := by
      simp only [W, List.mem_toFinset, List.mem_filterMap]
      exact ⟨fun ⟨o, ho, e⟩ => by cases o <;> simp_all, fun h => ⟨_, h, rfl⟩⟩
    have hA (d : D) : d ∈ A ↔ Op.accept p d ∈ w := by
      simp only [A, List.mem_toFinset, List.mem_filterMap]
      exact ⟨fun ⟨o, ho, e⟩ => by cases o <;> simp_all, fun h => ⟨_, h, by simp⟩⟩
    have hc := card_add_card_le_length (A := A.map ⟨(p, ·), Prod.mk_right_injective p⟩) (fun d => (hW d).1)
      (by simpa using fun d => (hA d).1)
    rw [mem_inForce_runOps, mem_inForce_runOps, ← show (W : Set D) = {d | Op.withdraw d ∈ w} from Set.ext hW,
      ← show (A : Set D) = {d | Op.accept p d ∈ w} from Set.ext hA]
    exact hS p W A (by simpa using hc.trans hw)

theorem forall_futUpTo_iff (S S' : State P D) :
    (∀ h, FutUpTo h S S') ↔ status S = status S' := by
  rw [← fut_iff]
  constructor
  · intro H w _; exact H w.length w le_rfl
  · intro H h w _; exact H w (fun _ _ => trivial)

/-- One content, accepted in documents 0 and 1. -/
def depS : State Unit (Fin 3) := [⟨(), 0, true⟩, ⟨(), 1, true⟩]
/-- One content, accepted in documents 0, 1 and 2. -/
def depS' : State Unit (Fin 3) := [⟨(), 0, true⟩, ⟨(), 1, true⟩, ⟨(), 2, true⟩]

theorem depth_example : FutUpTo 1 depS depS' ∧ ¬ FutUpTo 2 depS depS' := by
  simp only [futUpTo_iff, reach, Finset.mem_coe, Unique.forall_iff]
  exact ⟨by decide, by decide⟩

end Cascade.Withdrawal.Ledgers.EntryLedger
