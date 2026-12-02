/-!
# BookIII.Source.G47Partition — the order-type partition of valid time from Generalization 47, verbatim

Historical source, not new mathematics.  Every declaration below is copied byte for byte from the working
version of the Generalization 47 return (`history/asi/returns/Generalization/47/working/Preservation/Attributed/
G47/Partition.lean`, sections 1 and 4).  That module imports `Preservation.Attributed.G35.FixedRecord` and, through
it, the attributed-record tree and the pre-assembly `Cascade` monolith; the declarations selected here use none of
it — they are statements about lists of natural numbers.  The parts of `Partition.lean` that do depend on that
tree (sections 2, 3, 5 and 6: the evaluator's invariance, the menu certificate and the partition record) are
NOT carried; `BookIII.Records.Partition` says which of their conclusions are re-proved for the constraint
recorder and under what premise.

`tools/excerpt.py check` verifies the byte identity of every excerpt.
-/

set_option autoImplicit false

namespace Preservation.Attributed.G47.Part

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide  (source lines 84-85)
/-- `w` and `w'` lie on the same side of every breakpoint (strictly above it, on it, or strictly below it). -/
def SameSide (B : List Nat) (w w' : Nat) : Prop := ∀ b ∈ B, (b < w ↔ b < w') ∧ (b = w ↔ b = w')
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.refl  (source lines 87-87)
theorem SameSide.refl (B : List Nat) (w : Nat) : SameSide B w w := fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.symm  (source lines 89-90)
theorem SameSide.symm {B : List Nat} {w w' : Nat} (h : SameSide B w w') : SameSide B w' w :=
  fun b hb => ⟨(h b hb).1.symm, (h b hb).2.symm⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.trans  (source lines 92-93)
theorem SameSide.trans {B : List Nat} {w w' w'' : Nat} (h : SameSide B w w') (h' : SameSide B w' w'') : SameSide B w w'' :=
  fun b hb => ⟨(h b hb).1.trans (h' b hb).1, (h b hb).2.trans (h' b hb).2⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.mono  (source lines 95-96)
theorem SameSide.mono {B C : List Nat} {w w' : Nat} (h : SameSide B w w') (hC : ∀ b ∈ C, b ∈ B) : SameSide C w w' :=
  fun b hb => h b (hC b hb)
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.dlt  (source lines 98-100)
theorem SameSide.dlt {B : List Nat} {w w' : Nat} (h : SameSide B w w') {b : Nat} (hb : b ∈ B) :
    decide (b < w) = decide (b < w') := by
  rw [decide_eq_decide]; exact (h b hb).1
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.deq  (source lines 102-104)
theorem SameSide.deq {B : List Nat} {w w' : Nat} (h : SameSide B w w') {b : Nat} (hb : b ∈ B) :
    decide (b = w) = decide (b = w') := by
  rw [decide_eq_decide]; exact (h b hb).2
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.le  (source lines 106-117)
theorem SameSide.le {B : List Nat} {w w' : Nat} (h : SameSide B w w') {b : Nat} (hb : b ∈ B) : b ≤ w ↔ b ≤ w' := by
  have h1 := (h b hb).1
  have h2 := (h b hb).2
  constructor
  · intro hl
    rcases Nat.lt_or_eq_of_le hl with hl | hl
    · exact Nat.le_of_lt (h1.mp hl)
    · exact Nat.le_of_eq (h2.mp hl)
  · intro hl
    rcases Nat.lt_or_eq_of_le hl with hl | hl
    · exact Nat.le_of_lt (h1.mpr hl)
    · exact Nat.le_of_eq (h2.mpr hl)
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.dle  (source lines 119-121)
theorem SameSide.dle {B : List Nat} {w w' : Nat} (h : SameSide B w w') {b : Nat} (hb : b ∈ B) :
    decide (b ≤ w) = decide (b ≤ w') := by
  rw [decide_eq_decide]; exact h.le hb
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: SameSide.dne  (source lines 123-125)
theorem SameSide.dne {B : List Nat} {w w' : Nat} (h : SameSide B w w') {b : Nat} (hb : b ∈ B) :
    decide (b ≠ w) = decide (b ≠ w') := by
  rw [decide_eq_decide]; exact not_congr (h b hb).2
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: sameSideB  (source lines 127-129)
/-- A decidable form of `SameSide` (the certificate check). -/
def sameSideB (B : List Nat) (w w' : Nat) : Bool :=
  B.all (fun b => decide (b < w) == decide (b < w') && decide (b = w) == decide (b = w'))
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: sameSideB_sound  (source lines 131-137)
theorem sameSideB_sound {B : List Nat} {w w' : Nat} (h : sameSideB B w w' = true) : SameSide B w w' := by
  intro b hb
  unfold sameSideB at h
  rw [List.all_eq_true] at h
  have hb' := h b hb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hb'
  exact hb'
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: below  (source lines 393-395)
/-- The largest breakpoint strictly below `w`, if any. -/
def below (B : List Nat) (w : Nat) : Option Nat :=
  B.foldr (fun b acc => if b < w then some (match acc with | some m => max m b | none => b) else acc) none
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: below_some  (source lines 397-449)
theorem below_some : ∀ (B : List Nat) (w m : Nat), below B w = some m → m ∈ B ∧ m < w ∧ ∀ b ∈ B, b < w → b ≤ m
  | [], _, _, h => by simp [below] at h
  | b :: B, w, m, h => by
    unfold below at h
    simp only [List.foldr_cons] at h
    have ih := below_some B w
    change (if b < w then some (match below B w with | some m => max m b | none => b) else below B w) = some m at h
    by_cases hb : b < w
    · rw [if_pos hb] at h
      cases hB : below B w with
      | none =>
        rw [hB] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, hb, ?_⟩
        intro x hx hxw
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact absurd hxw (below_none B w hB x hx)
      | some m' =>
        rw [hB] at h
        simp only [Option.some.injEq] at h
        obtain ⟨hm', hm'w, hmax⟩ := ih m' hB
        subst h
        refine ⟨?_, ?_, ?_⟩
        · rcases Nat.le_total m' b with hle | hle
          · rw [Nat.max_eq_right hle]; exact List.mem_cons_self
          · rw [Nat.max_eq_left hle]; exact List.mem_cons_of_mem _ hm'
        · exact Nat.max_lt.mpr ⟨hm'w, hb⟩
        · intro x hx hxw
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_max_right _ _
          · exact Nat.le_trans (hmax x hx hxw) (Nat.le_max_left _ _)
    · rw [if_neg hb] at h
      obtain ⟨hm, hmw, hmax⟩ := ih m h
      refine ⟨List.mem_cons_of_mem _ hm, hmw, ?_⟩
      intro x hx hxw
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxw hb
      · exact hmax x hx hxw
where
  below_none : ∀ (B : List Nat) (w : Nat), below B w = none → ∀ b ∈ B, ¬ b < w
    | [], _, _, _, hb => by simp at hb
    | b :: B, w, h, x, hx => by
      unfold below at h
      simp only [List.foldr_cons] at h
      change (if b < w then some (match below B w with | some m => max m b | none => b) else below B w) = none at h
      by_cases hb : b < w
      · rw [if_pos hb] at h; cases h
      · rw [if_neg hb] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact below_none B w h x hx
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: below_none'  (source lines 451-451)
theorem below_none' (B : List Nat) (w : Nat) (h : below B w = none) : ∀ b ∈ B, ¬ b < w := below_some.below_none B w h
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: below_congr  (source lines 453-465)
theorem below_congr : ∀ (B : List Nat) {w w' : Nat}, SameSide B w w' → below B w = below B w'
  | [], _, _, _ => rfl
  | b :: B, w, w', h => by
    unfold below
    simp only [List.foldr_cons]
    have ih := below_congr B (h.mono (fun x hx => List.mem_cons_of_mem _ hx))
    change (if b < w then some (match below B w with | some m => max m b | none => b) else below B w) =
      (if b < w' then some (match below B w' with | some m => max m b | none => b) else below B w')
    rw [ih]
    have := (h b List.mem_cons_self).1
    by_cases hb : b < w
    · rw [if_pos hb, if_pos (this.mp hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (this.mpr h'))]
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: rep  (source lines 467-469)
/-- The canonical representative of the class of `w` (relative to the breakpoints `B`). -/
def rep (B : List Nat) (w : Nat) : Nat :=
  if w ∈ B then w else match below B w with | some m => m + 1 | none => 0
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: reps  (source lines 471-472)
/-- The finite set of class representatives. -/
def reps (B : List Nat) : List Nat := 0 :: B ++ B.map (· + 1)
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: rep_mem_reps  (source lines 474-481)
theorem rep_mem_reps (B : List Nat) (w : Nat) : rep B w ∈ reps B := by
  unfold rep reps
  split
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by assumption))
  · cases hb : below B w with
    | none => exact List.mem_cons_self
    | some m =>
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, (below_some B w m hb).1, rfl⟩))
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: rep_sameSide  (source lines 483-508)
/-- **Every valid time is on the same side as its representative.** -/
theorem rep_sameSide (B : List Nat) (w : Nat) : SameSide B w (rep B w) := by
  unfold rep
  split
  · exact SameSide.refl B w
  · rename_i hw
    cases hb : below B w with
    | none =>
      show SameSide B w 0
      have hn := below_none' B w hb
      intro b hbB
      have h1 : ¬ b < w := hn b hbB
      refine ⟨⟨fun h => absurd h h1, fun h => absurd h (Nat.not_lt_zero _)⟩, ⟨fun h => absurd (h ▸ hbB) hw, fun h => ?_⟩⟩
      subst h
      have : w ≠ 0 := fun e => hw (e ▸ hbB)
      exact absurd (Nat.pos_of_ne_zero this) h1
    | some m =>
      show SameSide B w (m + 1)
      obtain ⟨hmB, hmw, hmax⟩ := below_some B w m hb
      intro b hbB
      refine ⟨⟨fun h => Nat.lt_succ_of_le (hmax b hbB h), fun h => Nat.lt_of_le_of_lt (Nat.le_of_lt_succ h) hmw⟩,
        ⟨fun h => absurd (h ▸ hbB) hw, fun h => ?_⟩⟩
      have : b ≤ w := h ▸ hmw
      rcases Nat.lt_or_eq_of_le this with hlt | heq
      · have := hmax b hbB hlt; omega
      · exact absurd (heq ▸ hbB) hw
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: rep_congr  (source lines 510-520)
/-- The representative is a class invariant. -/
theorem rep_congr (B : List Nat) {w w' : Nat} (h : SameSide B w w') : rep B w = rep B w' := by
  have hm : w ∈ B ↔ w' ∈ B := by
    constructor
    · intro hw; have := ((h w hw).2).mp rfl; exact this ▸ hw
    · intro hw; have := ((h w' hw).2).mpr rfl; exact this.symm ▸ hw
  by_cases hw : w ∈ B
  · have e : w = w' := ((h w hw).2).mp rfl
    subst e; rfl
  · unfold rep
    rw [if_neg hw, if_neg (fun h' => hw (hm.mpr h')), below_congr B h]
-- END EXCERPT

-- BEGIN EXCERPT asi/returns/Generalization/47/working/Preservation/Attributed/G47/Partition.lean :: rep_eq_iff  (source lines 522-530)
/-- **The classes are exactly the order-type classes.** -/
theorem rep_eq_iff (B : List Nat) (w w' : Nat) : rep B w = rep B w' ↔ SameSide B w w' := by
  constructor
  · intro e
    have h1 := rep_sameSide B w
    have h2 := (rep_sameSide B w').symm
    rw [e] at h1
    exact h1.trans h2
  · exact rep_congr B
-- END EXCERPT

end Preservation.Attributed.G47.Part
