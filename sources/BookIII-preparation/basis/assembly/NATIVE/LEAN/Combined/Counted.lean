import Combined.Semantics
import Ops.Link

/-!
# Combined.Counted — a counted construction of `T`, proved equal to the semantic filter

The construction is a **distance-round** construction over full edge scans (not a queue BFS with
constructed adjacency):

* a layer bitmap `A` advances by the counted `stepC` and `bOrC` of `Ops.Bitmap`;
* a distance array `D : Array (Option Nat)` records, for each blob, the first round at which it
  entered the layer (`none` = not reached), exactly mirroring `firstIdx`;
* the number of rounds is `R = min (ℓ - 1) n`: distances above `ℓ - 1` can never pass the test,
  and by the proved cap (`fwd_cap`, `back_cap`) no further blob is reached after `n` rounds;
* the final edge filter applies the safe comparison `okDist` (`a < ℓ && b ≤ (ℓ-1)-a`).

Results:

* `tconeC_eq` / `tconeLC_eq` — the counted output **equals** `tcone` as a list (proved directly
  against `tcone`; `Ops.coneBMC_eq`, which proves equality with `C`, is not used);
* `tconeC_work_le` — counted work `≤ 2·(n + 2 + R·(3n + 4|E| + 5)) + 7|E| + 2`, with
  `R = min (ℓ-1) n`; `tconeLC_work_le` adds the two seed bitmaps (`|S|`, `|T|`);
* `tconeC_work_le_n` — the same bound with `R ≤ n`: **independent of `ℓ`**;
* `distC_range` — every stored distance is `≤ R ≤ n`.  The combined length `a + 1 + b` (which
  can be `2n-1`) is never formed; the only arithmetic on `ℓ` is `ℓ - 1` and the guarded
  `(ℓ - 1) - a`.

The work model here is the declared one of `Ops.Costed`: the per-cell charge of `updDC` (`n + 1`)
and the per-edge charge of the final test (`6`) are annotations of the same kind as the `bOrC`
and `coneBMC` charges of `Ops`, stated here and checked by inspection.  Under the explicit
primitive model P of `Combined.CostP` these annotations are **not** upper bounds; the same
computation written in model P is `Combined.CostP.tconeP`, which returns the same list
(`tconeP_val`) and has a derived count (`tconeP_work_le`).
-/

namespace Combined
open Cascade Prep Reduce Ops Costed

/-! ## Distance arrays -/

/-- Read an optional distance (out of range reads `none`). -/
@[inline] def dget (D : Array (Option Nat)) (i : Nat) : Option Nat := D[i]?.getD none

theorem dget_ofFn (n : Nat) (f : Fin n → Option Nat) (j : Nat) :
    dget (Array.ofFn f) j = if h : j < n then f ⟨j, h⟩ else none := by
  unfold dget
  rw [Array.getElem?_ofFn]
  split <;> simp

theorem dget_ge {D : Array (Option Nat)} {j : Nat} (h : D.size ≤ j) : dget D j = none := by
  unfold dget; rw [Array.getElem?_eq_none h]; rfl

/-- Initial distances from a seed bitmap (charged `n + 1`). -/
def initDC (n : Nat) (A : BM) : Costed (Array (Option Nat)) :=
  ⟨Array.ofFn (n := n) (fun i => if bget A i.val then some 0 else none), n + 1⟩

/-- Record round `r` for every blob newly present in `A` (charged `n + 1`). -/
def updDC (n : Nat) (D : Array (Option Nat)) (A : BM) (r : Nat) : Costed (Array (Option Nat)) :=
  ⟨Array.ofFn (n := n) (fun i => match dget D i.val with
      | some k => some k
      | none => if bget A i.val then some r else none), n + 1⟩

section Generic
variable (n : Nat) (src' dst' : GEdge → Nat) (es : List GEdge)

/-- `fuel` distance rounds starting at round index `r`. -/
def distLoop : Nat → Nat → BM → Array (Option Nat) → Costed (Array (Option Nat))
  | 0, _, _, D => ⟨D, 1⟩
  | fuel + 1, r, A, D =>
    let A1 := stepC n src' dst' onTrue es A
    let A2 := bOrC n A A1.val
    let D2 := updDC n D A2.val (r + 1)
    let rest := distLoop fuel (r + 1) A2.val D2.val
    ⟨rest.val, A1.work + A2.work + D2.work + rest.work + 1⟩

/-- Distances (capped at `R` rounds) from a seed bitmap. -/
def distC (A : BM) (R : Nat) : Costed (Array (Option Nat)) :=
  let D0 := initDC n A
  let L := distLoop n src' dst' es R 0 A D0.val
  ⟨L.val, D0.work + L.work⟩

/-- A layer sequence advanced by the step relation `src' → dst'`. -/
def Layered (F : Nat → List (Fin n)) : Prop :=
  ∀ k (a : Fin n), a ∈ F (k + 1) ↔ a ∈ F k ∨ ∃ e ∈ es, dst' e = a.val ∧ ∃ m ∈ F k, src' e = m.val

/-- A bitmap agrees with a blob list. -/
def Agree (A : BM) (L : List (Fin n)) : Prop :=
  A.size = n ∧ ∀ j, bget A j = true ↔ ∃ a ∈ L, a.val = j

theorem round_agree {F : Nat → List (Fin n)} (hF : Layered n src' dst' es F) {k : Nat} {A : BM}
    (hA : Agree n A (F k)) :
    Agree n (bOrC n A (stepC n src' dst' onTrue es A).val).val (F (k + 1)) := by
  refine ⟨bOrC_size _ _ _, ?_⟩
  intro j
  rw [bOrC_get, stepC_get]
  constructor
  · rintro ⟨hj, h | ⟨_, e, he, _, hs, hd⟩⟩
    · obtain ⟨a, ha, rfl⟩ := (hA.2 j).mp h
      exact ⟨a, (hF k a).mpr (Or.inl ha), rfl⟩
    · obtain ⟨m, hm, hms⟩ := (hA.2 _).mp hs
      exact ⟨⟨j, hj⟩, (hF k ⟨j, hj⟩).mpr (Or.inr ⟨e, he, hd, m, hm, hms.symm⟩), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.isLt, ?_⟩
    rcases (hF k a).mp ha with h | ⟨e, he, hd, m, hm, hs⟩
    · exact Or.inl ((hA.2 _).mpr ⟨a, h, rfl⟩)
    · exact Or.inr ⟨a.isLt, e, he, rfl, (hA.2 _).mpr ⟨m, hm, hs.symm⟩, hd⟩

/-- The first-entry predicate of a layer sequence. -/
def pIn (F : Nat → List (Fin n)) (a : Fin n) : Nat → Bool := fun k => decide (a ∈ F k)

theorem distLoop_spec {F : Nat → List (Fin n)} (hF : Layered n src' dst' es F) :
    ∀ (fuel r : Nat) (A : BM) (D : Array (Option Nat)), Agree n A (F r) → D.size = n →
      (∀ a : Fin n, dget D a.val = firstIdx (pIn n F a) (r + 1)) →
      (distLoop n src' dst' es fuel r A D).val.size = n ∧
      ∀ a : Fin n, dget (distLoop n src' dst' es fuel r A D).val a.val =
        firstIdx (pIn n F a) (r + fuel + 1)
  | 0, r, A, D, _, hD, hDa => by
    simp only [distLoop, val_mk]; exact ⟨hD, fun a => by simpa using hDa a⟩
  | fuel + 1, r, A, D, hA, hD, hDa => by
    simp only [distLoop, val_mk]
    have hA2 := round_agree n src' dst' es hF hA
    have hD2 : (updDC n D (bOrC n A (stepC n src' dst' onTrue es A).val).val (r + 1)).val.size = n := by
      simp [updDC]
    have hDa2 : ∀ a : Fin n,
        dget (updDC n D (bOrC n A (stepC n src' dst' onTrue es A).val).val (r + 1)).val a.val =
          firstIdx (pIn n F a) (r + 1 + 1) := by
      intro a
      simp only [updDC, val_mk, dget_ofFn, a.isLt, dite_true]
      rw [hDa a]
      show _ = (match firstIdx (pIn n F a) (r + 1) with
        | some k => some k
        | none => if pIn n F a (r + 1) then some (r + 1) else none)
      cases firstIdx (pIn n F a) (r + 1) with
      | some k => rfl
      | none =>
        have hb : bget (bOrC n A (stepC n src' dst' onTrue es A).val).val a.val = pIn n F a (r + 1) := by
          unfold pIn
          cases h : bget (bOrC n A (stepC n src' dst' onTrue es A).val).val a.val
          · symm; rw [decide_eq_false_iff_not]; intro hin
            have := (hA2.2 a.val).mpr ⟨a, hin, rfl⟩; simp_all
          · symm; rw [decide_eq_true_eq]
            obtain ⟨b, hb, hba⟩ := (hA2.2 a.val).mp h
            rwa [show a = b from Fin.ext hba.symm]
        simp only [hb]
    have := distLoop_spec hF fuel (r + 1) _ _ hA2 hD2 hDa2
    refine ⟨this.1, fun a => ?_⟩
    rw [this.2 a]; congr 1; omega

theorem distC_spec {F : Nat → List (Fin n)} (hF : Layered n src' dst' es F) (A : BM)
    (hA : Agree n A (F 0)) (R : Nat) :
    (distC n src' dst' es A R).val.size = n ∧
      ∀ a : Fin n, dget (distC n src' dst' es A R).val a.val = firstIdx (pIn n F a) (R + 1) := by
  have h0 : ∀ a : Fin n, dget (initDC n A).val a.val = firstIdx (pIn n F a) (0 + 1) := by
    intro a
    simp only [initDC, val_mk, dget_ofFn, a.isLt, dite_true]
    show _ = (match firstIdx (pIn n F a) 0 with
      | some k => some k
      | none => if pIn n F a 0 then some 0 else none)
    simp only [firstIdx]
    have : bget A a.val = pIn n F a 0 := by
      unfold pIn
      cases h : bget A a.val
      · symm; rw [decide_eq_false_iff_not]; intro hin
        have := (hA.2 a.val).mpr ⟨a, hin, rfl⟩; simp_all
      · symm; rw [decide_eq_true_eq]
        obtain ⟨b, hb, hba⟩ := (hA.2 a.val).mp h
        rwa [show a = b from Fin.ext hba.symm]
    rw [this]
  have := distLoop_spec n src' dst' es hF R 0 A (initDC n A).val hA (by simp [initDC]) h0
  simp only [distC, val_mk]
  exact ⟨this.1, fun a => by rw [this.2 a]; congr 1; omega⟩

/-- Every stored distance is at most the number of rounds. -/
theorem distC_range {F : Nat → List (Fin n)} (hF : Layered n src' dst' es F) (A : BM)
    (hA : Agree n A (F 0)) (R : Nat) (j k : Nat) (h : dget (distC n src' dst' es A R).val j = some k) :
    k ≤ R := by
  obtain ⟨hsz, hval⟩ := distC_spec n src' dst' es hF A hA R
  by_cases hj : j < n
  · rw [show j = (⟨j, hj⟩ : Fin n).val from rfl, hval] at h
    have := (firstIdx_sound _ _ _ h).1; omega
  · rw [dget_ge (by omega)] at h; cases h

/-! ### Counted work -/

theorem updDC_work (D : Array (Option Nat)) (A : BM) (r : Nat) : (updDC n D A r).work = n + 1 := rfl

theorem distLoop_work_le :
    ∀ (fuel r : Nat) (A : BM) (D : Array (Option Nat)),
      (distLoop n src' dst' es fuel r A D).work ≤ fuel * (3 * n + 4 * es.length + 5) + 1
  | 0, _, _, _ => by simp [distLoop]
  | fuel + 1, r, A, D => by
    simp only [distLoop, work_mk]
    have h1 := stepC_work_le n src' dst' onTrue 1 es (fun _ _ => le_refl _) A
    have h2 : (bOrC n A (stepC n src' dst' onTrue es A).val).work = n + 1 := rfl
    have h3 := updDC_work n D (bOrC n A (stepC n src' dst' onTrue es A).val).val (r + 1)
    have h4 := distLoop_work_le fuel (r + 1) (bOrC n A (stepC n src' dst' onTrue es A).val).val
      (updDC n D (bOrC n A (stepC n src' dst' onTrue es A).val).val (r + 1)).val
    rw [Nat.succ_mul]
    omega

theorem distC_work_le (A : BM) (R : Nat) :
    (distC n src' dst' es A R).work ≤ n + 2 + R * (3 * n + 4 * es.length + 5) := by
  have h0 : (initDC n A).work = n + 1 := rfl
  have := distLoop_work_le n src' dst' es R 0 A (initDC n A).val
  simp only [distC, work_mk]
  omega

end Generic

/-! ## The two layer sequences -/

theorem layered_fwd (n : Nat) (es : List GEdge) (S : List (Fin n)) :
    Layered n GEdge.src GEdge.dst es (fwdSet n es S) := by
  intro k a
  simp only [fwdSet, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem layered_back (n : Nat) (es : List GEdge) (T : List (Fin n)) :
    Layered n GEdge.dst GEdge.src es (backSet n es T) := by
  intro k a
  simp only [backSet, List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-! ## Truncated search and the test -/

/-- Keep a distance only if it is below `M`. -/
def truncAt (M : Nat) : Option Nat → Option Nat
  | some a => if a < M then some a else none
  | none => none

theorem firstIdx_trunc (p : Nat → Bool) {M N : Nat} (h : M ≤ N) :
    firstIdx p M = truncAt M (firstIdx p N) := by
  cases hN : firstIdx p N with
  | none =>
    show firstIdx p M = none
    rw [firstIdx_none]
    intro k hk; exact (firstIdx_none p N).mp hN k (by omega)
  | some a =>
    obtain ⟨ha, hpa, hmin⟩ := (firstIdx_spec p N a).mp hN
    simp only [truncAt]
    split
    · rename_i haM; exact (firstIdx_spec p M a).mpr ⟨haM, hpa, hmin⟩
    · rename_i haM
      rw [firstIdx_none]
      intro k hk; exact hmin k (by omega)

/-- Truncating both distances at `R = min (ℓ-1) n` rounds does not change the test, provided the
untruncated distances are at most `n`. -/
theorem okDist_trunc (ℓ n : Nat) (x y : Option Nat) (hx : ∀ a, x = some a → a ≤ n)
    (hy : ∀ b, y = some b → b ≤ n) :
    okDist ℓ (truncAt (min (ℓ - 1) n + 1) x) (truncAt (min (ℓ - 1) n + 1) y) = okDist ℓ x y := by
  cases x with
  | none => simp [truncAt, okDist_none_left]
  | some a =>
    cases y with
    | none => simp only [truncAt]; split <;> simp [okDist_none_right]
    | some b =>
      have ha := hx a rfl
      have hb := hy b rfl
      simp only [truncAt]
      split <;> split <;> simp only [okDist, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
        Bool.and_eq_false_imp, Bool.decide_eq_false] <;>
        (first | rfl | (apply Bool.eq_iff_iff.mpr; simp only [Bool.false_eq_true, false_iff,
          Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_le]; omega) | omega)

/-! ## The counted combined cone -/

/-- **The counted combined cone** on seed bitmaps. -/
def tconeC (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) : Costed (List GEdge) :=
  let R := min (ℓ - 1) n
  let DF := distC n GEdge.src GEdge.dst es Sb R
  let DB := distC n GEdge.dst GEdge.src es Tb R
  let out := filterC (fun e => (⟨okDist ℓ (dget DF.val e.src) (dget DB.val e.dst), 6⟩ : Costed Bool)) es
  ⟨out.val, DF.work + DB.work + out.work + 1⟩

theorem toFin?_none {n x : Nat} (h : ¬ x < n) : toFin? n x = none := by
  unfold toFin?; simp [h]

theorem toFin?_some {n x : Nat} (h : x < n) : toFin? n x = some ⟨x, h⟩ := by
  unfold toFin?; simp [h]

/-- **Bridge**: the counted output is exactly the semantic `T` (as a list). -/
theorem tconeC_eq {n : Nat} (es : List GEdge) (Sl Tl : List (Fin n)) (Sb Tb : BM) (ℓ : Nat)
    (hS : Agree n Sb Sl) (hT : Agree n Tb Tl) :
    (tconeC n es Sb Tb ℓ).val = tcone n es Sl Tl ℓ := by
  obtain ⟨hFsz, hF⟩ := distC_spec n GEdge.src GEdge.dst es (layered_fwd n es Sl) Sb hS (min (ℓ - 1) n)
  obtain ⟨hBsz, hB⟩ := distC_spec n GEdge.dst GEdge.src es (layered_back n es Tl) Tb hT (min (ℓ - 1) n)
  simp only [tconeC, val_mk, filterC_val, tcone]
  apply List.filter_congr
  intro e _
  unfold tPred
  by_cases hs : e.src < n
  · by_cases hd : e.dst < n
    · rw [toFin?_some hs, toFin?_some hd]
      dsimp only
      have e1 : dget (distC n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)).val e.src =
          firstIdx (pIn n (fwdSet n es Sl) ⟨e.src, hs⟩) (min (ℓ - 1) n + 1) := hF ⟨e.src, hs⟩
      have e2 : dget (distC n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)).val e.dst =
          firstIdx (pIn n (backSet n es Tl) ⟨e.dst, hd⟩) (min (ℓ - 1) n + 1) := hB ⟨e.dst, hd⟩
      rw [e1, e2]
      rw [firstIdx_trunc _ (show min (ℓ - 1) n + 1 ≤ n + 1 by omega),
        firstIdx_trunc _ (show min (ℓ - 1) n + 1 ≤ n + 1 by omega)]
      exact okDist_trunc ℓ n _ _
        (fun a h => dFwd_le_n (es := es) (S := Sl) (a := ⟨e.src, hs⟩) h)
        (fun b h => dBack_le_n (es := es) (T := Tl) (a := ⟨e.dst, hd⟩) h)
    · rw [toFin?_none hd, dget_ge (by omega : (distC n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)).val.size ≤ e.dst)]
      cases toFin? n e.src <;> simp [okDist_none_right]
  · rw [toFin?_none hs, dget_ge (by omega : (distC n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)).val.size ≤ e.src),
      okDist_none_left]

/-- **Counted work** of the combined cone. -/
theorem tconeC_work_le (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) :
    (tconeC n es Sb Tb ℓ).work ≤
      2 * (n + 2 + min (ℓ - 1) n * (3 * n + 4 * es.length + 5)) + 7 * es.length + 2 := by
  simp only [tconeC, work_mk]
  have h1 := distC_work_le n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)
  have h2 := distC_work_le n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)
  have h3 := filterC_work_le (fun e : GEdge => (⟨okDist ℓ
    (dget (distC n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)).val e.src)
    (dget (distC n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)).val e.dst), 6⟩ : Costed Bool))
    6 es (fun _ _ => le_refl _)
  omega

/-- The bound does not depend on `ℓ`. -/
theorem tconeC_work_le_n (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) :
    (tconeC n es Sb Tb ℓ).work ≤ 2 * (n + 2 + n * (3 * n + 4 * es.length + 5)) + 7 * es.length + 2 := by
  have h := tconeC_work_le n es Sb Tb ℓ
  have : min (ℓ - 1) n * (3 * n + 4 * es.length + 5) ≤ n * (3 * n + 4 * es.length + 5) :=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  omega

/-- From blob lists: seed bitmaps are built by `Ops.bOfListC`. -/
def tconeLC (n : Nat) (es : List GEdge) (Sl Tl : List (Fin n)) (ℓ : Nat) : Costed (List GEdge) :=
  let Sb := bOfListC n Sl
  let Tb := bOfListC n Tl
  let r := tconeC n es Sb.val Tb.val ℓ
  ⟨r.val, Sb.work + Tb.work + r.work⟩

theorem agree_bOfListC (n : Nat) (l : List (Fin n)) : Agree n (bOfListC n l).val l :=
  ⟨bOfListC_size n l, bOfListC_get n l⟩

theorem tconeLC_eq {n : Nat} (es : List GEdge) (Sl Tl : List (Fin n)) (ℓ : Nat) :
    (tconeLC n es Sl Tl ℓ).val = tcone n es Sl Tl ℓ :=
  tconeC_eq es Sl Tl _ _ ℓ (agree_bOfListC n Sl) (agree_bOfListC n Tl)

theorem tconeLC_work_le (n : Nat) (es : List GEdge) (Sl Tl : List (Fin n)) (ℓ : Nat) :
    (tconeLC n es Sl Tl ℓ).work ≤
      (n + 2 + Sl.length) + (n + 2 + Tl.length) +
      (2 * (n + 2 + min (ℓ - 1) n * (3 * n + 4 * es.length + 5)) + 7 * es.length + 2) := by
  simp only [tconeLC, work_mk, bOfListC]
  have := tconeC_work_le n es (bOfListC n Sl).val (bOfListC n Tl).val ℓ
  simp only [bOfListC] at this
  omega

end Combined
