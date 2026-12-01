import Cascade.Reference.Ground
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Nat.Basic

/-!
# Cascade.Frontier — an exact frontier dynamic program for ground finite-domain problems

Input: an ordering `vars` of variables with finite domains, a list of ground constraints, and a
set of *output* variables.  The program processes variables in order.  After a prefix `P` it
holds a *frontier* `F ⊆ P` (every variable of `P` that is an output or still shares a
constraint with an unprocessed variable) and a list `S` of value vectors on `F`.

**Invariant** (`Inv`, proved preserved by every step): `s ∈ S` iff `s = F.map w` for some
assignment `w` that is in-domain on `P` and satisfies every constraint whose variables all lie in
`P`.  After the last variable, `S` is therefore exactly the set of output projections of the
*globally* consistent assignments: a remote inconsistency empties `S` (global guard), and a
remote coupling is reflected exactly (no product-of-marginals approximation).

Positions (`pos`) and last-use bounds (`lastPos`) are *inputs* of the program; correctness is
proved for any functions satisfying the premises of `PosOK`, which the pipeline either checks
for a fast hash-based construction or establishes by proof for a slow fallback construction.

Cost: the program accumulates an explicit operation count from the actual sizes it touches
(`cnt`), bounded where costs are treated.  A state budget makes it return `exhausted` instead of a
verdict; `exhausted` is never read as a semantic answer.
-/

namespace Cascade.Frontier
open Cascade G

structure Problem where
  vars : List GV
  dom : GV → List Nat
  cs : List G
  out : GV → Bool

namespace Problem
variable (pb : Problem)

/-- In-domain on `P` and satisfying every constraint whose variables lie in `P`. -/
def Good (P : List GV) (w : GV → Nat) : Prop :=
  (∀ u ∈ P, w u ∈ pb.dom u) ∧ ∀ c ∈ pb.cs, (∀ u ∈ c.vars, u ∈ P) → c.eval w = true

/-- A processed variable that must stay in the frontier. -/
def Needed (P : List GV) (u : GV) : Prop :=
  u ∈ P ∧ (pb.out u = true ∨ ∃ c ∈ pb.cs, u ∈ c.vars ∧ ∃ u' ∈ c.vars, u' ∉ P)

def Inv (P F : List GV) (S : List (List Nat)) : Prop :=
  (∀ u ∈ F, u ∈ P) ∧ (∀ u, pb.Needed P u → u ∈ F) ∧
    ∀ s, s ∈ S ↔ ∃ w, pb.Good P w ∧ s = F.map w

/-! ## Lookup of a frontier value vector -/

def look (u : GV) : List GV → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | f :: F, x :: xs => if u = f then x else look u F xs

theorem look_map (w : GV → Nat) : ∀ (F : List GV) {u : GV}, u ∈ F → look u F (F.map w) = w u
  | [], _, h => by simp at h
  | f :: F, u, h => by
    simp only [List.map_cons, look]
    split
    · rename_i e; rw [e]
    · rename_i e
      exact look_map w F (by simpa [e] using h)

theorem map_update_append (w : GV → Nat) (F : List GV) (v : GV) (x : Nat) (hv : v ∉ F) :
    (F ++ [v]).map (Function.update w v x) = F.map w ++ [x] := by
  rw [List.map_append]
  congr 1
  · apply List.map_congr_left
    intro u hu
    have : u ≠ v := fun e => hv (e ▸ hu)
    simp [Function.update, this]
  · simp

/-! ## Maximum position of a constraint -/

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxL l)

theorem le_maxL : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ maxL l
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (le_maxL h) (Nat.le_max_right _ _)

theorem maxL_mem : ∀ {l : List Nat}, l ≠ [] → maxL l ∈ l
  | [a], _ => by simp [maxL]
  | a :: b :: l, _ => by
    have ih := maxL_mem (l := b :: l) (by simp)
    simp only [maxL] at ih ⊢
    rcases Nat.le_total a (max b (maxL l)) with h | h
    · rw [Nat.max_eq_right h]; exact List.mem_cons_of_mem _ ih
    · rw [Nat.max_eq_left h]; exact List.mem_cons_self

theorem maxL_le {l : List Nat} {m : Nat} (h : ∀ a ∈ l, a ≤ m) : maxL l ≤ m := by
  induction l with
  | nil => simp [maxL]
  | cons a l ih =>
    simp only [maxL]
    exact Nat.max_le.mpr ⟨h a (by simp), ih (fun b hb => h b (by simp [hb]))⟩

def maxPos (pos : GV → Nat) (c : G) : Nat := maxL (c.vars.map pos)

/-! ## The premises on the variable ordering -/

structure PosOK (pos lastPos : GV → Nat) : Prop where
  nodup : pb.vars.Nodup
  cover : ∀ c ∈ pb.cs, ∀ u ∈ c.vars, u ∈ pb.vars
  pos_eq : ∀ (i : Nat) (h : i < pb.vars.length), pos pb.vars[i] = i
  last : ∀ c ∈ pb.cs, ∀ u ∈ c.vars, maxPos pos c ≤ lastPos u

variable {pb}

theorem PosOK.mem_prefix_iff {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} (hsplit : pb.vars = P ++ rest) {u : GV} (hu : u ∈ pb.vars) :
    u ∈ P ↔ pos u < P.length := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [hp.pos_eq j hj]
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp h
    have hk' : k < pb.vars.length := by rw [hsplit, List.length_append]; omega
    have : pb.vars[k] = pb.vars[j] := by
      rw [← he]; simp only [hsplit, List.getElem_append_left hk]
    have := (hp.nodup.getElem_inj_iff).mp this
    omega
  · intro h
    have : pb.vars[j] = P[j] := by simp only [hsplit, List.getElem_append_left h]
    rw [this]; exact List.getElem_mem h

theorem PosOK.pos_head {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} {v : GV} (hsplit : pb.vars = P ++ v :: rest) : pos v = P.length := by
  have hl : P.length < pb.vars.length := by rw [hsplit]; simp
  have := hp.pos_eq P.length hl
  simp only [hsplit, List.getElem_append_right (le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at this
  exact this

theorem PosOK.eq_head_of_pos {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} {v : GV} (hsplit : pb.vars = P ++ v :: rest) {u : GV}
    (hu : u ∈ pb.vars) (h : pos u = P.length) : u = v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [hp.pos_eq j hj] at h
  subst h
  simp only [hsplit, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]

/-- The constraints checked when `v` (at position `|P|`) is processed are exactly those that
mention `v` and are fully assigned after `v`. -/
theorem PosOK.newAt_iff {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} {v : GV} (hsplit : pb.vars = P ++ v :: rest) {c : G} (hc : c ∈ pb.cs)
    (hne : c.vars ≠ []) :
    maxPos pos c = P.length ↔ (∀ u ∈ c.vars, u ∈ P ∨ u = v) ∧ v ∈ c.vars := by
  have hsplit' : pb.vars = (P ++ [v]) ++ rest := by simp [hsplit]
  constructor
  · intro hm
    constructor
    · intro u hu
      have huv := hp.cover c hc u hu
      have hle : pos u ≤ P.length := hm ▸ le_maxL (List.mem_map_of_mem hu)
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ((hp.mem_prefix_iff (rest := v :: rest) hsplit huv).mpr hlt)
      · exact Or.inr (hp.eq_head_of_pos hsplit huv heq)
    · have hmem := maxL_mem (l := c.vars.map pos) (by simpa using hne)
      obtain ⟨u, hu, he⟩ := List.mem_map.mp hmem
      have : pos u = P.length := by rw [he]; exact hm
      have := hp.eq_head_of_pos hsplit (hp.cover c hc u hu) this
      exact this ▸ hu
  · rintro ⟨hall, hv⟩
    apply Nat.le_antisymm
    · apply maxL_le
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases hall u hu with h | h
      · exact le_of_lt ((hp.mem_prefix_iff (rest := v :: rest) hsplit (hp.cover c hc u hu)).mp h)
      · rw [h, hp.pos_head hsplit]
    · rw [← hp.pos_head hsplit]; exact le_maxL (List.mem_map_of_mem hv)

/-! ## The program -/

variable (pb)

/-- Constraints annotated with their maximal position. -/
def annotate (pos : GV → Nat) : List (G × Nat) := pb.cs.map (fun c => (c, maxPos pos c))

/-- Constraints with no variables (checked once, before the first variable). -/
def closedOK : Bool := (pb.cs.filter (fun c => c.vars.isEmpty)).all (fun c => c.eval (fun _ => 0))

/-- Sort-based duplicate removal (membership-preserving). -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then lexLe as bs else false

def dedupAdj : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)

def uniq (l : List (List Nat)) : List (List Nat) := dedupAdj (l.mergeSort lexLe)

/-- One step: process variable `v` at position `i`, checking the constraints `N` that become
fully assigned at `v`.  Returns the new frontier, the new states, and the operations spent
(extension attempts weighted by checked-constraint size and frontier width, plus `nScan`, the
pending-list entries inspected to find `N`, plus the extension list length). -/
def step (N : List G) (nScan : Nat) (lastPos : GV → Nat) (i : Nat) (v : GV) (F : List GV)
    (S : List (List Nat)) : List GV × List (List Nat) × Nat :=
  let F1 := F ++ [v]
  let F' := F1.filter (fun u => pb.out u || decide (i + 1 ≤ lastPos u))
  let D := pb.dom v
  let ext := S.flatMap (fun s => D.filterMap (fun x =>
    let vals := s ++ [x]
    if N.all (fun c => c.eval (look · F1 vals)) then some (F'.map (look · F1 vals))
    else none))
  let newSize := (N.map G.size).sum
  (F', uniq ext, S.length * D.length * (1 + newSize + F'.length) + nScan + ext.length)

inductive Result where
  | done (F : List GV) (S : List (List Nat)) (ops : Nat) (maxStates : Nat)
  | exhausted (atStep : Nat) (ops : Nat)
  deriving Repr

/-- The constraints due at position `i` (front of the position-sorted pending list). -/
def dueNow (i : Nat) (pend : List (G × Nat)) : List (G × Nat) :=
  pend.takeWhile (fun p => p.2 == i)

def dueLater (i : Nat) (pend : List (G × Nat)) : List (G × Nat) :=
  pend.dropWhile (fun p => p.2 == i)

def dueG (i : Nat) (pend : List (G × Nat)) : List G :=
  ((dueNow i pend).filter (fun p => !p.1.vars.isEmpty)).map Prod.fst

/-- The main loop.  `pend` holds the not-yet-checked constraints sorted by position. -/
def loop (lastPos : GV → Nat) (budget : Option Nat) :
    Nat → List (G × Nat) → List GV → List GV → List (List Nat) → Nat → Nat → Result
  | _, _, [], F, S, ops, mx => .done F S ops mx
  | i, pend, v :: rest, F, S, ops, mx =>
    let r := pb.step (dueG i pend) ((dueNow i pend).length + 1) lastPos i v F S
    match budget with
    | some b => if b < r.2.1.length then .exhausted i (ops + r.2.2)
                else loop lastPos budget (i + 1) (dueLater i pend) rest r.1 r.2.1 (ops + r.2.2)
                  (max mx r.2.1.length)
    | none => loop lastPos budget (i + 1) (dueLater i pend) rest r.1 r.2.1 (ops + r.2.2)
                (max mx r.2.1.length)

/-- Annotated constraints sorted by position (once, `O(m log m)`). -/
def sortedAnnot (pos : GV → Nat) : List (G × Nat) :=
  (pb.annotate pos).mergeSort (fun a b => decide (a.2 ≤ b.2))

def run (pos lastPos : GV → Nat) (budget : Option Nat) : Result :=
  pb.loop lastPos budget 0 (pb.sortedAnnot pos) pb.vars [] (if pb.closedOK then [[]] else []) 0 1

/-! ## Correctness -/

theorem mem_dedupAdj : ∀ (l : List (List Nat)) (a : List Nat), a ∈ dedupAdj l ↔ a ∈ l
  | [], a => by simp [dedupAdj]
  | [b], a => by simp [dedupAdj]
  | b :: c :: l, a => by
    simp only [dedupAdj]
    split
    · rename_i h; subst h; rw [mem_dedupAdj]; simp
    · simp only [List.mem_cons, mem_dedupAdj (c :: l)]

theorem mem_uniq (l : List (List Nat)) (a : List Nat) : a ∈ uniq l ↔ a ∈ l := by
  rw [uniq, mem_dedupAdj]; exact (List.mergeSort_perm l lexLe).mem_iff

variable {pb}

theorem inv_base : pb.Inv [] [] (if pb.closedOK then [[]] else []) := by
  refine ⟨by simp, fun u h => absurd h.1 (by simp), fun s => ?_⟩
  have key : pb.closedOK = true ↔ ∀ w, pb.Good [] w := by
    simp only [closedOK, List.all_eq_true, List.mem_filter, List.isEmpty_iff, and_imp, Good,
      List.not_mem_nil, forall_const, false_implies, implies_true, true_and]
    constructor
    · intro h w c hc hv
      have hv' : c.vars = [] := List.eq_nil_iff_forall_not_mem.mpr hv
      rw [eval_congr c (w' := fun _ => 0) (by simp [hv'])]; exact h c hc hv'
    · intro h c hc hv
      exact h (fun _ => 0) c hc (by simp [hv])
  split
  · rename_i hk
    simp only [List.mem_singleton, List.map_nil]
    constructor
    · rintro rfl; exact ⟨fun _ => 0, key.mp hk _, rfl⟩
    · rintro ⟨_, _, rfl⟩; rfl
  · rename_i hk
    simp only [List.not_mem_nil, List.map_nil, false_iff, not_exists, not_and]
    intro w hw _
    apply hk; apply key.mpr; intro w'
    refine ⟨by simp, fun c hc hv => ?_⟩
    have hv' : c.vars = [] := List.eq_nil_iff_forall_not_mem.mpr (fun a ha => by simpa using hv a ha)
    rw [eval_congr c (w' := w) (by simp [hv'])]
    exact hw.2 c hc (by simp [hv'])

/-- **Step preservation.** -/
theorem inv_step {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} {v : GV} (hsplit : pb.vars = P ++ v :: rest)
    {F : List GV} {S : List (List Nat)} (hI : pb.Inv P F S) (N : List G) (k : Nat)
    (hN : ∀ c, c ∈ N ↔ c ∈ pb.cs ∧ (∀ u ∈ c.vars, u ∈ P ∨ u = v) ∧ v ∈ c.vars) :
    pb.Inv (P ++ [v]) (pb.step N k lastPos P.length v F S).1
      (pb.step N k lastPos P.length v F S).2.1 := by
  obtain ⟨hFP, hNF, hS⟩ := hI
  have hvP : v ∉ P := by
    have := hp.nodup; rw [hsplit] at this
    exact fun h => (List.nodup_append.mp this).2.2 v h v List.mem_cons_self rfl
  have hvF : v ∉ F := fun h => hvP (hFP v h)
  have hsplit' : pb.vars = (P ++ [v]) ++ rest := by simp [hsplit]
  have hnew := hN
  -- variables of a new constraint are in the extended frontier
  have hnewF : ∀ c ∈ pb.cs, v ∈ c.vars → ∀ u ∈ c.vars, u ∈ P ∨ u = v → u ∈ F ++ [v] := by
    intro c hc hv u hu huP
    rcases huP with huP | rfl
    · exact List.mem_append_left _ (hNF u ⟨huP, Or.inr ⟨c, hc, hu, v, hv, hvP⟩⟩)
    · simp
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simp only [step, List.mem_filter] at hu
    simpa using (List.mem_append.mp hu.1).imp (hFP u) id
  · intro u ⟨huP, hcase⟩
    simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
    have hu1 : u ∈ F ++ [v] := by
      rcases List.mem_append.mp huP with h | h
      · refine List.mem_append_left _ (hNF u ⟨h, ?_⟩)
        rcases hcase with h' | ⟨c, hc, hu, u', hu', hn⟩
        · exact Or.inl h'
        · exact Or.inr ⟨c, hc, hu, u', hu', fun h'' => hn (List.mem_append_left _ h'')⟩
      · simp at h; simp [h]
    refine ⟨hu1, ?_⟩
    rcases hcase with h' | ⟨c, hc, hu, u', hu', hn⟩
    · exact Or.inl h'
    · right
      have hlt : (P ++ [v]).length ≤ pos u' := by
        have := (hp.mem_prefix_iff hsplit' (hp.cover c hc u' hu')).not.mp hn
        omega
      have h1 : pos u' ≤ maxPos pos c := le_maxL (List.mem_map_of_mem hu')
      have h2 := hp.last c hc u hu
      simp at hlt; omega
  · intro s'
    simp only [step, mem_uniq, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨s, hs, x, hx, hsome⟩
      split at hsome
      · rename_i hchk
        cases hsome
        obtain ⟨w, hw, rfl⟩ := (hS s).mp hs
        refine ⟨Function.update w v x, ⟨?_, ?_⟩, ?_⟩
        · intro u hu
          rcases List.mem_append.mp hu with h | h
          · have : u ≠ v := fun e => hvP (e ▸ h)
            simp only [Function.update, this, dite_false]; exact hw.1 u h
          · simp at h; subst h; simpa using hx
        · intro c hc hall
          by_cases hv : v ∈ c.vars
          · have hagree : ∀ u ∈ c.vars,
                Function.update w v x u = look u (F ++ [v]) (F.map w ++ [x]) := by
              intro u hu
              have hu' : u ∈ P ∨ u = v := by simpa using hall u hu
              rw [← map_update_append w F v x hvF,
                look_map _ _ (hnewF c hc hv u hu hu')]
            rw [eval_congr c hagree]
            exact List.all_eq_true.mp hchk c ((hnew c).mpr ⟨hc, by simpa using hall, hv⟩)
          · have hagree : ∀ u ∈ c.vars, Function.update w v x u = w u := by
              intro u hu
              have : u ≠ v := fun e => hv (e ▸ hu)
              simp [Function.update, this]
            rw [eval_congr c hagree]
            exact hw.2 c hc (fun u hu => by
              have := hall u hu
              rcases List.mem_append.mp this with h | h
              · exact h
              · simp at h; exact absurd (h ▸ hu) hv)
        · apply List.map_congr_left
          intro u hu
          have hu1 : u ∈ F ++ [v] := (List.mem_filter.mp hu).1
          rw [← map_update_append w F v x hvF, look_map _ _ hu1]
      · cases hsome
    · rintro ⟨w, hw, rfl⟩
      have hwP : pb.Good P w := ⟨fun u hu => hw.1 u (List.mem_append_left _ hu),
        fun c hc hall => hw.2 c hc (fun u hu => List.mem_append_left _ (hall u hu))⟩
      have hupd : Function.update w v (w v) = w := Function.update_eq_self v w
      have hlook : ∀ u ∈ F ++ [v], look u (F ++ [v]) (F.map w ++ [w v]) = w u := by
        intro u hu
        rw [← map_update_append w F v (w v) hvF, look_map _ _ hu, hupd]
      refine ⟨F.map w, (hS _).mpr ⟨w, hwP, rfl⟩, w v, hw.1 v (by simp), ?_⟩
      rw [if_pos]
      · congr 1
        apply List.map_congr_left
        intro u hu
        exact hlook u (List.mem_filter.mp hu).1
      · apply List.all_eq_true.mpr
        intro c hc
        obtain ⟨hcs, hall, hv⟩ := (hnew c).mp hc
        rw [← eval_congr c (w := w) (fun u hu => (hlook u (hnewF c hcs hv u hu (hall u hu))).symm)]
        exact hw.2 c hcs (fun u hu => by
          rcases hall u hu with h | h
          · exact List.mem_append_left _ h
          · simp [h])

/-- The pending list holds exactly the annotated constraints of position `≥ i`, sorted. -/
structure PendOK (pos : GV → Nat) (i : Nat) (pend : List (G × Nat)) : Prop where
  mem : ∀ p, p ∈ pend ↔ p ∈ pb.annotate pos ∧ i ≤ p.2
  sorted : pend.Pairwise (fun a b => a.2 ≤ b.2)

theorem mem_dueNow : ∀ {i : Nat} {pend : List (G × Nat)}, (∀ p ∈ pend, i ≤ p.2) →
    pend.Pairwise (fun a b => a.2 ≤ b.2) → ∀ p, p ∈ dueNow i pend ↔ p ∈ pend ∧ p.2 = i
  | _, [], _, _, p => by simp [dueNow]
  | i, a :: rest, hge, hs, p => by
    have hs' := (List.pairwise_cons.mp hs)
    have ih := mem_dueNow (i := i) (pend := rest) (fun q hq => hge q (by simp [hq])) hs'.2 p
    unfold dueNow at ih ⊢
    rw [List.takeWhile_cons]
    by_cases ha : a.2 = i
    · rw [if_pos (by simp [ha]), List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [if_neg (by simp [ha])]
      simp only [List.not_mem_nil, false_iff, not_and, List.mem_cons]
      rintro (rfl | hp) hpi
      · exact ha hpi
      · have := hs'.1 p hp; have := hge a (by simp); omega

theorem mem_dueLater : ∀ {i : Nat} {pend : List (G × Nat)}, (∀ p ∈ pend, i ≤ p.2) →
    pend.Pairwise (fun a b => a.2 ≤ b.2) → ∀ p, p ∈ dueLater i pend ↔ p ∈ pend ∧ p.2 ≠ i
  | _, [], _, _, p => by simp [dueLater]
  | i, a :: rest, hge, hs, p => by
    have hs' := (List.pairwise_cons.mp hs)
    have ih := mem_dueLater (i := i) (pend := rest) (fun q hq => hge q (by simp [hq])) hs'.2 p
    unfold dueLater at ih ⊢
    rw [List.dropWhile_cons]
    by_cases ha : a.2 = i
    · rw [if_pos (by simp [ha]), ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd ha h2
        · exact ⟨h1, h2⟩
    · rw [if_neg (by simp [ha]), List.mem_cons]
      constructor
      · rintro (rfl | hp)
        · exact ⟨Or.inl rfl, ha⟩
        · refine ⟨Or.inr hp, fun e => ?_⟩
          have := hs'.1 p hp; have := hge a (by simp); omega
      · rintro ⟨h, -⟩; exact h

theorem PendOK.later {pos : GV → Nat} {i : Nat} {pend : List (G × Nat)} (h : pb.PendOK pos i pend) :
    pb.PendOK pos (i + 1) (dueLater i pend) := by
  have hge : ∀ p ∈ pend, i ≤ p.2 := fun p hp => ((h.mem p).mp hp).2
  refine ⟨fun p => ?_, h.sorted.sublist (List.dropWhile_sublist _)⟩
  rw [mem_dueLater hge h.sorted, h.mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

theorem PendOK.dueG_spec {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {P rest : List GV} {v : GV} (hsplit : pb.vars = P ++ v :: rest) {pend : List (G × Nat)}
    (h : pb.PendOK pos P.length pend) :
    ∀ c, c ∈ dueG P.length pend ↔ c ∈ pb.cs ∧ (∀ u ∈ c.vars, u ∈ P ∨ u = v) ∧ v ∈ c.vars := by
  have hge : ∀ p ∈ pend, P.length ≤ p.2 := fun p hp => ((h.mem p).mp hp).2
  intro c
  simp only [dueG, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c', m⟩, ⟨hm, hne⟩, rfl⟩
    have hne' : c'.vars ≠ [] := by simpa using hne
    rw [mem_dueNow hge h.sorted, h.mem] at hm
    obtain ⟨⟨hann, -⟩, hmi⟩ := hm
    simp only [annotate, List.mem_map, Prod.mk.injEq] at hann
    obtain ⟨c'', hc'', rfl, rfl⟩ := hann
    exact ⟨hc'', (hp.newAt_iff hsplit hc'' hne').mp hmi⟩
  · rintro ⟨hc, hall, hv⟩
    have hne : c.vars ≠ [] := List.ne_nil_of_mem hv
    have hm := (hp.newAt_iff hsplit hc hne).mpr ⟨hall, hv⟩
    refine ⟨(c, maxPos pos c), ⟨?_, by simpa using hne⟩, rfl⟩
    rw [mem_dueNow hge h.sorted, h.mem]
    exact ⟨⟨List.mem_map_of_mem (f := fun c => (c, maxPos pos c)) hc, by simp [hm]⟩, hm⟩

/-- **Loop correctness.** If the loop finishes, its final frontier/states satisfy the invariant
for the whole ordering. -/
theorem loop_inv {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos) (budget : Option Nat) :
    ∀ (rest P F : List GV) (pend : List (G × Nat)) (S : List (List Nat)) (ops mx : Nat),
      pb.vars = P ++ rest → pb.Inv P F S → pb.PendOK pos P.length pend →
      ∀ F' S' ops' mx', pb.loop lastPos budget P.length pend rest F S ops mx =
        .done F' S' ops' mx' → pb.Inv pb.vars F' S'
  | [], P, F, pend, S, ops, mx, hsplit, hI, _, F', S', ops', mx', h => by
    simp only [loop, Result.done.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    simpa [hsplit] using hI
  | v :: rest, P, F, pend, S, ops, mx, hsplit, hI, hpend, F', S', ops', mx', h => by
    have hI' := inv_step hp hsplit hI (dueG P.length pend) ((dueNow P.length pend).length + 1)
      (hpend.dueG_spec hp hsplit)
    have hsplit' : pb.vars = (P ++ [v]) ++ rest := by simp [hsplit]
    have hlen : (P ++ [v]).length = P.length + 1 := by simp
    have hpend' : pb.PendOK pos (P ++ [v]).length (dueLater P.length pend) := by
      rw [hlen]; exact hpend.later
    simp only [loop] at h
    split at h
    · split at h
      · cases h
      · rw [← hlen] at h
        exact loop_inv hp _ rest (P ++ [v]) _ _ _ _ _ hsplit' hI' hpend' F' S' ops' mx' h
    · rw [← hlen] at h
      exact loop_inv hp _ rest (P ++ [v]) _ _ _ _ _ hsplit' hI' hpend' F' S' ops' mx' h

/-- Without a budget, the loop always finishes. -/
theorem loop_done (lastPos : GV → Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat),
      ∃ F' S' ops' mx', pb.loop lastPos none i pend rest F S ops mx = .done F' S' ops' mx'
  | _, _, [], F, S, ops, mx => ⟨F, S, ops, mx, rfl⟩
  | i, pend, v :: rest, F, S, ops, mx => by
    simp only [loop]
    exact loop_done lastPos _ _ rest _ _ _ _

theorem pendOK_init (pos : GV → Nat) : pb.PendOK pos 0 (pb.sortedAnnot pos) := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [sortedAnnot, (List.mergeSort_perm _ _).mem_iff]; simp
  · have := List.pairwise_mergeSort (le := fun a b : G × Nat => decide (a.2 ≤ b.2))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (pb.annotate pos)
    exact this.imp (fun h => by simpa using h)

/-- **Main correctness of `Frontier.Problem.run`.** On termination, the states are exactly the frontier
projections of the globally consistent assignments, and the final frontier contains every
output variable. -/
theorem run_spec {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos) {budget : Option Nat}
    {F S ops mx} (h : pb.run pos lastPos budget = .done F S ops mx) :
    (∀ u, pb.out u = true → u ∈ pb.vars → u ∈ F) ∧
    ∀ s, s ∈ S ↔ ∃ w, (∀ u ∈ pb.vars, w u ∈ pb.dom u) ∧ (∀ c ∈ pb.cs, c.eval w = true) ∧
      s = F.map w := by
  have hI := loop_inv hp budget pb.vars [] [] _ _ 0 1 (by simp) inv_base (pb.pendOK_init pos)
    F S ops mx h
  obtain ⟨_, hN, hS⟩ := hI
  refine ⟨fun u hu hv => hN u ⟨hv, Or.inl hu⟩, fun s => ?_⟩
  rw [hS]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨w, h1, fun c hc => h2 c hc (hp.cover c hc), rfl⟩
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨w, ⟨h1, fun c hc _ => h2 c hc⟩, rfl⟩

/-! ## A counted-work allowance

`loopW` is the loop with a second allowance: it also stops, `exhausted`, at the first step whose
counted operations (`step`'s third component) would take the running total above `work`.  It only
adds stops: a run that finishes under it is the run without it (`loopW_done`, `runW_done`), so every
correctness theorem about `run` applies; and a run that finishes under it counted at most `work`
operations (`runW_done_ops`).  A run it stops has exceeded `work` by the operations of its last
step, which nothing bounds; operations outside the loop (ordering, annotation, sorting) are not
counted. -/

/-- The main loop under a state allowance `budget` and a counted-work allowance `work`. -/
def loopW (lastPos : GV → Nat) (budget work : Option Nat) :
    Nat → List (G × Nat) → List GV → List GV → List (List Nat) → Nat → Nat → Result
  | _, _, [], F, S, ops, mx => .done F S ops mx
  | i, pend, v :: rest, F, S, ops, mx =>
    let r := pb.step (dueG i pend) ((dueNow i pend).length + 1) lastPos i v F S
    if work.any (fun w => decide (w < ops + r.2.2)) then .exhausted i (ops + r.2.2)
    else match budget with
    | some b => if b < r.2.1.length then .exhausted i (ops + r.2.2)
                else loopW lastPos budget work (i + 1) (dueLater i pend) rest r.1 r.2.1 (ops + r.2.2)
                  (max mx r.2.1.length)
    | none => loopW lastPos budget work (i + 1) (dueLater i pend) rest r.1 r.2.1 (ops + r.2.2)
                (max mx r.2.1.length)

def runW (pos lastPos : GV → Nat) (budget work : Option Nat) : Result :=
  pb.loopW lastPos budget work 0 (pb.sortedAnnot pos) pb.vars [] (if pb.closedOK then [[]] else []) 0 1

/-- **A work allowance only adds stops.** -/
theorem loopW_done (lastPos : GV → Nat) (budget work : Option Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' S' ops' mx'}, pb.loopW lastPos budget work i pend rest F S ops mx = .done F' S' ops' mx' →
      pb.loop lastPos budget i pend rest F S ops mx = .done F' S' ops' mx'
  | _, _, [], F, S, ops, mx, _, _, _, _, h => by simpa [loopW, loop] using h
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', h => by
    cases budget with
    | none =>
      simp only [loopW] at h
      split at h
      · cases h
      · simp only [loop]; exact loopW_done lastPos none work _ _ rest _ _ _ _ h
    | some b =>
      simp only [loopW] at h
      split at h
      · cases h
      · simp only [loop]
        split at h
        · cases h
        · rename_i hlt
          rw [ite_eq_right hlt]
          exact loopW_done lastPos (some b) work _ _ rest _ _ _ _ h

theorem loopW_none (lastPos : GV → Nat) (budget : Option Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat),
      pb.loopW lastPos budget none i pend rest F S ops mx = pb.loop lastPos budget i pend rest F S ops mx
  | _, _, [], F, S, ops, mx => by simp [loopW, loop]
  | i, pend, v :: rest, F, S, ops, mx => by
    simp only [loopW, loop, Option.any_none, Bool.false_eq_true, ite_false]
    cases budget with
    | some b =>
      simp only
      split
      · rfl
      · exact loopW_none lastPos (some b) _ _ rest _ _ _ _
    | none => exact loopW_none lastPos none _ _ rest _ _ _ _

/-- **Accounting**: a finished run under work allowance `w` counted at most `w` operations. -/
theorem loopW_done_ops (lastPos : GV → Nat) (budget : Option Nat) (w : Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' S' ops' mx'}, ops ≤ w →
      pb.loopW lastPos budget (some w) i pend rest F S ops mx = .done F' S' ops' mx' → ops' ≤ w
  | _, _, [], F, S, ops, mx, _, _, _, _, hle, h => by
    simp only [loopW, Result.done.injEq] at h
    obtain ⟨-, -, rfl, -⟩ := h; exact hle
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', hle, h => by
    simp only [loopW] at h
    split at h
    · cases h
    · rename_i hw
      simp only [Option.any_some, decide_eq_true_eq, not_lt] at hw
      split at h
      · split at h
        · cases h
        · exact loopW_done_ops lastPos _ w _ _ rest _ _ _ _ hw h
      · exact loopW_done_ops lastPos _ w _ _ rest _ _ _ _ hw h

theorem runW_done {pos lastPos : GV → Nat} {budget work : Option Nat} {F S ops mx}
    (h : pb.runW pos lastPos budget work = .done F S ops mx) : pb.run pos lastPos budget = .done F S ops mx :=
  pb.loopW_done lastPos budget work _ _ _ _ _ _ _ h

theorem runW_none (pos lastPos : GV → Nat) (budget : Option Nat) :
    pb.runW pos lastPos budget none = pb.run pos lastPos budget :=
  pb.loopW_none lastPos budget _ _ _ _ _ _ _

theorem runW_done_ops {pos lastPos : GV → Nat} {budget : Option Nat} {w : Nat} {F S ops mx}
    (h : pb.runW pos lastPos budget (some w) = .done F S ops mx) : ops ≤ w :=
  pb.loopW_done_ops lastPos budget w _ _ _ _ _ _ _ (Nat.zero_le _) h

/-- Reading an output value off the final states. -/
theorem run_output {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos) {budget : Option Nat}
    {F S ops mx} (h : pb.run pos lastPos budget = .done F S ops mx) {u : GV}
    (hu : pb.out u = true) (huv : u ∈ pb.vars) (k : Nat) :
    (∃ s ∈ S, look u F s = k) ↔
      ∃ w, (∀ u ∈ pb.vars, w u ∈ pb.dom u) ∧ (∀ c ∈ pb.cs, c.eval w = true) ∧ w u = k := by
  obtain ⟨hout, hS⟩ := run_spec hp h
  have huF := hout u hu huv
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨w, h1, h2, rfl⟩ := (hS s).mp hs
    exact ⟨w, h1, h2, (look_map w F huF).symm⟩
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨F.map w, (hS _).mpr ⟨w, h1, h2, rfl⟩, look_map w F huF⟩

end Problem
end Cascade.Frontier
