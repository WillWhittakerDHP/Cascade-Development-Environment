import Cascade.Frontier
import Mathlib.Data.List.Sections
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Cascade.Cost — a proved bound on the operation counter of the executed frontier program

The frontier program (`Cascade.Frontier.Problem.loop`) accumulates an operation counter `ops`
computed from the sizes it actually touches at each step `i` (variable `v`, frontier `F`,
states `S`, new constraints `N`, next frontier `F'`):

  `|S|·|dom v|·(1 + Σ_{c∈N} size c + |F'|) + (|due| + 1) + |ext|`,   `|ext| ≤ |S|·|dom v|`.

**Theorem `loop_ops_le`** (formal): if the loop finishes, the counter is at most
`costBound`, an explicit expression computed from the ordering, the domains and the
constraints alone — states are replaced by the product of the frontier domains:

  `Σ_i [(Π_{u∈F_i} |dom u|) · |dom v_i| · (2 + Σ_{c∈N_i} size c + |F_{i+1}|) + |due_i| + 1]`,
where `Σ_i |due_i| ≤ |cs|` (each constraint is due exactly once).

The key lemma is that every state list is duplicate-free (`uniq_nodup`) and consists of value
vectors drawn from the frontier domains, so `|S_i| ≤ Π_{u∈F_i} |dom u|` (`states_le_prod`).

**Not proved here** (stated in COMPUTATION_AND_COST.md as unverified analysis): that machine time
is proportional to `ops` — the counter does not include the `O(m log m)` comparisons of the
sort in `uniq` or the `O(|F|)` cost of each `look`; nor any bound on the grounding step
(`Cascade.compile`), which is measured, not certified.
-/

namespace Cascade.Frontier.Problem
open Cascade G

/-! ## `lexLe` is a total order; `uniq` returns a duplicate-free list -/

theorem lexLe_total : ∀ a b : List Nat, (lexLe a b || lexLe b a) = true
  | [], _ => by simp [lexLe]
  | _ :: _, [] => by simp [lexLe]
  | a :: as, b :: bs => by
    simp only [lexLe]
    by_cases h1 : a < b
    · simp [h1]
    · by_cases h2 : a = b
      · subst h2; simpa using lexLe_total as bs
      · have h3 : b < a := by omega
        simp [h1, h2, h3]

theorem lexLe_trans : ∀ a b c : List Nat, lexLe a b = true → lexLe b c = true → lexLe a c = true
  | [], _, _, _, _ => by simp [lexLe]
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLe] at h1 h2 ⊢
    by_cases hab : a < b
    · have : a < c := by
        by_cases hbc : b < c
        · omega
        · by_cases e : b = c
          · omega
          · simp [hbc, e] at h2
      simp [this]
    · by_cases eab : a = b
      · subst eab
        simp only [hab, ite_false, ite_true] at h1
        by_cases hac : a < c
        · simp [hac]
        · by_cases eac : a = c
          · subst eac; simp only [hac, ite_false, ite_true] at h2 ⊢
            exact lexLe_trans as bs cs h1 h2
          · simp [hac, eac] at h2
      · simp [hab, eab] at h1

theorem lexLe_antisymm : ∀ a b : List Nat, lexLe a b = true → lexLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lexLe] at h
  | _ :: _, [], h, _ => by simp [lexLe] at h
  | a :: as, b :: bs, h1, h2 => by
    simp only [lexLe] at h1 h2
    by_cases hab : a < b
    · have : ¬ b < a := by omega
      have : b ≠ a := by omega
      simp_all
    · by_cases eab : a = b
      · subst eab
        simp only [hab, ite_false, ite_true] at h1 h2
        rw [lexLe_antisymm as bs h1 h2]
      · simp [hab, eab] at h1

theorem mem_of_mem_dedupAdj {l : List (List Nat)} {x : List Nat} (h : x ∈ dedupAdj l) : x ∈ l :=
  (mem_dedupAdj l x).mp h

theorem dedupAdj_nodup : ∀ (l : List (List Nat)), l.Pairwise (fun a b => lexLe a b = true) →
    (dedupAdj l).Nodup
  | [], _ => by simp [dedupAdj]
  | [a], _ => by simp [dedupAdj]
  | a :: b :: l, hp => by
    have hp' : (b :: l).Pairwise (fun a b => lexLe a b = true) := (List.pairwise_cons.mp hp).2
    simp only [dedupAdj]
    split
    · exact dedupAdj_nodup (b :: l) hp'
    · rename_i hab
      refine List.Nodup.cons ?_ (dedupAdj_nodup (b :: l) hp')
      intro ha
      have ha' := mem_of_mem_dedupAdj ha
      rcases List.mem_cons.mp ha' with rfl | hal
      · exact hab rfl
      · have h1 : lexLe a b = true := (List.pairwise_cons.mp hp).1 b (by simp)
        have h2 : lexLe b a = true := (List.pairwise_cons.mp hp').1 a hal
        exact hab (lexLe_antisymm a b h1 h2)

theorem uniq_nodup (l : List (List Nat)) : (uniq l).Nodup :=
  dedupAdj_nodup _ (List.pairwise_mergeSort lexLe_trans lexLe_total l)

/-! ## Counting value vectors -/

theorem sum_map_const_nat {α : Type} (c : Nat) : ∀ (L : List α), (L.map (fun _ => c)).sum = L.length * c
  | [] => by simp
  | _ :: L => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const_nat c L]; ring

theorem length_sections : ∀ (L : List (List Nat)), L.sections.length = (L.map List.length).prod
  | [] => by simp [List.sections]
  | l :: L => by
    simp only [List.sections, List.map_cons, List.prod_cons]
    rw [List.length_flatMap]
    simp only [List.length_map]
    rw [sum_map_const_nat, length_sections L, Nat.mul_comm]

/-- Product of the frontier domain sizes. -/
def prodDom (pb : Problem) (F : List GV) : Nat := (F.map (fun u => (pb.dom u).length)).prod

theorem forall₂_map_dom (w : GV → Nat) (dom : GV → List Nat) : ∀ (F : List GV),
    (∀ u ∈ F, w u ∈ dom u) → List.Forall₂ (fun x l => x ∈ l) (F.map w) (F.map dom)
  | [], _ => List.Forall₂.nil
  | u :: F, h => List.Forall₂.cons (h u (by simp))
      (forall₂_map_dom w dom F (fun x hx => h x (by simp [hx])))

theorem states_le_prod (pb : Problem) {P F : List GV} {S : List (List Nat)}
    (hI : pb.Inv P F S) (hnd : S.Nodup) : S.length ≤ pb.prodDom F := by
  obtain ⟨hFP, _, hS⟩ := hI
  have hsub : ∀ s ∈ S, s ∈ (F.map pb.dom).sections := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := (hS s).mp hs
    rw [List.mem_sections]
    exact forall₂_map_dom w pb.dom F (fun u hu => hw.1 u (hFP u hu))
  have := (hnd.subperm hsub).length_le
  rw [length_sections, List.map_map] at this
  exact this

/-! ## The explicit bound and the theorem -/

/-- Next frontier (as in `step`). -/
def nextF (pb : Problem) (lastPos : GV → Nat) (i : Nat) (v : GV) (F : List GV) : List GV :=
  (F ++ [v]).filter (fun u => pb.out u || decide (i + 1 ≤ lastPos u))

theorem step_fst (pb : Problem) (N k lastPos i v F S) :
    (pb.step N k lastPos i v F S).1 = pb.nextF lastPos i v F := rfl

/-- **The explicit cost expression**, computed without any states. -/
def costBound (pb : Problem) (lastPos : GV → Nat) :
    Nat → List (G × Nat) → List GV → List GV → Nat
  | _, _, [], _ => 0
  | i, pend, v :: rest, F =>
    let F' := pb.nextF lastPos i v F
    pb.prodDom F * (pb.dom v).length * (2 + ((dueG i pend).map G.size).sum + F'.length) +
      ((dueNow i pend).length + 1) + costBound pb lastPos (i + 1) (dueLater i pend) rest F'

theorem step_ops_le (pb : Problem) (N : List G) (k : Nat) (lastPos i v F) (S : List (List Nat)) :
    (pb.step N k lastPos i v F S).2.2 ≤
      S.length * (pb.dom v).length *
        (2 + (N.map G.size).sum + (pb.nextF lastPos i v F).length) + k := by
  simp only [step, nextF]
  have hext : ∀ (S : List (List Nat)) (f : List Nat → Nat → Option (List Nat)),
      (S.flatMap (fun s => (pb.dom v).filterMap (f s))).length ≤ S.length * (pb.dom v).length := by
    intro S f
    induction S with
    | nil => simp
    | cons s S ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := List.length_filterMap_le (f s) (pb.dom v)
      rw [Nat.succ_mul]; omega
  have := hext S (fun s x =>
    if N.all (fun c => c.eval (look · (F ++ [v]) (s ++ [x]))) then
      some (((F ++ [v]).filter (fun u => pb.out u || decide (i + 1 ≤ lastPos u))).map
        (look · (F ++ [v]) (s ++ [x])))
    else none)
  nlinarith [this]

/-- **Formal cost theorem.** Along any finished run from an invariant state, the operation
counter grows by at most `costBound`. -/
theorem loop_ops_le (pb : Problem) {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    (budget : Option Nat) :
    ∀ (rest P F : List GV) (pend : List (G × Nat)) (S : List (List Nat)) (ops mx : Nat),
      pb.vars = P ++ rest → pb.Inv P F S → pb.PendOK pos P.length pend → S.Nodup →
      ∀ F' S' ops' mx', pb.loop lastPos budget P.length pend rest F S ops mx =
        .done F' S' ops' mx' →
        ops' ≤ ops + costBound pb lastPos P.length pend rest F
  | [], P, F, pend, S, ops, mx, _, _, _, _, F', S', ops', mx', h => by
    simp only [loop, Result.done.injEq] at h
    obtain ⟨-, -, rfl, -⟩ := h
    simp [costBound]
  | v :: rest, P, F, pend, S, ops, mx, hsplit, hI, hpend, hnd, F', S', ops', mx', h => by
    have hI' := inv_step hp hsplit hI (dueG P.length pend) ((dueNow P.length pend).length + 1)
      (hpend.dueG_spec hp hsplit)
    have hsplit' : pb.vars = (P ++ [v]) ++ rest := by simp [hsplit]
    have hlen : (P ++ [v]).length = P.length + 1 := by simp
    have hpend' : pb.PendOK pos (P ++ [v]).length (dueLater P.length pend) := by
      rw [hlen]; exact hpend.later
    have hS := states_le_prod pb hI hnd
    have hst := step_ops_le pb (dueG P.length pend) ((dueNow P.length pend).length + 1)
      lastPos P.length v F S
    have hnd' : (pb.step (dueG P.length pend) ((dueNow P.length pend).length + 1) lastPos
        P.length v F S).2.1.Nodup := uniq_nodup _
    have hmono : S.length * (pb.dom v).length *
        (2 + ((dueG P.length pend).map G.size).sum + (pb.nextF lastPos P.length v F).length) ≤
        pb.prodDom F * (pb.dom v).length *
        (2 + ((dueG P.length pend).map G.size).sum + (pb.nextF lastPos P.length v F).length) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    simp only [loop] at h
    have key : ∀ h' : pb.loop lastPos budget (P.length + 1) (dueLater P.length pend) rest
        (pb.step (dueG P.length pend) ((dueNow P.length pend).length + 1) lastPos P.length v F S).1
        (pb.step (dueG P.length pend) ((dueNow P.length pend).length + 1) lastPos P.length v F S).2.1
        (ops + (pb.step (dueG P.length pend) ((dueNow P.length pend).length + 1) lastPos
          P.length v F S).2.2)
        (max mx (pb.step (dueG P.length pend) ((dueNow P.length pend).length + 1) lastPos
          P.length v F S).2.1.length) = .done F' S' ops' mx',
        ops' ≤ ops + costBound pb lastPos P.length pend (v :: rest) F := by
      intro h'
      rw [← hlen] at h'
      have := loop_ops_le pb hp budget rest (P ++ [v]) _ _ _ _ _ hsplit' hI' hpend' hnd'
        F' S' ops' mx' h'
      rw [hlen, step_fst] at this
      simp only [costBound]
      omega
    split at h
    · split at h
      · cases h
      · exact key h
    · exact key h

/-- The run-level statement: the counter returned by a finished `Frontier.Problem.run` is bounded by the
explicit expression on the whole ordering. -/
theorem run_ops_le (pb : Problem) {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {budget : Option Nat} {F S ops mx} (h : pb.run pos lastPos budget = .done F S ops mx) :
    ops ≤ costBound pb lastPos 0 (pb.sortedAnnot pos) pb.vars [] := by
  have hnd : (if pb.closedOK then [[]] else ([] : List (List Nat))).Nodup := by
    split <;> simp
  have := loop_ops_le pb hp budget pb.vars [] [] _ _ 0 1 (by simp) inv_base (pb.pendOK_init pos)
    hnd F S ops mx h
  simpa using this

end Cascade.Frontier.Problem
