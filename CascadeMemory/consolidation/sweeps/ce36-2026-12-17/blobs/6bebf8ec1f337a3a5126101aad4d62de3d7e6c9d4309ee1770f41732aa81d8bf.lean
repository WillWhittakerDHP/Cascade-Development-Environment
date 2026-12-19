import Cascade.Assembly
import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Tactic
import Lean
/-! CE-16 Tier 2: bounded unfolding of Cascade-owned definitions in theorem statements.
Unfolds non-recursive, non-instance, non-projection, non-irreducible definitions whose root namespace
is Cascade-owned, one level per round, up to `depth` rounds; stops at Mathlib/core constants. -/
open Lean Meta

namespace CE16

def ownedRoots : List String :=
  ["Audit", "Cascade", "Combined", "Form", "Inquiry", "Ops", "Organization", "Prep", "Reduce", "CascadeResearch"]

def owned (n : Name) : Bool := ownedRoots.contains n.getRoot.toString

def unfoldable (c : Name) : MetaM Bool := do
  if !owned c then return false
  let env ← getEnv
  let some (.defnInfo info) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← isProjectionFn c) then return false
  if (← getReducibilityStatus c) == .irreducible then return false
  if info.value.find? (fun e => match e with
      | .const n _ => n == c || n == ``WellFounded.fix
          || (n.toString.endsWith ".brecOn") || n.toString.endsWith "._unary"
      | _ => false) |>.isSome then return false
  if c.isInternal then return false
  return true

/-- One round: unfold every unfoldable head constant once (not re-visiting the result). -/
def round (e : Expr) : MetaM (Expr × Nat) := do
  let cnt ← IO.mkRef 0
  let e' ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c _ =>
      if ← unfoldable c then
        match ← (try deltaExpand? x catch _ => pure none) with
        | some y => cnt.modify (· + 1); return .done y.headBeta
        | none => return .continue
      else return .continue
    | _ => return .continue)
  return (e', ← cnt.get)
where
  deltaExpand? (x : Expr) : MetaM (Option Expr) := do
    let .const c us := x.getAppFn | return none
    let some info := (← getEnv).find? c | return none
    let some v := info.value? | return none
    return some ((v.instantiateLevelParams info.levelParams us).beta x.getAppArgs)

def unfoldN (e : Expr) (depth : Nat) : MetaM (Expr × Nat × Nat) := do
  let mut e := e; let mut total := 0; let mut used := 0
  for _ in [0:depth] do
    let (e', n) ← round e
    if n == 0 then break
    e := e'; total := total + n; used := used + 1
  return (e, total, used)

def jsonStr (s : String) : String := Json.compress (Json.str s)

/-- Write one JSON line per owned theorem of the given modules (or all owned) to `out`. -/
def extract (out : System.FilePath) (depth : Nat) (onlyNames : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let h ← IO.FS.Handle.mk out .write
  let t0 ← IO.monoMsNow
  let mut n := 0; let mut changed := 0; let mut failed := 0
  let cands : List (Name × ConstantInfo) ← if onlyNames.isEmpty then pure env.constants.toList
    else pure (onlyNames.filterMap fun c => (env.find? c).map (c, ·))
  for (c, ci) in cands do
    let .thmInfo info := ci | continue
    if !owned c || c.isInternal then continue
    if !onlyNames.isEmpty && !onlyNames.contains c then continue
    n := n + 1
    try
      let (e, k, used) ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 2000000 }) <|
        unfoldN info.type depth
      let fmt ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.deepTerms true) (ppExpr e)
      let mod := match env.getModuleIdxFor? c with
        | some i => env.header.moduleNames[i.toNat]!.toString | none => "(this file)"
      if k > 0 then changed := changed + 1
      h.putStrLn s!"\{\"name\":{jsonStr c.toString},\"module\":{jsonStr mod},\"unfolds\":{k},\"rounds\":{used},\"type\":{jsonStr ((toString fmt).replace "\n" " ")}}"
    catch ex =>
      failed := failed + 1
      h.putStrLn s!"\{\"name\":{jsonStr c.toString},\"error\":{jsonStr (← ex.toMessageData.toString)}}"
  h.flush
  let t1 ← IO.monoMsNow
  IO.println s!"theorems {n} changed {changed} failed {failed} ms {t1 - t0}"

end CE16

/-!
# B3-A10 · Records about histories: shared witnesses, alignments, silence and coverage

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

A record is not a view of a history.  Following the preparation's `Records/Constraint.lean`, a clause
is read on a history *together with an assignment of the record's names to occurrences*.  This module
proves the general laws behind that reading on N-r2, and extends it to records made by different
sources whose names must be aligned.

* **Shared witnesses.**  A record is satisfied when one assignment serves every clause (`Sat`).
  Satisfying the clauses separately is weaker (`sat_imp_sepSat`) and strictly so when clauses share a
  name (`Twice.shared_name_separates`).  Clauses reading disjoint names combine by intersection
  (`sat_append_of_disjoint`): this is the exact condition under which "project then join" is safe.
* **Alignments between sources.**  Two records keep their own names; a supplied alignment `ρ` says
  which names denote one occurrence (`SatAligned`).  Global identifiers are one representation of an
  alignment: an alignment is induced by global identifiers exactly when it is *difunctional*
  (`globalIds_iff_difunctional`), and satisfaction never distinguishes an alignment from the equality
  it generates, so a non-difunctional "not identified" can never be expressed by alignment alone
  (`satAligned_closed`).  Distinctness is a separate clause.
* **Same, different or unsupplied.**  For one pair of names, leaving the alignment unsupplied admits
  exactly the union of "same occurrence" and "different occurrences" (`unknown_eq_union`).  With a
  coverage clause, corroboration of one occurrence and two occurrences give different counts
  (`Corroboration.count_fields`); unsupplied alignment gives both.  Unsupplied alignment is not a
  third answer, and a copy is not an independent witness unless distinctness is supplied.
* **Silence and coverage.**  Silence of a detector that sees exactly what occurs within its coverage
  settles "nothing occurred in `S`" exactly when `S` is covered (`silence_settles_iff`); a detector
  that may miss what it covers settles nothing by silence (`silence_with_misses`).  This is the
  detection premise A05's review asks to keep explicit.
-/

set_option autoImplicit false

namespace CascadeResearch.Records

open Cascade.Answer

/-! ## Clauses with shared witnesses -/

variable {H N O : Type}

/-- A clause reads a history together with an assignment of the record's names to occurrences. -/
abbrev Clause (H N O : Type) := H → (N → O) → Prop

/-- A record is satisfied when one assignment serves every clause. -/
def Sat (cs : List (Clause H N O)) (h : H) : Prop := ∃ w, ∀ c ∈ cs, c h w

/-- Each clause is satisfied by an assignment of its own. -/
def SepSat (cs : List (Clause H N O)) (h : H) : Prop := ∀ c ∈ cs, ∃ w, c h w

theorem sat_imp_sepSat {cs : List (Clause H N O)} {h : H} (hs : Sat cs h) : SepSat cs h :=
  fun c hc => let ⟨w, hw⟩ := hs; ⟨w, hw c hc⟩

/-- The clause depends on the assignment only through the names in `Ns`. -/
def ReadsOnly (c : Clause H N O) (Ns : Set N) : Prop :=
  ∀ h w w', (∀ n ∈ Ns, w n = w' n) → (c h w ↔ c h w')

/-- **Clauses about disjoint names combine by intersection.** -/
theorem sat_append_of_disjoint {cs₁ cs₂ : List (Clause H N O)} {N₁ N₂ : Set N}
    (h₁ : ∀ c ∈ cs₁, ReadsOnly c N₁) (h₂ : ∀ c ∈ cs₂, ReadsOnly c N₂) (hd : Disjoint N₁ N₂) (h : H) :
    Sat (cs₁ ++ cs₂) h ↔ Sat cs₁ h ∧ Sat cs₂ h := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w, fun c hc => hw c (List.mem_append_left _ hc)⟩,
      ⟨w, fun c hc => hw c (List.mem_append_right _ hc)⟩⟩
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨fun n => if n ∈ N₁ then w₁ n else w₂ n, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact (h₁ c hc h _ _ fun n hn => by simp [hn]).2 (hw₁ c hc)
    · refine (h₂ c hc h _ _ fun n hn => ?_).2 (hw₂ c hc)
      have : n ∉ N₁ := fun h' => Set.disjoint_left.1 hd h' hn
      simp [this]

namespace Twice

/-- A history: the times of the occurrences of one operation, by position. -/
abbrev Hist := List ℕ

/-- "The occurrence I call `n` was at a time in `[a, b]`." -/
def at_ (n : Fin 2) (a b : ℕ) : Clause Hist (Fin 2) ℕ :=
  fun h w => ∃ t, h[w n]? = some t ∧ a ≤ t ∧ t ≤ b

/-- **A shared name separates joint from separate satisfaction.**  "`0` was at or after `4`" and "`0`
was at or before `2`" are each satisfied by the history with occurrences at `1` and `5`; no single
occurrence does both.  Under two names the record is satisfied. -/
theorem shared_name_separates :
    SepSat [at_ 0 4 100, at_ 0 0 2] [1, 5] ∧ ¬ Sat [at_ 0 4 100, at_ 0 0 2] [1, 5] ∧
      Sat [at_ 0 4 100, at_ 1 0 2] [1, 5] := by
  refine ⟨?_, ?_, ⟨fun n => if n = 0 then 1 else 0, ?_⟩⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨fun _ => 1, 5, rfl, by norm_num, by norm_num⟩
    · exact ⟨fun _ => 0, 1, rfl, by norm_num, by norm_num⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, ht, h1, -⟩ := hw _ (List.mem_cons_self)
    obtain ⟨t', ht', -, h2⟩ := hw _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rw [ht] at ht'
    cases ht'
    omega
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨5, rfl, by norm_num, by norm_num⟩
    · exact ⟨1, rfl, by norm_num, by norm_num⟩

end Twice

/-! ## Aligning the names of two sources -/

variable {N₁ N₂ : Type}

/-- Two records with their own names, satisfied together under the alignment `ρ`: names related by `ρ`
denote one occurrence. -/
def SatAligned (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (h : H) :
    Prop :=
  ∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧ ∀ n m, ρ n m → w₁ n = w₂ m

/-- An alignment is difunctional: if `n ~ m`, `n' ~ m` and `n' ~ m'`, then `n ~ m'`. -/
def Difunctional (ρ : N₁ → N₂ → Prop) : Prop := ∀ n n' m m', ρ n m → ρ n' m → ρ n' m' → ρ n m'

/-- **Global identifiers represent exactly the difunctional alignments.** -/
theorem globalIds_iff_difunctional (ρ : N₁ → N₂ → Prop) :
    (∃ (G : Type) (ι₁ : N₁ → G) (ι₂ : N₂ → G), ∀ n m, ρ n m ↔ ι₁ n = ι₂ m) ↔ Difunctional ρ := by
  classical
  constructor
  · rintro ⟨G, ι₁, ι₂, hι⟩ n n' m m' h1 h2 h3
    rw [hι] at h1 h2 h3 ⊢
    rw [h1, ← h2, h3]
  · intro hd
    refine ⟨Set N₂ ⊕ (N₁ ⊕ N₂),
      fun n => if ∃ m, ρ n m then Sum.inl {m | ρ n m} else Sum.inr (Sum.inl n),
      fun m => if ∃ n, ρ n m then Sum.inl {m' | ∃ n, ρ n m ∧ ρ n m'} else Sum.inr (Sum.inr m), ?_⟩
    intro n m
    dsimp only
    constructor
    · intro h
      rw [if_pos ⟨m, h⟩, if_pos ⟨n, h⟩]
      congr 1
      ext m'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h'; exact ⟨n, h, h'⟩
      · rintro ⟨n', h1, h2⟩; exact hd n n' m m' h h1 h2
    · intro h
      by_cases hn : ∃ m, ρ n m <;> by_cases hm : ∃ n, ρ n m <;> simp only [hn, hm, if_true,
        if_false, reduceCtorEq, Sum.inr.injEq] at h
      · have : m ∈ {m' | ∃ n, ρ n m ∧ ρ n m'} := let ⟨n', h'⟩ := hm; ⟨n', h', h'⟩
        rw [← Sum.inl.inj h] at this
        exact this

/-- The equality an alignment generates, read on assignments, is difunctional. -/
theorem satAligned_closed (ρ : N₁ → N₂ → Prop) (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O))
    (h : H) :
    SatAligned ρ R₁ R₂ h ↔
      ∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧
        Difunctional (fun n m => w₁ n = w₂ m) ∧ ∀ n m, ρ n m → w₁ n = w₂ m := by
  constructor
  · rintro ⟨w₁, w₂, h1, h2, h3⟩
    exact ⟨w₁, w₂, h1, h2, fun n n' m m' a b c => by simp only at a b c ⊢; rw [a, ← b, c], h3⟩
  · rintro ⟨w₁, w₂, h1, h2, -, h3⟩; exact ⟨w₁, w₂, h1, h2, h3⟩

/-- **Unsupplied alignment of one pair is the union of the two definite alignments.** -/
theorem unknown_eq_union (R₁ : List (Clause H N₁ O)) (R₂ : List (Clause H N₂ O)) (n : N₁) (m : N₂) (h : H) :
    SatAligned (fun _ _ => False) R₁ R₂ h ↔
      SatAligned (fun a b => a = n ∧ b = m) R₁ R₂ h ∨
        (∃ w₁ w₂, (∀ c ∈ R₁, c h w₁) ∧ (∀ c ∈ R₂, c h w₂) ∧ w₁ n ≠ w₂ m) := by
  constructor
  · rintro ⟨w₁, w₂, h1, h2, -⟩
    by_cases he : w₁ n = w₂ m
    · exact Or.inl ⟨w₁, w₂, h1, h2, by rintro a b ⟨rfl, rfl⟩; exact he⟩
    · exact Or.inr ⟨w₁, w₂, h1, h2, he⟩
  · rintro (⟨w₁, w₂, h1, h2, -⟩ | ⟨w₁, w₂, h1, h2, -⟩) <;> exact ⟨w₁, w₂, h1, h2, fun _ _ h => h.elim⟩

namespace Corroboration

/-- A history: the set of times at which a leak occurred (one occurrence per time). -/
abbrev Hist := Finset ℕ

/-- Source 1 reports a leak `a` during `[0, 2]`; source 2 reports a leak `b` during `[1, 3]` and covers
`[0, 3]`: every leak there is `a` or `b`.  **The coverage clause is phrased in both sources' names**, so
it is itself a supplied attribution of coverage across sources.  If coverage is attributed to source 2 in
its own names only, the content forces the alignment (the critic's
`RecordsProbe.own_coverage_forces_alignment`). -/
def cases (rel : ℕ → ℕ → Prop) : Set Hist :=
  {h | ∃ a b, a ∈ h ∧ a ≤ 2 ∧ b ∈ h ∧ 1 ≤ b ∧ b ≤ 3 ∧ rel a b ∧ ∀ t ∈ h, t ≤ 3 → t = a ∨ t = b}

/-- How many leaks during `[0, 3]`. -/
def count (h : Hist) : ℕ := (h.filter (· ≤ 3)).card

theorem count_pair {h : Hist} {a b : ℕ} (ha : a ∈ h) (ha3 : a ≤ 3) (hb : b ∈ h) (hb3 : b ≤ 3)
    (hcov : ∀ t ∈ h, t ≤ 3 → t = a ∨ t = b) : h.filter (· ≤ 3) = {a, b} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  CE16.extract "/work/scratch/t2_exp.jsonl" 3
    [``CascadeResearch.Records.globalIds_iff_difunctional, ``Cascade.Assembly.eqRep_iff_difunctional]
  IO.println (← IO.FS.readFile "/work/scratch/t2_exp.jsonl")
