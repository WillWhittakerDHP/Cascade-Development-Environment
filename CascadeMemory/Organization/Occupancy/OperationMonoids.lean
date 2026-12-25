import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Organization.Occupancy.Replacement
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The monoids of repairs and installations under total occupancy

*Constituent repairs with installations.*  A word acts by its last repair of each constituent and its last
installation at each role (`Replacement.runRI_action_eq_iff`).  Such data come from a word iff they have finitely
many entries (`exists_lastWrite_iff`), so the monoid is the whole product of last-write data when there are
finitely many roles and constituents, and not otherwise if there are a constituent and a condition.  For finite
types, with two constituents and two conditions, there are `(|V| + 1) ^ |K| * (|K| + 1) ^ |R|` actions
(`card_runRI`).  An earlier copy of a repeated word is lost (`runRI_absorb`): `xyx = yx` in this monoid and in
every quotient of it.

*Role repairs with installations.*  `xyx = yx` holds between role repairs (`Replacement.repairRole_absorb`) and
fails for a role repair and an installation at the role (`role_ins_role_ne`), so this monoid is no quotient of the
other when there are a role, two constituents and two conditions.  No bound on the length of equations serves all
finite `K`: a word that repairs every constituent in turn loses what was repaired before it, and shorter equations
do not give this (`not_conGen_short`).  The wanted statement `roleInstall_presentation` says that for one `N` the
equations of length at most `N + 2 * |K|` present the monoid.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.Replacement

variable {R K V : Type} [DecidableEq R] [DecidableEq K]

theorem exists_lastWrite_iff {p : K → Option V} {q : R → Option K} :
    (∃ w : List (RIOp R K V), (∀ k, lastRep k w = p k) ∧ ∀ r, lastIns r w = q r) ↔
      {k | p k ≠ none}.Finite ∧ {r | q r ≠ none}.Finite := by
  refine ⟨fun ⟨w, h, h'⟩ => ?_, fun ⟨hp, hq⟩ => ?_⟩
  · simp only [← h, ← h']
    clear h h'
    induction w with
    | nil => simp [lastRep, lastIns]
    | cons a w ih =>
      rcases a with ⟨j, v⟩ | ⟨s, j⟩
      · exact ⟨(ih.1.insert j).subset fun k => by simp only [lastRep, headRep]; grind,
          by simpa [lastIns, headIns] using ih.2⟩
      · exact ⟨by simpa [lastRep, headRep] using ih.1,
          (ih.2.insert s).subset fun r => by simp only [lastIns, headIns]; grind⟩
  have h1 (l : List K) : ∃ w : List (RIOp R K V),
      (∀ k, lastRep k w = if k ∈ l then p k else none) ∧ ∀ r, lastIns r w = none := by
    induction l with
    | nil => exact ⟨[], by simp [lastRep, lastIns]⟩
    | cons j l ih =>
      obtain ⟨w, h, h'⟩ := ih
      rcases e : p j with _ | v
      · exact ⟨w, by grind, h'⟩
      · exact ⟨.rep j v :: w, by simp only [lastRep, headRep]; grind, by simp [lastIns, headIns, h']⟩
  have h2 (l : List R) : ∃ w : List (RIOp R K V),
      (∀ r, lastIns r w = if r ∈ l then q r else none) ∧ ∀ k, lastRep k w = none := by
    induction l with
    | nil => exact ⟨[], by simp [lastRep, lastIns]⟩
    | cons s l ih =>
      obtain ⟨w, h, h'⟩ := ih
      rcases e : q s with _ | k
      · exact ⟨w, by grind, h'⟩
      · exact ⟨.ins s k :: w, by simp only [lastIns, headIns]; grind, by simp [lastRep, headRep, h']⟩
  obtain ⟨u, hu, hu'⟩ := h1 hp.toFinset.toList
  obtain ⟨w, hw, hw'⟩ := h2 hq.toFinset.toList
  refine ⟨u ++ w, fun k => ?_, fun r => ?_⟩
  · simp [lastRep_append, hu, hw', eq_comm]
  · simp [lastIns_append, hu', hw, eq_comm]

theorem card_runRI [Finite R] [Finite K] [Finite V] [Nontrivial K] [Nontrivial V] :
    Nat.card (Set.range fun (w : List (RIOp R K V)) (σ : Config R K V) => runRI σ w) =
      (Nat.card V + 1) ^ Nat.card K * (Nat.card K + 1) ^ Nat.card R := by
  choose w hw using fun x : (K → Option V) × (R → Option K) =>
    exists_lastWrite_iff.2 ⟨Set.toFinite {k | x.1 k ≠ none}, Set.toFinite {r | x.2 r ≠ none}⟩
  have e : Function.Bijective fun x => (⟨_, w x, rfl⟩ : Set.range fun w (σ : Config R K V) => runRI σ w) := by
    refine ⟨fun x y h => ?_, ?_⟩
    · obtain ⟨h, h'⟩ := (runRI_action_eq_iff _ _).1 (Subtype.ext_iff.1 h)
      exact Prod.ext (funext fun k => by rw [← (hw x).1, h, (hw y).1])
        (funext fun r => by rw [← (hw x).2, h', (hw y).2])
    · rintro ⟨_, u, rfl⟩
      exact ⟨(fun k => lastRep k u, fun r => lastIns r u), Subtype.ext ((runRI_action_eq_iff _ _).2 (hw _))⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ e)]
  simp [Nat.card_prod, Nat.card_fun, Finite.card_option]

theorem runRI_absorb (x y : List (RIOp R K V)) (σ : Config R K V) :
    runRI σ (x ++ y ++ x) = runRI σ (y ++ x) := by
  simp only [runRI_eq_lastWrite, lastRep_append, lastIns_append]
  congr 1 <;> funext i
  · cases lastIns i x <;> simp
  · cases lastRep i x <;> simp

theorem role_ins_role_ne [Nontrivial K] [Nontrivial V] (r : R) (k : K) (v : V) :
    ∃ σ : Config R K V, runOps σ [.role r v, .ins r k, .role r v] ≠ runOps σ [.ins r k, .role r v] := by
  obtain ⟨j, hj⟩ := exists_ne k
  obtain ⟨u, hu⟩ := exists_ne v
  refine ⟨⟨fun _ => j, fun _ => u⟩, fun h => hu ?_⟩
  simpa [runOps, Op.act, repairRole, install, repair, hj] using (congrFun (congrArg Config.cond h) j).symm

/-- The equations between words of role repairs and installations, of length at most `N`, that hold in every
configuration. -/
def Short (N : ℕ) (u u' : FreeMonoid (Op R K V)) : Prop :=
  u.length ≤ N ∧ u'.length ≤ N ∧ ∀ σ : Config R K V, runOps σ u.toList = runOps σ u'.toList

/-- With one role: the last repair before the first installation. -/
def early : List (Op Unit K V) → Option V
  | [] => none
  | .role _ v :: w => (early w).or (some v)
  | .ins _ _ :: _ => none

/-- With one role: whether a word installs anything. -/
def Installs (w : List (Op Unit K V)) : Prop := ∃ k, .ins () k ∈ w

omit [DecidableEq K] in
theorem early_append (u w : List (Op Unit K V)) :
    (Installs u → early (u ++ w) = early u) ∧ (¬ Installs u → early (u ++ w) = (early w).or (early u)) := by
  induction u with
  | nil => simp [Installs, early]
  | cons a u ih =>
    cases a
    · exact ⟨fun h => by simp [early, ih.1 (by simpa [Installs] using h)],
        fun h => by simp [early, ih.2 (by simpa [Installs] using h)]⟩
    · simp [Installs, early]

theorem runOps_unused {k : K} (w : List (Op Unit K V)) (hw : .ins () k ∉ w) (σ : Config Unit K V) :
    (σ.occ () ≠ k → (runOps σ w).occ () ≠ k ∧ (runOps σ w).cond k = σ.cond k) ∧
      (σ.occ () = k → ((runOps σ w).occ () = k ↔ ¬ Installs w) ∧
        (runOps σ w).cond k = (early w).getD (σ.cond k)) := by
  induction w generalizing σ with
  | nil => simp [runOps, Installs, early]
  | cons a w ih =>
    have ih := ih (fun h => hw (List.mem_cons_of_mem _ h)) (a.act σ)
    change (_ → (runOps (a.act σ) w).occ () ≠ k ∧ (runOps (a.act σ) w).cond k = _) ∧
      (_ → ((runOps (a.act σ) w).occ () = k ↔ _) ∧ (runOps (a.act σ) w).cond k = _)
    rcases a with ⟨_, v⟩ | ⟨_, j⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · simpa [Op.act, repairRole, repair, h.symm] using ih.1 h
      · have := ih.2 h
        refine ⟨by simpa [Installs] using this.1, this.2.trans ?_⟩
        cases e : early w <;> simp [early, e, Op.act, repairRole, repair, h]
    · have hj : j ≠ k := fun h => hw (h ▸ List.mem_cons_self)
      have := ih.1 (by simpa [Op.act, install] using hj)
      exact ⟨fun _ => this, fun _ => ⟨iff_of_false this.1 fun h => h ⟨j, List.mem_cons_self⟩, this.2⟩⟩

theorem not_conGen_short [Finite K] [Nontrivial V] {N : ℕ} (hN : 2 * N < Nat.card K) :
    ∃ w w' : FreeMonoid (Op Unit K V), (∀ σ : Config Unit K V, runOps σ w.toList = runOps σ w'.toList) ∧
      ¬ conGen (Short N) w w' := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let all (l : List K) : List (Op Unit K V) := l.flatMap fun k => [.ins () k, .role () v]
  have hall (l : List K) (σ σ' : Config Unit K V) (ho : σ.occ = σ'.occ)
      (hc : ∀ k ∉ l, σ.cond k = σ'.cond k) : runOps σ (all l) = runOps σ' (all l) := by
    induction l generalizing σ σ' with
    | nil => exact Config.ext' ho (funext fun k => hc k (by simp))
    | cons j l ih =>
      refine ih (repairRole () v (install () j σ)) (repairRole () v (install () j σ')) ?_ fun k hk => ?_
      · simp [repairRole, repair, install, ho]
      · by_cases h : k = j <;> simp [repairRole, repair, install, h]
        exact hc k (by simp [h, hk])
  let c : Con (FreeMonoid (Op Unit K V)) :=
    { r := fun u u' => (Installs u.toList ↔ Installs u'.toList) ∧ early u.toList = early u'.toList
      iseqv := ⟨fun _ => ⟨.rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩
      mul' := fun {u u' w w'} h h' => by
        have hi (u w : List (Op Unit K V)) : Installs (u ++ w) ↔ Installs u ∨ Installs w := by
          simp [Installs, exists_or]
        refine ⟨by simp only [FreeMonoid.toList_mul, hi, h.1, h'.1], ?_⟩
        simp only [FreeMonoid.toList_mul]
        by_cases hu : Installs u.toList
        · rw [(early_append _ _).1 hu, (early_append _ _).1 (h.1.1 hu), h.2]
        · rw [(early_append _ _).2 hu, (early_append _ _).2 (mt h.1.2 hu), h.2, h'.2] }
  have hle : conGen (Short N) ≤ c := Con.conGen_le.2 fun u u' ⟨hu, hu', h⟩ => by
    let f : Op Unit K V → Option K := fun | .ins _ k => some k | _ => none
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ((u.toList ++ u'.toList).filterMap f).toFinset) (t := Finset.univ) (by
        refine ((List.toFinset_card_le _).trans (List.length_filterMap_le _ _)).trans_lt ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, List.length_append]
        exact lt_of_le_of_lt ((add_le_add hu hu').trans_eq (two_mul N).symm) hN)
    have hk' (a) (ha : a ∈ u.toList ++ u'.toList) : a ≠ .ins () k := fun e =>
      hk (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, ha, by simp [e, f]⟩))
    have key x := (runOps_unused u.toList (fun h => hk' _ (by simp [h]) rfl) ⟨fun _ => k, fun _ => x⟩).2 rfl
    have key' x := (runOps_unused u'.toList (fun h => hk' _ (by simp [h]) rfl) ⟨fun _ => k, fun _ => x⟩).2 rfl
    simp only [h] at key
    exact ⟨not_iff_not.1 ((key v).1.symm.trans (key' v).1),
      option_eq_of_getD_eq fun x => (key x).2.symm.trans (key' x).2⟩
  refine ⟨.ofList (.role () v :: all Finset.univ.toList), .ofList (all Finset.univ.toList), fun σ =>
    hall _ (repairRole () v σ) σ rfl (by simp), fun h => ?_⟩
  have := (hle h).2
  cases e : (Finset.univ : Finset K).toList <;> simp [e, all, early] at this

/-- For infinite `K` the bound on the length is `N`, since then `Nat.card K = 0`. -/
def roleInstall_presentation : Cascade.Wanted :=
  ⟨∃ N, ∀ (R K V : Type) [DecidableEq R] [DecidableEq K] (w w' : FreeMonoid (Op R K V)),
    (∀ σ : Config R K V, runOps σ w.toList = runOps σ w'.toList) → conGen (Short (N + 2 * Nat.card K)) w w'⟩

end Cascade.Organization.Occupancy.Replacement
