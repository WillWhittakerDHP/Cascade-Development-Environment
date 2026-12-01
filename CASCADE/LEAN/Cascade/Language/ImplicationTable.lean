import Cascade.Language.Implication
import Cascade.Language.Table

/-!
# Cascade.Language.ImplicationTable — the constructed extremes of interval supply with implications

Interval supply (`IntervalSpec`) whose constraint sentences are **implications between ground
atoms** — sentences `¬ R(c̄) ∨ S(d̄)` whose constant names all denote — is decided exactly by
constructing the two extremes of `Cascade.Language.Implication`:

* **reachability with a counted bound** (`Reach`): a list of links is closed from a start list by
  passes over the links, stopping at the first pass that adds nothing; the result is the least
  closed list containing the start (`Reach.mem_reach_iff`), reached in at most `links + 1` passes
  (`Reach.passes_le`) of `links` examinations each;
* the tuples **forced** by the known ones (reachability forward from the known premises;
  `IntervalSpec.closure_iff`) and the tuples **excluded** because they lead to an impossible one
  (reachability backward from the impossible conclusions; `IntervalSpec.interior_iff`);
* the **guard** (`IntervalSpec.guardB_iff`): every forced tuple is possible; otherwise the verdict
  is *no admissible situation*;
* the **class test** for each answer condition (`IntervalSpec.fits_iff`): no chain of implications,
  read on symbols, leads from a symbol occurring positively in the condition to one occurring
  negatively.  This is exactly the existence of an orientation of the condition along which no
  implication leads downward; the orientation used is "reachable from a positive symbol"
  (`IntervalSpec.orient`);
* the **upper table** of each orientation (`IntervalSpec.upperTable_eq`), at which the condition is
  evaluated.

`IntervalSpec.implicationVerdict` returns the semantic verdict of the declared family whenever it
answers (`IntervalSpec.implicationVerdict_eq`); it answers exactly on its class
(`IntervalSpec.implicationApplies_iff`, `IntervalSpec.implicationVerdict_ok_iff`), and otherwise
refuses with the position of the first constraint that is not such an implication, or the answer
condition whose orientation an implication chain crosses.  Its counter `IntervalSpec.implicationWork`
counts link examinations and guard checks only, and is at most `5·k·(k + 1) + 2·k` for `k`
implications (`IntervalSpec.implicationWork_le`), independently of the number `n` of open tuples.
It omits work that grows with the tables:

* each link examination tests membership of two tuples in the growing reachability list (at most
  `2k` entries);
* each possibility test `IntervalSpec.upB` (for the impossible conclusions and for the guard, at
  most `3k` tests) searches the known tuples of the symbol and the list of all `n` open tuples;
  each known test `IntervalSpec.loB` searches the known tuples;
* building an upper table tests every known and open tuple of each symbol oriented upward against
  the excluded list (at most `2k` entries), so it reads all `n` open tuples;
* the three answer conditions are evaluated on these tables, at a cost that depends on the formula
  and grows with the tables.

So the procedure's running time is not bounded by a function of `k` alone; the counter bounds the
reachability part only (`Cascade.Language.Examples.Implication.wide_counter`).
-/

namespace Cascade.Language

/-! ## Reachability along links, with a counted number of passes -/

namespace Reach

variable {α : Type} [DecidableEq α]

/-- One pass over the links in order: a link whose source is present adds its target. -/
def pass (L : List (α × α)) (S : List α) : List α :=
  L.foldl (fun T p => if p.1 ∈ T ∧ p.2 ∉ T then T ++ [p.2] else T) S

theorem pass_nil (S : List α) : pass [] S = S := rfl

theorem pass_cons (p : α × α) (L : List (α × α)) (S : List α) :
    pass (p :: L) S = pass L (if p.1 ∈ S ∧ p.2 ∉ S then S ++ [p.2] else S) := rfl

/-- A pass appends new, distinct targets of links. -/
theorem pass_spec : ∀ (L : List (α × α)) (S : List α), ∃ e, pass L S = S ++ e ∧ e.Nodup ∧
    (∀ x ∈ e, x ∉ S) ∧ ∀ x ∈ e, x ∈ L.map Prod.snd
  | [], S => ⟨[], by simp [pass_nil]⟩
  | p :: L, S => by
    rw [pass_cons]
    by_cases h : p.1 ∈ S ∧ p.2 ∉ S
    · simp only [h, not_false_eq_true, and_self, ite_true]
      obtain ⟨e, he, hn, hd, ht⟩ := pass_spec L (S ++ [p.2])
      refine ⟨p.2 :: e, by rw [he]; simp, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => hd _ hm (by simp), hn⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h.2
        · exact fun hS => hd x hx (List.mem_append_left _ hS)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_map.2 ⟨p, List.mem_cons_self .., rfl⟩
        · exact List.mem_map.2 (by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (ht x hx); exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩)
    · simp only [h, ite_false]
      obtain ⟨e, he, hn, hd, ht⟩ := pass_spec L S
      refine ⟨e, he, hn, hd, fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (ht x hx)
      exact List.mem_map.2 ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem subset_pass (L : List (α × α)) (S : List α) {x : α} (h : x ∈ S) : x ∈ pass L S := by
  obtain ⟨e, he, -⟩ := pass_spec L S; rw [he]; exact List.mem_append_left _ h

/-- After a pass, the target of every link whose source was present is present. -/
theorem pass_closed : ∀ (L : List (α × α)) (S : List α) (p : α × α), p ∈ L → p.1 ∈ S → p.2 ∈ pass L S
  | [], _, _, hp, _ => absurd hp List.not_mem_nil
  | q :: L, S, p, hp, h1 => by
    rw [pass_cons]
    rcases List.mem_cons.1 hp with rfl | hp
    · apply subset_pass
      by_cases h : p.1 ∈ S ∧ p.2 ∉ S
      · simp only [h, not_false_eq_true, and_self, ite_true]; simp
      · simp only [h, ite_false]; by_contra h2; exact h ⟨h1, h2⟩
    · apply pass_closed L _ p hp
      by_cases h : q.1 ∈ S ∧ q.2 ∉ S
      · simp only [h, not_false_eq_true, and_self, ite_true]; exact List.mem_append_left _ h1
      · simp only [h, ite_false]; exact h1

/-- A pass stays inside every property that contains the start and is carried along the links. -/
theorem pass_least (X : α → Prop) : ∀ (L : List (α × α)), (∀ p ∈ L, X p.1 → X p.2) →
    ∀ S : List α, (∀ x ∈ S, X x) → ∀ x ∈ pass L S, X x
  | [], _, _, hS => hS
  | q :: L, hX, S, hS => by
    rw [pass_cons]
    apply pass_least X L (fun p hp => hX p (List.mem_cons_of_mem _ hp))
    by_cases h : q.1 ∈ S ∧ q.2 ∉ S
    · simp only [h, not_false_eq_true, and_self, ite_true]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hS x hx
      · rw [List.mem_singleton.1 hx]; exact hX q (List.mem_cons_self ..) (hS _ h.1)
    · simp only [h, ite_false]; exact hS

/-- Passes until one adds nothing, at most `fuel` of them; returns the list and the number of
passes made. -/
def run (L : List (α × α)) : ℕ → List α → List α × ℕ
  | 0, S => (S, 0)
  | n + 1, S =>
    if (pass L S).length = S.length then (S, 1)
    else ((run L n (pass L S)).1, (run L n (pass L S)).2 + 1)

theorem run_spec (L : List (α × α)) : ∀ (n : ℕ) (S : List α), ∃ e, (run L n S).1 = S ++ e ∧
    e.Nodup ∧ (∀ x ∈ e, x ∉ S) ∧ ∀ x ∈ e, x ∈ L.map Prod.snd
  | 0, S => ⟨[], by simp [run]⟩
  | n + 1, S => by
    simp only [run]
    split
    · exact ⟨[], by simp⟩
    · obtain ⟨e1, h1, n1, d1, t1⟩ := pass_spec L S
      obtain ⟨e2, h2, n2, d2, t2⟩ := run_spec L n (pass L S)
      refine ⟨e1 ++ e2, by rw [h2, h1, List.append_assoc], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨n1, n2, fun a ha b hb hab => ?_⟩
        subst hab
        exact d2 a hb (by rw [h1]; exact List.mem_append_right _ ha)
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact d1 x hx
        · exact fun hS => d2 x hx (subset_pass L S hS)
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact t1 x hx
        · exact t2 x hx

theorem run_stable_or_long (L : List (α × α)) : ∀ (n : ℕ) (S : List α),
    (pass L (run L n S).1).length = (run L n S).1.length ∨ S.length + n ≤ (run L n S).1.length
  | 0, S => Or.inr (by simp [run])
  | n + 1, S => by
    simp only [run]
    split
    · rename_i h; exact Or.inl h
    · rename_i h
      have hlen : S.length + 1 ≤ (pass L S).length := by
        obtain ⟨e, he, -⟩ := pass_spec L S
        rw [he] at h ⊢
        simp only [List.length_append] at h ⊢
        omega
      rcases run_stable_or_long L n (pass L S) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by dsimp only; omega)

theorem run_least (L : List (α × α)) (X : α → Prop) (hX : ∀ p ∈ L, X p.1 → X p.2) :
    ∀ (n : ℕ) (S : List α), (∀ x ∈ S, X x) → ∀ x ∈ (run L n S).1, X x
  | 0, _, hS => hS
  | n + 1, S, hS => by
    simp only [run]
    split
    · exact hS
    · exact run_least L X hX n _ (pass_least X L hX S hS)

theorem run_snd_le (L : List (α × α)) : ∀ (n : ℕ) (S : List α), (run L n S).2 ≤ n
  | 0, _ => by simp [run]
  | n + 1, S => by
    simp only [run]
    split
    · simp
    · have := run_snd_le L n (pass L S); simp only; omega

/-- **Reachability**: the start closed under the links. -/
def reach (L : List (α × α)) (S : List α) : List α := (run L (L.length + 1) S).1

/-- The number of passes reachability makes. -/
def passes (L : List (α × α)) (S : List α) : ℕ := (run L (L.length + 1) S).2

theorem passes_le (L : List (α × α)) (S : List α) : passes L S ≤ L.length + 1 :=
  run_snd_le L _ S

theorem reach_length_le (L : List (α × α)) (S : List α) :
    (reach L S).length ≤ S.length + L.length := by
  obtain ⟨e, he, hn, -, ht⟩ := run_spec L (L.length + 1) S
  have : e.length ≤ L.length := by
    have := List.Nodup.length_le_of_subset hn (fun x hx => ht x hx); simpa using this
  simp only [reach, he, List.length_append]; omega

/-- The result is stable: one more pass adds nothing. -/
theorem pass_reach (L : List (α × α)) (S : List α) : pass L (reach L S) = reach L S := by
  obtain ⟨e, he, hn, -, ht⟩ := run_spec L (L.length + 1) S
  have hle : e.length ≤ L.length := by
    have := List.Nodup.length_le_of_subset hn (fun x hx => ht x hx); simpa using this
  rcases run_stable_or_long L (L.length + 1) S with h | h
  · obtain ⟨e', he', -⟩ := pass_spec L (reach L S)
    have h' : (pass L (reach L S)).length = (reach L S).length := h
    rw [he'] at h' ⊢
    simp only [List.length_append, Nat.add_eq_left, List.length_eq_zero_iff] at h'
    rw [h', List.append_nil]
  · rw [he, List.length_append] at h; omega

theorem subset_reach (L : List (α × α)) {S : List α} {x : α} (h : x ∈ S) : x ∈ reach L S := by
  obtain ⟨e, he, -⟩ := run_spec L (L.length + 1) S
  show x ∈ (run L (L.length + 1) S).1
  rw [he]; exact List.mem_append_left _ h

theorem reach_closed {L : List (α × α)} {S : List α} {p : α × α} (hp : p ∈ L)
    (h : p.1 ∈ reach L S) : p.2 ∈ reach L S := by
  rw [← pass_reach]; exact pass_closed L _ p hp h

theorem reach_least (L : List (α × α)) {S : List α} (X : α → Prop) (hX : ∀ p ∈ L, X p.1 → X p.2)
    (hS : ∀ x ∈ S, X x) {x : α} (h : x ∈ reach L S) : X x :=
  run_least L X hX _ S hS x h

/-- **Reachability is the least closed extension of the start.** -/
theorem mem_reach_iff (L : List (α × α)) (S : List α) (x : α) :
    x ∈ reach L S ↔ ∀ X : α → Prop, (∀ p ∈ L, X p.1 → X p.2) → (∀ y ∈ S, X y) → X x :=
  ⟨fun h X hX hS => reach_least L X hX hS h,
   fun h => h (· ∈ reach L S) (fun _ hp h1 => reach_closed hp h1) (fun _ hy => subset_reach L hy)⟩

/-- With no links, reachability is the start. -/
theorem reach_nil (S : List α) : reach [] S = S := by simp [reach, run, pass_nil]

end Reach

/-! ## Constraints read as implications -/

variable {σ : Signature}

/-- The tuple a ground atom names in a table, when every term denotes. -/
def Formula.groundAtom (T : Table σ) : Formula σ → Option (σ.rel × List ℕ)
  | .rel r ts => (Term.evalList T.toInterp Assign.empty ts).map (fun es => (r, es))
  | _ => none

/-- A constraint `¬ A ∨ B` read as an implication between the tuples its ground atoms name. -/
def Formula.asImplication (T : Table σ) : Formula σ → Option (Implication σ ℕ)
  | .or (.not a) b =>
    match a.groundAtom T, b.groundAtom T with
    | some p, some c => some ⟨p, c⟩
    | _, _ => none
  | _ => none

theorem Formula.sat_of_groundAtom {T : Table σ} {a : Formula σ} {t : σ.rel × List ℕ}
    (h : a.groundAtom T = some t) {J : Interp σ ℕ} (hc : J.const = T.const) :
    sat J Assign.empty a ↔ J.holds t.1 t.2 := by
  cases a with
  | rel r ts =>
    simp only [Formula.groundAtom, Option.map_eq_some_iff] at h
    obtain ⟨es, hes, rfl⟩ := h
    have hJ : Term.evalList J Assign.empty ts = some es := by
      rw [evalList_congr (J := T.toInterp) hc]; exact hes
    simp only [sat, hJ, Option.some.injEq, exists_eq_left']
  | _ => simp [Formula.groundAtom] at h

theorem Formula.sat_of_asImplication {T : Table σ} {c : Formula σ} {i : Implication σ ℕ}
    (h : c.asImplication T = some i) {J : Interp σ ℕ} (hc : J.const = T.const) :
    sat J Assign.empty c ↔ (J.holds i.prem.1 i.prem.2 → J.holds i.concl.1 i.concl.2) := by
  match c, h with
  | .or (.not a) b, h =>
    simp only [Formula.asImplication] at h
    split at h
    · rename_i p d hp hd
      cases h
      simp only [sat]
      rw [Formula.sat_of_groundAtom hp hc, Formula.sat_of_groundAtom hd hc]
      tauto
    · cases h

/-- Every constraint read as an implication, or `none`. -/
def asImplications (T : Table σ) : List (Formula σ) → Option (List (Implication σ ℕ))
  | [] => some []
  | c :: cs =>
    match c.asImplication T, asImplications T cs with
    | some i, some K => some (i :: K)
    | _, _ => none

theorem sat_all_iff_closed {T : Table σ} :
    ∀ {cs : List (Formula σ)} {K : List (Implication σ ℕ)}, asImplications T cs = some K →
      ∀ {J : Interp σ ℕ}, J.const = T.const →
        ((∀ c ∈ cs, sat J Assign.empty c) ↔ Implication.Closed {i | i ∈ K} J.holds)
  | [], K, h, J, _ => by
    simp only [asImplications, Option.some.injEq] at h; subst h
    simp [Implication.Closed]
  | c :: cs, K, h, J, hc => by
    simp only [asImplications] at h
    split at h
    · rename_i i K' hi hK'
      cases h
      have ih := sat_all_iff_closed hK' hc
      simp only [List.mem_cons, forall_eq_or_imp, Implication.Closed, Set.mem_ofPred_eq] at ih ⊢
      rw [Formula.sat_of_asImplication hi hc, ih]
    · cases h

/-! ## Interval supply with implications -/

namespace IntervalSpec

variable [DecidableEq σ.rel] (V : IntervalSpec σ)

/-- The constraints read as implications, when every one of them is one. -/
def implications : Option (List (Implication σ ℕ)) := asImplications V.known V.constraints

omit [DecidableEq σ.rel] in
/-- **The family is the constrained interval family** of `Cascade.Language.Implication`. -/
theorem family_eq_implication {K : List (Implication σ ℕ)} (hK : V.implications = some K) :
    V.family = Implication.family V.known.toInterp V.lo V.up {i | i ∈ K} := by
  ext J
  simp only [family, Implication.family, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hJ, hc⟩; exact ⟨hJ, (sat_all_iff_closed hK hJ.2.1).1 hc⟩
  · rintro ⟨hJ, hc⟩; exact ⟨hJ, (sat_all_iff_closed hK hJ.2.1).2 hc⟩

/-- Known, computed. -/
def loB (t : σ.rel × List ℕ) : Bool := decide (t.2 ∈ V.known.holds t.1)

/-- Possible, computed. -/
def upB (t : σ.rel × List ℕ) : Bool := decide (t.2 ∈ V.known.holds t.1 ∨ t ∈ V.openTuples)

omit [DecidableEq σ.rel] in
theorem loB_iff (t : σ.rel × List ℕ) : V.loB t = true ↔ V.lo t.1 t.2 := by simp [loB, lo]

theorem upB_iff (t : σ.rel × List ℕ) : V.upB t = true ↔ V.up t.1 t.2 := by simp [upB, up]

/-- The links premise → conclusion. -/
def links (K : List (Implication σ ℕ)) : List ((σ.rel × List ℕ) × (σ.rel × List ℕ)) :=
  K.map (fun i => (i.prem, i.concl))

/-- The links conclusion → premise. -/
def backLinks (K : List (Implication σ ℕ)) : List ((σ.rel × List ℕ) × (σ.rel × List ℕ)) :=
  K.map (fun i => (i.concl, i.prem))

/-- The premises that are known. -/
def knownPremises (K : List (Implication σ ℕ)) : List (σ.rel × List ℕ) :=
  (K.map (·.prem)).filter V.loB

/-- The conclusions that are impossible. -/
def impossibleConclusions (K : List (Implication σ ℕ)) : List (σ.rel × List ℕ) :=
  (K.map (·.concl)).filter (fun t => !V.upB t)

/-- **The forced tuples**: reachable forward from the known premises. -/
def forced (K : List (Implication σ ℕ)) : List (σ.rel × List ℕ) :=
  Reach.reach (links K) (V.knownPremises K)

/-- **The excluded tuples**: reachable backward from the impossible conclusions. -/
def excluded (K : List (Implication σ ℕ)) : List (σ.rel × List ℕ) :=
  Reach.reach (backLinks K) (V.impossibleConclusions K)

/-- **The closure of the known tuples is the known tuples and the forced ones.** -/
theorem closure_iff (K : List (Implication σ ℕ)) (r : σ.rel) (es : List ℕ) :
    Implication.closure {i | i ∈ K} V.lo r es ↔ V.lo r es ∨ (r, es) ∈ V.forced K := by
  constructor
  · intro h
    refine Implication.closure_le (X := fun r es => V.lo r es ∨ (r, es) ∈ V.forced K)
      (fun i hi hp => ?_) (fun _ _ h => Or.inl h) h
    have hl : (i.prem, i.concl) ∈ links K := List.mem_map.2 ⟨i, hi, rfl⟩
    refine Or.inr (Reach.reach_closed hl ?_)
    rcases hp with hp | hp
    · exact Reach.subset_reach _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨i, hi, rfl⟩, (V.loB_iff _).2 hp⟩)
    · exact hp
  · rintro (h | h)
    · exact Implication.le_closure h
    · refine Reach.reach_least (links K) (fun t => Implication.closure {i | i ∈ K} V.lo t.1 t.2)
        (fun p hp h1 => ?_) (fun t ht => ?_) h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        exact Implication.closure_closed i hi h1
      · exact Implication.le_closure ((V.loB_iff t).1 (List.mem_filter.1 ht).2)

/-- **The interior of the possible tuples is the possible tuples not excluded.** -/
theorem interior_iff (K : List (Implication σ ℕ)) (r : σ.rel) (es : List ℕ) :
    Implication.interior {i | i ∈ K} V.up r es ↔ V.up r es ∧ (r, es) ∉ V.excluded K := by
  constructor
  · rintro ⟨X, hX, hup, hx⟩
    refine ⟨hup _ _ hx, fun hex => ?_⟩
    have := Reach.reach_least (backLinks K) (fun t => ¬ X t.1 t.2) (fun p hp h1 h2 => ?_)
      (fun t ht h2 => ?_) hex
    · exact this hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact h1 (hX i hi h2)
    · have := (List.mem_filter.1 ht).2
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at this
      exact this ((V.upB_iff t).2 (hup _ _ h2))
  · rintro ⟨hu, hx⟩
    refine Implication.le_interior (X := fun r es => V.up r es ∧ (r, es) ∉ V.excluded K)
      (fun i hi ⟨hpu, hpx⟩ => ?_) (fun _ _ h => h.1) ⟨hu, hx⟩
    have hl : (i.concl, i.prem) ∈ backLinks K := List.mem_map.2 ⟨i, hi, rfl⟩
    have hcx : i.concl ∉ V.excluded K := fun h => hpx (Reach.reach_closed hl h)
    refine ⟨?_, hcx⟩
    by_contra hcu
    refine hcx (Reach.subset_reach _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩))
    have : V.upB i.concl = false := by
      cases h : V.upB i.concl
      · rfl
      · exact absurd ((V.upB_iff _).1 h) hcu
    simp [this]

/-- **The guard, computed**: every forced tuple is possible. -/
def guardB (K : List (Implication σ ℕ)) : Bool := (V.forced K).all V.upB

theorem guardB_iff (K : List (Implication σ ℕ)) :
    V.guardB K = true ↔ Implication.Guard {i | i ∈ K} V.lo V.up := by
  simp only [guardB, List.all_eq_true]
  constructor
  · intro h r es hc
    rcases (V.closure_iff K r es).1 hc with hl | hf
    · exact V.lo_up r es hl
    · exact (V.upB_iff _).1 (h _ hf)
  · intro h t ht
    exact (V.upB_iff t).2 (h t.1 t.2 ((V.closure_iff K t.1 t.2).2 (Or.inr ht)))

/-! ### Orientations -/

/-- The links between symbols, premise symbol → conclusion symbol. -/
def symLinks (K : List (Implication σ ℕ)) : List (σ.rel × σ.rel) :=
  K.map (fun i => (i.prem.1, i.concl.1))

/-- The symbols reachable along the implications from the symbols occurring positively. -/
def rising (K : List (Implication σ ℕ)) (φ : Formula σ) : List σ.rel :=
  Reach.reach (symLinks K) (φ.occ true)

/-- **The class test of one condition**: no symbol occurring negatively is reachable from a
symbol occurring positively. -/
def fits (K : List (Implication σ ℕ)) (φ : Formula σ) : Bool :=
  (φ.occ false).all (fun r => !decide (r ∈ rising K φ))

/-- The orientation used: reachable from a positive symbol. -/
def orient (K : List (Implication σ ℕ)) (φ : Formula σ) (r : σ.rel) : Bool :=
  decide (r ∈ rising K φ)

theorem upward_orient (K : List (Implication σ ℕ)) (φ : Formula σ) :
    Implication.Upward (orient K φ) {i | i ∈ K} := by
  intro i hi h
  simp only [orient, decide_eq_true_eq] at h ⊢
  exact Reach.reach_closed (List.mem_map.2 ⟨i, hi, rfl⟩) h

theorem oriented_orient {K : List (Implication σ ℕ)} {φ : Formula σ} (h : fits K φ = true) :
    φ.Oriented (orient K φ) := by
  simp only [fits, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨fun r hr => by simp only [orient, decide_eq_true_eq]; exact Reach.subset_reach _ hr,
    fun r hr => by simp only [orient, decide_eq_false_iff_not]; exact h r hr⟩

/-- **The class test is exact**: it passes iff some orientation of the condition has no
implication leading downward. -/
theorem fits_iff (K : List (Implication σ ℕ)) (φ : Formula σ) :
    fits K φ = true ↔ ∃ p, φ.Oriented p ∧ Implication.Upward p {i | i ∈ K} := by
  constructor
  · intro h; exact ⟨_, oriented_orient h, upward_orient K φ⟩
  · rintro ⟨p, ho, hp⟩
    simp only [fits, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    intro r hr hrise
    have := Reach.reach_least (symLinks K) (fun s => p s = true) (fun l hl h1 => ?_)
      (fun s hs => ho.1 s hs) hrise
    · rw [ho.2 r hr] at this; cases this
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      exact hp i hi h1

/-! ### The upper tables and the procedure -/

/-- **The upper table** of an orientation: possible and not excluded for the symbols with
`p = true`, known or forced for the others. -/
def upperTable (K : List (Implication σ ℕ)) (pol : σ.rel → Bool) : Table σ where
  dom := V.known.dom
  const := V.known.const
  holds r :=
    bif pol r then ((V.withOpen V.openTuples).holds r).filter (fun es => !decide ((r, es) ∈ V.excluded K))
    else V.known.holds r ++ ((V.forced K).filter (fun t => t.1 == r)).map Prod.snd

theorem upperTable_eq (K : List (Implication σ ℕ)) (pol : σ.rel → Bool) :
    (V.upperTable K pol).toInterp = Implication.upper V.known.toInterp V.lo V.up {i | i ∈ K} pol := by
  simp only [Table.toInterp, Implication.upper, upperTable, Interp.mk.injEq, true_and]
  funext r es
  apply propext
  by_cases hp : pol r = true
  · simp only [hp, Bool.cond_true, ite_true, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rw [V.interior_iff, V.mem_withOpen_holds]; rfl
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.cond_false, Bool.false_eq_true, ite_false, List.mem_append, List.mem_map,
      List.mem_filter, beq_iff_eq]
    rw [V.closure_iff]
    constructor
    · rintro (h | ⟨⟨r', es'⟩, ⟨h, rfl⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨(r, es), ⟨h, rfl⟩, rfl⟩

/-- Why the implication procedure does not answer.  Neither is a verdict. -/
inductive ImplicationRefusal where
  /-- the constraint at this position is not an implication between denoting ground atoms -/
  | notImplication (position : ℕ)
  /-- in the answer condition for this answer, a symbol occurring negatively is reached from a symbol
  occurring positively by a chain of implications, possibly empty (the condition itself has mixed
  polarity) -/
  | crossing (condition : Cascade.Ans)
  deriving DecidableEq, Repr

/-- The class of the procedure: every constraint an implication between denoting ground atoms, and
every answer condition fits. -/
def implicationApplies (q : Question σ) : Bool :=
  match V.implications with
  | none => false
  | some K => fits K q.yesCond && fits K q.noCond && fits K q.inapCond

/-- **The implication procedure.**  Under the guard, three evaluations at the upper tables;
without it, *no admissible situation*; outside its class, a refusal. -/
def implicationVerdict (q : Question σ) : Except ImplicationRefusal Cascade.Verdict :=
  match V.implications with
  | none => .error (.notImplication (V.constraints.findIdx (fun c => (c.asImplication V.known).isNone)))
  | some K =>
    if fits K q.yesCond = false then .error (.crossing .yes)
    else if fits K q.noCond = false then .error (.crossing .no)
    else if fits K q.inapCond = false then .error (.crossing .inapplicable)
    else if V.guardB K then
      .ok (Cascade.Verdict.ofPoss
        ⟨q.yesCond.eval (V.upperTable K (orient K q.yesCond)) Assign.empty,
         q.noCond.eval (V.upperTable K (orient K q.noCond)) Assign.empty,
         q.inapCond.eval (V.upperTable K (orient K q.inapCond)) Assign.empty⟩)
    else .ok .noAdmissible

/-- **The implication procedure returns the semantic verdict of the declared family.** -/
theorem implicationVerdict_eq {q : Question σ} {v : Cascade.Verdict}
    (h : V.implicationVerdict q = .ok v) : v = q.verdict V.family := by
  unfold implicationVerdict at h
  split at h
  · cases h
  · rename_i K hK
    rw [V.family_eq_implication hK]
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i hy hn hi
    simp only [Bool.not_eq_false] at hy hn hi
    split at h
    · rename_i hg
      cases h
      rw [Implication.verdict_eq q ((V.guardB_iff K).1 hg) (oriented_orient hy) (oriented_orient hn)
        (oriented_orient hi) (upward_orient K _) (upward_orient K _) (upward_orient K _)]
      congr 1
      simp only [Cascade.Poss.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [← V.upperTable_eq, ← Formula.eval_iff] <;> cases Formula.eval _ _ _ <;> simp
    · rename_i hg
      cases h
      exact (Implication.verdict_of_not_guard q (fun h' => hg ((V.guardB_iff K).2 h'))).symm

/-- **The class, exactly**: every constraint is an implication between denoting ground atoms, and
each answer condition has an orientation along which no implication leads downward. -/
theorem implicationApplies_iff (q : Question σ) :
    V.implicationApplies q = true ↔ ∃ K, V.implications = some K ∧
      (∃ p, q.yesCond.Oriented p ∧ Implication.Upward p {i | i ∈ K}) ∧
      (∃ p, q.noCond.Oriented p ∧ Implication.Upward p {i | i ∈ K}) ∧
      (∃ p, q.inapCond.Oriented p ∧ Implication.Upward p {i | i ∈ K}) := by
  unfold implicationApplies
  split
  · rename_i hK; simp [hK]
  · rename_i K hK
    simp only [Bool.and_eq_true, hK, Option.some.injEq, exists_eq_left', fits_iff, and_assoc]

/-- **In its class the procedure answers; outside it, it refuses.** -/
theorem implicationVerdict_ok_iff (q : Question σ) :
    (∃ v, V.implicationVerdict q = .ok v) ↔ V.implicationApplies q = true := by
  unfold implicationVerdict implicationApplies
  split
  · simp
  · rename_i K _
    cases hy : fits K q.yesCond <;> cases hn : fits K q.noCond <;> cases hi : fits K q.inapCond <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, Bool.and_false, Bool.and_true,
        Bool.and_self, reduceCtorEq, exists_false, iff_true, Bool.true_eq_false]
    split <;> exact ⟨_, rfl⟩

/-- **Guard failure is an answer**: *no admissible situation*. -/
theorem implicationVerdict_noAdmissible {q : Question σ} {K : List (Implication σ ℕ)}
    (hK : V.implications = some K) (hc : V.implicationApplies q = true) (hg : V.guardB K = false) :
    V.implicationVerdict q = .ok .noAdmissible := by
  simp only [implicationApplies, hK, Bool.and_eq_true] at hc
  obtain ⟨⟨hy, hn⟩, hi⟩ := hc
  simp [implicationVerdict, hK, hy, hn, hi, hg]

/-- With no links, a condition fits iff it is polarity-consistent. -/
theorem fits_nil_iff (φ : Formula σ) : fits [] φ = true ↔ φ.PolarityConsistent := by
  simp only [fits, rising, symLinks, List.map_nil, Reach.reach_nil, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Formula.PolarityConsistent]
  exact ⟨fun h r h1 h2 => h r h2 h1, fun h r h2 h1 => h r h1 h2⟩

/-- **With no constraints the class is the class of the extremal procedure**, and where both answer
they agree: the implication procedure extends extremal evaluation. -/
theorem implicationApplies_of_nil (h : V.constraints = []) (q : Question σ) :
    V.implicationApplies q = V.extremalApplies q := by
  have hK : V.implications = some [] := by simp [implications, h, asImplications]
  have e : ∀ φ : Formula σ, fits [] φ = consistentB φ := fun φ => by
    apply Bool.eq_iff_iff.2; rw [fits_nil_iff, consistentB_iff]
  simp [implicationApplies, extremalApplies, hK, h, e, Bool.and_assoc]

theorem implicationVerdict_agrees_extremal {q : Question σ} {v w : Cascade.Verdict}
    (h1 : V.implicationVerdict q = .ok v) (h2 : V.extremalVerdict q = some w) : v = w :=
  (V.implicationVerdict_eq h1).trans (V.extremalVerdict_eq h2).symm

/-- Wherever enumeration also answers, the two procedures agree. -/
theorem implicationVerdict_agrees_enum {q : Question σ} {v w : Cascade.Verdict} {n : ℕ}
    (h1 : V.implicationVerdict q = .ok v) (h2 : V.enumVerdict n q = some w) : v = w :=
  (V.implicationVerdict_eq h1).trans (V.enumVerdict_eq h2).symm

/-! ### Counted work -/

/-- **The counted work**: link examinations of the five reachability computations (forced,
excluded, and the rising symbols of the three conditions), each pass examining every link once,
plus one possibility check per forced tuple for the guard.  Not counted: the membership tests inside
each examination, the searches of the known and open tuples made by `loB` and `upB`, the
construction of the upper tables (which read every open tuple) and the three evaluations on them;
these grow with the number of open tuples. -/
def implicationWork (q : Question σ) : ℕ :=
  match V.implications with
  | none => 0
  | some K =>
    K.length * (Reach.passes (links K) (V.knownPremises K) +
      Reach.passes (backLinks K) (V.impossibleConclusions K) +
      Reach.passes (symLinks K) (q.yesCond.occ true) + Reach.passes (symLinks K) (q.noCond.occ true) +
      Reach.passes (symLinks K) (q.inapCond.occ true)) + (V.forced K).length

/-- **A bound on the work in the number of implications alone.** -/
theorem implicationWork_le (q : Question σ) {K : List (Implication σ ℕ)} (hK : V.implications = some K) :
    V.implicationWork q ≤ 5 * (K.length * (K.length + 1)) + 2 * K.length := by
  simp only [implicationWork, hK]
  have hl : (links K).length = K.length := by simp [links]
  have hb : (backLinks K).length = K.length := by simp [backLinks]
  have hs : (symLinks K).length = K.length := by simp [symLinks]
  have h1 := Reach.passes_le (links K) (V.knownPremises K)
  have h2 := Reach.passes_le (backLinks K) (V.impossibleConclusions K)
  have h3 := Reach.passes_le (symLinks K) (q.yesCond.occ true)
  have h4 := Reach.passes_le (symLinks K) (q.noCond.occ true)
  have h5 := Reach.passes_le (symLinks K) (q.inapCond.occ true)
  have h6 := Reach.reach_length_le (links K) (V.knownPremises K)
  rw [hl] at h1 h6; rw [hb] at h2; rw [hs] at h3 h4 h5
  have hkp : (V.knownPremises K).length ≤ K.length := by
    have := List.length_filter_le V.loB (K.map (·.prem)); simpa [knownPremises] using this
  have hf : (V.forced K).length ≤ 2 * K.length := by
    show (Reach.reach (links K) (V.knownPremises K)).length ≤ _; omega
  have : K.length * (Reach.passes (links K) (V.knownPremises K) +
      Reach.passes (backLinks K) (V.impossibleConclusions K) +
      Reach.passes (symLinks K) (q.yesCond.occ true) + Reach.passes (symLinks K) (q.noCond.occ true) +
      Reach.passes (symLinks K) (q.inapCond.occ true)) ≤ K.length * (5 * (K.length + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  calc _ ≤ K.length * (5 * (K.length + 1)) + 2 * K.length := by omega
    _ = 5 * (K.length * (K.length + 1)) + 2 * K.length := by rw [Nat.mul_left_comm]

end IntervalSpec

end Cascade.Language
