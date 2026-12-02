import Form.Pres
import Cascade.Standin.HandoffExec

/-!
# Form.Public — the two searches of `Form.Pres.ask`, executed through the public procedure

`Form.Pres.ask` decides possible answers by one search on the top completion and one on the
bottom completion.  Here each search is executed **through the allowance-bounded public entry
`Combined.Public.publicT`**, using the completion-organization adapter of `Cascade.Standin.HandoffExec`: the
top and bottom completions are themselves admissible complete situations of the presentation
(`top_completes`, `bot_completes`), and each is submitted as the hypothetical organization *of
that completion*, never as an edit of a physical organization.

* **Dense universe**: the completion organization is built over the names the searched graph
  actually uses (`Form.usedL`), relabelled by position (`relE`, `relL`; route-exact,
  `route_relabel`).  Its size is at most `2|E| + |S| + |T|` whatever the numerical labels
  (`usedL_length_le`), not the largest label plus one.
* **Pairs without a product list**: sources and targets are visited by nested loops
  (`anyPairs`), stopping at the first `yes` or public refusal.
* **Resource contract (scoped allowances + aggregate account)**: each public call receives the
  per-call allowance `B`; nothing here is a whole-call allowance.  The result carries an account
  (`PubAcct`): the dense universe size, the number of **actual** public calls (a pair whose side
  graph is empty or whose bound is `0` is answered `no` without a call and is not counted), and
  the **sum of their counted public work**.  `B` is **not a hard cap**: a call's
  own contract (`publicT_work_le`) is `max B (prefixBound …)`, because the public procedure always
  completes its prefix.  The aggregate statement is `pubRoute_work_le`: total work `≤ calls · W`
  for any common bound `W` on the per-call contracts, with `calls ≤ |S| · |T|`
  (`pubRoute_calls_le`), hence total work `≤ |S| · |T| · max B (prefixBound …)`.  Presentation
  checks, extremal construction and relabelling run outside the counted public calls (they are
  polynomial in the presentation and are not instrumented in model P, `Combined.CostP`).
* **Scope of the routing**: only `ask` is routed through the public procedure.  The exact
  alternatives search `askAlts` and the assembled summary route `askSumm` are **not** routed
  through it.
* `askPublic_verdict` — every verdict of the public execution is the verdict of `ask`.  Public
  refusals (resource, outside the direct class) are passed through as refusals, never as verdicts.
-/

namespace Form
open Cascade Prep Reduce Combined Combined.Public Cascade.Standin Cascade.Standin.HandoffExec

/-- Ungated public edges of a leaf graph. -/
def toG (E : List Edge) : List GEdge := E.map (fun e => ⟨e.1, e.2, .always⟩)

theorem toG_ungated (E : List Edge) : Ungated (toG E) := by
  intro e he; simp only [toG, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; rfl

theorem inRange_relE (E : List Edge) (S T : List Nat) :
    InRange (usedL E S T).length (toG (relE (usedL E S T) E)) := by
  intro e he
  simp only [toG, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  exact relE_range (fun e he => mem_usedL_edge he) e0 he0

theorem Walk.eq_of_zero {E : List Edge} {a b : Nat} (w : Walk E 0 a b) : a = b := by
  cases w; rfl

theorem uwalk_eq_of_zero {n : Nat} {es : List GEdge} {a b : Fin n} (w : UWalk n es 0 a b) :
    a = b := by
  cases w; rfl

theorem walk_iff_uwalk {E : List Edge} {n : Nat} (hr : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    ∀ {k : Nat} {a b : Fin n}, Walk E k a.val b.val ↔ UWalk n (toG E) k a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    constructor
    · intro w; rw [Fin.ext (Walk.eq_of_zero w)]; exact UWalk.nil b
    · intro w; rw [uwalk_eq_of_zero w]; exact .nil _
  | succ k ih =>
    intro a b
    constructor
    · intro w
      cases w with
      | @cons _ _ m _ he rest =>
        have hm : m < n := (hr _ he).2
        exact UWalk.cons ⟨a.val, m, .always⟩ (List.mem_map.2 ⟨_, he, rfl⟩) rfl rfl
          ((ih (a := ⟨m, hm⟩)).1 rest)
    · intro w
      cases w with
      | @cons _ _ m _ e he hs hd rest =>
        simp only [toG, List.mem_map] at he
        obtain ⟨e0, he0, rfl⟩ := he
        simp only at hs hd
        have : (a.val, m.val) = e0 := Prod.ext hs.symm hd.symm
        exact .cons (this ▸ he0) ((ih (a := m)).2 rest)

/-- The result of one pair: the answer, the number of public calls actually made (`0` or `1`),
and their counted work. -/
abbrev PairR := Except PubOut Bool × Nat × Nat

/-- One pair, with at most one public call (the adapter `Cascade.Standin.HandoffExec.sideAsk`, exposing
whether `publicT` was invoked and its work). -/
def sideAskW (n : Nat) (es : List GEdge) (s t : Fin n) (ℓ B : Nat) : PairR :=
  if es.isEmpty || ℓ == 0 then (.ok false, 0, 0)
  else
    let c := publicT (linkCat es ℓ) (complInput n es s t) linkReq B
    ((match c.val with
      | .answered (.determined .yes) _ _ => .ok true
      | .answered (.determined .no) _ _ => .ok false
      | o => .error o), 1, c.work)

theorem sideAskW_fst (n : Nat) (es : List GEdge) (s t : Fin n) (ℓ B : Nat) :
    (sideAskW n es s t ℓ B).1 = sideAsk n es s t ℓ B := by
  unfold sideAskW sideAsk; split <;> rfl

/-- At most one public call per pair. -/
theorem sideAskW_calls_le (n : Nat) (es : List GEdge) (s t : Fin n) (ℓ B : Nat) :
    (sideAskW n es s t ℓ B).2.1 ≤ 1 := by
  unfold sideAskW; split <;> simp

/-- Work is counted only for an actual call, and that call is within its own contract. -/
theorem sideAskW_work_le (n : Nat) (es : List GEdge) (s t : Fin n) (ℓ B : Nat) :
    (sideAskW n es s t ℓ B).2.2 ≤
      (sideAskW n es s t ℓ B).2.1 * max B (prefixBound (linkCat es ℓ) (complInput n es s t) linkReq) := by
  unfold sideAskW; split
  · simp
  · simp only [Nat.one_mul]; exact publicT_work_le B

/-- One pair on the dense universe of size `n` (an out-of-range endpoint has no route). -/
def pubPair (E : List Edge) (n s t ℓ B : Nat) : PairR :=
  if hs : s < n then if ht : t < n then sideAskW n (toG E) ⟨s, hs⟩ ⟨t, ht⟩ ℓ B else (.ok false, 0, 0)
  else (.ok false, 0, 0)

/-- Targets for one source: stop at the first `yes` or refusal; sum the actual calls and work. -/
def anyT (f : Nat → PairR) : List Nat → PairR
  | [] => (.ok false, 0, 0)
  | t :: ts =>
    let r := f t
    match r.1 with
    | .error o => (.error o, r.2.1, r.2.2)
    | .ok true => (.ok true, r.2.1, r.2.2)
    | .ok false => let q := anyT f ts; (q.1, q.2.1 + r.2.1, q.2.2 + r.2.2)

/-- **Nested loops over sources and targets** (no product list is built). -/
def anyPairs (f : Nat → Nat → PairR) (T : List Nat) : List Nat → PairR
  | [] => (.ok false, 0, 0)
  | s :: ss =>
    let r := anyT (f s) T
    match r.1 with
    | .error o => (.error o, r.2.1, r.2.2)
    | .ok true => (.ok true, r.2.1, r.2.2)
    | .ok false => let q := anyPairs f T ss; (q.1, q.2.1 + r.2.1, q.2.2 + r.2.2)

theorem anyT_spec (f : Nat → PairR) (R : Nat → Prop)
    (hf : ∀ t b, (f t).1 = .ok b → (b = true ↔ R t)) :
    ∀ ts b, (anyT f ts).1 = .ok b → (b = true ↔ ∃ t ∈ ts, R t)
  | [], b, h => by simp only [anyT, Except.ok.injEq] at h; subst h; simp
  | t :: ts, b, h => by
    simp only [anyT] at h
    split at h
    · simp at h
    · rename_i hp
      simp only [Except.ok.injEq] at h; subst h
      exact ⟨fun _ => ⟨t, List.mem_cons_self .., (hf _ _ hp).1 rfl⟩, fun _ => rfl⟩
    · rename_i hp
      rw [anyT_spec f R hf ts b h]
      have hn : ¬ R t := fun hr => by have := (hf _ _ hp).2 hr; cases this
      constructor
      · rintro ⟨q, hq, hr⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hr⟩
      · rintro ⟨q, hq, hr⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hr hn
        · exact ⟨q, hq, hr⟩

theorem anyPairs_spec (f : Nat → Nat → PairR) (R : Nat → Nat → Prop)
    (hf : ∀ s t b, (f s t).1 = .ok b → (b = true ↔ R s t)) (T : List Nat) :
    ∀ ss b, (anyPairs f T ss).1 = .ok b → (b = true ↔ ∃ s ∈ ss, ∃ t ∈ T, R s t)
  | [], b, h => by simp only [anyPairs, Except.ok.injEq] at h; subst h; simp
  | s :: ss, b, h => by
    simp only [anyPairs] at h
    split at h
    · simp at h
    · rename_i hp
      simp only [Except.ok.injEq] at h; subst h
      have := (anyT_spec (f s) (R s) (fun t b => hf s t b) T true hp).1 rfl
      exact ⟨fun _ => ⟨s, List.mem_cons_self .., this⟩, fun _ => rfl⟩
    · rename_i hp
      rw [anyPairs_spec f R hf T ss b h]
      have hn : ¬ ∃ t ∈ T, R s t := fun hr => by
        have := (anyT_spec (f s) (R s) (fun t b => hf s t b) T false hp).2 hr; cases this
      constructor
      · rintro ⟨q, hq, hr⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hr⟩
      · rintro ⟨q, hq, hr⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hr hn
        · exact ⟨q, hq, hr⟩

/-- The account: total counted work is at most `calls · W` when every pair's work is at most its
own number of calls times `W`. -/
theorem anyT_work_le (f : Nat → PairR) (W : Nat) (hW : ∀ t, (f t).2.2 ≤ (f t).2.1 * W) :
    ∀ ts, (anyT f ts).2.2 ≤ (anyT f ts).2.1 * W
  | [] => by simp [anyT]
  | t :: ts => by
    have h1 := hW t
    have h2 := anyT_work_le f W hW ts
    simp only [anyT]
    split <;> simp only <;> try (rw [Nat.add_mul]; omega)
    all_goals omega

theorem anyPairs_work_le (f : Nat → Nat → PairR) (W : Nat)
    (hW : ∀ s t, (f s t).2.2 ≤ (f s t).2.1 * W) (T : List Nat) :
    ∀ ss, (anyPairs f T ss).2.2 ≤ (anyPairs f T ss).2.1 * W
  | [] => by simp [anyPairs]
  | s :: ss => by
    have h1 := anyT_work_le (f s) W (hW s) T
    have h2 := anyPairs_work_le f W hW T ss
    simp only [anyPairs]
    split <;> simp only <;> try (rw [Nat.add_mul]; omega)
    all_goals omega

theorem anyT_calls_le (f : Nat → PairR) (h1 : ∀ t, (f t).2.1 ≤ 1) :
    ∀ ts, (anyT f ts).2.1 ≤ ts.length
  | [] => by simp [anyT]
  | t :: ts => by
    have := anyT_calls_le f h1 ts
    have := h1 t
    simp only [anyT, List.length_cons]; split <;> simp only <;> omega

theorem anyPairs_calls_le (f : Nat → Nat → PairR) (h1 : ∀ s t, (f s t).2.1 ≤ 1) (T : List Nat) :
    ∀ ss, (anyPairs f T ss).2.1 ≤ ss.length * T.length
  | [] => by simp [anyPairs]
  | s :: ss => by
    have h1' := anyT_calls_le (f s) (h1 s) T
    have h2 := anyPairs_calls_le f h1 T ss
    simp only [anyPairs, List.length_cons, Nat.succ_mul]; split <;> simp only <;> omega

/-- **A bounded route search executed through the public procedure, on the dense universe.**
Returns the result, the number of public calls and their total counted work. -/
def pubRoute (E : List Edge) (S T : List Nat) (ℓ B : Nat) : PairR :=
  let U := usedL E S T
  anyPairs (fun s t => pubPair (relE U E) U.length s t ℓ B) (relL U T) (relL U S)

theorem pubRoute_spec {E : List Edge} {S T : List Nat} {ℓ B : Nat} {b : Bool}
    (h : (pubRoute E S T ℓ B).1 = .ok b) : b = true ↔ RouteP E (· ∈ S) (· ∈ T) ℓ := by
  set U := usedL E S T with hU
  set n := U.length with hn
  set E' := relE U E with hE'
  have hr : ∀ e ∈ E', e.1 < n ∧ e.2 < n := relE_range (fun e he => mem_usedL_edge he)
  have hpair : ∀ s t b', (pubPair E' n s t ℓ B).1 = .ok b' →
      (b' = true ↔ s < n ∧ t < n ∧ RouteP E' (· = s) (· = t) ℓ) := by
    intro s t b' hp
    unfold pubPair at hp
    split at hp
    · rename_i hs
      split at hp
      · rename_i ht
        rw [sideAskW_fst] at hp
        have := sideAsk_spec (inRange_relE E S T) (toG_ungated E') hp
        rw [this, Cascade.Standin.routeB_iff]
        constructor
        · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩
          simp only [List.mem_singleton] at ha hz; subst ha; subst hz
          exact ⟨hs, ht, s, t, k, rfl, rfl, h1, h2, (walk_iff_uwalk hr).2 w⟩
        · rintro ⟨_, _, a, c, k, rfl, rfl, h1, h2, w⟩
          exact ⟨⟨a, hs⟩, List.mem_singleton_self _, ⟨c, ht⟩, List.mem_singleton_self _, k, h1, h2,
            (walk_iff_uwalk hr (a := ⟨a, hs⟩) (b := ⟨c, ht⟩)).1 w⟩
      · simp only [Except.ok.injEq] at hp; subst hp
        simp only [Bool.false_eq_true, false_iff, not_and]; intro _ hlt; exact absurd hlt ‹_›
    · simp only [Except.ok.injEq] at hp; subst hp
      simp only [Bool.false_eq_true, false_iff, not_and]; intro hlt; exact absurd hlt ‹_›
  have := anyPairs_spec _ (fun s t => s < n ∧ t < n ∧ RouteP E' (· = s) (· = t) ℓ) hpair
    (relL U T) (relL U S) b h
  rw [this, route_relabel (U := U) (fun e he => mem_usedL_edge he) (fun s hs => mem_usedL_S hs)
    (fun t ht => mem_usedL_T ht)]
  constructor
  · rintro ⟨s, hs, t, ht, -, -, a, c, k, rfl, rfl, h1, h2, w⟩
    exact ⟨a, c, k, hs, ht, h1, h2, w⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    have hwe : ∀ e ∈ E', e.1 < n ∧ e.2 < n := hr
    have ha' : a < n := by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      exact List.idxOf_lt_length_of_mem (mem_usedL_S hs)
    have hc' : c < n := by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
      exact List.idxOf_lt_length_of_mem (mem_usedL_T ht)
    exact ⟨a, ha, c, hc, ha', hc', a, c, k, rfl, rfl, h1, h2, w⟩

/-- **The aggregate account of one search**: the total counted public work is at most the number
of public calls times any common bound `W` on the per-call contracts. -/
theorem pubRoute_work_le (E : List Edge) (S T : List Nat) (ℓ B W : Nat)
    (hW : ∀ (s t : Fin (usedL E S T).length),
      max B (prefixBound (linkCat (toG (relE (usedL E S T) E)) ℓ)
        (complInput (usedL E S T).length (toG (relE (usedL E S T) E)) s t) linkReq) ≤ W) :
    (pubRoute E S T ℓ B).2.2 ≤ (pubRoute E S T ℓ B).2.1 * W := by
  unfold pubRoute
  apply anyPairs_work_le
  intro s t
  unfold pubPair
  split
  · split
    · exact le_trans (sideAskW_work_le _ _ _ _ _ _) (Nat.mul_le_mul_left _ (hW _ _))
    · simp
  · simp

theorem pubPair_calls_le (E : List Edge) (n s t ℓ B : Nat) : (pubPair E n s t ℓ B).2.1 ≤ 1 := by
  unfold pubPair; split
  · split
    · exact sideAskW_calls_le _ _ _ _ _ _
    · simp
  · simp

/-- The number of actual public calls is at most `|S| · |T|`. -/
theorem pubRoute_calls_le (E : List Edge) (S T : List Nat) (ℓ B : Nat) :
    (pubRoute E S T ℓ B).2.1 ≤ S.length * T.length := by
  have := anyPairs_calls_le (fun s t => pubPair (relE (usedL E S T) E) (usedL E S T).length s t ℓ B)
    (fun s t => pubPair_calls_le _ _ _ _ _ _) (relL (usedL E S T) T) (relL (usedL E S T) S)
  simpa [pubRoute, relL] using this

namespace Pres
variable (P : Pres)

/-- The account of a public execution: the dense universe sizes used, the number of public
calls, and their total counted public work (presentation checks and extremal construction are
outside it). -/
structure PubAcct where
  topUniverse : Nat
  botUniverse : Nat
  calls : Nat
  work : Nat
  deriving Repr

/-- Outcomes of the public execution: an exact verdict, or a public refusal passed through;
both with the account. -/
inductive PubAns where
  | verdict (o : Out) (acct : PubAcct)
  | publicRefusal (o : PubOut) (acct : PubAcct)
  deriving Repr

def acct0 : PubAcct := ⟨0, 0, 0, 0⟩

/-- **`ask`, with both searches executed through the public procedure.** -/
def askPublic (S T : List Nat) (ℓ B : Nat) : PubAns :=
  if !P.endpointsOK S T then .verdict (.unsupported "an endpoint is not a declared referent known to exist") acct0
  else if !P.wellDeclared then .verdict (.unsupported msgMalformed) acct0
  else if !(P.presOK && P.knownOK) then .verdict .noAdmissible acct0
  else
    let nt := (usedL P.topE (P.topSet S) (P.topSet T)).length
    let rt := pubRoute P.topE (P.topSet S) (P.topSet T) ℓ B
    let acT : PubAcct := ⟨nt, 0, rt.2.1, rt.2.2⟩
    match rt.1 with
    | .error o => .publicRefusal o acT
    | .ok false => .verdict (.determined false) acT
    | .ok true =>
      if !(P.struct && P.resolved) then
        .verdict (.unsupported msgUnresolved) acT
      else
        let nb := (usedL P.botE (P.botSet S) (P.botSet T)).length
        let rb := pubRoute P.botE (P.botSet S) (P.botSet T) ℓ B
        let ab : PubAcct := ⟨nt, nb, rt.2.1 + rb.2.1, rt.2.2 + rb.2.2⟩
        match rb.1 with
        | .error o => .publicRefusal o ab
        | .ok true => .verdict (.determined true) ab
        | .ok false => .verdict .underdetermined ab

/-- **Every verdict of the public execution is the verdict of `ask`.** -/
theorem askPublic_verdict {S T : List Nat} {ℓ B : Nat} {o : Out} {ac : PubAcct}
    (h : P.askPublic S T ℓ B = .verdict o ac) : P.ask S T ℓ = o := by
  unfold askPublic at h
  unfold ask
  split at h
  · rename_i h1; simp only [h1, if_true]; injection h
  · rename_i h1; simp only [h1, if_false, Bool.false_eq_true]
    split at h
    · rename_i hw; simp only [hw, if_true]; injection h
    rename_i hw; simp only [hw, if_false, Bool.false_eq_true]
    split at h
    · rename_i h2; simp only [h2, if_true]; injection h
    · rename_i h2; simp only [h2, if_false, Bool.false_eq_true]
      try simp only at h
      split at h
      · cases h
      · rename_i hp
        have := (pubRoute_spec hp).not
        simp only [Bool.false_eq_true, not_false_eq_true, true_iff] at this
        rw [← routeB_iff] at this
        simp only [Bool.not_eq_true] at this
        simp only [this, Bool.not_false, if_true]; injection h
      · rename_i hp
        have ht := (pubRoute_spec hp).1 rfl
        rw [← routeB_iff] at ht
        simp only [ht, Bool.not_true, Bool.false_eq_true, if_false]
        split at h
        · rename_i h3; simp only [h3, if_true]; injection h
        · rename_i h3; simp only [h3]
          try simp only at h
          split at h
          · cases h
          · rename_i hb
            have := (pubRoute_spec hb).1 rfl
            rw [← routeB_iff] at this
            simp only [this, if_true]; injection h
          · rename_i hb
            have := (pubRoute_spec hb).not
            simp only [Bool.false_eq_true, not_false_eq_true, true_iff] at this
            rw [← routeB_iff] at this
            simp only [Bool.not_eq_true] at this
            simp only [this, Bool.false_eq_true, if_false]; injection h

end Pres
end Form
