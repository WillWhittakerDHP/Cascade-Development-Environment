import CascadeMemory.Language.Horn.TableEvaluation
import CascadeMemory.Ops.ForcedLiterals
import Ops.Catalogue

/-!
# Settling gates by inference from the constraints

The implications among the constraints of an input, from a conjunction of literals to literals, are read as rules with
several premises, the links of `ForcedLiterals` are rules with one, and forward chaining adds what follows from the
known literals.  The result is the least set of literals that contains the start and is closed under the rules
(`mem_infer_iff`), found with a number of literal comparisons at most the number of rules times their total length
(`infer_work_le`).  The inferred literals hold in every admissible interpretation (`inferred_sound`), so settling edges
by them changes no bounded route (`inferOp`).

The rules `couplings` settle the atom that literal settlement leaves open on `Reduce.Settlement.kCouple`
(`couplings_settle`).  Settlement is incomplete: without literals `Reduce.Settlement.tautG` is unsettled
(`Reduce.Settlement.gEval3_taut_unsettled`).
-/

set_option autoImplicit false

namespace Cascade.Ops.InferredLiterals

open Cascade.Language _root_.Reduce

/-- A symbol for each value and polarity, applied to an attribute and a description. -/
abbrev litSig : Signature := ⟨Unit, Bool × Bool, fun _ => [(), ()]⟩

def toAtom (l : Lit) : litSig.rel × List ℕ := ((l.v, l.pos), [l.a, l.d])

def ofAtom (t : litSig.rel × List ℕ) : Lit := ⟨t.2.getD 0 0, t.2.getD 1 0, t.1.1, t.1.2⟩

/-- Premises and a conclusion, as a rule on literals. -/
def toRule (r : List Lit × Lit) : Rule litSig ℕ := ⟨r.1.map toAtom, toAtom r.2⟩

/-- Forward chaining from the literals `K` along the rules `Rs`, with the number of literals compared. -/
def infer (Rs : List (List Lit × Lit)) (K : List Lit) : List Lit × ℕ :=
  let s := Clause.run (fun r es => (K.map toAtom).contains (r, es)) (fun _ _ => true) (fun _ => true)
    (Rs.map fun r => (toRule r).toClause)
  (K ++ s.1.map ofAtom, s.2)

theorem mem_infer_iff {Rs : List (List Lit × Lit)} {K : List Lit} {l : Lit} : l ∈ (infer Rs K).1 ↔
    ∀ X : Lit → Prop, (∀ r ∈ Rs, (∀ p ∈ r.1, X p) → X r.2) → (∀ k ∈ K, X k) → X l := by
  have key (t : litSig.rel × List ℕ) := Rule.propagate_iff_closure (σ := litSig)
    (fun r es => (K.map toAtom).contains (r, es)) (fun _ _ => true) (Rs.map toRule) t.1 t.2
  simp only [Clause.propagate, Clause.raised, Clause.start, List.map_map, Function.comp_def] at key
  simp only [infer, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩) X hX hK
    · exact hK l h
    · refine (key t).1 (if_pos ht) (fun r es => X (ofAtom (r, es))) ?_ fun r es h => ?_
      · rintro ρ hρ h
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hρ
        exact hX r hr fun p hp => h (toAtom p) (List.mem_map_of_mem hp)
      · obtain ⟨k, hk, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 h)
        exact e ▸ hK k hk
  · intro h
    have := (key (toAtom l)).2 fun Y hY hK => h (fun l => Y (toAtom l).1 (toAtom l).2)
      (fun r hr hp => hY (toRule r) (List.mem_map_of_mem hr) (List.forall_mem_map.2 hp))
      fun k hk => hK _ _ (List.contains_iff_mem.2 (List.mem_map_of_mem hk))
    split_ifs at this with h'
    · exact .inr ⟨_, h', rfl⟩
    · obtain ⟨k, hk, e⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
      obtain rfl : k = l := congrArg ofAtom e
      exact .inl hk

theorem infer_work_le (Rs : List (List Lit × Lit)) (K : List Lit) :
    (infer Rs K).2 ≤ Rs.length * (Rs.map fun r => r.1.length + 1).sum := by
  refine (Clause.run_work_le (σ := litSig) _ _).trans_eq ?_
  simp [Rule.toClause, toRule, List.length_flatten, Function.comp_def]

/-- The implications among the top-level conjuncts of a constraint whose premise is a conjunction of literals, one rule
for each literal the conclusion states outright. -/
def rulesOfFml : Fml → List (List Lit × Lit)
  | .and p q => rulesOfFml p ++ rulesOfFml q
  | .or (.not p) q => if _root_.Ops.litConj p then (litsOfFml q).map (litsOfFml p, ·) else []
  | _ => []

/-- A positive literal says that its description refers, so with it a negative literal about the same description gives
the positive literal of the opposite value. -/
def couplings (L : List Lit) : List (List Lit × Lit) :=
  (L.filter (·.pos)).flatMap fun m => (L.filter fun l => !l.pos && l.d == m.d).map fun l =>
    ([m, l], ⟨l.a, l.d, !l.v, true⟩)

/-- The rules and links of the constraints of an input, and the couplings of the literals they can start from or
conclude. -/
def rules (I : Input) : List (List Lit × Lit) :=
  let Rs := I.constraints.flatMap fun c => rulesOfFml c ++ (ForcedLiterals.links c).map fun p => ([p.1], p.2)
  Rs ++ couplings (known I ++ Rs.map (·.2))

theorem rulesOfFml_sound {I : Input} {W : World} {L : List Law} {env : List ℕ} : ∀ {c : Fml}, fsem I W L env c →
    ∀ r ∈ rulesOfFml c, (∀ p ∈ r.1, p.Holds W) → r.2.Holds W
  | .and p q, h, r, hr, hp => by
    rw [fsem_and] at h
    exact (List.mem_append.1 hr).elim (rulesOfFml_sound h.1 r · hp) (rulesOfFml_sound h.2 r · hp)
  | .or (.not p) q, h, r, hr, hp => by
    rw [fsem_or, fsem_not] at h
    simp only [rulesOfFml] at hr
    split_ifs at hr with hc
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      have := (_root_.Ops.litConj_exact I W L env p hc).2 hp
      exact litsOfFml_sound I W L env q (h.resolve_left (not_not.2 this)) l hl
    · simp at hr

theorem couplings_sound {W : World} {L : List Lit} : ∀ r ∈ couplings L, (∀ p ∈ r.1, p.Holds W) → r.2.Holds W := by
  intro r hr hp
  simp only [couplings, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hr
  obtain ⟨m, ⟨-, hm⟩, l, ⟨-, hl, hd⟩, rfl⟩ := hr
  have h1 := hp m (by simp)
  have h2 := hp l (by simp)
  simp only [Lit.Holds, hm, hl, hd] at h1 h2 ⊢
  obtain ⟨b, hb, -⟩ := h1
  exact ⟨b, hb, Bool.eq_not.2 fun h => h2 ⟨b, hb, h⟩⟩

/-- The literals inferred from the constraints and reports of an input. -/
def inferred (I : Input) : List Lit := (infer (rules I) (known I)).1

theorem inferred_sound {I : Input} {W : World} (hW : Admissible I W) : ∀ l ∈ inferred I, l.Holds W := by
  refine fun l hl => mem_infer_iff.1 hl _ (fun r hr => ?_) (known_sound hW)
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_append.1 h with h | h
    · exact rulesOfFml_sound (hW.cons c hc) r h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact fun h => ForcedLiterals.links_sound I W _ _ c (hW.cons c hc) p hp (h _ (List.mem_singleton_self _))
  · exact couplings_sound r h

/-- Settling edges by the inferred literals. -/
def inferOp : _root_.Ops.EdgeOp where
  id := "settle by inference"
  run I _ _ _ _ es := ctxEdges (inferred I) es
  Premise I W := Admissible I W
  preserves I W hW n ℓ S T es := by simp only [_root_.Ops.LinkQ, gwalk_ctx_iff (inferred_sound hW)]

theorem couplings_settle :
    gEval3 (infer (couplings Settlement.kCouple) Settlement.kCouple).1 (.attr 0 0 true) = some true := by decide

end Cascade.Ops.InferredLiterals
