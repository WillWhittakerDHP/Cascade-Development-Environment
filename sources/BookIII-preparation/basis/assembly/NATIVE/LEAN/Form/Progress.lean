import Form.Adequacy
import Form.Variant

/-!
# Form.Progress — from an unsupported inquiry to an exact computable verdict

## The route

`progress J q` is **supply checks, then an exact case split and an exact witness search**, in one
pass; each stage either passes or names what is missing:

1. **well-formedness** of the declarations and of the question (`malformed`);
2. **formal supply** — every slot has a meaning that instantiates where it is read, every
   membership read (directly or through a role reading, a slot meaning, a report or type content)
   has type content, every declared supertype of a typed type has its own entry, every role
   reading and every entry's content can be instantiated, and every slot identified with a bound
   slot is bound (`obligation`, the `JNeed` list).  The list may also name a membership reading for
   which no coherent entry could exist (`JNeed.noCoherentEntry`): an impossibility, labelled as
   such, not a supply to provide;
3. **adequacy of the supplied meanings** — slot-free constraints (`constraintSlots`), contracts
   present and usable at every instance (`contractObligation`, `unusableContract`), type content
   for memberships read by contract bounds (`obligation`), meanings faithful, inquiry invariant
   under the contracts (`unfaithful`, `unresolvedMeaning`; `Form.Adequacy`);
4. **exact evaluation** — reference assignments × the exact one-shot preparation of the
   presentation × the canonical-witness search (`Form.Witness`), returning the joint verdict.

## Entry conditions and the guarantee

The entry conditions are properties of the inputs and supplies, stated without reference to the
procedure: well-formed declarations and question; no missing or unusable formal supply; slot-free
constraints; a contract for every slot the inquiry uses, usable at every instance
(`ContractsUsable`), with type content for the memberships its bounds read; faithful meanings; a
meaning-invariant inquiry.  **Under these conditions the route reaches the exact verdict** (`progress_reaches`), and
conversely it reaches a verdict only under them (`progress_verdict_iff`), so the conditions are
exactly the route's domain.  The last two are semantic and are decided by the same exact engine;
`entry_of_exact` and `entry_of_slotless` give sufficient conditions that need no search (every
slot instance has an exact contract equal to its meaning; or the question uses no domain slot).
Nothing assumes that observations arrive or that the answer is determined: an `underdetermined`
verdict is a successful computation.

## What preparation preserves and what evidence restricts

* **Field-preserving preparation** (no information added): the reference split
  (`refSplit_exact`), the presentation's one-shot alternatives (`Form.Pres.resolveAlts_exact`,
  `prep_alts_preserve`), the representation change to the engine's formulas
  (`JInput.trF_supplied`, `JInput.JAdm_iff`) and the canonical-witness reduction
  (`Form.Pres.sat_iff`).  The verdict after preparation is the joint verdict (`jointAsk_eq`).
* **Restricting evidence** (information added): an added report restricts the family to the
  situations satisfying it under its treatment (`addReport_iff`); an added joint constraint
  restricts to the situations satisfying it (`addConstraint_iff`); presentation evidence is an
  exact intersection (`Form.Pres.observePresent_iff`, `observeAbsent_iff`, `establish_iff`).

## The finite measure

There is no fuel and no iteration in the route (the supply checks' finite searches — the
generalization closure and the slot identification — are proved exact, `genStar_iff`,
`sameSlot_iff`): the guarantee rests on the sufficiency theorem above, not on a
search bound.  The sizes of the enumerations involved are stated separately: the number of
reference assignments is the product of the candidate counts (`refChoices_length`); the number of
presentation alternatives is the product of the choice counts (`Form.Pres.resolveAlts_length`);
on one alternative the search examines at most `2 ^ (number of free atoms)` assignments
(`assignments_length`) and, per assignment, the product over positive atoms of their shape
counts (`shapeCombos_length`), each bounded by `shapesOf_route_length_le` / `shapesOf_ex_length_le`.
These are bounds on the enumerated lists, proved one by one; no single theorem bounds the total
work of `progress`, and none is a machine-time bound.
-/

namespace Form
namespace Joint
namespace JInput
variable (J : JInput)

/-! ## The route -/

inductive ProgOut where
  | malformed (why : String)
  | obligation (ns : List JNeed)
  /-- a joint constraint uses these domain slots (outside the analyzed scope) -/
  | constraintSlots (names : List String)
  | contractObligation (names : List String)
  /-- a supplied contract cannot be instantiated at these slot instances -/
  | unusableContract (ps : List (String × List Nat))
  | unfaithful (names : List String)
  | unresolvedMeaning (names : List String)
  | verdict (v : Cascade.Verdict)
  deriving DecidableEq, Repr

def ProgOut.ofAdq : AdqOut → ProgOut
  | .malformed w => .malformed w
  | .blocked ns => .obligation ns
  | .constraintSlots ns => .constraintSlots ns
  | .noContract ns => .contractObligation ns
  | .unusableContract ps => .unusableContract ps
  | .unfaithful ns => .unfaithful ns
  | .unresolvedMeaning ns => .unresolvedMeaning ns
  | .adequate v => .verdict v

/-- **The route from an inquiry to its exact verdict.** -/
def progress (q : JQ) : ProgOut := ProgOut.ofAdq (J.adequacy q)

/-- The entry conditions. -/
structure Entry (q : JQ) : Prop where
  wf : J.wf = true
  qok : J.qOK q = true
  supplied : J.needs q = []
  slotFree : J.slotFree
  contracts : ∀ n ∈ qSlots q, (J.contractOf n).isSome = true
  usable : J.ContractsUsable q
  contractSupplied : J.contractNeeds q = []
  faithful : J.Faithful q
  invariant : J.MeaningInvariant q

theorem adequacy_complete {q : JQ} (he : J.Entry q) : J.adequacy q = .adequate (J.jVerdict q) := by
  have hs := J.wf_struct he.wf
  have hu : ∀ l ∈ J.refChoices, J.unfaithfulAt q l = false := by
    intro l hl
    cases h : J.unfaithfulAt q l
    · rfl
    · obtain ⟨G, v, hA, hn⟩ := (J.unfaithfulAt_iff hs q l hl).1 h
      exact absurd (he.faithful _ hA) hn
  have hv : ∀ l ∈ J.refChoices, J.variesAt q l = false := by
    intro l hl
    cases h : J.variesAt q l
    · rfl
    · obtain ⟨G, v, hA, h0, h1, hd⟩ := (J.variesAt_iff hs q l hl).1 h
      exact absurd (he.invariant _ hA _ _ h0 h1) hd
  have hc : ((qSlots q).filter (fun n => (J.contractOf n).isNone)).isEmpty = true := by
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Option.isNone_iff_eq_none]
    intro n hn h
    have := he.contracts n hn
    simp [h] at this
  have hsf : (J.constraints.flatMap JF.slots).isEmpty = true := (J.slotFree_iff).2 he.slotFree
  have hus : J.unusableContracts q = [] := (J.unusableContracts_nil_iff q).2 he.usable
  have hres : ∃ v, J.adequacy q = .adequate v := by
    unfold adequacy
    simp only [he.wf, he.qok, he.supplied, hsf, hc, hus, he.contractSupplied, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil]
    simp only [show J.refChoices.any (J.unfaithfulAt q) = false by
        simpa [List.any_eq_false] using hu,
      show J.refChoices.any (J.variesAt q) = false by simpa [List.any_eq_false] using hv,
      Bool.false_eq_true, ite_false]
    exact ⟨_, rfl⟩
  obtain ⟨v, h⟩ := hres
  rw [h, (J.adequacy_sound h).2.2]

/-- **The guarantee**: under the entry conditions the route reaches the exact verdict. -/
theorem progress_reaches {q : JQ} (he : J.Entry q) : J.progress q = .verdict (J.jVerdict q) := by
  rw [progress, J.adequacy_complete he]; rfl

/-- A verdict is reached only under the entry conditions, and it is the joint verdict. -/
theorem progress_verdict_iff (q : JQ) :
    (∃ v, J.progress q = .verdict v) ↔ J.Entry q := by
  constructor
  · rintro ⟨v, h⟩
    have ha : J.adequacy q = .adequate v := by
      unfold progress at h
      cases e : J.adequacy q <;> rw [e] at h <;> simp [ProgOut.ofAdq] at h
      rw [h]
    obtain ⟨hw, hq, hn, hsf, hc, hu, hcn⟩ := J.adequacy_wf ha (Or.inr (Or.inr ⟨v, rfl⟩))
    obtain ⟨hf, hi, -⟩ := J.adequacy_sound ha
    exact ⟨hw, hq, hn, hsf, hc, hu, hcn, hf, hi⟩
  · intro he; exact ⟨_, J.progress_reaches he⟩

/-- **A sufficient condition that needs no search**: well-formed declarations and question, no
missing supply, slot-free constraints, a contract for every slot, and every slot instance the
question can use has an exact contract equal to its supplied meaning. -/
theorem entry_of_exact {q : JQ} (hw : J.wf = true) (hq : J.qOK q = true) (hn : J.needs q = [])
    (hsf : J.slotFree) (hc : ∀ n ∈ qSlots q, (J.contractOf n).isSome = true)
    (hcn : J.contractNeeds q = [])
    (hex : ∀ ρ, ∀ p ∈ insts ρ q, ∃ φ, J.contractLf p.1 p.2 = some (φ, φ) ∧ J.slotLf p.1 p.2 = some φ) :
    J.Entry q :=
  ⟨hw, hq, hn, hsf, hc, fun ρ _ p hp => by obtain ⟨φ, h1, -⟩ := hex ρ p hp; exact ⟨φ, φ, h1⟩, hcn,
    (J.faithful_invariant_of_exact hex).1, (J.faithful_invariant_of_exact hex).2⟩

/-- **A question without domain slots** meets the entry conditions as soon as the declarations
and the question are well formed, nothing is missing and the constraints are slot-free. -/
theorem entry_of_slotless {q : JQ} (hw : J.wf = true) (hq : J.qOK q = true) (hn : J.needs q = [])
    (hsf : J.slotFree) (ho : occs q = []) : J.Entry q :=
  ⟨hw, hq, hn, hsf, fun n hn' => by simp [qSlots, ho] at hn',
    fun ρ _ p hp => by simp [insts, ho] at hp,
    by simp [contractNeeds, contractMem, insts, ho],
    (J.faithful_invariant_of_slotless ho).1, (J.faithful_invariant_of_slotless ho).2⟩

/-- An obligation names exactly the missing formal supply: the joint `needs`, or — once those are
met — the membership read by contract bounds without type content. -/
theorem progress_obligation {q : JQ} {ns : List JNeed} (h : J.progress q = .obligation ns) :
    J.wf = true ∧ J.qOK q = true ∧ ns ≠ [] ∧
      (ns = J.needs q ∨ (J.needs q = [] ∧ ns = J.contractNeeds q)) := by
  unfold progress at h
  cases e : J.adequacy q <;> rw [e] at h <;> simp [ProgOut.ofAdq] at h
  subst h
  unfold adequacy at e
  split at e; · cases e
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hw
  split at e
  · rename_i hn
    simp only [AdqOut.blocked.injEq] at e; subst e
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
    exact ⟨hw.1, hw.2, hn, Or.inl rfl⟩
  rename_i hn
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, not_not] at hn
  split at e; · cases e
  split at e; · cases e
  split at e; · cases e
  split at e
  · rename_i hcn
    simp only [AdqOut.blocked.injEq] at e; subst e
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcn
    exact ⟨hw.1, hw.2, hcn, Or.inr ⟨hn, rfl⟩⟩
  split at e; · cases e
  split at e <;> cases e

/-! ## Preparation preserves the field; evidence restricts it -/

/-- **The reference split is exact**: the joint family is the union, over the reference
assignments drawn from the candidate lists, of the per-assignment families. -/
theorem refSplit_exact (s : JSit) :
    J.JAdm s ↔ ∃ l ∈ J.refChoices, s.ref = rhoOf l ∧ J.pres.Completes s.G ∧
      (J.consLf (rhoOf l)).holds J.pres s.G s.v := by
  obtain ⟨ρ, G, v⟩ := s
  constructor
  · intro h
    obtain ⟨hdom, hG, hC⟩ := (J.JAdm_iff ρ G v).1 h
    obtain ⟨hl, hρ⟩ := J.rho_mem hdom
    exact ⟨_, hl, hρ.symm, hG, by rw [hρ]; exact hC⟩
  · rintro ⟨l, hl, rfl, hG, hC⟩
    exact (J.JAdm_iff _ G v).2 ⟨J.rhoOf_dom hl, hG, hC⟩

/-- **The presentation's alternatives preserve every joint situation**: each completion of the
presentation is a completion of exactly one-or-more alternatives, and conversely. -/
theorem prep_alts_preserve (hs : J.pres.struct = true) (G : Comp) :
    J.pres.Completes G ↔ ∃ A ∈ J.pres.resolveAlts, A.Completes G :=
  J.pres.resolveAlts_exact hs G

/-- **An added report restricts exactly by its treatment.** -/
theorem addReport_iff (r : JReport) (s : JSit) :
    ({ J with reports := r :: J.reports } : JInput).JAdm s ↔ J.JAdm s ∧ J.reportOK s r := by
  have hj : ∀ φ, ({ J with reports := r :: J.reports } : JInput).jholds s φ ↔ J.jholds s φ :=
    fun φ => J.jholds_congr (J' := { J with reports := r :: J.reports }) rfl rfl rfl s φ
  have ht : ({ J with reports := r :: J.reports } : JInput).typingOK s ↔ J.typingOK s :=
    J.typingOK_congr (J' := { J with reports := r :: J.reports }) rfl rfl rfl rfl s
  constructor
  · intro h
    exact ⟨⟨h.dom, h.exist, h.comp, fun r' hr' => h.rep r' (List.mem_cons_of_mem _ hr'),
      fun c hc => (hj c).1 (h.cons c hc), ht.1 h.typ⟩, h.rep r (List.mem_cons_self ..)⟩
  · rintro ⟨h, hr⟩
    refine ⟨h.dom, h.exist, h.comp, fun r' hr' => ?_, fun c hc => (hj c).2 (h.cons c hc), ht.2 h.typ⟩
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact hr
    · exact h.rep r' hr'

/-- A recorded or rejected report does not restrict. -/
theorem addReport_inert (r : JReport) (hr : J.treatOf r.source = .records ∨ J.treatOf r.source = .rejects)
    (s : JSit) : ({ J with reports := r :: J.reports } : JInput).JAdm s ↔ J.JAdm s := by
  rw [J.addReport_iff]
  constructor
  · exact fun h => h.1
  · intro h; refine ⟨h, ?_⟩
    unfold reportOK; rcases hr with h' | h' <;> rw [h'] <;> trivial

/-- **An added joint constraint restricts exactly.** -/
theorem addConstraint_iff (c : JF) (s : JSit) :
    ({ J with constraints := c :: J.constraints } : JInput).JAdm s ↔ J.JAdm s ∧ J.jholds s c := by
  have hj : ∀ φ, ({ J with constraints := c :: J.constraints } : JInput).jholds s φ ↔ J.jholds s φ :=
    fun φ => J.jholds_congr (J' := { J with constraints := c :: J.constraints }) rfl rfl rfl s φ
  have ht : ({ J with constraints := c :: J.constraints } : JInput).typingOK s ↔ J.typingOK s :=
    J.typingOK_congr (J' := { J with constraints := c :: J.constraints }) rfl rfl rfl rfl s
  constructor
  · intro h
    exact ⟨⟨h.dom, h.exist, h.comp, h.rep, fun c' hc' => (hj c').1 (h.cons c' (List.mem_cons_of_mem _ hc')),
      ht.1 h.typ⟩, (hj c).1 (h.cons c (List.mem_cons_self ..))⟩
  · rintro ⟨h, hc⟩
    refine ⟨h.dom, h.exist, h.comp, h.rep, fun c' hc' => ?_, ht.2 h.typ⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact (hj _).2 hc
    · exact (hj c').2 (h.cons c' hc')

/-! ## The finite measure -/

theorem refChoices_length :
    J.refChoices.length = ((List.range J.nDesc).map (fun d => (J.candOf d).length)).prod := by
  rw [refChoices, Pres.length_sections, List.map_map]; rfl

end JInput
end Joint

namespace Pres
variable (P : Pres)

/-- The assignments of the free atoms examined on one alternative. -/
theorem assignments_length (free : List Atom) : free.sublists.length = 2 ^ free.length :=
  List.length_sublists free

/-- The combinations of shapes examined for one assignment. -/
theorem shapeCombos_length (pos : List Atom) :
    (pos.map P.shapesOf).sections.length = (pos.map (fun a => (P.shapesOf a).length)).prod := by
  rw [length_sections, List.map_map]; rfl

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem ext_length_le : ∀ (k : Nat) (o : Option Nat), (P.ext k o).length ≤ P.alpha.length ^ k
  | 0, o => by simp [ext]
  | k + 1, o => by
    simp only [ext, List.length_flatMap, List.length_map]
    calc ((P.alpha.filter (fun o' => P.lic o o')).map (fun o' => (P.ext k o').length)).sum
        ≤ ((P.alpha.filter (fun o' => P.lic o o')).map (fun _ => P.alpha.length ^ k)).sum :=
          sum_map_le _ _ _ (fun o' _ => ext_length_le k o')
      _ = (P.alpha.filter (fun o' => P.lic o o')).length * P.alpha.length ^ k := by
          rw [List.map_const', sum_replicate_nat]
      _ ≤ P.alpha.length * P.alpha.length ^ k := Nat.mul_le_mul_right _ (List.length_filter_le _ _)
      _ = P.alpha.length ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **The shapes of a route atom are finitely many**: at most the number of holders times
`Σ_{k < ℓ} (holders + 1)^(k+1)`. -/
theorem shapesOf_route_length_le (S T : List Nat) (ℓ : Nat) :
    (P.shapesOf (.route S T ℓ)).length ≤
      P.holders.length * ((List.range ℓ).map (fun k => (P.holders.length + 1) ^ (k + 1))).sum := by
  have ha : P.alpha.length = P.holders.length + 1 := by simp [alpha]
  have hinner : ∀ h, ((List.range ℓ).flatMap (fun k => (P.ext (k + 1) (some h)).filter (P.lastBelow T))).length ≤
      ((List.range ℓ).map (fun k => (P.holders.length + 1) ^ (k + 1))).sum := by
    intro h
    rw [List.length_flatMap]
    apply sum_map_le
    intro k _
    calc ((P.ext (k + 1) (some h)).filter (P.lastBelow T)).length ≤ (P.ext (k + 1) (some h)).length :=
          List.length_filter_le _ _
      _ ≤ P.alpha.length ^ (k + 1) := P.ext_length_le _ _
      _ = (P.holders.length + 1) ^ (k + 1) := by rw [ha]
  unfold shapesOf
  rw [List.length_flatMap]
  calc _ ≤ ((P.holders.filter (fun h => S.any (fun x => decide (x ∈ P.ups h)))).map
          (fun _ => ((List.range ℓ).map (fun k => (P.holders.length + 1) ^ (k + 1))).sum)).sum :=
        sum_map_le _ _ _ (fun h _ => hinner h)
    _ = (P.holders.filter (fun h => S.any (fun x => decide (x ∈ P.ups h)))).length *
          ((List.range ℓ).map (fun k => (P.holders.length + 1) ^ (k + 1))).sum := by
        rw [List.map_const', sum_replicate_nat]
    _ ≤ _ := Nat.mul_le_mul_right _ (List.length_filter_le _ _)

theorem shapesOf_ex_length_le (x : Nat) : (P.shapesOf (.ex x)).length ≤ P.holders.length := by
  simp only [shapesOf, List.length_map, holdersBelow]; exact List.length_filter_le _ _

end Pres
end Form
