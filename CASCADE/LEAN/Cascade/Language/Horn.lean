import Cascade.Language.Implication

/-!
# Cascade.Language.Horn — which half of extremal decision a constraint keeps

Read in the **polarity coordinates** of an orientation `pol`, a literal "`R(ā)` holds" or
"`R(ā)` fails" either **rises** along the polarity order (it is carried upward: a positive literal
of a symbol with `pol = true`, a negative literal of a symbol with `pol = false`) or falls
(`Literal.Rises`).  A clause is **Horn along `pol`** when at most one of its literals rises
(`Clause.Horn`), and **dual Horn** when it is Horn along the opposite orientation.

* **Horn clauses keep the least member.**  If every constraint is Horn along `pol` and the family
  is nonempty, the pointwise meet of the family along `pol` is a member below every member
  (`Clause.meet_mem`, `Clause.meet_le`), so necessity of every formula oriented by `pol` is decided
  there (`Clause.horn_forall_iff`).
* **Dual Horn clauses keep the greatest member**, and possibility is decided there
  (`Clause.dualHorn_exists_iff`).

An implication `R(ā) → S(b̄)` is the clause `¬R(ā) ∨ S(b̄)`; it is Horn along `pol` exactly when it
does not lead from `pol = false` to `pol = true` (`Implication.horn_toClause_iff`), and the
implication family is the clause family of its clauses (`Implication.family_eq_clauses`).  Under the
guard the constructed lower member of `Cascade.Language.Implication` **is** the pointwise meet of the
family along `pol`, and the upper member the meet along the opposite orientation
(`Implication.lower_eq_meet`, `Implication.upper_eq_meet`); so the one-sided theorems there are the
implication case of the ones here, with the meet constructed as closure and interior.

**Boundaries** (`Boundary`), each on two open tuples (the two-premise rule adds a third, impossible,
tuple):

* an implication between symbols of **opposite polarity**, `R(0) → S(1)` with `R` positive and `S`
  negative, keeps necessity (`Boundary.crossing_forall`) and loses possibility: no interpretation
  whatever decides the possibility of every oriented formula (`Boundary.crossing_no_decider`);
* **"at most one"** of `R(0)`, `R(1)` keeps necessity for positive formulas and loses possibility
  (`Boundary.atMostOne_forall`, `Boundary.atMostOne_no_decider`); **"exactly one"** loses both, for
  either orientation (`Boundary.exactlyOne_no_possibility_decider`,
  `Boundary.exactlyOne_no_necessity_decider`);
* a **Horn rule with two premises**, `R(0) ∧ R(1) → R(2)` with `R(2)` impossible, is closed under
  meets but not under joins (`Boundary.twoPremise_not_join_closed`); its least member is the
  forward-chaining closure of the known tuples (`Rule.least_mem`, `Rule.least_le`; meets:
  `Rule.polInf_mem`; as a clause it is Horn, `Rule.horn_toClause`), so necessity of positive formulas
  survives (`Boundary.twoPremise_forall`) and possibility does not
  (`Boundary.twoPremise_no_decider`).

The failures are stated as strongly as they hold: not that a particular member fails, but that no
interpretation decides (`no_possibility_decider`, `no_necessity_decider`): two oriented formulas
each possible whose conjunction is not, or a disjunction necessary with neither disjunct necessary.
The **global guard is needed**: on an empty family the upper member still satisfies the condition of
a question with true presupposition and body (`Boundary.guard_needed`).
-/

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## No single interpretation decides -/

/-- **No possibility decider.**  If two formulas oriented by `pol` are each possible over `F` and
their conjunction is not, no interpretation decides the possibility of every formula oriented by
`pol`. -/
theorem no_possibility_decider {F : Set (Interp σ E)} {pol : σ.rel → Bool} {ρ : Assign E}
    {φ ψ : Formula σ} (hφ : φ.Oriented pol) (hψ : ψ.Oriented pol) (h1 : ∃ J ∈ F, sat J ρ φ)
    (h2 : ∃ J ∈ F, sat J ρ ψ) (h3 : ¬ ∃ J ∈ F, sat J ρ (.and φ ψ)) :
    ¬ ∃ T : Interp σ E, ∀ χ : Formula σ, χ.Oriented pol → ((∃ J ∈ F, sat J ρ χ) ↔ sat T ρ χ) := by
  rintro ⟨T, hT⟩
  exact h3 ((hT _ (hφ.and hψ)).2 ⟨(hT φ hφ).1 h1, (hT ψ hψ).1 h2⟩)

/-- **No necessity decider.**  If a disjunction of two formulas oriented by `pol` holds throughout
`F` while neither disjunct does, no interpretation decides the necessity of every formula oriented
by `pol`. -/
theorem no_necessity_decider {F : Set (Interp σ E)} {pol : σ.rel → Bool} {ρ : Assign E}
    {φ ψ : Formula σ} (hφ : φ.Oriented pol) (hψ : ψ.Oriented pol) (h1 : ∀ J ∈ F, sat J ρ (.or φ ψ))
    (h2 : ¬ ∀ J ∈ F, sat J ρ φ) (h3 : ¬ ∀ J ∈ F, sat J ρ ψ) :
    ¬ ∃ T : Interp σ E, ∀ χ : Formula σ, χ.Oriented pol → ((∀ J ∈ F, sat J ρ χ) ↔ sat T ρ χ) := by
  rintro ⟨T, hT⟩
  rcases (hT _ (hφ.or hψ)).1 h1 with h | h
  · exact h2 ((hT φ hφ).2 h)
  · exact h3 ((hT ψ hψ).2 h)

/-! ## Literals and clauses in the polarity coordinates -/

/-- A literal: a tuple holds (`sign = true`) or fails (`sign = false`). -/
structure Literal (σ : Signature) (E : Type) where
  sign : Bool
  atom : σ.rel × List E

namespace Literal

/-- The literal is true of an extent. -/
def Holds (X : σ.rel → List E → Prop) (l : Literal σ E) : Prop :=
  if l.sign then X l.atom.1 l.atom.2 else ¬ X l.atom.1 l.atom.2

/-- The literal rises along `pol`: it is carried upward in the polarity order. -/
def Rises (pol : σ.rel → Bool) (l : Literal σ E) : Prop := l.sign = pol l.atom.1

end Literal

/-- A clause: satisfied when one of its literals holds. -/
abbrev Clause (σ : Signature) (E : Type) := List (Literal σ E)

namespace Clause

/-- The clause is true of an extent. -/
def Holds (X : σ.rel → List E → Prop) (c : Clause σ E) : Prop := ∃ l ∈ c, l.Holds X

/-- **Horn along `pol`**: at most one literal of the clause rises. -/
def Horn (pol : σ.rel → Bool) (c : Clause σ E) : Prop :=
  ∀ l ∈ c, ∀ l' ∈ c, l.Rises pol → l'.Rises pol → l = l'

/-- The members of the interval satisfying every clause. -/
def family (base : Interp σ E) (lo up : σ.rel → List E → Prop) (Cs : Set (Clause σ E)) :
    Set (Interp σ E) :=
  {J | J ∈ interval base lo up ∧ ∀ c ∈ Cs, c.Holds J.holds}

/-- **The pointwise meet** of a set of interpretations along `pol`: a tuple of a symbol with
`pol = true` holds when it holds in every member, a tuple of another symbol when it holds in some. -/
def meet (base : Interp σ E) (pol : σ.rel → Bool) (F : Set (Interp σ E)) : Interp σ E :=
  { base with holds := fun r es => if pol r then ∀ J ∈ F, J.holds r es else ∃ J ∈ F, J.holds r es }

variable {base : Interp σ E} {pol : σ.rel → Bool} {F : Set (Interp σ E)}

theorem holds_meet_of_rises {l : Literal σ E} (hl : l.Rises pol) :
    l.Holds (meet base pol F).holds ↔ ∀ J ∈ F, l.Holds J.holds := by
  rcases l with ⟨s, r, es⟩
  simp only [Literal.Rises] at hl
  subst hl
  cases h : pol r <;> simp [Literal.Holds, meet, h]

theorem holds_meet_of_falls {l : Literal σ E} (hl : ¬ l.Rises pol) :
    l.Holds (meet base pol F).holds ↔ ∃ J ∈ F, l.Holds J.holds := by
  rcases l with ⟨s, r, es⟩
  simp only [Literal.Rises] at hl
  cases s <;> cases h : pol r <;> simp_all [Literal.Holds, meet]

variable {lo up : σ.rel → List E → Prop} {Cs : Set (Clause σ E)}

/-- **The meet of a family of Horn clauses is a member.** -/
theorem meet_mem (hH : ∀ c ∈ Cs, c.Horn pol) (hne : (family base lo up Cs).Nonempty) :
    meet base pol (family base lo up Cs) ∈ family base lo up Cs := by
  obtain ⟨J0, hJ0⟩ := hne
  refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, fun c hc => ?_⟩
  · simp only [meet]; split
    · exact fun J hJ => hJ.1.2.2.1 r es h
    · exact ⟨J0, hJ0, hJ0.1.2.2.1 r es h⟩
  · simp only [meet] at h; split at h
    · exact hJ0.1.2.2.2 r es (h J0 hJ0)
    · obtain ⟨J, hJ, hh⟩ := h; exact hJ.1.2.2.2 r es hh
  · by_contra hno
    simp only [Holds, not_exists, not_and] at hno
    have key : ∃ J ∈ family base lo up Cs, ∀ l ∈ c, l.Rises pol → ¬ l.Holds J.holds := by
      by_cases hr : ∃ l0 ∈ c, l0.Rises pol
      · obtain ⟨l0, hl0, hr0⟩ := hr
        have h0 := hno l0 hl0
        rw [holds_meet_of_rises hr0] at h0
        simp only [not_forall] at h0
        obtain ⟨J, hJ, hf⟩ := h0
        exact ⟨J, hJ, fun l hl hrl => (hH c hc l hl l0 hl0 hrl hr0) ▸ hf⟩
      · simp only [not_exists, not_and] at hr
        exact ⟨J0, hJ0, fun l hl hrl => absurd hrl (hr l hl)⟩
    obtain ⟨J, hJ, hf⟩ := key
    obtain ⟨l, hl, hlJ⟩ := hJ.2 c hc
    by_cases hrl : l.Rises pol
    · exact hf l hl hrl hlJ
    · exact hno l hl ((holds_meet_of_falls hrl).2 ⟨J, hJ, hlJ⟩)

/-- **The meet lies below every member.** -/
theorem meet_le {J : Interp σ E} (hJ : J ∈ family base lo up Cs) :
    PolLE pol (meet base pol (family base lo up Cs)) J where
  dom := hJ.1.1.symm
  const := hJ.1.2.1.symm
  up r hr es h := by simp only [meet, hr, ite_true] at h; exact h J hJ
  down r hr es h := by simp only [meet, hr, Bool.false_eq_true, ite_false]; exact ⟨J, hJ, h⟩

/-- **Horn clauses: necessity is decided at the meet.** -/
theorem horn_forall_iff (hH : ∀ c ∈ Cs, c.Horn pol) (hne : (family base lo up Cs).Nonempty)
    {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign E) :
    (∀ J ∈ family base lo up Cs, sat J ρ φ) ↔ sat (meet base pol (family base lo up Cs)) ρ φ :=
  Cascade.Bracket.forall_iff
    (Cascade.Bracket.bottoms_of_mem (meet_mem hH hne) fun _ hJ => meet_le hJ) (oriented_mono ho ρ)

/-- **Dual Horn clauses: possibility is decided at the meet along the opposite orientation**,
which is the greatest member along `pol`. -/
theorem dualHorn_exists_iff (hH : ∀ c ∈ Cs, c.Horn (fun r => !pol r))
    (hne : (family base lo up Cs).Nonempty) {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign E) :
    (∃ J ∈ family base lo up Cs, sat J ρ φ) ↔
      sat (meet base (fun r => !pol r) (family base lo up Cs)) ρ φ :=
  Cascade.Bracket.exists_iff
    (Cascade.Bracket.tops_of_mem (meet_mem hH hne)
      fun _ hJ => (meet_le (pol := fun r => !pol r) hJ).flip (fun _ => rfl))
    (oriented_mono ho ρ)

end Clause

/-! ## Implications as clauses -/

namespace Implication

/-- The clause `¬ premise ∨ conclusion`. -/
def toClause (i : Implication σ E) : Clause σ E := [⟨false, i.prem⟩, ⟨true, i.concl⟩]

theorem toClause_holds (i : Implication σ E) (X : σ.rel → List E → Prop) :
    i.toClause.Holds X ↔ (X i.prem.1 i.prem.2 → X i.concl.1 i.concl.2) := by
  simp only [toClause, Clause.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Literal.Holds, Bool.false_eq_true, ite_false, ite_true]
  tauto

/-- **An implication is Horn along `pol` iff it does not lead from `pol = false` to `pol = true`.** -/
theorem horn_toClause_iff (i : Implication σ E) (pol : σ.rel → Bool) :
    i.toClause.Horn pol ↔ (pol i.concl.1 = true → pol i.prem.1 = true) := by
  simp only [Clause.Horn, toClause, List.mem_cons, List.not_mem_nil, or_false, Literal.Rises]
  constructor
  · intro h hc
    by_contra hp
    have := h _ (Or.inl rfl) _ (Or.inr rfl) (by simpa using hp) hc.symm
    simp at this
  · rintro h l (rfl | rfl) l' (rfl | rfl) h1 h2
    · rfl
    · have := h h2.symm; simp_all
    · have := h h1.symm; simp_all
    · rfl

/-- The implication family is the clause family of the implications read as clauses. -/
theorem family_eq_clauses (base : Interp σ E) (lo up : σ.rel → List E → Prop)
    (K : Set (Implication σ E)) :
    family base lo up K = Clause.family base lo up (toClause '' K) := by
  ext J
  simp only [family, Clause.family, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, toClause_holds]
  rfl

/-- **Under the guard, the constructed lower member is the pointwise meet of the family** along
`pol`: the closure of the known tuples is what holds in every member, the interior of the possible
tuples what holds in some member.  No condition on the orientation of the implications is needed for
this identity; it is needed for the meet to be a member (`lower_mem`, `Clause.meet_mem`). -/
theorem lower_eq_meet {base : Interp σ E} {lo up : σ.rel → List E → Prop} {K : Set (Implication σ E)}
    (hg : Guard K lo up) (pol : σ.rel → Bool) :
    lower base lo up K pol = Clause.meet base pol (family base lo up K) := by
  have hclo : { base with holds := closure K lo } ∈ family base lo up K :=
    ⟨⟨rfl, rfl, fun _ _ h => le_closure h, hg⟩, closure_closed⟩
  have hint : { base with holds := interior K up } ∈ family base lo up K :=
    ⟨⟨rfl, rfl, fun r es h => guard_iff_le_interior.1 hg r es h, fun _ _ h => interior_le h⟩,
      interior_closed⟩
  simp only [lower, upper, Clause.meet]
  congr 1
  funext r es
  apply propext
  by_cases h : pol r = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · intro hc J hJ; exact closure_le hJ.2 hJ.1.2.2.1 hc
    · intro hall; exact hall _ hclo
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    constructor
    · intro hi; exact ⟨_, hint, hi⟩
    · rintro ⟨J, hJ, hh⟩; exact le_interior hJ.2 hJ.1.2.2.2 hh

/-- **Under the guard, the constructed upper member is the pointwise meet along the opposite
orientation**, the pointwise join along `pol`. -/
theorem upper_eq_meet {base : Interp σ E} {lo up : σ.rel → List E → Prop} {K : Set (Implication σ E)}
    (hg : Guard K lo up) (pol : σ.rel → Bool) :
    upper base lo up K pol = Clause.meet base (fun r => !pol r) (family base lo up K) := by
  rw [← lower_eq_meet hg]
  simp only [lower, Bool.not_not]

end Implication

/-! ## Horn rules: the least member by forward chaining -/

/-- **A Horn rule**: when every premise tuple holds, the conclusion tuple holds. -/
structure Rule (σ : Signature) (E : Type) where
  prems : List (σ.rel × List E)
  concl : σ.rel × List E

namespace Rule

variable {Rs : Set (Rule σ E)} {lo up : σ.rel → List E → Prop}

/-- An extent closed under the rules. -/
def Closed (Rs : Set (Rule σ E)) (X : σ.rel → List E → Prop) : Prop :=
  ∀ ρ ∈ Rs, (∀ p ∈ ρ.prems, X p.1 p.2) → X ρ.concl.1 ρ.concl.2

/-- **Forward-chaining closure**: the tuples in every closed extent containing `lo`. -/
def closure (Rs : Set (Rule σ E)) (lo : σ.rel → List E → Prop) : σ.rel → List E → Prop :=
  fun r es => ∀ X, Closed Rs X → (∀ r' es', lo r' es' → X r' es') → X r es

theorem closure_closed : Closed Rs (closure Rs lo) :=
  fun ρ hρ h X hX hlo => hX ρ hρ (fun p hp => h p hp X hX hlo)

/-- The members of the interval closed under the rules. -/
def family (base : Interp σ E) (lo up : σ.rel → List E → Prop) (Rs : Set (Rule σ E)) :
    Set (Interp σ E) :=
  {J | J ∈ interval base lo up ∧ Closed Rs J.holds}

/-- Every symbol of every rule has `pol = true`. -/
def Positive (pol : σ.rel → Bool) (Rs : Set (Rule σ E)) : Prop :=
  ∀ ρ ∈ Rs, pol ρ.concl.1 = true ∧ ∀ p ∈ ρ.prems, pol p.1 = true

/-- **The least member**: the closure for the symbols with `pol = true`, every possible tuple for
the others. -/
def least (base : Interp σ E) (lo up : σ.rel → List E → Prop) (Rs : Set (Rule σ E))
    (pol : σ.rel → Bool) : Interp σ E :=
  { base with holds := fun r es => if pol r then closure Rs lo r es else up r es }

variable {base : Interp σ E}

/-- **Nonemptiness of a Horn family is decided by forward chaining.** -/
theorem guard_iff_nonempty :
    (∀ r es, closure Rs lo r es → up r es) ↔ (family base lo up Rs).Nonempty := by
  constructor
  · intro hg
    exact ⟨{ base with holds := closure Rs lo }, ⟨rfl, rfl, fun _ _ h _ _ hlo => hlo _ _ h, hg⟩,
      closure_closed⟩
  · rintro ⟨J, ⟨-, -, hlo, hup⟩, hJ⟩ r es h
    exact hup r es (h _ hJ hlo)

theorem least_mem {pol : σ.rel → Bool} (hP : Positive pol Rs)
    (hg : ∀ r es, closure Rs lo r es → up r es) : least base lo up Rs pol ∈ family base lo up Rs := by
  refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, fun ρ hρ h => ?_⟩
  · simp only [least]; split
    · exact fun _ _ hlo => hlo _ _ h
    · exact hg r es (fun _ _ hlo => hlo _ _ h)
  · simp only [least] at h; split at h
    · exact hg r es h
    · exact h
  · simp only [least] at h ⊢
    simp only [(hP ρ hρ).1, ite_true]
    exact closure_closed ρ hρ (fun p hp => by
      have := h p hp; simp only [(hP ρ hρ).2 p hp, ite_true] at this; exact this)

theorem least_le {pol : σ.rel → Bool} {J : Interp σ E} (hJ : J ∈ family base lo up Rs) :
    PolLE pol (least base lo up Rs pol) J where
  dom := hJ.1.1.symm
  const := hJ.1.2.1.symm
  up r hr es h := by simp only [least, hr, ite_true] at h; exact h _ hJ.2 hJ.1.2.2.1
  down r hr es h := by simp only [least, hr, Bool.false_eq_true, ite_false]; exact hJ.1.2.2.2 r es h

/-- **Meets stay in the family** of rules whose symbols are positive along `pol`. -/
theorem polInf_mem {pol : σ.rel → Bool} (hP : Positive pol Rs) {I J : Interp σ E}
    (hI : I ∈ family base lo up Rs) (hJ : J ∈ family base lo up Rs) :
    Implication.polInf pol I J ∈ family base lo up Rs := by
  obtain ⟨⟨hId, hIc, hIlo, hIup⟩, hIK⟩ := hI
  obtain ⟨⟨-, -, hJlo, hJup⟩, hJK⟩ := hJ
  refine ⟨⟨hId, hIc, fun r es h => ?_, fun r es h => ?_⟩, fun ρ hρ h => ?_⟩
  · simp only [Implication.polInf]; split
    · exact ⟨hIlo r es h, hJlo r es h⟩
    · exact Or.inl (hIlo r es h)
  · simp only [Implication.polInf] at h; split at h
    · exact hIup r es h.1
    · exact h.elim (hIup r es) (hJup r es)
  · have hp : ∀ p ∈ ρ.prems, I.holds p.1 p.2 ∧ J.holds p.1 p.2 := fun p hp => by
      have := h p hp; simp only [Implication.polInf, (hP ρ hρ).2 p hp, ite_true] at this; exact this
    simp only [Implication.polInf, (hP ρ hρ).1, ite_true]
    exact ⟨hIK ρ hρ (fun p h' => (hp p h').1), hJK ρ hρ (fun p h' => (hp p h').2)⟩

/-- A rule read as the clause `¬ p₁ ∨ … ∨ ¬ pₖ ∨ c`. -/
def toClause (ρ : Rule σ E) : Clause σ E := ⟨true, ρ.concl⟩ :: ρ.prems.map (fun p => ⟨false, p⟩)

/-- **A rule with positive symbols is Horn along `pol`**: only its conclusion rises. -/
theorem horn_toClause {pol : σ.rel → Bool} {ρ : Rule σ E}
    (hP : pol ρ.concl.1 = true ∧ ∀ p ∈ ρ.prems, pol p.1 = true) : ρ.toClause.Horn pol := by
  have key : ∀ l ∈ ρ.toClause, l.Rises pol → l = ⟨true, ρ.concl⟩ := by
    intro l hl hr
    simp only [toClause, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨p, hp, rfl⟩
    · rfl
    · simp only [Literal.Rises, hP.2 p hp] at hr; cases hr
  exact fun l hl l' hl' h1 h2 => (key l hl h1).trans (key l' hl' h2).symm

/-- **Necessity under Horn rules is decided at the forward-chaining closure.** -/
theorem forall_iff {pol : σ.rel → Bool} (hP : Positive pol Rs)
    (hg : ∀ r es, closure Rs lo r es → up r es) {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign E) :
    (∀ J ∈ family base lo up Rs, sat J ρ φ) ↔ sat (least base lo up Rs pol) ρ φ :=
  Cascade.Bracket.forall_iff
    (Cascade.Bracket.bottoms_of_mem (least_mem hP hg) fun _ hJ => least_le hJ) (oriented_mono ho ρ)

end Rule

/-! ## The boundaries -/

namespace Boundary

/-- One sort; two unary symbols, `R` (`true`) and `S` (`false`). -/
abbrev sig : Signature := ⟨Unit, Bool, fun _ => [()]⟩

/-- Every number is an element and names itself; nothing holds. -/
def base : Interp sig ℕ := ⟨fun _ => Set.univ, fun c => some c, fun _ _ => False⟩

/-- Nothing is known. -/
def none₀ : sig.rel → List ℕ → Prop := fun _ _ => False

def R (c : ℕ) : Formula sig := .rel true [.const c]
def S (c : ℕ) : Formula sig := .rel false [.const c]

/-- `R` positive, `S` negative. -/
def pol : sig.rel → Bool := fun b => b

theorem sat_atom {J : Interp sig ℕ} (hc : J.const = base.const) (b : Bool) (c : ℕ) :
    sat J Assign.empty (.rel b [.const c]) ↔ J.holds b [c] := by
  simp [sat, Term.evalList, Term.eval, hc, base]

theorem oriented_atom {p : sig.rel → Bool} {b : Bool} (h : p b = true) (c : ℕ) :
    (Formula.rel (σ := sig) b [.const c]).Oriented p :=
  ⟨fun r hr => by simp only [Formula.occ, ite_true, List.mem_singleton] at hr; subst hr; exact h,
   fun r hr => by simp [Formula.occ] at hr⟩

theorem oriented_not_atom {p : sig.rel → Bool} {b : Bool} (h : p b = false) (c : ℕ) :
    (Formula.not (.rel (σ := sig) b [.const c])).Oriented p :=
  ⟨fun r hr => by simp [Formula.occ] at hr,
   fun r hr => by
    simp only [Formula.occ, Bool.not_false, ite_true, List.mem_singleton] at hr; subst hr; exact h⟩

/-- An interpretation over the base with the given extent. -/
def mk (X : sig.rel → List ℕ → Prop) : Interp sig ℕ := { base with holds := X }

theorem sat_mk (X : sig.rel → List ℕ → Prop) (b : Bool) (c : ℕ) :
    sat (mk X) Assign.empty (.rel b [.const c]) ↔ X b [c] := sat_atom (J := mk X) rfl b c

/-! ### (a) An implication between symbols of opposite polarity -/

/-- `R(0)` and `S(1)` open. -/
def upRS : sig.rel → List ℕ → Prop := fun r es => (r = true ∧ es = [0]) ∨ (r = false ∧ es = [1])

/-- `R(0) → S(1)`. -/
def crossing : Set (Implication sig ℕ) := {⟨(true, [0]), (false, [1])⟩}

theorem crossing_guard : Implication.Guard crossing none₀ upRS := fun _ _ h =>
  (Implication.closure_le (X := fun _ _ => False) (fun _ _ h => h) (fun _ _ h => h) h).elim

/-- **Necessity survives** an implication from a positive to a negative symbol: it is decided at the
lower member. -/
theorem crossing_forall {φ : Formula sig} (ho : φ.Oriented pol) (ρ : Assign ℕ) :
    (∀ J ∈ Implication.family base none₀ upRS crossing, sat J ρ φ) ↔
      sat (Implication.lower base none₀ upRS crossing pol) ρ φ :=
  Implication.forall_iff (fun i hi hp => by
    simp only [crossing, Set.mem_singleton_iff] at hi; subst hi; simp [pol] at hp) crossing_guard ho ρ

/-- **Possibility does not survive**: `R(0)` is possible, `¬S(1)` is possible, both together are
not; no interpretation decides the possibility of every formula oriented with `R` positive and `S`
negative. -/
theorem crossing_no_decider :
    ¬ ∃ T : Interp sig ℕ, ∀ χ : Formula sig, χ.Oriented pol →
      ((∃ J ∈ Implication.family base none₀ upRS crossing, sat J Assign.empty χ) ↔
        sat T Assign.empty χ) := by
  apply no_possibility_decider (oriented_atom (b := true) rfl 0) (oriented_not_atom (b := false) rfl 1)
  · refine ⟨mk upRS, ⟨⟨rfl, rfl, fun _ _ h => h.elim, fun _ _ h => h⟩, ?_⟩, ?_⟩
    · intro i hi _; simp only [crossing, Set.mem_singleton_iff] at hi; subst hi; simp [mk, upRS]
    · rw [sat_mk]; simp [upRS]
  · refine ⟨mk none₀, ⟨⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h.elim⟩, fun _ _ h => h⟩, ?_⟩
    show ¬ sat _ _ _
    rw [sat_mk]; simp [none₀]
  · rintro ⟨J, ⟨⟨-, hc, -, -⟩, hK⟩, h1, h2⟩
    rw [sat_atom hc] at h1
    exact h2 ((sat_atom hc false 1).2 (hK _ rfl h1))

/-! ### (b) Exclusive constraints -/

/-- `R(0)` and `R(1)` open. -/
def upR01 : sig.rel → List ℕ → Prop := fun r es => r = true ∧ (es = [0] ∨ es = [1])

/-- "At most one of `R(0)`, `R(1)`": the clause `¬R(0) ∨ ¬R(1)`. -/
def atMostOne : Set (Clause sig ℕ) := {[⟨false, (true, [0])⟩, ⟨false, (true, [1])⟩]}

/-- "Exactly one of `R(0)`, `R(1)`". -/
def exactlyOne : Set (Clause sig ℕ) :=
  {[⟨true, (true, [0])⟩, ⟨true, (true, [1])⟩], [⟨false, (true, [0])⟩, ⟨false, (true, [1])⟩]}

theorem atMostOne_nonempty : (Clause.family base none₀ upR01 atMostOne).Nonempty :=
  ⟨mk none₀, ⟨rfl, rfl, fun _ _ h => h, fun _ _ h => h.elim⟩, fun c hc => by
    simp only [atMostOne, Set.mem_singleton_iff] at hc; subst hc
    exact ⟨_, List.mem_cons_self .., by simp [Literal.Holds, mk, none₀]⟩⟩

/-- **"At most one" keeps necessity for positive formulas**: it is a Horn clause along the positive
orientation, decided at the meet. -/
theorem atMostOne_forall {φ : Formula sig} (ho : φ.Oriented (fun _ => true)) (ρ : Assign ℕ) :
    (∀ J ∈ Clause.family base none₀ upR01 atMostOne, sat J ρ φ) ↔
      sat (Clause.meet base (fun _ => true) (Clause.family base none₀ upR01 atMostOne)) ρ φ := by
  refine Clause.horn_forall_iff (fun c hc => ?_) atMostOne_nonempty ho ρ
  simp only [atMostOne, Set.mem_singleton_iff] at hc; subst hc
  intro l hl l' _ hr _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp [Literal.Rises] at hr

theorem mem_atMostOne_family {X : sig.rel → List ℕ → Prop} (hup : ∀ r es, X r es → upR01 r es)
    (h : ¬ (X true [0] ∧ X true [1])) : mk X ∈ Clause.family base none₀ upR01 atMostOne :=
  ⟨⟨rfl, rfl, fun _ _ h => h.elim, hup⟩, fun c hc => by
    simp only [atMostOne, Set.mem_singleton_iff] at hc; subst hc
    by_cases h0 : X true [0]
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by
        simp only [Literal.Holds, Bool.false_eq_true, ite_false, mk]; exact fun h1 => h ⟨h0, h1⟩⟩
    · exact ⟨_, List.mem_cons_self .., by simpa [Literal.Holds, mk] using h0⟩⟩

/-- **"At most one" loses possibility**: `R(0)` and `R(1)` are each possible, not together. -/
theorem atMostOne_no_decider :
    ¬ ∃ T : Interp sig ℕ, ∀ χ : Formula sig, χ.Oriented (fun _ => true) →
      ((∃ J ∈ Clause.family base none₀ upR01 atMostOne, sat J Assign.empty χ) ↔
        sat T Assign.empty χ) := by
  apply no_possibility_decider (oriented_atom (p := fun _ => true) (b := true) rfl 0)
    (oriented_atom (p := fun _ => true) (b := true) rfl 1)
  · refine ⟨mk (fun r es => r = true ∧ es = [0]), mem_atMostOne_family
      (fun r es h => ⟨h.1, Or.inl h.2⟩) (by simp), ?_⟩
    rw [sat_mk]; simp
  · refine ⟨mk (fun r es => r = true ∧ es = [1]), mem_atMostOne_family
      (fun r es h => ⟨h.1, Or.inr h.2⟩) (by simp), ?_⟩
    rw [sat_mk]; simp
  · rintro ⟨J, ⟨⟨-, hc, -, -⟩, hC⟩, h1, h2⟩
    rw [sat_atom hc] at h1 h2
    obtain ⟨l, hl, hh⟩ := hC _ rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp_all [Literal.Holds]

theorem mem_exactlyOne_family {X : sig.rel → List ℕ → Prop} (hup : ∀ r es, X r es → upR01 r es)
    (h : X true [0] ∧ ¬ X true [1] ∨ ¬ X true [0] ∧ X true [1]) :
    mk X ∈ Clause.family base none₀ upR01 exactlyOne := by
  refine ⟨⟨rfl, rfl, fun _ _ h => h.elim, hup⟩, fun c hc => ?_⟩
  simp only [exactlyOne, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl <;> rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨_, List.mem_cons_self .., by simpa [Literal.Holds, mk] using h0⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simpa [Literal.Holds, mk] using h1⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simpa [Literal.Holds, mk] using h1⟩
  · exact ⟨_, List.mem_cons_self .., by simpa [Literal.Holds, mk] using h0⟩

/-- The two members of "exactly one". -/
abbrev only0 : Interp sig ℕ := mk (fun r es => r = true ∧ es = [0])
abbrev only1 : Interp sig ℕ := mk (fun r es => r = true ∧ es = [1])

theorem only0_mem : only0 ∈ Clause.family base none₀ upR01 exactlyOne :=
  mem_exactlyOne_family (fun r es h => ⟨h.1, Or.inl h.2⟩) (Or.inl (by simp))

theorem only1_mem : only1 ∈ Clause.family base none₀ upR01 exactlyOne :=
  mem_exactlyOne_family (fun r es h => ⟨h.1, Or.inr h.2⟩) (Or.inr (by simp))

theorem exactlyOne_cases {J : Interp sig ℕ} (hJ : J ∈ Clause.family base none₀ upR01 exactlyOne) :
    (J.holds true [0] ∨ J.holds true [1]) ∧ ¬ (J.holds true [0] ∧ J.holds true [1]) := by
  obtain ⟨l, hl, hh⟩ := hJ.2 _ (Or.inl rfl)
  obtain ⟨l', hl', hh'⟩ := hJ.2 _ (Or.inr rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hl'
  constructor
  · rcases hl with rfl | rfl <;> simp_all [Literal.Holds]
  · rcases hl' with rfl | rfl <;> simp_all [Literal.Holds]

/-- **"Exactly one" loses possibility, for either orientation of `R`.** -/
theorem exactlyOne_no_possibility_decider (p : sig.rel → Bool) :
    ¬ ∃ T : Interp sig ℕ, ∀ χ : Formula sig, χ.Oriented p →
      ((∃ J ∈ Clause.family base none₀ upR01 exactlyOne, sat J Assign.empty χ) ↔
        sat T Assign.empty χ) := by
  cases hp : p true
  · apply no_possibility_decider (oriented_not_atom hp 0) (oriented_not_atom hp 1)
    · exact ⟨only1, only1_mem, by show ¬ _; rw [sat_mk]; simp⟩
    · exact ⟨only0, only0_mem, by show ¬ _; rw [sat_mk]; simp⟩
    · rintro ⟨J, hJ, h1, h2⟩
      have hc := hJ.1.2.1
      have h1' : ¬ J.holds true [0] := fun h => h1 ((sat_atom hc true 0).2 h)
      have h2' : ¬ J.holds true [1] := fun h => h2 ((sat_atom hc true 1).2 h)
      exact (exactlyOne_cases hJ).1.elim h1' h2'
  · apply no_possibility_decider (oriented_atom hp 0) (oriented_atom hp 1)
    · exact ⟨only0, only0_mem, by rw [sat_mk]; simp⟩
    · exact ⟨only1, only1_mem, by rw [sat_mk]; simp⟩
    · rintro ⟨J, hJ, h1, h2⟩
      have hc := hJ.1.2.1
      exact (exactlyOne_cases hJ).2 ⟨(sat_atom hc true 0).1 h1, (sat_atom hc true 1).1 h2⟩

/-- **"Exactly one" loses necessity, for either orientation of `R`.** -/
theorem exactlyOne_no_necessity_decider (p : sig.rel → Bool) :
    ¬ ∃ T : Interp sig ℕ, ∀ χ : Formula sig, χ.Oriented p →
      ((∀ J ∈ Clause.family base none₀ upR01 exactlyOne, sat J Assign.empty χ) ↔
        sat T Assign.empty χ) := by
  cases hp : p true
  · apply no_necessity_decider (oriented_not_atom hp 0) (oriented_not_atom hp 1)
    · intro J hJ
      have hc := hJ.1.2.1
      by_cases h0 : J.holds true [0]
      · exact Or.inr (fun h1 => (exactlyOne_cases hJ).2 ⟨h0, (sat_atom hc true 1).1 h1⟩)
      · exact Or.inl (fun h => h0 ((sat_atom hc true 0).1 h))
    · intro h; exact h only0 only0_mem ((sat_mk _ true 0).2 (by simp))
    · intro h; exact h only1 only1_mem ((sat_mk _ true 1).2 (by simp))
  · apply no_necessity_decider (oriented_atom hp 0) (oriented_atom hp 1)
    · intro J hJ
      have hc := hJ.1.2.1
      exact (exactlyOne_cases hJ).1.elim (fun h => Or.inl ((sat_atom hc true 0).2 h))
        (fun h => Or.inr ((sat_atom hc true 1).2 h))
    · intro h; have := (sat_mk _ true 0).1 (h only1 only1_mem); simp at this
    · intro h; have := (sat_mk _ true 1).1 (h only0 only0_mem); simp at this

/-! ### (c) A Horn rule with two premises -/

/-- `R(0) ∧ R(1) → R(2)`; with `R(0)`, `R(1)` open and `R(2)` impossible. -/
def twoPremise : Set (Rule sig ℕ) := {⟨[(true, [0]), (true, [1])], (true, [2])⟩}

theorem twoPremise_guard : ∀ r es, Rule.closure twoPremise none₀ r es → upR01 r es :=
  fun r es h => (h (fun _ _ => False) (fun ρ hρ hp => by
    simp only [twoPremise, Set.mem_singleton_iff] at hρ; subst hρ
    exact hp _ (List.mem_cons_self ..)) (fun _ _ h => h)).elim

/-- **Necessity of positive formulas survives** a two-premise Horn rule: it is decided at the
forward-chaining closure of the known tuples. -/
theorem twoPremise_forall {φ : Formula sig} (ho : φ.Oriented (fun _ => true)) (ρ : Assign ℕ) :
    (∀ J ∈ Rule.family base none₀ upR01 twoPremise, sat J ρ φ) ↔
      sat (Rule.least base none₀ upR01 twoPremise (fun _ => true)) ρ φ :=
  Rule.forall_iff (fun ρ hρ => by
    simp only [twoPremise, Set.mem_singleton_iff] at hρ; subst hρ; simp) twoPremise_guard ho ρ

theorem mem_twoPremise_family {X : sig.rel → List ℕ → Prop} (hup : ∀ r es, X r es → upR01 r es)
    (h : ¬ (X true [0] ∧ X true [1])) : mk X ∈ Rule.family base none₀ upR01 twoPremise :=
  ⟨⟨rfl, rfl, fun _ _ h => h.elim, hup⟩, fun ρ hρ hp => by
    simp only [twoPremise, Set.mem_singleton_iff] at hρ; subst hρ
    exact (h ⟨hp _ (List.mem_cons_self ..), hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩).elim⟩

/-- **Closed under meets, not under joins**: the members `{R(0)}` and `{R(1)}` have the join
`{R(0), R(1)}`, which is not a member. -/
theorem twoPremise_not_join_closed :
    only0 ∈ Rule.family base none₀ upR01 twoPremise ∧ only1 ∈ Rule.family base none₀ upR01 twoPremise ∧
      Implication.polSup (fun _ => true) only0 only1 ∉ Rule.family base none₀ upR01 twoPremise := by
  refine ⟨mem_twoPremise_family (fun r es h => ⟨h.1, Or.inl h.2⟩) (by simp),
    mem_twoPremise_family (fun r es h => ⟨h.1, Or.inr h.2⟩) (by simp), ?_⟩
  rintro ⟨⟨-, -, -, hup⟩, hK⟩
  have := hup _ _ (hK _ rfl (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [Implication.polSup, Implication.polInf, only0, only1, mk]))
  simp [upR01] at this

/-- **Possibility does not survive**: `R(0)` and `R(1)` are each possible, not together. -/
theorem twoPremise_no_decider :
    ¬ ∃ T : Interp sig ℕ, ∀ χ : Formula sig, χ.Oriented (fun _ => true) →
      ((∃ J ∈ Rule.family base none₀ upR01 twoPremise, sat J Assign.empty χ) ↔
        sat T Assign.empty χ) := by
  have h0 := twoPremise_not_join_closed.1
  have h1 := twoPremise_not_join_closed.2.1
  apply no_possibility_decider (oriented_atom (p := fun _ => true) (b := true) rfl 0)
    (oriented_atom (p := fun _ => true) (b := true) rfl 1)
  · exact ⟨only0, h0, by rw [sat_mk]; simp⟩
  · exact ⟨only1, h1, by rw [sat_mk]; simp⟩
  · rintro ⟨J, ⟨⟨-, hc, -, hup⟩, hK⟩, h1, h2⟩
    rw [sat_atom hc] at h1 h2
    have := hup _ _ (hK _ rfl (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption))
    simp [upR01] at this

/-! ### The guard is needed -/

/-- `R(0)` known, `R(1)` impossible, `R(0) → R(1)`. -/
def known0 : sig.rel → List ℕ → Prop := fun r es => r = true ∧ es = [0]

def forcedOut : Set (Implication sig ℕ) := {⟨(true, [0]), (true, [1])⟩}

/-- **The global guard is needed**: the family is empty, yet the condition of the question with
true presupposition and body holds at the upper member of every orientation — three evaluations
without the guard would answer *determined yes* where the verdict is *no admissible situation*. -/
theorem guard_needed (p : sig.rel → Bool) :
    ¬ Implication.Guard forcedOut known0 known0 ∧
      Implication.family base known0 known0 forcedOut = ∅ ∧
      sat (Implication.upper base known0 known0 forcedOut p) Assign.empty
        (Question.yesCond ⟨.tt, .tt⟩) ∧
      (Question.mk (σ := sig) .tt .tt).verdict (Implication.family base known0 known0 forcedOut) =
        .noAdmissible := by
  have hng : ¬ Implication.Guard forcedOut known0 known0 := by
    intro hg
    have h1 : Implication.closure forcedOut known0 true [1] :=
      Implication.closure_closed (K := forcedOut) (lo := known0) ⟨(true, [0]), (true, [1])⟩ rfl
        (Implication.le_closure ⟨rfl, rfl⟩)
    have := hg _ _ h1; simp [known0] at this
  exact ⟨hng, Implication.family_eq_empty hng, ⟨trivial, trivial⟩,
    Implication.verdict_of_not_guard _ hng⟩

end Boundary

end Cascade.Language
