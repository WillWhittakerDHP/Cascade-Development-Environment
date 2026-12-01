import Cascade.Language.Polarity

/-!
# Cascade.Language.Implication — interval supply under implication constraints

An interval family (`interval`) lets every open tuple vary independently.  An **implication**
between two ground tuples, `R(ā) → S(b̄)`, correlates them: an admissible interpretation that holds
of the premise holds of the conclusion.  The **constrained family** `Implication.family base lo up K`
is the set of members of the interval closed under a set `K` of implications.  Two pairs of tuples
`R(a) → R(b)`, `R(b) → R(a)` make the two tuples vary together; the family is then no longer a
product of independent choices.

**The two constructed extremes.**  Every member contains the **closure** of the known tuples under
the implications (`closure`: the tuples forced by the known ones) and lies inside the **interior**
of the possible tuples (`interior`: the possible tuples none of whose consequences is impossible).
The family is nonempty exactly when the closure stays among the possible tuples — the **guard**
(`Guard`, `guard_iff_nonempty`); equivalently the known tuples lie in the interior
(`guard_iff_le_interior`), and then closure ⊆ interior (`closure_le_interior`).  When the guard
fails the family is empty and every question has *no admissible situation*
(`verdict_of_not_guard`).

For an orientation `pol` of the symbols, `upper pol` takes the interior of the symbols with
`pol = true` and the closure of the others; `lower pol` the reverse.  Every member lies between
them along the polarity order of `sat_polarity` (`le_upper`, `lower_le`), with no hypothesis on the
implications.  Under the guard they are themselves members in the direction the implications
allow:

* `upper pol` is a member when **no implication leads from a symbol with `pol = true` to one with
  `pol = false`** (`Upward pol K`, `upper_mem`); possibility of a formula oriented by `pol` is then
  decided at `upper pol` (`exists_iff`);
* `lower pol` is a member when no implication leads from `pol = false` to `pol = true`
  (`lower_mem`); necessity is decided at `lower pol` (`forall_iff`).

When every implication links symbols of one polarity (`Homogeneous`), both hold, the family is a
sublattice of the interval in the polarity order (`polInf_mem`, `polSup_mem`), and a polar question
whose three answer conditions are oriented compatibly with the implications is decided by the guard
and three evaluations, one at the upper member of each condition's orientation (`verdict_eq`).  This
is the bracket theorem — a member above every member decides possibility, and a member below every
member necessity, of every question carried upward (`Cascade.Bracket.exists_iff`,
`Cascade.Bracket.forall_iff`, `Cascade.Bracket.tops_of_mem`, `Cascade.Bracket.bottoms_of_mem`) — for
the polarity order, along which an oriented formula is monotone (`oriented_mono`).

**What a polarity-consistent question sees of a correlation.**  The verdict depends on the family
only through the two constructed extremes.  A correlation that forces no tuple and excludes none
(closure = known, interior = possible) is invisible to every question of the class: its verdict is
the verdict over the unconstrained interval (`verdict_eq_interval`), although the family is smaller.
-/

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Reversing an orientation; connectives of oriented formulas -/

/-- Reversing the orientation reverses the polarity order. -/
theorem PolLE.flip {pol pol' : σ.rel → Bool} (hp : ∀ r, pol' r = !pol r) {I J : Interp σ E}
    (h : PolLE pol' I J) : PolLE pol J I where
  dom := h.dom.symm
  const := h.const.symm
  up r hr es hJ := h.down r (by rw [hp, hr]; rfl) es hJ
  down r hr es hI := h.up r (by rw [hp, hr]; rfl) es hI

theorem Formula.Oriented.and {pol : σ.rel → Bool} {φ ψ : Formula σ} (h1 : φ.Oriented pol)
    (h2 : ψ.Oriented pol) : (Formula.and φ ψ).Oriented pol := by
  constructor <;> intro r hr <;> simp only [Formula.occ, List.mem_append] at hr
  · exact hr.elim (h1.1 r) (h2.1 r)
  · exact hr.elim (h1.2 r) (h2.2 r)

theorem Formula.Oriented.or {pol : σ.rel → Bool} {φ ψ : Formula σ} (h1 : φ.Oriented pol)
    (h2 : ψ.Oriented pol) : (Formula.or φ ψ).Oriented pol := by
  constructor <;> intro r hr <;> simp only [Formula.occ, List.mem_append] at hr
  · exact hr.elim (h1.1 r) (h2.1 r)
  · exact hr.elim (h1.2 r) (h2.2 r)

/-! ## Implications and the constrained family -/

/-- **A ground implication**: whenever the premise tuple holds, the conclusion tuple holds. -/
structure Implication (σ : Signature) (E : Type) where
  prem : σ.rel × List E
  concl : σ.rel × List E

namespace Implication

variable {K : Set (Implication σ E)} {lo up X : σ.rel → List E → Prop}

/-- An extent (the tuples of every symbol) closed under the implications. -/
def Closed (K : Set (Implication σ E)) (X : σ.rel → List E → Prop) : Prop :=
  ∀ i ∈ K, X i.prem.1 i.prem.2 → X i.concl.1 i.concl.2

/-- **The closure** of an extent: the tuples lying in every closed extent that contains it. -/
def closure (K : Set (Implication σ E)) (lo : σ.rel → List E → Prop) : σ.rel → List E → Prop :=
  fun r es => ∀ X, Closed K X → (∀ r' es', lo r' es' → X r' es') → X r es

/-- **The interior** of an extent: the tuples lying in some closed extent inside it. -/
def interior (K : Set (Implication σ E)) (up : σ.rel → List E → Prop) : σ.rel → List E → Prop :=
  fun r es => ∃ X, Closed K X ∧ (∀ r' es', X r' es' → up r' es') ∧ X r es

theorem closure_closed : Closed K (closure K lo) := fun i hi h X hX hlo => hX i hi (h X hX hlo)

theorem le_closure {r : σ.rel} {es : List E} (h : lo r es) : closure K lo r es :=
  fun _ _ hlo => hlo _ _ h

theorem closure_le (hX : Closed K X) (hlo : ∀ r es, lo r es → X r es) {r : σ.rel} {es : List E}
    (h : closure K lo r es) : X r es := h X hX hlo

theorem interior_closed : Closed K (interior K up) :=
  fun i hi ⟨X, hX, hup, h⟩ => ⟨X, hX, hup, hX i hi h⟩

theorem interior_le {r : σ.rel} {es : List E} (h : interior K up r es) : up r es :=
  let ⟨_, _, hup, hX⟩ := h; hup _ _ hX

theorem le_interior (hX : Closed K X) (hup : ∀ r es, X r es → up r es) {r : σ.rel} {es : List E}
    (h : X r es) : interior K up r es := ⟨X, hX, hup, h⟩

/-- **The constrained family**: the members of the interval closed under the implications. -/
def family (base : Interp σ E) (lo up : σ.rel → List E → Prop) (K : Set (Implication σ E)) :
    Set (Interp σ E) :=
  {J | J ∈ interval base lo up ∧ Closed K J.holds}

/-- **The guard**: the closure of the known tuples stays among the possible tuples. -/
def Guard (K : Set (Implication σ E)) (lo up : σ.rel → List E → Prop) : Prop :=
  ∀ r es, closure K lo r es → up r es

/-- No implication leads from a symbol with `pol = true` to a symbol with `pol = false`. -/
def Upward (pol : σ.rel → Bool) (K : Set (Implication σ E)) : Prop :=
  ∀ i ∈ K, pol i.prem.1 = true → pol i.concl.1 = true

/-- Every implication links two symbols of one polarity. -/
def Homogeneous (pol : σ.rel → Bool) (K : Set (Implication σ E)) : Prop :=
  ∀ i ∈ K, pol i.prem.1 = pol i.concl.1

theorem homogeneous_iff {pol : σ.rel → Bool} :
    Homogeneous pol K ↔ Upward pol K ∧ Upward (fun r => !pol r) K := by
  constructor
  · intro h
    exact ⟨fun i hi hp => (h i hi) ▸ hp, fun i hi hp => by
      show (!pol i.concl.1) = true; rw [← h i hi]; exact hp⟩
  · rintro ⟨h1, h2⟩ i hi
    cases hp : pol i.prem.1
    · cases hc : pol i.concl.1
      · rfl
      · have := h2 i hi (by simp [hp]); simp [hc] at this
    · exact (h1 i hi hp).symm

variable {base : Interp σ E}

/-- The member that is greatest along `pol`: the interior for the symbols with `pol = true`, the
closure for the others. -/
def upper (base : Interp σ E) (lo up : σ.rel → List E → Prop) (K : Set (Implication σ E))
    (pol : σ.rel → Bool) : Interp σ E :=
  { base with holds := fun r es => if pol r then interior K up r es else closure K lo r es }

/-- The member that is least along `pol`: the closure for the symbols with `pol = true`, the
interior for the others. -/
def lower (base : Interp σ E) (lo up : σ.rel → List E → Prop) (K : Set (Implication σ E))
    (pol : σ.rel → Bool) : Interp σ E :=
  upper base lo up K (fun r => !pol r)

theorem lower_holds {pol : σ.rel → Bool} (r : σ.rel) (es : List E) :
    (lower base lo up K pol).holds r es ↔ if pol r then closure K lo r es else interior K up r es := by
  cases h : pol r <;> simp [lower, upper, h]

/-! ## The guard -/

/-- **Nonemptiness is decided by the guard.** -/
theorem guard_iff_nonempty : Guard K lo up ↔ (family base lo up K).Nonempty := by
  constructor
  · intro hg
    exact ⟨{ base with holds := closure K lo }, ⟨rfl, rfl, fun _ _ h => le_closure h, hg⟩,
      closure_closed⟩
  · rintro ⟨J, ⟨-, -, hlo, hup⟩, hJ⟩ r es h
    exact hup r es (closure_le hJ hlo h)

/-- The guard holds iff the known tuples lie in the interior. -/
theorem guard_iff_le_interior : Guard K lo up ↔ ∀ r es, lo r es → interior K up r es := by
  constructor
  · intro hg r es h
    exact le_interior closure_closed hg (le_closure h)
  · intro h r es hc
    exact interior_le (closure_le interior_closed h hc)

/-- **Under the guard, closure ⊆ interior.** -/
theorem closure_le_interior (hg : Guard K lo up) {r : σ.rel} {es : List E} (h : closure K lo r es) :
    interior K up r es :=
  le_interior closure_closed hg h

/-- **The guard is closure ⊆ interior.** -/
theorem guard_iff_closure_le_interior :
    Guard K lo up ↔ ∀ r es, closure K lo r es → interior K up r es :=
  ⟨fun hg _ _ h => closure_le_interior hg h, fun h r es hc => interior_le (h r es hc)⟩

/-- **Without the guard the family is empty.** -/
theorem family_eq_empty (hg : ¬ Guard K lo up) : family base lo up K = ∅ := by
  by_contra hne
  exact hg (guard_iff_nonempty.2 (Set.nonempty_iff_ne_empty.2 hne))

/-! ## The constructed extremes -/

/-- **Every member lies below the upper member** along `pol`. -/
theorem le_upper {J : Interp σ E} (hJ : J ∈ family base lo up K) (pol : σ.rel → Bool) :
    PolLE pol J (upper base lo up K pol) where
  dom := hJ.1.1
  const := hJ.1.2.1
  up r hr es h := by
    simp only [upper, hr, ite_true]
    exact le_interior hJ.2 hJ.1.2.2.2 h
  down r hr es h := by
    simp only [upper, hr] at h
    exact closure_le hJ.2 hJ.1.2.2.1 (by simpa using h)

/-- **Every member lies above the lower member** along `pol`. -/
theorem lower_le {J : Interp σ E} (hJ : J ∈ family base lo up K) (pol : σ.rel → Bool) :
    PolLE pol (lower base lo up K pol) J :=
  (le_upper hJ (fun r => !pol r)).flip (fun _ => rfl)

/-- **Under the guard the lower member lies below the upper one**, for every orientation. -/
theorem lower_le_upper (hg : Guard K lo up) (pol : σ.rel → Bool) :
    PolLE pol (lower base lo up K pol) (upper base lo up K pol) where
  dom := rfl
  const := rfl
  up r hr es h := by
    rw [lower_holds] at h; simp only [hr, ite_true] at h
    simp only [upper, hr, ite_true]; exact closure_le_interior hg h
  down r hr es h := by
    rw [lower_holds]; simp only [hr, Bool.false_eq_true, ite_false]
    simp only [upper, hr, Bool.false_eq_true, ite_false] at h; exact closure_le_interior hg h

/-- **The upper member is admissible** when no implication leads from `pol = true` to
`pol = false`, under the guard. -/
theorem upper_mem {pol : σ.rel → Bool} (hK : Upward pol K) (hg : Guard K lo up) :
    upper base lo up K pol ∈ family base lo up K := by
  refine ⟨⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩, fun i hi h => ?_⟩
  · simp only [upper]
    split
    · exact guard_iff_le_interior.1 hg r es h
    · exact le_closure h
  · simp only [upper] at h
    split at h
    · exact interior_le h
    · exact hg r es h
  · simp only [upper] at h ⊢
    by_cases hp : pol i.prem.1 = true
    · simp only [hp, ite_true] at h
      simp only [hK i hi hp, ite_true]
      exact interior_closed i hi h
    · simp only [hp, Bool.false_eq_true, ite_false] at h
      have hc := closure_closed i hi h
      split
      · exact closure_le_interior hg hc
      · exact hc

/-- **The lower member is admissible** when no implication leads from `pol = false` to
`pol = true`, under the guard. -/
theorem lower_mem {pol : σ.rel → Bool} (hK : Upward (fun r => !pol r) K) (hg : Guard K lo up) :
    lower base lo up K pol ∈ family base lo up K :=
  upper_mem hK hg

/-! ## Decision -/

/-- **Possibility is decided at the upper member.** -/
theorem exists_iff {pol : σ.rel → Bool} (hK : Upward pol K) (hg : Guard K lo up) {φ : Formula σ}
    (ho : φ.Oriented pol) (ρ : Assign E) :
    (∃ J ∈ family base lo up K, sat J ρ φ) ↔ sat (upper base lo up K pol) ρ φ :=
  Cascade.Bracket.exists_iff
    (Cascade.Bracket.tops_of_mem (upper_mem hK hg) fun _ hJ => le_upper hJ pol) (oriented_mono ho ρ)

/-- **Necessity is decided at the lower member.** -/
theorem forall_iff {pol : σ.rel → Bool} (hK : Upward (fun r => !pol r) K) (hg : Guard K lo up)
    {φ : Formula σ} (ho : φ.Oriented pol) (ρ : Assign E) :
    (∀ J ∈ family base lo up K, sat J ρ φ) ↔ sat (lower base lo up K pol) ρ φ :=
  Cascade.Bracket.forall_iff
    (Cascade.Bracket.bottoms_of_mem (lower_mem hK hg) fun _ hJ => lower_le hJ pol) (oriented_mono ho ρ)

open Classical in
/-- **Exact verdict under implication constraints.**  Under the guard, a polar question whose
answer conditions are oriented by `py`, `pn`, `pi`, none of which an implication leads downward, is
decided by three evaluations at the upper members of the three orientations. -/
theorem verdict_eq (q : Question σ) (hg : Guard K lo up) {py pn pi : σ.rel → Bool}
    (hy : q.yesCond.Oriented py) (hn : q.noCond.Oriented pn) (hi : q.inapCond.Oriented pi)
    (hKy : Upward py K) (hKn : Upward pn K) (hKi : Upward pi K) :
    q.verdict (family base lo up K) = Cascade.Verdict.ofPoss
      ⟨decide (sat (upper base lo up K py) Assign.empty q.yesCond),
       decide (sat (upper base lo up K pn) Assign.empty q.noCond),
       decide (sat (upper base lo up K pi) Assign.empty q.inapCond)⟩ := by
  apply Question.verdict_eq_ofPoss
  have hf := q.mem_field_iff_cond (family base lo up K)
  intro a; cases a
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.1, exists_iff hKy hg hy]
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.2.1, exists_iff hKn hg hn]
  · simp only [Cascade.Poss.has, decide_eq_true_eq]; rw [hf.2.2, exists_iff hKi hg hi]

open Classical in
/-- **The two-sided class.**  If the three answer conditions are polarity-consistent and every
implication links symbols of one polarity in each condition (as read off the condition), the guard
and three evaluations decide the question; the lower members then exist as well. -/
theorem verdict_eq_of_homogeneous [DecidableEq σ.rel] (q : Question σ) (hg : Guard K lo up)
    (hy : q.yesCond.PolarityConsistent) (hn : q.noCond.PolarityConsistent)
    (hi : q.inapCond.PolarityConsistent) (hKy : Homogeneous q.yesCond.polOf K)
    (hKn : Homogeneous q.noCond.polOf K) (hKi : Homogeneous q.inapCond.polOf K) :
    q.verdict (family base lo up K) = Cascade.Verdict.ofPoss
      ⟨decide (sat (upper base lo up K q.yesCond.polOf) Assign.empty q.yesCond),
       decide (sat (upper base lo up K q.noCond.polOf) Assign.empty q.noCond),
       decide (sat (upper base lo up K q.inapCond.polOf) Assign.empty q.inapCond)⟩ :=
  verdict_eq q hg (Formula.oriented_polOf hy) (Formula.oriented_polOf hn) (Formula.oriented_polOf hi)
    (homogeneous_iff.1 hKy).1 (homogeneous_iff.1 hKn).1 (homogeneous_iff.1 hKi).1

/-- **When the guard fails there is no admissible situation.** -/
theorem verdict_of_not_guard (q : Question σ) (hg : ¬ Guard K lo up) :
    q.verdict (family base lo up K) = .noAdmissible :=
  (q.verdict_noAdmissible_iff _).2 (family_eq_empty hg)

/-! ## The sublattice -/

/-- The meet along `pol`: intersection for the symbols with `pol = true`, union for the others. -/
def polInf (pol : σ.rel → Bool) (I J : Interp σ E) : Interp σ E :=
  { I with holds := fun r es => if pol r then I.holds r es ∧ J.holds r es else I.holds r es ∨ J.holds r es }

/-- The join along `pol`: the meet along the opposite orientation. -/
def polSup (pol : σ.rel → Bool) (I J : Interp σ E) : Interp σ E := polInf (fun r => !pol r) I J

theorem polInf_le_left (pol : σ.rel → Bool) (I J : Interp σ E) : PolLE pol (polInf pol I J) I where
  dom := rfl
  const := rfl
  up r hr es h := by simp only [polInf, hr, ite_true] at h; exact h.1
  down r hr es h := by simp only [polInf, hr]; simp [h]

theorem polInf_le_right (pol : σ.rel → Bool) {I J : Interp σ E} (hd : I.dom = J.dom)
    (hc : I.const = J.const) : PolLE pol (polInf pol I J) J where
  dom := hd
  const := hc
  up r hr es h := by simp only [polInf, hr, ite_true] at h; exact h.2
  down r hr es h := by simp only [polInf, hr]; simp [h]

theorem le_polInf (pol : σ.rel → Bool) {M I J : Interp σ E} (hI : PolLE pol M I) (hJ : PolLE pol M J) :
    PolLE pol M (polInf pol I J) where
  dom := hI.dom
  const := hI.const
  up r hr es h := by simp only [polInf, hr, ite_true]; exact ⟨hI.up r hr es h, hJ.up r hr es h⟩
  down r hr es h := by
    simp only [polInf, hr] at h
    simp only [Bool.false_eq_true, ite_false] at h
    exact h.elim (hI.down r hr es) (hJ.down r hr es)

/-- **Meets stay in the family** when no implication leads from `pol = false` to `pol = true`. -/
theorem polInf_mem {pol : σ.rel → Bool} (hK : Upward (fun r => !pol r) K) {I J : Interp σ E}
    (hI : I ∈ family base lo up K) (hJ : J ∈ family base lo up K) :
    polInf pol I J ∈ family base lo up K := by
  obtain ⟨⟨hId, hIc, hIlo, hIup⟩, hIK⟩ := hI
  obtain ⟨⟨-, -, hJlo, hJup⟩, hJK⟩ := hJ
  refine ⟨⟨hId, hIc, fun r es h => ?_, fun r es h => ?_⟩, fun i hi h => ?_⟩
  · simp only [polInf]; split
    · exact ⟨hIlo r es h, hJlo r es h⟩
    · exact Or.inl (hIlo r es h)
  · simp only [polInf] at h; split at h
    · exact hIup r es h.1
    · exact h.elim (hIup r es) (hJup r es)
  · simp only [polInf] at h ⊢
    by_cases hp : pol i.prem.1 = true
    · simp only [hp, ite_true] at h
      have h1 := hIK i hi h.1
      have h2 := hJK i hi h.2
      split
      · exact ⟨h1, h2⟩
      · exact Or.inl h1
    · simp only [hp, Bool.false_eq_true, ite_false] at h
      have hc : pol i.concl.1 = false := by
        have := hK i hi (by simpa using hp); simpa using this
      simp only [hc, Bool.false_eq_true, ite_false]
      exact h.elim (fun h => Or.inl (hIK i hi h)) (fun h => Or.inr (hJK i hi h))

/-- **Joins stay in the family** when no implication leads from `pol = true` to `pol = false`. -/
theorem polSup_mem {pol : σ.rel → Bool} (hK : Upward pol K) {I J : Interp σ E}
    (hI : I ∈ family base lo up K) (hJ : J ∈ family base lo up K) :
    polSup pol I J ∈ family base lo up K :=
  polInf_mem (pol := fun r => !pol r) (by simpa using hK) hI hJ

/-! ## What a polarity-consistent question sees of a correlation -/

/-- When the implications force no tuple beyond the known ones and exclude no possible tuple, the
two constructed members are the extremes of the unconstrained interval. -/
theorem upper_eq_extreme (hc : ∀ r es, closure K lo r es → lo r es)
    (hi : ∀ r es, up r es → interior K up r es) (pol : σ.rel → Bool) :
    upper base lo up K pol = extreme base lo up pol := by
  simp only [upper, extreme]
  congr 1
  funext r es
  apply propext
  split
  · exact ⟨interior_le, hi r es⟩
  · exact ⟨hc r es, le_closure⟩

/-- **A correlation that forces and excludes nothing is invisible to the class.**  If the closure
of the known tuples is the known tuples and the interior of the possible tuples is the possible
tuples, every question of the class has the verdict it has over the unconstrained interval. -/
theorem verdict_eq_interval (hlu : ∀ r es, lo r es → up r es) (hc : ∀ r es, closure K lo r es → lo r es)
    (hi : ∀ r es, up r es → interior K up r es) (q : Question σ) {py pn pi : σ.rel → Bool}
    (hy : q.yesCond.Oriented py) (hn : q.noCond.Oriented pn) (hin : q.inapCond.Oriented pi)
    (hKy : Upward py K) (hKn : Upward pn K) (hKi : Upward pi K) :
    q.verdict (family base lo up K) = q.verdict (interval base lo up) := by
  have hg : Guard K lo up := fun r es h => hlu r es (hc r es h)
  rw [verdict_eq q hg hy hn hin hKy hKn hKi, interval_verdict hlu q hy hn hin,
    upper_eq_extreme hc hi, upper_eq_extreme hc hi, upper_eq_extreme hc hi]

end Implication

end Cascade.Language
