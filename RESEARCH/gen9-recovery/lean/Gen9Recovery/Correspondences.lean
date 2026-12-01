import Organization.Correspondence
import Cascade.Family
import Cascade.Abstraction

/-!
# Gen 9 recovery, evaluator E — four small checks over Version N's definitions

Stated over N's `Organization.Grain.coarsen` (existential transport = Gen 9 `Orders.img`),
`Organization.Correspondence.allT` (universal transport), `Organization.Grain.Homog`
(= Gen 9 `PairAgree`), `Organization.Grain.comp`, and `Cascade.Family.restrict`.

1. `orders_eq_iff`, `exists_source_reading_iff`, `uniform_not_necessary`  (Gen 9 B1-R30, E-15/E-16):
   the single-family criterion for a commuting source reading, and that the uniform criterion is
   not necessary at a fixed family.
2. `readable_iff_homog`, `readable_of_readable_comp`, `readable_comp_fails_without_mid_cover`,
   `readable_comp_of_readings`  (Gen 9 B1-R32, E-18): readability along a composite correspondence.
3. `reach_projects`, `coarse_exclusion_gives_fine_exclusion`  (Gen 9 B2-R39, E-37 (b)/(c)).
4. `restrict_all_or_none`  (Gen 9 B1-R24 / X-02, E-10).
-/

namespace Gen9Recovery.E

open Organization.Grain Organization.Correspondence

section Orders
variable {A B : Type}

/-- Gen 9 "order A": qualify the source family by `q`, then transport along `R`. -/
def orderA (R : A → B → Prop) (F q : A → Prop) : B → Prop := coarsen R (fun a => F a ∧ q a)

/-- Gen 9 "order B": transport the family along `R`, then qualify by `q'`. -/
def orderB (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) : B → Prop :=
  fun b => coarsen R F b ∧ q' b

theorem orderA_iff (R : A → B → Prop) (F q : A → Prop) (b : B) :
    orderA R F q b ↔ ∃ a, R a b ∧ (F a ∧ q a) := Iff.rfl

theorem orderB_iff (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) (b : B) :
    orderB R F q' b ↔ (∃ a, R a b ∧ F a) ∧ q' b := Iff.rfl

theorem allT_iff (R : A → B → Prop) (Q : B → Prop) (a : A) :
    allT R Q a ↔ ∀ b, R a b → Q b := Iff.rfl

/-- Gen 9 `Orders.orders_eq_iff`, over N's `coarsen`: the two orders agree iff the pair is
forward sound and survivor covered on the family. -/
theorem orders_eq_iff (R : A → B → Prop) (F q : A → Prop) (q' : B → Prop) :
    orderA R F q = orderB R F q' ↔
      (∀ a b, F a → R a b → q a → q' b) ∧
      (∀ b, (∃ a, R a b ∧ F a) → q' b → ∃ a, R a b ∧ (F a ∧ q a)) := by
  constructor
  · intro h
    refine ⟨fun a b hF hR hq => ?_, fun b hb hq' => ?_⟩
    · have h1 : orderA R F q b := (orderA_iff R F q b).2 ⟨a, hR, hF, hq⟩
      rw [h] at h1
      exact ((orderB_iff R F q' b).1 h1).2
    · have h1 : orderB R F q' b := (orderB_iff R F q' b).2 ⟨hb, hq'⟩
      rw [← h] at h1
      exact (orderA_iff R F q b).1 h1
  · rintro ⟨h1, h2⟩
    funext b
    apply propext
    rw [orderA_iff, orderB_iff]
    constructor
    · rintro ⟨a, hR, hF, hq⟩
      exact ⟨⟨a, hR, hF⟩, h1 a b hF hR hq⟩
    · rintro ⟨hb, hq'⟩
      exact h2 b hb hq'

/-- **Single-family criterion for a commuting source reading** (Gen 9 B1-R30 sub-question; the
reviewer probe `Stage2Probe.exists_dReading_fixed_iff` whose Lean was not preserved).  For one
family `F`, relation `R` and target record `q'`, some source record `q` makes the two orders agree
iff every surviving target account has a source in the family *all* of whose `R`-partners satisfy
`q'` — i.e. iff order B is contained in the existential transport of `F ∩ allT R q'`. -/
theorem exists_source_reading_iff (R : A → B → Prop) (F : A → Prop) (q' : B → Prop) :
    (∃ q, orderA R F q = orderB R F q') ↔
      ∀ b, (∃ a, R a b ∧ F a) → q' b → ∃ a, R a b ∧ (F a ∧ allT R q' a) := by
  constructor
  · rintro ⟨q, h⟩ b hb hq'
    obtain ⟨h1, h2⟩ := (orders_eq_iff R F q q').1 h
    obtain ⟨a, hR, hF, hq⟩ := h2 b hb hq'
    exact ⟨a, hR, hF, (allT_iff R q' a).2 (fun b' hR' => h1 a b' hF hR' hq)⟩
  · intro h
    exact ⟨allT R q', (orders_eq_iff R F (allT R q') q').2
      ⟨fun a b _ hR hq => (allT_iff R q' a).1 hq b hR, h⟩⟩

/-- The canonical reading: when any commuting source reading exists, `allT R q'` is one. -/
theorem allT_is_reading_of_exists (R : A → B → Prop) (F : A → Prop) (q' : B → Prop)
    (h : ∃ q, orderA R F q = orderB R F q') : orderA R F (allT R q') = orderB R F q' :=
  (orders_eq_iff R F (allT R q') q').2
    ⟨fun a b _ hR hq => (allT_iff R q' a).1 hq b hR, (exists_source_reading_iff R F q').1 h⟩

/-- Control: source `false` is related to both targets, source `true` to target `true` only. -/
def Rex : Bool → Bool → Prop := fun s t => s = false ∨ t = true
def Fex : Bool → Prop := fun s => s = true
def qex : Bool → Prop := fun t => t = true

/-- **The uniform criterion is not necessary at a fixed family** (Gen 9 reviewer probe
`constancy_not_necessary`): a commuting source reading exists on the family `{true}` although
`q'` is not constant on the `R`-partners of the excluded source `false`. -/
theorem uniform_not_necessary :
    (∃ q, orderA Rex Fex q = orderB Rex Fex qex) ∧
      ¬ (∀ s t t', Rex s t → Rex s t' → (qex t ↔ qex t')) := by
  refine ⟨(exists_source_reading_iff Rex Fex qex).2 ?_, ?_⟩
  · rintro b - hq
    have hq' : b = true := hq
    refine ⟨true, Or.inr hq', rfl, (allT_iff Rex qex true).2 ?_⟩
    intro b' hb'
    have hb'' : true = false ∨ b' = true := hb'
    rcases hb'' with h | h
    · exact absurd h (by decide)
    · exact h
  · intro h
    have h1 : (true = true) ↔ (false = true) := h false true false (Or.inl rfl) (Or.inl rfl)
    exact absurd (h1.1 rfl) (by decide)

end Orders

section Composition
variable {A B D : Type}

/-- Gen 9 readability of a source question along a relation (the criterion of
`Orders.exists_eReading_iff`): constant on cofibres. -/
def Readable (R : A → B → Prop) (q : A → Prop) : Prop :=
  ∀ a a' b, R a b → R a' b → (q a ↔ q a')

/-- Readability is exactly existence of a target reading homogeneous along the relation
(N's `Organization.Grain.Homog`, Gen 9's `PairAgree`). -/
theorem readable_iff_homog (R : A → B → Prop) (q : A → Prop) :
    Readable R q ↔ ∃ q' : B → Prop, Homog R q q' := by
  constructor
  · intro h
    refine ⟨fun b => ∃ a, R a b ∧ q a, fun a b hR => ⟨fun hq => ⟨a, hR, hq⟩, ?_⟩⟩
    rintro ⟨a', hR', hq'⟩
    exact (h a a' b hR hR').2 hq'
  · rintro ⟨q', hq'⟩ a a' b hR hR'
    exact (hq' a b hR).trans (hq' a' b hR').symm

/-- **Readable along a composite ⇒ readable along the first leg, when the second leg covers the
image of the first.**  (Gen 9 B1-R32: the reviewer's unchecked remark that this inference fails
under partiality; here is the premise that repairs it.) -/
theorem readable_of_readable_comp (R₁ : A → D → Prop) (R₂ : D → B → Prop) (q : A → Prop)
    (hmid : ∀ a d, R₁ a d → ∃ b, R₂ d b)
    (h : Readable (Organization.Grain.comp R₁ R₂) q) : Readable R₁ q := by
  intro a a' d h1 h1'
  obtain ⟨b, h2⟩ := hmid a d h1
  exact h a a' b ⟨d, h1, h2⟩ ⟨d, h1', h2⟩

/-- **Without that coverage the inference fails**: an empty second leg makes everything readable
along the composite. -/
theorem readable_comp_fails_without_mid_cover :
    ∃ (R₁ : Bool → Unit → Prop) (R₂ : Unit → Unit → Prop) (q : Bool → Prop),
      Readable (Organization.Grain.comp R₁ R₂) q ∧ ¬ Readable R₁ q := by
  refine ⟨fun _ _ => True, fun _ _ => False, fun a => a = true, ?_, ?_⟩
  · rintro a a' b ⟨d, -, h2⟩ -
    exact h2.elim
  · intro h
    have h1 : (true = true) ↔ (false = true) := h true false () trivial trivial
    exact absurd (h1.1 rfl) (by decide)

/-- Sufficient condition for readability along a composite: successive homogeneous readings
compose (N's `Organization.Grain.homog_comp`). -/
theorem readable_comp_of_readings {R₁ : A → D → Prop} {R₂ : D → B → Prop} {q : A → Prop}
    {q₁ : D → Prop} {q₂ : B → Prop} (h₁ : Homog R₁ q q₁) (h₂ : Homog R₂ q₁ q₂) :
    Readable (Organization.Grain.comp R₁ R₂) q :=
  (readable_iff_homog _ _).2 ⟨q₂, homog_comp h₁ h₂⟩

/-- Readability along the first leg does not give readability along the composite: the second leg
can merge two middles the question separates. -/
theorem readable_first_not_comp :
    ∃ (R₁ : Bool → Bool → Prop) (R₂ : Bool → Unit → Prop) (q : Bool → Prop),
      Readable R₁ q ∧ ¬ Readable (Organization.Grain.comp R₁ R₂) q := by
  refine ⟨fun a d => a = d, fun _ _ => True, fun a => a = true, ?_, ?_⟩
  · intro a a' b h h'
    have e : a = a' := Eq.trans h (Eq.symm h')
    rw [e]
  · intro h
    have h1 : (true = true) ↔ (false = true) :=
      h true false () ⟨true, rfl, trivial⟩ ⟨false, rfl, trivial⟩
    exact absurd (h1.1 rfl) (by decide)

end Composition

section NegativeTransfer

/-- Reflexive reach projects along a vertex map under Gen 9's `StepSound`
(`s x y → f x = f y ∨ s' (f x) (f y)`). -/
theorem reach_projects {N M : Type} (f : N → M) {s : N → N → Prop} {s' : M → M → Prop}
    (hs : ∀ x y, s x y → f x = f y ∨ s' (f x) (f y)) {x y : N}
    (h : Relation.ReflTransGen s x y) : Relation.ReflTransGen s' (f x) (f y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hs _ _ hstep with he | hst
    · exact he ▸ ih
    · exact ih.tail hst

/-- **Coarse exclusion of reach gives fine exclusion** (Gen 9 B2-R39 (c), left open): if every
fine account of `F` has a related coarse account in `G`, steps are sound along every related pair,
and no coarse account of `G` has a (reflexive) route between the images, then no fine account of
`F` has a route.  No separate treatment of merged endpoints is needed: if `f x = f y` the coarse
hypothesis already fails in every coarse account. -/
theorem coarse_exclusion_gives_fine_exclusion {W V N M : Type} (f : N → M)
    (F : W → Prop) (G : V → Prop) (Rel : W → V → Prop)
    (s : W → N → N → Prop) (s' : V → M → M → Prop)
    (hcov : ∀ w, F w → ∃ v, G v ∧ Rel w v)
    (hsound : ∀ w v, F w → G v → Rel w v → ∀ x y, s w x y → f x = f y ∨ s' v (f x) (f y))
    (x y : N) (hex : ∀ v, G v → ¬ Relation.ReflTransGen (s' v) (f x) (f y)) :
    ∀ w, F w → ¬ Relation.ReflTransGen (s w) x y := by
  intro w hw hreach
  obtain ⟨v, hv, hr⟩ := hcov w hw
  exact hex v hv (reach_projects f (hsound w v hw hv hr) hreach)

end NegativeTransfer

section AllOrNone

/-- **Factoring all-or-none** (Gen 9 B1-R24 / X-02, conjectured, never proved in general form): a
condition that factors through an observation constant on the family restricts the family to
itself or to nothing.  Stated for N's `Cascade.Family.restrict`. -/
theorem restrict_all_or_none {M β : Type} (Γ : Set M) (obs : M → β) (p : β → Prop)
    (hconst : ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m') :
    Cascade.Family.restrict Γ (fun m => p (obs m)) = Γ ∨
      Cascade.Family.restrict Γ (fun m => p (obs m)) = ∅ := by
  by_cases h : ∃ m, m ∈ Γ ∧ p (obs m)
  · left
    obtain ⟨m₀, hm₀, hp⟩ := h
    apply Set.eq_of_subset_of_subset
    · exact fun _ hm => hm.1
    · intro m hm
      have hp' : p (obs m) := by rw [hconst m hm m₀ hm₀]; exact hp
      exact ⟨hm, hp'⟩
  · right
    apply Set.eq_empty_of_forall_notMem
    intro m hm
    exact h ⟨m, hm.1, hm.2⟩

end AllOrNone

end Gen9Recovery.E

#print axioms Gen9Recovery.E.exists_source_reading_iff
#print axioms Gen9Recovery.E.uniform_not_necessary
#print axioms Gen9Recovery.E.readable_of_readable_comp
#print axioms Gen9Recovery.E.readable_comp_fails_without_mid_cover
#print axioms Gen9Recovery.E.coarse_exclusion_gives_fine_exclusion
#print axioms Gen9Recovery.E.restrict_all_or_none
