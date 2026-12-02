import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Cascade.PriorArt.Incomplete — certain answers over incomplete information

Source: L. Libkin, *How to Define Certain Answers*, Proc. IJCAI 2015, pp. 4282–4287.  This module
states Libkin's definitions, generically, and imports only Mathlib.  The information ordering is
written `⊑` here.

* An incomplete object `x` denotes a set `⟦x⟧` of complete objects ("possible worlds"); here a
  semantics is any map `⟦·⟧ : X → Set M` (`Semantics`).
* The answers of a query `Q` over `x` are `Q(⟦x⟧) = {Q(y) | y ∈ ⟦x⟧}`.
* The classical certain answer is `cert∩(Q, x) = ⋂ {Q(y) | y ∈ ⟦x⟧}` (§1, eq. 1; `certInter`),
  stated here for a family `Γ = ⟦x⟧` of possible worlds and a set-valued query.
* For Boolean queries Libkin takes `true = {()}` and `false = ∅` (§6); the certain answer is
  *true* exactly when the query holds in every possible world (`certInter_bool_iff`, `CertainB`).
* The information ordering is `x ⊑ y ⇔ ⟦y⟧ ⊆ ⟦x⟧` — "the more we know about an object, the fewer
  objects it can denote" (§3; `InfoLE`).  Classical certain answers are monotone along it
  (`certInter_antitone`).

Two features of the classical definition matter for comparisons: it is **vacuous on an empty
family** (`certInter_empty`, `certain_of_empty`), and for a single-valued query read as
`m ↦ {q m}` it is `univ` exactly on the empty family (`certVal_eq_univ_iff`).  Libkin's
pre-domains require every complete object to denote itself (`c ∈ ⟦c⟧`, §3) and his database
domains require nonempty semantics (§4); inconsistent databases are read through their repairs
(§1).

The terms "possible" and "certain" answers go back to S. Abiteboul, P. Kanellakis and G. Grahne,
*On the representation and querying of sets of possible worlds*, TCS 78(1) (1991) 159–187, and
representation systems to T. Imieliński and W. Lipski, *Incomplete information in relational
databases*, JACM 31(4) (1984) 761–791; they are cited bibliographically only.
-/

namespace Cascade.PriorArt.Incomplete

variable {X M α A : Type*}

/-- A semantics of incomplete objects: `⟦x⟧` is the set of complete objects `x` may denote. -/
abbrev Semantics (X M : Type*) := X → Set M

/-- The answers of `Q` over `x`: `Q(⟦x⟧)`. -/
def answers (sem : Semantics X M) (Q : M → A) (x : X) : Set A := Q '' sem x

/-- Libkin's classical certain answer `cert∩(Q, Γ) = ⋂ {Q(m) | m ∈ Γ}` for a set-valued query. -/
def certInter (Γ : Set M) (Q : M → Set α) : Set α := {a | ∀ m ∈ Γ, a ∈ Q m}

theorem certInter_eq_sInter_image (Γ : Set M) (Q : M → Set α) :
    certInter Γ Q = ⋂₀ (Q '' Γ) := by
  ext a
  simp [certInter]

/-- Vacuous on an empty family. -/
theorem certInter_empty (Q : M → Set α) : certInter (∅ : Set M) Q = Set.univ := by
  ext a; simp [certInter]

/-- More information (a smaller family) gives more certain answers. -/
theorem certInter_antitone {Γ Γ' : Set M} (Q : M → Set α) (h : Γ' ⊆ Γ) :
    certInter Γ Q ⊆ certInter Γ' Q := fun _ ha m hm => ha m (h hm)

/-- A single-valued question `q` read as the set-valued query `m ↦ {q m}`. -/
def certVal (Γ : Set M) (q : M → A) : Set A := certInter Γ (fun m => {q m})

theorem mem_certVal (Γ : Set M) (q : M → A) (b : A) : b ∈ certVal Γ q ↔ ∀ m ∈ Γ, b = q m :=
  Iff.rfl

theorem certVal_eq_univ_iff [Nontrivial A] (Γ : Set M) (q : M → A) :
    certVal Γ q = Set.univ ↔ Γ = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨b, hb⟩ := exists_ne (q m)
    have : b ∈ certVal Γ q := by rw [h]; exact Set.mem_univ b
    exact hb ((mem_certVal Γ q b).mp this m hm)
  · rintro rfl; exact certInter_empty _

/-- The Boolean certain answer is *true*: the query holds in every possible world (vacuously on
an empty family). -/
def CertainB (Γ : Set M) (p : M → Prop) : Prop := ∀ m ∈ Γ, p m

/-- With Libkin's encoding `true = {()}`, `false = ∅`, the classical certain answer of a Boolean
query is *true* exactly when the query is certain. -/
theorem certInter_bool_iff (Γ : Set M) (p : M → Prop) :
    certInter Γ (fun m => {_u : Unit | p m}) = Set.univ ↔ CertainB Γ p := by
  constructor
  · intro h m hm
    have : () ∈ certInter Γ (fun m => {_u : Unit | p m}) := by rw [h]; exact Set.mem_univ _
    exact this m hm
  · intro h; ext u; simp only [Set.mem_univ, iff_true]; exact fun m hm => h m hm

/-- Certainty is vacuous on an empty family. -/
theorem certain_of_empty (p : M → Prop) : CertainB (∅ : Set M) p :=
  fun _ h => absurd h (Set.notMem_empty _)

/-- Libkin's information ordering on families of possible worlds (written `⊑` here): `Γ ⊑ Γ'` iff
`Γ' ⊆ Γ`. -/
def InfoLE (Γ Γ' : Set M) : Prop := Γ' ⊆ Γ

/-- The ordering on objects induced by a semantics: `x ⊑ y ⇔ ⟦y⟧ ⊆ ⟦x⟧`. -/
def InfoLEObj (sem : Semantics X M) (x y : X) : Prop := InfoLE (sem x) (sem y)

/-- Along the information ordering the answers can only shrink … -/
theorem answers_antitone (sem : Semantics X M) (Q : M → A) {x y : X}
    (h : InfoLEObj sem x y) : answers sem Q y ⊆ answers sem Q x := Set.image_mono h

/-- … and the classical certain answers can only grow. -/
theorem certInter_mono_info {Γ Γ' : Set M} (Q : M → Set α) (h : InfoLE Γ Γ') :
    certInter Γ Q ⊆ certInter Γ' Q := certInter_antitone Q h

end Cascade.PriorArt.Incomplete
