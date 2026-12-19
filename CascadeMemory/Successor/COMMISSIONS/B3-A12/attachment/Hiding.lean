import Cascade.Assembly

/-!
# B3-A12 · Hiding and reindexing — Beck–Chevalley in N-r2's assembly theorem

Nothing here is adopted.  Imports locked N-r2 (`Cascade.Assembly`).

Will asked whether we "see things with Beck–Chevalley conditions".  We do, and the condition is
already proved — under another name — in Book II.

Possibilities are sets.  Along a map `f`, a set can be **reindexed** (preimage `f ⁻¹'`, "ask about
the coarser description in the finer one") or **hidden** (image `f ''`, "forget the finer detail";
existential quantification).  For a commuting square

```
        g
   A ───────▶ Y
   │          │
 f │          │ k
   ▼          ▼
   X ───────▶ I
        h
```

the *Beck–Chevalley condition* asks that hiding then reindexing agree with reindexing then hiding:
`f '' (g ⁻¹' O) = h ⁻¹' (k '' O)` for every `O`.  For the powerset (possibility) semantics this holds
exactly when the square is a **weak pullback**: every pair `(x, y)` with `h x = k y` is realised by
some `a` (`bc_iff_weakPullback`).  This is the classical characterisation; we prove it here for the
form we need.

**The Book II connection.**  N-r2's `PreSurgery` is exactly such a square, restricted to an
admitted family `Γ`: inside readout `ins`, outside readout `out`, interface values `ι, κ`.  The
Beck–Chevalley condition relative to `Γ` is equivalent to N-r2's **amalgamation** (`bc_iff_amalg`)
and hence to its field locality for every inside and outside evidence (`bc_iff_fieldEq`, through
N-r2's own `fieldEq_iff_amalg`).  With a one-point interface the condition is plain
rectangularity (`bc_point_iff_rect`).

**What this means for state.**  Hiding a constituent's condition is how a coarser organisation of a
bearer receives its state from a finer one.  Beck–Chevalley says that conditioning on evidence about
the visible side and then hiding agrees with hiding and then conditioning — the hidden side carries
no information beyond the interface.  Its *failure* is therefore not a defect: it is precisely the
channel by which a visible condition informs an unseen one (`trap_bc_fails`, the P-trap: a smell
and a hidden water seal correlated by a law).  Passive, unobservable state is inferable exactly where
Beck–Chevalley fails.
-/

set_option autoImplicit false

namespace B3A12.Hiding

open Cascade.Assembly Cascade.Answer Cascade.Family

/-! ## The classical characterisation for a commuting square of maps -/

section Square
variable {A X Y I : Type} (f : A → X) (g : A → Y) (h : X → I) (k : Y → I)

/-- Hiding along `f` after reindexing along `g` equals reindexing along `h` after hiding along `k`. -/
def BeckChevalley : Prop := ∀ O : Set Y, f '' (g ⁻¹' O) = h ⁻¹' (k '' O)

/-- One inclusion holds for every commuting square. -/
theorem image_preimage_sub (comm : ∀ a, h (f a) = k (g a)) (O : Set Y) :
    f '' (g ⁻¹' O) ⊆ h ⁻¹' (k '' O) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨g a, ha, (comm a).symm⟩

/-- **Beck–Chevalley for possibility sets holds exactly for weak pullbacks**: the square commutes
and every matching pair `(x, y)` with `h x = k y` is realised by some element of the apex.  The
commutation is part of the condition, not a hypothesis: the Beck–Chevalley equation at the
singletons `{g a}` already forces it, while realisation of matching pairs alone does not. -/
theorem bc_iff_weakPullback :
    BeckChevalley f g h k ↔
      (∀ a, h (f a) = k (g a)) ∧ ∀ x y, h x = k y → ∃ a, f a = x ∧ g a = y := by
  constructor
  · intro hbc
    refine ⟨fun a => ?_, fun x y hxy => ?_⟩
    · have ha : f a ∈ f '' (g ⁻¹' {g a}) := ⟨a, rfl, rfl⟩
      rw [hbc {g a}] at ha
      obtain ⟨_, rfl, hy⟩ := ha
      exact hy.symm
    · have hx : x ∈ h ⁻¹' (k '' {y}) := ⟨y, rfl, hxy.symm⟩
      rw [← hbc {y}] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨a, rfl, ha⟩
  · rintro ⟨comm, hwp⟩ O
    apply Set.Subset.antisymm (image_preimage_sub f g h k comm O)
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨a, rfl, rfl⟩ := hwp x y hxy.symm
    exact ⟨a, hy, rfl⟩

end Square

/-! ## Relative to an admitted family: N-r2's interface squares -/

section Relative
variable {M X Y I : Type} {Γ : Set M}

/-- **Relative Beck–Chevalley is N-r2's amalgamation.**  Beck–Chevalley relative to the admitted
family `Γ` is the equation on the left: inside parts of admitted situations satisfying outside
evidence `O` are exactly the admitted inside parts whose interface value is the interface value of
some admitted outside part satisfying `O`.  It is not a second condition beside `Amalg`: it is a
characterization of it. -/
theorem bc_iff_amalg (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' (Γ ∩ S.out ⁻¹' O) =
      (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ Amalg S := by
  rw [amalg_iff]
  constructor
  · intro hbc m hm m' hm' he
    have hx : S.ins m ∈ (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ {S.out m'})) :=
      ⟨⟨m, hm, rfl⟩, S.out m', ⟨⟨m', hm', rfl⟩, rfl⟩, he.symm⟩
    rw [← hbc] at hx
    obtain ⟨m'', ⟨hm'', ho⟩, hi⟩ := hx
    exact ⟨m'', hm'', hi, ho⟩
  · intro ham O
    ext x
    constructor
    · rintro ⟨m, ⟨hm, ho⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨⟨m, hm, rfl⟩, ho⟩, (S.compat m hm).symm⟩
    · rintro ⟨⟨m, hm, rfl⟩, _, ⟨⟨m', hm', rfl⟩, ho⟩, he⟩
      obtain ⟨m'', hm'', hi, ho'⟩ := ham m hm m' hm' he.symm
      exact ⟨m'', ⟨hm'', show S.out m'' ∈ O from ho' ▸ ho⟩, hi⟩

/-- **Relative Beck–Chevalley is Book II's field locality for every inside and outside evidence.**
The equivalence passes through N-r2's own `fieldEq_iff_amalg`; nothing in Book II is reproved. -/
theorem bc_iff_fieldEq (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' (Γ ∩ S.out ⁻¹' O) =
      (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ ∀ i o, FieldEq S i o :=
  (bc_iff_amalg S).trans (fieldEq_iff_amalg S).symm

/-- The square of a pair family over a one-point interface. -/
def pointSquare (Γ : Set (X × Y)) : PreSurgery Γ X Y Unit where
  ins := Prod.fst
  out := Prod.snd
  ι := fun _ => ()
  κ := fun _ => ()
  compat := fun _ _ => rfl

/-- **With nothing shared at the interface, Beck–Chevalley is rectangularity** — hiding one part
commutes with conditioning on the other exactly when the parts are independent. -/
theorem bc_point_iff_rect (Γ : Set (X × Y)) : Amalg (pointSquare Γ) ↔ Rect Γ := by
  rw [amalg_iff]
  constructor
  · intro h p hp p' hp'
    obtain ⟨q, hq, h1, h2⟩ := h p hp p' hp' rfl
    have : q = (p.1, p'.2) := Prod.ext h1 h2
    exact this ▸ hq
  · intro h p hp p' hp' _
    exact ⟨(p.1, p'.2), h p hp p' hp', rfl, rfl⟩

end Relative

/-! ## The P-trap: Beck–Chevalley fails exactly where hidden state is inferable

Inside: the trap's seal (`true` = full of water), never observed directly.  Outside: sewer gas at
the fixture (`true` = smell).  The supplied law: smell exactly when the seal is lost.  The admitted
family is the graph of that law. -/

namespace Trap

/-- Admitted (seal, smell) pairs under the supplied law. -/
def law : Set (Bool × Bool) := {p | p.2 = !p.1}

/-- Hiding the seal and then conditioning on "no smell" leaves both seal values among the
admitted inside parts' interface-compatible candidates; conditioning first leaves only `full`.
So Beck–Chevalley fails — and that failure is the inference "no smell ⇒ seal intact". -/
theorem trap_bc_fails : ¬ Amalg (pointSquare law) := by
  rw [bc_point_iff_rect]
  intro h
  have := h (true, false) rfl (false, true) rfl
  simp [law] at this

/-- The inference itself: under the law, every admitted case without a smell has a full seal. -/
theorem no_smell_full : Prod.fst '' (law ∩ Prod.snd ⁻¹' {false}) = {true} := by
  ext b; cases b <;> simp [law]

/-- Hiding first loses it: the admitted seals compatible with *some* admitted no-smell outside
reading, through a one-point interface, are both values. -/
theorem hide_first_loses :
    (Prod.fst '' law) ∩ (fun _ => ()) ⁻¹' ((fun _ => ()) '' (Prod.snd '' law ∩ {false})) =
      Set.univ := by
  ext b; cases b <;> simp [law]

end Trap

end B3A12.Hiding
