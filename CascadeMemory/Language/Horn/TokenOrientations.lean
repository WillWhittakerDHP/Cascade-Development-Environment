import CascadeMemory.Language.Horn.ComplementTokens
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Complement tokens under every orientation

`R ∨ S` with complement tokens `R̄`, `S̄` is the nogood `¬(R̄ ∧ S̄)` with the two pairs exclusive and exhaustive.
These clauses are all Horn along an orientation exactly when it gives each token and its complement opposite signs
and `R`, `S` not both the positive one (`encoding_horn_iff`).  For every orientation, necessity of the oriented
formulas has a deciding interpretation iff all the clauses are Horn along it (`necessity_decider_iff`; the decider is
then the meet, by `Clause.horn_forall_iff`), and possibility iff they are all Horn along the opposite one
(`possibility_decider_iff`).  So the orientation with all tokens positive has neither; with `R`, `S` positive and
`R̄`, `S̄` negative, possibility only; with these signs reversed, necessity only; with `R`, `S̄` positive and `S`, `R̄`
negative, both.
-/

set_option autoImplicit false

namespace Cascade.Language

theorem Clause.horn_pair_iff {σ : Signature} {E : Type} {pol : σ.rel → Bool} {l l' : Literal σ E} :
    Clause.Horn pol [l, l'] ↔ l = l' ∨ ¬ l.Rises pol ∨ ¬ l'.Rises pol := by
  simp only [Clause.Horn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  grind

namespace ComplementTokens

/-- Four propositional symbols: `(i, true)` is a token (`R` for `i = false`, `S` for `i = true`) and `(i, false)` its
complement. -/
abbrev tok : Signature := ⟨Unit, Bool × Bool, fun _ => []⟩

/-- Each token and its complement are exclusive and exhaustive, and the two complements are exclusive. -/
def encoding : Set (Clause tok Unit) :=
  {c | (∃ i, c = nogood ((i, true), []) ((i, false), []) ∨ c = either ((i, true), []) ((i, false), [])) ∨
    c = nogood ((false, false), []) ((true, false), [])}

/-- The interpretations of the four symbols satisfying the encoding. -/
def encoded : Set (Interp tok Unit) :=
  Clause.family ⟨fun _ => Set.univ, fun _ => none, fun _ _ => False⟩ (fun _ _ => False) (fun _ es => es = []) encoding

variable {pol : tok.rel → Bool}

theorem encoding_horn_iff : (∀ c ∈ encoding, c.Horn pol) ↔
    (∀ i, pol (i, false) = !pol (i, true)) ∧ ¬ (pol (false, true) = true ∧ pol (true, true) = true) := by
  simp only [encoding, Set.mem_setOf_eq, or_imp, forall_and, forall_exists_index, forall_eq,
    nogood, either, Clause.horn_pair_iff, Literal.Rises, Bool.forall_bool]
  generalize pol (false, true) = a; generalize pol (false, false) = b
  generalize pol (true, true) = c; generalize pol (true, false) = d
  revert a b c d; simp

/-- The member in which `R` and `S` have the given values. -/
def world (v : Bool → Bool) : Interp tok Unit :=
  ⟨fun _ => Set.univ, fun _ => none, fun r es => es = [] ∧ v r.1 = r.2⟩

theorem mem_encoded_iff {J : Interp tok Unit} :
    J ∈ encoded ↔ ∃ v : Bool → Bool, (v false || v true) = true ∧ J = world v := by
  classical
  simp only [encoded, Clause.family, encoding, Set.mem_setOf_eq, or_imp, forall_and, forall_exists_index, forall_eq,
    nogood_holds]
  constructor
  · rintro ⟨⟨hd, hc, -, hup⟩, ⟨h1, h2⟩, h3⟩
    have h1' i := h1 _ i rfl
    have h2' i := h2 _ i rfl
    simp only [nogood_holds, either_holds] at h1' h2'
    refine ⟨fun i => decide (J.holds (i, true) []), ?_, ?_⟩
    · have := h2' false; have := h2' true; simp; tauto
    · rcases J with ⟨d, k, h⟩
      obtain rfl : d = _ := hd
      obtain rfl : k = _ := hc
      refine congrArg (Interp.mk _ _) (funext₂ fun r es => propext ?_)
      by_cases he : es = []
      · subst he
        rcases r with ⟨i, _ | _⟩ <;> have := h1' i <;> have := h2' i <;> simp_all
        tauto
      · exact ⟨fun h => (he (hup r es h)).elim, fun h => (he h.1).elim⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨rfl, rfl, fun _ _ h => h.elim, fun _ _ h => h.1⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro _ i rfl; simp [nogood_holds, world]
    · rintro _ i rfl; simp [either_holds, world]
    · simp [world]; simpa [or_iff_not_imp_left] using hv

/-- The literal of a symbol that rises along `pol`. -/
def rising (pol : tok.rel → Bool) (r : tok.rel) : Formula tok := if pol r then .rel r [] else .not (.rel r [])

theorem rising_oriented (r : tok.rel) : (rising pol r).Oriented pol := by
  unfold rising
  split <;> constructor <;> simp_all [Formula.occ]

theorem sat_rising {v : Bool → Bool} {r : tok.rel} :
    sat (world v) Assign.empty (rising pol r) ↔ decide (v r.1 = r.2) = pol r := by
  unfold rising
  split <;> simp_all [sat, Term.evalList, world]

theorem necessity_decider_iff :
    (∃ T : Interp tok Unit, ∀ χ : Formula tok, χ.Oriented pol →
      ((∀ J ∈ encoded, sat J Assign.empty χ) ↔ sat T Assign.empty χ)) ↔ ∀ c ∈ encoding, c.Horn pol := by
  have hne : encoded.Nonempty := ⟨_, mem_encoded_iff.2 ⟨fun _ => true, rfl, rfl⟩⟩
  refine ⟨fun h => ?_, fun h => ⟨_, fun χ hχ => Clause.horn_forall_iff h hne hχ _⟩⟩
  by_contra hH
  have : ∃ r s, (∀ v : Bool → Bool, (v false || v true) = true → decide (v r.1 = r.2) = pol r ∨
        decide (v s.1 = s.2) = pol s) ∧
      (¬ ∀ v : Bool → Bool, (v false || v true) = true → decide (v r.1 = r.2) = pol r) ∧
      ¬ ∀ v : Bool → Bool, (v false || v true) = true → decide (v s.1 = s.2) = pol s := by
    rw [encoding_horn_iff] at hH
    clear h; revert pol; decide
  obtain ⟨r, s, h1, h2, h3⟩ := this
  refine no_necessity_decider (rising_oriented r) (rising_oriented s) ?_ ?_ ?_ h <;>
    simpa only [mem_encoded_iff, sat, forall_exists_index, and_imp, forall_comm (α := Interp tok Unit), forall_eq,
      sat_rising]

theorem possibility_decider_iff :
    (∃ T : Interp tok Unit, ∀ χ : Formula tok, χ.Oriented pol →
      ((∃ J ∈ encoded, sat J Assign.empty χ) ↔ sat T Assign.empty χ)) ↔ ∀ c ∈ encoding, c.Horn fun r => !pol r := by
  have hne : encoded.Nonempty := ⟨_, mem_encoded_iff.2 ⟨fun _ => true, rfl, rfl⟩⟩
  refine ⟨fun h => ?_, fun h => ⟨_, fun χ hχ => Clause.dualHorn_exists_iff h hne hχ _⟩⟩
  by_contra hH
  have : ∃ r s, (∃ v : Bool → Bool, (v false || v true) = true ∧ decide (v r.1 = r.2) = pol r) ∧
      (∃ v : Bool → Bool, (v false || v true) = true ∧ decide (v s.1 = s.2) = pol s) ∧
      ¬ ∃ v : Bool → Bool, (v false || v true) = true ∧ decide (v r.1 = r.2) = pol r ∧
        decide (v s.1 = s.2) = pol s := by
    rw [encoding_horn_iff] at hH
    clear h; revert pol; decide
  obtain ⟨r, s, ⟨v, hv, h1⟩, ⟨w, hw, h2⟩, h3⟩ := this
  refine no_possibility_decider (rising_oriented r) (rising_oriented s)
    ⟨_, mem_encoded_iff.2 ⟨v, hv, rfl⟩, sat_rising.2 h1⟩ ⟨_, mem_encoded_iff.2 ⟨w, hw, rfl⟩, sat_rising.2 h2⟩ ?_ h
  rintro ⟨J, hJ, h1, h2⟩
  obtain ⟨u, hu, rfl⟩ := mem_encoded_iff.1 hJ
  exact h3 ⟨u, hu, sat_rising.1 h1, sat_rising.1 h2⟩

end ComplementTokens

end Cascade.Language
