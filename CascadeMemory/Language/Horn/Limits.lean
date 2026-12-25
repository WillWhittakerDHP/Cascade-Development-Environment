import Cascade.Language.Horn
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.IntervalCases

/-!
# Limits of Horn constraints

No set of clauses Horn along `pol` defines a family in which one of two rising tuples holds in every member and neither
holds in all (`Clause.not_horn_definable`).

Possibility of a positive formula under two-premise rules with one impossible conclusion expresses
3-colourability of a graph (`Rule.exists_iff_colorable`).
-/

set_option autoImplicit false

namespace Cascade.Language

theorem Clause.not_horn_definable {σ : Signature} {E : Type} {pol : σ.rel → Bool} {F : Set (Interp σ E)}
    {a b : σ.rel × List E} (ha : pol a.1 = true) (hb : pol b.1 = true)
    (hor : ∀ J ∈ F, J.holds a.1 a.2 ∨ J.holds b.1 b.2)
    (hna : ∃ J ∈ F, ¬ J.holds a.1 a.2) (hnb : ∃ J ∈ F, ¬ J.holds b.1 b.2) :
    ¬ ∃ base lo up, ∃ Cs : Set (Clause σ E), (∀ c ∈ Cs, c.Horn pol) ∧ Clause.family base lo up Cs = F := by
  rintro ⟨base, lo, up, Cs, hH, rfl⟩
  obtain ⟨J, hJ, hJa⟩ := hna
  obtain ⟨J', hJ', hJb⟩ := hnb
  exact (hor _ (meet_mem hH ⟨J, hJ⟩)).elim (fun h => hJa ((meet_le hJ).up _ ha _ h))
    fun h => hJb ((meet_le hJ').up _ hb _ h)

namespace Rule
open Boundary

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- For each edge `u v` and colour `c`, the rule `R(3u + c) ∧ R(3v + c) → R(3n)`; `R(3v + c)` says that vertex
`v` has colour `c`. -/
def edgeRules : Set (Rule sig ℕ) :=
  {ρ | ∃ u v, G.Adj u v ∧ ∃ c < 3, ρ = ⟨[(true, [3 * u.1 + c]), (true, [3 * v.1 + c])], (true, [3 * n])⟩}

/-- Every vertex below `n` has a colour. -/
def coloured : ℕ → Formula sig
  | 0 => .tt
  | v + 1 => .and (coloured v) (.or (R (3 * v)) (.or (R (3 * v + 1)) (R (3 * v + 2))))

theorem coloured_oriented (n : ℕ) : (coloured n).Oriented fun _ => true := by
  induction n with
  | zero => simp [coloured, Formula.Oriented, Formula.occ]
  | succ n ih => exact ih.and ((oriented_atom rfl _).or ((oriented_atom rfl _).or (oriented_atom rfl _)))

theorem sat_coloured {J : Interp sig ℕ} (hc : J.const = base.const) (n : ℕ) :
    sat J Assign.empty (coloured n) ↔ ∀ v < n, ∃ c < 3, J.holds true [3 * v + c] := by
  induction n with
  | zero => simp [coloured, sat]
  | succ n ih =>
    have h3 : (∃ c < 3, J.holds true [3 * n + c]) ↔
        J.holds true [3 * n] ∨ J.holds true [3 * n + 1] ∨ J.holds true [3 * n + 2] := by
      constructor
      · rintro ⟨c, hc, h⟩; interval_cases c <;> simp_all
      · rintro (h | h | h)
        exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
    rw [Nat.forall_lt_succ_right, ← ih, h3, ← sat_atom hc, ← sat_atom hc, ← sat_atom hc]
    exact Iff.rfl

theorem exists_iff_colorable :
    (∃ J ∈ family base none₀ (fun r es => r = true ∧ ∃ m < 3 * n, es = [m]) (edgeRules G),
      sat J Assign.empty (coloured n)) ↔ G.Colorable 3 := by
  constructor
  · rintro ⟨J, ⟨⟨-, hc, -, hup⟩, hR⟩, hs⟩
    rw [sat_coloured hc] at hs
    choose col hlt hcol using fun v : Fin n => hs v v.2
    refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨col v, hlt v⟩) fun {u v} huv he => ?_⟩
    have he : col u = col v := congrArg Fin.val he
    obtain ⟨-, m, hm, h⟩ := hup _ _ (hR _ ⟨u, v, huv, col u, hlt u, rfl⟩ (by simp [hcol u, he ▸ hcol v]))
    simp only [List.cons.injEq, and_true] at h; omega
  · rintro ⟨C⟩
    let X : sig.rel → List ℕ → Prop := fun r es => r = true ∧ ∃ v : Fin n, es = [3 * v.1 + (C v).1]
    refine ⟨Boundary.mk X,
      ⟨⟨rfl, rfl, fun _ _ h => h.elim, ?_⟩, ?_⟩, (sat_coloured (J := Boundary.mk X) rfl n).2 fun v hv => ?_⟩
    · rintro r es ⟨hr, v, rfl⟩; exact ⟨hr, _, by omega, rfl⟩
    · rintro _ ⟨u, v, huv, c, hc, rfl⟩ h
      obtain ⟨-, u', hu⟩ := h _ (List.mem_cons_self ..)
      obtain ⟨-, v', hv⟩ := h (true, [3 * v.1 + c]) (by simp)
      simp only [List.cons.injEq, and_true] at hu hv
      obtain rfl : u = u' := Fin.ext (by omega)
      obtain rfl : v = v' := Fin.ext (by omega)
      exact (C.valid huv (Fin.ext (by omega))).elim
    · exact ⟨C ⟨v, hv⟩, (C ⟨v, hv⟩).2, rfl, ⟨v, hv⟩, rfl⟩

end Rule

end Cascade.Language
