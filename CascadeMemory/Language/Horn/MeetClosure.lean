import Cascade.Language.Horn
import Mathlib.Data.Set.Finite.Basic

/-!
# Horn definability is closure under binary meets

A clause Horn along `pol` that holds in two interpretations holds in their meet along `pol`
(`Clause.Horn.holds_polInf`).  Inside an interval with finitely many open tuples the converse holds too: a set of
members is the family of some clauses Horn along `pol` iff it is closed under binary meets along `pol`
(`Clause.horn_definable_iff`).  Finiteness is needed: the members with finitely many true tuples are closed under
meets, and with infinitely many open tuples they are the family of no set of clauses, Horn or not
(`Boundary.finite_extents_not_family`).  Rules keep meets under the same condition, which allows a rule negative
premises: none if its conclusion is positive, at most one distinct if it is negative (`Rule.horn_toClause_iff`,
`Rule.polInf_mem_of_horn`).

For the positive orientation, along which every atom rises, "exactly one of two" and "at most one
of two" satisfy the same clauses Horn along it, although "one of the two" holds throughout the first only
(`Boundary.exactlyOne_atMostOne_horn_iff`, `Boundary.either_exactlyOne_not_atMostOne`).  Closed-world premises are
not in general expressible by clauses Horn along it: with `R(0) → R(2)` and `R(1) → R(2)`, "every tuple that holds is
derivable from the facts among `R(0)`, `R(1)` that hold" is not (`Boundary.closedWorld_not_horn`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Implication (polInf)

section

variable {σ : Signature} {E : Type} {pol : σ.rel → Bool} {base I J : Interp σ E}
  {lo up : σ.rel → List E → Prop} {Cs : Set (Clause σ E)} {Rs : Set (Rule σ E)}

namespace Clause

theorem Horn.holds_polInf {c : Clause σ E} (hc : c.Horn pol) (hI : c.Holds I.holds) (hJ : c.Holds J.holds) :
    c.Holds (polInf pol I J).holds := by
  have falls {l : Literal σ E} (hl : ¬ l.Rises pol) (h : l.Holds I.holds ∨ l.Holds J.holds) :
      l.Holds (polInf pol I J).holds := by
    rcases l with ⟨_ | _, r, es⟩ <;> cases hr : pol r <;> simp_all [Literal.Rises, Literal.Holds, polInf]
    tauto
  obtain ⟨l, hl, h⟩ := hI
  obtain ⟨l', hl', h'⟩ := hJ
  by_cases hr : l.Rises pol
  · by_cases hr' : l'.Rises pol
    · obtain rfl := hc l hl l' hl' hr hr'
      refine ⟨l, hl, ?_⟩
      rcases l with ⟨s, r, es⟩
      obtain rfl : s = pol r := hr
      cases h1 : pol r <;> simp_all [Literal.Holds, polInf]
    · exact ⟨l', hl', falls hr' (.inr h')⟩
  · exact ⟨l, hl, falls hr (.inl h)⟩

theorem polInf_mem (hH : ∀ c ∈ Cs, c.Horn pol) (hI : I ∈ family base lo up Cs) (hJ : J ∈ family base lo up Cs) :
    polInf pol I J ∈ family base lo up Cs := by
  refine ⟨⟨hI.1.1, hI.1.2.1, fun r es h => ?_, fun r es h => ?_⟩,
    fun c hc => (hH c hc).holds_polInf (hI.2 c hc) (hJ.2 c hc)⟩
  · have := hI.1.2.2.1 r es h; have := hJ.1.2.2.1 r es h
    simp only [polInf]; split <;> simp_all
  · simp only [polInf] at h; split at h
    · exact hI.1.2.2.2 r es h.1
    · exact h.elim (hI.1.2.2.2 r es) (hJ.1.2.2.2 r es)

theorem horn_definable_iff {S : Set (Interp σ E)} (hS : S ⊆ interval base lo up)
    (hfin : {a : σ.rel × List E | up a.1 a.2 ∧ ¬ lo a.1 a.2}.Finite) :
    (∃ Cs : Set (Clause σ E), (∀ c ∈ Cs, c.Horn pol) ∧ family base lo up Cs = S) ↔
      ∀ I ∈ S, ∀ J ∈ S, polInf pol I J ∈ S := by
  classical
  refine ⟨fun ⟨Cs, hH, h⟩ I hI J hJ => ?_, fun hmeet => ?_⟩
  · subst h; exact polInf_mem hH hI hJ
  refine ⟨{c | c.Horn pol ∧ ∀ J ∈ S, c.Holds J.holds}, fun c hc => hc.1, Set.Subset.antisymm ?_
    fun J hJ => ⟨hS hJ, fun c hc => hc.2 J hJ⟩⟩
  rintro v ⟨hv, hcl⟩
  -- the clause of the falling literals false at `v`, with at most one rising literal false at `v` added
  let up' (a : σ.rel × List E) : Prop := v.holds a.1 a.2 ↔ pol a.1 = true
  let N : Clause σ E := (hfin.toFinset.toList.filter fun a => decide (up' a)).map fun a => ⟨!pol a.1, a⟩
  have hN l (hl : l ∈ N) : ¬ l.Rises pol ∧ ¬ l.Holds v.holds := by
    obtain ⟨⟨r, es⟩, ha, rfl⟩ := List.mem_map.1 hl
    have := of_decide_eq_true (List.mem_filter.1 ha).2
    cases hr : pol r <;> simp_all [Literal.Rises, Literal.Holds, up']
  have above (c : Clause σ E) (hc : c.Horn pol) (hvc : ¬ c.Holds v.holds) : ∃ J ∈ S, ¬ c.Holds J.holds := by
    by_contra! h; exact hvc (hcl c ⟨hc, h⟩)
  have atoms (J : Interp σ E) (hJ : ¬ Holds J.holds N) a (ha : a ∈ hfin.toFinset) (hva : up' a) :
      J.holds a.1 a.2 ↔ pol a.1 = true := by
    by_contra h
    refine hJ ⟨⟨!pol a.1, a⟩, List.mem_map.2 ⟨a, by simp_all, rfl⟩, ?_⟩
    cases hr : pol a.1 <;> simp_all [Literal.Holds]
  have key (L : List (σ.rel × List E)) : ∃ J ∈ S, (∀ a ∈ hfin.toFinset, up' a → (J.holds a.1 a.2 ↔ pol a.1 = true)) ∧
      ∀ a ∈ L, ¬ up' a → ¬ (J.holds a.1 a.2 ↔ pol a.1 = true) := by
    induction L with
    | nil =>
      obtain ⟨J, hJ, h⟩ := above N (fun l hl _ _ hr => ((hN l hl).1 hr).elim) fun ⟨l, hl, h⟩ => (hN l hl).2 h
      exact ⟨J, hJ, atoms J h, by simp⟩
    | cons b L ih =>
      obtain ⟨J, hJ, h1, h2⟩ := ih
      by_cases hb : up' b
      · exact ⟨J, hJ, h1, by simp_all⟩
      obtain ⟨J', hJ', h⟩ := above (⟨pol b.1, b⟩ :: N)
        (fun l hl l' hl' hr hr' => by
          rcases List.mem_cons.1 hl with rfl | hl
          · rcases List.mem_cons.1 hl' with rfl | hl'
            exacts [rfl, ((hN _ hl').1 hr').elim]
          · exact ((hN _ hl).1 hr).elim)
        (by
          rintro ⟨l, hl, h⟩
          rcases List.mem_cons.1 hl with rfl | hl
          · cases hr : pol b.1 <;> simp_all [Literal.Holds, up']
          · exact (hN l hl).2 h)
      have h1' := atoms J' fun ⟨l, hl, h'⟩ => h ⟨l, List.mem_cons_of_mem _ hl, h'⟩
      have hb' : ¬ (J'.holds b.1 b.2 ↔ pol b.1 = true) := fun hb' =>
        h ⟨_, List.mem_cons_self .., by cases hr : pol b.1 <;> simp_all [Literal.Holds]⟩
      refine ⟨_, hmeet J hJ J' hJ', fun a ha hva => ?_, fun a ha hva => ?_⟩
      · have := h1 a ha hva; have := h1' a ha hva
        cases hr : pol a.1 <;> simp_all [polInf]
      · rcases List.mem_cons.1 ha with rfl | ha
        · cases hr : pol a.1 <;> simp_all [polInf]
        · have := h2 a ha hva
          cases hr : pol a.1 <;> simp_all [polInf]
  obtain ⟨J, hJ, h1, h2⟩ := key hfin.toFinset.toList
  have hJi := hS hJ
  suffices v = J from this ▸ hJ
  have hh : v.holds = J.holds := by
    funext r es
    by_cases hlo : lo r es
    · simp [hv.2.2.1 r es hlo, hJi.2.2.1 r es hlo]
    by_cases hup : up r es
    · have ha : (r, es) ∈ hfin.toFinset := by simp [hup, hlo]
      by_cases hva : up' (r, es)
      · exact propext (hva.trans (h1 _ ha hva).symm)
      · have := h2 _ (Finset.mem_toList.2 ha) hva
        simp only [up'] at hva; exact propext (by tauto)
    · exact propext ⟨fun h => (hup (hv.2.2.2 r es h)).elim, fun h => (hup (hJi.2.2.2 r es h)).elim⟩
  rcases v with ⟨_, _, _⟩; rcases J with ⟨_, _, _⟩
  obtain ⟨hd, hc, -⟩ := hv; obtain ⟨hd', hc', -⟩ := hJi
  simp_all

end Clause

namespace Rule

theorem horn_toClause_iff {ρ : Rule σ E} : ρ.toClause.Horn pol ↔
    (pol ρ.concl.1 = true → ∀ p ∈ ρ.prems, pol p.1 = true) ∧
      ∀ p ∈ ρ.prems, ∀ q ∈ ρ.prems, pol p.1 = false → pol q.1 = false → p = q := by
  constructor
  · refine fun h => ⟨fun hc p hp => ?_, fun p hp q hq hp' hq' => ?_⟩
    · by_contra hp'
      simpa using h ⟨true, ρ.concl⟩ (by simp [toClause]) ⟨false, p⟩ (by simp [toClause, hp]) hc.symm
        (by simpa [Literal.Rises] using hp')
    · simpa using h ⟨false, p⟩ (by simp [toClause, hp]) ⟨false, q⟩ (by simp [toClause, hq]) hp'.symm hq'.symm
  · rintro ⟨h1, h2⟩ l hl l' hl' hr hr'
    simp only [toClause, List.mem_cons, List.mem_map] at hl hl'
    rcases hl with rfl | ⟨p, hp, rfl⟩ <;> rcases hl' with rfl | ⟨q, hq, rfl⟩
    · rfl
    · exact absurd (h1 hr.symm q hq) (by simp [← show false = pol q.1 from hr'])
    · exact absurd (h1 hr'.symm p hp) (by simp [← show false = pol p.1 from hr])
    · rw [h2 p hp q hq hr.symm hr'.symm]

theorem family_eq_clauses : family base lo up Rs = Clause.family base lo up (toClause '' Rs) := by
  ext J
  simp only [family, Clause.family, Closed, Set.mem_setOf_eq, Set.forall_mem_image]
  refine and_congr_right fun _ => forall₂_congr fun ρ _ => ?_
  simp only [Clause.Holds, toClause, List.mem_cons, List.mem_map, exists_eq_or_imp, exists_exists_and_eq_and,
    Literal.Holds, Bool.false_eq_true, ite_true, ite_false]
  rw [or_iff_not_imp_right]; push Not; rfl

theorem polInf_mem_of_horn (hH : ∀ ρ ∈ Rs, ρ.toClause.Horn pol) (hI : I ∈ family base lo up Rs)
    (hJ : J ∈ family base lo up Rs) : polInf pol I J ∈ family base lo up Rs := by
  rw [family_eq_clauses] at *
  exact Clause.polInf_mem (Set.forall_mem_image.2 hH) hI hJ

end Rule

end

namespace Boundary

theorem finite_extents_not_family :
    let S := {J | J ∈ interval base none₀ (fun _ _ => True) ∧ {a : Bool × List ℕ | J.holds a.1 a.2}.Finite}
    (∀ I ∈ S, ∀ J ∈ S, polInf (fun _ => true) I J ∈ S) ∧
      ¬ ∃ Cs : Set (Clause sig ℕ), Clause.family base none₀ (fun _ _ => True) Cs = S := by
  refine ⟨?_, ?_⟩
  · rintro I ⟨hI, fI⟩ J -
    exact ⟨⟨hI.1, hI.2.1, fun _ _ h => h.elim, fun _ _ _ => trivial⟩, fI.subset fun a h => by
      simp only [polInf] at h; exact h.1⟩
  · rintro ⟨Cs, h⟩
    have hfull : mk (fun _ _ => True) ∈ Clause.family base none₀ (fun _ _ => True) Cs := by
      refine ⟨⟨rfl, rfl, fun _ _ h => h.elim, fun _ _ _ => trivial⟩, fun c hc => ?_⟩
      have hm : mk (fun r es => (r, es) ∈ c.map Literal.atom) ∈ Clause.family base none₀ (fun _ _ => True) Cs := by
        rw [h]
        exact ⟨⟨rfl, rfl, fun _ _ h => h.elim, fun _ _ _ => trivial⟩, List.finite_toSet (c.map Literal.atom)⟩
      obtain ⟨l, hl, hh⟩ := hm.2 c hc
      refine ⟨l, hl, ?_⟩
      rcases l with ⟨_ | _, a⟩
      · exact (hh (List.mem_map_of_mem (f := Literal.atom) hl)).elim
      · simp [Literal.Holds, mk]
    rw [h] at hfull
    exact Set.infinite_univ (hfull.2.subset fun _ _ => trivial)

theorem exactlyOne_atMostOne_horn_iff {c : Clause sig ℕ} (hc : c.Horn fun _ => true) :
    (∀ J ∈ Clause.family base none₀ upR01 exactlyOne, c.Holds J.holds) ↔
      ∀ J ∈ Clause.family base none₀ upR01 atMostOne, c.Holds J.holds := by
  refine ⟨fun h J hJ => ?_, fun h J hJ => h J ⟨hJ.1, fun c hc => hJ.2 c (.inr hc)⟩⟩
  by_cases h' : J.holds true [0] ∨ J.holds true [1]
  · refine h J ⟨hJ.1, ?_⟩
    rintro _ (rfl | hc)
    · simpa [Clause.Holds, Literal.Holds] using h'
    · exact hJ.2 _ hc
  · convert hc.holds_polInf (h _ only0_mem) (h _ only1_mem) using 1
    funext r es
    have := hJ.1.2.2.2 r es
    simp only [upR01] at this
    refine propext ⟨fun hr => ?_, fun hr => ?_⟩
    · obtain ⟨rfl, rfl | rfl⟩ := this hr <;> simp_all
    · simp only [polInf, mk, ite_true] at hr
      obtain ⟨⟨-, rfl⟩, -, h⟩ := hr; simp at h

theorem either_exactlyOne_not_atMostOne :
    (∀ J ∈ Clause.family base none₀ upR01 exactlyOne, J.holds true [0] ∨ J.holds true [1]) ∧
      ¬ ∀ J ∈ Clause.family base none₀ upR01 atMostOne, J.holds true [0] ∨ J.holds true [1] :=
  ⟨fun _ hJ => (exactlyOne_cases hJ).1,
    fun h => (h _ (mem_atMostOne_family (X := none₀) (fun _ _ h => h.elim) fun h => h.1)).elim id id⟩

/-- `R(0) → R(2)` and `R(1) → R(2)`. -/
def eitherRules : Set (Rule sig ℕ) := {⟨[(true, [0])], (true, [2])⟩, ⟨[(true, [1])], (true, [2])⟩}

/-- The interpretations in which exactly the tuples derivable from the facts `R(0)`, `R(1)` that hold are true. -/
def closedWorld : Set (Interp sig ℕ) :=
  {J | J.dom = base.dom ∧ J.const = base.const ∧
    J.holds = Rule.closure eitherRules fun r es => upR01 r es ∧ J.holds r es}

theorem closedWorld_not_horn : ¬ ∃ base lo up, ∃ Cs : Set (Clause sig ℕ),
    (∀ c ∈ Cs, c.Horn fun _ => true) ∧ Clause.family base lo up Cs = closedWorld := by
  rintro ⟨b, lo, up, Cs, hH, h⟩
  have mem (i : ℕ) (hi : i = 0 ∨ i = 1) : mk (fun r es => r = true ∧ (es = [i] ∨ es = [2])) ∈ closedWorld := by
    refine ⟨rfl, rfl, funext₂ fun r es => propext ⟨?_, fun h => h _ ?_ fun r es h => h.2⟩⟩
    · rintro ⟨rfl, rfl | rfl⟩ X hX hlo
      · exact hlo _ _ ⟨⟨rfl, by simpa using hi⟩, rfl, .inl rfl⟩
      · have := hlo true [i] ⟨⟨rfl, by simpa using hi⟩, rfl, .inl rfl⟩
        rcases hi with rfl | rfl
        · exact hX _ (.inl rfl) (by simpa using this)
        · exact hX _ (.inr rfl) (by simpa using this)
    · rintro _ (rfl | rfl) - <;> exact ⟨rfl, .inr rfl⟩
  have hm := Clause.polInf_mem hH (h ▸ mem 0 (.inl rfl)) (h ▸ mem 1 (.inr rfl))
  rw [h] at hm
  have h2 := (iff_of_eq (congrFun₂ hm.2.2 true [2])).1 (by simp [polInf, mk])
  refine h2 (fun _ _ => False) ?_ ?_
  · rintro _ (rfl | rfl) h <;> simp at h
  · rintro r es ⟨⟨rfl, rfl | rfl⟩, h⟩ <;> simp [polInf, mk] at h

theorem either_horn_falling :
    let either : Clause sig ℕ := [⟨true, (true, [0])⟩, ⟨true, (true, [1])⟩]
    either.Horn (fun _ => false) ∧ Clause.Horn (fun _ => false) (⟨false, (true, [2])⟩ :: either) ∧
      ¬ either.Horn fun _ => true := by
  simp [Clause.Horn, Literal.Rises]

end Boundary

end Cascade.Language
