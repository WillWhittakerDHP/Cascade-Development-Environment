import CascadeMemory.Organization.Supplier.Readings
import Cascade.Alternatives
import Cascade.Reference.VaryingEvaluator
import Inquiry.Schema
import Mathlib.Data.List.Sublists

/-!
# Verdicts over every well-formed organization

The family is every well-formed organization with at least `N` blobs, not a list of alternatives; blobs beyond
those a question names are free, and an organization with a known number of blobs obeys further laws.  A change
of organization confined to the wholes some readings name (`Readings.exists_org_change`) keeps the readings of
the other wholes, not which sets of links can be in effect.

* The verdict of a polar question over the family is the verdict over the suppliers with the laws of
  `Organizational` (`semanticAnswerOver_organizations`).  Over the organizations that satisfy the reflexive disjointness
  clause it is the verdict over those of them that put no bearer in two components of a whole
  (`semanticAnswerOver_organizations_star`).
* An observation can have an outcome while the question has an answer, in some organization of a class, exactly when
  the answer is possible over the suppliers of the class with the outcome as a further constraint
  (`exists_field_iff_of_class`).  No property of the class is used.  For the family these are the suppliers with the
  laws (`exists_field_iff`).
* When the question, its constraints and its laws read each whole through one key, both verdicts are the verdict over
  arbitrary suppliers: the organization makes no difference (`semanticAnswerOver_organizations_of_injOn`).  For any
  supplier agrees, at such keys and every bearer, with one that obeys the laws (`exists_organizational`).
* It is computed.  For one question the family has the verdict of finitely many atom tables, the sets of entries
  at the keys read and the candidate bearers that have no conflict (`tables`, `possibleAnsOver_tables`), so the
  evaluator over a declared family answers over all well-formed organizations (`runFamily_tables`).  The list is
  found by trying every set of entries, exponentially many.
-/

namespace Cascade.Organization.Supplier.UnknownOrganization
open Cascade Cascade.Reference Realization Readings

/-- The suppliers of the well-formed organizations with at least `N` blobs. -/
def organizations (N : ℕ) : Set Atoms := {A | ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ A = O.atoms}

theorem possibleAnsOver_organizations (N : ℕ) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver (organizations N) I q a ↔ PossibleAnsOver {A | Organizational A} I q a := by
  constructor
  · rintro ⟨_, ⟨O, hO, -, rfl⟩, h⟩; exact ⟨_, organizational_atoms hO, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, hO, hN, -, hag⟩ := exists_org_agree hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hO, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩

theorem semanticAnswerOver_organizations (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver (organizations N) I q = semanticAnswerOver {A | Organizational A} I q :=
  semanticAnswerOver_congr (possibleAnsOver_organizations N I q)

theorem semanticAnswerOver_organizations_star (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver
        {A | ∃ O : Org, O.wellFormed = true ∧ O.H.disjointStar = true ∧ N ≤ O.n ∧ A = O.atoms} I q =
      semanticAnswerOver {A | Organizational A ∧ ComponentsDisjoint A} I q := by
  refine semanticAnswerOver_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨O, hO, hs, -, rfl⟩, h⟩
    exact ⟨_, ⟨organizational_atoms hO, componentsDisjoint_atoms hO hs⟩, h⟩
  · rintro ⟨A, ⟨hA, hd⟩, h⟩
    obtain ⟨O, hO, hN, hs, hag⟩ := exists_org_agree hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hO, hs hd, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩

theorem exists_field_iff_of_class (𝒪 : Set Org) (I : Input) (q : Question) (m : _root_.Inquiry.Obs) (a : Ans)
    (o : ℕ) :
    (∃ O ∈ 𝒪, _root_.Inquiry.Field (Alternatives.withOrg I O) q m a o) ↔
      o < m.outs.length ∧ PossibleAnsOver {A | ∃ O ∈ 𝒪, A = O.atoms}
        { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
  have key (O : Org) (ho : o < m.outs.length) : _root_.Inquiry.Field (Alternatives.withOrg I O) q m a o ↔
      PossibleAnsA O.atoms { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
    rw [_root_.Inquiry.field_iff_cond _ _ _ _ ho]
    exact exists_congr fun W => and_congr (Organization.Atoms.admissible_iff _ W)
      (by rw [Organization.Atoms.answerOf_eq]; rfl)
  constructor
  · rintro ⟨O, hO, h⟩
    have ho : o < m.outs.length := by obtain ⟨_, _, _, h, _⟩ := h; exact h
    exact ⟨ho, _, ⟨O, hO, rfl⟩, (key O ho).1 h⟩
  · rintro ⟨ho, _, ⟨O, hO, rfl⟩, h⟩
    exact ⟨O, hO, (key O ho).2 h⟩

theorem exists_field_iff (N : ℕ) (I : Input) (q : Question) (m : _root_.Inquiry.Obs) (a : Ans) (o : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ _root_.Inquiry.Field (Alternatives.withOrg I O) q m a o) ↔
      o < m.outs.length ∧ PossibleAnsOver {A | Organizational A}
        { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
  have h := exists_field_iff_of_class {O | O.wellFormed = true ∧ N ≤ O.n} I q m a o
  simp only [Set.mem_ofPred_eq, and_assoc] at h
  exact h.trans (and_congr_right fun _ => possibleAnsOver_organizations N _ q a)

/-- Every key of `K` read of every bearer of `B`, true exactly at the entries `T`. -/
def readAll (K : List Key) (B : List ℕ) (T : List (Key × ℕ)) : List ((Key × ℕ) × Bool) :=
  (K ×ˢ B).map fun e => (e, decide (e ∈ T))

theorem fits_readAll {A : Atoms} {K : List Key} {B : List ℕ} {T : List (Key × ℕ)} :
    Fits A (readAll K B T) ↔ ∀ k ∈ K, ∀ b ∈ B, (A.holds k b ↔ (k, b) ∈ T) := by
  constructor
  · intro h k hk b hb
    simpa using h _ (List.mem_map.2 ⟨(k, b), List.mem_product.2 ⟨hk, hb⟩, rfl⟩)
  · intro h e he
    obtain ⟨⟨k, b⟩, hm, rfl⟩ := List.mem_map.1 he
    simpa using h k (List.mem_product.1 hm).1 b (List.mem_product.1 hm).2

/-- **The tables of an unknown organization**, for one question. -/
def tables (N : ℕ) (I : InputA) (q : Question) : List AtomTable :=
  (((relevantKeys I q).dedup ×ˢ I.candBearers.dedup).sublists.filter fun T =>
    ¬ Conflict (readAll (relevantKeys I q) I.candBearers T)).map fun T => ⟨N, T⟩

theorem exists_table (A : Atoms) (I : InputA) (q : Question) :
    ∃ T ∈ ((relevantKeys I q).dedup ×ˢ I.candBearers.dedup).sublists,
      Fits A (readAll (relevantKeys I q) I.candBearers T) := by
  classical
  refine ⟨_, List.mem_sublists.2 (List.filter_sublist (p := fun e => decide (A.holds e.1 e.2))), ?_⟩
  exact fits_readAll.2 fun k hk b hb => by simp [hk, hb]

theorem possibleAnsOver_tables (N : ℕ) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver (SupplierFamily.listed N (tables N I q)).denote I q a ↔
      PossibleAnsOver (organizations N) I q a := by
  have agree : ∀ {A T}, Fits A (readAll (relevantKeys I q) I.candBearers T) →
      (PossibleAnsA A I q a ↔ PossibleAnsA (⟨N, T⟩ : AtomTable).toAtoms I q a) := fun h =>
    possibleAnsA_congr (fun k hk b hb => (fits_readAll.1 h k hk b hb).trans
      (by simp [AtomTable.toAtoms])) a
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
    obtain ⟨O, hO, hN, hf⟩ := (exists_fits_iff_not_conflict _ N).2 (by simpa using (List.mem_filter.1 hS).2)
    exact ⟨_, ⟨O, hO, hN, rfl⟩, (agree hf).2 h⟩
  · rintro ⟨_, ⟨O, hO, -, rfl⟩, h⟩
    obtain ⟨T, hT, hf⟩ := exists_table O.atoms I q
    exact ⟨_, ⟨_, List.mem_map.2 ⟨T, List.mem_filter.2 ⟨hT, by
      simpa using not_conflict_of_fits (organizational_atoms hO) hf⟩, rfl⟩, rfl⟩, (agree hf).1 h⟩

theorem exists_organizational {K : List Key} (hK : ∀ k ∈ K, ∀ k' ∈ K, k.whole = k'.whole → k = k')
    (A : Atoms) : ∃ A', Organizational A' ∧ ComponentsDisjoint A' ∧
      ∀ k ∈ K, ∀ b, (A'.holds k b ↔ A.holds k b) := by
  let m : ℕ → ℕ → Prop := fun X b => .member X ∈ K ∧ A.member X b
  let i : ℕ → ℕ → ℕ → Prop := fun X c b => .inComponent X c ∈ K ∧ A.inComponent X c b
  let s : ℕ → ℕ → Prop := fun X b => (.constituent X ∈ K ∧ A.constituent X b) ∨ m X b ∨ (∃ c, i X c b) ∨
    (.reaches X 0 ∈ K ∧ A.reaches b X 0)
  let r : ℕ → ℕ → ℕ → Prop := fun b X ℓ => s X b ∨ ∃ j ≤ ℓ, .reaches X j ∈ K ∧ A.reaches b X j
  have ne : ∀ {k k' : Key}, k ∈ K → k' ∈ K → k.whole = k'.whole → k ≠ k' → False :=
    fun h h' hw hn => hn (hK _ h _ h' hw)
  have disj : ComponentsDisjoint ⟨s, m, i, r⟩ := by
    rintro X b c₁ c₂ ⟨h₁, -⟩ ⟨h₂, -⟩
    simpa using hK _ h₁ _ h₂ rfl
  refine ⟨⟨s, m, i, r⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, disj, ?_⟩
  · intro X b
    refine ⟨?_, .inl⟩
    rintro (h | ⟨j, hj, h⟩)
    · exact h
    · obtain rfl : j = 0 := by omega
      exact .inr (.inr (.inr h))
  · rintro X b ℓ (h | ⟨j, hj, h⟩)
    · exact .inl h
    · exact .inr ⟨j, by omega, h⟩
  · exact fun X b h => .inr (.inl h)
  · rintro X ⟨c, b₀, hc, -⟩ b
    refine ⟨fun h => ne hc h.1 rfl (by simp), ?_, fun h => .inr (.inr (.inl h))⟩
    rintro (h | h | h | h)
    · exact (ne hc h.1 rfl (by simp)).elim
    · exact (ne hc h.1 rfl (by simp)).elim
    · exact h
    · exact (ne hc h.1 rfl (by simp)).elim
  · exact fun X b c₁ c₂ c₃ h₁ h₂ _ => .inl (disj X b c₁ c₂ h₁ h₂)
  · intro k hk b
    cases k with
    | constituent X =>
      refine ⟨?_, fun h => .inl ⟨hk, h⟩⟩
      rintro (h | h | ⟨c, h⟩ | h)
      · exact h.2
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
    | member X => exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    | inComponent X c => exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    | reaches X ℓ =>
      refine ⟨?_, fun h => .inr ⟨ℓ, le_rfl, hk, h⟩⟩
      rintro ((h | h | ⟨c, h⟩ | h) | ⟨j, hj, h⟩)
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · have e : ℓ = 0 := by simpa using hK _ hk _ h.1 rfl
        rw [e]; exact h.2
      · have e : ℓ = j := by simpa using hK _ hk _ h.1 rfl
        rw [e]; exact h.2

theorem semanticAnswerOver_organizations_of_injOn {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ k' ∈ relevantKeys I q, k.whole = k'.whole → k = k') (N : ℕ) :
    semanticAnswerOver (organizations N) I q = semanticAnswerOver Set.univ I q ∧
      semanticAnswerOver
          {A | ∃ O : Org, O.wellFormed = true ∧ O.H.disjointStar = true ∧ N ≤ O.n ∧ A = O.atoms} I q =
        semanticAnswerOver Set.univ I q := by
  rw [semanticAnswerOver_organizations, semanticAnswerOver_organizations_star]
  have key (a : Ans) : PossibleAnsOver Set.univ I q a → ∃ A, (Organizational A ∧ ComponentsDisjoint A) ∧
      PossibleAnsA A I q a := by
    rintro ⟨A, -, hA⟩
    obtain ⟨A', h1, h2, hag⟩ := exists_organizational h A
    exact ⟨A', ⟨h1, h2⟩, (possibleAnsA_congr (fun k hk b _ => hag k hk b) a).2 hA⟩
  exact ⟨semanticAnswerOver_congr fun a => ⟨fun ⟨A, _, hA⟩ => ⟨A, trivial, hA⟩,
      fun hA => let ⟨A', h', hA'⟩ := key a hA; ⟨A', h'.1, hA'⟩⟩,
    semanticAnswerOver_congr fun a => ⟨fun ⟨A, _, hA⟩ => ⟨A, trivial, hA⟩, key a⟩⟩

/-! ## The evaluator -/

theorem whole_lt_of_fmlOK {I : InputA} {w nL : ℕ} : ∀ {dep : ℕ} {φ : Fml},
    Supplied.fmlOK I w nL dep φ = true → ∀ k ∈ φ.keys, k.whole < w := by
  intro dep φ
  induction φ generalizing dep with
  | not p ih => intro h; exact ih h
  | and p q ihp ihq | or p q ihp ihq | allQ p q ihp ihq | someQ p q ihp ihq =>
    intro h k hk
    simp only [Supplied.fmlOK, Bool.and_eq_true] at h
    simp only [Fml.keys, List.mem_append] at hk
    exact hk.elim (ihp h.1 k) (ihq h.2 k)
  | constituent | member | inComponent | reaches =>
    intro h k hk
    simp only [Supplied.fmlOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Fml.keys, List.mem_singleton] at hk
    subst hk; exact h.1
  | _ => intro _ k hk; simp [Fml.keys] at hk

theorem whole_lt {I : InputA} {q : Question} {w : ℕ} (hwf : Supplied.checkWF I w = true)
    (hq : Supplied.checkQ I w q = true) : ∀ k ∈ relevantKeys I q, k.whole < w := by
  simp only [Supplied.checkWF, Supplied.checkQ, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf hq
  intro k hk
  simp only [relevantKeys, lawKeys, List.mem_append, List.mem_flatMap] at hk
  rcases hk with ((hk | hk) | ⟨c, hc, hk⟩) | ⟨lw, hl, hk⟩
  · exact whole_lt_of_fmlOK hq.1 k hk
  · exact whole_lt_of_fmlOK hq.2 k hk
  · exact whole_lt_of_fmlOK (hwf.1.2 c hc) k hk
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have := hwf.2 i hi
    rw [List.getElem?_eq_getElem hi] at this
    exact whole_lt_of_fmlOK this k hk

theorem runFamily_tables {N : ℕ} {I : InputA} {q : Question} (hwf : Supplied.checkWF I N = true)
    (hq : Supplied.checkQ I N q = true) :
    Supplied.runFamily I (.listed N (tables N I q)) (.polar q) none 0 =
      some (.verdict (semanticAnswerOver (organizations N) I q)) := by
  rw [← semanticAnswerOver_congr (possibleAnsOver_tables N I q)]
  refine Supplied.runFamily_eq_semanticAnswerOver I _ q 0 (fun T hT => ?_) hwf hq (fun V h => by cases h)
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
  refine ⟨rfl, ?_⟩
  rintro ⟨k, b⟩ he
  have := List.mem_product.1 ((List.mem_sublists.1 (List.mem_filter.1 hS).1).subset he)
  exact whole_lt hwf hq k (List.mem_dedup.1 this.1)

end Cascade.Organization.Supplier.UnknownOrganization
