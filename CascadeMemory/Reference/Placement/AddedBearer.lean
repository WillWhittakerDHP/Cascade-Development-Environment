import CascadeMemory.Organization.CellScope.ReachedDescriptions

/-!
# Adding a bearer to an organization or to a candidate list

Placing a new bearer in the organization changes no structural atom about any other bearer (`place_holds_iff`), so a
question can change its answer only in an interpretation where something refers to the new bearer
(`answer_eq_of_unreferred`), and no verdict changes while it is no candidate (`semanticAnswer_place`).  Listing it as a
candidate, with the organization kept or changed at the new bearer only, keeps every possible answer and adds those of
the interpretations where the description refers to it (`possible_addCandidate_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement

open Cascade FinHigraph _root_.Organization.Atoms Organization.CellScope.Listing

/-- The organization with the bearer `b` added at the blob `x`; it is read there only if `x` is atomic. -/
def place (O : Org) (x : Fin O.n) (b : ℕ) : Org := ⟨O.n, O.H, Function.update O.μ x (b :: O.μ x)⟩

theorem ordMeans_atom_mono {n : ℕ} {H : FinHigraph n} {μ μ' : Fin n → List ℕ} {b : ℕ} (h : ∀ y, b ∈ μ y → b ∈ μ' y) :
    ∀ {x : Fin n} {v : Value ℕ}, OrdMeans H μ x v → v = .atom b → OrdMeans H μ' x (.atom b)
  | _, _, .atom hs hd, e => by cases e; exact .atom hs (h _ hd)
  | _, _, .union h1 h2 h3 h4, e => .union h1 h2 h3 (ordMeans_atom_mono h h4 e)

variable {O : Org} {x : Fin O.n} {b : ℕ}

theorem mem_place_iff {y : Fin O.n} {c : ℕ} : c ∈ (place O x b).μ y ↔ c ∈ O.μ y ∨ y = x ∧ c = b := by
  by_cases h : y = x
  · subst h; simp [place, or_comm]
  · simp [place, h]

theorem place_holds_iff {c : ℕ} (hc : c ≠ b) (k : Key) : (place O x b).atoms.holds k c ↔ O.atoms.holds k c := by
  have h (y : Fin O.n) : c ∈ (place O x b).μ y ↔ c ∈ O.μ y := by simp [mem_place_iff, hc]
  have hC (y : Fin O.n) : ConstituentOf O.H (place O x b).μ y c ↔ ConstituentOf O.H O.μ y c := by
    unfold ConstituentOf
    exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => h z
  cases k with
  | member X => exact exists_congr fun _ =>
      ⟨fun hm => ordMeans_atom_mono (fun y => (h y).1) hm rfl, fun hm => ordMeans_atom_mono (fun y => (h y).2) hm rfl⟩
  | constituent X => exact exists_congr fun X => hC _
  | inComponent X i =>
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => hC y
  | reaches Y l => exact exists_congr fun _ => exists_congr fun y => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => h y

theorem place_constituent_iff (hx : O.H.sub x = []) (X : Fin O.n) :
    ConstituentOf O.H (place O x b).μ X b ↔ ConstituentOf O.H O.μ X b ∨ O.H.SubStar X x := by
  simp only [ConstituentOf, mem_place_iff]
  grind

theorem place_wellFormed (hO : O.wellFormed = true) (hb : ∀ y ≠ x, O.H.sub y = [] → b ∉ O.μ y) :
    (place O x b).wellFormed = true := by
  simp only [Org.wellFormed_eq_pairs, Org.atomicPairs, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_mem,
    decide_eq_false_iff_not] at hO ⊢
  refine ⟨hO.1, fun (y z : Fin O.n) => ?_⟩
  suffices ((y = z ∨ O.H.sub y ≠ []) ∨ O.H.sub z ≠ []) ∨
      ∀ c, c ∈ O.μ y ∨ y = x ∧ c = b → ¬ (c ∈ O.μ z ∨ z = x ∧ c = b) from
    this.imp_right fun h c hc hc' => h c (mem_place_iff.1 hc) (mem_place_iff.1 hc')
  have := hO.2 y z
  grind

theorem semanticAnswer_place {I : Input} (x : Fin I.org.n) (hb : b ∉ I.toA.candBearers) (q : Question) :
    semanticAnswer { I with org := place I.org x b } q = semanticAnswer I q := by
  rw [semanticAnswer_eq, semanticAnswer_eq]
  exact semanticAnswerA_congr fun k _ c hc => place_holds_iff (fun e => hb (by rw [← e]; exact hc)) k

variable {A A' : Atoms} {I : InputA} {W : World}

theorem answer_eq_of_unreferred (h : ∀ k, ∀ c ≠ b, (A.holds k c ↔ A'.holds k c)) (hW : AdmissibleA A I W)
    (hb : ∀ d, W.ref d ≠ some b) (q : Question) :
    AdmissibleA A' I W ∧ answerOfA A I q W = answerOfA A' I q W :=
  admissibleA_congr_reach (fun p _ c hc => h p.1 c fun e => hb p.2 (e ▸ hc)) hW

theorem possible_addCandidate_iff (h : ∀ k, ∀ c ≠ b, (A.holds k c ↔ A'.holds k c)) (hb : b ∉ I.candBearers) (d : ℕ)
    (q : Question) (a : Ans) : PossibleAnsA A' (I.addCandidate d (some b)) q a ↔ PossibleAnsA A I q a ∨
      ∃ W, AdmissibleA A' (I.addCandidate d (some b)) W ∧ W.ref d = some b ∧ answerOfA A' I q W = a := by
  constructor
  · rintro ⟨W, hW, ha⟩
    by_cases hd : W.ref d = some b
    · exact .inr ⟨W, hW, hd, ha⟩
    have hdom (d' : ℕ) : W.ref d' ∈ I.candOf d' := by
      have := hW.dom d'
      by_cases e : d' = d
      · subst e
        simp only [InputA.candOf, InputA.addCandidate, List.getD_eq_getElem?_getD, List.getElem?_modify] at this ⊢
        cases hx : I.cands[d']? <;> split_ifs at this ⊢ <;> simp_all
      · simpa [InputA.candOf, InputA.addCandidate, List.getElem?_modify, Ne.symm e] using this
    have hW' : AdmissibleA A' I W := ⟨hdom, hW.exist, hW.cons, hW.rep⟩
    obtain ⟨h1, h2⟩ := answer_eq_of_unreferred (fun k c hc => (h k c hc).symm) hW'
      (fun d' e => hb (hW'.ref_mem_candBearers e)) q
    exact .inl ⟨W, h1, h2.symm.trans ha⟩
  · rintro (⟨W, hW, ha⟩ | ⟨W, hW, -, ha⟩)
    · obtain ⟨h1, h2⟩ := answer_eq_of_unreferred h hW (fun d' e => hb (hW.ref_mem_candBearers e)) q
      exact ⟨W, admissibleA_addCandidate d _ h1, h2.symm.trans ha⟩
    · exact ⟨W, hW, ha⟩

end Cascade.Reference.Placement
