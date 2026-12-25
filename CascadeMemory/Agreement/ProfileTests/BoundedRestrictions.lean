import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Image

/-!
# How many questions must be asked together

A family of answer vectors is seen through its restrictions to sets of questions.

* A vector outside a family of `n` vectors is told from all of them by some `n` questions asked together
  (`exists_separating_questions`), so two families of at most `n` vectors with the same restrictions to every set of at
  most `n` questions are equal (`eq_of_small_restrictions`).
* Fewer questions than the smaller family has members can fail: on `K` questions, the `K` vectors with exactly
  one answer no have the same restrictions to every set of fewer than `K` questions with and without the vector whose
  answers are all yes (`fewer_questions_fail`).
* With no bound on the family, leaving out one question that has two answers hides whether any one vector is missing
  (`restrict_univ_eq`).
* Pairs of questions are enough for vectors that have a name, a question answered yes by that vector alone
  (`named_mem_of_pairs`), and for a whole family of named vectors, save one unnamed vector known to be in both
  (`eq_of_pairs`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.ProfileTests

variable {Q : Type*} {A : Q → Type*}

theorem exists_separating_questions (P : Finset (∀ q, A q)) (p : ∀ q, A q) (hp : p ∉ P) :
    ∃ M : Finset Q, M.card ≤ P.card ∧ ∀ s ∈ P, ∃ q ∈ M, s q ≠ p q := by
  classical
  have h : ∀ s : P, ∃ q, s.1 q ≠ p q := fun s => Function.ne_iff.1 fun e => hp (e ▸ s.2)
  choose f hf using h
  exact ⟨P.attach.image f, Finset.card_image_le.trans Finset.card_attach.le, fun s hs =>
    ⟨f ⟨s, hs⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hf ⟨s, hs⟩⟩⟩

theorem eq_of_small_restrictions {P P' : Finset (∀ q, A q)} {n : ℕ} (hP : P.card ≤ n) (hP' : P'.card ≤ n)
    (h : ∀ M : Finset Q, M.card ≤ n → (M : Set Q).domRestrict '' (P : Set (∀ q, A q)) =
      (M : Set Q).domRestrict '' (P' : Set (∀ q, A q))) : P = P' := by
  have one : ∀ P P' : Finset (∀ q, A q), P'.card ≤ n → (∀ M : Finset Q, M.card ≤ n →
      (M : Set Q).domRestrict '' (P : Set (∀ q, A q)) = (M : Set Q).domRestrict '' (P' : Set (∀ q, A q))) →
      P ⊆ P' := by
    intro P P' hc h p hp
    by_contra hn
    obtain ⟨M, hM, hd⟩ := exists_separating_questions P' p hn
    obtain ⟨s, hs, e⟩ := (h M (hM.trans hc)) ▸ Set.mem_image_of_mem (M : Set Q).domRestrict (Finset.mem_coe.2 hp)
    obtain ⟨q, hq, ne⟩ := hd s hs
    exact ne (congrFun e ⟨q, hq⟩)
  exact (one P P' hP' h).antisymm (one P' P hP fun M hM => (h M hM).symm)

theorem fewer_questions_fail (K : ℕ) :
    let P : Finset (Fin K → Bool) := Finset.univ.image fun j q => decide (q ≠ j)
    let P' : Finset (Fin K → Bool) := insert (fun _ => true) P
    P.card = K ∧ P'.card = K + 1 ∧
      ∀ M : Finset (Fin K), M.card < K → (M : Set (Fin K)).domRestrict '' (P : Set (Fin K → Bool)) =
        (M : Set (Fin K)).domRestrict '' (P' : Set (Fin K → Bool)) := by
  intro P P'
  let f : Fin K → Fin K → Bool := fun j q => decide (q ≠ j)
  have hf : Function.Injective f := fun i j h => by simpa [f] using congrFun h i
  have new : (fun _ => true) ∉ Finset.univ.image f := fun h => by
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h
    simpa [f] using congrFun h j
  have card : (Finset.univ.image f).card = K := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  refine ⟨card, (Finset.card_insert_of_notMem new).trans (congrArg (· + 1) card), fun M hM => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j ∉ M := by
    by_contra h
    rw [Finset.eq_univ_iff_forall.2 fun j => by_contra fun hj => h ⟨j, hj⟩, Finset.card_fin] at hM
    exact lt_irrefl _ hM
  rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq_of_mem]
  exact ⟨f j, by simp [P, f], funext fun q => decide_eq_true fun e => hj (e ▸ q.2)⟩

theorem restrict_univ_eq (p : ∀ q, A q) {M : Set Q} {q : Q} (hq : q ∉ M) [Nontrivial (A q)] :
    M.domRestrict '' (Set.univ : Set (∀ q, A q)) = M.domRestrict '' {p}ᶜ := by
  classical
  refine Set.Subset.antisymm ?_ (Set.image_mono (Set.subset_univ _))
  rintro _ ⟨s, -, rfl⟩
  obtain ⟨a, ha⟩ := exists_ne (p q)
  refine ⟨Function.update s q a, fun h => ha ?_, funext fun ⟨r, hr⟩ => ?_⟩
  · simpa using congrFun h q
  · exact Function.update_of_ne (fun h : r = q => hq (h ▸ hr)) _ _

theorem named_mem_of_pairs {P P' : Set (Q → Bool)} {p : Q → Bool} (hp : p ∈ P) {a : Q}
    (ha : ∀ s ∈ P, s a = true ↔ s = p)
    (h : ∀ b, (fun s : Q → Bool => (s a, s b)) '' P = (fun s => (s a, s b)) '' P') :
    p ∈ P' ∧ ∀ s ∈ P', s a = true ↔ s = p := by
  have uniq : ∀ s ∈ P', s a = true → s = p := by
    intro s hs hn
    funext q
    obtain ⟨t, ht, e⟩ := (h q).symm ▸ Set.mem_image_of_mem (fun s : Q → Bool => (s a, s q)) hs
    simp only [Prod.mk.injEq] at e
    rw [← e.2, (ha t ht).1 (e.1.trans hn)]
  have yes : p a = true := (ha p hp).2 rfl
  refine ⟨?_, fun s hs => ⟨uniq s hs, fun e => e ▸ yes⟩⟩
  obtain ⟨s, hs, e⟩ := h a ▸ Set.mem_image_of_mem (fun s : Q → Bool => (s a, s a)) hp
  simp only [Prod.mk.injEq] at e
  exact uniq s hs (e.1.trans yes) ▸ hs

theorem eq_of_pairs {P P' : Set (Q → Bool)} {z : Q → Bool} (hz : z ∈ P) (hz' : z ∈ P')
    (hn : ∀ p ∈ P, p ≠ z → ∃ a, ∀ s ∈ P, s a = true ↔ s = p)
    (hn' : ∀ p ∈ P', p ≠ z → ∃ a, ∀ s ∈ P', s a = true ↔ s = p)
    (h : ∀ a b : Q, (fun s : Q → Bool => (s a, s b)) '' P = (fun s => (s a, s b)) '' P') : P = P' := by
  refine Set.Subset.antisymm (fun p hp => ?_) fun p hp => ?_ <;> by_cases e : p = z
  · exact e ▸ hz'
  · obtain ⟨a, ha⟩ := hn p hp e
    exact (named_mem_of_pairs hp ha (h a)).1
  · exact e ▸ hz
  · obtain ⟨a, ha⟩ := hn' p hp e
    exact (named_mem_of_pairs hp ha fun b => (h a b).symm).1

end Cascade.Agreement.ProfileTests
