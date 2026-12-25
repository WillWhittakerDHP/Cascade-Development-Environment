import Cascade.Reference.Consequences
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Insert

/-!
# What settles whether two descriptions share a bearer

Two descriptions choose from one list `T` of bearers, with any atom supplier.  Under a law `L` on the set of bearers
referred to, sharing is possible exactly when `L` admits a singleton from `T`, and not sharing exactly when it admits
a pair of different members of `T` (`coref_under_law`).  That both refer to members of a whole `X` is the law "within
the members of `X`" (`member_law_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerSetLaw

/-- Descriptions `0` and `1`, each with the candidates `T`, under constraints `cs`. -/
def two (T : List ℕ) (cs : List Fml) : InputA := ⟨2, [T.map some, T.map some], [], [], cs, []⟩

/-- The bearers referred to. -/
def bearers (W : World) : Set ℕ := {b | ∃ d, W.ref d = some b}

variable {A : Atoms} {T : List ℕ} {cs : List Fml} {W : World}

theorem two_ref (h : AdmissibleA A (two T cs) W) :
    ∃ b ∈ T, ∃ c ∈ T, W.ref 0 = some b ∧ W.ref 1 = some c ∧ bearers W = {b, c} := by
  have h0 := h.dom 0
  have h1 := h.dom 1
  simp only [two, InputA.candOf, List.getD_eq_getElem?_getD] at h0 h1
  simp at h0 h1
  obtain ⟨b, hb, h0⟩ := h0
  obtain ⟨c, hc, h1⟩ := h1
  refine ⟨b, hb, c, hc, h0.symm, h1.symm, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd⟩
    rcases d with _ | _ | d
    · exact .inl (Option.some_injective _ (hd.symm.trans h0.symm))
    · exact .inr (Option.some_injective _ (hd.symm.trans h1.symm))
    · have := h.dom (d + 2)
      simp [two, InputA.candOf, hd] at this
  · rintro (rfl | rfl)
    exacts [⟨0, h0.symm⟩, ⟨1, h1.symm⟩]

theorem exists_two {b c : ℕ} (hb : b ∈ T) (hc : c ∈ T) :
    ∃ W, AdmissibleA A (two T []) W ∧ W.ref 0 = some b ∧ W.ref 1 = some c ∧ bearers W = {b, c} := by
  let W : World := ⟨fun d => if d = 0 then some b else if d = 1 then some c else none, fun _ => true, fun _ _ => false⟩
  have h : AdmissibleA A (two T []) W := ⟨fun d => by
    rcases d with _ | _ | d <;> simp [W, two, InputA.candOf, hb, hc], fun _ _ _ _ => rfl, by simp [two], by simp [two]⟩
  obtain ⟨b', -, c', -, h0, h1, h2⟩ := two_ref h
  obtain rfl : b = b' := by simpa [W] using h0
  obtain rfl : c = c' := by simpa [W] using h1
  exact ⟨W, h, h0, h1, h2⟩

theorem coref_under_law (A : Atoms) (T : List ℕ) (L : Set ℕ → Prop) :
    ((∃ W, AdmissibleA A (two T []) W ∧ L (bearers W) ∧ corefA W 0 1) ↔ ∃ b ∈ T, L {b}) ∧
      ((∃ W, AdmissibleA A (two T []) W ∧ L (bearers W) ∧ ¬ corefA W 0 1) ↔ ∃ b ∈ T, ∃ c ∈ T, b ≠ c ∧ L {b, c}) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨W, hW, hL, x, hx0, hx1⟩
    obtain ⟨b, hb, c, -, h0, h1, h⟩ := two_ref hW
    obtain rfl : b = x := by simpa [h0] using hx0
    obtain rfl : c = b := by simpa [h1] using hx1
    exact ⟨c, hb, by simpa [h] using hL⟩
  · rintro ⟨b, hb, hL⟩
    obtain ⟨W, hW, h0, h1, h⟩ := exists_two (A := A) hb hb
    exact ⟨W, hW, by simpa [h] using hL, b, h0, h1⟩
  · rintro ⟨W, hW, hL, hn⟩
    obtain ⟨b, hb, c, hc, h0, h1, h⟩ := two_ref hW
    exact ⟨b, hb, c, hc, by rintro rfl; exact hn ⟨b, h0, h1⟩, h ▸ hL⟩
  · rintro ⟨b, hb, c, hc, hbc, hL⟩
    obtain ⟨W, hW, h0, h1, h⟩ := exists_two (A := A) hb hc
    exact ⟨W, hW, h ▸ hL, by rintro ⟨x, hx, hx'⟩; simp_all⟩

theorem member_law_iff (X : ℕ) :
    AdmissibleA A (two T [.member X (.d 0), .member X (.d 1)]) W ↔
      AdmissibleA A (two T []) W ∧ bearers W ⊆ {b | A.member X b} := by
  constructor
  · intro h
    obtain ⟨b, -, c, -, h0, h1, hb⟩ := two_ref h
    have m0 := h.cons (.member X (.d 0)) (by simp [two])
    have m1 := h.cons (.member X (.d 1)) (by simp [two])
    simp only [fsemA, Tm.eval, h0, h1, Option.some.injEq, exists_eq_left'] at m0 m1
    exact ⟨⟨h.dom, h.exist, by simp [two], h.rep⟩, hb ▸ Set.insert_subset m0 (Set.singleton_subset_iff.2 m1)⟩
  · rintro ⟨h, hX⟩
    obtain ⟨b, -, c, -, h0, h1, -⟩ := two_ref h
    refine ⟨h.dom, h.exist, fun φ hφ => ?_, h.rep⟩
    simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;> rw [fsemA]
    exacts [⟨b, h0, hX ⟨0, h0⟩⟩, ⟨c, h1, hX ⟨1, h1⟩⟩]

end Cascade.Reference.Identity.BearerSetLaw
