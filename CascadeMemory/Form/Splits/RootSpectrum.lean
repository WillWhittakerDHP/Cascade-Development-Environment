import CascadeMemory.Form.Splits.RivalRoots
import CascadeMemory.Form.Splits.Closure.OneGate

/-!
# The gates and cuts that admitted verdicts leave open

A criterion `C` is known on an admitted family `Γ` only.  Its root spectrum is the set of pairs of a two-block cut and
a gate, AND or OR, that some total criterion agreeing with `C` on `Γ` has at its root (`mem_spectrum_iff`).  The total
criteria with one such root that agree with `C` on `Γ` are those with that root between the configurations all of them
pass and the configurations some of them pass (`completions_eq`).  The two regions without the root do not determine
the completions: two configurations can get equal verdicts in every completion though neither verdict is forced
(`Examples.equal_not_forced`).  The conjunction of all bits, known everywhere, has an AND root at every two-block cut
and no OR root (`spectrum_forall_true`).

At most the pair `s` survives iff every total criterion that agrees with `C` on `Γ` has no root but `s`
(`spectrum_subset_singleton_iff`).  A new case is certain to remove a root iff two surviving roots force opposite
verdicts on it (`decisive_singleton_iff`).

The pump example has an admitted verdict-changing flip in each bit (`Examples.Pump.flips`).  Its two configurations that
are not admitted pass in every AND completion and fail in every OR completion (`Examples.Pump.hole_forced`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {s : Setoid ι × Bool}

/-- The two-block cuts and gates (`true` for AND, `false` for OR) along which `C` splits on `Γ`.  Total criteria
with neither gate at the root do not enter. -/
def spectrum (Γ C : Set (∀ i, X i)) : Set (Setoid ι × Bool) :=
  {s | Nat.card (Quotient s.1) = 2 ∧ RelSplits (Quotient.mk s.1) Γ (if s.2 then C else Cᶜ)}

/-- The total criteria with root `s` that agree with `C` on `Γ`. -/
def completions (Γ C : Set (∀ i, X i)) (s : Setoid ι × Bool) : Set (Set (∀ i, X i)) :=
  {W | s ∈ spectrum Set.univ W ∧ W ∩ Γ = C ∩ Γ}

theorem spectrum_forall_true : spectrum Set.univ {x : ι → Bool | ∀ i, x i = true} =
    {s | Nat.card (Quotient s.1) = 2 ∧ s.2 = true} := by
  classical
  ext ⟨r, b⟩
  refine and_congr_right fun h2 => ?_
  dsimp only at h2
  cases b
  · simp only [Bool.false_eq_true, if_false, iff_false]
    rintro ⟨P, hl, h⟩
    have : Finite (Quotient r) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
    have : Nontrivial (Quotient r) := Finite.one_lt_card_iff_nontrivial.1 (by rw [h2]; decide)
    refine (h (fun _ => true) trivial).2 (fun k => ?_) fun _ => rfl
    obtain ⟨k', hk⟩ := exists_ne k
    obtain ⟨i, rfl⟩ := Quotient.exists_rep k'
    refine (hl k (Function.update (fun _ => true) i false) _ fun j hj => ?_).1 ((h _ trivial).1 (fun hx => ?_) k)
    · exact Function.update_of_ne (by rintro rfl; exact hk hj) _ _
    · simpa using hx i
  · simp only [if_true, iff_true]
    exact ⟨fun k x => ∀ i, Quotient.mk r i = k → x i = true,
      fun k x y e => forall₂_congr fun i hi => by rw [e i hi], fun x _ => ⟨fun h _ i _ => h i, fun h i => h _ i rfl⟩⟩

theorem mem_spectrum_iff : s ∈ spectrum Γ C ↔ (completions Γ C s).Nonempty := by
  constructor
  · rintro ⟨h2, P, hl, h⟩
    obtain ⟨r, _ | _⟩ := s
    · refine ⟨{x | ∀ k, P k x}ᶜ, ⟨h2, P, hl, by simp⟩, Set.ext fun x => and_congr_left fun hx => ?_⟩
      simpa using (h x hx).not.symm
    · exact ⟨{x | ∀ k, P k x}, ⟨h2, P, hl, by simp⟩, Set.ext fun x => and_congr_left fun hx => (h x hx).symm⟩
  · rintro ⟨W, ⟨h2, P, hl, h⟩, e⟩
    refine ⟨h2, P, hl, fun x hx => Iff.trans ?_ (h x trivial)⟩
    have : x ∈ C ↔ x ∈ W := by simpa [hx] using (Set.ext_iff.1 e x).symm
    split_ifs
    exacts [this, this.not]

theorem completions_eq : completions Γ C s =
    {W | s ∈ spectrum Set.univ W ∧ ⋂₀ completions Γ C s ⊆ W ∧ W ⊆ ⋃₀ completions Γ C s} := by
  refine Set.ext fun W => ⟨fun h => ⟨h.1, Set.sInter_subset_of_mem h, Set.subset_sUnion_of_mem h⟩, ?_⟩
  rintro ⟨h, h1, h2⟩
  refine ⟨h, Set.Subset.antisymm (fun x hx => ?_) fun x hx => ⟨h1 fun W' hW' => ?_, hx.2⟩⟩
  · obtain ⟨W', hW', hx'⟩ := h2 hx.1
    exact hW'.2 ▸ ⟨hx', hx.2⟩
  · exact (hW'.2.symm ▸ hx : x ∈ W' ∩ Γ).1

theorem spectrum_subset_singleton_iff :
    spectrum Γ C ⊆ {s} ↔ ∀ W, W ∩ Γ = C ∩ Γ → spectrum Set.univ W ⊆ {s} :=
  ⟨fun h W hW _ ht => h (mem_spectrum_iff.2 ⟨W, ht, hW⟩),
    fun h _ ht => let ⟨W, hW, e⟩ := mem_spectrum_iff.1 ht; h W e hW⟩

/-- Whatever the verdicts on `S`, some surviving root is lost. -/
def Decisive (Γ C S : Set (∀ i, X i)) : Prop :=
  ∀ C', C' ∩ Γ = C ∩ Γ → ¬ spectrum Γ C ⊆ spectrum (Γ ∪ S) C'

theorem decisive_singleton_iff {x : ∀ i, X i} (hx : x ∉ Γ) :
    Decisive Γ C {x} ↔ (∃ s ∈ spectrum Γ C, ∀ W ∈ completions Γ C s, x ∈ W) ∧
      ∃ s ∈ spectrum Γ C, ∀ W ∈ completions Γ C s, x ∉ W := by
  have key (C' W : Set (∀ i, X i)) (hC : C' ∩ Γ = C ∩ Γ) :
      W ∩ (Γ ∪ {x}) = C' ∩ (Γ ∪ {x}) ↔ W ∩ Γ = C ∩ Γ ∧ (x ∈ W ↔ x ∈ C') := by
    rw [← hC]
    simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
    refine ⟨fun h => ⟨fun y => ?_, by simpa using h x⟩, fun ⟨h, h'⟩ y => ?_⟩
    · have := h y
      tauto
    · by_cases e : y = x
      · simpa [e] using h'
      · simpa [e] using h y
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · have hC : (C \ {x}) ∩ Γ = C ∩ Γ := Set.ext fun y => by
        have : y ∈ Γ → y ≠ x := fun hy e => hx (e ▸ hy)
        simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]; tauto
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 (h _ hC)
      exact ⟨s, hs, fun W hW => by_contra fun hxW =>
        hs' (mem_spectrum_iff.2 ⟨W, hW.1, (key _ W hC).2 ⟨hW.2, by simp [hxW]⟩⟩)⟩
    · have hC : insert x C ∩ Γ = C ∩ Γ := Set.insert_inter_of_notMem hx
      obtain ⟨s, hs, hs'⟩ := Set.not_subset.1 (h _ hC)
      exact ⟨s, hs, fun W hW hxW => hs' (mem_spectrum_iff.2 ⟨W, hW.1, (key _ W hC).2 ⟨hW.2, by simp [hxW]⟩⟩)⟩
  · rintro ⟨⟨s, hs, h⟩, t, ht, h'⟩ C' hC hsub
    by_cases hxC : x ∈ C'
    · obtain ⟨W, hW, e⟩ := mem_spectrum_iff.1 (hsub ht)
      obtain ⟨e, e'⟩ := (key C' W hC).1 e
      exact h' W ⟨hW, e⟩ (e'.2 hxC)
    · obtain ⟨W, hW, e⟩ := mem_spectrum_iff.1 (hsub hs)
      obtain ⟨e, e'⟩ := (key C' W hC).1 e
      exact hxC (e'.1 (h W ⟨hW, e⟩))

/-!
On `{0, 1, 2}²` let `00` and `01` pass and `02` and `10` fail.  Only an AND root survives, the configurations `20` and
`21` get equal verdicts in every completion, and neither verdict is forced.
-/

theorem Examples.equal_not_forced :
    let Γ : Set (Fin 3 × Fin 3) := {x | x = (0, 0) ∨ x = (0, 1) ∨ x = (0, 2) ∨ x = (1, 0)}
    let T : Fin 3 × Fin 3 → Bool := fun x => decide (x = (0, 0) ∨ x = (0, 1))
    (¬ OrRoot Prod.fst Prod.snd Γ T) ∧
      (∀ f g, AndFits Prod.fst Prod.snd Γ T f g → (f 2 && g 0) = (f 2 && g 1)) ∧
      ∀ b, ∃ f g, AndFits Prod.fst Prod.snd Γ T f g ∧ (f 2 && g 0) = b := by
  refine ⟨fun ⟨p, q, h⟩ => ?_, fun f g h => ?_, fun b => ⟨![true, false, b], ![true, true, false], ?_, by simp⟩⟩
  · have h1 := h (0, 0) (by simp)
    have h2 := h (0, 2) (by simp)
    have h3 := h (1, 0) (by simp)
    simp_all
  · have h1 := h (0, 0) (by simp)
    have h2 := h (0, 1) (by simp)
    simp_all
  · rintro x (rfl | rfl | rfl | rfl) <;> simp

namespace Examples.Pump

open Square

theorem flips : ∀ e ∈ [((false, false, true, false), (true, false, true, false)),
      ((false, false, false, true), (false, true, false, true)),
      ((true, false, false, false), (true, false, true, false)),
      ((false, true, false, false), (false, true, false, true))],
    e.1 ∈ Γp ∧ e.2 ∈ Γp ∧ F e.1 ≠ F e.2 := by
  unfold Γp
  decide

theorem hole_forced {x : B4} (hx : x ∉ Γp) :
    (x = (true, false, false, true) ∨ x = (false, true, true, false)) ∧
      (∀ f g, AndFits row1 row2 Γp F f g → (f (row1 x) && g (row2 x)) = true) ∧
      ∀ p q, OrFits col1 col2 Γp F p q → (p (col1 x) || q (col2 x)) = false := by
  have h : x = (true, false, false, true) ∨ x = (false, true, true, false) := by
    revert x
    unfold Γp
    decide
  rw [and_forced_pass andRoot, or_forced_fail orRoot]
  refine ⟨h, ?_⟩
  unfold hull Yes No Γp
  rcases h with rfl | rfl <;> decide

end Examples.Pump

end Cascade.Form.Splits.RivalRoots
