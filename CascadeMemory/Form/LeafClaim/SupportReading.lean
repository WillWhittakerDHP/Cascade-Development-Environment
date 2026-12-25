import CascadeMemory.Form.LeafClaim.AttachmentSupport
import CascadeMemory.Form.LeafClaim.PortionFormulas

/-!
# What the existential support reading settles

The reading "some leaf of `x` has `a`", over all features and scopes, does not determine co-occurrence on one leaf,
laws on each leaf, counts or connections (`support_not_determines`).  In a presentation with a completion, a named part
without a feature settles that the whole lacks it exactly when every holder below the whole lies below that part
(`named_part_settles_iff`).  Of the laws on single portions, an implication lets one permitted portion stand for any
finite list as to which features occur (`implication_one_profile`), and an exclusion of two separately possible features
does not (`exclusion_not_one_profile`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.SupportReading
open _root_.Form _root_.Form.Pres AttachmentSupport PortionFormulas PortionFormulas.OneHolder

/-- `R` is a function of the support reading on the completions of `P`. -/
def Determined (P : Pres) (R : Comp → (Fin 2 → Nat → Prop) → Prop) : Prop :=
  ∃ Q : (Fin 2 → Nat → Prop) → Prop, ∀ G w, P.Completes G → (R G w ↔ Q (Support P G w))

private theorem not_determined {R : Comp → (Fin 2 → Nat → Prop) → Prop} {G G' : Comp} {w w' : Fin 2 → Nat → Prop}
    (hG : OneHolder.P.Completes G) (hG' : OneHolder.P.Completes G')
    (o : ∀ l ∈ G.leaves, G.owner l = some 2) (o' : ∀ l ∈ G'.leaves, G'.owner l = some 2)
    (h : ∀ a, (∃ l ∈ G.leaves, w a l) ↔ ∃ l ∈ G'.leaves, w' a l) (hR : R G w) (hR' : ¬ R G' w') :
    ¬ Determined OneHolder.P R := by
  rintro ⟨Q, hQ⟩
  have key : ∀ (G : Comp) (w : Fin 2 → Nat → Prop), (∀ l ∈ G.leaves, G.owner l = some 2) →
      Support OneHolder.P G w = fun a x => x = 2 ∧ ∃ l ∈ G.leaves, w a l := by
    intro G w o; funext a x
    refine propext ⟨?_, ?_⟩
    · rintro ⟨l, hl, ⟨k, hk, hx⟩, hw⟩
      obtain rfl := Option.some.inj ((o l hl).symm.trans hk)
      exact ⟨by simpa [oneHolder_ups] using hx, l, hl, hw⟩
    · rintro ⟨rfl, l, hl, hw⟩; exact ⟨l, hl, ⟨2, o l hl, self_mem_ups _ _⟩, hw⟩
  refine hR' ((hQ G' w' hG').2 ?_)
  rw [key G' w' o', ← show _ = (fun a x => x = 2 ∧ ∃ l ∈ G'.leaves, w' a l) from
    funext fun a => funext fun x => propext (and_congr_right fun _ => h a), ← key G w o]
  exact (hQ G w hG).1 hR

theorem support_not_determines :
    ¬ Determined OneHolder.P (fun G w => ∃ l ∈ G.leaves, OneHolder.P.den G 2 l ∧ w 0 l ∧ w 1 l) ∧
    ¬ Determined OneHolder.P (fun G w => ∀ l ∈ G.leaves, OneHolder.P.den G 2 l → w 0 l → w 1 l) ∧
    ¬ Determined OneHolder.P (fun G w => ∃ l ∈ G.leaves, ∃ m ∈ G.leaves, l ≠ m ∧
      OneHolder.P.den G 2 l ∧ OneHolder.P.den G 2 m ∧ w 0 l ∧ w 0 m) ∧
    ¬ Determined OneHolder.P (fun G _ => OneHolder.P.Ans G [2] [2] 1) := by
  have two : ∀ l ∈ (dupC Gr 100 101).leaves, (dupC Gr 100 101).owner l = some 2 := by decide
  have one : ∀ l ∈ Gr.leaves, Gr.owner l = some 2 := by decide
  have den2 : ∀ l ∈ (dupC Gr 100 101).leaves, OneHolder.P.den (dupC Gr 100 101) 2 l := fun l hl =>
    ⟨2, two l hl, self_mem_ups _ _⟩
  have m0 : 100 ∈ (dupC Gr 100 101).leaves := by decide
  have m1 : 101 ∈ (dupC Gr 100 101).leaves := by decide
  -- both features on leaf 100, against one on each of 100 and 101
  have same : ∀ a : Fin 2, (∃ l ∈ (dupC Gr 100 101).leaves, l = 100) ↔
      ∃ l ∈ (dupC Gr 100 101).leaves, l = 100 + a.val := by decide
  have loop : OneHolder.P.Completes { Gr with E := [(100, 100)] } := (OneHolder.P.completesB_iff _).1 (by decide)
  refine ⟨not_determined Gr2_completes Gr2_completes two two same ⟨100, m0, den2 _ m0, rfl, rfl⟩ ?_,
    not_determined Gr2_completes Gr2_completes two two same (fun _ _ _ h => h) ?_,
    not_determined (w := fun _ _ => True) (w' := fun _ _ => True) Gr2_completes Gr_completes two one (by decide)
      ⟨100, m0, 101, m1, by decide, den2 _ m0, den2 _ m1, trivial, trivial⟩ ?_,
    not_determined (w := fun _ _ => True) (w' := fun _ _ => True) loop Gr_completes one one (fun _ => Iff.rfl)
      ((OneHolder.P.ansB_iff loop _ _ _).1 (by decide)) ?_⟩
  · rintro ⟨l, _, _, rfl, h⟩; exact absurd h (by decide)
  · exact fun h => absurd (h 100 m0 (den2 _ m0) rfl) (by decide)
  · rintro ⟨l, hl, m, hm, hne, _⟩
    exact hne ((List.mem_singleton.1 hl).trans (List.mem_singleton.1 hm).symm)
  · exact fun h => absurd ((OneHolder.P.ansB_iff Gr_completes _ _ _).2 h) (by decide)

theorem named_part_settles_iff {F : Type*} {P : Pres} (hP : ∃ G, P.Completes G) (a : F) (x c : Nat) :
    (∃ G w, P.Completes G ∧ ¬ Support P G w a c ∧ ¬ Support P G w a x) ∧
    ((∀ G w, P.Completes G → ¬ Support P G w a c → ¬ Support P G w a x) ↔
      ∀ h ∈ P.holders, x ∈ P.ups h → c ∈ P.ups h) := by
  constructor
  · obtain ⟨G, hG⟩ := hP
    exact ⟨G, fun _ _ => False, hG, by simp [Support], by simp [Support]⟩
  constructor
  · intro H h hh hx
    by_contra hc
    obtain ⟨G, w, hG, h1, h2⟩ := (unrestricted_flag_family P (fun S => S a x ∧ ¬ S a c)).2
      ⟨hP, fun _ k => k = h, ⟨h, hh, hx, rfl⟩, by rintro ⟨k, _, hk, rfl⟩; exact hc hk⟩
    exact H G w hG h2 h1
  · rintro H G w hG hc ⟨l, hl, ⟨o, ho, hx⟩, hw⟩
    exact hc ⟨l, hl, ⟨o, ho, H o (P.mem_holders.2 (hG.own l hl o ho).1) hx⟩, hw⟩

theorem implication_one_profile {F : Type*} (a b : F) (ps : List (Set F)) (h : ∀ p ∈ ps, a ∈ p → b ∈ p) :
    ∃ q : Set F, (a ∈ q → b ∈ q) ∧ ∀ c, c ∈ q ↔ c ∈ combined ps :=
  (one_profile_iff {p | a ∈ p → b ∈ p}).2
    ⟨False.elim, fun _ hp _ hq => Or.imp hp hq⟩ ps h

theorem exclusion_not_one_profile {F : Type*} {a b : F} {K : Set (Set F)} (ha : {a} ∈ K) (hb : {b} ∈ K)
    (h : ∀ p ∈ K, ¬ (a ∈ p ∧ b ∈ p)) :
    ¬ ∀ ps : List (Set F), (∀ p ∈ ps, p ∈ K) → ∃ q ∈ K, ∀ c, c ∈ q ↔ c ∈ combined ps :=
  fun H => h _ (((one_profile_iff K).1 H).2 _ ha _ hb) ⟨.inl rfl, .inr rfl⟩

end Cascade.Form.LeafClaim.SupportReading
