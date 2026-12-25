import CascadeMemory.Form.LeafClaim.FlagTranslation

/-!
# Isolated portions the shared-portion grammar does not see

A new portion without connections, each pair of whose features already occurs together on a portion with the same
owner, changes no formula of `SF` (`sf_dup`).  So no formula of `SF` says that no portion of `2` has three given
features.  Invariance under adding an isolated portion whose features one present portion already has does not give
definability: that law has the invariance (`noTriple_dominated`) and is not definable (`noTriple_not_definable`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres PortionFormulas PortionFormulas.OneHolder

theorem sf_dup {P : Pres} {G : Comp} {w w' : LVal} {l l' : ℕ} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves)
    (hl : l ∈ G.leaves) (hl' : l' ∉ G.leaves) (old : ∀ a, ∀ b ∈ G.leaves, w' a b = w a b)
    (pairs : ∀ a b, w' a l' = true → w' b l' = true →
      ∃ c ∈ G.leaves, G.owner c = G.owner l ∧ w a c = true ∧ w b c = true) (χ : SF) :
    χ.holds P (dupC G l l') w' ↔ χ.holds P G w := by
  have ne : ∀ b ∈ G.leaves, b ≠ l' := fun b hb e => hl' (e ▸ hb)
  have den : ∀ x, ∀ b ∈ G.leaves, (P.den (dupC G l l') x b ↔ P.den G x b) := fun x b hb => dup_den_old (ne b hb)
  have co : ∀ a b x, (∃ c ∈ (dupC G l l').leaves, P.den (dupC G l l') x c ∧ w' a c = true ∧ w' b c = true) ↔
      ∃ c ∈ G.leaves, P.den G x c ∧ w a c = true ∧ w b c = true := by
    intro a b x
    constructor
    · rintro ⟨c, hc, hd, h1, h2⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · obtain ⟨c, hc, ho, h⟩ := pairs a b h1 h2
        obtain ⟨o, ho', hx⟩ := dup_den_new.1 hd
        exact ⟨c, hc, ⟨o, ho.trans ho', hx⟩, h⟩
      · exact ⟨c, hc, (den x c hc).1 hd, old a c hc ▸ h1, old b c hc ▸ h2⟩
    · rintro ⟨c, hc, hd, h1, h2⟩
      exact ⟨c, List.mem_cons_of_mem _ hc, (den x c hc).2 hd, (old a c hc).trans h1, (old b c hc).trans h2⟩
  induction χ with
  | tt | ff => exact Iff.rfl
  | route S T k =>
    refine P.ans_congr (G := dupC G l l') (H := G) rfl (fun e he => ?_) S T k
    simp [dupC, Cascade.Form.Pres.addLeaves, ne _ (hE e he).1, ne _ (hE e he).2]
  | ex x =>
    constructor
    · rintro ⟨c, hc, hd⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨l, hl, dup_den_new.1 hd⟩
      · exact ⟨c, hc, (den x c hc).1 hd⟩
    · rintro ⟨c, hc, hd⟩; exact ⟨c, List.mem_cons_of_mem _ hc, (den x c hc).2 hd⟩
  | some a x => simpa only [and_self, SF.holds, SomeSup] using co a a x
  | same as s r =>
    refine exists_congr fun f => and_congr_right fun hf => ?_
    obtain ⟨h1, h2⟩ := hE f hf
    exact and_congr (den s _ h1) (and_congr (den r _ h2) (forall₂_congr fun a _ => by rw [old a _ h2]))
  | co a b x => exact co a b x
  | not p ih => exact not_congr ih
  | and p q ih ih' => exact and_congr ih ih'
  | or p q ih ih' => exact or_congr ih ih'

/-- No portion of `2` has all of the features `0`, `1`, `2`. -/
def NoTriple (G : Comp) (w : LVal) : Prop :=
  ¬ ∃ l ∈ G.leaves, OneHolder.P.den G 2 l ∧ ∀ a < 3, w a l = true

theorem noTriple_dominated {G : Comp} {w w' : LVal} {l l' : ℕ} (hl : l ∈ G.leaves) (hl' : l' ∉ G.leaves)
    (old : ∀ a, ∀ b ∈ G.leaves, w' a b = w a b) (dom : ∀ a, w' a l' = true → w a l = true) :
    NoTriple (dupC G l l') w' ↔ NoTriple G w := by
  have ne : ∀ b ∈ G.leaves, b ≠ l' := fun b hb e => hl' (e ▸ hb)
  refine not_congr ⟨?_, fun ⟨c, hc, hd, h⟩ => ⟨c, List.mem_cons_of_mem _ hc, (dup_den_old (ne c hc)).2 hd,
    fun a ha => (old a c hc).trans (h a ha)⟩⟩
  rintro ⟨c, hc, hd, h⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨l, hl, dup_den_new.1 hd, fun a ha => dom a (h a ha)⟩
  · exact ⟨c, hc, (dup_den_old (ne c hc)).1 hd, fun a ha => old a c hc ▸ h a ha⟩

theorem noTriple_not_definable :
    ¬ ∃ χ : SF, ∀ G w, OneHolder.P.Completes G → (χ.holds OneHolder.P G w ↔ NoTriple G w) := by
  rintro ⟨χ, h⟩
  let G : Comp := ⟨[10, 11, 12], fun _ => some 2, []⟩
  let w : LVal := fun a l => a < 3 && l != 10 + a
  have h1 := h G w ((OneHolder.P.completesB_iff _).1 (by decide))
  have h2 := h (dupC G 10 13) w ((OneHolder.P.completesB_iff _).1 (by decide))
  rw [sf_dup (w := w) (by simp [G]) (by simp [G]) (by simp [G]) (fun _ _ _ => rfl), h1] at h2
  · refine h2.1 ?_ ⟨13, by simp [dupC_leaves], ⟨2, rfl, by decide⟩, by decide⟩
    rintro ⟨l, hl, -, hw⟩
    have : ∀ l ∈ G.leaves, ¬ ∀ a < 3, w a l = true := by decide
    exact this l hl hw
  · intro a b ha hb
    have ha : a < 3 := by simp [w] at ha; exact ha.1
    have hb : b < 3 := by simp [w] at hb; exact hb.1
    have : ∀ a < 3, ∀ b < 3, ∃ c ∈ G.leaves, w a c = true ∧ w b c = true := by decide
    obtain ⟨c, hc, h⟩ := this a ha b hb
    exact ⟨c, hc, rfl, h⟩

end Cascade.Form.LeafClaim.FlagTranslation
