import CascadeMemory.Language.Preservation.CorrespondenceTransfer

/-!
# Strict surjections and equality-free formulas

A strict map carries each domain onto the corresponding domain, carries the denotations exactly, and preserves and
reflects every relation; it may identify elements.  Its graph is a correspondence (`Strict.correspondence`), so every
formula without equality has the same value on the two sides (`Strict.sat_iff`).  Conversely, two finite
interpretations of finitely many sorts in which no name denotes, and which agree on every equality-free sentence, are
both strict images of one finite interpretation (`agree_eqFree_iff`).  If every element also lies in a domain, it is
equivalent that both map strictly onto one finite interpretation (`agree_eqFree_iff_image`), the quotient by
interchangeability (`Interp.reduced`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'}

/-- A strict map, onto each domain. -/
structure Strict (I : Interp σ E) (J : Interp σ E') where
  toFun : E → E'
  mapsTo : ∀ s e, e ∈ I.dom s → toFun e ∈ J.dom s
  surjOn : ∀ s, ∀ e' ∈ J.dom s, ∃ e ∈ I.dom s, toFun e = e'
  const_eq : ∀ c, J.const c = (I.const c).map toFun
  holds_iff : ∀ r es, J.holds r (es.map toFun) ↔ I.holds r es

namespace Strict

theorem correspondence (h : Strict I J) :
    Correspondence Set.univ Set.univ False I J fun e e' => h.toFun e = e' where
  forth s e he := ⟨_, h.mapsTo s e he, rfl⟩
  back s e' he' := h.surjOn s e' he'
  const c := by rw [h.const_eq]; cases I.const c <;> constructor; rfl
  pos r _ es es' hR hs := by
    rw [← List.forall₂_map_left_iff (f := h.toFun) (R := Eq), List.forall₂_eq_eq_eq] at hR
    exact hR ▸ (h.holds_iff r es).2 hs
  neg r _ es es' hR hs := by
    rw [← List.forall₂_map_left_iff (f := h.toFun) (R := Eq), List.forall₂_eq_eq_eq] at hR
    exact (h.holds_iff r es).1 (hR ▸ hs)
  eq := False.elim

theorem sat_iff (h : Strict I J) (φ : Formula σ) (hφ : φ.EqFree) (ρ : Assign E) :
    sat J (mapAssign h.toFun ρ) φ ↔ sat I ρ φ := by
  have hρ x : Option.Rel (fun e e' => h.toFun e = e') (ρ x) (mapAssign h.toFun ρ x) := by
    unfold mapAssign; cases ρ x <;> constructor; rfl
  have hm : φ ∈ PolarizedEq Set.univ Set.univ False := ⟨⟨by simp, by simp⟩, .inr hφ⟩
  exact ⟨h.correspondence.swap.carries (fun x => optionRel_swap (hρ x)) φ hm, h.correspondence.carries hρ φ hm⟩

end Strict

theorem agree_eqFree_iff [Finite E] [Finite E'] [Finite σ.sort] (hI : ∀ c, I.const c = none)
    (hJ : ∀ c, J.const c = none) :
    (∀ φ : Formula σ, φ.EqFree → (sat I Assign.empty φ ↔ sat J Assign.empty φ)) ↔
      ∃ (L : Type) (_ : Finite L) (K : Interp σ L), Nonempty (Strict K I) ∧ Nonempty (Strict K J) := by
  constructor
  · intro h
    have hc : Carries (PolarizedEq Set.univ Set.univ False) I Assign.empty J Assign.empty :=
      fun φ hφ => (h φ (hφ.2.resolve_left id)).1
    obtain ⟨R, hR, -⟩ := (carries_iff_correspondence (N := 0) (fun _ _ => rfl) (fun _ _ => rfl)
      (by rintro (x | c) <;> simp [Term.eval, hI, hJ])).1 hc
    let K : Interp σ {p : E × E' // R p.1 p.2} :=
      ⟨fun s => {p | p.1.1 ∈ I.dom s ∧ p.1.2 ∈ J.dom s}, fun _ => none, fun r ps => I.holds r (ps.map fun p => p.1.1)⟩
    refine ⟨_, inferInstance, K, ⟨⟨fun p => p.1.1, fun _ _ h => h.1, fun s e he => ?_, hI, fun _ _ => Iff.rfl⟩⟩,
      ⟨⟨fun p => p.1.2, fun _ _ h => h.2, fun s e he => ?_, hJ, fun r ps => ?_⟩⟩⟩
    · obtain ⟨e', he', h⟩ := hR.forth s e he
      exact ⟨⟨(e, e'), h⟩, ⟨he, he'⟩, rfl⟩
    · obtain ⟨e', he', h⟩ := hR.back s e he
      exact ⟨⟨(e', e), h⟩, ⟨he', he⟩, rfl⟩
    · have : List.Forall₂ R (ps.map fun p => p.1.1) (ps.map fun p => p.1.2) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.2 fun p _ => p.2
      exact ⟨hR.neg r trivial _ _ this, hR.pos r trivial _ _ this⟩
  · rintro ⟨L, -, K, ⟨f⟩, ⟨g⟩⟩ φ hφ
    simpa using (f.sat_iff φ hφ Assign.empty).trans (g.sat_iff φ hφ Assign.empty).symm

/-- Two elements are interchangeable if either may replace the other in every place of every relation. -/
def interchangeable (I : Interp σ E) : Setoid E where
  r a b := ∀ r xs ys, I.holds r (xs ++ a :: ys) ↔ I.holds r (xs ++ b :: ys)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h r x y => (h r x y).symm, fun h h' r x y => (h r x y).trans (h' r x y)⟩

theorem holds_iff_of_interchangeable {r} {as bs : List E} (h : List.Forall₂ (interchangeable I).r as bs) :
    ∀ xs, I.holds r (xs ++ as) ↔ I.holds r (xs ++ bs) := by
  induction h with
  | nil => exact fun _ => Iff.rfl
  | @cons a b l l' h _ ih => intro xs; rw [h r xs l]; simpa using ih (xs ++ [b])

/-- The quotient by interchangeability, in which no name denotes. -/
def Interp.reduced (I : Interp σ E) : Interp σ (Quotient (interchangeable I)) :=
  ⟨fun s => Quotient.mk _ '' I.dom s, fun _ => none, fun r qs => I.holds r (qs.map Quotient.out)⟩

theorem Strict.exists_onto_reduced (f : Strict I J) (hJ : ∀ c, J.const c = none) (hd : ∀ e, ∃ s, e ∈ J.dom s) :
    Nonempty (Strict J I.reduced) := by
  have hs : ∀ e, ∃ k, f.toFun k = e := fun e => let ⟨s, h⟩ := hd e; let ⟨k, _, h⟩ := f.surjOn s e h; ⟨k, h⟩
  choose g hg using hs
  have hk {k k'} (h : f.toFun k = f.toFun k') : (interchangeable I).r k k' := fun r xs ys => by
    rw [← f.holds_iff, ← f.holds_iff]; simp [h]
  refine ⟨⟨fun e => Quotient.mk _ (g e), fun s e he => ?_, ?_, fun c => by simp [hJ, Interp.reduced], fun r es => ?_⟩⟩
  · obtain ⟨k, h, rfl⟩ := f.surjOn s e he
    exact ⟨k, h, Quotient.sound (hk (hg _).symm)⟩
  · rintro s _ ⟨k, h, rfl⟩
    exact ⟨_, f.mapsTo s k h, Quotient.sound (hk (hg _))⟩
  · have : List.Forall₂ (interchangeable I).r
        ((es.map fun e => Quotient.mk (interchangeable I) (g e)).map Quotient.out) (es.map g) := by
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => Quotient.mk_out (s := interchangeable I) (g e)
    refine (holds_iff_of_interchangeable this []).trans ?_
    rw [List.nil_append, ← f.holds_iff, List.map_map, show f.toFun ∘ g = id from funext hg, List.map_id]

theorem agree_eqFree_iff_image [Finite E] [Finite E'] [Finite σ.sort] (hI : ∀ c, I.const c = none)
    (hJ : ∀ c, J.const c = none) (dI : ∀ e, ∃ s, e ∈ I.dom s) (dJ : ∀ e, ∃ s, e ∈ J.dom s) :
    (∀ φ : Formula σ, φ.EqFree → (sat I Assign.empty φ ↔ sat J Assign.empty φ)) ↔
      ∃ (Q : Type) (_ : Finite Q) (M : Interp σ Q), Nonempty (Strict I M) ∧ Nonempty (Strict J M) := by
  constructor
  · intro h
    obtain ⟨L, _, K, ⟨f⟩, ⟨g⟩⟩ := (agree_eqFree_iff hI hJ).1 h
    exact ⟨_, inferInstance, K.reduced, f.exists_onto_reduced hI dI, g.exists_onto_reduced hJ dJ⟩
  · rintro ⟨Q, -, M, ⟨f⟩, ⟨g⟩⟩ φ hφ
    simpa using (f.sat_iff φ hφ Assign.empty).symm.trans (g.sat_iff φ hφ Assign.empty)

end Cascade.Language
