import CascadeMemory.Language.Preservation.DepthAndVariables
import Mathlib.Data.Set.Card

/-!
# Interpretations that depend only on the kinds of their elements

Let each element of two interpretations without names have a kind, and let the domains and relations of both depend, in
the same way, only on kinds.  If for each kind the two have equally many elements, counted up to the number of variables
in a finite set `X`, then `SameKinds X` is a back-and-forth system between them for the variables `X`
(`backForth_sameKinds`).  Every formula has its variables in some finite set (`Formula.exists_finite_within`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' K : Type} {X : Set ℕ} {c : E → K} {c' : E' → K}

/-- The variables of `X` have values of the same kinds and with the same equalities. -/
def SameKinds (X : Set ℕ) (c : E → K) (c' : E' → K) (g : Assign E) (g' : Assign E') : Prop :=
  (∀ x ∈ X, (g x).map c = (g' x).map c') ∧ ∀ x ∈ X, ∀ y ∈ X, g x = g y ↔ g' x = g' y

theorem SameKinds.symm {g : Assign E} {g' : Assign E'} (h : SameKinds X c c' g g') : SameKinds X c' c g' g :=
  ⟨fun x hx => (h.1 x hx).symm, fun x hx y hy => (h.2 x hx y hy).symm⟩

theorem SameKinds.partner (hX : X.Finite) (hc : ∀ k, min X.encard (c ⁻¹' {k}).encard ≤ (c' ⁻¹' {k}).encard)
    {g : Assign E} {g' : Assign E'} (h : SameKinds X c c' g g') {x : ℕ} (hx : x ∈ X) (e : E) :
    ∃ e', c' e' = c e ∧ SameKinds X c c' (update g x (some e)) (update g' x (some e')) := by
  obtain ⟨e', hk, he⟩ : ∃ e', c' e' = c e ∧ ∀ y ∈ X \ {x}, g y = some e ↔ g' y = some e' := by
    by_cases hy : ∃ y ∈ X \ {x}, g y = some e
    · obtain ⟨y, hy, hg⟩ := hy
      obtain ⟨e', he', hk⟩ := Option.map_eq_some_iff.1 ((h.1 y hy.1).symm.trans (by rw [hg]; rfl))
      exact ⟨e', hk, fun z hz => by rw [← hg, ← he', h.2 z hz.1 y hy.1]⟩
    by_contra! hn
    -- every element of the kind of `e` on the other side is a value, so there are fewer of them than here
    have hv : ∀ a' ∈ c' ⁻¹' {c e}, ∃ y ∈ X \ {x}, g' y = some a' := fun a' ha => by
      obtain ⟨y, hy', h' | h'⟩ := hn a' ha
      · exact absurd ⟨y, hy', h'.1⟩ hy
      · exact ⟨y, hy', h'.2⟩
    choose! f hf hf' using hv
    have hfi : Set.InjOn f (c' ⁻¹' {c e}) := fun a ha b hb e => by
      simpa [hf' a ha, hf' b hb] using congrArg g' e
    have h1 : (c' ⁻¹' {c e}).encard < X.encard :=
      (Set.encard_le_encard_of_injOn (t := X \ {x}) (fun a ha => hf a ha) hfi).trans_lt
        (hX.diff.encard_lt_encard (Set.diff_singleton_ssubset.2 hx))
    have hw : ∀ a' ∈ c' ⁻¹' {c e}, ∃ a, g (f a') = some a ∧ c a = c e := fun a' ha =>
      Option.map_eq_some_iff.1 ((h.1 _ (hf a' ha).1).trans (by rw [hf' a' ha]; exact congrArg some ha))
    have : Nonempty E := ⟨e⟩
    choose! u hu hu' using hw
    have hui : Set.InjOn u (c' ⁻¹' {c e}) := fun a ha b hb e => by
      have := (h.2 _ (hf a ha).1 _ (hf b hb).1).1 (by rw [hu a ha, hu b hb, e])
      simpa [hf' a ha, hf' b hb] using this
    have hfin : (c' ⁻¹' {c e}).Finite :=
      Set.finite_of_encard_le_coe (k := X.ncard) (by rw [hX.cast_ncard_eq]; exact h1.le)
    have h2 : (c' ⁻¹' {c e}).encard < (c ⁻¹' {c e}).encard := by
      rw [← hui.encard_image]
      refine (hfin.image u).encard_lt_encard (Set.ssubset_iff_of_subset ?_ |>.2 ⟨e, rfl, ?_⟩)
      · rintro _ ⟨a, ha, rfl⟩; exact hu' a ha
      · rintro ⟨a, ha, rfl⟩; exact hy ⟨_, hf a ha, hu a ha⟩
    exact (lt_min h1 h2).not_ge (hc _)
  refine ⟨e', hk, fun y hy => ?_, fun y hy z hz => ?_⟩
  · by_cases hyx : y = x
    · simp [hyx, hk]
    · simpa [hyx] using h.1 y hy
  · by_cases hyx : y = x <;> by_cases hzx : z = x
    · simp [hyx, hzx]
    · simpa [hyx, hzx, eq_comm] using he z ⟨hz, hzx⟩
    · simpa [hyx, hzx] using he y ⟨hy, hyx⟩
    · simpa [hyx, hzx] using h.2 y hy z hz

theorem backForth_sameKinds {I : Interp σ E} {J : Interp σ E'} {W : Set (ℕ × σ.sort)} {A B : Set σ.rel}
    (hI : ∀ n, I.const n = none) (hJ : ∀ n, J.const n = none)
    (hd : ∀ s e e', c e = c' e' → (e ∈ I.dom s ↔ e' ∈ J.dom s))
    (hr : ∀ r es es', es.map c = es'.map c' → (I.holds r es ↔ J.holds r es')) (hX : X.Finite)
    (hc : ∀ k, min X.encard (c ⁻¹' {k}).encard = min X.encard (c' ⁻¹' {k}).encard) :
    BackForth X W A B I J (SameKinds X c c') := by
  have ev {g : Assign E} {g' : Assign E'} (h : SameKinds X c c' g g') {t : Term} (ht : t.Within X) :
      (t.eval I g).map c = (t.eval J g').map c' := by
    cases t with
    | var x => exact h.1 x ht
    | const n => simp [Term.eval, hI, hJ]
  have evs {g : Assign E} {g' : Assign E'} (h : SameKinds X c c' g g') : ∀ {ts : List Term}, (∀ t ∈ ts, t.Within X) →
      (Term.evalList I g ts).map (·.map c) = (Term.evalList J g' ts).map (·.map c') := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro ht
      have h1 := ev h (ht t (by simp))
      have h2 := ih fun t h => ht t (List.mem_cons_of_mem _ h)
      simp only [Term.evalList]
      revert h1 h2
      cases t.eval I g <;> cases t.eval J g' <;> cases Term.evalList I g ts <;> cases Term.evalList J g' ts <;> simp_all
  have rel {g : Assign E} {g' : Assign E'} (h : SameKinds X c c' g g') (r : σ.rel) (ts : List Term)
      (ht : ∀ t ∈ ts, t.Within X) : sat I g (.rel r ts) ↔ sat J g' (.rel r ts) := by
    have := evs h ht
    simp only [sat]
    revert this
    cases Term.evalList I g ts <;> cases Term.evalList J g' ts <;> simp_all
    exact hr _ _ _
  refine ⟨fun {g g'} h => ⟨fun r _ ts ht => (rel h r ts ht).1, fun r _ ts ht => (rel h r ts ht).2, fun t u ht hu => ?_⟩,
    fun h x hx s _ e he => ?_, fun h x hx s _ e he => ?_⟩
  · cases t with
    | const n => simp [sat, Term.eval, hI, hJ]
    | var x => cases u with
      | const n => simp [sat, Term.eval, hI, hJ]
      | var y =>
        rw [sat_eq_vars, sat_eq_vars, h.2 x ht y hu]
        have := h.1 x ht
        exact and_congr_left fun _ => by rw [Ne, Ne, ← Option.map_eq_none_iff (f := c), this, Option.map_eq_none_iff]
  · obtain ⟨e', hk, h'⟩ := h.partner hX (fun k => (hc k).le.trans (min_le_right _ _)) hx e
    exact ⟨e', (hd s e e' hk.symm).1 he, h'⟩
  · obtain ⟨e', hk, h'⟩ := h.symm.partner hX (fun k => (hc k).ge.trans (min_le_right _ _)) hx e
    exact ⟨e', (hd s e' e hk).2 he, h'.symm⟩

theorem Formula.exists_finite_within (φ : Formula σ) : ∃ X : Set ℕ, X.Finite ∧ φ.Within X Set.univ := by
  have ht (t : Term) : ∃ X : Set ℕ, X.Finite ∧ t.Within X := by
    cases t with
    | var x => exact ⟨{x}, Set.finite_singleton x, rfl⟩
    | const _ => exact ⟨∅, Set.finite_empty, trivial⟩
  have hm {X Y : Set ℕ} (h : X ⊆ Y) {t : Term} (ht : t.Within X) : t.Within Y := by
    cases t with
    | var x => exact h ht
    | const _ => trivial
  have hu {X Y : Set ℕ} (h : X ⊆ Y) {φ : Formula σ} (hφ : φ.Within X Set.univ) : φ.Within Y Set.univ :=
    hφ.mono h fun _ _ _ h => h
  induction φ with
  | tt | ff => exact ⟨∅, Set.finite_empty, trivial⟩
  | not φ ih => exact ih
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    obtain ⟨X, hX, h⟩ := ih
    obtain ⟨Y, hY, h'⟩ := ih'
    exact ⟨X ∪ Y, hX.union hY, hu Set.subset_union_left h, hu Set.subset_union_right h'⟩
  | rel r ts =>
    choose V hV hV' using ht
    exact ⟨⋃ t ∈ {t | t ∈ ts}, V t, (List.finite_toSet ts).biUnion fun t _ => hV t,
      fun t h => hm (Set.subset_biUnion_of_mem (u := V) h) (hV' t)⟩
  | eq t u =>
    obtain ⟨X, hX, h⟩ := ht t
    obtain ⟨Y, hY, h'⟩ := ht u
    exact ⟨X ∪ Y, hX.union hY, hm Set.subset_union_left h, hm Set.subset_union_right h'⟩
  | ex x s φ ih | all x s φ ih =>
    obtain ⟨X, hX, h⟩ := ih
    exact ⟨insert x X, hX.insert x, ⟨Set.mem_insert _ _, trivial⟩, hu (Set.subset_insert _ _) h⟩

end Cascade.Language
