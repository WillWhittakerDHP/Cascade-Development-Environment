import CascadeMemory.Dynamics.Courses.PartialUpdates
import CascadeMemory.Relational.ExactQuotientReach

/-!
# Coherent laws: characterizations, closure, and three classes of them

Successors can be matched on one set of coordinates exactly when states that agree on what the set reads have successors
with the same values on it (`match_on_iff`).  `Coherent D R` is this for every set (`coherent_iff_forall_set`); for the
finite sets of at most `k` coordinates this is `MatchUpTo D R k` (`matchUpTo_iff_forall_finset`), which on a carrier of
`k` coordinates is coherence already (`coherent_iff_matchUpTo_card`).
Comparing every successor of one state with every successor of the other is a
condition on laws with at most one successor: it holds exactly for the parts of graphs of local maps
(`forall_successors_iff_exists_isLocal`).

Coherent laws are closed under composition, unions, and updating only some coordinates (`Coherent.comp`,
`Coherent.iSup`, `Coherent.scheduled`), and `MatchUpTo k` is not closed under composition with a local map, for any
`k ≥ 1` (`Examples.Parity.matchUpTo_not_comp`).  A law whose coordinates take their values independently, from
nonempty sets that respect `D`, is a union of graphs of local maps (`exists_isLocal_of_pi`), and such a union is
coherent (`coherent_of_exists_isLocal`).  Neither converse holds (`Examples.Equal.not_pi`,
`Examples.NotBoth.not_exists_isLocal`), and independence of the coordinates is lost under composition
(`Examples.Equal.comp_pi`).

If a set of coordinates reads only itself, the steps of a coherent law lift along restriction to the set
(`Coherent.back_domRestrict`), so reach between restricted states is exact (`Coherent.reachExact_domRestrict`).
For other sets the steps need not lift (`Examples.copy_not_back`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses.AffectedRegion

section General
variable {S V : Type*} {D : S → S → Prop} {R : (S → V) → (S → V) → Prop}

theorem unaffected_comm (D : S → S → Prop) (c c' : S → V) : Unaffected D c c' = Unaffected D c' c :=
  Set.ext fun _ => forall₂_congr fun _ _ => eq_comm

theorem forall_successors_iff_exists_isLocal :
    (∀ c c' d d', R c d → R c' d' → ∀ y ∈ Unaffected D c c', d y = d' y) ↔
      ∃ F, IsLocal D F ∧ ∀ c d, R c d → d = F c := by
  classical
  constructor
  · intro h
    let P (c : S → V) (y : S) (v : V) : Prop := ∃ c' d', R c' d' ∧ y ∈ Unaffected D c c' ∧ d' y = v
    refine ⟨fun c y => @Classical.epsilon V ⟨c y⟩ (P c y), fun c c' y hy => ?_, fun c d hd => funext fun y => ?_⟩
    · have e : P c y = P c' y := funext fun v => propext <| exists₂_congr fun c'' d' => and_congr_right fun _ =>
        and_congr_left fun _ => forall₂_congr fun x hx => by rw [hy x hx]
      simp only [e]
    · obtain ⟨c', d', hd', hy, e⟩ := @Classical.epsilon_spec V (P c y) ⟨d y, c, d, hd, fun _ _ => rfl, rfl⟩
      exact (h c c' d d' hd hd' y hy).trans e
  · rintro ⟨F, hF, h⟩ c c' d d' hd hd' y hy
    rw [h c d hd, h c' d' hd', hF c c' y hy]

theorem match_on_iff (U : Set S) :
    (∀ c c' d, R c d → U ⊆ Unaffected D c c' → ∃ d', R c' d' ∧ ∀ y ∈ U, d' y = d y) ↔
      ∀ c c' : S → V, U ⊆ Unaffected D c c' → U.domRestrict '' {d | R c d} = U.domRestrict '' {d | R c' d} := by
  constructor
  · intro h
    have key {c c'} (hU : U ⊆ Unaffected D c c') : U.domRestrict '' {d | R c d} ⊆ U.domRestrict '' {d | R c' d} := by
      rintro _ ⟨d, hd, rfl⟩
      exact (h c c' d hd hU).imp fun _ h => ⟨h.1, Set.domRestrict_eq_domRestrict_iff.2 h.2⟩
    exact fun c c' hU => (key hU).antisymm (key (unaffected_comm D c c' ▸ hU))
  · intro h c c' d hd hU
    obtain ⟨d', hd', e⟩ := (h c c' hU).subset ⟨d, hd, rfl⟩
    exact ⟨d', hd', Set.domRestrict_eq_domRestrict_iff.1 e⟩

theorem coherent_iff_forall_set :
    Coherent D R ↔ ∀ (U : Set S) (c c' : S → V), U ⊆ Unaffected D c c' →
      U.domRestrict '' {d | R c d} = U.domRestrict '' {d | R c' d} :=
  ⟨fun h U => (match_on_iff U).1 fun c c' d hd hU => (h c c' d hd).imp fun _ h => ⟨h.1, fun y hy => h.2 y (hU hy)⟩,
    fun h c c' d hd => (match_on_iff _).2 (h _) c c' d hd subset_rfl⟩

theorem matchUpTo_iff_forall_finset (k : ℕ) :
    MatchUpTo D R k ↔ ∀ (L : Finset S) (c c' : S → V), L.card ≤ k → ↑L ⊆ Unaffected D c c' →
      (L : Set S).domRestrict '' {d | R c d} = (L : Set S).domRestrict '' {d | R c' d} :=
  ⟨fun h L c c' hk => (match_on_iff _).1 (fun c c' d hd => h c c' d hd L hk) c c',
    fun h c c' d hd L hk => (match_on_iff _).2 (fun c c' => h L c c' hk) c c' d hd⟩

theorem coherent_iff_matchUpTo_card [Fintype S] : Coherent D R ↔ MatchUpTo D R (Fintype.card S) := by
  classical
  refine ⟨fun h => h.matchUpTo _, fun h c c' d hd => ?_⟩
  obtain ⟨d', hd', hs⟩ := h c c' d hd {y | y ∈ Unaffected D c c'} (Finset.card_le_univ _) (by simp)
  exact ⟨d', hd', fun y hy => hs y (by simpa using hy)⟩

theorem matchUpTo_one_iff : MatchUpTo D R 1 ↔ ((∃ c d, R c d) → Relator.LeftTotal R) ∧
    ∀ c c' d, R c d → ∀ y ∈ Unaffected D c c', ∃ d', R c' d' ∧ d' y = d y := by
  constructor
  · refine fun h => ⟨fun ⟨c, d, hd⟩ c' => ?_, fun c c' d hd y hy => ?_⟩
    · obtain ⟨d', hd', -⟩ := h c c' d hd ∅ (by simp) (by simp)
      exact ⟨d', hd'⟩
    · obtain ⟨d', hd', hs⟩ := h c c' d hd {y} (by simp) (by simpa using hy)
      exact ⟨d', hd', hs y (by simp)⟩
  · rintro ⟨ht, h⟩ c c' d hd L hk hL
    obtain rfl | ⟨y, hy⟩ := L.eq_empty_or_nonempty
    · obtain ⟨d', hd'⟩ := ht ⟨c, d, hd⟩ c'
      exact ⟨d', hd', by simp⟩
    · obtain ⟨d', hd', e⟩ := h c c' d hd y (hL hy)
      exact ⟨d', hd', fun z hz => Finset.card_le_one.1 hk z hz y hy ▸ e⟩

theorem Coherent.leftTotal (h : Coherent D R) {c d : S → V} (hd : R c d) : Relator.LeftTotal R :=
  fun c' => let ⟨d', hd', _⟩ := h c c' d hd; ⟨d', hd'⟩

/-! ## Closure -/

theorem Coherent.comp {D₁ D₂ : S → S → Prop} {R₁ R₂ : (S → V) → (S → V) → Prop} (h₁ : Coherent D₁ R₁)
    (h₂ : Coherent D₂ R₂) : Coherent (Relation.Comp D₁ D₂) (Relation.Comp R₁ R₂) := by
  rintro c c' e ⟨d, hd, he⟩
  obtain ⟨d', hd', hs⟩ := h₁ c c' d hd
  obtain ⟨e', he', hs'⟩ := h₂ d d' e he
  exact ⟨e', ⟨d', hd', he'⟩, fun z hz => hs' z fun y hy => (hs y fun x hx => hz x ⟨y, hx, hy⟩).symm⟩

theorem Coherent.iSup {ι : Sort*} {R : ι → (S → V) → (S → V) → Prop} (h : ∀ i, Coherent D (R i)) :
    Coherent D fun c d => ∃ i, R i c d :=
  fun c c' d ⟨i, hd⟩ => let ⟨d', hd', hs⟩ := h i c c' d hd; ⟨d', ⟨i, hd'⟩, hs⟩

theorem Coherent.scheduled (h : Coherent D R) (U : Set S) :
    Coherent (ReadsWithin D U) fun c d => ∃ e, R c e ∧ Set.EqOn d e U ∧ Set.EqOn d c Uᶜ := by
  classical
  rintro c c' d ⟨e, he, hU, hc⟩
  obtain ⟨e', he', hs⟩ := h c c' e he
  refine ⟨U.piecewise e' c', ⟨e', he', U.piecewise_eqOn _ _, U.piecewise_eqOn_compl _ _⟩, fun y hy => ?_⟩
  by_cases hu : y ∈ U
  · rw [U.piecewise_eq_of_mem _ _ hu, hU hu]
    exact hs y fun x hx => hy x (.inl ⟨hu, hx⟩)
  · rw [U.piecewise_eq_of_notMem _ _ hu, hc hu]
    exact (hy y (.inr ⟨hu, rfl⟩)).symm

/-! ## Unions of local maps, and independent coordinates -/

theorem coherent_of_exists_isLocal (h : ∀ c d, R c d → ∃ F, IsLocal D F ∧ F c = d ∧ ∀ c', R c' (F c')) :
    Coherent D R := by
  intro c c' d hd
  obtain ⟨F, hF, rfl, h⟩ := h c d hd
  exact ⟨F c', h c', fun y hy => (hF c c' y hy).symm⟩

theorem IsLocal.coherent {F : (S → V) → S → V} (hF : IsLocal D F) : Coherent D fun c d => d = F c :=
  coherent_of_exists_isLocal fun _ _ hd => ⟨F, hF, hd.symm, fun _ => rfl⟩

theorem exists_isLocal_of_pi {A : S → (S → V) → Set V} (hA : ∀ c c', ∀ y ∈ Unaffected D c c', A y c = A y c')
    (hne : ∀ y c, (A y c).Nonempty) (c d : S → V) (hd : ∀ y, d y ∈ A y c) :
    ∃ F, IsLocal D F ∧ F c = d ∧ ∀ c' y, F c' y ∈ A y c' := by
  classical
  let F (c' : S → V) (y : S) : V := if d y ∈ A y c' then d y else @Classical.epsilon V ⟨d y⟩ (· ∈ A y c')
  refine ⟨F, fun c₁ c₂ y hy => ?_, funext fun y => if_pos (hd y), fun c' y => ?_⟩
  · simp only [F, hA c₁ c₂ y hy]
  · by_cases h : d y ∈ A y c'
    · simpa only [F, if_pos h] using h
    · simpa only [F, if_neg h] using @Classical.epsilon_spec V (· ∈ A y c') (hne y c')

theorem coherent_pi {A : S → (S → V) → Set V} (hA : ∀ c c', ∀ y ∈ Unaffected D c c', A y c = A y c')
    (hne : ∀ y c, (A y c).Nonempty) : Coherent D fun c d => ∀ y, d y ∈ A y c :=
  coherent_of_exists_isLocal (exists_isLocal_of_pi hA hne)

end General

/-! ## Restriction to coordinates that read only one another -/

section Restriction
open Relational Correspondence.Transfer.FamilyTransfer
variable {S V : Type} {D : S → S → Prop} {R : (S → V) → (S → V) → Prop}

theorem Coherent.back_domRestrict (h : Coherent D R) {U : Set S} (hU : ∀ x, ∀ y ∈ U, D x y → x ∈ U) :
    Back (U.domRestrict : (S → V) → U → V) R := by
  intro c c' d e hd
  obtain ⟨d', hd', hs⟩ := h c' c d hd
  exact ⟨d', Set.domRestrict_eq_domRestrict_iff.2 fun y hy => hs y fun x hx =>
    (Set.domRestrict_eq_domRestrict_iff.1 e (hU x y hy hx)).symm, hd'⟩

theorem Coherent.reachExact_domRestrict (h : Coherent D R) [Nonempty V] {U : Set S}
    (hU : ∀ x, ∀ y ∈ U, D x y → x ∈ U) : ReachExact (U.domRestrict : (S → V) → U → V) R := by
  classical
  refine reachExact_of_back (fun g => ?_) (h.back_domRestrict hU)
  exact ⟨fun y => if hy : y ∈ U then g ⟨y, hy⟩ else Classical.arbitrary V, by ext ⟨y, hy⟩; simp [hy]⟩

end Restriction

namespace Examples

theorem Parity.matchUpTo_not_comp (k : ℕ) :
    ∃ (D : Fin (k + 1) → Fin (k + 1) → Prop) (F : (Fin (k + 1) → ZMod 2) → Fin (k + 1) → ZMod 2), IsLocal D F ∧
      MatchUpTo (fun _ _ => False) (Parity.R k) k ∧
      ¬ MatchUpTo (Relation.Comp (fun _ _ => False) D) (Relation.Comp (Parity.R k) fun d e => e = F d) 1 := by
  refine ⟨fun x y => y = 0 ∨ x = y, fun d => Function.update d 0 (∑ i, d i), fun c c' y hy => ?_,
    Parity.matchUpTo k, fun h => ?_⟩
  · by_cases h0 : y = 0
    · subst h0
      simp [funext fun x => hy x (.inl rfl)]
    · simpa [h0] using hy y (.inr rfl)
  · obtain ⟨_, ⟨d, hd, rfl⟩, hs⟩ := h (fun _ => 0) (fun _ => 1) _ ⟨fun _ => 0, by simp [Parity.R], rfl⟩ {0} (by simp)
      fun _ _ _ ⟨_, h, _⟩ => h.elim
    have := hs 0 (by simp)
    simp [show ∑ i, d i = 1 from hd] at this

namespace Equal

/-- The two coordinates take the same value, any value, whatever the state was. -/
def R (_ d : Bool → Bool) : Prop := d true = d false

theorem exists_isLocal (c d : Bool → Bool) (hd : R c d) :
    ∃ F, IsLocal (fun _ _ => False) F ∧ F c = d ∧ ∀ c', R c' (F c') :=
  ⟨fun _ => d, fun _ _ _ _ => rfl, rfl, fun _ => hd⟩

theorem not_pi : ¬ ∃ A : Bool → (Bool → Bool) → Set Bool, ∀ c d, R c d ↔ ∀ y, d y ∈ A y c := by
  rintro ⟨A, h⟩
  have h1 := (h (fun _ => true) fun _ => true).1 rfl
  have h2 := (h (fun _ => true) fun _ => false).1 rfl
  exact Bool.noConfusion ((h (fun _ => true) id).2 (Bool.rec (h2 false) (h1 true)))

theorem comp_pi : Relation.Comp (fun _ d : Bool → Bool => ∀ y, d y ∈ Set.univ)
    (fun d e : Bool → Bool => ∀ y, e y ∈ ({d false} : Set Bool)) = R := by
  funext c e
  refine propext ⟨fun ⟨d, _, h⟩ => (h true).trans (h false).symm, fun h => ⟨e, fun _ => trivial, ?_⟩⟩
  rintro (_ | _)
  exacts [rfl, h]

end Equal

namespace NotBoth

/-- Each coordinate reads the other.  After the state that is `false` twice, not both coordinates are `true`; after
any other state, exactly one is. -/
def R (c d : Bool → Bool) : Prop :=
  if c false = false ∧ c true = false then ¬ (d false = true ∧ d true = true) else d false ≠ d true

theorem coherent : Coherent (· ≠ ·) R := by
  intro c c' d hd
  have key : ∀ a a' b b' u v : Bool, (if a = false ∧ a' = false then ¬ (u = true ∧ v = true) else u ≠ v) →
      ∃ u' v' : Bool, (if b = false ∧ b' = false then ¬ (u' = true ∧ v' = true) else u' ≠ v') ∧
        (a' = b' → u' = u) ∧ (a = b → v' = v) := by decide
  obtain ⟨u, v, h, hu, hv⟩ := key (c false) (c true) (c' false) (c' true) (d false) (d true) hd
  refine ⟨fun b => cond b v u, h, ?_⟩
  rintro (_ | _) hy
  exacts [hu (hy true (by decide)), hv (hy false (by decide))]

theorem not_exists_isLocal : R (fun _ => false) (fun _ => false) ∧ ¬ ∃ F : (Bool → Bool) → Bool → Bool,
    IsLocal (· ≠ ·) F ∧ F (fun _ => false) = (fun _ => false) ∧ ∀ c, R c (F c) := by
  refine ⟨by simp [R], ?_⟩
  rintro ⟨F, hF, h0, h⟩
  let s (a b : Bool) : Bool → Bool := fun i => cond i b a
  have l0 (a a' b) : F (s a b) false = F (s a' b) false := hF _ _ _ (by rintro (_ | _) h; exacts [(h rfl).elim, rfl])
  have l1 (a b b') : F (s a b) true = F (s a b') true := hF _ _ _ (by rintro (_ | _) h; exacts [rfl, (h rfl).elim])
  have e : s false false = fun _ => false := by ext (_ | _) <;> rfl
  have z0 : F (s false false) false = false := by rw [e, h0]
  have z1 : F (s false false) true = false := by rw [e, h0]
  have h1 := h (s true false)
  have h2 := h (s false true)
  have h3 := h (s true true)
  simp only [R, s, cond_true, cond_false, Bool.true_eq_false, false_and, and_false, if_false] at h1 h2 h3
  change F (s true false) false ≠ F (s true false) true at h1
  change F (s false true) false ≠ F (s false true) true at h2
  change F (s true true) false ≠ F (s true true) true at h3
  rw [l0 true false false, z0] at h1
  rw [l1 false true false, z1] at h2
  rw [l0 true false true, l1 true true false] at h3
  revert h1 h2 h3
  cases F (s true false) true <;> cases F (s false true) false <;> simp

end NotBoth

theorem copy_not_back : Coherent (fun x y => x = false ∧ y = true) (fun c d : Bool → Bool => d true = c false) ∧
    ¬ Relational.Back (({true} : Set Bool).domRestrict : (Bool → Bool) → ({true} : Set Bool) → Bool)
      fun c d => d true = c false := by
  constructor
  · refine fun c c' d hd => ⟨fun b => cond b (c' false) (d false), rfl, ?_⟩
    rintro (_ | _) hy
    exacts [rfl, (hy false ⟨rfl, rfl⟩).symm.trans hd.symm]
  · intro h
    obtain ⟨d, hd, h'⟩ := h (fun _ => true) (fun b => b) (fun _ => false)
      (Set.domRestrict_eq_domRestrict_iff.2 fun _ hy => (Set.mem_singleton_iff.1 hy).symm) rfl
    have h1 : d true = false := Set.domRestrict_eq_domRestrict_iff.1 hd (Set.mem_singleton true)
    exact Bool.noConfusion (h1.symm.trans h')

end Examples

end Cascade.Dynamics.Courses.AffectedRegion
