import CascadeMemory.Language.Preservation.ElementKinds
import CascadeMemory.Language.Preservation.PolarizedFormulas

/-!
# How many variables and nested quantifiers a finite interpretation needs

Let the domains of `I` contain at most `n` elements together.  If every polarized sentence in the variables `0, …, n` of
quantifier depth at most `n + 1` passes from `I` to a second finite interpretation, then every polarized sentence passes
(`carries_polarized_iff_bounded`), whatever the signature, the names and the overlaps of the sorts.  In the game the
second interpretation may be infinite (`Survives.exists_backForth`).

Neither bound can be lowered (`BareSets.bounds_sharp`): from a set of `n` elements to one of `n + 1`, all sentences in
`n` variables pass, and all sentences of depth `n`, while some sentence in `n + 1` variables of depth `n + 1` does not.
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {A B : Set σ.rel}

/-- The variable `i` has the `i`-th entry of the list as its value. -/
def listed {F : Type} (l : List F) : Assign F := fun x => l[x]?

theorem listed_append {F : Type} (l : List F) (a : F) :
    listed (l ++ [a]) = update (listed l) l.length (some a) := by
  funext x
  rcases lt_trichotomy x l.length with h | rfl | h
  · rw [update_of_ne h.ne, listed, listed, List.getElem?_append_left h]
  · simp [listed]
  · rw [update_of_ne h.ne', listed, listed, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]

/-- Every variable has no value on either side, or its two values are a pair of `L`. -/
def Follows (L : List (E × E')) (g : Assign E) (g' : Assign E') : Prop :=
  ∀ y, (g y = none ∧ g' y = none) ∨ ∃ p ∈ L, g y = some p.1 ∧ g' y = some p.2

theorem Follows.update {L : List (E × E')} {g : Assign E} {g' : Assign E'} (h : Follows L g g') {p : E × E'}
    (hp : p ∈ L) (x : ℕ) : Follows L (update g x (some p.1)) (Function.update g' x (some p.2)) := by
  intro y
  by_cases hy : y = x
  · subst hy; exact .inr ⟨p, hp, by simp, by simp⟩
  · simpa [update_of_ne hy] using h y

theorem AtomsPass.of_follows {n : ℕ} {L : List (E × E')} (hL : L.length ≤ n) {g : Assign E} {g' : Assign E'}
    (h : Follows L g g')
    (ha : AtomsPass {x | x ≤ n} A B I J (listed (L.map Prod.fst)) (listed (L.map Prod.snd))) :
    AtomsPass Set.univ A B I J g g' :=
  ha.of_copies fun y _ => (h y).imp_right fun ⟨p, hp, h1, h2⟩ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨i, (hi.trans_le hL).le, by simp [listed, h1, hi], by simp [listed, h2, hi]⟩

theorem Survives.exists_backForth {n : ℕ} (hn : (⋃ s, I.dom s).encard ≤ n)
    (h : Survives {x | x ≤ n} Set.univ A B I J (n + 1) Assign.empty Assign.empty) :
    ∃ Z, BackForth Set.univ Set.univ A B I J Z ∧ Z Assign.empty Assign.empty := by
  classical
  let Good (L : List (E × E')) : Prop := (L.map Prod.fst).Nodup ∧ (∀ p ∈ L, p.1 ∈ ⋃ s, I.dom s) ∧
    ∃ k, L.length + k = n + 1 ∧
      Survives {x | x ≤ n} Set.univ A B I J k (listed (L.map Prod.fst)) (listed (L.map Prod.snd))
  have len {L : List (E × E')} (hL : Good L) : L.length ≤ n := by
    have h1 : ((L.map Prod.fst).toFinset : Set E) ⊆ ⋃ s, I.dom s := fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      exact hL.2.1 p hp
    have h2 := (Set.encard_le_encard h1).trans hn
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hL.1, List.length_map] at h2
    exact_mod_cast h2
  have step {L : List (E × E')} (hL : Good L) {k : ℕ} (hk : L.length + (k + 1) = n + 1) {s : σ.sort} {e : E} {e' : E'}
      (he : e ∈ I.dom s) (hs : Survives {x | x ≤ n} Set.univ A B I J k
        (update (listed (L.map Prod.fst)) L.length (some e))
        (update (listed (L.map Prod.snd)) L.length (some e'))) : ∃ M, Good M ∧ L ⊆ M ∧ (e, e') ∈ M := by
    by_cases hm : e ∈ L.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      refine ⟨L, hL, List.Subset.refl _, ?_⟩
      obtain ⟨v, h1, h2⟩ := (hs.atoms.eq (.var i) (.var L.length) (hi.trans_le (len hL)).le (len hL)).1
        ⟨L[i].1, by simp [Term.eval, update_of_ne hi.ne, listed, hi], by simp [Term.eval]⟩
      simp only [Term.eval, update_of_ne hi.ne, listed, update_self, Option.some.injEq, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some] at h1 h2
      rw [h2, ← h1]
      exact hp
    · refine ⟨L ++ [(e, e')], ⟨?_, ?_, k, by simp; omega, ?_⟩, List.subset_append_left _ _, by simp⟩
      · rw [List.map_append]
        exact List.nodup_append.2 ⟨hL.1, by simp, by rintro a ha b hb rfl; simp at hb; exact hm (hb ▸ ha)⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hL.2.1 p hp
        · rw [List.mem_singleton.1 hp]; exact Set.mem_iUnion.2 ⟨s, he⟩
      · simpa [listed_append] using hs
  have wider {L M : List (E × E')} (hLM : L ⊆ M) {g : Assign E} {g' : Assign E'} (hg : Follows L g g') :
      Follows M g g' := fun y => (hg y).imp_right fun ⟨p, hp, h⟩ => ⟨p, hLM hp, h⟩
  have pred {L : List (E × E')} (hL : Good L) : ∃ k, L.length + (k + 1) = n + 1 ∧
      Survives {x | x ≤ n} Set.univ A B I J (k + 1) (listed (L.map Prod.fst)) (listed (L.map Prod.snd)) := by
    obtain ⟨k, hk, hs⟩ := hL.2.2
    have := len hL
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨k, hk, hs⟩
  have atoms {L : List (E × E')} (hL : Good L) {g : Assign E} {g' : Assign E'} (hg : Follows L g g') :
      AtomsPass Set.univ A B I J g g' :=
    let ⟨_, _, hs⟩ := hL.2.2
    .of_follows (len hL) hg hs.atoms
  refine ⟨fun g g' => ∃ L, Good L ∧ Follows L g g', ⟨?_, ?_, ?_⟩,
    [], ⟨by simp, by simp, n + 1, by simp, h⟩, fun _ => .inl ⟨rfl, rfl⟩⟩
  · exact fun ⟨L, hL, hg⟩ => atoms hL hg
  · rintro g g' ⟨L, hL, hg⟩ x - s - e he
    obtain ⟨k, hk, hs⟩ := pred hL
    obtain ⟨e', he', hs'⟩ := (survives_succ.1 hs).2.1 L.length (len hL) s trivial e he
    obtain ⟨M, hM, hLM, hm⟩ := step hL hk he hs'
    exact ⟨e', he', M, hM, (wider hLM hg).update hm x⟩
  · rintro g g' ⟨L, hL, hg⟩ x - s - e' he'
    obtain ⟨k, hk, hs⟩ := pred hL
    obtain ⟨e, he, hs'⟩ := (survives_succ.1 hs).2.2 L.length (len hL) s trivial e' he'
    obtain ⟨M, hM, hLM, hm⟩ := step hL hk he hs'
    exact ⟨e, he, M, hM, (wider hLM hg).update hm x⟩

theorem carries_polarized_iff_bounded {n : ℕ} (hn : (⋃ s, I.dom s).encard ≤ n) (hJ : ∀ s, (J.dom s).Finite) :
    Carries (Polarized A B) I Assign.empty J Assign.empty ↔
      Carries (Bounded {x | x ≤ n} Set.univ (n + 1) A B) I Assign.empty J Assign.empty := by
  refine ⟨fun h φ hφ => h φ hφ.1.1, fun h => ?_⟩
  have hI : ∀ s, (I.dom s).Finite := fun s =>
    (Set.finite_of_encard_le_coe hn).subset (Set.subset_iUnion I.dom s)
  obtain ⟨Z, hZ, h0⟩ := (survives_of_carries hI hJ h).exists_backForth hn
  exact (carries_polarized_iff hI hJ).2 ⟨Z, hZ, h0⟩

/-! ## Sets without relations -/

namespace BareSets

open InfiniteDomains (bare)

variable {F F' : Type} {X : Set ℕ} {W : Set (ℕ × bareSig.sort)} {A B : Set bareSig.rel}

/-- The same variables of `X` have values, and the same pairs of them equal values. -/
def SamePattern (X : Set ℕ) (g : Assign F) (g' : Assign F') : Prop :=
  (∀ x ∈ X, g x = none ↔ g' x = none) ∧ ∀ x ∈ X, ∀ y ∈ X, g x = g y ↔ g' x = g' y

theorem SamePattern.symm {g : Assign F} {g' : Assign F'} (h : SamePattern X g g') : SamePattern X g' g :=
  ⟨fun x hx => (h.1 x hx).symm, fun x hx y hy => (h.2 x hx y hy).symm⟩

theorem SamePattern.atomsPass {g : Assign F} {g' : Assign F'} (h : SamePattern X g g') :
    AtomsPass X A B (bare F) (bare F') g g' where
  pos r := r.elim
  neg r := r.elim
  eq t u ht hu := by
    cases t with
    | const c => simp [sat, Term.eval, bare]
    | var x =>
      cases u with
      | const c => simp [sat, Term.eval, bare]
      | var y =>
        rw [sat_eq_vars, sat_eq_vars, Ne, h.1 x ht, h.2 x ht y hu]

theorem SamePattern.exists_partner {g : Assign F} {g' : Assign F'} (h : SamePattern X g g') (x : ℕ)
    (hF : ∃ e', ∀ y ∈ X \ {x}, g' y ≠ some e') (e : F) :
    ∃ e', SamePattern X (update g x (some e)) (update g' x (some e')) := by
  obtain ⟨e', he'⟩ : ∃ e', ∀ y ∈ X \ {x}, g y = some e ↔ g' y = some e' := by
    by_cases hy : ∃ y ∈ X \ {x}, g y = some e
    · obtain ⟨y, hy, hg⟩ := hy
      obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.1 (mt (h.1 y hy.1).2 (by simp [hg]))
      exact ⟨e', fun z hz => by rw [← hg, ← he']; exact h.2 z hz.1 y hy.1⟩
    · push Not at hy
      obtain ⟨e', he'⟩ := hF
      exact ⟨e', fun y hy' => iff_of_false (hy y hy') (he' y hy')⟩
  refine ⟨e', fun y hy => ?_, fun y hy z hz => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp
    · simpa [update_of_ne hyx] using h.1 y hy
  · by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx; subst hzx; simp
    · subst hyx
      rw [update_self, update_self, update_of_ne hzx, update_of_ne hzx, eq_comm, he' z ⟨hz, hzx⟩, eq_comm]
    · subst hzx
      rw [update_self, update_self, update_of_ne hyx, update_of_ne hyx, he' y ⟨hy, hyx⟩]
    · rw [update_of_ne hyx, update_of_ne hyx, update_of_ne hzx, update_of_ne hzx, h.2 y hy z hz]

/-- The values of the variables of `Y`. -/
def valuesOn (Y : Set ℕ) (g : Assign F) : Set F := {e | ∃ y ∈ Y, g y = some e}

theorem exists_fresh {Y : Set ℕ} {g : Assign F} (h : (valuesOn Y g).encard < ENat.card F) :
    ∃ e, ∀ y ∈ Y, g y ≠ some e := by
  by_contra hn
  push Not at hn
  rw [show valuesOn Y g = Set.univ from Set.eq_univ_of_forall hn, Set.encard_univ] at h
  exact h.false

theorem survives_of_few_variables (hX : X.Finite) (h : X.encard ≤ ENat.card F) (h' : X.encard ≤ ENat.card F') (n : ℕ) :
    Survives X W A B (bare F) (bare F') n Assign.empty Assign.empty :=
  (backForth_sameKinds (c := fun _ : F => ()) (c' := fun _ : F' => ()) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) hX fun _ => by simp [Set.encard_univ, h, h']).survives n
    ⟨fun _ _ => rfl, fun _ _ _ _ => by simp [Assign.empty]⟩

theorem survives_of_few_rounds {n : ℕ} (h : n ≤ ENat.card F) (h' : n ≤ ENat.card F') :
    Survives X W A B (bare F) (bare F') n Assign.empty Assign.empty := by
  have key : ∀ (k m : ℕ) (g : Assign F) (g' : Assign F'), k + m = n → SamePattern X g g' →
      (valuesOn X g).encard ≤ m → (valuesOn X g').encard ≤ m → Survives X W A B (bare F) (bare F') k g g' := by
    have lt {G : Type} {k : Assign G} {i m : ℕ} (hn : i + 1 + m = n) (hG : n ≤ ENat.card G) (x : ℕ)
        (hk : (valuesOn X k).encard ≤ m) : ∃ e, ∀ y ∈ X \ {x}, k y ≠ some e := by
      refine exists_fresh (lt_of_le_of_lt ((Set.encard_le_encard ?_).trans hk) (lt_of_lt_of_le ?_ hG))
      · exact fun e ⟨y, hy, he⟩ => ⟨y, hy.1, he⟩
      · exact_mod_cast (by omega : m < n)
    have next {G : Type} {k : Assign G} {m : ℕ} (x : ℕ) (e : G) (hk : (valuesOn X k).encard ≤ m) :
        (valuesOn X (update k x (some e))).encard ≤ (m + 1 : ℕ) := by
      have : valuesOn X (update k x (some e)) ⊆ insert e (valuesOn X k) := by
        rintro a ⟨y, hy, ha⟩
        by_cases hyx : y = x
        · subst hyx; simp at ha; exact .inl ha.symm
        · rw [update_of_ne hyx] at ha; exact .inr ⟨y, hy, ha⟩
      push_cast
      exact ((Set.encard_le_encard this).trans (Set.encard_insert_le _ _)).trans (by gcongr)
    intro k
    induction k with
    | zero => exact fun _ _ _ _ hp _ _ => survives_zero.2 hp.atomsPass
    | succ k ih =>
      intro m g g' hm hp h1 h2
      refine survives_succ.2 ⟨hp.atomsPass, fun x _ s _ e _ => ?_, fun x _ s _ e _ => ?_⟩
      · obtain ⟨e', he'⟩ := hp.exists_partner x (lt hm h' x h2) e
        exact ⟨e', trivial, ih (m + 1) _ _ (by omega) he' (next x e h1) (next x e' h2)⟩
      · obtain ⟨e', he'⟩ := hp.symm.exists_partner x (lt hm h x h1) e
        exact ⟨e', trivial, ih (m + 1) _ _ (by omega) he'.symm (next x e' h1) (next x e h2)⟩
  have none {G : Type} : valuesOn X (Assign.empty : Assign G) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h⟩ => by cases h
  exact key n 0 _ _ rfl ⟨fun _ _ => by simp [Assign.empty], fun _ _ _ _ => by simp [Assign.empty]⟩ (by simp [none])
    (by simp [none])

theorem bounds_sharp (n : ℕ) :
    (∀ (X : Set ℕ) W, X.encard ≤ n →
      Carries (WithinVars X W Set.univ Set.univ) (bare (Fin n)) Assign.empty (bare (Fin (n + 1))) Assign.empty) ∧
    Carries (Bounded Set.univ Set.univ n Set.univ Set.univ) (bare (Fin n)) Assign.empty (bare (Fin (n + 1)))
      Assign.empty ∧
    ¬ Carries (Bounded {x | x ≤ n} Set.univ (n + 1) Set.univ Set.univ) (bare (Fin n)) Assign.empty (bare (Fin (n + 1)))
      Assign.empty := by
  have c (m : ℕ) : ENat.card (Fin m) = m := by simp
  have le : (n : ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast n.le_succ
  refine ⟨fun X W hX => carries_withinVars_iff_forall.2 fun m => (survives_of_few_variables
    (Set.finite_of_encard_le_coe hX) (hX.trans (c n).ge) (hX.trans (le.trans (c _).ge)) m).carries,
    (survives_of_few_rounds (c n).ge (le.trans (c _).ge)).carries, fun h => ?_⟩
  have h1 := (carries_polarized_iff_bounded
    ((Set.encard_le_encard (Set.subset_univ _)).trans (by rw [Set.encard_univ, c])) fun _ => Set.toFinite _).2 h
  have h2 : Carries Set.univ (bare (Fin (n + 1))) Assign.empty (bare (Fin n)) Assign.empty := fun φ _ =>
    carries_polarized_swap h1 φ ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨f, -, hf⟩ := h2.exists_hom ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩ (fun _ _ => trivial)
    (fun _ _ => trivial) (fun _ => .inl ⟨(), trivial⟩) (N := 0) (fun _ _ => rfl) fun _ _ => rfl
  have := Fintype.card_le_of_injective _ (hf fun _ _ => trivial)
  simp at this

end BareSets

end Cascade.Language
