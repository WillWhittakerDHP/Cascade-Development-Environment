import CascadeMemory.Support.Resolution.Limits.ObstructionCatalogue

set_option autoImplicit false

/-!
# How the premises of an obstruction catalogue are presented

The base of the demand `FixedPresentation.Ro` is not obstruction-complete (`FixedPresentation.some_range_not_complete`),
and for one fixed premise a premise set resolves the demand exactly when it hits every obstruction
(`resolving_presentation_iff_not_complete`).  For demands with overlapping answers, agreement premises exclude the
obstructions exactly when every class of agreeing readings resolves the demand (`agreeExcludes_iff_classes_resolve`).
For some question no premises lifted from situations have the determining sets as their excluding sets
(`no_lifted_premises_determine`).
-/

namespace Cascade.Support.Resolution.Limits.FixedPresentation

open _root_.Inquiry.Resolution Cascade.Support Inquiry.Issues.MentionSome Inquiry.RestrictionFutures

/-- `none` accepts nothing; `some n` accepts the upper bounds of `n`. -/
def Ro : Option ℕ → ℕ → Prop
  | none, _ => False
  | some n, k => n ≤ k

theorem none_obstruction : IsObstruction (mentionSome Ro) {none} := by
  refine ⟨fun ⟨a, ha⟩ => ha none rfl, fun T hT => ?_⟩
  have hTe : T = ∅ := by
    ext m
    refine ⟨fun hm => ?_, fun h => h.elim⟩
    have hmn : m = none := hT.subset hm
    subst hmn
    exact (Set.ssubset_iff_subset_ne.1 hT).2
      (Set.Subset.antisymm hT.subset (Set.singleton_subset_iff.2 hm))
  subst hTe
  exact ⟨0, fun _ h => h.elim⟩

theorem some_range_not_complete : ¬ ObsComplete (mentionSome Ro) Set.univ := by
  intro hc
  have hT : {m : Option ℕ | m ≠ none} ∉ mentionSome Ro := by
    rintro ⟨a, ha⟩
    have := ha (some (a + 1)) (by simp)
    simp [Ro] at this
  obtain ⟨O, hOT, hO⟩ := hc _ (Set.subset_univ _) hT
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hO.1 ⟨0, fun _ h => h.elim⟩
  · obtain ⟨b, hb⟩ := hO.2 _ (Set.sdiff_singleton_ssubset.2 hx)
    obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hx)
    apply hO.1
    refine ⟨max b n, fun m hm => ?_⟩
    by_cases hmx : m = some n
    · subst hmx; exact le_max_right _ _
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hm)
      exact (show k ≤ b from hb (some k) ⟨hm, hmx⟩).trans (le_max_left _ _)

end Cascade.Support.Resolution.Limits.FixedPresentation

namespace Cascade.Support.Resolution.Limits.PremisePresentations

open _root_.Inquiry.Resolution Cascade.Support Inquiry.Issues.MentionSome Inquiry.RestrictionFutures
open Resolution.ObstructionCatalogue Limits.ObstructionCatalogue FixedPresentation

theorem resolving_presentation_iff_not_complete :
    let prem : Unit → Option ℕ → Prop := fun _ m => m = some 0
    (∀ S : Set Unit, fam Set.univ prem S ∈ mentionSome Ro ↔
        ∀ O, O ⊆ Set.univ → IsObstruction (mentionSome Ro) O → ∃ m ∈ O, ∃ p ∈ S, ¬ prem p m) ∧
      fam Set.univ prem {()} ∈ mentionSome Ro ∧ fam Set.univ prem ∅ ∉ mentionSome Ro ∧
      ¬ ObsComplete (mentionSome Ro) Set.univ := by
  intro prem
  have hr {S : Set Unit} (hS : () ∈ S) : fam Set.univ prem S ∈ mentionSome Ro :=
    ⟨0, fun m hm => by rw [show m = some 0 from hm.2 () hS]; exact le_rfl⟩
  refine ⟨fun S => ⟨hits_of_resolves Ro _ prem, fun h => ?_⟩, hr rfl,
    fun ⟨_, ha⟩ => ha none ⟨trivial, nofun⟩, some_range_not_complete⟩
  obtain ⟨_, -, _, hp, -⟩ := h _ (Set.subset_univ _) none_obstruction
  exact hr hp

theorem agreeExcludes_iff_classes_resolve {ι β A : Type} [Nonempty A] {R : (ι → β) → A → Prop}
    {D : Set (ι → β)} (hc : ObsComplete (mentionSome R) D) (J : Set ι) :
    Excludes (Obs (mentionSome R) D) agreePrem (fun _ => ()) Set.univ J ↔
      ∀ c ∈ D, {x | x ∈ D ∧ ∀ i ∈ J, x i = c i} ∈ mentionSome R := by
  constructor
  · intro h c _
    by_contra hn
    obtain ⟨O, hO, hob⟩ := hc {x | x ∈ D ∧ ∀ i ∈ J, x i = c i} (fun _ hx => hx.1) hn
    exact h O ⟨⟨fun _ hx => (hO hx).1, hob⟩, fun i hi x hx y hy =>
      ((hO hx).2 i hi).trans ((hO hy).2 i hi).symm⟩ trivial
  · rintro h O ⟨⟨hOD, hO⟩, hag⟩ -
    obtain ⟨c, hcO⟩ : O.Nonempty := Set.nonempty_iff_ne_empty.2 fun he =>
      hO.1 (he ▸ ⟨Classical.arbitrary A, nofun⟩)
    exact hO.1 (mentionSome_down R _ O (show O ⊆ {x | x ∈ D ∧ ∀ i ∈ J, x i = c i} from fun x hx =>
      ⟨hOD hx, fun i hi => hag i hi x hx c hcO⟩) (h c (hOD hcO)))

theorem no_lifted_premises_determine :
    ∃ (D : Set (Fin 3 → Bool)) (f : (Fin 3 → Bool) → Bool), ∀ prem : Fin 3 → (Fin 3 → Bool) → Prop,
      ¬ ∀ J, Excludes (Obs (mentionSome (fun x b => f x = b)) D) (obsPrem prem) (fun _ => ()) Set.univ J ↔
        Support.Relevance.Determines D f J := by
  let v (a b c : Bool) : Fin 3 → Bool := ![a, b, c]
  let f : (Fin 3 → Bool) → Bool := fun x => x 0 && x 1 == x 2
  let D : Set (Fin 3 → Bool) := {v true false false, v true true true, v true true false,
    v false false false}
  refine ⟨D, f, fun prem h => ?_⟩
  simp only [graph_obsExcludes_iff] at h
  -- Dropping `i` leaves two readings with different answers, so one with each answer.
  have key (b : Bool) (i : Fin 3) : ∃ x ∈ D, f x = b ∧ ∀ j ≠ i, prem j x := by
    have hn : ¬ Support.Relevance.Determines D f {j | j ≠ i} := by
      simp only [Support.Relevance.Determines, D]
      fin_cases i <;> simp [Fin.forall_fin_succ, f, v]
    rw [← h] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    by_cases hb : f x = b
    · exact ⟨x, hx.1, hb, hx.2⟩
    · exact ⟨y, hy.1, by cases b <;> cases hf : f x <;> cases hg : f y <;> simp_all, hy.2⟩
  -- Only two readings have a given answer, so one serves for two values of `i`.
  have all (b : Bool) : ∃ x ∈ D, f x = b ∧ ∀ j, prem j x := by
    choose x hx hf hp using key b
    obtain ⟨i, j, hij, he⟩ : ∃ i j, i ≠ j ∧ x i = x j := by
      have two : ∃ s t, ∀ i, x i = s ∨ x i = t := by
        cases b
        · refine ⟨v true true false, v false false false, fun i => ?_⟩
          have hb := hf i
          rcases hx i with e | e | e | e <;> rw [e] at hb ⊢ <;> simp [f, v] at hb ⊢
        · refine ⟨v true false false, v true true true, fun i => ?_⟩
          have hb := hf i
          rcases hx i with e | e | e | e <;> rw [e] at hb ⊢ <;> simp [f, v] at hb ⊢
      obtain ⟨s, t, hst⟩ := two
      have h0 := hst 0; have h1 := hst 1; have h2 := hst 2
      by_contra! hne
      have := hne 0 1 (by decide); have := hne 0 2 (by decide); have := hne 1 2 (by decide)
      grind
    refine ⟨x i, hx i, hf i, fun k => ?_⟩
    by_cases hk : k = i
    · exact he ▸ hp j k (hk ▸ hij)
    · exact hp i k hk
  obtain ⟨x, hx, hfx, hpx⟩ := all true
  obtain ⟨y, hy, hfy, hpy⟩ := all false
  have := (h Set.univ).2 (fun a _ b _ hab => by rw [funext fun i => hab i trivial])
    x ⟨hx, fun j _ => hpx j⟩ y ⟨hy, fun j _ => hpy j⟩
  simp [hfx, hfy] at this

end Cascade.Support.Resolution.Limits.PremisePresentations
