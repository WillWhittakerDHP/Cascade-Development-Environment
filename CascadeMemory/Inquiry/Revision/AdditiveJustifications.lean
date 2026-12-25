import CascadeMemory.Inquiry.Revision.Justification

/-!
# When asserted entries behave as independent premises

The family left by a set of asserted entries is that of a list of premises, one for each entry, for every base and all
contents, iff whatever a set of entries derives is derived by one of them or by none
(`catalogue_iff_derives_singletons`).  Two entries that derive a third only together violate the condition.

Withdrawing an entry leaves the closure as it was iff the remaining entries derive it
(`derives_diff_singleton_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

variable {Tok : Type}

theorem catalogue_iff_derives_singletons (just : Tok → Set (Set Tok)) :
    (∀ (M : Type) (base : Set M) (content : Tok → M → Prop), ∃ (B : Set M) (prem : Tok → M → Prop),
        ∀ E, fam ⟨base, content, just⟩ E = Support.fam B prem E) ↔
      ∀ E t, Derives just E t → Derives just ∅ t ∨ ∃ e ∈ E, Derives just {e} t := by
  constructor
  · intro h E t ht
    let J : JInquiry (Set Tok) Tok := ⟨Set.univ, fun t m => t ∈ m, just⟩
    obtain ⟨B, prem, hB⟩ : ∃ B prem, ∀ E, fam J E = Support.fam B prem E := h (Set Tok) Set.univ fun t m => t ∈ m
    let m : Set Tok := {t | Derives just ∅ t ∨ ∃ e ∈ E, Derives just {e} t}
    have h0 : m ∈ fam J ∅ := ⟨trivial, fun p hp => .inl hp⟩
    rw [hB] at h0
    have hE : m ∈ Support.fam B prem E := by
      refine ⟨h0.1, fun e he => ?_⟩
      have h1 : m ∈ fam J {e} := ⟨trivial, fun p hp => .inr ⟨e, he, hp⟩⟩
      rw [hB] at h1
      exact h1.2 e rfl
    rw [← hB] at hE
    exact hE.2 t ht
  · intro h M base content
    refine ⟨fam ⟨base, content, just⟩ ∅, fun e m => ∀ t, Derives just {e} t → content t m, fun E => ?_⟩
    ext m
    constructor
    · intro hm
      exact ⟨⟨hm.1, fun t ht => hm.2 t (ht.mono (Set.empty_subset _))⟩,
        fun e he t ht => hm.2 t (ht.mono (Set.singleton_subset_iff.2 he))⟩
    · exact fun hm => ⟨hm.1.1, fun t ht => (h E t ht).elim (hm.1.2 t) fun ⟨e, he, h1⟩ => hm.2 e he t h1⟩

theorem derives_diff_singleton_iff (just : Tok → Set (Set Tok)) (E : Set Tok) (e : Tok) :
    (∀ t, Derives just (E \ {e}) t ↔ Derives just E t) ↔ (e ∈ E → Derives just (E \ {e}) e) := by
  constructor
  · exact fun h he => (h e).2 (.asserted he)
  · intro h t
    refine ⟨fun ht => ht.mono Set.sdiff_subset, fun ht => ?_⟩
    induction ht with
    | @asserted t hm =>
      by_cases c : t = e
      · subst c; exact h hm
      · exact .asserted ⟨hm, c⟩
    | derived hA _ ih => exact .derived hA ih

end Cascade.Inquiry.Revision.Justification
