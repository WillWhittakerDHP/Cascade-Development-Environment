import CascadeMemory.Withdrawal.Ledgers.EntryLedgerDepth
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Entry ledgers: future equivalence for the admitted family and for one question

For a case `x`, `blockDocs` is the set of documents in which a content that excludes `x` is accepted, and `blockClauses`
the set of clauses `(content, document)` that exclude `x` and are only recorded.  Under withdrawals and acceptances
these two sets decide the admitted family after every word of at most `h` operations (`fam_upTo_iff`) and after every
word (`fut_fam_iff`), and they decide the field of any one question (`fut_field_iff`).  An accepted entry `(q, d)` makes
no difference to the family exactly when the contents already accepted in the same document `d` jointly entail `q`
(`fut_fam_cons_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {P D X V : Type*} [DecidableEq P] [DecidableEq D] (ext : P → Set X)

open Classical in
/-- The documents in which a content that excludes `x` is accepted. -/
noncomputable def blockDocs (S : State P D) (x : X) : Finset D :=
  SurvivalDepth.blockers (((S.map label).toFinset.filter fun k => status S k.1 k.2 = .accepted).image Prod.swap)
    (fun p x => x ∈ ext p) x

open Classical in
/-- The clauses `(content, document)` that exclude `x` and are only recorded. -/
noncomputable def blockClauses (S : State P D) (x : X) : Finset (P × D) :=
  (S.map label).toFinset.filter fun k => status S k.1 k.2 = .recorded ∧ x ∉ ext k.1

variable {ext}

theorem label_mem_of_ne_absent {S : State P D} {p : P} {d : D} (h : status S p d ≠ .absent) :
    (p, d) ∈ S.map label := by
  rw [Ne, status_eq_absent_iff, not_not] at h
  obtain ⟨b, hb⟩ := h
  exact List.mem_map.2 ⟨_, hb, rfl⟩

theorem mem_blockDocs {S : State P D} {x : X} {d : D} :
    d ∈ blockDocs ext S x ↔ ∃ p, status S p d = .accepted ∧ x ∉ ext p := by
  simp only [blockDocs, SurvivalDepth.blockers, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨⟨k, ⟨-, hk⟩, rfl⟩, hx⟩, rfl⟩
    exact ⟨k.1, hk, hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨(d, p), ⟨⟨(p, d), ⟨label_mem_of_ne_absent (by rw [hp]; decide), hp⟩, rfl⟩, hx⟩, rfl⟩

theorem mem_blockClauses {S : State P D} {x : X} {k : P × D} :
    k ∈ blockClauses ext S x ↔ status S k.1 k.2 = .recorded ∧ x ∉ ext k.1 := by
  simp only [blockClauses, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  exact fun h => label_mem_of_ne_absent (by rw [h.1]; decide)

theorem mem_fam_runOps {S : State P D} {w : List (Op P D)} {x : X} :
    x ∈ fam ext (runOps act S w) ↔ (∀ d ∈ blockDocs ext S x, Op.withdraw d ∈ w) ∧
      ∀ k ∈ blockClauses ext S x, Op.accept k.1 k.2 ∈ w → Op.withdraw k.2 ∈ w := by
  simp only [fam, Set.mem_iInter, mem_inForce_runOps, reach, mem_blockDocs, mem_blockClauses,
    Set.mem_setOf_eq]
  constructor
  · intro H
    exact ⟨fun d ⟨p, hp, hx⟩ => by_contra fun hd => hx (H p ⟨d, hd, .inl hp⟩),
      fun k ⟨hk, hx⟩ ha => by_contra fun hd => hx (H k.1 ⟨k.2, hd, .inr ⟨hk, ha⟩⟩)⟩
  · rintro ⟨h1, h2⟩ p ⟨d, hd, hp | ⟨hp, ha⟩⟩ <;> by_contra hx
    · exact hd (h1 d ⟨p, hp, hx⟩)
    · exact hd (h2 (p, d) ⟨hp, hx⟩ ha)

theorem fam_upTo_side_iff (h : ℕ) (S S' : State P D) (x : X) :
    (∀ w, w.length ≤ h → x ∈ fam ext (runOps act S w) → x ∈ fam ext (runOps act S' w)) ↔
      (blockDocs ext S' x ⊆ blockDocs ext S x ∨ h < (blockDocs ext S x).card) ∧
      ∀ k ∈ blockClauses ext S' x, k ∈ blockClauses ext S x ∨ k.2 ∈ blockDocs ext S x ∨
        h ≤ (blockDocs ext S x).card := by
  simp only [mem_fam_runOps]
  constructor
  · intro H
    constructor
    · refine or_iff_not_imp_right.2 fun hc d hd => ?_
      obtain ⟨w, hl, hW, hA⟩ := exists_word (blockDocs ext S x) (∅ : Finset (P × D))
      exact (hW d).1 ((H w (by simp at hl; omega) ⟨by simp [hW], by simp [hA]⟩).1 d hd)
    · intro k hk
      by_contra! hc
      obtain ⟨w, hl, hW, hA⟩ := exists_word (blockDocs ext S x) {k}
      refine hc.2.1 ((hW _).1 ((H w (by simp at hl; omega) ⟨by simp [hW], fun j hj hjw => ?_⟩).2 k hk
        ((hA k).2 (by simp))))
      exact absurd (Finset.mem_singleton.1 ((hA j).1 hjw) ▸ hj) hc.1
  · rintro ⟨h1, h2⟩ w hw ⟨hB, hC⟩
    constructor
    · intro d hd
      rcases h1 with h1 | h1
      · exact hB d (h1 hd)
      · have := card_add_card_le_length hB (A := ∅) (by simp)
        simp at this; omega
    · intro k hk ha
      rcases h2 k hk with h | h | h
      · exact hC k h ha
      · exact hB _ h
      · have := card_add_card_le_length hB (A := {k}) (by simpa using ha)
        simp at this; omega

theorem fam_upTo_iff (h : ℕ) (S S' : State P D) :
    (∀ w, w.length ≤ h → fam ext (runOps act S w) = fam ext (runOps act S' w)) ↔ ∀ x,
      ((blockDocs ext S' x ⊆ blockDocs ext S x ∨ h < (blockDocs ext S x).card) ∧
        ∀ k ∈ blockClauses ext S' x, k ∈ blockClauses ext S x ∨ k.2 ∈ blockDocs ext S x ∨
          h ≤ (blockDocs ext S x).card) ∧
      ((blockDocs ext S x ⊆ blockDocs ext S' x ∨ h < (blockDocs ext S' x).card) ∧
        ∀ k ∈ blockClauses ext S x, k ∈ blockClauses ext S' x ∨ k.2 ∈ blockDocs ext S' x ∨
          h ≤ (blockDocs ext S' x).card) := by
  simp only [← fam_upTo_side_iff, Set.ext_iff]
  exact ⟨fun H x => ⟨fun w hw => (H w hw x).1, fun w hw => (H w hw x).2⟩,
    fun H w hw x => ⟨(H x).1 w hw, (H x).2 w hw⟩⟩

theorem fut_field_iff (q : X → V) (S S' : State P D) :
    Fut act (fun T => q '' fam ext T) Set.univ S S' ↔ ∀ x,
      (∃ y, q y = q x ∧ blockDocs ext S' y ⊆ blockDocs ext S x ∧
        ∀ k ∈ blockClauses ext S' y, k ∈ blockClauses ext S x ∨ k.2 ∈ blockDocs ext S x) ∧
      (∃ y, q y = q x ∧ blockDocs ext S y ⊆ blockDocs ext S' x ∧
        ∀ k ∈ blockClauses ext S y, k ∈ blockClauses ext S' x ∨ k.2 ∈ blockDocs ext S' x) := by
  have side : ∀ S S' : State P D,
      (∀ w, q '' fam ext (runOps act S w) ⊆ q '' fam ext (runOps act S' w)) ↔
      ∀ x, ∃ y, q y = q x ∧ blockDocs ext S' y ⊆ blockDocs ext S x ∧
        ∀ k ∈ blockClauses ext S' y, k ∈ blockClauses ext S x ∨ k.2 ∈ blockDocs ext S x := by
    intro S S'
    constructor
    · intro H x
      obtain ⟨w, -, hW, hA⟩ := exists_word (blockDocs ext S x)
        ((S'.map label).toFinset \ blockClauses ext S x)
      obtain ⟨y, hy, hq⟩ := H w ⟨x, mem_fam_runOps.2 ⟨by simp [hW], fun k hk ha =>
        absurd hk (Finset.mem_sdiff.1 ((hA k).1 ha)).2⟩, rfl⟩
      obtain ⟨h1, h2⟩ := mem_fam_runOps.1 hy
      refine ⟨y, hq, fun d hd => (hW d).1 (h1 d hd), fun k hk => or_iff_not_imp_left.2 fun hn => ?_⟩
      exact (hW _).1 (h2 k hk ((hA k).2 (Finset.mem_sdiff.2 ⟨List.mem_toFinset.2
        (label_mem_of_ne_absent (by rw [(mem_blockClauses.1 hk).1]; decide)), hn⟩)))
    · rintro H w _ ⟨x, hx, rfl⟩
      obtain ⟨y, hq, h1, h2⟩ := H x
      obtain ⟨hB, hC⟩ := mem_fam_runOps.1 hx
      exact ⟨y, mem_fam_runOps.2 ⟨fun d hd => hB d (h1 hd), fun k hk ha =>
        (h2 k hk).elim (fun h => hC k h ha) (hB _)⟩, hq⟩
  rw [forall_and, ← side, ← side]
  exact ⟨fun H => ⟨fun w => (H w fun _ _ => trivial).le, fun w => (H w fun _ _ => trivial).ge⟩,
    fun H w _ => (H.1 w).antisymm (H.2 w)⟩

theorem fut_fam_iff (S S' : State P D) :
    Fut act (fam ext) Set.univ S S' ↔ ∀ x, blockDocs ext S x = blockDocs ext S' x ∧
      ∀ k : P × D, k.2 ∉ blockDocs ext S x →
        (k ∈ blockClauses ext S x ↔ k ∈ blockClauses ext S' x) := by
  have h := fut_field_iff (ext := ext) (id : X → X) S S'
  simp only [Set.image_id] at h
  simp only [id, exists_eq_left] at h
  refine h.trans (forall_congr' fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have e := h3.antisymm h1
    exact ⟨e, fun k hk => ⟨fun hc => (h4 k hc).resolve_right (e ▸ hk),
      fun hc => (h2 k hc).resolve_right hk⟩⟩
  · rintro ⟨e, H⟩
    rw [← e]
    refine ⟨⟨subset_rfl, fun k hk => ?_⟩, subset_rfl, fun k hk => ?_⟩ <;>
      by_cases hd : k.2 ∈ blockDocs ext S x <;> simp_all

theorem fut_fam_cons_iff (S : State P D) (q : P) (d : D) :
    Fut act (fam ext) Set.univ (⟨q, d, true⟩ :: S) S ↔
      ∀ x, (∀ p, status S p d = .accepted → x ∈ ext p) → x ∈ ext q := by
  have hst : ∀ p e, status (⟨q, d, true⟩ :: S) p e =
      if p = q ∧ e = d then .accepted else status S p e := by
    intro p e; unfold status; by_cases h : p = q ∧ e = d
    · simp [h]
    · simp [h]
  rw [fut_fam_iff]
  refine forall_congr' fun x => ⟨fun H hx => ?_, fun H => ?_⟩
  · by_contra hq
    have : d ∈ blockDocs ext S x := H.1 ▸ mem_blockDocs.2 ⟨q, by simp [hst], hq⟩
    obtain ⟨p, hp, hn⟩ := mem_blockDocs.1 this
    exact hn (hx p hp)
  · have hd : x ∉ ext q → d ∈ blockDocs ext S x := fun hq => by
      by_contra hd
      exact hq (H fun p hp => by_contra fun hn => hd (mem_blockDocs.2 ⟨p, hp, hn⟩))
    have e : blockDocs ext (⟨q, d, true⟩ :: S) x = blockDocs ext S x := by
      ext e
      simp only [mem_blockDocs, hst]
      constructor
      · rintro ⟨p, hp, hn⟩
        split_ifs at hp with hc
        · obtain ⟨rfl, rfl⟩ := hc; exact mem_blockDocs.1 (hd hn)
        · exact ⟨p, hp, hn⟩
      · rintro ⟨p, hp, hn⟩
        exact ⟨p, by simp [hp], hn⟩
    refine ⟨e, fun k hk => ?_⟩
    rw [e] at hk
    simp only [mem_blockClauses, hst]
    split_ifs with hc
    · obtain ⟨h1, h2⟩ := hc
      have : x ∈ ext q := by_contra fun hq => hk (h2 ▸ hd hq)
      simp [h1, this]
    · rfl

end Cascade.Withdrawal.Ledgers.EntryLedger
