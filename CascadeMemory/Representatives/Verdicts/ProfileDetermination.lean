import CascadeMemory.Representatives.Verdicts.Limits

/-!
# What the profile of a family determines

The profile of a family on `Qs` says which questions of `Qs` are possible in it.  Over all families it determines
possibility of `p` iff `p` is a union of questions of `Qs` (`Limits.determined_iff`).

* Over a class of families closed under adding a situation all of whose questions are already possible, it does iff `p`
  is possible in every family of the class to which a `p`-situation can be so added (`determined_on_iff`).  Finite
  families (`determined_on_finite_iff`), families with a deciding member (`determined_on_member_decided_iff`) and
  pairwise directed families (`PairDirected.insert`) form such classes.
* The profile of the family restricted by a sequence of questions from `E` is a function of the profile, for every
  sequence, iff it is for each question of `E` alone (`serves_words_iff`, `Limits.serves_restriction_iff`).
* The dual profile, which questions of `Qs` hold throughout the family, determines whether `p` does iff `p` is an
  intersection of questions of `Qs` (`necessity_determined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Representatives

open RankedRuns.Field (lawPossible)

variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q}

theorem determined_on_iff {F : Set (Set M)}
    (hF : ∀ Γ ∈ F, ∀ x, (∀ q ∈ Qs, sat x q → Poss sat Γ q) → insert x Γ ∈ F) (p : M → Prop) :
    (∀ Γ ∈ F, ∀ Γ' ∈ F, (∀ q ∈ Qs, (Poss sat Γ q ↔ Poss sat Γ' q)) → (lawPossible Γ p ↔ lawPossible Γ' p)) ↔
      ∀ Γ ∈ F, ∀ x, p x → (∀ q ∈ Qs, sat x q → Poss sat Γ q) → lawPossible Γ p := by
  constructor
  · refine fun h Γ hΓ x hx hq => (h Γ hΓ _ (hF Γ hΓ x hq) fun q hqs => ?_).2 ⟨x, .inl rfl, hx⟩
    refine ⟨fun ⟨y, hy, hs⟩ => ⟨y, .inr hy, hs⟩, ?_⟩
    rintro ⟨y, rfl | hy, hs⟩
    exacts [hq q hqs hs, ⟨y, hy, hs⟩]
  · exact fun h Γ hΓ Γ' hΓ' he =>
      ⟨fun ⟨x, hx, hp⟩ => h Γ' hΓ' x hp fun q hq hs => (he q hq).1 ⟨x, hx, hs⟩,
        fun ⟨x, hx, hp⟩ => h Γ hΓ x hp fun q hq hs => (he q hq).2 ⟨x, hx, hs⟩⟩

theorem determined_on_finite_iff (p : M → Prop) :
    (∀ Γ : Set M, Γ.Finite → ∀ Γ' : Set M, Γ'.Finite → (∀ q ∈ Qs, (Poss sat Γ q ↔ Poss sat Γ' q)) →
        (lawPossible Γ p ↔ lawPossible Γ' p)) ↔
      ∀ x, p x → ∀ S : Set M, S.Finite → (∀ y ∈ S, ¬ p y) → ∃ q ∈ Qs, sat x q ∧ ∀ y ∈ S, ¬ sat y q := by
  refine (determined_on_iff (F := {Γ | Γ.Finite}) (fun Γ hΓ x _ => Set.Finite.insert x hΓ) p).trans ⟨?_, ?_⟩
  · intro h x hx S hS hp
    by_contra! hc
    obtain ⟨y, hy, hpy⟩ := h S hS x hx hc
    exact hp y hy hpy
  · intro h Γ hΓ x hx hq
    by_contra hc
    obtain ⟨q, hqs, hs, hn⟩ := h x hx Γ hΓ fun y hy hp => hc ⟨y, hy, hp⟩
    obtain ⟨y, hy, hys⟩ := hq q hqs hs
    exact hn y hy hys

theorem determined_on_member_decided_iff (p : M → Prop) :
    (∀ Γ : Set M, (∃ t ∈ Γ, Decides sat Γ Qs (sat t)) → ∀ Γ' : Set M, (∃ t ∈ Γ', Decides sat Γ' Qs (sat t)) →
        (∀ q ∈ Qs, (Poss sat Γ q ↔ Poss sat Γ' q)) → (lawPossible Γ p ↔ lawPossible Γ' p)) ↔
      ∀ x t, p x → (∀ q ∈ Qs, sat x q → sat t q) → p t := by
  refine (determined_on_iff (F := {Γ | ∃ t ∈ Γ, Decides sat Γ Qs (sat t)}) ?_ p).trans ⟨?_, ?_⟩
  · rintro Γ ⟨t, ht, hd⟩ x hx
    have ht' := Set.mem_insert_of_mem x ht
    refine ⟨t, ht', (member_decides_iff ht').2 ?_⟩
    rintro y (rfl | hy) q hq hs
    exacts [(hd q hq).1 (hx q hq hs), (hd q hq).1 ⟨y, hy, hs⟩]
  · intro h x t hx hq
    obtain ⟨_, rfl, hp⟩ := h {t} ⟨t, rfl, (member_decides_iff rfl).2 (by rintro _ rfl _ _ h; exact h)⟩ x hx
      fun q hqs hs => ⟨t, rfl, hq q hqs hs⟩
    exact hp
  · exact fun h Γ ⟨t, ht, hd⟩ x hx hq => ⟨t, ht, h x t hx fun q hqs hs => (hd q hqs).1 (hq q hqs hs)⟩

theorem PairDirected.insert {Γ : Set M} (h : PairDirected sat Γ Qs) {x : M}
    (hx : ∀ q ∈ Qs, sat x q → Poss sat Γ q) : PairDirected sat (insert x Γ) Qs := by
  have old : ∀ q ∈ Qs, Poss sat (Insert.insert x Γ) q → Poss sat Γ q := by
    rintro q hq ⟨y, rfl | hy, hs⟩
    exacts [hx q hq hs, ⟨y, hy, hs⟩]
  exact fun q hq r hr h1 h2 => (h q hq r hr (old q hq h1) (old r hr h2)).imp fun _ hy => ⟨.inr hy.1, hy.2⟩

theorem serves_words_iff (E : Set Q) :
    (∀ w : List Q, (∀ e ∈ w, e ∈ E) → ∀ Γ Γ' : Set M, (∀ q ∈ Qs, (Poss sat Γ q ↔ Poss sat Γ' q)) →
        ∀ q ∈ Qs, (Poss sat (Γ ∩ {x | ∀ e ∈ w, sat x e}) q ↔ Poss sat (Γ' ∩ {x | ∀ e ∈ w, sat x e}) q)) ↔
      ∀ e ∈ E, ∀ q ∈ Qs, ∀ x, sat x e ∧ sat x q → ∃ q' ∈ Qs, sat x q' ∧ ∀ y, sat y q' → sat y e ∧ sat y q := by
  simp only [← Limits.serves_restriction_iff]
  refine ⟨fun h e he => by simpa using h [e] (by simpa using he), fun h w => ?_⟩
  induction w with
  | nil => simp
  | cons e w ih =>
    intro hw Γ Γ' hΓ
    have := ih (fun e' he' => hw e' (.tail _ he')) _ _ (h e (hw e (.head _)) Γ Γ' hΓ)
    simpa only [List.forall_mem_cons, Set.inter_assoc, ← Set.setOf_and] using this

theorem necessity_determined_iff (p : M → Prop) :
    (∀ Γ Γ' : Set M, (∀ q ∈ Qs, ((∀ x ∈ Γ, sat x q) ↔ ∀ x ∈ Γ', sat x q)) → ((∀ x ∈ Γ, p x) ↔ ∀ x ∈ Γ', p x)) ↔
      ∀ x, ¬ p x → ∃ q ∈ Qs, ¬ sat x q ∧ ∀ y, p y → sat y q := by
  have key (Γ : Set M) (r : M → Prop) : (∀ x ∈ Γ, r x) ↔ ¬ ∃ x ∈ Γ, ¬ r x := by simp
  simp only [key, not_iff_not]
  exact (Limits.determined_iff (fun x q => ¬ sat x q) Qs (¬ p ·)).trans (by simp only [not_imp_not])

end Cascade.Representatives
