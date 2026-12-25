import CascadeMemory.Matching.CapacitatedCovers
import CascadeMemory.Organization.Correspondence.Wholes
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rectangle-free relations: covers by stars, and Hall's condition

A relation is rectangle-free if it contains no two-by-two rectangle; this is the pair law
(`Organization.Correspondence.Wholes.PairLaw`). Its rectangles are then stars, and a cover with capacities
(`CapacitatedCovers.CapCover`) exists iff every edge can be charged to one of its ends so that each end can hold the
edges charged to it and, if some edge at it is charged to the other end, one thing more (`exists_iff_charging`). The
direction from chargings to covers needs no rectangle-freeness (`exists_of_charging`); the other does
(`Examples.Square.cover_without_charging`).

For a locally finite relation with positive numbers `α`, `β` as capacities at the ends of edges, an end of degree `d`
and capacity `k` can be charged `chargeBound d k` edges, and a cover exists iff every finite set of edges is no larger
than the sum of these bounds over its ends (`exists_iff_hall`).
-/

set_option autoImplicit false

namespace Cascade.Matching.StarCharging

open CapacitatedCovers
open Organization.Correspondence.Wholes (PairLaw)

universe a c x y

variable {A : Type a} {C : Type c} {T : A → C → Prop} {X : A → Type x} {Y : C → Type y}

/-- What the point `a` holds when the edges in `χ` are charged to their left end: these edges, and one more element if
some edge at `a` is not in `χ`. -/
def Load (T χ : A → C → Prop) (a : A) : Type c := {c // T a c ∧ χ a c} ⊕ PLift (∃ c, T a c ∧ ¬ χ a c)

/-- Charging the edges in `χ` to the left and the others to the right loads no point beyond its capacity. -/
def Charging (T : A → C → Prop) (X : A → Type x) (Y : C → Type y) (χ : A → C → Prop) : Prop :=
  (∀ a, Nonempty (Load T χ a ↪ X a)) ∧ ∀ c, Nonempty (Load (fun c a => T a c) (fun c a => ¬ χ a c) c ↪ Y c)

theorem exists_of_charging {χ : A → C → Prop} (h : Charging T X Y χ) : ∃ 𝓡, CapCover T X Y 𝓡 := by
  classical
  refine ⟨_, capCover_of_family (I := A ⊕ C)
    (Sum.elim (fun a => {a' | a' = a ∧ ∃ c, T a c ∧ ¬ χ a c}) fun c => {a | T a c ∧ χ a c})
    (Sum.elim (fun a => {c | T a c ∧ ¬ χ a c}) fun c => {c' | c' = c ∧ ∃ a, T a c ∧ χ a c})
    (fun a c => ?_) (fun a => (h.1 a).map fun e => .trans ⟨?_, ?_⟩ e)
    fun c => (h.2 c).map fun e => .trans ⟨?_, ?_⟩ e⟩
  · constructor
    · intro hT
      by_cases hχ : χ a c
      · exact ⟨.inr c, ⟨hT, hχ⟩, rfl, a, hT, hχ⟩
      · exact ⟨.inl a, ⟨rfl, c, hT, hχ⟩, hT, hχ⟩
    · rintro ⟨a' | c', h1, h2⟩
      · obtain ⟨rfl, -⟩ := h1; exact h2.1
      · obtain ⟨rfl, -⟩ := h2; exact h1.1
  · rintro ⟨a' | c, h⟩
    · exact .inr ⟨by obtain ⟨rfl, h⟩ := h; exact h⟩
    · exact .inl ⟨c, h⟩
  · rintro ⟨a' | c, h⟩ ⟨a'' | c', h'⟩ e
    · obtain ⟨rfl, -⟩ := h; obtain ⟨rfl, -⟩ := h'; rfl
    · cases e
    · cases e
    · cases e; rfl
  · rintro ⟨a | c', h⟩
    · exact .inl ⟨a, h⟩
    · exact .inr ⟨by obtain ⟨rfl, a, h, h'⟩ := h; exact ⟨a, h, not_not.2 h'⟩⟩
  · rintro ⟨a | c', h⟩ ⟨a' | c'', h'⟩ e
    · cases e; rfl
    · cases e
    · cases e
    · obtain ⟨rfl, -⟩ := h; obtain ⟨rfl, -⟩ := h'; rfl

theorem load_embedding_of_injOn {S : Type*} {χ : A → C → Prop} {a : A} (f : {c // T a c} → S)
    (hf : ∀ c c', χ a c.1 → f c = f c' → c = c') : Nonempty (Load T χ a ↪ S) := by
  refine ⟨⟨Sum.elim (fun c => f ⟨c, c.2.1⟩) fun u => f ⟨u.down.choose, u.down.choose_spec.1⟩, ?_⟩⟩
  rintro (⟨c, h⟩ | u) (⟨c', h'⟩ | u') e
  · cases hf _ _ h.2 e; rfl
  · have : c = u'.down.choose := congrArg Subtype.val (hf _ _ h.2 e)
    exact (u'.down.choose_spec.2 (this ▸ h.2)).elim
  · have : c' = u.down.choose := congrArg Subtype.val (hf _ _ h'.2 e.symm)
    exact (u.down.choose_spec.2 (this ▸ h'.2)).elim
  · cases u; cases u'; rfl

theorem not_charged_of_subsingleton {S : Type*} [Subsingleton S] {χ : A → C → Prop} {a : A}
    (h : Nonempty (Load T χ a ↪ S)) {c c' : C} (hc : T a c) (hc' : T a c') (hne : c ≠ c') : ¬ χ a c := by
  obtain ⟨e⟩ := h
  intro hχ
  by_cases hχ' : χ a c'
  · exact hne (congrArg Subtype.val (Sum.inl.inj (e.injective (a₁ := .inl ⟨c, hc, hχ⟩) (a₂ := .inl ⟨c', hc', hχ'⟩)
      (Subsingleton.elim _ _))))
  · cases e.injective (a₁ := .inl ⟨c, hc, hχ⟩) (a₂ := .inr ⟨c', hc', hχ'⟩) (Subsingleton.elim _ _)

theorem exists_iff_charging (hT : PairLaw T) : (∃ 𝓡, CapCover T X Y 𝓡) ↔ ∃ χ, Charging T X Y χ := by
  refine ⟨?_, fun ⟨_, h⟩ => exists_of_charging h⟩
  rintro ⟨𝓡, h⟩
  have hF : ∀ a c, ∃ ρ : Set A × Set C, T a c → ρ ∈ 𝓡 ∧ a ∈ ρ.1 ∧ c ∈ ρ.2 := fun a c => by
    by_cases hc : T a c
    · obtain ⟨ρ, h⟩ := (h.iff a c).1 hc
      exact ⟨ρ, fun _ => h⟩
    · exact ⟨(∅, ∅), fun h => (hc h).elim⟩
  choose F hF using hF
  -- an edge is charged to the left if its rectangle has another left point
  let χ : A → C → Prop := fun a c => ∃ a' ∈ (F a c).1, a' ≠ a
  refine ⟨χ, fun a => (h.left a).elim fun e => ?_, fun c => (h.right c).elim fun e => ?_⟩
  · refine (load_embedding_of_injOn (fun c => (⟨F a c, (hF a c c.2).1, (hF a c c.2).2.1⟩ :
      {ρ // ρ ∈ 𝓡 ∧ a ∈ ρ.1})) ?_).map (·.trans e)
    rintro ⟨c, h1⟩ ⟨c', h2⟩ ⟨a', ha', hne⟩ e
    have e : F a c = F a c' := congrArg Subtype.val e
    have hc' : c' ∈ (F a c).2 := by rw [e]; exact (hF a c' h2).2.2
    have t := fun c'' (hc : c'' ∈ (F a c).2) => (h.iff a' c'').2 ⟨_, (hF a c h1).1, ha', hc⟩
    exact Subtype.ext (hT a a' c c' hne.symm h1 (t c (hF a c h1).2.2) h2 (t c' hc'))
  · refine (load_embedding_of_injOn (T := fun c a => T a c) (fun a => (⟨F a c, (hF a c a.2).1, (hF a c a.2).2.2⟩ :
      {ρ // ρ ∈ 𝓡 ∧ c ∈ ρ.2})) ?_).map (·.trans e)
    rintro ⟨a, h1⟩ ⟨a', h2⟩ hn e
    have e : F a c = F a' c := congrArg Subtype.val e
    have ha' : a' ∈ (F a c).1 := by rw [e]; exact (hF a' c h2).2.1
    exact Subtype.ext (by_contra fun hne => hn ⟨a', ha', fun h => hne h.symm⟩)

/-! ## Numerical capacities -/

/-- The number of edges that can be charged to an end of degree `d` and capacity `k`: all of them if they fit, and
otherwise one less than the capacity. -/
def chargeBound (d k : ℕ) : ℕ := if d ≤ k then d else k - 1

theorem finite_and {S : Type*} {p q : S → Prop} [Finite {s // p s}] : Finite {s // p s ∧ q s} :=
  .of_injective (fun s => (⟨s.1, s.2.1⟩ : {s // p s})) fun _ _ e => Subtype.ext (by simpa using e)

theorem load_embedding_iff {χ : A → C → Prop} {a : A} {k : ℕ} [Finite {c // T a c}] (hk : (∃ c, T a c) → 0 < k) :
    Nonempty (Load T χ a ↪ Fin k) ↔ Nat.card {c // T a c ∧ χ a c} ≤ chargeBound (Nat.card {c // T a c}) k := by
  classical
  have f1 : Finite {c // T a c ∧ χ a c} := finite_and
  have f2 : Finite {c // T a c ∧ ¬ χ a c} := finite_and
  have hd : Nat.card {c // T a c} = Nat.card {c // T a c ∧ χ a c} + Nat.card {c // T a c ∧ ¬ χ a c} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr ⟨fun c => if h : χ a c then .inl ⟨c, c.2, h⟩ else .inr ⟨c, c.2, h⟩,
      Sum.elim (fun c => ⟨c, c.2.1⟩) fun c => ⟨c, c.2.1⟩, fun c => by by_cases h : χ a c <;> simp [h],
      by rintro (c | c) <;> simp [c.2.2]⟩
  have f3 : Finite (PLift (∃ c, T a c ∧ ¬ χ a c)) := .of_injective PLift.down fun _ _ _ => by
    cases ‹PLift _›; rfl
  have : Finite (Load T χ a) := inferInstanceAs (Finite (_ ⊕ _))
  have hl : Nat.card (Load T χ a) = Nat.card {c // T a c ∧ χ a c} + Nat.card (PLift (∃ c, T a c ∧ ¬ χ a c)) :=
    Nat.card_sum
  rw [nonempty_embedding_fin_iff, ENat.card_eq_coe_natCard, Nat.cast_le, hl]
  by_cases hu : ∃ c, T a c ∧ ¬ χ a c
  · have h1 : Nat.card (PLift (∃ c, T a c ∧ ¬ χ a c)) = 1 := by
      have : Unique (PLift (∃ c, T a c ∧ ¬ χ a c)) := ⟨⟨⟨hu⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    have h2 : 0 < Nat.card {c // T a c ∧ ¬ χ a c} := by
      have : Nonempty {c // T a c ∧ ¬ χ a c} := let ⟨c, h⟩ := hu; ⟨⟨c, h⟩⟩
      exact Nat.card_pos
    have := hk (hu.imp fun _ h => h.1)
    unfold chargeBound
    split <;> omega
  · have h1 : Nat.card (PLift (∃ c, T a c ∧ ¬ χ a c)) = 0 := by
      have : IsEmpty (PLift (∃ c, T a c ∧ ¬ χ a c)) := ⟨fun h => hu h.down⟩
      exact Nat.card_of_isEmpty
    have h2 : Nat.card {c // T a c ∧ ¬ χ a c} = 0 := by
      have : IsEmpty {c // T a c ∧ ¬ χ a c} := ⟨fun c => hu ⟨c, c.2⟩⟩
      exact Nat.card_of_isEmpty
    unfold chargeBound
    split <;> omega

/-- The number of edges that can be charged to an end, at capacities `α`, `β`. -/
noncomputable def endBound (T : A → C → Prop) (α : A → ℕ) (β : C → ℕ) : A ⊕ C → ℕ :=
  Sum.elim (fun a => chargeBound (Nat.card {c // T a c}) (α a)) fun c => chargeBound (Nat.card {a // T a c}) (β c)

theorem card_filter_le_iff {E : Type*} {P : E → Prop} [DecidablePred P] [Finite {e // P e}] {n : ℕ} :
    (∀ s : Finset E, (s.filter P).card ≤ n) ↔ Nat.card {e // P e} ≤ n := by
  have := Fintype.ofFinite {e // P e}
  rw [Nat.card_eq_fintype_card]
  constructor
  · intro h
    have := h (Finset.univ.map (Function.Embedding.subtype P))
    rwa [Finset.filter_true_of_mem (by simp), Finset.card_map] at this
  · intro h s
    refine le_trans ?_ h
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun e => (⟨e.1, (Finset.mem_filter.1 e.2).2⟩ : {e // P e}))
      fun e e' h => Subtype.ext (by simpa using h)

theorem exists_iff_hall [DecidableEq A] [DecidableEq C] [∀ a, Finite {c // T a c}] [∀ c, Finite {a // T a c}]
    (hT : PairLaw T) {α : A → ℕ} {β : C → ℕ} (h0 : ∀ a c, T a c → 0 < α a ∧ 0 < β c) :
    (∃ 𝓡, CapCover T (fun a => Fin (α a)) (fun c => Fin (β c)) 𝓡) ↔
      ∀ F : Finset {e : A × C // T e.1 e.2},
        F.card ≤ ∑ v ∈ F.biUnion (fun e => {.inl e.1.1, .inr e.1.2}), endBound T α β v := by
  classical
  rw [exists_iff_charging hT, ← Capacities.capacity_iff_hall]
  have hch : ∀ χ : A → C → Prop, Charging T (fun a => Fin (α a)) (fun c => Fin (β c)) χ ↔
      (∀ a, Nat.card {c // T a c ∧ χ a c} ≤ endBound T α β (.inl a)) ∧
        ∀ c, Nat.card {a // T a c ∧ ¬ χ a c} ≤ endBound T α β (.inr c) := fun χ => and_congr
    (forall_congr' fun a => load_embedding_iff fun ⟨c, h⟩ => (h0 a c h).1)
    (forall_congr' fun c => load_embedding_iff (T := fun c a => T a c) fun ⟨a, h⟩ => (h0 a c h).2)
  simp only [hch]
  -- the edges sent to an end are those at it with the corresponding charge
  have eL : ∀ (f : {e : A × C // T e.1 e.2} → A ⊕ C) (χ : A → C → Prop),
      (∀ e, f e = if χ e.1.1 e.1.2 then .inl e.1.1 else .inr e.1.2) → ∀ a,
      Nonempty ({e // f e = .inl a} ≃ {c // T a c ∧ χ a c}) := fun f χ hf a => ⟨by
    have h : ∀ e, f e = .inl a ↔ e.1.1 = a ∧ χ e.1.1 e.1.2 := fun e => by rw [hf]; split <;> simp_all
    exact ⟨fun e => ⟨e.1.1.2, by
        obtain ⟨⟨_, ht⟩, he⟩ := e
        obtain ⟨rfl, h'⟩ := (h _).1 he
        exact ⟨ht, h'⟩⟩,
      fun c => ⟨⟨(a, c), c.2.1⟩, (h _).2 ⟨rfl, c.2.2⟩⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext ((h e.1).1 e.2).1.symm rfl)), fun c => rfl⟩⟩
  have eR : ∀ (f : {e : A × C // T e.1 e.2} → A ⊕ C) (χ : A → C → Prop),
      (∀ e, f e = if χ e.1.1 e.1.2 then .inl e.1.1 else .inr e.1.2) → ∀ c,
      Nonempty ({e // f e = .inr c} ≃ {a // T a c ∧ ¬ χ a c}) := fun f χ hf c => ⟨by
    have h : ∀ e, f e = .inr c ↔ e.1.2 = c ∧ ¬ χ e.1.1 e.1.2 := fun e => by rw [hf]; split <;> simp_all
    exact ⟨fun e => ⟨e.1.1.1, by
        obtain ⟨⟨_, ht⟩, he⟩ := e
        obtain ⟨rfl, h'⟩ := (h _).1 he
        exact ⟨ht, h'⟩⟩,
      fun a => ⟨⟨(a, c), a.2.1⟩, (h _).2 ⟨rfl, a.2.2⟩⟩,
      fun e => Subtype.ext (Subtype.ext (Prod.ext rfl ((h e.1).1 e.2).1.symm)), fun c => rfl⟩⟩
  have load : ∀ (f : {e : A × C // T e.1 e.2} → A ⊕ C) (χ : A → C → Prop),
      (∀ e, f e = if χ e.1.1 e.1.2 then .inl e.1.1 else .inr e.1.2) →
      ((∀ (s : Finset _) v, (s.filter (f · = v)).card ≤ endBound T α β v) ↔
        (∀ a, Nat.card {c // T a c ∧ χ a c} ≤ endBound T α β (.inl a)) ∧
          ∀ c, Nat.card {a // T a c ∧ ¬ χ a c} ≤ endBound T α β (.inr c)) := by
    intro f χ hf
    rw [forall_comm, Sum.forall]
    refine and_congr (forall_congr' fun a => ?_) (forall_congr' fun c => ?_)
    · obtain ⟨E⟩ := eL f χ hf a
      have : Finite {c // T a c ∧ χ a c} := finite_and
      have := Finite.of_equiv _ E.symm
      rw [card_filter_le_iff, Nat.card_congr E]
    · obtain ⟨E⟩ := eR f χ hf c
      have : Finite {a // T a c ∧ ¬ χ a c} := finite_and
      have := Finite.of_equiv _ E.symm
      rw [card_filter_le_iff, Nat.card_congr E]
  constructor
  · rintro ⟨χ, h⟩
    refine ⟨fun e => if χ e.1.1 e.1.2 then .inl e.1.1 else .inr e.1.2, fun e => ?_, (load _ χ fun _ => rfl).2 h⟩
    by_cases h : χ e.1.1 e.1.2 <;> simp [h]
  · rintro ⟨f, hf, h⟩
    refine ⟨fun a c => ∃ h : T a c, f ⟨(a, c), h⟩ = .inl a, (load f _ fun e => ?_).1 h⟩
    split
    · next h => exact h.2
    · next h' =>
      have := hf e
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun h => h' ⟨e.2, h⟩

namespace Examples.Square

theorem cover_without_charging :
    (∃ 𝓡, CapCover (fun _ _ : Bool => True) (fun _ => Unit) (fun _ => Unit) 𝓡) ∧
      ¬ ∃ χ, Charging (fun _ _ : Bool => True) (fun _ => Unit) (fun _ => Unit) χ := by
  refine ⟨⟨_, capCover_of_family (I := Unit) (fun _ => .univ) (fun _ => .univ) (by simp)
    (fun _ => ⟨fun _ => (), fun _ _ _ => Subtype.ext rfl⟩) fun _ => ⟨fun _ => (), fun _ _ _ => Subtype.ext rfl⟩⟩, ?_⟩
  rintro ⟨χ, h1, h2⟩
  exact not_charged_of_subsingleton (h2 false) (c := false) (c' := true) trivial trivial (by decide)
    (not_charged_of_subsingleton (h1 false) (c' := true) trivial trivial (by decide))

end Examples.Square

end Cascade.Matching.StarCharging
