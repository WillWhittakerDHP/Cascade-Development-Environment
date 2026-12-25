import Cascade.Assembly
import Cascade.Observation
import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations

/-!
# Operations on state descriptions

Three operations on families of local states of one assembly:

* **formation**: `Assembly.join Γ₁ Γ₂ K`, the compatible pairs at one occasion;
* **qualification**: restriction by the outcome of an observation;
* **succession**: the image `PointDetermination.ext step Γ` of a family under a transition relation `step : X → Set X`.

How they interact:

1. Qualification by a product of local observations commutes with formation (`qualify_join_local`).  Qualification by an
   observation of the whole is formation under an added compatibility (`qualify_is_join`); the fibre of the count of
   active channels is not rectangular (`oneActive_not_rect`).
2. Succession commutes with formation for product transitions and free joins (`post_prod`).  A compatibility
   need not survive independent local transitions (`compatibility_not_preserved`).
3. Restricting to a set `L` as a *law* (at every occasion) and as *evidence* (at one occasion) give the same family at
   that occasion.  They give the same family at the next occasion for every starting family exactly when `L` is
   invariant under the transitions (`readings_agree_iff`); for mirroring under independent transitions they differ
   (`law_vs_evidence`).  The law reading is succession under the transitions restricted to `L`
   (`law_is_evidence_under_restricted_step`).
4. `Cascade.Assembly.order_exact_iff` gives the family-level condition for summarizing the parts before forming the
   whole.  It holds when compatibility factors through the summaries (`order_exact_of_factor`).  When C mirrors A it
   holds for the count of A and B (`mirror_family_order_exact`), though compatibility does not factor through the count
   (`mirror_case_not_factor`).
-/

namespace Cascade.State.Operations

open Cascade.Assembly Cascade.Sufficiency

/-! ## 1. Qualification and formation -/

variable {X Y : Type}

theorem qualify_join_local (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) (U : Set X) (V : Set Y) :
    {p | p ∈ join Γ₁ Γ₂ K ∧ p.1 ∈ U ∧ p.2 ∈ V} = join (Γ₁ ∩ U) (Γ₂ ∩ V) K := by
  ext ⟨x, y⟩
  simp only [join, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

theorem qualify_is_join {O : Type} (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop)
    (h : X → Y → O) (v : O) :
    {p | p ∈ join Γ₁ Γ₂ K ∧ h p.1 p.2 = v} = join Γ₁ Γ₂ (fun x y => K x y ∧ h x y = v) := by
  ext ⟨x, y⟩
  simp only [join, Set.mem_ofPred_eq]
  tauto

/-- The number of active channels among two. -/
def countOn (a b : Bool) : Nat := a.toNat + b.toNat

/-- Exactly one channel is active. -/
def oneActive : Set (Bool × Bool) := {p | countOn p.1 p.2 = 1}

theorem oneActive_not_rect : ¬ Rect oneActive := by
  intro h
  have := h (true, false) (by simp [oneActive, countOn]) (false, true) (by simp [oneActive, countOn])
  exact absurd this (by simp [oneActive, countOn])

/-! ## 2. Succession -/

/-- Product transitions. -/
def prodStep (s₁ : X → Set X) (s₂ : Y → Set Y) (p : X × Y) : Set (X × Y) := s₁ p.1 ×ˢ s₂ p.2

theorem post_prod (s₁ : X → Set X) (s₂ : Y → Set Y) (Γ₁ : Set X) (Γ₂ : Set Y) :
    PointDetermination.ext (prodStep s₁ s₂) (Γ₁ ×ˢ Γ₂) =
      PointDetermination.ext s₁ Γ₁ ×ˢ PointDetermination.ext s₂ Γ₂ := by
  ext ⟨x, y⟩
  simp only [PointDetermination.ext, prodStep, Set.mem_ofPred_eq, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hx, hy⟩; exact ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
  · rintro ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩; exact ⟨a, b, ⟨ha, hb⟩, hx, hy⟩

/-- Each channel may stay or switch. -/
def free (_ : Bool) : Set Bool := Set.univ

theorem compatibility_not_preserved :
    (true, true) ∈ PointDetermination.ext (prodStep free free) oneActive ∧ (true, true) ∉ oneActive :=
  ⟨⟨(true, false), by simp [oneActive, countOn], trivial, trivial⟩, by simp [oneActive, countOn]⟩

/-! ## 3. Laws and evidence -/

/-- The next family when `L` is a law: it restricts every occasion. -/
def lawNext (step : X → Set X) (L Γ : Set X) : Set X := PointDetermination.ext step Γ ∩ L

/-- The next family when `L` is evidence at the present occasion: it does not restrict the next one. -/
def evidenceNext (step : X → Set X) (_L Γ : Set X) : Set X := PointDetermination.ext step Γ

theorem readings_agree_iff (step : X → Set X) (L : Set X) :
    (∀ Γ, lawNext step L (Γ ∩ L) = evidenceNext step L (Γ ∩ L)) ↔ ∀ x ∈ L, step x ⊆ L := by
  constructor
  · intro h x hx y hy
    have := h {x}
    have hy' : y ∈ evidenceNext step L ({x} ∩ L) := ⟨x, ⟨rfl, hx⟩, hy⟩
    rw [← this] at hy'
    exact hy'.2
  · intro inv Γ
    ext y
    constructor
    · exact fun h => h.1
    · rintro ⟨x, ⟨_, hx⟩, hy⟩
      exact ⟨⟨x, ⟨‹_›, hx⟩, hy⟩, inv x hx hy⟩

/-- The pairs of a channel A and a channel C that mirrors it. -/
def mirrors : Set (Bool × Bool) := {p | p.2 = p.1}

theorem mirror_not_invariant : ¬ ∀ x ∈ mirrors, prodStep free free x ⊆ mirrors := by
  intro h
  have := h (true, true) rfl (show (true, false) ∈ prodStep free free (true, true) from ⟨trivial, trivial⟩)
  exact absurd this (by simp [mirrors])

theorem law_vs_evidence :
    (∀ p ∈ lawNext (prodStep free free) mirrors (Set.univ ∩ mirrors), p.2 = p.1) ∧
    (true, true) ∈ evidenceNext (prodStep free free) mirrors (Set.univ ∩ mirrors) ∧
    (true, false) ∈ evidenceNext (prodStep free free) mirrors (Set.univ ∩ mirrors) := by
  refine ⟨fun p hp => hp.2, ?_, ?_⟩
  · exact ⟨(true, true), ⟨trivial, rfl⟩, trivial, trivial⟩
  · exact ⟨(true, true), ⟨trivial, rfl⟩, trivial, trivial⟩

theorem law_is_evidence_under_restricted_step (step : X → Set X) (L Γ : Set X) :
    lawNext step L Γ = PointDetermination.ext (fun x => step x ∩ L) Γ := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hy⟩, hL⟩; exact ⟨x, hx, hy, hL⟩
  · rintro ⟨x, hx, hy, hL⟩; exact ⟨⟨x, hx, hy⟩, hL⟩

/-! ## 4. Summarizing the parts before forming the whole -/

/-- The parts are the pair (A, B) and C, and C mirrors A. -/
def mirrorK (x : Bool × Bool) (c : Bool) : Prop := c = x.1

def pairCount (x : Bool × Bool) : Nat := countOn x.1 x.2

/-- Coarse compatibility: the image of the fine one. -/
def coarseK (n : Nat) (c : Bool) : Prop := ∃ x : Bool × Bool, ∃ c₀, pairCount x = n ∧ c₀ = c ∧ mirrorK x c₀

theorem mirror_family_order_exact :
    thenAssemble pairCount id Set.univ Set.univ coarseK ⊆
      assembleThen pairCount id Set.univ Set.univ mirrorK := by
  rw [order_exact_iff]
  rintro x - c - ⟨x₀, c₀, hn, rfl, hk⟩
  exact ⟨x₀, trivial, c₀, trivial, hn, rfl, hk⟩

theorem mirror_case_not_factor :
    ¬ ∃ k : Nat → Bool → Prop, ∀ x c, mirrorK x c ↔ k (pairCount x) c := by
  rintro ⟨k, hk⟩
  have h1 : k 1 true := (hk (true, false) true).1 rfl
  have h2 := (hk (false, true) true).2 (by simpa [pairCount, countOn] using h1)
  exact absurd h2 (by simp [mirrorK])

theorem order_exact_of_factor {X' Y' : Type} {f : X → X'} {g : Y → Y'} {Γ₁ : Set X} {Γ₂ : Set Y}
    {K : X → Y → Prop} {k : X' → Y' → Prop} (hk : ∀ x y, K x y ↔ k (f x) (g y)) :
    thenAssemble f g Γ₁ Γ₂ k ⊆ assembleThen f g Γ₁ Γ₂ K := by
  rw [order_exact_iff]
  intro x hx y hy h
  exact ⟨x, hx, y, hy, rfl, rfl, (hk x y).2 h⟩

end Cascade.State.Operations
