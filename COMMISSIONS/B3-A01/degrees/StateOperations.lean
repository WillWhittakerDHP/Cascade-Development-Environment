import Cascade.Assembly
import Cascade.Observation

/-!
# Operations on state descriptions (Phase A, downstream of locked N-r2)

Three operations on families of local states of one assembly:

* **formation** — N's `Assembly.join Γ₁ Γ₂ K`, the compatible pairs at one occasion;
* **qualification** — restriction by the outcome of an observation;
* **succession** — the image of a family under a transition relation `step : X → Set X`.

Laws tested:

1. Qualification by a product of local observations commutes with formation. A whole-level
   observation does not: its fibre is not rectangular, so it creates a joint constraint.
2. Succession commutes with formation for product transitions and free joins. A compatibility
   need not survive independent local transitions.
3. **Law versus evidence.** Restricting to a set `L` as a *law* (at every occasion) and as
   *evidence* (at one occasion) give the same family at that occasion. They give the same
   family at the next occasion for every starting family exactly when `L` is invariant under
   the transitions.
4. **Summarizing the parts.** Book II's `order_exact_iff` gives the family-level condition for
   summarizing before forming. On the three-channel mirroring law it holds at the family level
   while the per-case version fails.
-/

namespace CascadeResearch.StateOps

open Cascade.Assembly

/-! ## 1. Qualification and formation -/

variable {X Y : Type}

/-- Qualification by two local observations commutes with formation, for any compatibility. -/
theorem qualify_join_local (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) (U : Set X) (V : Set Y) :
    {p | p ∈ join Γ₁ Γ₂ K ∧ p.1 ∈ U ∧ p.2 ∈ V} = join (Γ₁ ∩ U) (Γ₂ ∩ V) K := by
  ext ⟨x, y⟩
  simp only [join, Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

/-- Qualification by an arbitrary whole-level observation is always formation under an added
compatibility. A family at one occasion cannot tell such evidence from an organizational law. -/
theorem qualify_is_join {O : Type} (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop)
    (h : X → Y → O) (v : O) :
    {p | p ∈ join Γ₁ Γ₂ K ∧ h p.1 p.2 = v} = join Γ₁ Γ₂ (fun x y => K x y ∧ h x y = v) := by
  ext ⟨x, y⟩
  simp only [join, Set.mem_ofPred_eq]
  tauto

/-- Two binary channels. -/
def countOn (a b : Bool) : Nat := a.toNat + b.toNat

/-- Exactly one channel active: the fibre of a whole-level count sensor. -/
def oneActive : Set (Bool × Bool) := {p | countOn p.1 p.2 = 1}

/-- The fibre of the count observation is not rectangular: free local families qualified by a
whole-level reading acquire a joint constraint. -/
theorem oneActive_not_rect : ¬ Rect oneActive := by
  intro h
  have := h (true, false) (by simp [oneActive, countOn]) (false, true) (by simp [oneActive, countOn])
  exact absurd this (by simp [oneActive, countOn])

/-! ## 2. Succession -/

/-- The successors of a family. -/
def post (step : X → Set X) (Γ : Set X) : Set X := {y | ∃ x ∈ Γ, y ∈ step x}

/-- Product transitions. -/
def prodStep (s₁ : X → Set X) (s₂ : Y → Set Y) (p : X × Y) : Set (X × Y) := s₁ p.1 ×ˢ s₂ p.2

/-- Succession commutes with free formation for product transitions. -/
theorem post_prod (s₁ : X → Set X) (s₂ : Y → Set Y) (Γ₁ : Set X) (Γ₂ : Set Y) :
    post (prodStep s₁ s₂) (Γ₁ ×ˢ Γ₂) = post s₁ Γ₁ ×ˢ post s₂ Γ₂ := by
  ext ⟨x, y⟩
  simp only [post, prodStep, Set.mem_ofPred_eq, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hx, hy⟩; exact ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
  · rintro ⟨⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩; exact ⟨a, b, ⟨ha, hb⟩, hx, hy⟩

/-- Each channel may stay or switch. -/
def free (_ : Bool) : Set Bool := Set.univ

/-- A compatible join need not survive independent local transitions: starting from exactly one
active channel, the next occasion admits both channels active. -/
theorem compatibility_not_preserved :
    (true, true) ∈ post (prodStep free free) oneActive ∧ (true, true) ∉ oneActive :=
  ⟨⟨(true, false), by simp [oneActive, countOn], trivial, trivial⟩, by simp [oneActive, countOn]⟩

/-! ## 3. A law of the whole versus evidence at an occasion -/

/-- With `L` read as a law, it restricts every occasion. -/
def lawNext (step : X → Set X) (L Γ : Set X) : Set X := post step Γ ∩ L

/-- With `L` read as evidence at the present occasion, it restricts that occasion only. -/
def evidenceNext (step : X → Set X) (_L Γ : Set X) : Set X := post step Γ

/-- At the present occasion the two readings admit the same family `Γ ∩ L`. They admit the same
family at the next occasion for **every** starting family exactly when `L` is invariant. -/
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

/-- Channel A and a channel C whose design says it mirrors A. -/
def mirrors : Set (Bool × Bool) := {p | p.2 = p.1}

/-- Independent local transitions do not preserve the mirroring. -/
theorem mirror_not_invariant : ¬ ∀ x ∈ mirrors, prodStep free free x ⊆ mirrors := by
  intro h
  have := h (true, true) rfl (show (true, false) ∈ prodStep free free (true, true) from ⟨trivial, trivial⟩)
  exact absurd this (by simp [mirrors])

/-- C follows A: whatever A becomes, C takes the same value. -/
def follows (_ : Bool × Bool) : Set (Bool × Bool) := mirrors

theorem mirror_invariant_when_coupled : ∀ x ∈ mirrors, follows x ⊆ mirrors :=
  fun _ _ _ h => h

/-- **The separating witness.** Start from the full family. Under independent transitions the
question "does C equal A at the next occasion?" is determined yes when mirroring is a law and
open when the same restriction was evidence at the present occasion. -/
theorem law_vs_evidence :
    (∀ p ∈ lawNext (prodStep free free) mirrors (Set.univ ∩ mirrors), p.2 = p.1) ∧
    (true, true) ∈ evidenceNext (prodStep free free) mirrors (Set.univ ∩ mirrors) ∧
    (true, false) ∈ evidenceNext (prodStep free free) mirrors (Set.univ ∩ mirrors) := by
  refine ⟨fun p hp => hp.2, ?_, ?_⟩
  · exact ⟨(true, true), ⟨trivial, rfl⟩, trivial, trivial⟩
  · exact ⟨(true, true), ⟨trivial, rfl⟩, trivial, trivial⟩

/-- **A law is evidence under a restricted dynamics** (contributed by the critic). Reading `L` as
a law is the same as reading the present restriction as evidence and replacing each transition
by its part inside `L`. The distinction is therefore carried by the supplied transitions. -/
theorem law_is_evidence_under_restricted_step (step : X → Set X) (L Γ : Set X) :
    lawNext step L Γ = post (fun x => step x ∩ L) Γ := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hy⟩, hL⟩; exact ⟨x, hx, hy, hL⟩
  · rintro ⟨x, hx, hy, hL⟩; exact ⟨⟨x, hx, hy⟩, hL⟩

/-- The law reading in `law_vs_evidence` is not determined vacuously. -/
theorem law_nonempty : (true, true) ∈ lawNext (prodStep free free) mirrors (Set.univ ∩ mirrors) :=
  ⟨⟨(true, true), ⟨trivial, rfl⟩, trivial, trivial⟩, rfl⟩

/-- A design requirement read normatively restricts nothing; conformance is a question. At the
present occasion the requirement leaves the family full while either other reading excludes
the nonconforming cases. -/
theorem requirement_restricts_nothing :
    (true, false) ∈ (Set.univ : Set (Bool × Bool)) ∧ (true, false) ∉ (Set.univ ∩ mirrors) :=
  ⟨trivial, fun h => absurd h.2 (by simp [mirrors])⟩

/-! ## 4. Summarizing the parts before forming the whole -/

/-- The three-channel case: parts are the pair (A, B) and C; C mirrors A. The pair is summarized
by its count, C by itself. -/
def mirrorK (x : Bool × Bool) (c : Bool) : Prop := c = x.1

def pairCount (x : Bool × Bool) : Nat := countOn x.1 x.2

/-- Coarse compatibility: the image of the fine one. -/
def coarseK (n : Nat) (c : Bool) : Prop := ∃ x : Bool × Bool, ∃ c₀, pairCount x = n ∧ c₀ = c ∧ mirrorK x c₀

/-- **Family level.** Summarizing before forming gives exactly the same family as forming before
summarizing (Book II's back condition holds). -/
theorem mirror_family_order_exact :
    thenAssemble pairCount id Set.univ Set.univ coarseK ⊆
      assembleThen pairCount id Set.univ Set.univ mirrorK := by
  rw [order_exact_iff]
  rintro x - c - ⟨x₀, c₀, hn, rfl, hk⟩
  exact ⟨x₀, trivial, c₀, trivial, hn, rfl, hk⟩

/-- **Per case.** Whether a particular pair composes with a particular value of C does not factor
through the count. -/
theorem mirror_case_not_factor :
    ¬ ∃ k : Nat → Bool → Prop, ∀ x c, mirrorK x c ↔ k (pairCount x) c := by
  rintro ⟨k, hk⟩
  have h1 : k 1 true := (hk (true, false) true).1 rfl
  have h2 := (hk (false, true) true).2 (by simpa [pairCount, countOn] using h1)
  exact absurd h2 (by simp [mirrorK])

/-- If the fine compatibility factors through the summaries, the family-level order condition
holds with the same witnesses. -/
theorem order_exact_of_factor {X' Y' : Type} {f : X → X'} {g : Y → Y'} {Γ₁ : Set X} {Γ₂ : Set Y}
    {K : X → Y → Prop} {k : X' → Y' → Prop} (hk : ∀ x y, K x y ↔ k (f x) (g y)) :
    thenAssemble f g Γ₁ Γ₂ k ⊆ assembleThen f g Γ₁ Γ₂ K := by
  rw [order_exact_iff]
  intro x hx y hy h
  exact ⟨x, hx, y, hy, rfl, rfl, (hk x y).2 h⟩

end CascadeResearch.StateOps
