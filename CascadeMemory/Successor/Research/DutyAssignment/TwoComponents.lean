import Research.DutyAssignment.WeakestRule

/-!
# Duty assignment II: separate local duties for two components (B056, item 2)

Histories `H` with two components' own facts `a : H → X` and `b : H → Y`.  A *separate local
assignment* is a pair `SA : Set X`, `SB : Set Y`: component A is judged on `a h ∈ SA` only,
component B on `b h ∈ SB` only.

Two notions, kept apart:
* `JointlyExact L G a b SA SB` : within `L`, the service succeeds iff both duties are met.
* `JointlySufficient L G a b SA SB` : within `L`, meeting both duties guarantees the service.
* *individually sufficient* (for A): `∀ h ∈ L, a h ∈ SA → h ∈ G`, i.e. `SA ⊆ accepted L G a`
  (item 1); A's duty alone guarantees the service.

Results.
* `separable_iff` : an exact separate assignment exists iff `L ∩ hull2 L G a b ⊆ G`, where
  `hull2` keeps the histories whose `a`-fact is that of some success in `L` and whose `b`-fact is
  that of some (possibly other) success in `L`.  The canonical pair `(a '' (L ∩ G), b '' (L ∩ G))`
  is then exact (`canonical_exact`) and the strictest exact pair (`canonical_least`).
* `conjAccepted_eq_iff` : the conjunction of the two weakest *individually* sufficient rules is
  exact iff each of `a`, `b` alone separates; `separable_of_conjAccepted` (that criterion suffices
  for separability) and `Example.rect_not_conjAccepted` (it is not necessary: `{(true,true)}`).
* `jointlySufficient_of_indivA`, `conjAccepted_sufficient` : individual sufficiency implies joint
  sufficiency; the converse fails (`TwoRoutes`, item 3).
* `product_separable_iff_rect`, `product_separable_iff_mixing` : for `L = univ` on `X × Y`,
  separability is "G is a rectangle `s ×ˢ t`" (the empty set is `∅ ×ˢ ∅`), equivalently
  `(g₁.1, g₂.2) ∈ G` for all `g₁ g₂ ∈ G`.
-/

set_option autoImplicit false

namespace Duty

variable {H X Y : Type*}

/-- Within `L`, the service succeeds exactly when A meets `SA` (judged on `a`) and B meets `SB`
(judged on `b`). -/
def JointlyExact (L G : Set H) (a : H → X) (b : H → Y) (SA : Set X) (SB : Set Y) : Prop :=
  ∀ h ∈ L, h ∈ G ↔ (a h ∈ SA ∧ b h ∈ SB)

/-- Within `L`, A meeting `SA` and B meeting `SB` together guarantee the service. -/
def JointlySufficient (L G : Set H) (a : H → X) (b : H → Y) (SA : Set X) (SB : Set Y) : Prop :=
  ∀ h ∈ L, a h ∈ SA → b h ∈ SB → h ∈ G

/-- The two-window hull of the successes in `L`. -/
def hull2 (L G : Set H) (a : H → X) (b : H → Y) : Set H :=
  {h | a h ∈ a '' (L ∩ G) ∧ b h ∈ b '' (L ∩ G)}

/-- The conjunction of the weakest individually sufficient rules for A and for B, within `L`. -/
def conjAccepted (L G : Set H) (a : H → X) (b : H → Y) : Set H :=
  {h | h ∈ L ∧ a h ∈ accepted L G a ∧ b h ∈ accepted L G b}

theorem subset_hull2 (L G : Set H) (a : H → X) (b : H → Y) : L ∩ G ⊆ hull2 L G a b :=
  fun h hh => ⟨⟨h, hh, rfl⟩, ⟨h, hh, rfl⟩⟩

theorem JointlyExact.sufficient {L G : Set H} {a : H → X} {b : H → Y} {SA : Set X} {SB : Set Y}
    (hE : JointlyExact L G a b SA SB) : JointlySufficient L G a b SA SB :=
  fun h hL ha hb => (hE h hL).2 ⟨ha, hb⟩

/-- Any exact pair contains the canonical pair. -/
theorem canonical_least {L G : Set H} {a : H → X} {b : H → Y} {SA : Set X} {SB : Set Y}
    (hE : JointlyExact L G a b SA SB) : a '' (L ∩ G) ⊆ SA ∧ b '' (L ∩ G) ⊆ SB := by
  constructor
  · rintro _ ⟨g, ⟨hgL, hgG⟩, rfl⟩; exact ((hE g hgL).1 hgG).1
  · rintro _ ⟨g, ⟨hgL, hgG⟩, rfl⟩; exact ((hE g hgL).1 hgG).2

/-- **Separability criterion.** An exact separate assignment exists iff no history of `L` fails
while matching one success on `a` and a success on `b`. -/
theorem separable_iff (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔ L ∩ hull2 L G a b ⊆ G := by
  constructor
  · rintro ⟨SA, SB, hE⟩ h ⟨hL, ha, hb⟩
    obtain ⟨hA, hB⟩ := canonical_least hE
    exact (hE h hL).2 ⟨hA ha, hB hb⟩
  · intro hsub
    exact ⟨a '' (L ∩ G), b '' (L ∩ G), fun h hL =>
      ⟨fun hG => (subset_hull2 L G a b ⟨hL, hG⟩), fun hab => hsub ⟨hL, hab⟩⟩⟩

/-- Separability as hull closure: `L ∩ hull2 = L ∩ G`. -/
theorem separable_iff_eq (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔ L ∩ hull2 L G a b = L ∩ G := by
  rw [separable_iff]
  constructor
  · intro hsub
    exact Set.Subset.antisymm (fun _ hh => ⟨hh.1, hsub hh⟩)
      fun _ hh => ⟨hh.1, subset_hull2 L G a b hh⟩
  · intro he h hh
    rw [he] at hh; exact hh.2

/-- Separability, mixing form. -/
theorem separable_iff_mixing (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔
      ∀ h ∈ L, ∀ g₁ ∈ L ∩ G, ∀ g₂ ∈ L ∩ G, a h = a g₁ → b h = b g₂ → h ∈ G := by
  rw [separable_iff]
  constructor
  · intro hsub h hL g₁ hg₁ g₂ hg₂ ha hb
    exact hsub ⟨hL, ⟨g₁, hg₁, ha.symm⟩, ⟨g₂, hg₂, hb.symm⟩⟩
  · rintro hmix h ⟨hL, ⟨g₁, hg₁, ha⟩, ⟨g₂, hg₂, hb⟩⟩
    exact hmix h hL g₁ hg₁ g₂ hg₂ ha.symm hb.symm

/-- When separable, the canonical pair is exact. -/
theorem canonical_exact {L G : Set H} {a : H → X} {b : H → Y}
    (hsep : L ∩ hull2 L G a b ⊆ G) :
    JointlyExact L G a b (a '' (L ∩ G)) (b '' (L ∩ G)) :=
  fun _ hL => ⟨fun hG => subset_hull2 L G a b ⟨hL, hG⟩, fun hab => hsep ⟨hL, hab⟩⟩

/-! ### Individually sufficient versus jointly exact -/

/-- A's duty alone sufficient (whatever B is assigned) gives joint sufficiency. -/
theorem jointlySufficient_of_indivA {L G : Set H} {a : H → X} (b : H → Y) {SA : Set X}
    (hA : ∀ h ∈ L, a h ∈ SA → h ∈ G) (SB : Set Y) : JointlySufficient L G a b SA SB :=
  fun h hL ha _ => hA h hL ha

/-- The conjunction of the two weakest individually sufficient rules is (jointly) sufficient. -/
theorem conjAccepted_sufficient (L G : Set H) (a : H → X) (b : H → Y) :
    JointlySufficient L G a b (accepted L G a) (accepted L G b) :=
  jointlySufficient_of_indivA b (accepted_sufficient L G a) _

theorem conjAccepted_subset (L G : Set H) (a : H → X) (b : H → Y) :
    conjAccepted L G a b ⊆ L ∩ G :=
  fun h ⟨hL, ha, _⟩ => ⟨hL, accepted_sufficient L G a h hL ha⟩

/-- The conjunction of the two weakest individually sufficient rules passes exactly `L ∩ G` iff
each of `a` and `b` *alone* separates successes from failures in `L`. -/
theorem conjAccepted_eq_iff (L G : Set H) (a : H → X) (b : H → Y) :
    conjAccepted L G a b = L ∩ G ↔
      LawTransport.Descends L a G ∧ LawTransport.Descends L b G := by
  rw [← acceptsAll_iff_separates, ← acceptsAll_iff_separates]
  constructor
  · intro he
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [← he] at hh; exact hh.2.1
    · rw [← he] at hh; exact hh.2.2
  · rintro ⟨hA, hB⟩
    exact Set.Subset.antisymm (conjAccepted_subset L G a b)
      fun h hh => ⟨hh.1, hA h hh, hB h hh⟩

/-- The conjunction-of-individually-weakest criterion suffices for separability. -/
theorem separable_of_conjAccepted {L G : Set H} {a : H → X} {b : H → Y}
    (he : conjAccepted L G a b = L ∩ G) : ∃ SA SB, JointlyExact L G a b SA SB := by
  refine ⟨accepted L G a, accepted L G b, fun h hL => ?_⟩
  constructor
  · intro hG
    have : h ∈ conjAccepted L G a b := he ▸ ⟨hL, hG⟩
    exact this.2
  · intro hab; exact (conjAccepted_subset L G a b ⟨hL, hab⟩).2

/-! ### The product case, `L = univ` -/

/-- On `X × Y` with no existing duties, separability is being a rectangle. -/
theorem product_separable_iff_rect (G : Set (X × Y)) :
    (∃ SA SB, JointlyExact Set.univ G Prod.fst Prod.snd SA SB) ↔ ∃ s t, G = s ×ˢ t := by
  constructor
  · rintro ⟨SA, SB, hE⟩
    exact ⟨SA, SB, Set.ext fun h => hE h trivial⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, t, fun h _ => Iff.rfl⟩

/-- On `X × Y` with no existing duties, separability is closure under mixing coordinates. -/
theorem product_separable_iff_mixing (G : Set (X × Y)) :
    (∃ SA SB, JointlyExact Set.univ G Prod.fst Prod.snd SA SB) ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, (g₁.1, g₂.2) ∈ G := by
  rw [separable_iff_mixing]
  constructor
  · intro hmix g₁ hg₁ g₂ hg₂
    exact hmix (g₁.1, g₂.2) trivial g₁ ⟨trivial, hg₁⟩ g₂ ⟨trivial, hg₂⟩ rfl rfl
  · rintro hmix ⟨x, y⟩ _ g₁ ⟨_, hg₁⟩ g₂ ⟨_, hg₂⟩ ha hb
    simp only at ha hb
    subst ha hb
    exact hmix g₁ hg₁ g₂ hg₂

/-- A rectangle is the product of its projections. -/
theorem rect_iff_eq_prod_images (G : Set (X × Y)) :
    (∃ s t, G = s ×ˢ t) ↔ G = (Prod.fst '' G) ×ˢ (Prod.snd '' G) := by
  rw [← product_separable_iff_rect, separable_iff_eq]
  simp only [Set.univ_inter, hull2]
  exact eq_comm

/-- The empty service is separable (the empty rectangle `∅ ×ˢ ∅`). -/
theorem empty_separable :
    ∃ SA SB, JointlyExact Set.univ (∅ : Set (X × Y)) Prod.fst Prod.snd SA SB :=
  (product_separable_iff_rect _).2 ⟨∅, ∅, (Set.empty_prod).symm⟩

namespace Example

/-- The rectangle `{(true, true)}` on `Bool × Bool`. -/
def Gtt : Set (Bool × Bool) := {h | h.1 = true ∧ h.2 = true}

theorem Gtt_separable : ∃ SA SB, JointlyExact Set.univ Gtt Prod.fst Prod.snd SA SB :=
  ⟨{true}, {true}, fun _ _ => Iff.rfl⟩

/-- No value of A's own bit is accepted on its own: `(true, false)` and `(false, ·)` fail. -/
theorem accepted_fst_empty : accepted Set.univ Gtt Prod.fst = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  have := hv (v, false) trivial rfl
  simp [Gtt] at this

/-- The conjunction of the weakest individually sufficient rules is not exact for the rectangle
`{(true, true)}`: the "individually weakest" criterion is sufficient for separability, not
necessary. -/
theorem rect_not_conjAccepted : conjAccepted Set.univ Gtt Prod.fst Prod.snd ≠ Set.univ ∩ Gtt := by
  intro he
  have : ((true, true) : Bool × Bool) ∈ conjAccepted Set.univ Gtt Prod.fst Prod.snd :=
    he ▸ ⟨trivial, rfl, rfl⟩
  have h2 := this.2.1
  rw [accepted_fst_empty] at h2
  exact h2

end Example

end Duty
