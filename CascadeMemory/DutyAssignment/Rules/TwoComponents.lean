import CascadeMemory.DutyAssignment.Rules.WeakestRule
import CascadeMemory.Form.Splits.RivalRoots

/-!
# Separate local duties for two components

Histories `H` with two components' own facts `a : H → X` and `b : H → Y`.  A *separate local assignment* is a pair
`SA : Set X`, `SB : Set Y`: component A is judged on `a h ∈ SA` only, component B on `b h ∈ SB` only.

Three notions:

* `JointlyExact L G a b SA SB`: within `L`, the service succeeds iff both duties are met.
* `JointlySufficient L G a b SA SB`: within `L`, meeting both duties guarantees the service.
* *individually sufficient* (for A): `∀ h ∈ L, a h ∈ SA → h ∈ G`, i.e. `SA ⊆ accepted L G a`
  (`sufficient_iff_subset`); A's duty alone guarantees the service.

Results:

* `separable_iff`: an exact separate assignment exists iff `L ∩ hull a b (L ∩ G) ⊆ G`, where `RivalRoots.hull` keeps the
  histories whose `a`-fact is that of some success in `L` and whose `b`-fact is that of some (possibly other) success
  in `L`.
  The canonical pair `(a '' (L ∩ G), b '' (L ∩ G))` is then exact (`canonical_exact`) and contained in every exact
  pair (`canonical_least`).
* `andRoot_iff_jointlyExact`: for a Boolean verdict, an exact separate assignment for its successes is an AND completion
  along the two views (`RivalRoots.AndRoot`).
* `conjAccepted_eq_iff`: the conjunction of the two weakest *individually* sufficient rules is exact iff each of `a`,
  `b` alone separates.  That is sufficient for separability (`separable_of_conjAccepted`) and not necessary
  (`Examples.TwoComponents.rect_not_conjAccepted`, for `{(true, true)}`).
* `jointlySufficient_iff`: given A's duty, B's weakest duty is the weakest sufficient rule on `b` among the histories
  that meet A's.  A jointly sufficient pair need not contain an individually sufficient duty: for
  `Examples.TwoComponents.Gtt` the pair `({true}, {true})` is exact, while neither duty alone guarantees the service
  (for A, `accepted_fst_empty`; B's case is symmetric).
* `JointlySufficient.rejects_success`: when no pair is jointly exact, every jointly sufficient pair rejects a success.
* `product_separable_iff_rect`, `product_separable_iff_mixing`: for `L = univ` on `X × Y`, separability is "`G` is a
  rectangle `s ×ˢ t`" (the empty set is `∅ ×ˢ ∅`), equivalently `(g₁.1, g₂.2) ∈ G` for all `g₁ g₂ ∈ G`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment

open Form.Splits.RivalRoots (AndRoot andRoot_iff_hull hull subset_hull Yes)

variable {H X Y : Type*}

/-- Within `L`, the service succeeds exactly when A meets `SA` (judged on `a`) and B meets `SB`
(judged on `b`). -/
def JointlyExact (L G : Set H) (a : H → X) (b : H → Y) (SA : Set X) (SB : Set Y) : Prop :=
  ∀ h ∈ L, h ∈ G ↔ (a h ∈ SA ∧ b h ∈ SB)

/-- Within `L`, A meeting `SA` and B meeting `SB` together guarantee the service. -/
def JointlySufficient (L G : Set H) (a : H → X) (b : H → Y) (SA : Set X) (SB : Set Y) : Prop :=
  ∀ h ∈ L, a h ∈ SA → b h ∈ SB → h ∈ G

/-- The conjunction of the weakest individually sufficient rules for A and for B, within `L`. -/
def conjAccepted (L G : Set H) (a : H → X) (b : H → Y) : Set H :=
  {h | h ∈ L ∧ a h ∈ accepted L G a ∧ b h ∈ accepted L G b}

theorem JointlyExact.sufficient {L G : Set H} {a : H → X} {b : H → Y} {SA : Set X} {SB : Set Y}
    (hE : JointlyExact L G a b SA SB) : JointlySufficient L G a b SA SB :=
  fun h hL ha hb => (hE h hL).2 ⟨ha, hb⟩

theorem jointlySufficient_iff (L G : Set H) (a : H → X) (b : H → Y) (SA : Set X) (SB : Set Y) :
    JointlySufficient L G a b SA SB ↔ SB ⊆ accepted (L ∩ a ⁻¹' SA) G b := by
  rw [← sufficient_iff_subset]
  exact ⟨fun h x hx => h x hx.1 hx.2, fun h x hL ha => h x ⟨hL, ha⟩⟩

theorem JointlySufficient.rejects_success {L G : Set H} {a : H → X} {b : H → Y} {SA : Set X} {SB : Set Y}
    (hs : JointlySufficient L G a b SA SB) (hn : ¬ ∃ SA SB, JointlyExact L G a b SA SB) :
    ∃ h ∈ L ∩ G, ¬ (a h ∈ SA ∧ b h ∈ SB) := by
  by_contra! hc
  exact hn ⟨SA, SB, fun h hL => ⟨fun hG => hc h ⟨hL, hG⟩, fun h' => hs h hL h'.1 h'.2⟩⟩

theorem canonical_least {L G : Set H} {a : H → X} {b : H → Y} {SA : Set X} {SB : Set Y}
    (hE : JointlyExact L G a b SA SB) : a '' (L ∩ G) ⊆ SA ∧ b '' (L ∩ G) ⊆ SB := by
  constructor
  · rintro _ ⟨g, ⟨hgL, hgG⟩, rfl⟩; exact ((hE g hgL).1 hgG).1
  · rintro _ ⟨g, ⟨hgL, hgG⟩, rfl⟩; exact ((hE g hgL).1 hgG).2

theorem andRoot_iff_jointlyExact (Γ : Set H) (T : H → Bool) (a : H → X) (b : H → Y) :
    AndRoot a b Γ T ↔ ∃ SA SB, JointlyExact Γ {x | T x = true} a b SA SB := by
  classical
  constructor
  · rintro ⟨f, g, h⟩
    exact ⟨{u | f u = true}, {v | g v = true}, fun x hx => by simp [h x hx]⟩
  · rintro ⟨A, B, h⟩
    exact ⟨fun u => decide (u ∈ A), fun v => decide (v ∈ B), fun x hx => by
      rw [Bool.eq_iff_iff]; simpa using h x hx⟩

theorem separable_iff (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔ L ∩ hull a b (L ∩ G) ⊆ G := by
  classical
  have h := (andRoot_iff_jointlyExact L (fun x => decide (x ∈ G)) a b).symm.trans andRoot_iff_hull
  simp only [Yes, decide_eq_true_eq, Set.ofPred_mem_eq] at h
  exact h.trans ⟨fun h x hx => h x hx.1 hx.2, fun h x hx hh => h ⟨hx, hh⟩⟩

theorem separable_iff_eq (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔ L ∩ hull a b (L ∩ G) = L ∩ G := by
  rw [separable_iff]
  constructor
  · intro hsub
    exact Set.Subset.antisymm (fun _ hh => ⟨hh.1, hsub hh⟩)
      fun _ hh => ⟨hh.1, subset_hull a b _ hh⟩
  · intro he h hh
    rw [he] at hh; exact hh.2

theorem separable_iff_mixing (L G : Set H) (a : H → X) (b : H → Y) :
    (∃ SA SB, JointlyExact L G a b SA SB) ↔
      ∀ h ∈ L, ∀ g₁ ∈ L ∩ G, ∀ g₂ ∈ L ∩ G, a h = a g₁ → b h = b g₂ → h ∈ G := by
  rw [separable_iff]
  constructor
  · intro hsub h hL g₁ hg₁ g₂ hg₂ ha hb
    exact hsub ⟨hL, ⟨g₁, hg₁, ha.symm⟩, ⟨g₂, hg₂, hb.symm⟩⟩
  · rintro hmix h ⟨hL, ⟨g₁, hg₁, ha⟩, ⟨g₂, hg₂, hb⟩⟩
    exact hmix h hL g₁ hg₁ g₂ hg₂ ha.symm hb.symm

theorem canonical_exact {L G : Set H} {a : H → X} {b : H → Y}
    (hsep : L ∩ hull a b (L ∩ G) ⊆ G) :
    JointlyExact L G a b (a '' (L ∩ G)) (b '' (L ∩ G)) :=
  fun _ hL => ⟨fun hG => subset_hull a b _ ⟨hL, hG⟩, fun hab => hsep ⟨hL, hab⟩⟩

/-! ### Individually sufficient versus jointly exact -/

theorem conjAccepted_subset (L G : Set H) (a : H → X) (b : H → Y) :
    conjAccepted L G a b ⊆ L ∩ G :=
  fun h ⟨hL, ha, _⟩ => ⟨hL, accepted_sufficient L G a h hL ha⟩

theorem conjAccepted_eq_iff (L G : Set H) (a : H → X) (b : H → Y) :
    conjAccepted L G a b = L ∩ G ↔
      LawTransport.Descends L a G ∧ LawTransport.Descends L b G := by
  rw [← acceptsAll_iff_descends, ← acceptsAll_iff_descends]
  constructor
  · intro he
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [← he] at hh; exact hh.2.1
    · rw [← he] at hh; exact hh.2.2
  · rintro ⟨hA, hB⟩
    exact Set.Subset.antisymm (conjAccepted_subset L G a b)
      fun h hh => ⟨hh.1, hA h hh, hB h hh⟩

theorem separable_of_conjAccepted {L G : Set H} {a : H → X} {b : H → Y}
    (he : conjAccepted L G a b = L ∩ G) : ∃ SA SB, JointlyExact L G a b SA SB := by
  refine ⟨accepted L G a, accepted L G b, fun h hL => ?_⟩
  constructor
  · intro hG
    have : h ∈ conjAccepted L G a b := he ▸ ⟨hL, hG⟩
    exact this.2
  · intro hab; exact (conjAccepted_subset L G a b ⟨hL, hab⟩).2

/-! ### The product case, `L = univ` -/

theorem product_separable_iff_rect (G : Set (X × Y)) :
    (∃ SA SB, JointlyExact Set.univ G Prod.fst Prod.snd SA SB) ↔ ∃ s t, G = s ×ˢ t := by
  constructor
  · rintro ⟨SA, SB, hE⟩
    exact ⟨SA, SB, Set.ext fun h => hE h trivial⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s, t, fun h _ => Iff.rfl⟩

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

theorem rect_iff_eq_prod_images (G : Set (X × Y)) :
    (∃ s t, G = s ×ˢ t) ↔ G = (Prod.fst '' G) ×ˢ (Prod.snd '' G) := by
  rw [← product_separable_iff_rect, separable_iff_eq]
  simp only [Set.univ_inter, hull]
  exact eq_comm

namespace Examples.TwoComponents

/-- The rectangle `{(true, true)}` on `Bool × Bool`. -/
def Gtt : Set (Bool × Bool) := {h | h.1 = true ∧ h.2 = true}

theorem Gtt_separable : ∃ SA SB, JointlyExact Set.univ Gtt Prod.fst Prod.snd SA SB :=
  ⟨{true}, {true}, fun _ _ => Iff.rfl⟩

theorem accepted_fst_empty : accepted Set.univ Gtt Prod.fst = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  have := hv (v, false) trivial rfl
  simp [Gtt] at this

theorem rect_not_conjAccepted : conjAccepted Set.univ Gtt Prod.fst Prod.snd ≠ Set.univ ∩ Gtt := by
  intro he
  have : ((true, true) : Bool × Bool) ∈ conjAccepted Set.univ Gtt Prod.fst Prod.snd :=
    he ▸ ⟨trivial, rfl, rfl⟩
  have h2 := this.2.1
  rw [accepted_fst_empty] at h2
  exact h2

end Examples.TwoComponents

end Cascade.DutyAssignment
