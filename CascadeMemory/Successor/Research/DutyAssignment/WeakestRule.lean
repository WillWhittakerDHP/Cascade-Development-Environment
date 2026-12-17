import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Common
import Research.LawTransport.Basic

/-!
# Duty assignment I: the weakest sufficient rule judged on recorded facts (B056, item 1)

Histories `H`; `L : Set H` the histories meeting the existing duties; `G : Set H` the histories
where the service succeeds; `p : H → V` the facts on which a proposed additional duty may be judged.

A *`p`-rule* is a set `A : Set V`; a history passes it when `p h ∈ A`.  The rule is *sufficient*
(relative to `L`) when every history of `L` that passes it succeeds.

* `accepted L G p` : the values no failure in `L` takes.
* `accepted_sufficient`, `subset_accepted` : it is sufficient, and it is the weakest sufficient rule.
* `not_mem_accepted` : a single failure in `L` excludes its value.
* `acceptsAll_iff_separates` : it accepts every success in `L` iff `p` separates `L ∩ G` from `L \ G`.
* `passes_eq_iff_separates`, `passes_id`, `passes_indicator` : the passing histories are exactly `L ∩ G`
  iff `p` separates; `p := id` and `p := (· ∈ G)` always separate (renaming the whole).
* `exact_rule_exists_iff` : some `p`-rule decides `G` throughout `L` (`LawTransport.Descends L p G`,
  the one definition of this) iff `p` separates: no success shares its `p`-value with a failure.
* `pullback_mono_of_factor`, `pullback_mono_comp` : finer facts never make the weakest rule stricter.
-/

set_option autoImplicit false

namespace Duty

open LawTransport (Descends)

variable {H V W : Type*}

/-- The values of `p` that no failing history of `L` takes. -/
def accepted (L G : Set H) (p : H → V) : Set V := {v | ∀ h ∈ L, p h = v → h ∈ G}

/-- The histories of `L` that pass the weakest sufficient `p`-rule. -/
def passes (L G : Set H) (p : H → V) : Set H := {h | h ∈ L ∧ p h ∈ accepted L G p}

theorem mem_accepted {L G : Set H} {p : H → V} {v : V} :
    v ∈ accepted L G p ↔ ∀ h ∈ L, p h = v → h ∈ G := Iff.rfl

/-- (1a) The rule `p h ∈ accepted L G p` is sufficient. -/
theorem accepted_sufficient (L G : Set H) (p : H → V) :
    ∀ h ∈ L, p h ∈ accepted L G p → h ∈ G :=
  fun h hL hA => hA h hL rfl

/-- (1b) It is the weakest sufficient `p`-rule: every sufficient rule is contained in it. -/
theorem subset_accepted (L G : Set H) (p : H → V) (A : Set V)
    (hA : ∀ h ∈ L, p h ∈ A → h ∈ G) : A ⊆ accepted L G p := by
  intro v hv h hL hpv
  exact hA h hL (hpv ▸ hv)

/-- (1b') Characterization: a rule is sufficient iff it is contained in `accepted`. -/
theorem sufficient_iff_subset (L G : Set H) (p : H → V) (A : Set V) :
    (∀ h ∈ L, p h ∈ A → h ∈ G) ↔ A ⊆ accepted L G p :=
  ⟨subset_accepted L G p A, fun hA h hL hpA => accepted_sufficient L G p h hL (hA hpA)⟩

/-- (1c) A single failure in `L` excludes its value. -/
theorem not_mem_accepted {L G : Set H} {p : H → V} {h : H} (hL : h ∈ L) (hG : h ∉ G) :
    p h ∉ accepted L G p :=
  fun hA => hG (hA h hL rfl)

/-- Some `p`-rule decides `G` exactly throughout `L` (`LawTransport.Descends L p G`: the law `G`
descends along `p` on the background `L`) iff `p` separates successes from failures within `L`: no
success shares its `p`-value with a failure.  `accepted` is then one such rule. -/
theorem exact_rule_exists_iff (L G : Set H) (p : H → V) :
    Descends L p G ↔ ∀ h ∈ L, ∀ h' ∈ L, p h = p h' → h ∈ G → h' ∈ G := by
  constructor
  · rintro ⟨A, hA⟩ h hL h' hL' hpp hG
    exact (hA h' hL').2 (hpp ▸ (hA h hL).1 hG)
  · intro hsep
    exact ⟨accepted L G p, fun h hL =>
      ⟨fun hG h' hL' hpp => hsep h hL h' hL' hpp.symm hG, accepted_sufficient L G p h hL⟩⟩

/-- (1d) The weakest sufficient rule accepts every success in `L` iff `p` separates. -/
theorem acceptsAll_iff_separates (L G : Set H) (p : H → V) :
    (∀ h ∈ L ∩ G, p h ∈ accepted L G p) ↔ Descends L p G := by
  rw [exact_rule_exists_iff]
  constructor
  · intro hacc h hL h' hL' hpp hG
    exact hacc h ⟨hL, hG⟩ h' hL' hpp.symm
  · rintro hsep h ⟨hL, hG⟩ h' hL' hpp
    exact hsep h hL h' hL' hpp.symm hG

/-- The passing histories always lie in `L ∩ G`. -/
theorem passes_subset (L G : Set H) (p : H → V) : passes L G p ⊆ L ∩ G :=
  fun h ⟨hL, hA⟩ => ⟨hL, accepted_sufficient L G p h hL hA⟩

/-- (1d') The weakest sufficient rule passes exactly `L ∩ G` iff `p` separates. -/
theorem passes_eq_iff_separates (L G : Set H) (p : H → V) :
    passes L G p = L ∩ G ↔ Descends L p G := by
  rw [← acceptsAll_iff_separates]
  constructor
  · intro he h hh
    rw [← he] at hh
    exact hh.2
  · intro hacc
    exact Set.Subset.antisymm (passes_subset L G p) fun h hh => ⟨hh.1, hacc h hh⟩

/-- An injective record separates. -/
theorem separates_of_injective (L G : Set H) {p : H → V} (hp : Function.Injective p) :
    Descends L p G := by
  rw [exact_rule_exists_iff]
  intro h _ h' _ hpp hG
  exact hp hpp ▸ hG

/-- (1e) Renaming the whole: judged on the whole history, the weakest sufficient rule passes
exactly `L ∩ G`. -/
theorem passes_id (L G : Set H) : passes L G id = L ∩ G :=
  (passes_eq_iff_separates L G id).2 (separates_of_injective L G Function.injective_id)

/-- (1e) Renaming the whole, indicator form: judged on the single fact "the service succeeds",
the weakest sufficient rule passes exactly `L ∩ G`. -/
theorem passes_indicator (L G : Set H) : passes L G (fun h => h ∈ G) = L ∩ G := by
  rw [passes_eq_iff_separates, exact_rule_exists_iff]
  intro h _ h' _ hpp hG
  have : (h' ∈ G) = True := hpp.symm.trans (eq_true hG)
  exact of_eq_true this

/-- (1f) Refinement monotonicity, general form: if `q h = q h'` forces `p h = p h'` (`p` is coarser
than `q`), every history passing the weakest `p`-rule passes the weakest `q`-rule. -/
theorem pullback_mono_of_factor (L G : Set H) (p : H → V) (q : H → W)
    (hpq : ∀ h h', q h = q h' → p h = p h') :
    p ⁻¹' accepted L G p ⊆ q ⁻¹' accepted L G q := by
  intro h hA h' hL' hq
  exact hA h' hL' (hpq h' h hq)

/-- (1f) Refinement monotonicity: if `p = f ∘ q`, the weakest `p`-rule pulled back to histories is
contained in the weakest `q`-rule pulled back. -/
theorem pullback_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    (f ∘ q) ⁻¹' accepted L G (f ∘ q) ⊆ q ⁻¹' accepted L G q :=
  pullback_mono_of_factor L G (f ∘ q) q fun _ _ hq => by simp [Function.comp, hq]

/-- (1f) Consequence for passing histories. -/
theorem passes_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    passes L G (f ∘ q) ⊆ passes L G q :=
  fun _ ⟨hL, hA⟩ => ⟨hL, pullback_mono_comp L G q f hA⟩

/-- (B055 bridge, single new bearer) With the existing duties `L` fixed and one new bearer judged on
`p`, a `p`-rule that is *sound* (`L ∩ {p ∈ A} ⊆ G`) and *clears* the successes
(`p '' (L ∩ G) ⊆ A`) exists iff the successes' values are all accepted. -/
theorem exists_sound_clearing_iff (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔
      p '' (L ∩ G) ⊆ accepted L G p := by
  constructor
  · rintro ⟨A, hS, hC⟩
    exact hC.trans (subset_accepted L G p A hS)
  · intro h
    exact ⟨accepted L G p, accepted_sufficient L G p, h⟩

/-- The same condition, as separation. -/
theorem exists_sound_clearing_iff_separates (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔ Descends L p G := by
  rw [exists_sound_clearing_iff, ← acceptsAll_iff_separates]
  constructor
  · intro h g hg; exact h ⟨g, hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩; exact h g hg

/-- The same condition: no failure in `L` shares its `p`-value with a success in `L`. -/
theorem exists_sound_clearing_iff_no_shared (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔
      ∀ h ∈ L, h ∉ G → ∀ g ∈ L ∩ G, p h ≠ p g := by
  rw [exists_sound_clearing_iff_separates, exact_rule_exists_iff]
  constructor
  · intro hs h hL hG g ⟨hgL, hgG⟩ he
    exact hG (hs g hgL h hL he.symm hgG)
  · intro hn g hgL h hL he hgG
    by_contra hG
    exact hn h hL hG g ⟨hgL, hgG⟩ he.symm

/-- Every `p`-rule judges histories with the same record alike (item 5, general form). -/
theorem rule_judges_alike {p : H → V} {h h' : H} (hp : p h = p h') (A : Set V) :
    h ∈ p ⁻¹' A ↔ h' ∈ p ⁻¹' A := by
  simp [Set.mem_preimage, hp]

/-- A duty `D` on histories is a `p`-rule iff it judges histories with the same record alike. -/
theorem isRule_iff (p : H → V) (D : Set H) :
    (∃ A : Set V, D = p ⁻¹' A) ↔ ∀ h h', p h = p h' → (h ∈ D ↔ h' ∈ D) := by
  constructor
  · rintro ⟨A, rfl⟩ h h' hp
    exact rule_judges_alike hp A
  · intro hD
    refine ⟨p '' D, Set.Subset.antisymm (fun h hh => ⟨h, hh, rfl⟩) ?_⟩
    rintro h ⟨h', hh', hp⟩
    exact (hD h' h hp).1 hh'

end Duty
