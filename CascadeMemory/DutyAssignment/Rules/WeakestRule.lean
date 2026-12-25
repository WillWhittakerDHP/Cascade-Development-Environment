import Mathlib.Data.Set.Prod
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Common
import CascadeMemory.LawTransport.Descent.Algebra
import CascadeMemory.LawTransport.Descent.PipesOutlets

/-!
# The weakest sufficient rule judged on recorded facts

Histories `H`; `L : Set H` the histories meeting the existing duties; `G : Set H` the histories where the service
succeeds; `p : H → V` the facts on which a proposed additional duty may be judged.

A *`p`-rule* is a set `A : Set V`; a history passes it when `p h ∈ A`.  The rule is *sufficient* (relative to `L`) when
every history of `L` that passes it succeeds.  Some `p`-rule decides `G` exactly throughout `L` when
`LawTransport.Descends L p G`; by `LawTransport.descends_iff_fibre` this holds iff `p` *separates* `L ∩ G` from `L \
G`: no success in `L` shares its `p`-value with a failure in `L`.

* `accepted L G p`: the values no failure in `L` takes.
* `accepted_sufficient`, `sufficient_iff_subset`: it is sufficient, and a rule is sufficient iff it is contained in it,
  so it is the weakest sufficient rule.
* `acceptsAll_iff_descends`: it accepts every success in `L` iff `p` separates.
* `passes_eq_iff_descends`, `passes_id`, `passes_indicator`: the passing histories are exactly `L ∩ G` iff `p`
  separates; `p := id` and `p := (· ∈ G)` always separate.
* `pullback_mono_of_factor`, `pullback_mono_comp`: the weakest rule on finer facts accepts every history that the
  weakest rule on coarser facts accepts.
* `exists_sound_clearing_iff_no_shared`: a rule that is sound (`L ∩ {p ∈ A} ⊆ G`) and clears a set `G₀` (`p '' G₀ ⊆
  A`) exists iff no failure in `L` shares its `p`-value with a history of `G₀`.  For the successes, `G₀ = L ∩ G`, this
  says that `p` separates (`exists_sound_clearing_iff_descends`).
* `rule_judges_alike`, `isRule_iff`: a duty is a `p`-rule iff it judges histories with the same `p`-value alike.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment

open LawTransport (Descends)

variable {H V W : Type*}

/-- The values of `p` that no failing history of `L` takes. -/
def accepted (L G : Set H) (p : H → V) : Set V := {v | ∀ h ∈ L, p h = v → h ∈ G}

/-- The histories of `L` that pass the weakest sufficient `p`-rule. -/
def passes (L G : Set H) (p : H → V) : Set H := {h | h ∈ L ∧ p h ∈ accepted L G p}

theorem accepted_sufficient (L G : Set H) (p : H → V) :
    ∀ h ∈ L, p h ∈ accepted L G p → h ∈ G :=
  fun h hL hA => hA h hL rfl

theorem sufficient_iff_subset (L G : Set H) (p : H → V) (A : Set V) :
    (∀ h ∈ L, p h ∈ A → h ∈ G) ↔ A ⊆ accepted L G p :=
  ⟨fun hA v hv h hL hpv => hA h hL (hpv ▸ hv),
    fun hA h hL hpA => accepted_sufficient L G p h hL (hA hpA)⟩

theorem acceptsAll_iff_descends (L G : Set H) (p : H → V) :
    (∀ h ∈ L ∩ G, p h ∈ accepted L G p) ↔ Descends L p G := by
  rw [LawTransport.descends_iff_fibre]
  constructor
  · intro hacc h hL h' hL' hpp
    exact ⟨fun hG => hacc h ⟨hL, hG⟩ h' hL' hpp.symm, fun hG => hacc h' ⟨hL', hG⟩ h hL hpp⟩
  · rintro hsep h ⟨hL, hG⟩ h' hL' hpp
    exact (hsep h hL h' hL' hpp.symm).1 hG

theorem passes_subset (L G : Set H) (p : H → V) : passes L G p ⊆ L ∩ G :=
  fun h ⟨hL, hA⟩ => ⟨hL, accepted_sufficient L G p h hL hA⟩

theorem passes_eq_iff_descends (L G : Set H) (p : H → V) :
    passes L G p = L ∩ G ↔ Descends L p G := by
  rw [← acceptsAll_iff_descends]
  constructor
  · intro he h hh
    rw [← he] at hh
    exact hh.2
  · intro hacc
    exact Set.Subset.antisymm (passes_subset L G p) fun h hh => ⟨hh.1, hacc h hh⟩

theorem passes_id (L G : Set H) : passes L G id = L ∩ G :=
  (passes_eq_iff_descends L G id).2 (LawTransport.descends_of_injective L Function.injective_id G)

theorem passes_indicator (L G : Set H) : passes L G (fun h => h ∈ G) = L ∩ G := by
  rw [passes_eq_iff_descends, LawTransport.descends_iff_fibre]
  exact fun _ _ _ _ hpp => iff_of_eq hpp

theorem pullback_mono_of_factor (L G : Set H) (p : H → V) (q : H → W)
    (hpq : ∀ h h', q h = q h' → p h = p h') :
    p ⁻¹' accepted L G p ⊆ q ⁻¹' accepted L G q := by
  intro h hA h' hL' hq
  exact hA h' hL' (hpq h' h hq)

theorem pullback_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    (f ∘ q) ⁻¹' accepted L G (f ∘ q) ⊆ q ⁻¹' accepted L G q :=
  pullback_mono_of_factor L G (f ∘ q) q fun _ _ hq => by simp [Function.comp, hq]

theorem passes_mono_comp (L G : Set H) (q : H → W) (f : W → V) :
    passes L G (f ∘ q) ⊆ passes L G q :=
  fun _ ⟨hL, hA⟩ => ⟨hL, pullback_mono_comp L G q f hA⟩

theorem exists_sound_clearing_iff_no_shared (L G G₀ : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' G₀ ⊆ A) ↔ ∀ h ∈ L, h ∉ G → ∀ g ∈ G₀, p h ≠ p g := by
  refine ⟨fun ⟨A, hs, hc⟩ h hL hG g hg e => hG (hs h hL (e ▸ hc ⟨g, hg, rfl⟩)), fun h => ⟨p '' G₀, ?_, le_rfl⟩⟩
  rintro x hL ⟨g, hg, e⟩
  exact by_contra fun hG => h x hL hG g hg e.symm

theorem exists_sound_clearing_iff_descends (L G : Set H) (p : H → V) :
    (∃ A : Set V, (∀ h ∈ L, p h ∈ A → h ∈ G) ∧ p '' (L ∩ G) ⊆ A) ↔ Descends L p G := by
  rw [LawTransport.descends_iff_preimage]
  exact ⟨fun ⟨_, hs, hc⟩ x hx => hs x hx.1 (hc hx.2), fun h => ⟨_, fun _ hL hx => h ⟨hL, hx⟩, subset_rfl⟩⟩

theorem rule_judges_alike {p : H → V} {h h' : H} (hp : p h = p h') (A : Set V) :
    h ∈ p ⁻¹' A ↔ h' ∈ p ⁻¹' A := by
  simp [Set.mem_preimage, hp]

theorem isRule_iff (p : H → V) (D : Set H) :
    (∃ A : Set V, D = p ⁻¹' A) ↔ ∀ h h', p h = p h' → (h ∈ D ↔ h' ∈ D) := by
  constructor
  · rintro ⟨A, rfl⟩ h h' hp
    exact rule_judges_alike hp A
  · intro hD
    refine ⟨p '' D, Set.Subset.antisymm (fun h hh => ⟨h, hh, rfl⟩) ?_⟩
    rintro h ⟨h', hh', hp⟩
    exact (hD h' h hp).1 hh'

end Cascade.DutyAssignment
