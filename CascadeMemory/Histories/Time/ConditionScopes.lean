import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Basic

/-!
# Claims scoped to the occasions at which a condition holds

The occasions at which a condition holds can differ between possible histories.  Among any set of possible histories,
readings warrant a claim so scoped exactly when, at each occasion, it is right of every value that a possible history
with those readings takes there under the condition (`holdsWhile_of_readings_iff`).  Under a law that restricts each
occasion separately and is met by some history with the readings, readings at the occasions `S` warrant a claim so
scoped exactly when it is right at the occasions read and, at every other occasion, the law itself gives the claim
wherever it admits the condition (`holdsWhile_warranted_iff`).  In one history every claim about the value that holds
under a condition carries to another exactly when no value is taken under the second only (`holdsWhile_carries_iff`).

Readings of a quantity under two conditions conflict only if the conditions are the same and the readings differ
(`scoped_readings_compatible_iff`).  Whether the quantity changed depends on which values under the two conditions are
taken to correspond: for any two readings some correspondence relates them and another does not
(`change_depends_on_correspondence`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {T V : Type*}

/-- The occasions of the history `h` at which the condition `c` holds, read from the value at the occasion. -/
def regime (c : T → Set V) (h : T → V) : Set T := {t | h t ∈ c t}

/-- `P` while `c`: at every occasion of `h` at which `c` holds, `P` does; vacuously so if there is none. -/
def HoldsWhile (c P : T → Set V) (h : T → V) : Prop := ∀ t ∈ regime c h, h t ∈ P t

theorem holdsWhile_of_readings_iff {S : Set T} {H : Set (T → V)} {c P : T → Set V} {r : T → V} :
    (∀ h ∈ H, Set.EqOn h r S → HoldsWhile c P h) ↔
      ∀ t, {v | ∃ h ∈ H, Set.EqOn h r S ∧ h t = v} ∩ c t ⊆ P t :=
  ⟨fun K t _ ⟨⟨h, hH, hS, e⟩, hc⟩ => e ▸ K h hH hS t (show h t ∈ c t from e ▸ hc),
    fun K h hH hS t ht => K t ⟨⟨h, hH, hS, rfl⟩, ht⟩⟩

theorem holdsWhile_warranted_iff {S : Set T} {L c P : T → Set V} {r : T → V} (hr : ∀ t, r t ∈ L t) :
    (∀ h : T → V, (∀ t, h t ∈ L t) → Set.EqOn h r S → HoldsWhile c P h) ↔
      (∀ t ∈ S, r t ∈ c t → r t ∈ P t) ∧ ∀ t ∉ S, L t ∩ c t ⊆ P t := by
  classical
  refine (holdsWhile_of_readings_iff (H := {h | ∀ t, h t ∈ L t})).trans
    ⟨fun K => ⟨fun t _ hc => K t ⟨⟨r, hr, fun _ _ => rfl, rfl⟩, hc⟩, fun t ht v hv => K t
      ⟨⟨Function.update r t v, fun u => ?_, fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu ht) _ _,
        by simp⟩, hv.2⟩⟩, ?_⟩
  · by_cases e : u = t
    · subst e; simpa using hv.1
    · simpa [e] using hr u
  · rintro K t _ ⟨⟨h, hL, hS, rfl⟩, hc⟩
    by_cases hs : t ∈ S
    · rw [hS hs] at hc ⊢; exact K.1 t hs hc
    · exact K.2 t hs ⟨hL t, hc⟩

theorem holdsWhile_carries_iff {c d : T → Set V} {h : T → V} :
    (∀ P : Set V, HoldsWhile c (fun _ => P) h → HoldsWhile d (fun _ => P) h) ↔
      h '' regime d h ⊆ h '' regime c h :=
  ⟨fun H => Set.image_subset_iff.2 (H _ fun _ => Set.mem_image_of_mem h),
    fun H _ hP _ ht => let ⟨u, hu, e⟩ := H ⟨_, ht, rfl⟩; e ▸ hP u hu⟩

theorem scoped_readings_compatible_iff {C Q : Type*} {a b : C} {v w : Q} :
    (∃ q : C → Q, q a = v ∧ q b = w) ↔ (a = b → v = w) := by
  classical
  refine ⟨fun ⟨q, hv, hw⟩ e => by rw [← hv, ← hw, e], fun h => ?_⟩
  by_cases e : a = b
  · exact ⟨fun _ => v, rfl, h e⟩
  · exact ⟨Function.update (fun _ => w) a v, by simp, by simp [Ne.symm e]⟩

theorem change_depends_on_correspondence [Nontrivial V] (v w : V) :
    (∃ e : V ≃ V, e v = w) ∧ ∃ e : V ≃ V, e v ≠ w := by
  classical
  obtain ⟨u, hu⟩ := exists_ne w
  exact ⟨⟨Equiv.swap v w, by simp⟩, ⟨Equiv.swap v u, by simpa using hu⟩⟩

end Cascade.Histories.Time
