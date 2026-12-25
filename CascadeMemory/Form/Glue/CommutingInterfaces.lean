import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import CascadeMemory.Form.Glue.JoinInterface

/-!
# Which interface glues two readings

Let `f` and `g` agree on every case (`f (v i s) = g (v j s)`).  Two readings glue through them iff their co-occurrence
`K` is difunctional and, on attained values, `f` and `g` identify what the join interface identifies
(`gluesThrough_iff`).  So some commuting interface glues two readings iff `K` is difunctional
(`exists_gluesThrough_iff`).  `K` also settles which local sets are join-consistent and whether the two kernels permute
(`permute_and_jimg_eq_congr`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.JoinInterface

open Setoid Cascade.Assembly
open Surgery.DifunctionalReplacement (Closure closure_difunctional closure_least)

variable {S : Type} {ι : Type*} {L : ι → Type} {v : ∀ i, S → L i} {i j : ι}

theorem image_eq_of_jimg_eq {β : Type*} {f : L i → β} {g : L j → β} (h : ∀ s, f (v i s) = g (v j s))
    {A : Set (L i)} {B : Set (L j)} (hA : A ⊆ Set.range (v i)) (hB : B ⊆ Set.range (v j))
    (hAB : jimg (joinSetoid v i j) (v i) A = jimg (joinSetoid v i j) (v j) B) : f '' A = g '' B := by
  obtain ⟨h1, h2⟩ := jimg_eq_iff.1 hAB
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨s, rfl⟩ := hA ha
    obtain ⟨t, ht, hst⟩ := h1 s ha
    exact ⟨_, ht, (sound_interface_of_join h hst).symm⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨t, rfl⟩ := hB hb
    obtain ⟨s, hs, hst⟩ := h2 t hb
    exact ⟨_, hs, sound_interface_of_join h hst⟩

/-- Attainable sets with the same image under `f` and `g` are realized together. -/
def GluesThrough (v : ∀ i, S → L i) (i j : ι) {β : Type*} (f : L i → β) (g : L j → β) : Prop :=
  ∀ (A : Set (L i)) (B : Set (L j)), A ⊆ Set.range (v i) → B ⊆ Set.range (v j) → f '' A = g '' B →
    v i '' {s | v i s ∈ A ∧ v j s ∈ B} = A ∧ v j '' {s | v i s ∈ A ∧ v j s ∈ B} = B

theorem gluesThrough_iff {β : Type*} {f : L i → β} {g : L j → β} (h : ∀ s, f (v i s) = g (v j s)) :
    GluesThrough v i j f g ↔
      Difunctional (K v i j) ∧ ∀ s t, f (v i s) = g (v j t) ↔ joinSetoid v i j s t := by
  constructor
  · intro hG
    have hd := (difunctional_iff_twoGlue i j).2 fun A B hA hB hAB => hG A B hA hB (image_eq_of_jimg_eq h hA hB hAB)
    refine ⟨hd, fun s t => ⟨fun hst => ?_, sound_interface_of_join h⟩⟩
    obtain ⟨u, ⟨-, hu⟩, hus⟩ := (hG {v i s} {v j t} (by simp) (by simp) (by simp [hst])).1.superset rfl
    exact (joinSetoid v i j).trans' (joinSetoid_of_left hus.symm) (joinSetoid_of_right hu)
  · rintro ⟨hd, hj⟩ A B hA hB hAB
    refine (difunctional_iff_twoGlue i j).1 hd A B hA hB (jimg_eq_iff.2 ⟨fun s hs => ?_, fun t ht => ?_⟩)
    · obtain ⟨b, hb, e⟩ := hAB.subset ⟨_, hs, rfl⟩
      obtain ⟨t, rfl⟩ := hB hb
      exact ⟨t, hb, (hj s t).1 e.symm⟩
    · obtain ⟨a, ha, e⟩ := hAB.superset ⟨_, ht, rfl⟩
      obtain ⟨s, rfl⟩ := hA ha
      exact ⟨s, ha, (hj s t).1 e⟩

theorem exists_gluesThrough_iff :
    (∃ (β : Type) (f : L i → β) (g : L j → β), (∀ s, f (v i s) = g (v j s)) ∧ GluesThrough v i j f g) ↔
      Difunctional (K v i j) := by
  refine ⟨fun ⟨_, _, _, h, hG⟩ => ((gluesThrough_iff h).1 hG).1, fun hd => ?_⟩
  obtain ⟨β, f, g, hK⟩ := (eqRep_iff_difunctional _).2 hd
  have h : ∀ s, f (v i s) = g (v j s) := fun s => (hK _ _).1 ⟨s, rfl, rfl⟩
  refine ⟨β, f, g, h, (gluesThrough_iff h).2 ⟨hd, fun s t => ⟨fun e => ?_, sound_interface_of_join h⟩⟩⟩
  obtain ⟨u, hus, hut⟩ := (hK _ _).2 e
  exact (joinSetoid v i j).trans' (joinSetoid_of_left hus.symm) (joinSetoid_of_right hut)

theorem Kσ_iff_closure {a : L i} {b : L j} : Kσ v i j a b ↔ Closure (K v i j) a b := by
  refine ⟨?_, closure_least (Kσ_difunctional i j) (K_le_Kσ i j)⟩
  rintro ⟨s, t, rfl, rfl, hst⟩
  obtain ⟨β, f, g, hfg⟩ := (eqRep_iff_difunctional _).2 (closure_difunctional (K v i j))
  exact (hfg _ _).2 (sound_interface_of_join (fun s => (hfg _ _).1 (.base ⟨s, rfl, rfl⟩)) hst)

theorem jimg_eq_iff_Kσ {A : Set (L i)} {B : Set (L j)} (hA : A ⊆ Set.range (v i)) (hB : B ⊆ Set.range (v j)) :
    jimg (joinSetoid v i j) (v i) A = jimg (joinSetoid v i j) (v j) B ↔
      (∀ a ∈ A, ∃ b ∈ B, Kσ v i j a b) ∧ ∀ b ∈ B, ∃ a ∈ A, Kσ v i j a b := by
  have key : ∀ {s t}, Kσ v i j (v i s) (v j t) ↔ joinSetoid v i j s t :=
    ⟨fun ⟨s', t', hs, ht, h⟩ => (joinSetoid v i j).trans' (joinSetoid_of_left hs.symm)
      ((joinSetoid v i j).trans' h (joinSetoid_of_right ht)), fun h => ⟨_, _, rfl, rfl, h⟩⟩
  rw [jimg_eq_iff]
  refine and_congr ⟨fun h a ha => ?_, fun h s hs => ?_⟩ ⟨fun h b hb => ?_, fun h t ht => ?_⟩
  · obtain ⟨s, rfl⟩ := hA ha
    exact (h s ha).imp' (v j) fun t ht => ⟨ht.1, key.2 ht.2⟩
  · obtain ⟨b, hb, hK⟩ := h _ hs
    obtain ⟨t, rfl⟩ := hB hb
    exact ⟨t, hb, key.1 hK⟩
  · obtain ⟨t, rfl⟩ := hB hb
    exact (h t hb).imp' (v i) fun s hs => ⟨hs.1, key.2 hs.2⟩
  · obtain ⟨a, ha, hK⟩ := h _ ht
    obtain ⟨s, rfl⟩ := hA ha
    exact ⟨s, ha, key.1 hK⟩

theorem permute_and_jimg_eq_congr {S' : Type} {w : ∀ i, S' → L i} (h : K v i j = K w i j) :
    (Permute (ker (v i)) (ker (v j)) ↔ Permute (ker (w i)) (ker (w j))) ∧
      ∀ (A : Set (L i)) (B : Set (L j)), A ⊆ Set.range (v i) → B ⊆ Set.range (v j) →
        (jimg (joinSetoid v i j) (v i) A = jimg (joinSetoid v i j) (v j) B ↔
          jimg (joinSetoid w i j) (w i) A = jimg (joinSetoid w i j) (w j) B) := by
  refine ⟨by rw [← difunctional_iff_permute, h, difunctional_iff_permute], fun A B hA hB => ?_⟩
  have hK : Kσ v i j = Kσ w i j := by
    ext a b
    rw [Kσ_iff_closure, Kσ_iff_closure, h]
  rw [jimg_eq_iff_Kσ hA hB, hK, jimg_eq_iff_Kσ]
  · intro a ha
    obtain ⟨s, rfl⟩ := hA ha
    obtain ⟨t, ht, -⟩ : K w i j (v i s) (v j s) := h ▸ ⟨s, rfl, rfl⟩
    exact ⟨t, ht⟩
  · intro b hb
    obtain ⟨s, rfl⟩ := hB hb
    obtain ⟨t, -, ht⟩ : K w i j (v i s) (v j s) := h ▸ ⟨s, rfl, rfl⟩
    exact ⟨t, ht⟩

end Cascade.Form.Glue.JoinInterface
