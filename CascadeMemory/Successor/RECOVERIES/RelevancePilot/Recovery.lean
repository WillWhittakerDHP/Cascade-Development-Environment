import RECOVERIES.«RR-06».HistoricalWitness
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Dedup
import Organization.Incidence

namespace RelevancePilot

open Organization.Incidence

/-- At a fixed catalogue the observable data is the existential incidence image. -/
theorem attainable_iff_fixed {K F : Type} (I : K → F → Prop) (B : Set F) :
    (∃ T : Set K, exImg I T = B) ↔ exImg I (allPre I B) = B := by
  constructor
  · rintro ⟨T, rfl⟩
    apply Set.Subset.antisymm
    · exact (img_gc I _ _).2 (fun _ h => h)
    · rintro i ⟨k, hk, hi⟩
      exact ⟨k, (img_gc I _ _).1 (fun _ h => h) hk, hi⟩
  · exact fun h => ⟨_, h⟩

/-- The extra observation sees every kind, so its existential flag reads presence. -/
def probe {ι κ : Type} (ev : ι → κ → Bool) (F : List ι) (K : List κ) :
    {k // k ∈ K} → Option ι → Prop
  | _, none => True
  | k, some i => i ∈ F ∧ ev i k.val = true

def mask {ι : Type} (F : List ι) (e : Bool) (b : ι → Bool) : Set (Option ι) :=
  Set.ofPred fun
    | none => e = true
    | some i => i ∈ F ∧ b i = true

theorem compatible_iff {ι κ : Type} (ev : ι → κ → Bool) (F : List ι) (K : List κ)
    (b : ι → Bool) (e : Bool) (k : {k // k ∈ K}) :
    k ∈ allPre (probe ev F K) (mask F e b) ↔ e = true ∧ BookIIR.compatB ev F b k.val = true := by
  constructor
  · intro h
    refine ⟨h none trivial, (BookIIR.compatB_iff ev F).2 ?_⟩
    intro i hi ht
    exact (h (some i) ⟨hi, ht⟩).2
  · rintro ⟨he, hc⟩ (_ | i) hi
    · exact he
    · exact ⟨hi.1, (BookIIR.compatB_iff ev F).1 hc i hi.1 hi.2⟩

theorem historical_signature_iff {ι κ : Type} (ev : ι → κ → Bool) (F : List ι) (K : List κ)
    (e : Bool) (b : ι → Bool) :
    (∃ T, BookIIR.Realizes ev F K e b T) ↔
      exImg (probe ev F K) (allPre (probe ev F K) (mask F e b)) = mask F e b := by
  rw [BookIIR.realizable_iff]
  have sub : exImg (probe ev F K) (allPre (probe ev F K) (mask F e b)) ⊆ mask F e b :=
    (img_gc _ _ _).2 (fun _ h => h)
  constructor
  · rintro ⟨h0, h1⟩
    apply Set.Subset.antisymm sub
    rintro (_ | i) hi
    · obtain ⟨⟨t, ht, hc⟩, _⟩ := h1 hi
      exact ⟨⟨t, ht⟩, (compatible_iff ev F K b e _).2 ⟨hi, hc⟩, trivial⟩
    · obtain ⟨hiF, hib⟩ := hi
      cases he : e with
      | false => simp [h0 he i hiF] at hib
      | true =>
        obtain ⟨t, ht, hc, hv⟩ := (h1 he).2 i hiF hib
        exact ⟨⟨t, ht⟩, (compatible_iff ev F K b true _).2 ⟨rfl, hc⟩, hiF, hv⟩
  · intro eqn
    have back := Set.Subset.antisymm_iff.mp eqn
    constructor
    · intro he i hi
      cases hb : b i with
      | false => rfl
      | true =>
        obtain ⟨k, hk, _⟩ := back.2 (show some i ∈ mask F e b from ⟨hi, hb⟩)
        have hh := ((compatible_iff ev F K b e k).1 hk).1
        simp [he] at hh
    · intro he
      obtain ⟨k, hk, _⟩ := back.2 (show none ∈ mask F e b from he)
      refine ⟨⟨k.val, k.property, ((compatible_iff ev F K b e k).1 hk).2⟩, ?_⟩
      intro i hi hb
      obtain ⟨j, hj, hv⟩ := back.2 (show some i ∈ mask F e b from ⟨hi, hb⟩)
      exact ⟨j.val, j.property, ((compatible_iff ev F K b e j).1 hj).2, hv.2⟩

/-- An arbitrary decoder for one more existential test exists precisely when that
test is a union of the retained test extensions. Contents may be any subset. -/
theorem new_test_decodable_iff {K F : Type} (I : K → F → Prop) (P : Set K) :
    (∃ D : Set F → Prop, ∀ T : Set K, D (exImg I T) ↔ ∃ k ∈ T, k ∈ P) ↔
    ∀ k ∈ P, ∃ i, I k i ∧ ∀ k', I k' i → k' ∈ P := by
  classical
  constructor
  · rintro ⟨D, hD⟩ k hk
    by_contra! hn
    have eqn : exImg I (insert k Pᶜ) = exImg I Pᶜ := by
      ext i
      constructor
      · rintro ⟨a, ha, hai⟩
        rcases ha with h | h
        · subst a
          obtain ⟨j, hj, hp⟩ := hn i hai
          exact ⟨j, hp, hj⟩
        · exact ⟨a, h, hai⟩
      · rintro ⟨a, ha, hai⟩
        exact ⟨a, Or.inr ha, hai⟩
    have pos := (hD (insert k Pᶜ)).2 ⟨k, Set.mem_insert _ _, hk⟩
    rw [eqn] at pos
    obtain ⟨a, ha, hpa⟩ := (hD Pᶜ).1 pos
    exact ha hpa
  · intro cover
    refine ⟨fun B => ∃ i ∈ B, ∀ k, I k i → k ∈ P, ?_⟩
    intro T
    constructor
    · rintro ⟨i, ⟨k, hk, hki⟩, hi⟩
      exact ⟨k, hk, hi k hki⟩
    · rintro ⟨k, hk, hkp⟩
      obtain ⟨i, hi, hs⟩ := cover k hkp
      exact ⟨i, ⟨k, hk, hi⟩, hs⟩

end RelevancePilot
