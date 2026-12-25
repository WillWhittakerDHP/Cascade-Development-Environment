import CascadeMemory.Matching.CapacitatedCovers

/-!
# Counting columns to find or refute a capacitated cover

If the distinct columns of `T` through each `a` inject into `X a`, and each related right point has capacity, then `T`
has a capacitated cover: one rectangle for each column (`exists_of_columns`).  The same holds for rows
(`exists_of_rows`).

If in addition related right points have capacity one, the condition is necessary
(`Cascade.Matching.CapacitatedCovers.exists_iff_columns`).  So a finite set of right points related to `a`, with
distinct columns and more members than `X a`, refutes a cover (`not_exists_of_columns`), and when there is no cover and
`C` is finite there is such a set (`exists_columns_of_not_exists`).  With capacity two at one right point the condition
is not necessary (`Examples.columns_not_necessary`).
-/

set_option autoImplicit false

namespace Cascade.Matching.ColumnCount

open CapacitatedCovers

universe a c x y

variable {A : Type a} {C : Type c} {T : A → C → Prop} {X : A → Type x} {Y : C → Type y}

theorem exists_of_columns (hY : ∀ c, (∃ a, T a c) → Nonempty (Y c))
    (h : ∀ a, Nonempty ({N : Set A // ∃ c, T a c ∧ N = {a' | T a' c}} ↪ X a)) : ∃ 𝓡, CapCover T X Y 𝓡 := by
  obtain ⟨𝓡, h𝓡⟩ := (exists_iff_columns (Y := fun c => PLift (∃ a, T a c)) (fun _ _ => inferInstance)
    fun _ h => ⟨⟨h⟩⟩).2 h
  exact ⟨𝓡, h𝓡.mono (fun _ => ⟨.refl _⟩) fun c => (isEmpty_or_nonempty (PLift (∃ a, T a c))).elim
    (fun _ => ⟨.ofIsEmpty⟩) fun ⟨⟨hc⟩⟩ => (hY c hc).map fun y => ⟨fun _ => y, fun _ _ _ => Subsingleton.elim _ _⟩⟩

theorem exists_of_rows (hX : ∀ a, (∃ c, T a c) → Nonempty (X a))
    (h : ∀ c, Nonempty ({N : Set C // ∃ a, T a c ∧ N = {c' | T a c'}} ↪ Y c)) : ∃ 𝓡, CapCover T X Y 𝓡 := by
  obtain ⟨_, h⟩ := exists_of_columns (T := fun c a => T a c) hX h
  exact ⟨_, h.swap⟩

section Certificates

variable (hY : ∀ c, (∃ a, T a c) → Subsingleton (Y c)) (hY' : ∀ c, (∃ a, T a c) → Nonempty (Y c))
include hY hY'

theorem not_exists_of_columns (a : A) [Fintype (X a)] (s : Finset C) (hs : ∀ c ∈ s, T a c)
    (hd : Set.InjOn (fun c => {a' | T a' c}) s) (hc : Fintype.card (X a) < s.card) : ¬ ∃ 𝓡, CapCover T X Y 𝓡 := by
  intro h
  obtain ⟨f⟩ := (exists_iff_columns hY hY').1 h a
  have hg : Function.Injective fun c : s => f ⟨_, c, hs c c.2, rfl⟩ := fun c c' e =>
    Subtype.ext (hd c.2 c'.2 (congrArg Subtype.val (f.injective e)))
  exact hc.not_ge (by simpa using Fintype.card_le_of_injective _ hg)

theorem exists_columns_of_not_exists [Finite C] [∀ a, Fintype (X a)] (h : ¬ ∃ 𝓡, CapCover T X Y 𝓡) :
    ∃ (a : A) (s : Finset C), (∀ c ∈ s, T a c) ∧ Set.InjOn (fun c => {a' | T a' c}) s ∧
      Fintype.card (X a) < s.card := by
  classical
  have := Fintype.ofFinite C
  rw [exists_iff_columns hY hY'] at h
  obtain ⟨a, ha⟩ := not_forall.1 h
  choose r hr hr' using fun N : {N : Set A // ∃ c, T a c ∧ N = {a' | T a' c}} => N.2
  have hinj : Function.Injective r := fun N M e => Subtype.ext
    ((hr' N).trans ((congrArg (fun c => {a' | T a' c}) e).trans (hr' M).symm))
  have := Fintype.ofInjective r hinj
  refine ⟨a, Finset.univ.image r, fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨N, -, rfl⟩ := Finset.mem_image.1 hc
    exact hr N
  · intro c hc c' hc' e
    obtain ⟨N, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨M, -, rfl⟩ := Finset.mem_image.1 hc'
    exact congrArg r (Subtype.ext ((hr' N).trans (e.trans (hr' M).symm)))
  · rw [Finset.card_image_of_injective _ hinj]
    exact not_le.1 fun hle => ha (Function.Embedding.nonempty_of_card_le hle)

end Certificates

namespace Examples

theorem columns_not_necessary :
    (∃ 𝓡, CapCover (fun a c : Bool => a = false ∨ c = true) (fun _ => Unit)
      (fun c => {b : Bool // b = true → c = true}) 𝓡) ∧
      ¬ Nonempty ({N : Set Bool // ∃ c, (false = false ∨ c = true) ∧ N = {a | a = false ∨ c = true}} ↪ Unit) := by
  refine ⟨exists_of_rows (fun _ _ => ⟨()⟩) fun c => ?_, fun ⟨f⟩ => ?_⟩
  · classical
    refine ⟨fun N => ⟨decide (false ∉ N.1), ?_⟩, ?_⟩
    · obtain ⟨_, a, ha, rfl⟩ := N
      cases a <;> simp at ha ⊢
      exact ha
    · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ h
      cases a <;> cases b <;> simp at h ⊢
  · have h := f.injective (a₁ := ⟨_, false, .inl rfl, rfl⟩) (a₂ := ⟨_, true, .inl rfl, rfl⟩) rfl
    simpa using (Set.ext_iff.1 (congrArg Subtype.val h) true).2 (.inr rfl)

end Examples

end Cascade.Matching.ColumnCount
