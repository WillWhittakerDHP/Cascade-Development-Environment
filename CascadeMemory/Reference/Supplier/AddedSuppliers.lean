import Cascade.Reference.Varying

/-!
# Verdicts when suppliers are added

Adding suppliers to a family only adds possible answers (`possibleAnsOver_mono`).  So a verdict that is underdetermined
stays so (`semanticAnswerOver_underdetermined_mono`), and a determined one survives iff no added supplier admits another
answer (`semanticAnswerOver_determined_iff_of_subset`).  Conversely a verdict determined over the wider family is the
verdict of every smaller one with an admissible interpretation (`semanticAnswerOver_determined_of_subset`).  Widening
an interval, with fewer known or more possible entries, adds suppliers (`AtomInterval.family_mono`).
-/

set_option autoImplicit false

namespace Cascade.Reference

variable {𝒜 ℬ : Set Atoms} {I : InputA} {q : Question} {d : Ans}

theorem semanticAnswerOver_determined_iff : semanticAnswerOver 𝒜 I q = .determined d ↔
    ∀ a, PossibleAnsOver 𝒜 I q a ↔ a = d := by
  simp only [semanticAnswerOver, Verdict.ofPoss_determined_iff, possSemOver_has]

theorem possibleAnsOver_mono (h : 𝒜 ⊆ ℬ) {a : Ans} : PossibleAnsOver 𝒜 I q a → PossibleAnsOver ℬ I q a :=
  fun ⟨A, hA, h'⟩ => ⟨A, h hA, h'⟩

theorem semanticAnswerOver_determined_of_subset (h : 𝒜 ⊆ ℬ) (hd : semanticAnswerOver ℬ I q = .determined d)
    (hW : ∃ A ∈ 𝒜, ∃ W, AdmissibleA A I W) : semanticAnswerOver 𝒜 I q = .determined d := by
  rw [semanticAnswerOver_determined_iff] at hd ⊢
  obtain ⟨A, hA, W, hW⟩ := hW
  have hp : PossibleAnsOver 𝒜 I q _ := ⟨A, hA, W, hW, rfl⟩
  exact fun a => ⟨fun ha => (hd a).1 (possibleAnsOver_mono h ha),
    fun ha => ha ▸ (hd _).1 (possibleAnsOver_mono h hp) ▸ hp⟩

theorem semanticAnswerOver_determined_iff_of_subset (h : 𝒜 ⊆ ℬ) (hd : semanticAnswerOver 𝒜 I q = .determined d) :
    semanticAnswerOver ℬ I q = .determined d ↔ ∀ A ∈ ℬ \ 𝒜, ∀ a, PossibleAnsA A I q a → a = d := by
  rw [semanticAnswerOver_determined_iff] at hd ⊢
  refine ⟨fun hℬ A hA a ha => (hℬ a).1 ⟨A, hA.1, ha⟩, fun hn a => ⟨fun ⟨A, hA, ha⟩ => ?_, fun ha => ?_⟩⟩
  · by_cases h' : A ∈ 𝒜
    exacts [(hd a).1 ⟨A, h', ha⟩, hn A ⟨hA, h'⟩ a ha]
  · exact possibleAnsOver_mono h ((hd a).2 ha)

theorem semanticAnswerOver_underdetermined_mono (h : 𝒜 ⊆ ℬ) {p : Poss}
    (hp : semanticAnswerOver 𝒜 I q = .underdetermined p) : ∃ p', semanticAnswerOver ℬ I q = .underdetermined p' := by
  have mono a : (possSemOver 𝒜 I q).has a = true → (possSemOver ℬ I q).has a = true := by
    simpa only [possSemOver_has] using possibleAnsOver_mono h
  have h1 := mono .yes; have h2 := mono .no; have h3 := mono .inapplicable
  unfold semanticAnswerOver at hp ⊢
  clear mono
  generalize possSemOver 𝒜 I q = s at *
  generalize possSemOver ℬ I q = s' at *
  rcases s with ⟨_ | _, _ | _, _ | _⟩ <;> rcases s' with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all [Verdict.ofPoss, Poss.has]

theorem AtomInterval.family_mono {V V' : AtomInterval} (hk : V'.known ⊆ V.known) (hp : V.possible ⊆ V'.possible) :
    V.family ⊆ V'.family :=
  fun _ hA => ⟨fun e he => hA.1 e (hk he), fun k b h => hp (hA.2 k b h)⟩

end Cascade.Reference
