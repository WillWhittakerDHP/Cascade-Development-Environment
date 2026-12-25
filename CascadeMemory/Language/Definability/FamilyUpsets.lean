import CascadeMemory.Language.Definability.ListedFamilies
import CascadeMemory.Language.Definability.PosExTopology
import CascadeMemory.LawTransport.Descent.DefinableTranslation

/-!
# Up-sets of families

A visible supported table that decides "everywhere" for positive existential sentences over a family bottoms it iff the
up-set of the family is an intersection of classes these sentences define (`bottoms_iff_upset_eq_hull`), and the up-set
of a family with a bottom is compact (`isCompact_upset_of_bottoms`).

`NameFamily.upset_not_definable` needs infinitely many names: over one sort and no relation symbols, the up-set of every
family whose members use only names from one finite set is definable (`NameFamily.upset_definable_of_finite_names`).

Whether some member of a family satisfies a positive existential sentence can be read off a subfamily into which every
member maps (`exists_sat_iff_of_cofinal`), and whether all do, off a subfamily from which some member maps into each
(`forall_sat_iff_of_coinitial`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Definability

variable {σ : Signature}

theorem Definability.exists_sat_iff_of_cofinal {E : Type} {F R : Set (Interp σ E)} {φ : Formula σ} (hφ : φ.PosEx)
    (hRF : R ⊆ F) (hc : ∀ I ∈ F, ∃ J ∈ R, Nonempty (Hom I J)) :
    (∃ I ∈ F, sat I Assign.empty φ) ↔ ∃ J ∈ R, sat J Assign.empty φ := by
  refine ⟨fun ⟨I, hI, h⟩ => ?_, fun ⟨J, hJ, h⟩ => ⟨J, hRF hJ, h⟩⟩
  obtain ⟨J, hJ, ⟨f⟩⟩ := hc I hI
  exact ⟨J, hJ, f.sentence_of_posEx hφ h⟩

theorem Definability.forall_sat_iff_of_coinitial {E : Type} {F R : Set (Interp σ E)} {φ : Formula σ} (hφ : φ.PosEx)
    (hRF : R ⊆ F) (hc : ∀ I ∈ F, ∃ J ∈ R, Nonempty (Hom J I)) :
    (∀ I ∈ F, sat I Assign.empty φ) ↔ ∀ J ∈ R, sat J Assign.empty φ := by
  refine ⟨fun h J hJ => h J (hRF hJ), fun h I hI => ?_⟩
  obtain ⟨J, hJ, ⟨f⟩⟩ := hc I hI
  exact f.sentence_of_posEx hφ (h J hJ)

theorem Definability.bottoms_iff_upset_eq_hull {Γ : Set (Interp σ ℕ)} {B : Table σ} (S : B.Support)
    (hB : B.toInterp.Visible)
    (hdec : ∀ φ : Formula σ, φ.PosEx → ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) :
    Bracket.Bottoms HomLE Γ B.toInterp ↔ ∀ J : Interp σ ℕ, (∃ I ∈ Γ, HomLE I J) ↔
      ∀ φ : Formula σ, φ.PosEx → (∀ I ∈ Γ, sat I Assign.empty φ) → sat J Assign.empty φ := by
  constructor
  · rintro ⟨-, I, hI, hIB⟩ J
    refine ⟨fun ⟨K, hK, hKJ⟩ φ hφ h => posEx_mono hφ _ _ hKJ (h K hK), fun h => ⟨I, hI, hIB.trans ?_⟩⟩
    exact (Table.sat_canon_iff S hB J).1 (h _ (Table.canon_posEx S) ((hdec _ (Table.canon_posEx S)).2
      (Table.sat_canon_self S hB)))
  · exact fun h => ⟨((ListedFamilies.bottom_posEx_iff_hull S hB).1 hdec).1,
      (h _).2 fun φ hφ => (hdec φ hφ).1⟩

theorem Definability.isCompact_upset_of_bottoms {E : Type} {Γ : Set (Interp σ E)} {B : Interp σ E}
    (h : Bracket.Bottoms HomLE Γ B) : IsCompact {J | ∃ I ∈ Γ, HomLE I J} := by
  obtain ⟨hB, I, hI, hIB⟩ := h
  convert isCompact_upset B using 3 with J
  exact ⟨fun ⟨K, hK, hKJ⟩ => (hB K hK).trans hKJ, fun h => ⟨I, hI, hIB.trans h⟩⟩

theorem NameFamily.upset_definable_of_finite_names {Γ : Set (Interp bareSig ℕ)} (N : Finset ℕ)
    (hN : ∀ I ∈ Γ, ∀ c ∉ N, I.const c = none) :
    ∃ ψ : Formula bareSig, ψ.PosEx ∧ ∀ J : Interp bareSig ℕ, sat J Assign.empty ψ ↔ ∃ I ∈ Γ, HomLE I J := by
  classical
  let cls (φ : Formula bareSig) : Set (Interp bareSig ℕ) := {J | sat J Assign.empty φ}
  let inh : Formula bareSig := .ex 0 () .tt
  let mem (c : ℕ) : Formula bareSig := .ex 0 () (.eq (.var 0) (.const c))
  let same (p : ℕ × ℕ) : Formula bareSig := .eq (.const p.1) (.const p.2)
  suffices h : ∃ S ∈ cls '' {φ | φ.PosEx}, ∀ J ∈ Set.univ, J ∈ {J | ∃ I ∈ Γ, HomLE I J} ↔ id J ∈ S by
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, h⟩ := h
    exact ⟨ψ, hψ, fun J => (h J trivial).symm⟩
  refine (LawTransport.definable_descends_iff (𝓛 := cls '' {φ | φ.PosEx})
    ⟨.ff, trivial, rfl⟩ ⟨.tt, trivial, Set.eq_univ_of_forall fun _ => trivial⟩
    (by rintro _ ⟨φ, h, rfl⟩ _ ⟨ψ, h', rfl⟩; exact ⟨.and φ ψ, ⟨h, h'⟩, rfl⟩)
    (by rintro _ ⟨φ, h, rfl⟩ _ ⟨ψ, h', rfl⟩; exact ⟨.or φ ψ, ⟨h, h'⟩, rfl⟩)
    Set.univ id _).2
    ⟨cls '' (insert inh (mem '' N ∪ same '' (N ×ˢ N))),
      (((N.finite_toSet.image _).union ((N.finite_toSet.prod N.finite_toSet).image _)).insert _).image _,
      Set.image_mono (by rintro _ (rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) <;> trivial), ?_⟩
  rintro J - ⟨I, hI, hIJ⟩ K - hK
  have key (φ : Formula bareSig) (hφ : φ ∈ insert inh (mem '' N ∪ same '' (N ×ˢ N))) (hp : φ.PosEx)
      (hs : sat I Assign.empty φ) : sat K Assign.empty φ := hK _ ⟨φ, hφ, rfl⟩ (posEx_mono hp _ _ hIJ hs)
  have hc {c e} (h : I.const c = some e) : c ∈ N := by by_contra hn; simp [hN I hI c hn] at h
  have hs {c c' e} (h : I.const c = some e) (h' : I.const c' = some e) :
      ∃ k, K.const c = some k ∧ K.const c' = some k :=
    key (same (c, c')) (.inr (.inr ⟨_, ⟨hc h, hc h'⟩, rfl⟩)) trivial ⟨e, h, h'⟩
  have hf (e : ℕ) : ∃ k, (∀ s, e ∈ I.dom s → k ∈ K.dom s) ∧ ∀ c, I.const c = some e → K.const c = some k := by
    by_cases he : ∃ c, I.const c = some e
    · obtain ⟨c, he⟩ := he
      obtain ⟨k, hk, -⟩ := hs he he
      refine ⟨k, fun s hd => ?_, fun c' h' => ?_⟩
      · obtain ⟨k', hk', _, h1, h2⟩ := key (mem c) (.inr (.inl ⟨c, hc he, rfl⟩)) trivial
          ⟨e, hd, e, by simp [Term.eval], he⟩
        simp only [Term.eval, Function.update_self, Option.some.injEq] at h1 h2
        rw [hk, ← h1, Option.some.injEq] at h2
        exact h2 ▸ hk'
      · obtain ⟨k', h1, h2⟩ := hs he h'
        rw [h2, ← h1, hk]
    · by_cases hd : e ∈ I.dom ()
      · obtain ⟨k, hk, -⟩ := key inh (.inl rfl) trivial ⟨e, hd, trivial⟩
        exact ⟨k, fun _ _ => hk, fun c h => (he ⟨c, h⟩).elim⟩
      · exact ⟨0, fun _ h => (hd h).elim, fun c h => (he ⟨c, h⟩).elim⟩
  choose f h1 h2 using hf
  exact ⟨I, hI, ⟨f, fun s e => h1 e s, fun c e => h2 e c, fun r => r.elim⟩⟩

end Cascade.Language
