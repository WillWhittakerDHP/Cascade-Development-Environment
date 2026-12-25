import Cascade.Support
import Cascade.Substitution
import CascadeMemory.Withdrawal.Reopening

/-!
# Replaceability, essential premises and repeated premises

* `replaceable_top_iff`, `essential_iff_indispensable_top`: with only the true fact as grammar, a deletion that leaves a
  larger family than a nonempty one is replaceable exactly when the larger family determines the question; so a premise
  is essential to a determination exactly when it is indispensable relative to the trivial grammar.
* `replaceable_of_coarser`, `replaceable_id`: with the full grammar, a finer view replaces whatever a coarser one does,
  and the identity view replaces every deletion from a family that determines the question.
* `withdraw_duplicate`: withdrawal on a premise record removes one occurrence, so one withdrawal of a premise that the
  record lists twice leaves the family unchanged.
-/

namespace Cascade.Support.Relevance
open Cascade.Support Cascade.Answer
open Withdrawal.Reopening (no_reversal_of_withdraw)

section Substitution
open Cascade.Substitution
variable {M A P V : Type} {q : M → A}

theorem replaceable_top_iff {Γ Rest : Set M} {v : M → V} (hΓ : Γ ⊆ Rest) (hne : Γ.Nonempty) :
    Replaceable ({fun _ => True} : Set (V → Prop)) Γ Rest v q ↔ ∃ a, Field.Determined Rest q a := by
  have e : withFact Rest v (fun _ => True) = Rest := by ext s; simp [withFact]
  rw [replaceable_iff hΓ hne]
  constructor
  · rintro ⟨φ, ⟨hφ, -⟩, a, ha⟩
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact ⟨a, e ▸ ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => True, ⟨rfl, fun _ _ => trivial⟩, a, e.symm ▸ ha⟩

theorem essential_iff_indispensable_top {base : Set M} {prem : P → M → Prop} (v : M → V)
    {C : Set P} {p : P} {a : A} (hp : p ∈ C) (hd : Field.Determined (fam base prem C) q a) :
    Essential base prem q {b | b ≠ a} C p ↔
      Indispensable ({fun _ => True} : Set (V → Prop)) (fam base prem C)
        (fam base prem (C \ {p})) v q := by
  have hsub : fam base prem C ⊆ fam base prem (C \ {p}) := fam_anti Set.diff_subset
  rw [indispensable_iff hsub hd.1, replaceable_top_iff hsub hd.1]
  have hx : Excludes base prem q {b | b ≠ a} C := (determined_iff_excludes.1 hd).2
  constructor
  · rintro ⟨-, -, hn⟩ ⟨b, hb⟩
    have hba : b = a := no_reversal_of_withdraw hd hsub hb
    subst hba
    exact hn (determined_iff_excludes.1 hb).2
  · intro h
    exact ⟨hp, hx, fun hx' => h ⟨a, determined_iff_excludes.2 ⟨hd.1.mono hsub, hx'⟩⟩⟩

theorem replaceable_of_coarser {W : Type} {Γ Rest : Set M} {w : M → W} (f : W → V)
    (h : Replaceable (Set.univ : Set (V → Prop)) Γ Rest (f ∘ w) q) :
    Replaceable (Set.univ : Set (W → Prop)) Γ Rest w q := by
  obtain ⟨hΓ, hne, φ, ⟨-, hφ⟩, a, ha⟩ := h
  exact ⟨hΓ, hne, φ ∘ f, ⟨trivial, hφ⟩, a, ha⟩

theorem replaceable_id {Γ Rest : Set M} {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Replaceable (Set.univ : Set (M → Prop)) Γ Rest id q :=
  (replaceable_univ_iff hΓ hd).2 fun s _ ⟨t, ht, e⟩ => by
    have hts : t = s := e
    subst hts
    exact hd.2 t ht

end Substitution

section Withdrawal
variable {M : Type}

theorem withdraw_duplicate [DecidableEq (M → Prop)] (base : Set M) (p : M → Prop)
    (ps : List (M → Prop)) :
    Cascade.Supply.famOf base ((p :: p :: ps).erase p) = Cascade.Supply.famOf base (p :: p :: ps) := by
  rw [List.erase_cons_head]
  ext m
  simp [Cascade.Supply.famOf]

end Withdrawal

end Cascade.Support.Relevance
