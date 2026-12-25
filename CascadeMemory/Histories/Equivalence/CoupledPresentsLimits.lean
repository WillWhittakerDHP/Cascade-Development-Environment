import CascadeMemory.Histories.Equivalence.CoupledPresents

/-!
# What a couple can do that its parts cannot tell, and the reverse

Every route of a couple is a route of its first part (`isChain_fst`).  The converse can fail if the first part
reads the second: a part can have a route that no route of the couple shows, although both parts have an admissible
successor at every input and every pair is compatible (`Examples.Feedback.feedback_loses_route`).

If both parts have an admissible successor at every input and their steps keep compatible pairs compatible, no input
blocks the couple (`not_deadlockedAt_couple`).  Without the second condition some input can block it
(`Examples.Feedback.compatibility_blocks`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open ChoiceSystem.Viability.FormedPresents (Sys)

variable {U V X₁ X₂ Y₁ Y₂ : Type} {A : Sys U (X₁ × Y₂)} {B : Sys V (X₂ × Y₁)} {out₁ : U → Y₁} {out₂ : V → Y₂}
  {R : U → V → Prop}

theorem isChain_fst {l : List (U × V)}
    (h : l.IsChain fun p q => ∃ x, (p, x, q) ∈ formedAdm (couple A B out₁ out₂ R)) :
    (l.map Prod.fst).IsChain fun u u' => ∃ i, (u, i, u') ∈ formedAdm A := by
  refine (List.isChain_map _).2 (h.imp ?_)
  rintro p q ⟨x, hp, hs, hq⟩
  exact ⟨_, hp.1, hs.1, hq.1⟩

theorem not_deadlockedAt_couple (hA : ∀ i u, ¬ DeadlockedAt A i u) (hB : ∀ i v, ¬ DeadlockedAt B i v)
    (hR : ∀ p ∈ (couple A B out₁ out₂ R).adm, ∀ x : X₁ × X₂, ∀ u' ∈ A.adm, ∀ v' ∈ B.adm, A.step p.1 (x.1, out₂ p.2) u' →
      B.step p.2 (x.2, out₁ p.1) v' → R u' v') (x : X₁ × X₂) (p : U × V) :
    ¬ DeadlockedAt (couple A B out₁ out₂ R) x p := by
  rintro ⟨hp, h⟩
  have next {S I : Type} {F : Sys S I} {i : I} {s : S} (hs : s ∈ F.adm) (hF : ¬ DeadlockedAt F i s) :
      ∃ s', F.step s i s' ∧ s' ∈ F.adm := by
    by_contra hn
    exact hF ⟨hs, fun y h1 h2 => hn ⟨y, h1, h2⟩⟩
  obtain ⟨u', h1, h2⟩ := next hp.1 (hA (x.1, out₂ p.2) p.1)
  obtain ⟨v', h3, h4⟩ := next hp.2.1 (hB (x.2, out₁ p.1) p.2)
  exact h (u', v') ⟨h1, h3⟩ ⟨h2, h4, hR p hp x u' h2 v' h4 h1 h3⟩

namespace Examples.Feedback

/-- The next value of the first part is what it reads of the second. -/
def copy : Sys Bool (Unit × Bool) := ⟨Set.univ, fun _ i u' => u' = i.2⟩

/-- The next value of the first part is its own input. -/
def obey : Sys Bool (Bool × Unit) := ⟨Set.univ, fun _ i u' => u' = i.1⟩

/-- The second part has one value. -/
def still (I : Type) : Sys Unit I := ⟨Set.univ, fun _ _ _ => True⟩

theorem feedback_loses_route :
    (∀ i u, ¬ DeadlockedAt copy i u) ∧ (∀ i v, ¬ DeadlockedAt (still (Unit × Bool)) i v) ∧
      (∃ i, (false, i, true) ∈ formedAdm copy) ∧
      ¬ ∃ p q x, (p, x, q) ∈ formedAdm (couple copy (still (Unit × Bool)) id (fun _ => false) fun _ _ => True) ∧
        p.1 = false ∧ q.1 = true := by
  refine ⟨fun i u h => h.2 i.2 rfl trivial, fun _ _ h => h.2 () trivial trivial,
    ⟨((), true), trivial, rfl, trivial⟩, ?_⟩
  rintro ⟨p, q, x, ⟨-, ⟨h, -⟩, -⟩, -, hq⟩
  exact Bool.false_ne_true ((show q.1 = false from h).symm.trans hq)

theorem compatibility_blocks :
    (∀ i u, ¬ DeadlockedAt obey i u) ∧ (∀ i v, ¬ DeadlockedAt (still (Unit × Bool)) i v) ∧
      DeadlockedAt (couple obey (still (Unit × Bool)) id id fun u _ => u = false) (true, ()) (false, ()) := by
  refine ⟨fun i u h => h.2 i.1 rfl trivial, fun _ _ h => h.2 () trivial trivial, ⟨trivial, trivial, rfl⟩, ?_⟩
  rintro q ⟨h, -⟩ ⟨-, -, hq⟩
  exact Bool.false_ne_true (hq.symm.trans h)

end Examples.Feedback

end Cascade.Histories.Equivalence
