import Cascade.Reference
import Cascade.Reference.Consequences
import Cascade.Observation
import Research.Reference.NoAtoms

/-!
# What binds attributions to one subject? (Phase A, downstream of locked N-r2)

Rival accounts of a bearer:

* **Token account (N-r2 as adopted).** A bearer is a natural-number token. A `World` supplies
  existence `ex b`, Boolean attribute values `val a b` and the referent of each description.
  Organization is a separate supplier (`Atoms`), fixed for a whole admissible family.
* **Profile account.** A bearer is understood through the attributions it carries; two tokens
  with the same attribution profile are the same subject.

`merge` identifies tokens through `f` while keeping existence, attributes and structural atoms.
The theorems show exactly which part of the formula language notices: only `refIs` and
`coref`, the primitives that test equality of referents. Every other formula has the same truth
value after merging tokens with equal profiles. Co-reference is then the witness that the
profile quotient is not a meaning-preserving reduction.
-/

namespace CascadeResearch.Degrees

open Cascade Cascade.Reference
open CascadeResearch.Reference (noAtoms)

/-- Identify bearer tokens through `f`. Existence and attribute values are left as they are,
so `f` must preserve them for the merged world to carry the same profiles. -/
def merge (f : Nat → Nat) (W : World) : World where
  ref d := (W.ref d).map f
  ex := W.ex
  val := W.val

/-- `f` preserves every attribution N can make of a token other than referent equality. -/
structure ProfilePreserving (A : Atoms) (W : World) (f : Nat → Nat) : Prop where
  ex : ∀ b, W.ex (f b) = W.ex b
  val : ∀ a b, W.val a (f b) = W.val a b
  constituent : ∀ X b, A.constituent X (f b) ↔ A.constituent X b
  member : ∀ X b, A.member X (f b) ↔ A.member X b
  inComponent : ∀ X c b, A.inComponent X c (f b) ↔ A.inComponent X c b
  reaches : ∀ b Y ℓ, A.reaches (f b) Y ℓ ↔ A.reaches b Y ℓ

/-- Formulas that never test whether two referents are equal or which token a referent is.
Definitional laws are excluded to keep the induction on formulas; unfolding a law yields a body
that must itself be checked. -/
def RefEqFree : Fml → Prop
  | .tt | .ff => True
  | .not p => RefEqFree p
  | .and p q | .or p q => RefEqFree p ∧ RefEqFree q
  | .denotes _ | .exists_ _ | .attrIs _ _ _ => True
  | .constituent _ _ | .member _ _ | .inComponent _ _ _ | .reaches _ _ _ => True
  | .refIs _ _ | .coref _ _ | .law _ _ => False
  | .allQ κ p | .someQ κ p => RefEqFree κ ∧ RefEqFree p

/-- **Profile invariance.** Merging tokens with equal profiles changes no formula that avoids
referent equality. -/
theorem merge_invariant {A : Atoms} {W : World} {f : Nat → Nat} (hf : ProfilePreserving A W f)
    (n : Nat) (L : List Law) :
    ∀ (φ : Fml) (env : List Nat), RefEqFree φ →
      (fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ) := by
  intro φ
  induction φ with
  | tt => intro _ _; simp [fsemA]
  | ff => intro _ _; simp [fsemA]
  | not p ih => intro env h; simp only [fsemA]; rw [ih env h]
  | and p q ihp ihq => intro env h; simp only [fsemA]; rw [ihp env h.1, ihq env h.2]
  | or p q ihp ihq => intro env h; simp only [fsemA]; rw [ihp env h.1, ihq env h.2]
  | denotes t => intro _ _; simp [fsemA, merge]
  | exists_ b => intro _ _; simp [fsemA, merge]
  | refIs t b => intro _ h; exact h.elim
  | coref t u => intro _ h; exact h.elim
  | attrIs a t v =>
      intro env _
      simp only [fsemA, merge, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩; exact ⟨b, hb, by rw [← hf.val]; exact hv⟩
      · rintro ⟨b, hb, hv⟩; exact ⟨f b, ⟨b, hb, rfl⟩, by rw [hf.val]; exact hv⟩
  | constituent X t =>
      intro env _
      simp only [fsemA, merge, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩; exact ⟨b, hb, (hf.constituent X b).1 hv⟩
      · rintro ⟨b, hb, hv⟩; exact ⟨f b, ⟨b, hb, rfl⟩, (hf.constituent X b).2 hv⟩
  | member X t =>
      intro env _
      simp only [fsemA, merge, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩; exact ⟨b, hb, (hf.member X b).1 hv⟩
      · rintro ⟨b, hb, hv⟩; exact ⟨f b, ⟨b, hb, rfl⟩, (hf.member X b).2 hv⟩
  | inComponent X c t =>
      intro env _
      simp only [fsemA, merge, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩; exact ⟨b, hb, (hf.inComponent X c b).1 hv⟩
      · rintro ⟨b, hb, hv⟩; exact ⟨f b, ⟨b, hb, rfl⟩, (hf.inComponent X c b).2 hv⟩
  | reaches t Y ℓ =>
      intro env _
      simp only [fsemA, merge, Option.map_eq_some_iff]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, hv⟩; exact ⟨b, hb, (hf.reaches b Y ℓ).1 hv⟩
      · rintro ⟨b, hb, hv⟩; exact ⟨f b, ⟨b, hb, rfl⟩, (hf.reaches b Y ℓ).2 hv⟩
  | law i args => intro _ h; exact h.elim
  | allQ κ p ihκ ihp =>
      intro env h
      simp only [fsemA]
      constructor
      · intro H x hx hκ; exact (ihp _ h.2).1 (H x hx ((ihκ _ h.1).2 hκ))
      · intro H x hx hκ; exact (ihp _ h.2).2 (H x hx ((ihκ _ h.1).1 hκ))
  | someQ κ p ihκ ihp =>
      intro env h
      simp only [fsemA]
      constructor
      · rintro ⟨x, hx, hκ, hp⟩; exact ⟨x, hx, (ihκ _ h.1).1 hκ, (ihp _ h.2).1 hp⟩
      · rintro ⟨x, hx, hκ, hp⟩; exact ⟨x, hx, (ihκ _ h.1).2 hκ, (ihp _ h.2).2 hp⟩

/-- Consequently every question built without referent equality has the same answer in the
merged world. -/
theorem merge_answer {A : Atoms} {I : InputA} {W : World} {f : Nat → Nat}
    (hf : ProfilePreserving A W f) (hL : I.laws = []) (q : Question)
    (hp : RefEqFree q.presup) (hb : RefEqFree q.body) :
    answerOfA A I q (merge f W) = answerOfA A I q W := by
  unfold answerOfA
  rw [hL, merge_invariant hf _ _ _ _ hp, merge_invariant hf _ _ _ _ hb]

/-! ## Two separately identified bearers with one profile -/

/-- Description 0 is anchored to bearer 0; description 1 may denote bearer 0 or bearer 1.
Both bearers exist and every attribute is false for both. -/
def twin (second : Nat) : World where
  ref d := if d = 0 then some 0 else if d = 1 then some second else none
  ex b := decide (b < 2)
  val _ _ := false

/-! With no organization at all (`CascadeResearch.Reference.noAtoms`: every atom is empty) the
profiles also agree structurally. -/

/-- The profile quotient: bearer 1 is identified with bearer 0. -/
def toFirst (b : Nat) : Nat := if b = 1 then 0 else b

theorem twin_profiles (s : Nat) : ProfilePreserving noAtoms (twin s) toFirst where
  ex b := by by_cases h : b = 1 <;> simp [twin, toFirst, h]
  val _ _ := rfl
  constituent _ _ := Iff.rfl
  member _ _ := Iff.rfl
  inComponent _ _ _ := Iff.rfl
  reaches _ _ _ := Iff.rfl

/-- **The separating question.** With identical profiles, the token account leaves the
co-reference of the two descriptions open: it holds in one admitted case and fails in the other.
After the profile quotient it holds in both. -/
theorem coref_separates :
    ¬ corefA (twin 1) 0 1 ∧ corefA (twin 0) 0 1 ∧
    corefA (merge toFirst (twin 1)) 0 1 ∧ corefA (merge toFirst (twin 0)) 0 1 := by
  refine ⟨?_, ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
  rintro ⟨b, h0, h1⟩
  simp [twin] at h0 h1
  omega

/-- The counting question also separates: two distinct existing referents in one account,
one in the other. Here the "count" is whether descriptions 0 and 1 denote different bearers. -/
theorem count_separates :
    (twin 1).ref 0 ≠ (twin 1).ref 1 ∧ (merge toFirst (twin 1)).ref 0 = (merge toFirst (twin 1)).ref 1 := by
  refine ⟨by simp [twin], ?_⟩
  simp [merge, twin, toFirst]

/-- The same twins as an actual inquiry: description 1 has candidates bearer 0 and bearer 1. -/
def twinInput : InputA := ⟨2, [[some 0], [some 0, some 1]], [], [], [], []⟩

def corefQ : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩

theorem twin_admitted (s : Nat) (hs : s < 2) : AdmissibleA noAtoms twinInput (twin s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    by_cases h0 : d = 0
    · subst h0; simp [twin, InputA.candOf, twinInput]
    by_cases h1 : d = 1
    · subst h1; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [twin, InputA.candOf, twinInput]
    · have : ¬ d < 2 := by omega
      simp [twin, InputA.candOf, twinInput, h0, h1, this]
  · intro d b _ h
    simp only [twin] at h
    split_ifs at h with h0 h1
    · cases h; rfl
    · cases h; simp [twin, hs]
  · intro c hc; simp [twinInput] at hc
  · intro r hr; simp [twinInput] at hr

/-- **Verdict level** (contributed by the critic). Under the token account the co-reference
question is underdetermined on an actual input: both twins are admitted and answer differently. -/
theorem coref_open :
    PossibleAnsA noAtoms twinInput corefQ .yes ∧ PossibleAnsA noAtoms twinInput corefQ .no := by
  refine ⟨⟨twin 0, twin_admitted 0 (by decide), ?_⟩, ⟨twin 1, twin_admitted 1 (by decide), ?_⟩⟩
  · simp [answerOfA, corefQ, fsemA, twin, Tm.eval]
  · simp [answerOfA, corefQ, fsemA, twin, Tm.eval]

/-! ## Re-identification across occasions -/

/-- A single-sorted encoding that collapses each position with whichever unit occupies it at
each occasion. If the occupant changes, the encoding is forced to identify the two units. -/
theorem collapse_forces_merge {P U T Tok : Type} (occ : T → P → U) (enc : P ⊕ U → Tok)
    (collapses : ∀ t p, enc (.inl p) = enc (.inr (occ t p)))
    (p : P) (t₀ t₁ : T) : enc (.inr (occ t₀ p)) = enc (.inr (occ t₁ p)) := by
  rw [← collapses t₀ p, collapses t₁ p]

end CascadeResearch.Degrees
