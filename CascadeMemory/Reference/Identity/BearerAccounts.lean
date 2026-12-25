import Cascade.Reference
import Cascade.Reference.Consequences
import Cascade.Observation
import CascadeMemory.Reference.Locality.AtomMaps
import CascadeMemory.Reference.Supplier.NoAtoms

/-!
# Bearers as tokens and as profiles

In the reference language a bearer is a natural-number token.  Its profile is what is attributed to it: existence,
attribute values and structural facts.  `merge f` redirects referents along a map `f` of tokens.

* Let two interpretations, with their suppliers, give a referent to the same descriptions, and with the same profile.
  They agree on a formula if they agree on the tests of existence, `refIs` and `coref` in it and, when it calls laws,
  in the bodies of the laws (`fsemA_congr`).
* If `f` keeps profiles, every formula without `refIs`, `coref` and law calls keeps its truth value
  (`merge_invariant`).
* Two bearers with one profile are told apart by co-reference: it fails in one admitted interpretation and holds in
  the other, and after the merge it holds in both (`coref_separates`).  On the input `twinInput`
  the question of co-reference is open (`coref_open`).
* An encoding that gives a position and its occupant one token at each occasion identifies the occupants of different
  occasions (`collapse_forces_merge`).
-/

namespace Cascade.Reference.Identity.BearerAccounts

open Cascade Cascade.Reference
open Cascade.Reference.Supplier (noAtoms)

/-- Redirect every referent through `f`.  Existence and attribute values are left as they are. -/
def merge (f : Nat → Nat) (W : World) : World where
  ref d := (W.ref d).map f
  ex := W.ex
  val := W.val

/-- `f` preserves every attribution the reference language can make of a token other than referent equality. -/
structure ProfilePreserving (A : Atoms) (W : World) (f : Nat → Nat) : Prop where
  ex : ∀ b, W.ex (f b) = W.ex b
  val : ∀ a b, W.val a (f b) = W.val a b
  constituent : ∀ X b, A.constituent X (f b) ↔ A.constituent X b
  member : ∀ X b, A.member X (f b) ↔ A.member X b
  inComponent : ∀ X c b, A.inComponent X c (f b) ↔ A.inComponent X c b
  reaches : ∀ b Y ℓ, A.reaches (f b) Y ℓ ↔ A.reaches b Y ℓ

/-- What a formula can tell of a bearer without naming it or comparing it with another. -/
def profile (A : Atoms) (W : World) (b : ℕ) :
    (ℕ → Bool) × (ℕ → Prop) × (ℕ → Prop) × (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop) :=
  (fun a => W.val a b, fun X => A.constituent X b, fun X => A.member X b, fun X c => A.inComponent X c b,
    fun Y l => A.reaches b Y l)

section Congr

variable {A A' : Atoms} {W W' : World} {n : ℕ} {P : Fml → Prop}

theorem fsemA_congr (hprof : ∀ d, (W'.ref d).map (profile A' W') = (W.ref d).map (profile A W))
    (hex : ∀ b, P (.exists_ b) → W'.ex b = W.ex b)
    (href : ∀ t b, P (.refIs t b) → ∀ d, W'.ref d = some b ↔ W.ref d = some b)
    (hco : ∀ t u, P (.coref t u) → ∀ d e, corefA W' d e ↔ corefA W d e)
    (L : List Law) (env : List ℕ) (φ : Fml) (hL : ∀ i args, P (.law i args) → ∀ lw ∈ L, Atomwise P lw.body)
    (h : Atomwise P φ) : fsemA A' n W' L env φ ↔ fsemA A n W L env φ := by
  refine fsemA_congr_atoms (D := Eq) (fun _ => rfl) (fun a ha hP env env' he _ _ => ?_) L env env φ hL (fun _ => rfl) h
  have read (d : ℕ) (Q : _ → Prop) : (∃ b, W'.ref d = some b ∧ Q (profile A' W' b)) ↔
      ∃ b, W.ref d = some b ∧ Q (profile A W b) := by
    have := congrArg (fun o => ∃ c, o = some c ∧ Q c) (hprof d)
    simpa [Option.map_eq_some_iff] using this
  cases a <;> simp only [Atomic] at ha <;> simp only [fsemA, he]
  case denotes t =>
    have := congrArg Option.isSome (hprof (t.eval env)); simp at this
    simp [Option.ne_none_iff_isSome, this]
  case exists_ b => rw [hex b hP]
  case refIs t b => exact href t b hP _
  case coref t u => exact hco t u hP _ _
  case attrIs a t v => exact read _ fun c => c.1 a = v
  case constituent X t => exact read _ fun c => c.2.1 X
  case member X t => exact read _ fun c => c.2.2.1 X
  case inComponent X c t => exact read _ fun p => p.2.2.2.1 X c
  case reaches t Y l => exact read _ fun c => c.2.2.2.2 Y l

end Congr

/-- Formulas that never test whether two referents are equal or which token a referent is, and call no law. -/
abbrev RefEqFree : Fml → Prop := Atomwise fun | .refIs _ _ | .coref _ _ | .law _ _ => False | _ => True

theorem profile_merge {A : Atoms} {W : World} {f : ℕ → ℕ} (hf : ProfilePreserving A W f) (d : ℕ) :
    ((merge f W).ref d).map (profile A (merge f W)) = (W.ref d).map (profile A W) := by
  have : profile A (merge f W) ∘ f = profile A W := funext fun b => by
    simp [profile, merge, hf.val, hf.constituent, hf.member, hf.inComponent, hf.reaches]
  rw [merge, Option.map_map]; exact congrArg (Option.map · _) this

theorem merge_invariant {A : Atoms} {W : World} {f : Nat → Nat} (hf : ProfilePreserving A W f)
    (n : Nat) (L : List Law) (φ : Fml) (env : List Nat) (h : RefEqFree φ) :
    fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ :=
  fsemA_congr (profile_merge hf) (fun _ _ => rfl) (fun _ _ h => h.elim) (fun _ _ h => h.elim) L env φ
    (fun _ _ h => h.elim) h

/-! ## Two separately identified bearers with one profile -/

/-- Description 0 refers to bearer 0 and description 1 to bearer `second`.  Bearers 0 and 1 exist, and every attribute
is false for both. -/
def twin (second : Nat) : World where
  ref d := if d = 0 then some 0 else if d = 1 then some second else none
  ex b := decide (b < 2)
  val _ _ := false

/-- Bearer 1 is sent to bearer 0. -/
def toFirst (b : Nat) : Nat := if b = 1 then 0 else b

theorem twin_profiles (s : Nat) : ProfilePreserving noAtoms (twin s) toFirst where
  ex b := by by_cases h : b = 1 <;> simp [twin, toFirst, h]
  val _ _ := rfl
  constituent _ _ := Iff.rfl
  member _ _ := Iff.rfl
  inComponent _ _ _ := Iff.rfl
  reaches _ _ _ := Iff.rfl

theorem coref_separates :
    ¬ corefA (twin 1) 0 1 ∧ corefA (twin 0) 0 1 ∧
    corefA (merge toFirst (twin 1)) 0 1 ∧ corefA (merge toFirst (twin 0)) 0 1 := by
  refine ⟨?_, ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
  rintro ⟨b, h0, h1⟩
  simp [twin] at h0 h1
  omega

/-- Description 0 has the candidate 0 and description 1 the candidates 0 and 1. -/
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

theorem coref_open :
    PossibleAnsA noAtoms twinInput corefQ .yes ∧ PossibleAnsA noAtoms twinInput corefQ .no := by
  refine ⟨⟨twin 0, twin_admitted 0 (by decide), ?_⟩, ⟨twin 1, twin_admitted 1 (by decide), ?_⟩⟩
  · simp [answerOfA, corefQ, fsemA, twin, Tm.eval]
  · simp [answerOfA, corefQ, fsemA, twin, Tm.eval]

/-! ## Re-identification across occasions -/

theorem collapse_forces_merge {P U T Tok : Type} (occ : T → P → U) (enc : P ⊕ U → Tok)
    (collapses : ∀ t p, enc (.inl p) = enc (.inr (occ t p)))
    (p : P) (t₀ t₁ : T) : enc (.inr (occ t₀ p)) = enc (.inr (occ t₁ p)) := by
  rw [← collapses t₀ p, collapses t₁ p]

end Cascade.Reference.Identity.BearerAccounts
