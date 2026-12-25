import Cascade.Invariance
import CascadeMemory.Reference.Identity.BearerAccounts

/-!
# What a redirection of referents leaves unchanged

`merge f W` redirects every referent through a map `f` that keeps existence, attribute values and structural facts of
every bearer.  Formulas without `refIs` and `coref` keep their truth values, also when they call laws whose bodies are
such formulas (`merge_iff`), and so does the answer to a question built from them (`merge_answer`).  Admissibility is
kept if moreover the redirected referents are among the candidates and the constraints lie in the fragment
(`merge_admissible`); a referent sent outside its candidate list is not admitted (`merge_not_admissible`).  Such a
redirection need not be a renaming of bearers (`merge_not_biso`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.BearerAccounts

open Cascade Cascade.Reference
open Cascade.Reference.Supplier (noAtoms)

/-- The fragment: bearers may be tested for existence, not named as referents nor compared. -/
def NoRefEq : Fml → Prop
  | .refIs _ _ | .coref _ _ => False
  | _ => True

variable {A : Atoms} {W : World} {f : ℕ → ℕ}

theorem merge_iff (hf : ProfilePreserving A W f) (n : ℕ) {L : List Law} (hL : ∀ lw ∈ L, Atomwise NoRefEq lw.body)
    (env : List ℕ) {φ : Fml} (hφ : Atomwise NoRefEq φ) :
    fsemA A n (merge f W) L env φ ↔ fsemA A n W L env φ :=
  fsemA_congr (profile_merge hf) (fun _ _ => rfl) (fun _ _ h => h.elim) (fun _ _ h => h.elim) L env φ (fun _ _ _ => hL)
    hφ

theorem merge_answer {I : InputA} (hf : ProfilePreserving A W f) (hL : ∀ lw ∈ I.laws, Atomwise NoRefEq lw.body)
    (q : Question) (hp : Atomwise NoRefEq q.presup) (hb : Atomwise NoRefEq q.body) :
    answerOfA A I q (merge f W) = answerOfA A I q W := by
  unfold answerOfA; rw [merge_iff hf _ hL _ hp, merge_iff hf _ hL _ hb]

/-! ## Admissibility -/

theorem merge_admissible {I : InputA} (hf : ProfilePreserving A W f) (hdom : ∀ d, (W.ref d).map f ∈ I.candOf d)
    (hL : ∀ lw ∈ I.laws, Atomwise NoRefEq lw.body) (hc : ∀ c ∈ I.constraints, Atomwise NoRefEq c)
    (h : AdmissibleA A I W) : AdmissibleA A I (merge f W) where
  dom := hdom
  exist d b hd hb := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact (hf.ex c).trans (h.exist d c hd hc)
  cons c hcI := (merge_iff hf _ hL _ (hc c hcI)).2 (h.cons c hcI)
  rep r hr := by
    have := h.rep r hr
    cases hp : I.policyOf r.source <;> rw [hp] at this <;> simp_all [reportHolds, merge, hf.val]

theorem merge_not_admissible :
    let I : InputA := ⟨1, [[some 1]], [], [], [], []⟩
    let W : World := ⟨fun d => if d = 0 then some 1 else none, fun _ => true, fun _ _ => false⟩
    ProfilePreserving noAtoms W toFirst ∧ AdmissibleA noAtoms I W ∧ ¬ AdmissibleA noAtoms I (merge toFirst W) := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩,
    ⟨fun d => ?_, fun _ _ _ _ => rfl, by simp, by simp⟩, fun h => ?_⟩
  · by_cases h : d = 0 <;> simp [InputA.candOf, h]
  · have := h.dom 0
    simp [InputA.candOf, merge, toFirst] at this

theorem merge_not_biso : ¬ BIso (twin 1) (merge toFirst (twin 1)) := by
  rintro ⟨σ, hσ, href, -⟩
  have h0 := href 0
  have h1 := href 1
  simp only [merge, twin] at h0 h1
  simp at h0 h1
  exact absurd (hσ (h0.symm.trans h1)) (by decide)

end Cascade.Reference.Identity.BearerAccounts
