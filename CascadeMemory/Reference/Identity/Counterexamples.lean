import Cascade.Reference
import CascadeMemory.Reference.Identity.AnchorFlags

/-!
# Limits of the native anchor

1. With the couplings of `AnchorFlags` for every pair of three handles, the reference language admits an intransitive
   identification of absent subjects (`intransitive_absent_admitted`); for present subjects identity is transitive
   (`transitive_when_present`).
2. In an admitted world α is present and called for on the anchor, while the attribute of α's referent with the same
   address is false (`hybrid_attribute_disconnect`).
-/

namespace Cascade.Reference.Identity.Counterexamples

open Cascade Cascade.Reference
open AnchorFlags (eA sA idF flag imp iff couplings cands hybIn)

/-! ## 1. Three handles: per-pair couplings admit intransitive identity -/

/-- The identity flag of one pair of handles (`AnchorFlags.idF`, indexed by the pair). -/
def pairIdF (h h' : Nat) : Nat := 300 + 10 * h + h'

/-- The couplings of `AnchorFlags.couplings` that link existence and identity, written for one pair of handles, without
those equating a flag `eA` with denotation (they are in `couplings3`). -/
def pairCouplings (h h' : Nat) : List Fml :=
  [ imp (.coref (.d h) (.d h')) (flag (pairIdF h h')),
    imp (.and (flag (pairIdF h h')) (flag (eA h))) (.coref (.d h) (.d h')),
    imp (flag (pairIdF h h')) (iff (flag (eA h)) (flag (eA h'))) ]

def couplings3 : List Fml :=
  [iff (flag (eA 1)) (.denotes (.d 1)), iff (flag (eA 2)) (.denotes (.d 2)),
   iff (flag (eA 3)) (.denotes (.d 3))] ++
  pairCouplings 1 2 ++ pairCouplings 2 3 ++ pairCouplings 1 3

def cand3 : List (Option Nat) := [some 1, some 2, some 3, none]

def in3 (rs : List Report) (ps : List (Nat × Policy)) : InputA :=
  ⟨4, [[some 0], cand3, cand3, cand3], rs, ps, couplings3, []⟩

/-- Reports that 1 is 2 and 2 is 3, and, from another source, that 1 is not 3. -/
def ids : List Report := [⟨2, 0, pairIdF 1 2, true⟩, ⟨2, 0, pairIdF 2 3, true⟩, ⟨4, 0, pairIdF 1 3, false⟩]

/-- All three handles absent; 1~2 and 2~3 flagged, 1~3 not. -/
def intransW : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun b => b == 0,
   fun a b => b == 0 && (a == pairIdF 1 2 || a == pairIdF 2 3)⟩

theorem intransitive_absent_admitted (A : Atoms) :
    AdmissibleA A (in3 ids [(2, .strict), (4, .strict)]) intransW := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; rcases d with _ | _ | _ | _ | d <;> simp [in3, cand3, InputA.candOf, intransW]
  · intro d b _ hd
    by_cases h0 : d = 0
    · subst h0; simp [intransW] at hd; subst hd; rfl
    · simp [intransW, h0] at hd
  · intro c hc
    simp only [in3, couplings3, pairCouplings, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, intransW, eA, pairIdF]
  · intro r hr
    simp only [in3, ids, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [InputA.policyOf, reportHolds, intransW, in3, pairIdF]

theorem transitive_when_present {A : Atoms} {rs ps} {W : World}
    (h : AdmissibleA A (in3 rs ps) W) (h0 : W.ref 0 = some 0)
    (e1 : W.val (eA 1) 0 = true) (i12 : W.val (pairIdF 1 2) 0 = true)
    (i23 : W.val (pairIdF 2 3) 0 = true) : W.val (pairIdF 1 3) 0 = «true» := by
  have mem : ∀ c ∈ couplings3, fsemA A 4 W [] [] c := fun c hc => h.cons c (by simpa [in3] using hc)
  have a := mem _ (by simp [couplings3, pairCouplings] :
    imp (.and (flag (pairIdF 1 2)) (flag (eA 1))) (.coref (.d 1) (.d 2)) ∈ couplings3)
  have b := mem _ (by simp [couplings3, pairCouplings] :
    imp (flag (pairIdF 1 2)) (iff (flag (eA 1)) (flag (eA 2))) ∈ couplings3)
  have c := mem _ (by simp [couplings3, pairCouplings] :
    imp (.and (flag (pairIdF 2 3)) (flag (eA 2))) (.coref (.d 2) (.d 3)) ∈ couplings3)
  have d := mem _ (by simp [couplings3, pairCouplings] :
    imp (.coref (.d 1) (.d 3)) (flag (pairIdF 1 3)) ∈ couplings3)
  simp only [imp, iff, flag, fsemA, Tm.eval, h0] at a b c d
  have e2 : W.val (eA 2) 0 = «true» := by
    rcases b with hb | ⟨hb, -⟩
    · simp [i12] at hb
    · rcases hb with hb | hb
      · simp [e1] at hb
      · simpa using hb
  obtain ⟨x, hx1, hx2⟩ : ∃ b, W.ref 1 = some b ∧ W.ref 2 = some b := by
    rcases a with ha | ha
    · exact absurd ⟨by simp [i12], by simp [e1]⟩ ha
    · exact ha
  obtain ⟨y, hy2, hy3⟩ : ∃ b, W.ref 2 = some b ∧ W.ref 3 = some b := by
    rcases c with hc | hc
    · exact absurd ⟨by simp [i23], by simp [e2]⟩ hc
    · exact hc
  rw [hx2] at hy2; cases hy2
  rcases d with hd | hd
  · exact absurd ⟨x, hx1, hy3⟩ hd
  · simpa using hd

/-! ## 2. Native attributes of the referent are not linked to anchor flags -/

theorem hybrid_attribute_disconnect (A : Atoms) :
    ∃ W, AdmissibleA A (hybIn [⟨0, 0, sA 1, true⟩] [(0, .strict)]) W ∧
      W.val (sA 1) 0 = true ∧ W.val (eA 1) 0 = true ∧
      fsemA A 3 W [] [] (.denotes (.d 1)) ∧
      ¬ fsemA A 3 W [] [] (.attrIs (sA 1) (.d 1) true) := by
  let W : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none,
    fun b => b == 0 || b == 1, fun a b => b == 0 && (a == sA 1 || a == eA 1)⟩
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, by decide, by decide, by simp [fsemA, Tm.eval, W], ?_⟩
  · intro d; rcases d with _ | _ | _ | d <;> simp [hybIn, cands, InputA.candOf, W]
  · intro d b _ hd
    by_cases h0 : d = 0
    · subst h0; simp [W] at hd; subst hd; rfl
    · by_cases h1 : d = 1
      · subst h1; simp [W] at hd; subst hd; rfl
      · simp [W, h0, h1] at hd
  · intro c hc
    simp only [hybIn, couplings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, W, eA, sA, idF]
  · intro r hr
    simp only [hybIn, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; simp [InputA.policyOf, reportHolds, W, hybIn, sA]
  · simp [fsemA, Tm.eval, W, sA]

end Cascade.Reference.Identity.Counterexamples
