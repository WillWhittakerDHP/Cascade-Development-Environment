import Cascade.Reference
import COMMISSIONS.«B3-A03».identity.Identity
import COMMISSIONS.«B3-A03».identity.Hybrid

/-!
# B3-A03 critic probe

Independent counter-constructions against the draft at `b7ced9f`.  The definitions are those of
`Identity.lean` and `Hybrid.lean` themselves (the verbatim copies this probe first carried were merged
into them); nothing here is adopted.  The draft's designation case had subject-level kinds only: in
the present `Identity.Case` that is the reading `sub k = true` (for the worked kinds, `deRe`), and the
critic's selectively coupled anchor is `Coupled planLevel`.

1. **Designation forces congruence on every kind** (`designation_congruent`), so a handle-relative
   (de dicto) attribute cannot be stated; an anchor that exempts one kind from congruence admits an
   inquiry the designation account declares inconsistent (`selective_anchor_separates`).  So
   `uncoupled_detected` measures distance from *this* designation account, in which every kind is
   subject-level, not the supply any identity account needs.
2. **The hybrid's per-pair couplings do not scale to three handles.**  With the same coupling pattern
   for every pair of three handles, N-r2 admits an intransitive identification among absent subjects
   (`intransitive_absent_admitted`); native co-reference supplies transitivity only for present
   subjects.  An explicit triangle coupling is extra supply, cubic in handles.
3. **The hybrid links only existence and identity to native reference.**  In an admitted world with
   α present and called for on the anchor, the native attribute of α's referent says otherwise
   (`hybrid_attribute_disconnect`).
-/

namespace CascadeResearch.IdentityCritic

open Cascade Cascade.Reference
open CascadeResearch.Identity (Case Claim Flags satD satA Kind Coupled planLevel deRe)
open CascadeResearch.IdentityHybrid (eA sA idF flag imp iff couplings cands hybIn)

/-! ## 1. Congruence on every subject-level kind -/

/-- In every designation case, identified handles agree on **every** subject-level kind.  In the
draft every kind was subject-level, so no kind could be handle-relative (e.g. "called for *as listed
under the plan's label*"). -/
theorem designation_congruent {H K : Type} (sub : K → Bool) (c : Case H K) (α β : H) (k : K)
    (b : Bool) (hk : sub k = true) (h : satD sub c (.same α β)) :
    satD sub c (.attr α k b) ↔ satD sub c (.attr β k b) := by
  simp only [satD, Case.at, hk, ↓reduceIte] at *; rw [h]

/-- "The plan lists α", "the plan does not list β", "α is β": consistent for a selectively coupled
anchor (equivalence on identity flags, congruence only for `present`: `Coupled planLevel`),
inconsistent in the designation account with both kinds read de re. -/
def dedicto : List (Claim Nat Kind) := [.attr 0 .called true, .attr 1 .called false, .same 0 1]

theorem selective_anchor_separates :
    (∃ F : Flags Nat Kind, Coupled planLevel F ∧ ∀ κ ∈ dedicto, satA F κ) ∧
    (∀ c : Case Nat Kind, ¬ ∀ κ ∈ dedicto, satD deRe c κ) := by
  refine ⟨⟨⟨fun h h' => decide ((h ≤ 1 ∧ h' ≤ 1) ∨ h = h'),
      fun k h => match k with | .called => h == 0 | .present => false⟩, ?_, ?_⟩, ?_⟩
  · refine ⟨fun h => by simp, fun h h' => ?_, fun h h' h'' => ?_, fun k hk h h' _ => ?_⟩
    · simp only [decide_eq_true_eq]; omega
    · simp only [decide_eq_true_eq]; omega
    · cases k
      · simp [planLevel] at hk
      · rfl
  · intro κ hκ; simp [dedicto] at hκ; rcases hκ with rfl | rfl | rfl <;> simp [satA]
  · intro c hc
    have a := hc (.attr 0 .called true) (by simp [dedicto])
    have b := hc (.attr 1 .called false) (by simp [dedicto])
    have e := hc (.same 0 1) (by simp [dedicto])
    simp only [satD, Case.at, deRe, ↓reduceIte] at a b e; rw [e] at a; simp [a] at b

/-! ## 2. Three handles in native N-r2: per-pair couplings admit intransitive identity -/

/-- The identity flag of one pair of handles (the hybrid's single `pairIdF`, indexed by the pair). -/
def pairIdF (h h' : Nat) : Nat := 300 + 10 * h + h'

/-- The draft hybrid's couplings 1–5, written for one pair of handles. -/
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

/-- Accepted identifier reports: 1 is 2, 2 is 3, and (a second identifier) 1 is not 3. -/
def ids : List Report := [⟨2, 0, pairIdF 1 2, true⟩, ⟨2, 0, pairIdF 2 3, true⟩, ⟨4, 0, pairIdF 1 3, false⟩]

/-- All three handles absent; 1~2 and 2~3 flagged, 1~3 not. -/
def intransW : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun b => b == 0,
   fun a b => b == 0 && (a == pairIdF 1 2 || a == pairIdF 2 3)⟩

/-- **Per-pair couplings admit an intransitive identification of absent subjects in N-r2.**  The
designation account (and the draft's abstract `Coupled`) rejects this report set. -/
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

/-- For **present** subjects the same couplings do force transitivity: native co-reference is
transitive.  So the gap in `intransitive_absent_admitted` is exactly the absent case. -/
theorem transitive_when_present {A : Atoms} {rs ps} {W : World}
    (h : AdmissibleA A (in3 rs ps) W) (h0 : W.ref 0 = some 0)
    (e1 : W.val (eA 1) 0 = true) (i12 : W.val (pairIdF 1 2) 0 = true)
    (i23 : W.val (pairIdF 2 3) 0 = true) : W.val (pairIdF 1 3) 0 = true := by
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
  have e2 : W.val (eA 2) 0 = true := by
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

/-! ## 3. The draft hybrid: native attributes of the referent are not linked to anchor flags -/

/-! The input is `Hybrid.lean`'s own `hybIn`, with its `couplings`, `cands`, `eA`, `sA`, `idF`. -/

/-- **Attribute disconnect.**  With the plan's report accepted, an admitted world has α present and
called for on the anchor, while α's native referent is not called for: native `attrIs` on the
description and the anchor's flag answer the same question differently. -/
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

end CascadeResearch.IdentityCritic
