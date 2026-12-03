import Cascade.Reference

/-!
# The worked inquiry in native N-r2: an anchor with identity flags, linked to native reference

Nothing here is adopted; this file only imports locked N-r2.

This is the strongest existing-language reconstruction found for B3-A03.  It extends the B3-A02
critic's anchor encoding in two ways:

* **identity is a sourced flag.**  One anchor flag `idF` says that handles α and β concern one
  subject.  The identifying source reports it like any other claim, so acceptance and withdrawal are
  a policy change on one report.  Standing couplings make the other flags congruent with it.
* **handles are also native descriptions.**  Description `1` is α and `2` is β; each may denote
  bearer `1`, bearer `2` or nothing.  A coupling makes "α's subject exists" equivalent to `denotes 1`,
  and two couplings make native co-reference equivalent to "identified and present".  So native
  reference carries identity exactly when the subject is present, and the anchor carries it when it
  is absent, where native co-reference cannot (`coref_forces_existence`).

Unlike B3-A02's per-candidate couplings `eA k ↔ exists_ k`, no handle is tied to a fixed bearer
token: tying α to token 1 and β to token 2 would build their distinctness into the labels.

The anchor is description `0`, whose only candidate is bearer `0`.  Its cross-case identity, and the
reading of descriptions `1` and `2` as the same handles in every case, are supplied, as they are for
the abstract designation account's handles.  So is the token supply: each handle description lists
as many bearer tokens as there can be distinct present subjects (here two); with fewer, coupling 3
would force an identification.

**Scope.**  This is a two-handle instance; no theorem relates it to the abstract `Flags` bridge for
`n` handles.  Native co-reference supplies transitivity of identity only for *present* subjects;
for three or more handles, absent subjects need explicit triangle couplings
(`CriticProbe.intransitive_absent_admitted`, `CriticProbe.transitive_when_present`).  Only existence
and identity are linked to native reference: the anchor's `sA` flag is not coupled to the native
attribute of the referent (`CriticProbe.hybrid_attribute_disconnect`).
-/

namespace CascadeResearch.IdentityHybrid

open Cascade Cascade.Reference

/-- **Native co-reference requires existence.**  On an admitted world, a declared description that
co-refers with anything denotes an existing bearer.  So "α and β are the same absent candidate"
cannot be said with native co-reference (cf. B3-A02's naming trap for existence). -/
theorem coref_forces_existence {A : Atoms} {I : InputA} {W : World} (h : AdmissibleA A I W)
    {d : Nat} (hd : d < I.nDesc) {u : Tm} {L : List Law} {env : List Nat}
    (hc : fsemA A I.nDesc W L env (.coref (.d d) u)) :
    ∃ b, W.ref d = some b ∧ W.ex b = true := by
  simp only [fsemA, Tm.eval] at hc
  obtain ⟨b, hb, -⟩ := hc
  exact ⟨b, hb, h.exist d b hd hb⟩

def eA (h : Nat) : Nat := 100 + h
def sA (h : Nat) : Nat := 200 + h
def idF : Nat := 300

def flag (a : Nat) : Fml := .attrIs a (.d 0) true
def imp (p q : Fml) : Fml := .or (.not p) q
def iff (p q : Fml) : Fml := .and (imp p q) (imp q p)

/-- Standing couplings for two handles. -/
def couplings : List Fml :=
  [ iff (flag (eA 1)) (.denotes (.d 1)),
    iff (flag (eA 2)) (.denotes (.d 2)),
    imp (.coref (.d 1) (.d 2)) (flag idF),
    imp (.and (flag idF) (flag (eA 1))) (.coref (.d 1) (.d 2)),
    imp (flag idF) (iff (flag (eA 1)) (flag (eA 2))),
    imp (flag idF) (iff (flag (sA 1)) (flag (sA 2))) ]

def cands : List (List (Option Nat)) := [[some 0], [some 1, some 2, none], [some 1, some 2, none]]

def hybIn (rs : List Report) (ps : List (Nat × Policy)) : InputA := ⟨3, cands, rs, ps, couplings, []⟩

/-- Plan (source 0): α called for.  Observer (1): β's subject absent.  Identifier (2): α is β. -/
def reps : List Report := [⟨0, 0, sA 1, true⟩, ⟨1, 0, eA 2, false⟩, ⟨2, 0, idF, true⟩]
def accepted : List (Nat × Policy) := [(0, .strict), (1, .strict), (2, .strict)]
/-- Withdrawal: the identifier is only recorded. -/
def withdrawn : List (Nat × Policy) := [(0, .strict), (1, .strict), (2, .record)]

theorem anchor_ref {A rs ps W} (h : AdmissibleA A (hybIn rs ps) W) : W.ref 0 = some 0 := by
  have := h.dom 0; simpa [hybIn, cands, InputA.candOf] using this

theorem cons_of {A rs ps W} (h : AdmissibleA A (hybIn rs ps) W) (c : Fml) (hc : c ∈ couplings) :
    fsemA A 3 W [] [] c := h.cons c (by simpa [hybIn] using hc)

/-- **Native co-reference is identification of a present subject** on every admitted world, whatever
the reports and policies.  (This restates couplings 1, 3 and 4.) -/
theorem coref_iff_identified_present {A rs ps W} (h : AdmissibleA A (hybIn rs ps) W) :
    fsemA A 3 W [] [] (.coref (.d 1) (.d 2)) ↔ W.val idF 0 = true ∧ W.val (eA 1) 0 = true := by
  have hr := anchor_ref h
  have c1 := cons_of h _ (by simp [couplings] : iff (flag (eA 1)) (.denotes (.d 1)) ∈ couplings)
  have c3 := cons_of h _ (by simp [couplings] :
    imp (.coref (.d 1) (.d 2)) (flag idF) ∈ couplings)
  have c4 := cons_of h _ (by simp [couplings] :
    imp (.and (flag idF) (flag (eA 1))) (.coref (.d 1) (.d 2)) ∈ couplings)
  simp only [iff, imp, flag, fsemA, Tm.eval, hr] at c1 c3 c4
  simp only [fsemA, Tm.eval]
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · rcases c3 with h3 | h3
      · exact absurd hc h3
      · simpa using h3
    · obtain ⟨b, hb, -⟩ := hc
      rcases c1 with ⟨-, h1⟩
      rcases h1 with h1 | h1
      · exact absurd (by simp [hb]) h1
      · simpa using h1
  · rintro ⟨hi, he⟩
    rcases c4 with h4 | h4
    · exact absurd ⟨by simp [hi], by simp [he]⟩ h4
    · exact h4

/-- The identified subject, absent: α and β denote nothing, and the anchor says they are one
subject, called for and not present. -/
def oneAbsentW : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun b => b == 0,
   fun a b => b == 0 && (a == sA 1 || a == sA 2 || a == idF)⟩

/-- Two subjects: α denotes present bearer 1 (called for); β denotes nothing; not identified. -/
def apartW : World :=
  ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none, fun b => b == 0 || b == 1,
   fun a b => b == 0 && (a == sA 1 || a == eA 1)⟩

theorem oneAbsentW_adm (A : Atoms) (ps : List (Nat × Policy)) (hps : ps = accepted ∨ ps = withdrawn) :
    AdmissibleA A (hybIn reps ps) oneAbsentW := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rcases d with _ | _ | _ | d <;> simp [hybIn, cands, InputA.candOf, oneAbsentW]
  · intro d b _ hd
    by_cases h0 : d = 0
    · subst h0; simp [oneAbsentW] at hd; subst hd; rfl
    · simp [oneAbsentW, h0] at hd
  · intro c hc
    simp only [hybIn, couplings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, oneAbsentW, eA, sA, idF]
  · intro r hr
    simp only [hybIn, reps, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hps with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      simp [InputA.policyOf, reportHolds, oneAbsentW, hybIn, accepted, withdrawn, eA, sA, idF]

theorem apartW_adm (A : Atoms) : AdmissibleA A (hybIn reps withdrawn) apartW := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rcases d with _ | _ | _ | d <;> simp [hybIn, cands, InputA.candOf, apartW]
  · intro d b _ hd
    by_cases h0 : d = 0
    · subst h0; simp [apartW] at hd; subst hd; rfl
    · by_cases h1 : d = 1
      · subst h1; simp [apartW] at hd; subst hd; rfl
      · simp [apartW, h0, h1] at hd
  · intro c hc
    simp only [hybIn, couplings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, apartW, eA, sA, idF]
  · intro r hr
    simp only [hybIn, reps, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [InputA.policyOf, reportHolds, apartW, hybIn, withdrawn, eA, sA]

/-- **Accepted: a determined discrepancy about one absent subject, natively.**  Every admitted world
makes α's subject called for, absent and identified with β's; neither description denotes; and
some world is admitted. -/
theorem accepted_discrepancy (A : Atoms) :
    (∀ W, AdmissibleA A (hybIn reps accepted) W →
      W.val (sA 1) 0 = true ∧ W.val (eA 1) 0 = false ∧ W.val idF 0 = true ∧
      W.ref 1 = none ∧ W.ref 2 = none) ∧
    AdmissibleA A (hybIn reps accepted) oneAbsentW := by
  refine ⟨fun W h => ?_, oneAbsentW_adm A _ (.inl rfl)⟩
  have hr := anchor_ref h
  have r0 := h.rep ⟨0, 0, sA 1, true⟩ (by simp [hybIn, reps])
  have r1 := h.rep ⟨1, 0, eA 2, false⟩ (by simp [hybIn, reps])
  have r2 := h.rep ⟨2, 0, idF, true⟩ (by simp [hybIn, reps])
  simp [hybIn, accepted, InputA.policyOf, reportHolds, hr] at r0 r1 r2
  have c1 := cons_of h _ (by simp [couplings] : iff (flag (eA 1)) (.denotes (.d 1)) ∈ couplings)
  have c2 := cons_of h _ (by simp [couplings] : iff (flag (eA 2)) (.denotes (.d 2)) ∈ couplings)
  have c5 := cons_of h _ (by simp [couplings] :
    imp (flag idF) (iff (flag (eA 1)) (flag (eA 2))) ∈ couplings)
  simp only [iff, imp, flag, fsemA, Tm.eval, hr] at c1 c2 c5
  have e1 : W.val (eA 1) 0 = false := by
    rcases c5 with h5 | ⟨h5, -⟩
    · simp [r2] at h5
    · rcases h5 with h5 | h5
      · simpa using h5
      · simp [r1] at h5
  refine ⟨r0, e1, r2, ?_, ?_⟩
  · rcases c1 with ⟨-, h1⟩
    rcases h1 with h1 | h1
    · simpa using h1
    · simp [e1] at h1
  · rcases c2 with ⟨-, h2⟩
    rcases h2 with h2 | h2
    · simpa using h2
    · simp [r1] at h2

/-- **Withdrawn: α's presence and the identification reopen; β's absence stays.**  With the
identifier only recorded, one admitted world has α's subject present and not identified with β's,
another has the identified absent subject; every admitted world still has β's subject absent. -/
theorem withdrawal_reopens (A : Atoms) :
    AdmissibleA A (hybIn reps withdrawn) apartW ∧
    AdmissibleA A (hybIn reps withdrawn) oneAbsentW ∧
    apartW.val (eA 1) 0 = true ∧ oneAbsentW.val (eA 1) 0 = false ∧
    apartW.val idF 0 = false ∧ oneAbsentW.val idF 0 = true ∧
    (∀ W, AdmissibleA A (hybIn reps withdrawn) W → W.val (eA 2) 0 = false ∧ W.ref 2 = none) := by
  refine ⟨apartW_adm A, oneAbsentW_adm A _ (.inr rfl), by decide, by decide, by decide, by decide,
    fun W h => ?_⟩
  have hr := anchor_ref h
  have r1 := h.rep ⟨1, 0, eA 2, false⟩ (by simp [hybIn, reps])
  simp [hybIn, withdrawn, InputA.policyOf, reportHolds, hr] at r1
  have c2 := cons_of h _ (by simp [couplings] : iff (flag (eA 2)) (.denotes (.d 2)) ∈ couplings)
  simp only [iff, imp, flag, fsemA, Tm.eval, hr] at c2
  refine ⟨r1, ?_⟩
  rcases c2 with ⟨-, h2⟩
  rcases h2 with h2 | h2
  · simpa using h2
  · simp [r1] at h2

/-- **A present identified subject is natively co-referred.**  With only the plan and identifier
accepted, some admitted world has α and β co-referring to an existing bearer. -/
theorem present_identity_native (A : Atoms) :
    ∃ W, AdmissibleA A (hybIn [⟨0, 0, sA 1, true⟩, ⟨2, 0, idF, true⟩]
        [(0, .strict), (2, .strict)]) W ∧
      fsemA A 3 W [] [] (.coref (.d 1) (.d 2)) := by
  let W : World := ⟨fun d => if d = 0 then some 0 else if d < 3 then some 1 else none,
    fun b => b == 0 || b == 1,
    fun a b => b == 0 && (a == sA 1 || a == sA 2 || a == eA 1 || a == eA 2 || a == idF)⟩
  refine ⟨W, ⟨?_, ?_, ?_, ?_⟩, by simp [fsemA, W, Tm.eval]⟩
  · intro d
    rcases d with _ | _ | _ | d <;> simp [hybIn, cands, InputA.candOf, W]
  · intro d b hd hb
    by_cases h0 : d = 0
    · subst h0; simp [W] at hb; subst hb; rfl
    · simp [W, h0] at hb; rw [← hb.2]; rfl
  · intro c hc
    simp only [hybIn, couplings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, W, eA, sA, idF]
  · intro r hr
    simp only [hybIn, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [InputA.policyOf, reportHolds, W, hybIn, eA, sA, idF]

end CascadeResearch.IdentityHybrid
