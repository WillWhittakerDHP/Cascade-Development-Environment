import CascadeMemory.Reference.Designation.SplitSources

/-!
# Attribution cases and native inputs

`admissible_toWorld_iff` says which cases present a world that a native input admits.  `claimInput` is a native input
for a list of attribution claims over the slots `d < n` with given designation candidates.  Its worlds present exactly
the cases of the claim family over the base where slot `d < n` designates from `cand d` and every other slot
designates nothing; withdrawing a source deletes it, and correcting a designation changes only the candidate lists
(`claimInput_translation`).  For claims and questions about slots `d < n` the field is the same over any base with
these designations at the slots `d < n` (`claimInput_field`), such as those of `famD` and `fixedDesig`
(`truncate_bases`).

The absence constraint of `trapInput` is satisfiable without its description, and with `none` listed
(`absence_satisfiable`).  `separated_field` needs intended and actual existence to be independent: where they are
constrained to agree, an intended claim settles actual existence with nothing observed (`coupled_roles_field`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Cascade Cascade.Reference Cascade.Answer

theorem admissible_toWorld_iff (A : Atoms) (I : InputA) (c : Case) :
    AdmissibleA A I (toWorld c) ↔ (∀ d, nativeRef c d ∈ I.candOf d) ∧
      (∀ φ ∈ I.constraints, fsemA A I.nDesc (toWorld c) I.laws [] φ) ∧
      ∀ r ∈ I.reports, reportHolds (toWorld c) r (I.policyOf r.source) :=
  ⟨fun h => ⟨h.dom, h.cons, h.rep⟩,
    fun h => ⟨h.1, fun d b _ => toWorld_denotes_exists c d b, h.2.1, h.2.2⟩⟩

theorem absence_satisfiable (A : Atoms) :
    (∃ W, AdmissibleA A ⟨0, [], [], [], [.not (.exists_ 1)], []⟩ W) ∧ ∃ W, AdmissibleA A trapInput' W := by
  refine ⟨⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [trapInput', InputA.candOf, fsemA]
  intro d
  by_cases hd : d = 0 <;> simp [hd]

/-- The attribute that carries the coordinate a role is read against. -/
def Role.attr : Role → ℕ
  | .observed => 0
  | .intended => 1

/-- The native input of a claim list over slots `d < n` with designation candidates `cand d`.  Slots are
descriptions and candidates are bearers, existing or not, so a bearer here stands for a candidate and its
actual existence is attribute 0, not native existence. -/
def claimInput (n : ℕ) (cand : ℕ → List (Option ℕ)) (xs : List ExClaim) : InputA :=
  withReports ⟨n, (List.range n).map cand, [], [], [], []⟩
    (xs.map fun x => (⟨x.src, x.slot, x.role.attr, x.value⟩, .strict))

/-- The case a world of `claimInput` presents. -/
def readCase (W : World) : Case := ⟨W.ref, W.val 0, W.val 1, fun a => W.val (a + 2)⟩

theorem claimInput_translation (A : Atoms) (n : ℕ) (cand : ℕ → List (Option ℕ)) (xs : List ExClaim) :
    readCase '' {W | AdmissibleA A (claimInput n cand xs) W} =
        famC {c | ∀ d, c.desig d ∈ if d < n then cand d else [none]} ExClaim.holds xs ∧
      (∀ s, claimInput n cand (withdraw s xs) = editInput (claimInput n cand xs) (.delete s)) ∧
      ∀ cand', claimInput n cand' xs = { claimInput n cand xs with cands := (List.range n).map cand' } := by
  refine ⟨?_, fun s => ?_, fun _ => rfl⟩
  · have key : ∀ W : World, AdmissibleA A (claimInput n cand xs) W ↔
        (∀ d b, d < n → W.ref d = some b → W.ex b = true) ∧
          readCase W ∈ famC {c | ∀ d, c.desig d ∈ if d < n then cand d else [none]} ExClaim.holds xs := by
      intro W
      have hd : ∀ d, InputA.candOf ⟨n, (List.range n).map cand, [], [], [], []⟩ d =
          if d < n then cand d else [none] := fun d => by
        unfold InputA.candOf; split_ifs with h <;> simp [h]
      have hx : ∀ x : ExClaim, reportHolds W ⟨x.src, x.slot, x.role.attr, x.value⟩ .strict ↔
          x.holds (readCase W) := fun ⟨_, _, r, _⟩ => by cases r <;> rfl
      rw [claimInput, withReports_admissible (by simp), List.forall_mem_map]
      simp only [hx]
      exact ⟨fun h => ⟨h.1.exist, fun d => hd d ▸ h.1.dom d, h.2⟩,
        fun h => ⟨⟨fun d => (hd d).symm ▸ h.2.1 d, h.1, by simp [withReports], by simp [withReports]⟩, h.2.2⟩⟩
    ext c
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ((key W).1 hW).2
    · exact fun hc => ⟨⟨c.desig, fun _ => true, fun | 0 => c.ex | 1 => c.spec | a + 2 => c.val a⟩,
        (key _).2 ⟨fun _ _ _ _ => rfl, hc⟩, rfl⟩
  · rw [claimInput, claimInput, editInput, deleteSources_withReports, List.filter_map]
    congr 2

/-- The case with designations kept only at the slots `d < n`. -/
def Case.truncate (n : ℕ) (c : Case) : Case := { c with desig := fun d => if d < n then c.desig d else none }

theorem claimInput_field {α : Type} (A : Atoms) {n : ℕ} {cand : ℕ → List (Option ℕ)} {B : Set Case}
    (hB : Case.truncate n '' B = {c | ∀ d, c.desig d ∈ if d < n then cand d else [none]})
    {xs : List ExClaim} (hs : ∀ x ∈ xs, x.slot < n) {q : Case → α} (hq : ∀ c, q (c.truncate n) = q c) :
    Field (famC B ExClaim.holds xs) q =
      Field {W | AdmissibleA A (claimInput n cand xs) W} (fun W => q (readCase W)) := by
  have k : ∀ c, ∀ x ∈ xs, (ExClaim.holds (c.truncate n) x ↔ ExClaim.holds c x) := fun c x hx => by
    obtain ⟨a, b, r, v⟩ := x
    have := hs _ hx
    cases r <;> simp_all [ExClaim.holds, Case.truncate, Case.coord]
  have h : Case.truncate n '' famC B ExClaim.holds xs =
      readCase '' {W | AdmissibleA A (claimInput n cand xs) W} := by
    rw [(claimInput_translation A n cand xs).1, ← hB]
    ext c
    constructor
    · rintro ⟨c, ⟨hb, hc⟩, rfl⟩
      exact ⟨⟨c, hb, rfl⟩, fun x hx => (k c x hx).2 (hc x hx)⟩
    · rintro ⟨⟨c, hb, rfl⟩, hc⟩
      exact ⟨c, ⟨hb, fun x hx => (k c x hx).1 (hc x hx)⟩, rfl⟩
  have h' := congrArg (q '' ·) h
  simp only [Set.image_image, hq] at h'
  exact h'

theorem truncate_bases (dc : List (Option ℕ)) (n k : ℕ) :
    Case.truncate 1 '' {c | c.desig 0 ∈ dc} = {c | ∀ d, c.desig d ∈ if d < 1 then dc else [none]} ∧
      Case.truncate n '' fixedDesig k = {c | ∀ d, c.desig d ∈ if d < n then [some k] else [none]} := by
  constructor <;> ext c <;> constructor
  · rintro ⟨c, hc, rfl⟩ d
    by_cases hd : d < 1
    · obtain rfl : d = 0 := by omega
      simpa [Case.truncate] using hc
    · simp only [Case.truncate, if_neg hd, List.mem_singleton]
  · intro h
    refine ⟨c, by simpa using h 0, ?_⟩
    have : (fun d => if d < 1 then c.desig d else none) = c.desig := by
      funext d
      have := h d
      split_ifs at this ⊢ <;> simp_all
    simp only [Case.truncate, this]
  · rintro ⟨c, hc, rfl⟩ d
    by_cases hd : d < n <;> simp [Case.truncate, hd, hc d]
  · intro h
    refine ⟨{ c with desig := fun _ => some k }, fun _ => rfl, ?_⟩
    have : (fun d => if d < n then some k else none) = c.desig := by
      funext d
      have := h d
      split_ifs at this ⊢ <;> simp_all
    simp only [Case.truncate, this]

theorem coupled_roles_field :
    Field (famC {c | c ∈ fixedDesig 1 ∧ c.spec 1 = c.ex 1} ExClaim.holds [planned 0]) (fun c => c.ex 1) =
      {true} := by
  ext v
  constructor
  · rintro ⟨c, ⟨⟨hb, hc⟩, hx⟩, rfl⟩
    obtain ⟨k, hk, hv⟩ := hx (planned 0) (by simp)
    rw [hb] at hk; cases hk
    exact hc.symm.trans hv
  · rintro rfl
    exact ⟨uniform 1 true true, ⟨⟨fun _ => rfl, rfl⟩, by simp [ExClaim.holds, planned, uniform, Case.coord]⟩,
      rfl⟩

end Cascade.Reference.Designation
