import Cascade.Reference.Varying
import Research.Reference.NoAtoms
import COMMISSIONS.«CE-02».preserved.«formal-placed-exists».Research.PlacedExists

open PlacedExists (Wnone)


/-!
# Critic.Placement — potential vs effective placement vs placement ⇒ existence

Placement is read through the structural atom supplier `Cascade.Reference.Atoms`; uncertain
placement is a family of suppliers (`Cascade.Reference.PossibleAnsOver`).  Existence is
`Cascade.World.ex`, read by `Fml.exists_`.

* potential: pairs `(A, W)` with `A ∈ 𝒜`, `W` admissible under `A` (the release's semantics);
* effective: the supplier in world `W` is `effA A W` (non-existent bearers are at no place);
* placement ⇒ existence (`PE`): pairs where every `member` placement forces existence.
-/

namespace CriticPlacement
open Cascade Cascade.Reference
open CascadeResearch.Reference (noAtoms)

/-- Effective supplier: every structural relation restricted to bearers existing in `W`. -/
def effA (A : Atoms) (W : World) : Atoms where
  constituent X b := A.constituent X b ∧ W.ex b = true
  member X b := A.member X b ∧ W.ex b = true
  inComponent X c b := A.inComponent X c b ∧ W.ex b = true
  reaches b Y ℓ := A.reaches b Y ℓ ∧ W.ex b = true

theorem effA_holds (A : Atoms) (W : World) (k : Key) (b : Nat) :
    (effA A W).holds k b ↔ A.holds k b ∧ W.ex b = true := by
  cases k <;> rfl

/-- In a world meeting `dom` and `exist`, every referred-to bearer exists. -/
theorem ref_ex {I : InputA} {W : World} (dom : ∀ d, W.ref d ∈ I.candOf d)
    (ex : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) {d b : Nat}
    (h : W.ref d = some b) : W.ex b = true := by
  by_cases hd : d < I.nDesc
  · exact ex d b hd h
  · have := dom d
    simp [InputA.candOf, hd, h] at this

theorem fsem_eff {I : InputA} {W : World} (dom : ∀ d, W.ref d ∈ I.candOf d)
    (ex : ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true) (A : Atoms)
    (L : List Law) (env : List Nat) (φ : Fml) :
    fsemA (effA A W) I.nDesc W L env φ ↔ fsemA A I.nDesc W L env φ :=
  fsemA_congr L env φ (fun k _ d b h => by
    rw [effA_holds]; simp [ref_ex dom ex h])

theorem adm_eff {I : InputA} {W : World} {A : Atoms} :
    AdmissibleA (effA A W) I W ↔ AdmissibleA A I W := by
  constructor
  · intro h
    exact ⟨h.dom, h.exist, fun c hc => (fsem_eff h.dom h.exist A _ _ c).1 (h.cons c hc), h.rep⟩
  · intro h
    exact ⟨h.dom, h.exist, fun c hc => (fsem_eff h.dom h.exist A _ _ c).2 (h.cons c hc), h.rep⟩

theorem ans_eff {I : InputA} {W : World} {A : Atoms} (h : AdmissibleA A I W) (q : Question) :
    answerOfA (effA A W) I q W = answerOfA A I q W := by
  unfold answerOfA
  rw [propext (fsem_eff h.dom h.exist A I.laws [] q.presup),
    propext (fsem_eff h.dom h.exist A I.laws [] q.body)]

/-- **Potential = effective, for every polar reference question, every input, every family of
suppliers**: the possible answers are exactly the possible answers under effective placement (each
supplier `A` read in world `W` as `effA A W`). -/
theorem possibleAnsOver_iff_eff (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver 𝒜 I q a ↔
      ∃ A ∈ 𝒜, ∃ W, AdmissibleA (effA A W) I W ∧ answerOfA (effA A W) I q W = a := by
  constructor
  · rintro ⟨A, hA, W, hW, he⟩
    exact ⟨A, hA, W, adm_eff.2 hW, (ans_eff hW q).symm ▸ he⟩
  · rintro ⟨A, hA, W, hW, he⟩
    have hW' := adm_eff.1 hW
    exact ⟨A, hA, W, hW', (ans_eff hW' q) ▸ he⟩

/-- Placement (membership) forces existence. -/
def PlacedExists (A : Atoms) (W : World) : Prop := ∀ X b, A.member X b → W.ex b = true

/-- Possible answers under placement ⇒ existence. -/
def PossPE (𝒜 : Set Atoms) (I : InputA) (q : Question) (a : Ans) : Prop :=
  ∃ A ∈ 𝒜, ∃ W, PlacedExists A W ∧ AdmissibleA A I W ∧ answerOfA A I q W = a

theorem possPE_sub {𝒜 : Set Atoms} {I : InputA} {q : Question} {a : Ans}
    (h : PossPE 𝒜 I q a) : PossibleAnsOver 𝒜 I q a := by
  obtain ⟨A, hA, W, -, hW, he⟩ := h
  exact ⟨A, hA, W, hW, he⟩

/-- **Sufficient condition ("no place" allowed)**: if the family is closed under dropping the
placements of non-existent bearers, placement ⇒ existence changes no answer of any question. -/
theorem possPE_iff_of_closed {𝒜 : Set Atoms} (hc : ∀ A ∈ 𝒜, ∀ W, effA A W ∈ 𝒜)
    (I : InputA) (q : Question) (a : Ans) : PossPE 𝒜 I q a ↔ PossibleAnsOver 𝒜 I q a := by
  refine ⟨possPE_sub, ?_⟩
  rintro ⟨A, hA, W, hW, he⟩
  refine ⟨effA A W, hc A hA W, W, fun X b h => h.2, adm_eff.2 hW, (ans_eff hW q).symm ▸ he⟩

/-! ## Witnesses -/

/-- Bearer 7 placed in whole 0; nothing else. -/
def A0 : Atoms where
  constituent _ _ := False
  member X b := X = 0 ∧ b = 7
  inComponent _ _ _ := False
  reaches _ _ _ := False

/-! Bearer 7 at no place: the supplier with no atoms, `CascadeResearch.Reference.noAtoms`. -/

/-- No descriptions, nothing else. -/
def I0 : InputA := ⟨0, [], [], [], [], []⟩

def qEx : Question := ⟨.tt, .exists_ 7⟩


theorem adm_Wnone (A : Atoms) (e : Bool) : AdmissibleA A I0 (Wnone e) :=
  ⟨fun d => by simp [InputA.candOf, I0, Wnone], fun d b hd => by simp [I0] at hd,
    fun c hc => by simp [I0] at hc, fun r hr => by simp [I0] at hr⟩

/-- (1) Potential: `exists_ 7` can be answered no. -/
theorem pot_no : PossibleAnsOver {A0} I0 qEx .no :=
  ⟨A0, rfl, Wnone false, adm_Wnone _ _, by simp [answerOfA, qEx, fsemA, Wnone]⟩

/-- (1) Placement ⇒ existence with placement forced: it cannot. -/
theorem pe_not_no : ¬ PossPE {A0} I0 qEx .no := by
  rintro ⟨A, hA, W, hP, -, he⟩
  simp only [Set.mem_singleton_iff] at hA; subst hA
  have h7 : W.ex 7 = true := hP 0 7 ⟨rfl, rfl⟩
  simp [answerOfA, qEx, fsemA, h7] at he

/-- (2) With "no place" in the family, placement ⇒ existence again allows no. -/
theorem pe_no_with_none : PossPE {A0, noAtoms} I0 qEx .no :=
  ⟨noAtoms, by simp, Wnone false, fun X b h => h.elim, adm_Wnone _ _,
    by simp [answerOfA, qEx, fsemA, Wnone]⟩

/-- (3) "Nothing asks `exists_`" read as the question alone is not enough: a constraint can read
it.  Question `⟨tt, tt⟩`; constraint `¬ exists_ 7`. -/
def I1 : InputA := ⟨0, [], [], [], [.not (.exists_ 7)], []⟩

def qTT : Question := ⟨.tt, .tt⟩

theorem pot_yes_I1 : PossibleAnsOver {A0} I1 qTT .yes :=
  ⟨A0, rfl, Wnone false,
    ⟨fun d => by simp [InputA.candOf, I1, Wnone], fun d b hd => by simp [I1] at hd,
      fun c hc => by simp [I1] at hc; subst hc; simp [fsemA, Wnone],
      fun r hr => by simp [I1] at hr⟩,
    by simp [answerOfA, qTT, fsemA]⟩

theorem pe_none_I1 (a : Ans) : ¬ PossPE {A0} I1 qTT a := by
  rintro ⟨A, hA, W, hP, hW, -⟩
  simp only [Set.mem_singleton_iff] at hA; subst hA
  have h7 : W.ex 7 = true := hP 0 7 ⟨rfl, rfl⟩
  have hmem : (Fml.not (Fml.exists_ 7)) ∈ I1.constraints := by simp [I1]
  have := hW.cons _ hmem
  rw [fsemA, fsemA] at this
  exact this h7

/-- (4) "Only if" is not necessary: placement forced, `exists_ 7` asked of the placed bearer,
yet no answer changes, because a description already forces 7 to exist. -/
def I2 : InputA := ⟨1, [[some 7]], [], [], [], []⟩

theorem I2_iff (a : Ans) : PossPE {A0} I2 qEx a ↔ PossibleAnsOver {A0} I2 qEx a := by
  refine ⟨possPE_sub, ?_⟩
  rintro ⟨A, hA, W, hW, he⟩
  refine ⟨A, hA, W, fun X b h => ?_, hW, he⟩
  simp only [Set.mem_singleton_iff] at hA; subst hA
  obtain ⟨-, rfl⟩ := h
  have h0 := hW.dom 0
  simp [InputA.candOf, I2] at h0
  exact hW.exist 0 7 (by simp [I2]) h0

#print axioms possibleAnsOver_iff_eff
#print axioms possPE_iff_of_closed
#print axioms pe_not_no
#print axioms pe_none_I1
#print axioms I2_iff

end CriticPlacement
