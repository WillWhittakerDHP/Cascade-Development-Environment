import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Kinds of change told apart by what they preserve

Learning, reorganization and replacement are relations between two accounts of a subject.  Learning narrows the
admitted cases and keeps every observation's subject; reorganization keeps the cases and relates the referents and
subjects by a declared correspondence; replacement retires one referent and introduces another with its origin.  No
change is both a learning and a reorganization, or both a learning and a replacement.  A replacement is no
reorganization along a correspondence that relates the old referent at most to itself (`kinds_separate`); without that
hypothesis it can be both (`replacement_and_reorganization`).  A change that gives an observation another subject is
neither a learning nor a replacement (`kinds_separate`), and some reorganizations along a one-to-one correspondence
are such changes (`reorganization_changes_subject`).

A `Communication` has eight coordinates.  From one that stands, a change of any one of them but what is known can end
this; when a ground is gone, knowing more can let it stand again; and any two of the eight changes come apart after
one coordinate is taken back in both (`each_coordinate_matters`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation.KindsOfChange

/-- An account of a subject: the cases admitted, the referents in being, the subject of each observation, and which
referent took the place of which. -/
structure Account (X K H : Type) where
  cases : Set X
  live : Set K
  subject : H → K
  origin : K → Option K

variable {X K H : Type}

/-- Learning excludes some cases; the referents and the subjects of the observations stay. -/
def Learning (A B : Account X K H) : Prop :=
  B.cases ⊂ A.cases ∧ B.live = A.live ∧ B.subject = A.subject ∧ B.origin = A.origin

/-- Reorganization along a declared correspondence `R` keeps the admitted cases: every referent has a counterpart, in
both directions, and each observation passes to a counterpart of its subject.  For constituency in organizations, with
bearers kept, the correspondence is `Cascade.ConstituencyCorrespondence`. -/
def Reorganization (R : K → K → Prop) (A B : Account X K H) : Prop :=
  B.cases = A.cases ∧ (∀ k ∈ A.live, ∃ k' ∈ B.live, R k k') ∧ (∀ k' ∈ B.live, ∃ k ∈ A.live, R k k') ∧
    ∀ h, R (A.subject h) (B.subject h)

/-- Replacement retires `a` and introduces `b`, new and recorded as coming in the place of `a`; what was observed of `a`
stays an observation of `a`. -/
def Replacement [DecidableEq K] (a b : K) (A B : Account X K H) : Prop :=
  a ∈ A.live ∧ b ∉ A.live ∧ B.live = insert b (A.live \ {a}) ∧ B.subject = A.subject ∧
    B.origin = Function.update A.origin b (some a)

theorem kinds_separate [DecidableEq K] {a b : K} {A B : Account X K H} :
    (∀ R : K → K → Prop, Learning A B → ¬ Reorganization R A B) ∧ (Learning A B → ¬ Replacement a b A B) ∧
      (∀ R : K → K → Prop, (∀ k, R a k → k = a) → Replacement a b A B → ¬ Reorganization R A B) ∧
      (∀ h, B.subject h ≠ A.subject h → ¬ Learning A B ∧ ¬ Replacement a b A B) := by
  refine ⟨fun R hl ho => hl.1.ne ho.1, fun hl hr => hr.2.1 (hl.2.1 ▸ hr.2.2.1 ▸ Set.mem_insert b _),
    fun R hR hr ho => ?_,
    fun h hne => ⟨fun hl => hne (congrFun hl.2.2.1 h), fun hr => hne (congrFun hr.2.2.2.1 h)⟩⟩
  obtain ⟨k, hk, hak⟩ := ho.2.1 a hr.1
  obtain rfl := hR k hak
  rw [hr.2.2.1] at hk
  exact hk.elim (fun e => hr.2.1 (e ▸ hr.1)) fun h => h.2 rfl

theorem reorganization_changes_subject :
    ∃ (R : Bool → Bool → Prop) (A B : Account Unit Bool Unit), Relator.BiUnique R ∧ Reorganization R A B ∧
      ∃ h, B.subject h ≠ A.subject h :=
  ⟨fun k k' => k' = !k, ⟨Set.univ, {false}, fun _ => false, fun _ => none⟩,
    ⟨Set.univ, {true}, fun _ => true, fun _ => none⟩,
    ⟨by unfold Relator.LeftUnique; decide, by unfold Relator.RightUnique; decide⟩,
    by simp [Reorganization], (), by simp⟩

theorem replacement_and_reorganization :
    ∃ (R : Bool → Bool → Prop) (A B : Account Unit Bool Unit), Replacement false true A B ∧ Reorganization R A B :=
  ⟨fun _ _ => True, ⟨Set.univ, {false}, fun _ => false, fun _ => none⟩,
    ⟨Set.univ, {true}, fun _ => false, Function.update (fun _ => none) true (some false)⟩,
    by simp [Replacement], by simp [Reorganization]⟩

/-- A communication about `subject`, made in `expression` and read in the recipient's `context` by `meaning`.
`condition` is the physical condition of each candidate subject in each case, `parts` the finer conditions told apart
within one, and `known` the cases not excluded. -/
structure Communication (W K V G E C : Type) where
  meaning : C → E → V → Prop
  subject : K
  grounds : Set G
  condition : W → K → V
  parts : V → Set V
  expression : E
  known : Set W
  context : C
  /-- What a ground says. -/
  content : G → Set W

/-- The communication stands: on what is known and the grounds left, it is true of every finer condition of its
subject. -/
def Communication.Stands {W K V G E C : Type} (m : Communication W K V G E C) : Prop :=
  ∀ w ∈ m.known, (∀ g ∈ m.grounds, w ∈ m.content g) → ∀ v ∈ m.parts (m.condition w m.subject),
    m.meaning m.context m.expression v

/-- The eight coordinates in which a communication can change. -/
inductive Coordinate
  | meaning | subject | grounds | condition | parts | expression | known | context

/-- `m` with the coordinate `i` as it is in `m'`. -/
def Communication.take {W K V G E C : Type} (m m' : Communication W K V G E C) :
    Coordinate → Communication W K V G E C
  | .meaning => { m with meaning := m'.meaning }
  | .subject => { m with subject := m'.subject }
  | .grounds => { m with grounds := m'.grounds }
  | .condition => { m with condition := m'.condition }
  | .parts => { m with parts := m'.parts }
  | .expression => { m with expression := m'.expression }
  | .known => { m with known := m'.known }
  | .context => { m with context := m'.context }

theorem each_coordinate_matters :
    ∃ m m' : Communication Bool Bool Bool Unit Bool Bool,
      m'.grounds ⊆ m.grounds ∧ m'.known ⊆ m.known ∧ m'.known.Nonempty ∧ (∀ v, v ∈ m'.parts v) ∧
      m.Stands ∧ (∀ i, i ≠ .known → ¬ (m.take m' i).Stands) ∧ ((m.take m' .grounds).take m' .known).Stands ∧
      ∀ i j, i ≠ j → ∃ k, ¬ (((m.take m' i).take m k).Stands ↔ ((m.take m' j).take m k).Stands) := by
  let m : Communication Bool Bool Bool Unit Bool Bool :=
    ⟨fun c e v => (c && e && v) = true, true, Set.univ, fun w k => w && k, fun v => {v}, true, Set.univ, true,
      fun _ => {true}⟩
  let m' : Communication Bool Bool Bool Unit Bool Bool :=
    ⟨fun _ _ _ => False, false, ∅, fun _ _ => false, fun _ => Set.univ, false, {true}, false, fun _ => {true}⟩
  have hm : m.Stands := by simp [m, Communication.Stands]
  have hc : ∀ i, i ≠ .known → ¬ (m.take m' i).Stands := by
    rintro (_ | _) h <;> simp_all [m, m', Communication.take, Communication.Stands]
  have back : ∀ i, (m.take m' i).take m i = m := by rintro (_ | _) <;> rfl
  have other : ∀ i j, i ≠ j → (m.take m' j).take m i = m.take m' j := by
    rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd rfl h
  refine ⟨m, m', Set.empty_subset _, Set.subset_univ _, ⟨true, rfl⟩, fun _ => trivial, hm, hc,
    by simp [m, m', Communication.take, Communication.Stands], fun i j hij => ?_⟩
  by_cases hj : j = .known
  · exact ⟨j, fun h => hc i (hj ▸ hij) (other j i hij.symm ▸ h.2 ((back j).symm ▸ hm))⟩
  · exact ⟨i, fun h => hc j hj (other i j hij ▸ h.1 ((back i).symm ▸ hm))⟩

end Cascade.Reference.Designation.KindsOfChange
