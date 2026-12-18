import RECOVERIES.«register-recovery».lean.RegisterRecovery.Renaming
import Organization.Atoms

/-!
# RegisterRecovery.RenamingOrg — bearer renaming of an interpreted organization (XW-4, full input)

Renaming the bearers in an organization's model `μ` renames its atom signature
(`Org.atoms_ren`): constituency, membership in the ordered meaning, component constituency and
reach are each read at the original bearer.  With `Organization.Atoms.semanticAnswer_eq` and
`RegisterRecovery.verdictA_ren`, a simultaneous renaming of candidate referents, the
organization's model, the bearer literals of constraints, laws and question, preserves the
semantic verdict of Version N's declarative semantics (`semanticAnswer_ren`).  This is the
statement Foundation Register XW-4 left as a paper argument.  Executable routes are not covered
(they are proved equal to `semanticAnswer` on their own classes by N).
-/

set_option linter.unusedVariables false

namespace RegisterRecovery
open Cascade Cascade.Reference Cascade.FinHigraph

variable (σ : Equiv.Perm Nat)

theorem mem_map_perm (l : List Nat) (b : Nat) : b ∈ l.map σ ↔ σ.symm b ∈ l := by
  constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h; simpa using ha
  · intro h; exact List.mem_map.mpr ⟨σ.symm b, h, by simp⟩

/-- Rename the bearers of an organization's model. -/
def Org.ren (O : Org) : Org := { O with μ := fun y => (O.μ y).map σ }

/-- Rename an input: candidate referents, the organization's model, constraints and laws. -/
def Input.ren (I : Input) : Input :=
  { I with cands := I.cands.map (List.map (Option.map σ)),
           org := Org.ren σ I.org,
           constraints := I.constraints.map (Fml.ren σ),
           laws := I.laws.map (Law.ren σ) }

theorem toA_ren (I : Input) : (Input.ren σ I).toA = InputA.ren σ I.toA := rfl

theorem constituentOf_ren {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) (x : Fin n) (b : Nat) :
    ConstituentOf H (fun y => (μ y).map σ) x b ↔ ConstituentOf H μ x (σ.symm b) := by
  unfold ConstituentOf
  simp only [mem_map_perm]

theorem ordMeans_atom_ren {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) (x : Fin n) (b : Nat) :
    OrdMeans H (fun y => (μ y).map σ) x (.atom b) ↔ OrdMeans H μ x (.atom (σ.symm b)) := by
  constructor
  · intro h
    suffices key : ∀ x' (v : Value Nat), OrdMeans H (fun y => (μ y).map σ) x' v → ∀ b', v = .atom b' →
        OrdMeans H μ x' (.atom (σ.symm b')) from key x _ h b rfl
    intro x' v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro b' e; cases e; exact OrdMeans.atom h1 ((mem_map_perm σ _ _).mp h2)
    | union hne hpf hy _ ih => intro b' e; exact OrdMeans.union hne hpf hy (ih b' e)
    | prod _ _ _ => intro b' e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  · intro h
    suffices key : ∀ x' (v : Value Nat), OrdMeans H μ x' v → ∀ c, v = .atom c →
        OrdMeans H (fun y => (μ y).map σ) x' (.atom (σ c)) by
      simpa using key x _ h (σ.symm b) rfl
    intro x' v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro c e; cases e; exact OrdMeans.atom h1 (List.mem_map_of_mem h2)
    | union hne hpf hy _ ih => intro c e; exact OrdMeans.union hne hpf hy (ih c e)
    | prod _ _ _ => intro c e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial

/-- **The atom signature of a renamed organization is the renamed signature.** -/
theorem Org.atoms_ren (O : Org) : (Org.ren σ O).atoms = Atoms.ren σ O.atoms := by
  have hc : ∀ x b, ConstituentOf O.H (fun y => (O.μ y).map σ) x b ↔ ConstituentOf O.H O.μ x (σ.symm b) :=
    constituentOf_ren σ O.H O.μ
  have hm : ∀ x b, OrdMeans O.H (fun y => (O.μ y).map σ) x (.atom b) ↔ OrdMeans O.H O.μ x (.atom (σ.symm b)) :=
    ordMeans_atom_ren σ O.H O.μ
  simp only [Org.atoms, Org.ren, Atoms.ren, Atoms.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext X b; exact propext (exists_congr fun _ => hc _ _)
  · funext X b; exact propext (exists_congr fun _ => hm _ _)
  · funext X c b
    exact propext (exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => hc _ _)
  · funext b Y l
    exact propext (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => and_congr_left fun _ => mem_map_perm σ _ _)

/-- **Input-level bearer renaming (Foundation Register XW-4).**  A simultaneous renaming of the
candidate referents, the organization's model, and the bearer literals of constraints, laws and the
question preserves Version N's semantic verdict. -/
theorem semanticAnswer_ren (I : Input) (q : Question) :
    semanticAnswer (Input.ren σ I) (Question.ren σ q) = semanticAnswer I q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq, toA_ren]
  show Verdict.ofPossible (PossibleAnsA (Org.ren σ I.org).atoms _ _) = _
  rw [Org.atoms_ren, verdictA_ren]

end RegisterRecovery
