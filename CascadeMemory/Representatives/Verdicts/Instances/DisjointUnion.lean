import CascadeMemory.Representatives.Verdicts.Basic
import CascadeMemory.Language.DisjointUnion.PositiveExistential

/-!
# Instance: the disjoint union as a constructed representative

Members are interpretations `Interp σ E`, questions are formulas read as sentences
(`sentSat I φ := sat I Assign.empty φ`), the class is the positive existential formulas, and the
representative is the disjoint union `union Γ` (a constructed case: its verdict is
`sentSat (union Γ)`).  Requirements are again formulas, read as "positive existential and true as
a sentence" (`posSat`).  Certificates come from `split`.

* `unionDecides_iff`: `Language.DisjointUnion.UnionDecides Γ` is `Decides` for this instance.
* `union_certified`: the union's verdict is certified (by `split`).
* `Language.DisjointUnion.exists_of_union` follows from `poss_of_cert` and `joint_of_pairDirected` (an `example`).
* `Language.DisjointUnion.union_decides_iff` follows from the criterion `decides_of_certified_joint`, its converses
  `pairDirected_of_decides` and `nonempty_of_decides`, and `joint_of_pairDirected` (an `example`).
-/

namespace Cascade.Representatives.Instances.DisjointUnion

open Cascade.Language Language.DisjointUnion

variable {σ : Signature} {E : Type}

/-- A formula read as a sentence in an interpretation. -/
def sentSat (I : Interp σ E) (φ : Formula σ) : Prop := sat I Assign.empty φ

/-- The positive existential formulas. -/
def posEx : Set (Formula σ) := {φ | φ.PosEx}

/-- Requirement reading: positive existential and true as a sentence. -/
def posSat (I : Interp σ E) (θ : Formula σ) : Prop := θ.PosEx ∧ sat I Assign.empty θ

theorem sentSat_and (I : Interp σ E) (φ ψ : Formula σ) :
    sentSat I (.and φ ψ) ↔ sentSat I φ ∧ sentSat I ψ := Iff.rfl

theorem posSat_and (I : Interp σ E) (φ ψ : Formula σ) :
    posSat I (.and φ ψ) ↔ posSat I φ ∧ posSat I ψ := by
  show (φ.PosEx ∧ ψ.PosEx) ∧ (sat I Assign.empty φ ∧ sat I Assign.empty ψ) ↔
    (φ.PosEx ∧ sat I Assign.empty φ) ∧ (ψ.PosEx ∧ sat I Assign.empty ψ)
  constructor
  · rintro ⟨⟨h1, h2⟩, s1, s2⟩
    exact ⟨⟨h1, s1⟩, h2, s2⟩
  · rintro ⟨⟨h1, s1⟩, h2, s2⟩
    exact ⟨⟨h1, h2⟩, s1, s2⟩

variable {Γ : Set (Interp σ E)}

theorem unionDecides_iff :
    UnionDecides Γ ↔ Decides sentSat Γ posEx (sentSat (union Γ)) := Iff.rfl

theorem directed_iff_pairDirected : DisjointUnion.Directed Γ ↔ PairDirected sentSat Γ posEx := by
  constructor
  · intro h φ hφ ψ hψ h1 h2
    exact h φ ψ hφ hψ h1 h2
  · intro h φ ψ hφ hψ h1 h2
    exact h φ hφ ψ hψ h1 h2

theorem pairDirected_posSat (h : DisjointUnion.Directed Γ) : PairDirected posSat Γ Set.univ := by
  rintro φ - ψ - ⟨I, hI, hφ, s1⟩ ⟨J, hJ, hψ, s2⟩
  obtain ⟨K, hK, t1, t2⟩ := h φ ψ hφ hψ ⟨I, hI, s1⟩ ⟨J, hJ, s2⟩
  exact ⟨K, hK, ⟨hφ, t1⟩, ⟨hψ, t2⟩⟩

theorem union_certified :
    Certified sentSat Γ posSat posEx (sentSat (union Γ)) := by
  intro φ hφ hs
  obtain ⟨L, g, i⟩ := split φ hφ Assign.empty hs
  refine ⟨L.map Prod.snd, fun r hr => ?_, fun I _ hI => i I Assign.empty fun q hq =>
    (hI q.2 (List.mem_map_of_mem hq)).2⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  obtain ⟨p1, p2, -⟩ := g q hq
  rw [proj_empty] at p2
  exact ⟨q.1.1, q.1.2, p1, p2⟩

theorem joint_posSat (hne : Γ.Nonempty) (hD : DisjointUnion.Directed Γ) : Joint Γ posSat :=
  joint_of_pairDirected (fun φ ψ => .and φ ψ) posSat_and hne (pairDirected_posSat hD)

/-- `exists_of_union` from the criterion: over a nonempty directed family, a positive
existential sentence true in the union is true in some member. -/
example (hne : Γ.Nonempty) (hD : DisjointUnion.Directed Γ) {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat (union Γ) Assign.empty φ) : ∃ I ∈ Γ, sat I Assign.empty φ := by
  obtain ⟨L, hcert⟩ := union_certified φ hφ hs
  exact poss_of_cert hcert (joint_posSat hne hD L.length L le_rfl hcert.1)

/-- `union_decides_iff` from the criterion: `←` is `decides_of_certified_joint` with jointness
from directedness; `→` is its converse, with conjunction `.and` and top question `.tt`. -/
example (hc : ∀ I ∈ Γ, ∀ c, I.const c = none) :
    UnionDecides Γ ↔ Γ.Nonempty ∧ DisjointUnion.Directed Γ := by
  rw [unionDecides_iff]
  constructor
  · intro h
    refine ⟨Representatives.nonempty_of_decides (top := .tt) (by exact trivial) trivial h, ?_⟩
    exact directed_iff_pairDirected.2 <|
      pairDirected_of_decides (fun φ ψ => .and φ ψ) sentSat_and (fun _ h1 _ h2 => ⟨h1, h2⟩)
        (fun _ _ h1 h2 => ⟨h1, h2⟩) h
  · rintro ⟨hne, hD⟩
    exact decides_of_certified_joint (fun φ hφ hp => union_of_exists hc hφ hp) union_certified
      (joint_posSat hne hD)

end Cascade.Representatives.Instances.DisjointUnion
