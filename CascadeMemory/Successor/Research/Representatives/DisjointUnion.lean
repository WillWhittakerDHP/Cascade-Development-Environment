import Research.Representatives.Core
import Research.B1A04.DisjointUnion

/-!
# Instance: the disjoint union as a constructed representative

Members are interpretations `Interp σ E`, questions are formulas read as sentences
(`sentSat I φ := sat I Assign.empty φ`), the class is the positive existential formulas, and the
representative is the disjoint union `B1A04.union Γ` (a constructed case: its verdict is
`sentSat (union Γ)`).  Requirements are again formulas, read as "positive existential and true as
a sentence" (`posSat`).  Certificates come from `B1A04.split`.

* `unionDecides_iff`: B1A04's `UnionDecides Γ` is `Decides` for this instance.
* `union_certified`: the union's verdict is certified (by `split`).
* B1A04's substantive direction `B1A04.exists_of_union`, proved again from `poss_of_cert` and
  `joint_of_pairDirected` (an `example`: the statement has one name, B1A04's).
* B1A04's `union_decides_iff`, proved again from (a), (c) and (d) (an `example`, likewise).

Witness transfer.  The certificate is a list of sentences each true in some member; the member
produced by jointness satisfies `φ` as a sentence, with its own elements as witnesses.  Nothing
here says that a union witness `(k, a)` (or the tuple of union witnesses, which may lie in several
components) is a witness in that member: the questions decided are sentences, not
"this union element witnesses `φ`".
-/

namespace Cascade.Research.Representatives.DisjointUnion

open Cascade.Language Cascade.Research.B1A04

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

/-- B1A04's `UnionDecides` is `Decides` with the union as representative. -/
theorem unionDecides_iff :
    UnionDecides Γ ↔ Decides sentSat Γ posEx (sentSat (union Γ)) := Iff.rfl

/-- B1A04's `Directed` is pairwise directedness on positive existential sentences. -/
theorem directed_iff_pairDirected : Directed Γ ↔ PairDirected sentSat Γ posEx := by
  constructor
  · intro h φ hφ ψ hψ h1 h2
    exact h φ ψ hφ hψ h1 h2
  · intro h φ ψ hφ hψ h1 h2
    exact h φ hφ ψ hψ h1 h2

/-- Directedness gives pairwise directedness of the requirements. -/
theorem pairDirected_posSat (h : Directed Γ) : PairDirected posSat Γ Set.univ := by
  rintro φ - ψ - ⟨I, hI, hφ, s1⟩ ⟨J, hJ, hψ, s2⟩
  obtain ⟨K, hK, t1, t2⟩ := h φ ψ hφ hψ ⟨I, hI, s1⟩ ⟨J, hJ, s2⟩
  exact ⟨K, hK, ⟨hφ, t1⟩, ⟨hψ, t2⟩⟩

/-- **Certificates from `split`.**  Every positive existential sentence true in the union has a
certificate: finitely many positive existential sentences, each true in some member, that
together imply it in every interpretation. -/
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

/-- Over a nonempty directed family, every finite list of separately possible requirements is
jointly satisfied (from `joint_of_pairDirected`). -/
theorem joint_posSat (hne : Γ.Nonempty) (hD : Directed Γ) : Joint Γ posSat :=
  joint_of_pairDirected (fun φ ψ => .and φ ψ) posSat_and hne (pairDirected_posSat hD)

/-- **B1A04's substantive direction, recovered**: over a nonempty directed family, a positive
existential sentence true in the union is true in some member.  (No hypothesis on constants.) -/
example (hne : Γ.Nonempty) (hD : Directed Γ) {φ : Formula σ} (hφ : φ.PosEx)
    (hs : sat (union Γ) Assign.empty φ) : ∃ I ∈ Γ, sat I Assign.empty φ := by
  obtain ⟨L, hcert⟩ := union_certified φ hφ hs
  exact poss_of_cert hcert (joint_posSat hne hD L.length L le_rfl hcert.1)

/-- **B1A04's `union_decides_iff`, recovered from the criterion** (same statement, B1A04's own
`UnionDecides` and `Directed`): `←` is (a) with jointness from (d); `→` is (c) with conjunction
`.and` and top question `.tt`.  The proof does not use `B1A04.union_decides_iff`,
`exists_of_union`, `joint`, `directed_of_decides` or `nonempty_of_decides`; it uses `split`,
`proj_empty` and `union_of_exists`. -/
example (hc : ∀ I ∈ Γ, ∀ c, I.const c = none) :
    UnionDecides Γ ↔ Γ.Nonempty ∧ Directed Γ := by
  rw [unionDecides_iff]
  constructor
  · intro h
    refine ⟨nonempty_of_decides (top := .tt) (by exact trivial) trivial h, ?_⟩
    exact directed_iff_pairDirected.2 <|
      pairDirected_of_decides (fun φ ψ => .and φ ψ) sentSat_and (fun _ h1 _ h2 => ⟨h1, h2⟩)
        (fun _ _ h1 h2 => ⟨h1, h2⟩) h
  · rintro ⟨hne, hD⟩
    exact decides_of_certified_joint (fun φ hφ hp => union_of_exists hc hφ hp) union_certified
      (joint_posSat hne hD)

end Cascade.Research.Representatives.DisjointUnion
