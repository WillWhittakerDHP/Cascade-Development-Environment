import Cascade.PriorArt.Harel
import Cascade.Correspondence.Harel
import Cascade.Org

/-!
# Organization.Perspectives — several classifications of shared bearers in Harel's semantics

A **perspective** classifies bearers (by assembly, by fuel, by manufacturer, …); several
perspectives classify the *same* bearers.  This module asks how such classifications sit in
Harel's semantics (`Cascade.PriorArt.Harel`).  The executable generator of cell organizations and
the product meaning are in `Organization.CellGen`; laws about unnamed bearers in
`Organization.Laws`.

## What is proved
1. **Orthogonal components cannot share constituents**, in two strengths.  Under Harel's printed
   σ⁺ clause (the one `Cascade.Org.wellFormed` checks) no bearer lies in atoms
   **strictly** below two orthogonal components (`printed_const_disjoint`).  Under the reflexive clause no bearer is a constituent of both at all
   (`orth_const_disjoint`).  The printed clause admits exactly the remaining case, a shared bearer
   reaching one component only reflexively (`PrintedClause.printed_admits_shared`, `PrintedClause.not_strict`).
2. **The cell construction** (`CellOrg`) for any perspectives, bearers and relational
   classification: cycle-free, both disjointness clauses, a Harel model, the constituency theorem
   (`cell_const_iff`) under Harel's set-of-entries meaning, no fabricated combination
   (`cell_below_both_iff`), perspective membership (`cell_persp_iff`).  No blob is partitioned
   (`cell_not_partitioned`): only the union clause of Harel's meaning is exercised here.
3. **Possibility versus realization** (`AllowOrg`, `AllowedUnrealized`).
4. **One organization is not a list of single-class alternatives** (`joint_in_one_org`).
5. **A hand-built instance with three perspectives** (`Org3`) and a merge correspondence (`Org3m`, `merge_*`).
   `Org3` is shown to be the generator's output in `Organization.CellGen.org3_is_generated`.
6. Three perspectives with a correlated allowability (`ParityAllowed`), and a supply that
   distinguishes allowed, excluded and not-yet-supplied combinations from realized ones (`Supply`,
   `ThreeStatus`).
-/

namespace Organization.Perspectives
open Cascade.PriorArt.Harel

/-! ## 1. Orthogonal components have disjoint constituents (reflexive clause) -/

section Orth
variable {B : Type} (H : Higraph B) {D : Type} (M : Model H D)

/-- `d` is a constituent of `x`: it lies in the meaning of an atomic reflexive descendant. -/
def Const (x : B) (d : D) : Prop := ∃ a : atoms H, a.1 ∈ sigmaStar H x ∧ d ∈ M.μ a

theorem orth_const_disjoint (hR : ReflexiveOrthogonalDisjoint H) {x y z : B} (hy : y ∈ H.σ x)
    (hz : z ∈ H.σ x) (hc : ¬ SameComponent H x y z) {d : D} (h₁ : Const H M y d)
    (h₂ : Const H M z d) : False := by
  obtain ⟨a, ha, hda⟩ := h₁
  obtain ⟨b, hb, hdb⟩ := h₂
  by_cases hab : a = b
  · subst hab; exact Set.disjoint_left.1 (hR x y z hy hz hc) ha hb
  · exact Set.disjoint_left.1 (M.disjoint a b hab) hda hdb

/-- Strict constituency: through an atom **strictly** below `x`. -/
def ConstPlus (x : B) (d : D) : Prop := ∃ a : atoms H, a.1 ∈ sigmaPlus H x ∧ d ∈ M.μ a

/-- **Under the printed σ⁺ clause**, no bearer lies strictly below two orthogonal components. -/
theorem printed_const_disjoint (hO : OrthogonalDisjoint H) {x y z : B} (hy : y ∈ H.σ x)
    (hz : z ∈ H.σ x) (hc : ¬ SameComponent H x y z) {d : D} (h₁ : ConstPlus H M y d)
    (h₂ : ConstPlus H M z d) : False := by
  obtain ⟨a, ha, hda⟩ := h₁
  obtain ⟨b, hb, hdb⟩ := h₂
  by_cases hab : a = b
  · subst hab; exact Set.disjoint_left.1 (hO x y z hy hz hc) ha hb
  · exact Set.disjoint_left.1 (M.disjoint a b hab) hda hdb

end Orth

/-! **σ⁺ versus σ\***: the printed clause admits a bearer shared by two orthogonal
components. -/
namespace PrintedClause
/-- `0` has subblobs `1`, `2` in **different** components; `2` is also a subblob of `1`. -/
def G : Higraph (Fin 3) where
  σ x := if x = 0 then {1, 2} else if x = 1 then {2} else ∅
  π _ := ⟨fun a b => a = b, ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩
  E := ∅

theorem sigma_two : G.σ 2 = ∅ := by simp [G]

theorem sigmaPlus_two : sigmaPlus G 2 = ∅ := by
  ext z; simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  rw [mem_sigmaPlus_iff] at h
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 h
  have : c ∈ G.σ 2 := hc
  rw [sigma_two] at this; exact this

theorem atom_two : (2 : Fin 3) ∈ atoms G := sigma_two

theorem atom_eq_two {x : Fin 3} (h : x ∈ atoms G) : x = 2 := by
  have h' : G.σ x = ∅ := h
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  rcases hx with rfl | rfl | rfl
  · have : (1 : Fin 3) ∈ G.σ 0 := by simp [G]
    rw [h'] at this; exact this.elim
  · have : (2 : Fin 3) ∈ G.σ 1 := by simp [G]
    rw [h'] at this; exact this.elim
  · rfl

def N : Model G Unit where
  μ _ := Set.univ
  disjoint a b hab :=
    absurd (Subtype.ext ((atom_eq_two a.2).trans (atom_eq_two b.2).symm)) hab

theorem not_same : ¬ SameComponent G 0 1 2 := by
  rintro ⟨h1, h2, h⟩
  have h' : (⟨1, h1⟩ : G.σ 0) = ⟨2, h2⟩ := h
  have : (1 : Fin 3) = 2 := congrArg Subtype.val h'
  exact absurd this (by decide)

/-- **The printed clause holds** (σ⁺ of `2` is empty), yet the bearer `()` is a constituent of both
orthogonal components `1` and `2`. -/
theorem printed_admits_shared :
    OrthogonalDisjoint G ∧ ¬ ReflexiveOrthogonalDisjoint G ∧
      (2 : Fin 3) ∈ G.σ 0 ∧ (1 : Fin 3) ∈ G.σ 0 ∧ Const G N 1 () ∧ Const G N 2 () := by
  have h20 : (2 : Fin 3) ∈ G.σ 0 := by simp [G]
  have h10 : (1 : Fin 3) ∈ G.σ 0 := by simp [G]
  have h21 : (2 : Fin 3) ∈ G.σ 1 := by simp [G]
  refine ⟨?_, ?_, h20, h10, ⟨⟨2, atom_two⟩, ?_, trivial⟩, ⟨⟨2, atom_two⟩, ⟨0, rfl⟩, trivial⟩⟩
  · intro x y z hy hz hc
    -- the only pairs in different components are `1, 2` and `2, 1` below `0`
    have hx : x = 0 := by
      by_contra hx
      by_cases hx1 : x = 1
      · subst hx1
        have hy' : y = 2 := by simpa [G] using hy
        have hz' : z = 2 := by simpa [G] using hz
        subst hy'; subst hz'; exact hc ⟨hy, hz, rfl⟩
      · have : G.σ x = ∅ := by simp [G, hx, hx1]
        rw [this] at hy; exact hy
    subst hx
    have hy' : y = 1 ∨ y = 2 := by simpa [G] using hy
    have hz' : z = 1 ∨ z = 2 := by simpa [G] using hz
    rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl
    · exact absurd ⟨hy, hz, rfl⟩ hc
    · rw [sigmaPlus_two]; exact Set.disjoint_empty _
    · rw [sigmaPlus_two]; exact Set.empty_disjoint _
    · exact absurd ⟨hy, hz, rfl⟩ hc
  · intro h
    have := h 0 1 2 h10 h20 not_same
    have h2a : (2 : Fin 3) ∈ sigmaStar G 1 := ⟨1, 1, rfl, h21⟩
    have h2b : (2 : Fin 3) ∈ sigmaStar G 2 := ⟨0, rfl⟩
    exact Set.disjoint_left.1 this h2a h2b
  · exact ⟨1, 1, rfl, h21⟩

/-- The shared bearer reaches component `2` only reflexively: the boundary of
`printed_const_disjoint` is exact. -/
theorem not_strict : ¬ ConstPlus G N 2 () := by
  rintro ⟨a, ha, -⟩
  rw [sigmaPlus_two] at ha; exact ha
end PrintedClause

/-! ## 2. The cell construction, for any perspectives and relational classifications -/

section Cells
variable {β P : Type} {Cl : P → Type} (cls : (p : P) → β → Cl p → Prop)

/-- The signature of a bearer: for each perspective, the set of its classes. -/
def sig (b : β) : (p : P) → Set (Cl p) := fun p => {c | cls p b c}

/-- Realized signatures only: no cell is manufactured for a combination no bearer has. -/
def RSig : Type := {s : (p : P) → Set (Cl p) // ∃ b, sig cls b = s}

/-- Blobs of the cell organization. -/
inductive Blob (cls : (p : P) → β → Cl p → Prop) where
  | root
  | persp (p : P)
  | cls (p : P) (c : Cl p)
  | cell (s : RSig cls)

/-- Immediate subblobs. -/
def cellσ : Blob cls → Set (Blob cls)
  | .root => {x | ∃ p, x = .persp p}
  | .persp p => {x | ∃ c, x = .cls p c}
  | .cls p c => {x | ∃ s : RSig cls, c ∈ s.1 p ∧ x = .cell s}
  | .cell _ => ∅

/-- The cell organization: one orthogonal component everywhere (no blob is partitioned), no edges. -/
def CellOrg : Higraph (Blob cls) where
  σ := cellσ cls
  π _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  E := ∅

def rank : Blob cls → ℕ
  | .root => 3
  | .persp _ => 2
  | .cls _ _ => 1
  | .cell _ => 0

theorem rank_child {x y : Blob cls} (h : child (CellOrg cls) x y) : rank cls y < rank cls x := by
  cases x with
  | root => obtain ⟨p, rfl⟩ := h; simp [rank]
  | persp p => obtain ⟨c, rfl⟩ := h; simp [rank]
  | cls p c => obtain ⟨s, -, rfl⟩ := h; simp [rank]
  | cell s => exact absurd h (Set.notMem_empty y)

theorem rank_tc {x y : Blob cls} (h : Relation.TransGen (child (CellOrg cls)) x y) :
    rank cls y < rank cls x := by
  induction h with
  | single h => exact rank_child cls h
  | tail _ h ih => exact lt_trans (rank_child cls h) ih

theorem cell_cycleFree : CycleFree (CellOrg cls) := fun x hx =>
  lt_irrefl _ (rank_tc cls ((mem_sigmaPlus_iff _ x x).1 hx))

theorem cell_sameComponent {x y z : Blob cls} (hy : y ∈ (CellOrg cls).σ x)
    (hz : z ∈ (CellOrg cls).σ x) : SameComponent (CellOrg cls) x y z := ⟨hy, hz, trivial⟩

theorem cell_reflexiveOD : ReflexiveOrthogonalDisjoint (CellOrg cls) :=
  fun _ _ _ hy hz hc => absurd (cell_sameComponent cls hy hz) hc

theorem cell_orthogonalDisjoint : OrthogonalDisjoint (CellOrg cls) :=
  orthogonalDisjoint_of_reflexive _ (cell_reflexiveOD cls)

theorem cell_not_partitioned (x : Blob cls) : ¬ Partitioned (CellOrg cls) x :=
  fun ⟨_, _, h⟩ => h trivial

/-- The meaning of an atom: the bearers with that signature (empty for non-cell atoms). -/
def cellμ : Blob cls → Set β
  | .cell s => {b | sig cls b = s.1}
  | _ => ∅

/-- **The cell model is a Harel model**: distinct atoms have disjoint meanings. -/
def cellModel : Model (CellOrg cls) β where
  μ a := cellμ cls a.1
  disjoint a b hab := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
    cases a with
    | cell s =>
      cases b with
      | cell t =>
        rw [Set.disjoint_left]
        intro d hd hd'
        apply hab; apply Subtype.ext; simp only
        have : s.1 = t.1 := (hd : sig cls d = s.1).symm.trans hd'
        rw [Subtype.ext this]
      | _ => exact Set.disjoint_empty _
    | _ => exact Set.empty_disjoint _

theorem cell_atom (s : RSig cls) : Blob.cell s ∈ atoms (CellOrg cls) := rfl

/-- Reflexive descent from a class blob reaches only itself or cells containing the class. -/
theorem rtg_from_cls {p : P} {c : Cl p} {y : Blob cls}
    (h : Relation.ReflTransGen (child (CellOrg cls)) (.cls p c) y) :
    y = .cls p c ∨ ∃ s : RSig cls, c ∈ s.1 p ∧ y = .cell s := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ⟨s, _, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := h; exact Or.inr ⟨s, hs, rfl⟩
    · exact absurd h (Set.notMem_empty _)

/-- **The constituency theorem**: a bearer is a constituent of class `(p, c)` — under Harel's own
set-of-entries meaning, here the union clause — iff the supplied classification puts it there. -/
theorem cell_const_iff (p : P) (c : Cl p) (d : β) :
    SetMeans (CellOrg cls) (cellModel cls) (.cls p c) (.atom d) ↔ cls p d c := by
  rw [setMeans_atom_iff_of_unpartitioned _ _ (fun y _ => cell_not_partitioned cls y)]
  constructor
  · rintro ⟨⟨a, ha⟩, hr, hd⟩
    rcases rtg_from_cls cls hr with h | ⟨s, hs, h⟩
    · subst h; exact absurd hd (Set.notMem_empty d)
    · subst h
      have hd' : sig cls d = s.1 := hd
      rw [← hd'] at hs; exact hs
  · intro h
    let s : RSig cls := ⟨sig cls d, d, rfl⟩
    exact ⟨⟨.cell s, cell_atom cls s⟩, .single ⟨s, h, rfl⟩, rfl⟩

/-- **No fabricated combination**: a cell lies below two classes iff some bearer has both. -/
theorem cell_below_both_iff {p p' : P} (c : Cl p) (c' : Cl p') :
    (∃ s : RSig cls, Blob.cell s ∈ (CellOrg cls).σ (.cls p c) ∧
        Blob.cell s ∈ (CellOrg cls).σ (.cls p' c')) ↔ ∃ d, cls p d c ∧ cls p' d c' := by
  constructor
  · rintro ⟨s, ⟨s₁, h₁, e₁⟩, ⟨s₂, h₂, e₂⟩⟩
    cases e₁; cases e₂
    obtain ⟨d, hd⟩ := s.2
    refine ⟨d, ?_, ?_⟩
    · have : c ∈ sig cls d p := by rw [hd]; exact h₁
      exact this
    · have : c' ∈ sig cls d p' := by rw [hd]; exact h₂
      exact this
  · rintro ⟨d, h, h'⟩
    let s : RSig cls := ⟨sig cls d, d, rfl⟩
    exact ⟨s, ⟨s, h, rfl⟩, ⟨s, h', rfl⟩⟩

/-- Perspective membership is being classified in that perspective. -/
theorem cell_persp_iff (p : P) (d : β) :
    SetMeans (CellOrg cls) (cellModel cls) (.persp p) (.atom d) ↔ ∃ c, cls p d c := by
  constructor
  · intro h
    cases h with
    | atom hx _ =>
      -- `persp p` is an atom only if it has no classes; its meaning is then empty
      exact absurd ‹d ∈ _› (Set.notMem_empty d)
    | union _ _ hy hv =>
      obtain ⟨c, rfl⟩ := hy
      exact ⟨c, (cell_const_iff cls p c d).1 hv⟩
  · rintro ⟨c, h⟩
    refine SetMeans.union (fun hA => ?_) (cell_not_partitioned cls _) ⟨c, rfl⟩
      ((cell_const_iff cls p c d).2 h)
    have : (CellOrg cls).σ (.persp p) = ∅ := hA
    have hm : Blob.cls p c ∈ (CellOrg cls).σ (.persp p) := ⟨c, rfl⟩
    rw [this] at hm; exact hm

end Cells

/-! ## 3. Possibility versus realization: cells for allowed signatures -/

section Allowed
variable {β P : Type} {Cl : P → Type} (cls : (p : P) → β → Cl p → Prop)
  (allow : Set ((p : P) → Set (Cl p)))

/-- Allowed signatures (a supplied possibility structure, independent of the bearers). -/
def ASig : Type := {s : (p : P) → Set (Cl p) // s ∈ allow}

inductive ABlob (allow : Set ((p : P) → Set (Cl p))) where
  | root
  | persp (p : P)
  | cls (p : P) (c : Cl p)
  | cell (s : ASig allow)

def aσ : ABlob allow → Set (ABlob allow)
  | .root => {x | ∃ p, x = .persp p}
  | .persp p => {x | ∃ c, x = .cls p c}
  | .cls p c => {x | ∃ s : ASig allow, c ∈ s.1 p ∧ x = .cell s}
  | .cell _ => ∅

/-- The organization of possibilities: cells for every allowed signature. -/
def AllowOrg : Higraph (ABlob allow) where
  σ := aσ allow
  π _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  E := ∅

theorem allow_not_partitioned (x : ABlob allow) : ¬ Partitioned (AllowOrg allow) x :=
  fun ⟨_, _, h⟩ => h trivial

def aμ : ABlob allow → Set β
  | .cell s => {b | sig cls b = s.1}
  | _ => ∅

def allowModel : Model (AllowOrg allow) β where
  μ a := aμ cls allow a.1
  disjoint a b hab := by
    obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
    cases a with
    | cell s =>
      cases b with
      | cell t =>
        rw [Set.disjoint_left]
        intro d hd hd'
        apply hab; apply Subtype.ext; simp only
        have : s.1 = t.1 := (hd : sig cls d = s.1).symm.trans hd'
        rw [Subtype.ext this]
      | _ => exact Set.disjoint_empty _
    | _ => exact Set.empty_disjoint _

/-- **A cell lies below two classes iff some allowed signature has both** — whatever bearers exist. -/
theorem allow_below_both_iff {p p' : P} (c : Cl p) (c' : Cl p') :
    (∃ s : ASig allow, ABlob.cell s ∈ (AllowOrg allow).σ (.cls p c) ∧
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls p' c')) ↔ ∃ s ∈ allow, c ∈ s p ∧ c' ∈ s p' := by
  constructor
  · rintro ⟨s, ⟨s₁, h₁, e₁⟩, ⟨s₂, h₂, e₂⟩⟩
    cases e₁; cases e₂
    exact ⟨s.1, s.2, h₁, h₂⟩
  · rintro ⟨s, hs, h, h'⟩
    exact ⟨⟨s, hs⟩, ⟨_, h, rfl⟩, ⟨_, h', rfl⟩⟩

theorem rtg_from_acls {p : P} {c : Cl p} {y : ABlob allow}
    (h : Relation.ReflTransGen (child (AllowOrg allow)) (.cls p c) y) :
    y = .cls p c ∨ ∃ s : ASig allow, c ∈ s.1 p ∧ y = .cell s := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases ih with rfl | ⟨s, _, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := h; exact Or.inr ⟨s, hs, rfl⟩
    · exact absurd h (Set.notMem_empty _)

/-- **Constituency is unchanged** when every realized signature is allowed. -/
theorem allow_const_iff (hreal : ∀ b, sig cls b ∈ allow) (p : P) (c : Cl p) (d : β) :
    SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d) ↔ cls p d c := by
  rw [setMeans_atom_iff_of_unpartitioned _ _ (fun y _ => allow_not_partitioned allow y)]
  constructor
  · rintro ⟨⟨a, ha⟩, hr, hd⟩
    rcases rtg_from_acls allow hr with h | ⟨s, hs, h⟩
    · subst h; exact absurd hd (Set.notMem_empty d)
    · subst h
      have hd' : sig cls d = s.1 := hd
      rw [← hd'] at hs; exact hs
  · intro h
    let s : ASig allow := ⟨sig cls d, hreal d⟩
    exact ⟨⟨.cell s, rfl⟩, .single ⟨s, h, rfl⟩, rfl⟩

/-- **A realized but disallowed signature drops its bearer silently**: a bearer whose signature is not allowed is a constituent of no class.  `AllowOrg`
reports no inconsistency; detecting one is the caller's obligation. -/
theorem allow_disallowed_nowhere {d : β} (hd : sig cls d ∉ allow) (p : P) (c : Cl p) :
    ¬ SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d) := by
  rw [setMeans_atom_iff_of_unpartitioned _ _ (fun y _ => allow_not_partitioned allow y)]
  rintro ⟨⟨a, ha⟩, hr, hm⟩
  rcases rtg_from_acls allow hr with h | ⟨s, -, h⟩
  · subst h; exact absurd hm (Set.notMem_empty d)
  · subst h
    have hd' : sig cls d = s.1 := hm
    exact hd (hd' ▸ s.2)

end Allowed

/-! **Allowed but unrealized**: two perspectives (`false` = assembly, `true` = fuel) with classes `false` (A1/F1) and
`true` (A2/F2).  Allowed signatures: (A1, F1) and (A2, F2).  One bearer, of signature (A1, F1). -/
namespace AllowedUnrealized
def s₁ : Bool → Set Bool := fun _ => {false}
def s₂ : Bool → Set Bool := fun _ => {true}
def allow : Set (Bool → Set Bool) := {s₁, s₂}
def cls : (p : Bool) → Unit → Bool → Prop := fun _ _ c => c = false

theorem realized_allowed : ∀ b, sig cls b ∈ allow := by
  intro b; left; funext p; ext c; simp [sig, cls, s₁]

/-- Both marginals are allowed (A1 with something, F2 with something)… -/
theorem marginals_allowed : (∃ s ∈ allow, false ∈ s false) ∧ (∃ s ∈ allow, true ∈ s true) :=
  ⟨⟨s₁, Or.inl rfl, rfl⟩, ⟨s₂, Or.inr rfl, rfl⟩⟩

/-- …but the cross-combination A1 ∧ F2 is not allowed: **impossible** in the organization of
possibilities. -/
theorem cross_not_allowed : ¬ ∃ s ∈ allow, false ∈ s false ∧ true ∈ s true := by
  rintro ⟨s, hs, h1, h2⟩
  rcases hs with rfl | rfl
  · exact absurd h2 (by simp [s₁])
  · exact absurd h1 (by simp [s₂])

/-- A2 ∧ F2 is allowed — a cell exists below both classes — although no bearer realizes it. -/
theorem allowed_unrealized :
    (∃ s : ASig allow, ABlob.cell s ∈ (AllowOrg allow).σ (.cls false true) ∧
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls true true)) ∧
      ¬ ∃ d, cls false d true ∧ cls true d true :=
  ⟨(allow_below_both_iff allow (p := false) (p' := true) true true).2 ⟨s₂, Or.inr rfl, rfl, rfl⟩,
    fun ⟨_, h, _⟩ => absurd h (by simp [cls])⟩

/-- In the realized-cell organization the two cases look the same: neither A2 ∧ F2 nor A1 ∧ F2 has
a cell. -/
theorem realized_indistinguishable :
    (¬ ∃ s : RSig cls, Blob.cell s ∈ (CellOrg cls).σ (.cls false true) ∧
        Blob.cell s ∈ (CellOrg cls).σ (.cls true true)) ∧
      (¬ ∃ s : RSig cls, Blob.cell s ∈ (CellOrg cls).σ (.cls false false) ∧
        Blob.cell s ∈ (CellOrg cls).σ (.cls true true)) := by
  constructor
  · rw [cell_below_both_iff]; rintro ⟨_, h, _⟩; exact absurd h (by simp [cls])
  · rw [cell_below_both_iff]; rintro ⟨_, _, h⟩; exact absurd h (by simp [cls])
end AllowedUnrealized

/-! ## 4. An instance with three perspectives -/

open Cascade Cascade.FinHigraph

/-- Blobs: `0` root; perspectives `1` assembly, `2` electrical, `3` fuel; classes `4 A1`, `5 A2`,
`6 E1`, `7 E2`, `8 F1`, `9 F2`; cells `10 … 13`, one per realized signature:
bearer `100`: A1, E1, F1; bearer `101`: A1, E1 **and** E2 (overlapping), F1; bearer `102`: A2, E2, F2;
bearer `103`: A2, E1, unclassified by fuel. -/
abbrev H3 : FinHigraph 14 :=
  ⟨fun x => match x.val with
    | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [6, 7] | 3 => [8, 9]
    | 4 => [10, 11] | 5 => [12, 13] | 6 => [10, 11, 13] | 7 => [11, 12] | 8 => [10, 11]
    | 9 => [12] | _ => [],
   fun _ _ => 0, []⟩

abbrev Org3 : Org := ⟨14, H3, fun x => match x.val with
  | 10 => [100] | 11 => [101] | 12 => [102] | 13 => [103] | _ => []⟩

theorem org3_wellFormed : Org3.wellFormed = true := by decide

theorem org3_disjointStar : H3.disjointStar = true := by decide

/-- Through the higraph correspondence: the source higraph satisfies Harel's printed and reflexive clauses. -/
theorem org3_source_reflexiveOD :
    CycleFree (Cascade.Correspondence.Harel.toSource H3) ∧
      ReflexiveOrthogonalDisjoint (Cascade.Correspondence.Harel.toSource H3) ∧
      OrthogonalDisjoint (Cascade.Correspondence.Harel.toSource H3) := by
  have hc : H3.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  refine ⟨Cascade.Correspondence.Harel.cycleFree_of_check H3 hc, ?_, ?_⟩
  · exact (Cascade.Correspondence.Harel.reflexiveOrthogonalDisjoint_iff H3 hc).1 org3_disjointStar
  · exact orthogonalDisjoint_of_reflexive _
      ((Cascade.Correspondence.Harel.reflexiveOrthogonalDisjoint_iff H3 hc).1 org3_disjointStar)

theorem org3_constSets :
    Org3.constSet 4 = [100, 101] ∧ Org3.constSet 6 = [100, 101, 103] ∧
      Org3.constSet 7 = [101, 102] ∧ Org3.constSet 3 = [100, 101, 102] ∧
      Org3.constSet 9 = [102] := by decide

/-- Constituency, read through `mem_constSet`: bearer `101` is in both electrical
classes; bearer `103` is in no fuel class. -/
theorem org3_constituents :
    ConstituentOf Org3.H Org3.μ 6 101 ∧ ConstituentOf Org3.H Org3.μ 7 101 ∧
      ¬ ConstituentOf Org3.H Org3.μ 3 103 := by
  have hc : Org3.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  refine ⟨(Org3.mem_constSet hc 6 101).1 (by decide), (Org3.mem_constSet hc 7 101).1 (by decide),
    fun h => absurd ((Org3.mem_constSet hc 3 103).2 h) (by decide)⟩

/-- Both marginals inhabited, the cross-combination A1 ∧ F2 has no constituent: **unrealized, not
impossible** (whether it is allowed is a separate supply: `AllowedUnrealized`). -/
theorem org3_no_A1F2 :
    (Org3.constSet 4 ≠ []) ∧ (Org3.constSet 9 ≠ []) ∧
      ∀ b, ¬ (ConstituentOf Org3.H Org3.μ 4 b ∧ ConstituentOf Org3.H Org3.μ 9 b) := by
  have hc : Org3.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  refine ⟨by decide, by decide, fun b ⟨h4, h9⟩ => ?_⟩
  have h4' := (Org3.mem_constSet hc 4 b).2 h4
  have h9' := (Org3.mem_constSet hc 9 b).2 h9
  rw [org3_constSets.1] at h4'
  rw [org3_constSets.2.2.2.2] at h9'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4' h9'
  omega

/-- **One organization with several perspectives is not a list of single-class alternatives**:
bearer `101` is in both electrical classes of `Org3` at once; a list of single-class alternatives
puts it in each class in some alternative and in both in none. -/
theorem joint_in_one_org :
    (ConstituentOf Org3.H Org3.μ 6 101 ∧ ConstituentOf Org3.H Org3.μ 7 101) ∧
      let alts : List (ℕ → Fin 14) := [fun _ => 6, fun _ => 7]
      (∃ a ∈ alts, a 101 = 6) ∧ (∃ a ∈ alts, a 101 = 7) ∧ ¬ ∃ a ∈ alts, a 101 = 6 ∧ a 101 = 7 := by
  refine ⟨⟨org3_constituents.1, org3_constituents.2.1⟩, ⟨_, List.mem_cons_self .., rfl⟩,
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩, ?_⟩
  rintro ⟨a, -, h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)

/-! ## 5. A Harel correspondence: merging two classes of one perspective

`Org3m` coarsens the electrical perspective of `Org3`: the classes `E1` (`6`) and `E2` (`7`) are
merged into one class `E` (`6`); blob `7` is kept as an empty atom so that the blob numbering is
shared.  The redescription on blobs is `gm` (`7 ↦ 6`, all else fixed). -/

abbrev H3m : FinHigraph 14 :=
  ⟨fun x => match x.val with
    | 0 => [1, 2, 3] | 1 => [4, 5] | 2 => [6] | 3 => [8, 9]
    | 4 => [10, 11] | 5 => [12, 13] | 6 => [10, 11, 12, 13] | 8 => [10, 11]
    | 9 => [12] | _ => [],
   fun _ _ => 0, []⟩

abbrev Org3m : Org := ⟨14, H3m, Org3.μ⟩

def gm (x : Fin 14) : Fin 14 := if x = 7 then 6 else x

theorem org3m_wellFormed : Org3m.wellFormed = true := by decide

/-- **Constituency is transported along the merge** (existential transport, every blob, every
bearer), checked on the executable constituent sets. -/
theorem merge_transports_check :
    ∀ x : Fin 14, ∀ b ∈ Org3.constSet x, b ∈ Org3m.constSet (gm x) := by decide

theorem merge_transports (x : Fin 14) (b : Nat) (h : ConstituentOf Org3.H Org3.μ x b) :
    ConstituentOf Org3m.H Org3m.μ (gm x) b := by
  have hc : Org3.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  have hc' : Org3m.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3m org3m_wellFormed
  exact (Org3m.mem_constSet hc' (gm x) b).1
    (merge_transports_check x b ((Org3.mem_constSet hc x b).2 h))

/-- **The converse fails**: bearer `102` is a constituent of the merged class `E` without being a
constituent of the fine class `E1` that maps to it. -/
theorem merge_not_reflect :
    ConstituentOf Org3m.H Org3m.μ (gm 6) 102 ∧ ¬ ConstituentOf Org3.H Org3.μ 6 102 := by
  have hc : Org3.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  have hc' : Org3m.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3m org3m_wellFormed
  exact ⟨(Org3m.mem_constSet hc' _ 102).1 (by decide),
    fun h => absurd ((Org3.mem_constSet hc 6 102).2 h) (by decide)⟩

/-- **The merge forgets a distinction the fine organization draws**: in `Org3` bearer `101` is in
both electrical classes and `100` in only one; after the merge both are simply in `E`. -/
theorem merge_forgets_overlap :
    (ConstituentOf Org3.H Org3.μ 7 101 ∧ ¬ ConstituentOf Org3.H Org3.μ 7 100) ∧
      (ConstituentOf Org3m.H Org3m.μ (gm 7) 101 ∧ ConstituentOf Org3m.H Org3m.μ (gm 7) 100) := by
  have hc : Org3.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3 org3_wellFormed
  have hc' : Org3m.H.acyclicCheck = true := Org.acyclic_of_wellFormed Org3m org3m_wellFormed
  exact ⟨⟨(Org3.mem_constSet hc 7 101).1 (by decide),
      fun h => absurd ((Org3.mem_constSet hc 7 100).2 h) (by decide)⟩,
    (Org3m.mem_constSet hc' _ 101).1 (by decide), (Org3m.mem_constSet hc' _ 100).1 (by decide)⟩

/-! ## 6. Several classes at once, three perspectives, and a three-valued supply -/

section AllowedMany
variable {β P : Type} {Cl : P → Type} (allow : Set ((p : P) → Set (Cl p)))

/-- **A cell lies below every class of a set `T` iff some allowed signature has all of them.**
(`allow_below_both_iff` is the two-class case.) -/
theorem allow_below_iff (T : Set ((p : P) × Cl p)) :
    (∃ s : ASig allow, ∀ t ∈ T, ABlob.cell s ∈ (AllowOrg allow).σ (.cls t.1 t.2)) ↔
      ∃ s ∈ allow, ∀ t ∈ T, t.2 ∈ s t.1 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.1, s.2, fun t ht => ?_⟩
    obtain ⟨s', h', e'⟩ := hs t ht
    cases e'; exact h'
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨s, hs⟩, fun t ht => ⟨_, h t ht, rfl⟩⟩

end AllowedMany

/-! **Pairwise allowed, jointly excluded**: three perspectives (`0` assembly, `1` electrical, `2` fuel), two classes each
(`false`, `true`).  Allowed signatures: one class per perspective, with even parity.  Every *pair*
of classes from two different perspectives is allowed together, but the triple
`(true, true, true)` is not: pairwise possibility does not give joint possibility (the allowability
analogue of a cycle of pairwise compatibilities with no global assembly, `Cascade.Assembly`). -/
namespace ParityAllowed

/-- The single-valued signature with classes `a`, `e`, `f`. -/
def sv (a e f : Bool) : Fin 3 → Set Bool := fun p => if p = 0 then {a} else if p = 1 then {e} else {f}

/-- Allowed: single-valued signatures of even parity. -/
def allow : Set (Fin 3 → Set Bool) := {s | ∃ a e f : Bool, s = sv a e f ∧ (a ^^ e ^^ f) = false}

theorem mem_sv_zero {a e f c : Bool} : c ∈ sv a e f 0 ↔ c = a := by simp [sv]
theorem mem_sv_one {a e f c : Bool} : c ∈ sv a e f 1 ↔ c = e := by simp [sv]
theorem mem_sv_two {a e f c : Bool} : c ∈ sv a e f 2 ↔ c = f := by simp [sv]

/-- Every pair of classes of perspectives `0` and `1` is allowed together (the third is chosen to
fix parity); likewise for `0, 2` and `1, 2`. -/
theorem pairs_allowed (x y : Bool) :
    (∃ s ∈ allow, x ∈ s 0 ∧ y ∈ s 1) ∧ (∃ s ∈ allow, x ∈ s 0 ∧ y ∈ s 2) ∧
      (∃ s ∈ allow, x ∈ s 1 ∧ y ∈ s 2) := by
  refine ⟨⟨sv x y (x ^^ y), ⟨x, y, x ^^ y, rfl, ?_⟩, mem_sv_zero.2 rfl, mem_sv_one.2 rfl⟩,
    ⟨sv x (x ^^ y) y, ⟨x, x ^^ y, y, rfl, ?_⟩, mem_sv_zero.2 rfl, mem_sv_two.2 rfl⟩,
    ⟨sv (x ^^ y) x y, ⟨x ^^ y, x, y, rfl, ?_⟩, mem_sv_one.2 rfl, mem_sv_two.2 rfl⟩⟩ <;>
    cases x <;> cases y <;> decide

/-- …but no allowed signature has all three `true` classes. -/
theorem triple_not_allowed : ¬ ∃ s ∈ allow, true ∈ s 0 ∧ true ∈ s 1 ∧ true ∈ s 2 := by
  rintro ⟨s, ⟨a, e, f, rfl, hp⟩, h0, h1, h2⟩
  rw [mem_sv_zero] at h0; rw [mem_sv_one] at h1; rw [mem_sv_two] at h2
  subst h0; subst h1; subst h2; exact absurd hp (by decide)

/-- **Pairwise cells, no joint cell**, in the organization of possibilities. -/
theorem pairwise_not_joint :
    (∃ s : ASig allow, ABlob.cell s ∈ (AllowOrg allow).σ (.cls 0 true) ∧
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls 1 true)) ∧
      (∃ s : ASig allow, ABlob.cell s ∈ (AllowOrg allow).σ (.cls 0 true) ∧
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls 2 true)) ∧
      (∃ s : ASig allow, ABlob.cell s ∈ (AllowOrg allow).σ (.cls 1 true) ∧
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls 2 true)) ∧
      ¬ ∃ s : ASig allow, ∀ t ∈ ({⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩} : Set ((_ : Fin 3) × Bool)),
        ABlob.cell s ∈ (AllowOrg allow).σ (.cls t.1 t.2) := by
  refine ⟨(allow_below_both_iff allow (p := 0) (p' := 1) true true).2 (pairs_allowed true true).1,
    (allow_below_both_iff allow (p := 0) (p' := 2) true true).2 (pairs_allowed true true).2.1,
    (allow_below_both_iff allow (p := 1) (p' := 2) true true).2 (pairs_allowed true true).2.2, ?_⟩
  rw [allow_below_iff]
  rintro ⟨s, hs, h⟩
  exact triple_not_allowed ⟨s, hs, h ⟨0, true⟩ (by simp), h ⟨1, true⟩ (by simp),
    h ⟨2, true⟩ (by simp)⟩

/-- Two bearers: `0` with classes `(true, true, false)`, `1` with `(false, false, false)`.  Both
signatures are allowed, so constituency in the organization of possibilities is the
classification (`allow_const_iff`). -/
def cls : (p : Fin 3) → Fin 2 → Bool → Prop := fun p b c =>
  if b = 0 then c = (if p = 2 then false else true) else c = false

theorem sig_zero : sig cls 0 = sv true true false := by
  funext p; ext c; fin_cases p <;> simp [sig, cls, sv]
theorem sig_one : sig cls 1 = sv false false false := by
  funext p; ext c; fin_cases p <;> simp [sig, cls, sv]

theorem realized_allowed : ∀ b, sig cls b ∈ allow := by
  intro b; fin_cases b
  · exact ⟨true, true, false, sig_zero, by decide⟩
  · exact ⟨false, false, false, sig_one, by decide⟩

/-- An allowed combination no bearer realizes: assembly `true` with fuel `true`. -/
theorem allowed_unrealized :
    (∃ s ∈ allow, true ∈ s 0 ∧ true ∈ s 2) ∧ ¬ ∃ b, cls 0 b true ∧ cls 2 b true := by
  refine ⟨(pairs_allowed true true).2.1, ?_⟩
  rintro ⟨b, h0, h2⟩; fin_cases b <;> simp [cls] at h0 h2

theorem const_is_classification (p : Fin 3) (c : Bool) (d : Fin 2) :
    SetMeans (AllowOrg allow) (allowModel cls allow) (.cls p c) (.atom d) ↔ cls p d c :=
  allow_const_iff cls allow realized_allowed p c d

end ParityAllowed

/-! ### A three-valued supply of combinations

Realized combinations come from the bearers.  A **supply** declares some single-valued signatures
**allowed** and others **excluded**; the rest are **not yet supplied**.  Two organizations of
possibilities follow from one supply: the *firm* one (cells for allowed signatures only) and the
*open* one (cells for every single-valued signature not excluded).  An unsupplied combination is a
cell of the open organization and not of the firm one; an excluded one is a cell of neither; a
realized but excluded signature makes the supply inconsistent with the bearers, and is silently
dropped by the open organization (`allow_disallowed_nowhere`), so consistency must be checked. -/

section Supply
variable {β P : Type} {Cl : P → Type}

/-- A supply of allowed and excluded signatures, kept disjoint. -/
structure Supply (P : Type) (Cl : P → Type) where
  allowed : Set ((p : P) → Set (Cl p))
  excluded : Set ((p : P) → Set (Cl p))
  disj : Disjoint allowed excluded

/-- Single-valued signatures: exactly one class in every perspective. -/
def SingleValued (s : (p : P) → Set (Cl p)) : Prop := ∀ p, ∃ c, s p = {c}

/-- The open organization's allowed set: single-valued and not excluded. -/
def Supply.openAllow (S : Supply P Cl) : Set ((p : P) → Set (Cl p)) :=
  {s | SingleValued s ∧ s ∉ S.excluded}

/-- The bearers are consistent with the supply: no realized signature is excluded. -/
def Supply.Consistent (S : Supply P Cl) (cls : (p : P) → β → Cl p → Prop) : Prop :=
  ∀ b, sig cls b ∉ S.excluded

/-- An unsupplied single-valued signature is possible in the open organization and not in the
firm one. -/
theorem Supply.unsupplied_open_not_firm (S : Supply P Cl) {s : (p : P) → Set (Cl p)}
    (hs : SingleValued s) (ha : s ∉ S.allowed) (hx : s ∉ S.excluded) :
    s ∈ S.openAllow ∧ s ∉ S.allowed := ⟨⟨hs, hx⟩, ha⟩

/-- An excluded signature is possible in neither organization. -/
theorem Supply.excluded_nowhere (S : Supply P Cl) {s : (p : P) → Set (Cl p)} (hx : s ∈ S.excluded) :
    s ∉ S.openAllow ∧ s ∉ S.allowed :=
  ⟨fun h => h.2 hx, fun h => Set.disjoint_left.1 S.disj h hx⟩

/-- **An inconsistent supply drops a realized bearer**: if a bearer realizes an excluded
signature, it is a constituent of no class of the open organization. -/
theorem Supply.inconsistent_drops (S : Supply P Cl) (cls : (p : P) → β → Cl p → Prop) {d : β}
    (hd : sig cls d ∈ S.excluded) (p : P) (c : Cl p) :
    ¬ SetMeans (AllowOrg S.openAllow) (allowModel cls S.openAllow) (.cls p c) (.atom d) :=
  allow_disallowed_nowhere cls S.openAllow (fun h => h.2 hd) p c

end Supply

/-! **Three statuses**: the perspectives of `AllowedUnrealized` (assembly `false`, fuel `true`; classes `false` = A1/F1,
`true` = A2/F2) under a three-valued supply: (A1, F1) allowed, (A1, F2) excluded, (A2, F1) and
(A2, F2) not supplied. -/
namespace ThreeStatus

def sv (a f : Bool) : Bool → Set Bool := fun p => if p then {f} else {a}

theorem sv_single (a f : Bool) : SingleValued (sv a f) := fun p => by cases p <;> exact ⟨_, rfl⟩

theorem sv_inj {a f a' f' : Bool} (h : sv a f = sv a' f') : a = a' ∧ f = f' := by
  have h0 := congrFun h false; have h1 := congrFun h true
  simp only [sv, Bool.false_eq_true, ite_false, ite_true, Set.singleton_eq_singleton_iff] at h0 h1
  exact ⟨h0, h1⟩

def S : Supply Bool (fun _ => Bool) where
  allowed := {sv false false}
  excluded := {sv false true}
  disj := by
    rw [Set.disjoint_singleton]; intro h; exact absurd (sv_inj h).2 (by decide)

/-- (A2, F2) is unsupplied: open, not firm. -/
theorem a2f2_unsupplied : sv true true ∈ S.openAllow ∧ sv true true ∉ S.allowed := by
  refine S.unsupplied_open_not_firm (sv_single _ _) ?_ ?_
  · intro h; exact absurd (sv_inj h).1 (by decide)
  · intro h; exact absurd (sv_inj h).1 (by decide)

/-- (A1, F2) is excluded: possible in neither organization. -/
theorem a1f2_excluded : sv false true ∉ S.openAllow ∧ sv false true ∉ S.allowed :=
  S.excluded_nowhere rfl

/-- In the open organization a cell lies below A2 and F2; in the firm one none does. -/
theorem open_cell_firm_none :
    (∃ s : ASig S.openAllow, ABlob.cell s ∈ (AllowOrg S.openAllow).σ (.cls false true) ∧
        ABlob.cell s ∈ (AllowOrg S.openAllow).σ (.cls true true)) ∧
      ¬ ∃ s : ASig S.allowed, ABlob.cell s ∈ (AllowOrg S.allowed).σ (.cls false true) ∧
        ABlob.cell s ∈ (AllowOrg S.allowed).σ (.cls true true) := by
  constructor
  · exact (allow_below_both_iff S.openAllow (p := false) (p' := true) true true).2
      ⟨sv true true, a2f2_unsupplied.1, by simp [sv], by simp [sv]⟩
  · rw [allow_below_both_iff]
    rintro ⟨s, hs, h1, -⟩
    have hs' : s = sv false false := hs
    subst hs'; simp [sv] at h1

/-- In the open organization no cell lies below A1 and F2 through a single-valued signature:
the excluded combination is impossible there. -/
theorem open_no_a1f2 :
    ¬ ∃ s : ASig S.openAllow, ABlob.cell s ∈ (AllowOrg S.openAllow).σ (.cls false false) ∧
      ABlob.cell s ∈ (AllowOrg S.openAllow).σ (.cls true true) := by
  rw [allow_below_both_iff]
  rintro ⟨s, ⟨hsv, hx⟩, h1, h2⟩
  obtain ⟨a, ha⟩ := hsv false
  obtain ⟨f, hf⟩ := hsv true
  have hs : s = sv false true := by
    funext p; cases p
    · rw [ha] at h1 ⊢; simp only [Set.mem_singleton_iff] at h1; subst h1; rfl
    · rw [hf] at h2 ⊢; simp only [Set.mem_singleton_iff] at h2; subst h2; rfl
  exact hx hs

end ThreeStatus

end Organization.Perspectives
