import Cascade.Syntax
import Cascade.FinHigraph.Meaning
import Std.Data.HashMap

/-!
# Cascade.Org — executable organization queries, each proved equal to the declarative relation
it implements

Every executable set below is computed from `H = (B, σ, π, E)` and `μ` by list operations and
is proved, **for every presentation passing the executable acyclicity check**, to coincide with
the declarative relation used by `Cascade.Semantics`:

| executable              | declarative relation                                      | theorem          |
|-------------------------|-----------------------------------------------------------|------------------|
| `constSet x`            | `ConstituentOf H μ x b` (σ*)                              | `mem_constSet`   |
| `memAtom x b`           | `OrdMeans H μ x (.atom b)` (π-sensitive)                  | `memAtom_iff`    |
| `compMember x c b`      | partitioned `x` ∧ ∃ y ∈ component x c, ConstituentOf y b   | `compMember_iff` |
| `reachSet Y ℓ`          | ∃ atomic y ∋ b, ∃ a, σ*(a, y) ∧ ∃ k ≤ ℓ, `Walk k a Y`      | `mem_reachSet`   |

`memAtom` is proved equal to membership in the interpreter `ordMean`, and the general theorem
`FinHigraph.mem_ordMeaning` then gives the declarative meaning; but `memAtom` itself never
builds product tuples (its cost is linear in the σ-subgraph, not in the product size).
-/

namespace Cascade
open FinHigraph

namespace Org
variable (O : Org)

/-- Bearers in μ of atomic blobs in σ*(x). -/
def constSet (x : Fin O.n) : List Nat :=
  ((x :: O.H.desc x).filter (fun a => (O.H.sub a).isEmpty)).flatMap O.μ

theorem subStar_iff_mem (hc : O.H.acyclicCheck = true) (x a : Fin O.n) :
    SubStar O.H x a ↔ a ∈ x :: O.H.desc x :=
  O.H.subStar_iff_mem_desc hc x a

theorem mem_constSet (hc : O.H.acyclicCheck = true) (x : Fin O.n) (b : Nat) :
    b ∈ O.constSet x ↔ ConstituentOf O.H O.μ x b := by
  simp only [constSet, List.mem_flatMap, List.mem_filter, List.isEmpty_iff, ConstituentOf,
    ← subStar_iff_mem O hc]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

/-- Atom membership in the label-ordered meaning, by σ-recursion with fuel (no tuples built). -/
def memAtomF : Nat → Fin O.n → Nat → Bool
  | 0, _, _ => false
  | k + 1, x, b =>
    if (O.H.sub x).isEmpty then decide (b ∈ O.μ x)
    else if O.H.partitioned x then false
    else (O.H.sub x).any (fun y => memAtomF k y b)

theorem memAtomF_iff_mean : ∀ (k : Nat) (x : Fin O.n) (b : Nat),
    O.memAtomF k x b = true ↔ Value.atom b ∈ ordMean O.H O.μ k x
  | 0, x, b => by simp [memAtomF, ordMean]
  | k + 1, x, b => by
    simp only [memAtomF, ordMean]
    by_cases hs : (O.H.sub x).isEmpty
    · simp [hs]
    · by_cases hp : O.H.partitioned x = true
      · simp [hs, hp]
      · have hp' : O.H.partitioned x = false := by simpa using hp
        simp only [hs, hp', Bool.false_eq_true, ite_false, List.any_eq_true, List.mem_flatMap,
          memAtomF_iff_mean k]

def memAtom (x : Fin O.n) (b : Nat) : Bool := O.memAtomF (O.n + 1) x b

theorem memAtom_iff (hc : O.H.acyclicCheck = true) (x : Fin O.n) (b : Nat) :
    O.memAtom x b = true ↔ OrdMeans O.H O.μ x (.atom b) := by
  rw [memAtom, memAtomF_iff_mean, ← ordMeaning, mem_ordMeaning O.H O.μ hc]

/-- Participation in orthogonal component `c` of a partitioned blob `x`. -/
def compMember (x : Fin O.n) (c b : Nat) : Bool :=
  O.H.partitioned x && (O.H.component x c).any (fun y => decide (b ∈ O.constSet y))

theorem compMember_iff (hc : O.H.acyclicCheck = true) (x : Fin O.n) (c b : Nat) :
    O.compMember x c b = true ↔
      O.H.partitioned x = true ∧ ∃ y ∈ O.H.component x c, ConstituentOf O.H O.μ y b := by
  simp [compMember, mem_constSet O hc]

/-- Bearers some container of whose atomic blob reaches `Y` within `ℓ` blob-edges. -/
def reachSet (Y : Fin O.n) (ℓ : Nat) : List Nat :=
  let R := (List.finRange O.n).filter (fun a => O.H.reachWithin ℓ a Y)
  ((R.flatMap (fun a => a :: O.H.desc a)).filter (fun y => (O.H.sub y).isEmpty)).flatMap O.μ

theorem mem_reachSet (hc : O.H.acyclicCheck = true) (Y : Fin O.n) (ℓ b : Nat) :
    b ∈ O.reachSet Y ℓ ↔
      ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧ SubStar O.H a y ∧
        ∃ k ≤ ℓ, O.H.Walk k a Y := by
  simp only [reachSet, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
    List.isEmpty_iff, O.H.reachWithin_iff, ← subStar_iff_mem O hc]
  constructor
  · rintro ⟨y, ⟨⟨a, hr, hs⟩, hy⟩, hb⟩; exact ⟨y, a, hy, hb, hs, hr⟩
  · rintro ⟨y, a, hy, hb, hs, hr⟩; exact ⟨y, ⟨⟨a, hr, hs⟩, hy⟩, hb⟩

/-- Executable well-formedness of the interpreted organization: σ acyclic (rank certificate),
the printed σ⁺ orthogonal-disjointness clause, and pairwise disjoint μ on distinct atomic blobs
(atomic disjointness).  The stronger reflexive clause `disjointStar` is *not* required. -/
def wellFormed : Bool :=
  O.H.acyclicCheck && O.H.disjointSource &&
    (List.finRange O.n).all (fun x => (List.finRange O.n).all (fun y =>
      x == y || !(O.H.sub x).isEmpty || !(O.H.sub y).isEmpty ||
        (O.μ x).all (fun b => !(O.μ y).contains b)))

/-- The atomic-disjointness clause of `wellFormed`, as written: every pair of distinct atomic blobs. -/
def atomicPairs : Bool :=
  (List.finRange O.n).all (fun x => (List.finRange O.n).all (fun y =>
    x == y || !(O.H.sub x).isEmpty || !(O.H.sub y).isEmpty ||
      (O.μ x).all (fun b => !(O.μ y).contains b)))

/-- An owner for every bearer placed at an atomic blob: the last atomic blob listing it
(unverified). -/
def ownerOf : Std.HashMap Nat Nat :=
  (List.finRange O.n).foldl (fun m x =>
    if (O.H.sub x).isEmpty then (O.μ x).foldl (fun m b => m.insert b x.val) m else m) {}

/-- **Atomic disjointness, fast**: every bearer at an atomic blob has that blob as its owner, or
else the pairwise clause.  An owner shared by two atomic blobs is impossible, so the first test
passing establishes the clause (`atomicFast_eq`). -/
def atomicFast : Bool :=
  let own := O.ownerOf
  (List.finRange O.n).all (fun x => !(O.H.sub x).isEmpty || (O.μ x).all (fun b => own[b]? == some x.val)) ||
    O.atomicPairs

theorem atomicFast_eq : O.atomicFast = O.atomicPairs := by
  unfold atomicFast
  cases hc : O.atomicPairs
  · simp only [Bool.or_false]
    by_contra hne
    have hcert : ∀ x : Fin O.n, O.H.sub x = [] → ∀ b ∈ O.μ x, O.ownerOf[b]? = some x.val := by
      simpa using hne
    have : O.atomicPairs = true := by
      simp only [atomicPairs, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
      intro x y
      by_cases hxy : x = y
      · exact .inl (.inl (.inl hxy))
      by_cases hx : O.H.sub x = []
      · by_cases hy : O.H.sub y = []
        · right
          simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
          intro b hbx b' hby hbb
          subst hbb
          have h1 := hcert x hx b hbx
          have h2 := hcert y hy b hby
          rw [h1] at h2
          exact hxy (Fin.ext (Option.some.inj h2))
        · exact .inl (.inr hy)
      · exact .inl (.inl (.inr hx))
    rw [hc] at this; cases this
  · simp

theorem wellFormed_eq_pairs : O.wellFormed = (O.H.acyclicCheck && O.H.disjointSource && O.atomicPairs) := rfl

/-- **Well-formedness, fast**: the same three clauses, the atomic one by owners. -/
def wellFormedFast : Bool := O.H.acyclicCheck && O.H.disjointSource && O.atomicFast

theorem wellFormedFast_eq : O.wellFormedFast = O.wellFormed := by
  rw [wellFormed_eq_pairs, wellFormedFast, atomicFast_eq]

@[csimp] theorem wellFormed_eq_fast : @wellFormed = @wellFormedFast := by
  funext O; exact (wellFormedFast_eq O).symm

theorem acyclic_of_wellFormed (h : O.wellFormed = true) : O.H.acyclicCheck = true := by
  simp only [wellFormed, Bool.and_eq_true] at h; exact h.1.1

/-- Atomic disjointness, extracted from the check. -/
theorem atomic_disjoint (h : O.wellFormed = true) {x y : Fin O.n} (hxy : x ≠ y)
    (hx : O.H.sub x = []) (hy : O.H.sub y = []) {b : Nat} (hbx : b ∈ O.μ x) :
    b ∉ O.μ y := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at h
  rcases h.2 x y with ((h1 | h1) | h1) | h1
  · exact absurd h1 hxy
  · exact absurd hx h1
  · exact absurd hy h1
  · intro hby; exact h1 b hbx b hby rfl

end Org
end Cascade
