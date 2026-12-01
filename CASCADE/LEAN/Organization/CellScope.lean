import Organization.CellGen
import Organization.Atoms
import Cascade.Reference.Supplier

/-!
# Organization.CellScope — what an answer over a generated cell organization speaks of

The generator `Organization.CellGen.Spec.org` turns a finite classification into an interpreted
organization.  Four things are distinct there:

* the **carrier** — every natural number may be a bearer;
* the **listed bearers** `S.bs` — the only bearers the organization places anywhere;
* **classification membership** `S.cls k b` — what the classification says of a bearer;
* **existence and denotation** — facts about interpretations, not about the organization.

The generated organization places a bearer only if it is listed (`unlisted_nowhere`), so every
structural atom about an unlisted bearer is false (`unlisted_holds_nowhere`).  A *determined no* about
an unlisted bearer's class is therefore a statement about the **listing**, not about the classification
and not about the bearer: an unlisted bearer and a listed bearer in no class answer every question at
the root, the perspectives and the classes alike (`emptySignature_agree`), and listing a bearer can turn
*no* into *yes* (`listing_changes_atom`).

**The scoped contract.**  The root, the perspectives and the classes are the **class blobs**: their
numbers do not depend on the listing (`classBlobBound`); the cells are numbered after them, by realized
signature.  At a class blob, constituency of a listed bearer is exactly what the classification says
(`constituent_classBlob_iff`), and the other structural atoms reduce to it (`member_iff_constituent`,
`reaches_iff_constituent`, `not_inComponent`).  Hence, if every candidate bearer of a question is
listed and the question, its constraints and its laws read only class blobs, its verdict is the same
over every **listing extension** — every specification with the same perspectives and classes that lists
more bearers and classifies the listed ones as before (`listing_invariant`).

The listing marker `cellScope` says which case a question is in: `listed` when the hypotheses of
`listing_invariant` hold, so the answer speaks of the classification (`cellScope_listed`); `unlisted bs`
naming the candidate bearers outside the listing, at which every structural atom is false
(`cellScope_unlisted`, `unlisted_holds_nowhere`); or `cellBlobs Xs` when the question reads cells by
number, so the answer speaks of this listing's cells.  The public path that asks a question of a
generated organization and returns the marker beside the unchanged reply is
`Cascade.askCellScoped` (`Cascade.AskScoped`).  No existence law is added and the record is not closed: an unlisted bearer is
reported, not classified.  `unclassifiedAlong gs` names listed candidates in no class of a perspective
the question reads (`cellScope_unclassifiedAlong`); `listed` requires every candidate to be in some class
of each perspective read (`cellScope_listed_covered`).  A classification decides every membership of a
listed bearer, so a record that leaves some classes of a perspective open for a bearer is not represented
by one specification: split the perspective, or supply an interval of suppliers.
-/

namespace Organization.CellGen
open Cascade Cascade.FinHigraph Cascade.Reference

namespace Spec

variable (S : Spec)

/-- **A listing extension** of `S`: the same perspectives and classes; every bearer listed in `S` is
listed, with the same classification.  It may list more bearers. -/
structure ListingExtension (S S' : Spec) : Prop where
  np_eq : S'.np = S.np
  ks_eq : S'.ks = S.ks
  listed : ∀ b ∈ S.bs, b ∈ S'.bs
  cls_eq : ∀ k b, b ∈ S.bs → S'.cls k b = S.cls k b

theorem ListingExtension.refl : ListingExtension S S := ⟨rfl, rfl, fun _ h => h, fun _ _ _ => rfl⟩

/-- The class blobs — the root, the perspectives, the classes — are the blobs below this bound. -/
def classBlobBound : Nat := 1 + S.np + S.K

/-- What the classification says of `b` at the class blob `X`. -/
def ClassPred (X b : Nat) : Prop :=
  if X = 0 then ∃ k < S.K, S.ks.getD k 0 < S.np ∧ S.cls k b = true
  else if X ≤ S.np then ∃ k < S.K, S.ks.getD k 0 = X - 1 ∧ S.cls k b = true
  else S.cls (X - 1 - S.np) b = true

theorem μN_zero : S.μN 0 = [] := by simp [μN]

theorem classBlobBound_le : S.classBlobBound ≤ S.n := by unfold classBlobBound n; omega

/-- Constituency of the root: a listed bearer in some class of an existing perspective. -/
theorem const_root_iff (b : Nat) :
    ConstituentOf S.org.H S.org.μ S.rootF b ↔ ∃ p, ∃ hp : p < S.np, ConstituentOf S.org.H S.org.μ (S.perspF hp) b := by
  constructor
  · rintro ⟨a, ha, hat, hb⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, hca⟩
    · simp only [org, rootF, μN_zero] at hb; simp at hb
    · obtain ⟨p, hp, he⟩ := S.mem_sub_root.1 hc
      have hcF : c = S.perspF hp := Fin.ext he
      subst hcF
      exact ⟨p, hp, a, hca, hat, hb⟩
  · rintro ⟨p, hp, a, ha, hat, hb⟩
    refine ⟨a, Relation.ReflTransGen.head ?_ ha, hat, hb⟩
    show S.perspF hp ∈ S.H.sub S.rootF
    exact S.mem_sub_root.2 ⟨p, hp, rfl⟩

/-- **Constituency at a class blob is what the classification says, for listed bearers.** -/
theorem constituent_classBlob_iff {X : Nat} (hX : X < S.classBlobBound) (b : Nat) :
    S.org.atoms.constituent X b ↔ b ∈ S.bs ∧ S.ClassPred X b := by
  have hXn : X < S.n := lt_of_lt_of_le hX S.classBlobBound_le
  unfold classBlobBound at hX
  simp only [Cascade.Org.atoms]
  constructor
  · rintro ⟨h, hc⟩
    unfold ClassPred
    by_cases h0 : X = 0
    · subst h0
      have hr : (⟨0, h⟩ : Fin S.org.n) = S.rootF := rfl
      rw [hr, const_root_iff] at hc
      obtain ⟨p, hp, hc⟩ := hc
      obtain ⟨hb, k, hk, hkp, hcl⟩ := (S.const_persp_iff hp b).1 hc
      rw [if_pos rfl]
      exact ⟨hb, k, hk, by rw [hkp]; exact hp, hcl⟩
    · rw [if_neg h0]
      by_cases h1 : X ≤ S.np
      · rw [if_pos h1]
        have hp : X - 1 < S.np := by omega
        have he : (⟨X, h⟩ : Fin S.org.n) = S.perspF hp := Fin.ext (by simp [perspF, perspB]; omega)
        rw [he] at hc
        obtain ⟨hb, k, hk, hkp, hcl⟩ := (S.const_persp_iff hp b).1 hc
        exact ⟨hb, k, hk, hkp, hcl⟩
      · rw [if_neg h1]
        have hk : X - 1 - S.np < S.K := by omega
        have he : (⟨X, h⟩ : Fin S.org.n) = S.clsF hk := Fin.ext (by simp [clsF, clsB]; omega)
        rw [he] at hc
        exact (S.const_cls_iff hk b).1 hc
  · rintro ⟨hb, hp⟩
    refine ⟨hXn, ?_⟩
    unfold ClassPred at hp
    by_cases h0 : X = 0
    · subst h0
      rw [if_pos rfl] at hp
      obtain ⟨k, hk, hkp, hcl⟩ := hp
      have hr : (⟨0, hXn⟩ : Fin S.org.n) = S.rootF := rfl
      rw [hr, const_root_iff]
      exact ⟨_, hkp, (S.const_persp_iff hkp b).2 ⟨hb, k, hk, rfl, hcl⟩⟩
    · rw [if_neg h0] at hp
      by_cases h1 : X ≤ S.np
      · rw [if_pos h1] at hp
        have hpp : X - 1 < S.np := by omega
        have he : (⟨X, hXn⟩ : Fin S.org.n) = S.perspF hpp := Fin.ext (by simp [perspF, perspB]; omega)
        rw [he]
        obtain ⟨k, hk, hkp, hcl⟩ := hp
        exact (S.const_persp_iff hpp b).2 ⟨hb, k, hk, hkp, hcl⟩
      · rw [if_neg h1] at hp
        have hk : X - 1 - S.np < S.K := by omega
        have he : (⟨X, hXn⟩ : Fin S.org.n) = S.clsF hk := Fin.ext (by simp [clsF, clsB]; omega)
        rw [he]
        exact (S.const_cls_iff hk b).2 ⟨hb, hp⟩

/-- Membership in the generated organization is constituency (no blob is partitioned). -/
theorem member_iff_constituent (X b : Nat) : S.org.atoms.member X b ↔ S.org.atoms.constituent X b := by
  simp only [Cascade.Org.atoms]
  constructor
  · rintro ⟨h, hm⟩; exact ⟨h, (S.member_iff_const ⟨X, h⟩ b).1 hm⟩
  · rintro ⟨h, hc⟩; exact ⟨h, (S.member_iff_const ⟨X, h⟩ b).2 hc⟩

/-- No component atom holds: no blob is partitioned. -/
theorem not_inComponent (X c b : Nat) : ¬ S.org.atoms.inComponent X c b := by
  simp only [Cascade.Org.atoms]
  rintro ⟨h, hp, -⟩
  rw [show S.org.H.partitioned ⟨X, h⟩ = S.H.partitioned ⟨X, h⟩ from rfl, S.not_partitioned] at hp
  cases hp

/-- The generated organization has no edges, so a walk stays where it starts. -/
theorem walk_eq {k : Nat} {a y : Fin S.n} (h : S.H.Walk k a y) : a = y := by
  induction h with
  | nil => rfl
  | snoc _ he _ => simp [H] at he

/-- Reachability in the generated organization is constituency. -/
theorem reaches_iff_constituent (b Y ℓ : Nat) : S.org.atoms.reaches b Y ℓ ↔ S.org.atoms.constituent Y b := by
  simp only [Cascade.Org.atoms]
  constructor
  · rintro ⟨hY, y, a, hy, hb, ha, k, -, hw⟩
    have := S.walk_eq hw
    subst this
    exact ⟨hY, y, ha, hy, hb⟩
  · rintro ⟨hY, a, ha, hat, hb⟩
    exact ⟨hY, a, ⟨Y, hY⟩, hat, hb, ha, 0, Nat.zero_le _, .nil _⟩

/-- **What a structural atom says at a class blob**, for every key. -/
theorem holds_classBlob_iff {k : Key} (hk : k.whole < S.classBlobBound) (b : Nat) :
    S.org.atoms.holds k b ↔
      (match k with | .inComponent _ _ => False | _ => b ∈ S.bs ∧ S.ClassPred k.whole b) := by
  cases k with
  | constituent X => exact S.constituent_classBlob_iff hk b
  | member X => exact (S.member_iff_constituent X b).trans (S.constituent_classBlob_iff hk b)
  | inComponent X c => exact iff_of_false (S.not_inComponent X c b) id
  | reaches Y ℓ => exact (S.reaches_iff_constituent b Y ℓ).trans (S.constituent_classBlob_iff hk b)

/-- The classification predicate is the same under a listing extension, at a listed bearer. -/
theorem ListingExtension.classPred_iff {S S' : Spec} (h : ListingExtension S S') {X b : Nat}
    (hb : b ∈ S.bs) : S'.ClassPred X b ↔ S.ClassPred X b := by
  have hK : S'.K = S.K := by simp [K, h.ks_eq]
  unfold ClassPred
  rw [h.np_eq, hK, h.ks_eq]
  simp only [h.cls_eq _ _ hb]

/-- **Agreement at class blobs**: a listing extension says the same of every listed bearer, at every
key naming a class blob. -/
theorem ListingExtension.holds_agree {S S' : Spec} (h : ListingExtension S S') {k : Key}
    (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ S.bs) :
    S.org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  have hk' : k.whole < S'.classBlobBound := by
    have hK : S'.K = S.K := by simp [K, h.ks_eq]
    unfold classBlobBound at hk ⊢; rw [h.np_eq, hK]; exact hk
  rw [S.holds_classBlob_iff hk, S'.holds_classBlob_iff hk']
  cases k <;> simp only [h.classPred_iff hb, iff_true_intro (h.listed b hb), iff_true_intro hb, true_and]

/-- **Listing invariance.**  If every candidate bearer is listed and the question, the constraints and
the laws read only class blobs, the verdict over the generated organization is the verdict over the
organization of every listing extension. -/
theorem listing_invariant {S S' : Spec} (h : ListingExtension S S') (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr (fun k hk' b hb' => h.holds_agree (hk k hk') (hb b hb'))

/-- **An unlisted bearer is placed nowhere.** -/
theorem unlisted_nowhere {b : Nat} (hb : b ∉ S.bs) (X : Fin S.n) :
    ¬ ConstituentOf S.org.H S.org.μ X b := by
  rintro ⟨a, -, -, hm⟩
  simp only [org, μN] at hm
  split at hm
  · exact hb (List.mem_filter.1 hm).1
  · simp at hm

/-- **Every structural atom about an unlisted bearer is false**, at every key. -/
theorem unlisted_holds_nowhere {b : Nat} (hb : b ∉ S.bs) (k : Key) : ¬ S.org.atoms.holds k b := by
  cases k with
  | constituent X => rintro ⟨h, hc⟩; exact S.unlisted_nowhere hb ⟨X, h⟩ hc
  | member X =>
    intro hm; obtain ⟨h, hc⟩ := (S.member_iff_constituent X b).1 hm
    exact S.unlisted_nowhere hb ⟨X, h⟩ hc
  | inComponent X c => exact S.not_inComponent X c b
  | reaches Y ℓ =>
    intro hm; obtain ⟨h, hc⟩ := (S.reaches_iff_constituent b Y ℓ).1 hm
    exact S.unlisted_nowhere hb ⟨Y, h⟩ hc

/-- **Two bearers with the empty signature.**  A listed bearer in no class and an unlisted bearer answer
alike at every class blob: both atoms fail.  Only the listing tells them apart. -/
theorem emptySignature_agree {b₁ b₂ : Nat} (h₁ : b₁ ∈ S.bs) (hn : ∀ k, S.cls k b₁ = false)
    (h₂ : b₂ ∉ S.bs) {k : Key} (hk : k.whole < S.classBlobBound) :
    ¬ S.org.atoms.holds k b₁ ∧ ¬ S.org.atoms.holds k b₂ := by
  refine ⟨fun hh => ?_, S.unlisted_holds_nowhere h₂ k⟩
  rw [S.holds_classBlob_iff hk] at hh
  have hcp : ¬ S.ClassPred k.whole b₁ := by
    unfold ClassPred
    split
    · rintro ⟨k', -, -, hc⟩; rw [hn] at hc; cases hc
    · split
      · rintro ⟨k', -, -, hc⟩; rw [hn] at hc; cases hc
      · intro hc; rw [hn] at hc; cases hc
  cases k with
  | inComponent X c => exact hh
  | constituent X => exact hcp hh.2
  | member X => exact hcp hh.2
  | reaches Y ℓ => exact hcp hh.2

/-- **Listing changes an atom**: a bearer the classification puts in class `k` but the specification
does not list is a constituent of no blob; listed in an extension, it is a constituent of class `k`. -/
theorem listing_changes_atom {S S' : Spec} (h : ListingExtension S S') {k b : Nat} (hk : k < S.K)
    (hb : b ∉ S.bs) (hb' : b ∈ S'.bs) (hc : S'.cls k b = true) :
    ¬ S.org.atoms.constituent (1 + S.np + k) b ∧ S'.org.atoms.constituent (1 + S.np + k) b := by
  refine ⟨fun hh => S.unlisted_holds_nowhere hb (.constituent _) hh, ?_⟩
  have hK : S'.K = S.K := by simp [K, h.ks_eq]
  have hX : 1 + S.np + k < S'.classBlobBound := by unfold classBlobBound; rw [h.np_eq, hK]; omega
  rw [S'.constituent_classBlob_iff hX]
  refine ⟨hb', ?_⟩
  unfold ClassPred
  rw [if_neg (by omega), if_neg (by rw [h.np_eq]; omega)]
  have : 1 + S.np + k - 1 - S'.np = k := by rw [h.np_eq]; omega
  rw [this]; exact hc

/-! ## The listing marker and the scoped reply -/

end Spec

/-- **What an answer over a generated organization speaks of.** -/
inductive CellScope where
  /-- every candidate bearer is listed and only class blobs are read: the answer speaks of the
  classification, the same over every listing extension -/
  | listed
  /-- these candidate bearers are not listed: the organization places them nowhere, and every
  structural atom about them is false by construction -/
  | unlisted (bearers : List Nat)
  /-- these wholes are cells, numbered by this listing's realized signatures -/
  | cellBlobs (wholes : List Nat)
  /-- every candidate bearer is listed and only class blobs are read, but these listed bearers are in
  no class of these perspectives that the question reads: a *no* about them along such a perspective
  says only that the classification puts them in none of its classes -/
  | unclassifiedAlong (gaps : List (Nat × List Nat))
  deriving DecidableEq, Repr

namespace Spec
variable (S : Spec)

/-- The perspectives a question reads: the root reads every perspective, a perspective blob its
perspective, a class blob the perspective of its class. -/
def readPersps (I : Input) (q : Question) : List Nat :=
  (((relevantKeys I.toA q).map Key.whole).flatMap (fun X =>
    if X = 0 then List.range S.np
    else if X ≤ S.np then [X - 1]
    else if X < S.classBlobBound then [S.ks.getD (X - 1 - S.np) 0] else [])).dedup

/-- `b` is in some class of perspective `p`. -/
def inPersp (p b : Nat) : Bool := (List.range S.K).any (fun k => S.ks.getD k 0 == p && S.cls k b)

/-- For each perspective read, the candidate bearers in no class of it (only nonempty entries). -/
def gaps (I : Input) (q : Question) : List (Nat × List Nat) :=
  ((S.readPersps I q).map (fun p => (p, ((I.toA.candBearers).filter (fun b => !S.inPersp p b)).dedup))).filter
    (fun pr => pr.2 ≠ [])

/-- The listing marker of a question about the generated organization. -/
def cellScope (I : Input) (q : Question) : CellScope :=
  let un := ((I.toA.candBearers).filter (fun b => !S.bs.contains b)).dedup
  let cells := (((relevantKeys I.toA q).map Key.whole).filter (fun X => !decide (X < S.classBlobBound))).dedup
  if un ≠ [] then .unlisted un
  else if cells ≠ [] then .cellBlobs cells
  else if S.gaps I q ≠ [] then .unclassifiedAlong (S.gaps I q)
  else .listed

theorem cellScope_listed {I : Input} {q : Question} (h : S.cellScope I q = .listed) :
    (∀ b ∈ I.toA.candBearers, b ∈ S.bs) ∧ ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound := by
  unfold cellScope at h
  simp only at h
  split at h
  · cases h
  · rename_i hun
    split at h
    · cases h
    · rename_i hcell
      split at h
      · cases h
      refine ⟨fun b hb => ?_, fun k hk => ?_⟩
      · by_contra hn
        apply hun
        intro he
        have : b ∈ ((I.toA.candBearers).filter (fun b => !S.bs.contains b)).dedup :=
          List.mem_dedup.2 (List.mem_filter.2 ⟨hb, by simpa using hn⟩)
        rw [he] at this; simp at this
      · by_contra hn
        apply hcell
        intro he
        have : k.whole ∈ (((relevantKeys I.toA q).map Key.whole).filter
            (fun X => !decide (X < S.classBlobBound))).dedup :=
          List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_map_of_mem hk, by simpa using hn⟩)
        rw [he] at this; simp at this

theorem cellScope_unlisted {I : Input} {q : Question} {bs' : List Nat} (h : S.cellScope I q = .unlisted bs') :
    bs' ≠ [] ∧ ∀ b ∈ bs', b ∈ I.toA.candBearers ∧ b ∉ S.bs := by
  unfold cellScope at h
  simp only at h
  split at h
  · rename_i hun
    cases h
    refine ⟨hun, fun b hb => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_dedup.1 hb)
    exact ⟨h1, by simpa using h2⟩
  · split at h
    · cases h
    · split at h <;> cases h

/-- **`listed` also says that every candidate bearer is in some class of each perspective read.** -/
theorem cellScope_listed_covered {I : Input} {q : Question} (h : S.cellScope I q = .listed) :
    ∀ p ∈ S.readPersps I q, ∀ b ∈ I.toA.candBearers, S.inPersp p b = true := by
  unfold cellScope at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hg
        intro p hp b hb
        by_contra hn
        apply hg
        intro he
        have hmem : (p, ((I.toA.candBearers).filter (fun b => !S.inPersp p b)).dedup) ∈ S.gaps I q := by
          unfold gaps
          refine List.mem_filter.2 ⟨List.mem_map_of_mem hp, ?_⟩
          have : b ∈ ((I.toA.candBearers).filter (fun b => !S.inPersp p b)).dedup :=
            List.mem_dedup.2 (List.mem_filter.2 ⟨hb, by simpa using hn⟩)
          simp only [ne_eq, decide_eq_true_eq]
          intro hnil; rw [hnil] at this; simp at this
        rw [he] at hmem; simp at hmem

/-- **What `unclassifiedAlong` says**: a bearer it names for a perspective is a constituent of no class
blob of that perspective — a *no* there is a statement about the classification's classes of that
perspective, which do not include it. -/
theorem cellScope_unclassifiedAlong {I : Input} {q : Question} {g : List (Nat × List Nat)}
    (h : S.cellScope I q = .unclassifiedAlong g) {p : Nat} {bs' : List Nat} (hp : (p, bs') ∈ g)
    {b : Nat} (hb : b ∈ bs') {k : Nat} (hk : k < S.K) (hkp : S.ks.getD k 0 = p) :
    ¬ S.org.atoms.constituent (1 + S.np + k) b := by
  unfold cellScope at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        unfold gaps at hp
        obtain ⟨hp1, -⟩ := List.mem_filter.1 hp
        obtain ⟨p', -, he⟩ := List.mem_map.1 hp1
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨-, hnot⟩ := List.mem_filter.1 (List.mem_dedup.1 hb)
        have hX : 1 + S.np + k < S.classBlobBound := by unfold classBlobBound; omega
        rw [S.constituent_classBlob_iff hX]
        rintro ⟨-, hc⟩
        unfold ClassPred at hc
        rw [if_neg (by omega), if_neg (by omega)] at hc
        have hk' : 1 + S.np + k - 1 - S.np = k := by omega
        rw [hk'] at hc
        have : S.inPersp (S.ks.getD k 0) b = true := by
          unfold inPersp
          exact List.any_eq_true.2 ⟨k, List.mem_range.2 hk, by simp [hc]⟩
        rw [hkp] at this
        simp [this] at hnot
      · cases h

end Spec
end Organization.CellGen
