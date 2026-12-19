import Cascade.Reorganization

/-!
# A003 — a directional refinement of organizations (research, not release)

Q1 of `2026-12-08-directional-refinement-of-organizations-and-component`.
-/

namespace Cascade.A003
open FinHigraph

/-! ## Generic lemmas on meanings -/

/-- Membership of a domain element in a blob's meaning implies constituency (any presentation). -/
theorem constituent_of_means_atom {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) {x : Fin n}
    {b : Nat} (h : OrdMeans H μ x (.atom b)) : ConstituentOf H μ x b := by
  suffices key : ∀ x' (v : Value Nat), OrdMeans H μ x' v → ∀ b', v = .atom b' →
      ∃ a, H.SubStar x' a ∧ H.sub a = [] ∧ b' ∈ μ a by
    exact key x _ h b rfl
  intro x' v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom h1 h2 => intro b' e; cases e; exact ⟨_, Relation.ReflTransGen.refl, h1, h2⟩
  | union _ _ hy _ ih =>
    intro b' e
    obtain ⟨a, ha, h1, h2⟩ := ih b' e
    exact ⟨a, Relation.ReflTransGen.head hy ha, h1, h2⟩
  | prod _ _ _ => intro b' e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

/-- A constituent of an atomic blob is placed at it. -/
theorem mem_of_constituent_atomic {n : Nat} (H : FinHigraph n) (μ : Fin n → List Nat) {x : Fin n}
    {b : Nat} (hx : H.sub x = []) (h : ConstituentOf H μ x b) : b ∈ μ x := by
  obtain ⟨a, ha, _, hb⟩ := h
  rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, _⟩
  · exact hb
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

/-! ## The directional notion -/

/-- The bearers placed somewhere in `O` (the old bearers). -/
def OldBearer (O : Org) (b : Nat) : Prop := ∃ X : Fin O.n, ConstituentOf O.H O.μ X b

/-- `g` on old blobs, as a map of blob symbols. -/
def gF {O O' : Org} (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n) (X : Fin O.n) : Fin O'.n :=
  ⟨g X, hr X X.2⟩

structure Refines (O O' : Org) (g : Nat → Nat) : Prop where
  range : ∀ X, X < O.n → g X < O'.n
  out : ∀ X, O.n ≤ X → O'.n ≤ g X
  inj : ∀ X Y, X < O.n → Y < O.n → g X = g Y → X = Y
  contain : ∀ X Y : Fin O.n, O.H.SubStar X Y ↔ O'.H.SubStar (gF g range X) (gF g range Y)
  const : ConstituencyCorrespondence O O' g (OldBearer O)
  newBeneath : ∀ Y : Fin O'.n, (∀ X : Fin O.n, g X ≠ Y.val) →
    ∃ X : Fin O.n, O.H.sub X = [] ∧ O'.H.SubPlus (gF g range X) Y

def MemberCorrespondence (O O' : Org) (g : Nat → Nat) (bs : Nat → Prop) : Prop :=
  ∀ X b, bs b →
    ((∃ h : g X < O'.n, OrdMeans O'.H O'.μ ⟨g X, h⟩ (.atom b)) ↔
      (∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)))

section premises
variable (O O' : Org) (g : Nat → Nat) (hr : ∀ X, X < O.n → g X < O'.n)

def NoNewOrthogonality : Prop :=
  ∀ X : Fin O.n, O.H.sub X = [] → ∀ y, O'.H.SubStar (gF g hr X) y → O'.H.partitioned y = false

def KeepsChildren : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.sub (gF g hr X) = (O.H.sub X).map (gF g hr)

def KeepsPartitioned : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → O'.H.partitioned (gF g hr X) = O.H.partitioned X

def KeepsLabels : Prop :=
  ∀ X : Fin O.n, O.H.sub X ≠ [] → ∀ Y ∈ O.H.sub X, O'.H.comp (gF g hr X) (gF g hr Y) = O.H.comp X Y

end premises

section member
variable {O O' : Org} {g : Nat → Nat} {hr : ∀ X, X < O.n → g X < O'.n} {bs : Nat → Prop}

theorem cc_fin (hcc : ConstituencyCorrespondence O O' g bs) (X : Fin O.n) {b : Nat} (hb : bs b) :
    ConstituentOf O'.H O'.μ (gF g hr X) b ↔ ConstituentOf O.H O.μ X b := by
  have := hcc X.val b hb
  exact ⟨fun h => by obtain ⟨_, h'⟩ := this.mp ⟨hr X X.2, h⟩; exact h',
    fun h => by obtain ⟨_, h'⟩ := this.mpr ⟨X.2, h⟩; exact h'⟩

theorem member_back_atomic (hcc : ConstituencyCorrespondence O O' g bs) {X : Fin O.n}
    (hX : O.H.sub X = []) {b : Nat} (hb : bs b) (h : OrdMeans O'.H O'.μ (gF g hr X) (.atom b)) :
    OrdMeans O.H O.μ X (.atom b) :=
  OrdMeans.atom hX (mem_of_constituent_atomic O.H O.μ hX
    ((cc_fin hcc X hb).mp (constituent_of_means_atom O'.H O'.μ h)))

end member

/-- An atomic blob has only itself at or below it. -/
theorem subStar_atomic {n : Nat} {H : FinHigraph n} {x y : Fin n} (hx : H.sub x = [])
    (h : H.SubStar x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, _⟩
  · rfl
  · have : c ∈ H.sub x := hc
    rw [hx] at this; cases this

theorem sameParts_premises (O : Org) (H' : FinHigraph O.n) (hs : H'.sub = O.H.sub) :
    Refines O ⟨O.n, H', O.μ⟩ id ∧
      NoNewOrthogonality O ⟨O.n, H', O.μ⟩ id (fun _ h => h) ∧
      KeepsChildren O ⟨O.n, H', O.μ⟩ id (fun _ h => h) := by
  have hrel : H'.SubRel = O.H.SubRel := by funext a c; simp [FinHigraph.SubRel, hs]
  have hR : Refines O ⟨O.n, H', O.μ⟩ id := by
    refine ⟨fun X h => h, fun X h => h, fun X Y _ _ h => h, ?_, ?_, ?_⟩
    · intro X Y
      show O.H.SubStar X Y ↔ H'.SubStar X Y
      simp only [FinHigraph.SubStar, hrel]
    · intro X b _
      exact exists_congr fun h => constituent_pi_blind O.H O.μ H' hs ⟨X, h⟩ b
    · intro Y hY
      exact absurd rfl (hY Y)
  refine ⟨hR, ?_, ?_⟩
  · intro X hX y hy
    have hX' : H'.sub X = [] := by rw [hs]; exact hX
    have := subStar_atomic hX' hy
    subst this
    exact H'.partitioned_false_of_sub_nil hX'
  · intro X _
    show H'.sub X = (O.H.sub X).map (fun Y => (⟨Y.val, _⟩ : Fin O.n))
    simp [hs]

end Cascade.A003
