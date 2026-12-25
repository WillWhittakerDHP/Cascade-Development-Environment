import CascadeMemory.Organization.CellScope.ListingStability

/-!
# Completing a classification whose memberships are only partly decided

A relation `D` says which memberships are decided.  A completion lists more bearers and may change the entries of
listed bearers that `D` leaves out.  A class-blob atom is the same over every completion exactly when it is settled
(`constituent_completion_iff`), and a question that reads only settled atoms keeps its verdict (`completion_invariant`).
With every membership decided this is listing extension; with only the memberships that hold decided, it is the filling
of open entries together with listing more bearers, and one class of any existing perspective settles the root.

With the listing and all other classes fixed, the classes of an existing perspective matter to the root atom at a listed
bearer exactly when there is one and no class of another existing perspective holds the bearer
(`root_distinguishes_iff`).  A verdict can be stable under listing more bearers and under filling open entries, and
change under the two together (`listing_and_filling_jointly`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen
open Cascade.Examples.Supplied (world world_admissible)

/-- `S'` has the perspectives and classes of `S`, lists its bearers, and agrees with it at the entries of listed bearers
that `D` decides.  A `Spec` has a value at every membership, so a record with open entries is represented by the family
of its completions. -/
structure Completion (D : Nat → Nat → Prop) (S S' : Spec) : Prop where
  np_eq : S'.np = S.np
  ks_eq : S'.ks = S.ks
  listed : ∀ b ∈ S.bs, b ∈ S'.bs
  cls_eq : ∀ k b, b ∈ S.bs → D k b → S'.cls k b = S.cls k b

/-- The class blob `X` reads class `k`: the root reads the classes of the existing perspectives, a perspective blob
the classes of its perspective, a class blob its class. -/
def ReadsClass (S : Spec) (X k : Nat) : Prop :=
  k < S.K ∧ if X = 0 then S.ks.getD k 0 < S.np else if X ≤ S.np then S.ks.getD k 0 = X - 1 else k = X - 1 - S.np

/-- What `D` decides fixes the atom of blob `X` at `b`: `X` reads no class, or `b` is listed and either some class
read is decided to hold it or every class read is decided. -/
def Settled (D : Nat → Nat → Prop) (S : Spec) (X b : Nat) : Prop :=
  (∀ k, ¬ ReadsClass S X k) ∨
    b ∈ S.bs ∧ ((∃ k, ReadsClass S X k ∧ D k b ∧ S.cls k b = true) ∨ ∀ k, ReadsClass S X k → D k b)

variable {D : Nat → Nat → Prop} {S S' : Spec}

theorem constituent_iff_readsClass {X : Nat} (hX : X < S.classBlobBound) (b : Nat) :
    S.org.atoms.constituent X b ↔ b ∈ S.bs ∧ ∃ k, ReadsClass S X k ∧ S.cls k b = true := by
  rw [S.constituent_classBlob_iff hX]
  refine and_congr_right fun _ => ?_
  unfold Spec.ClassPred ReadsClass
  unfold Spec.classBlobBound at hX
  split_ifs
  · simp only [and_assoc]
  · simp only [and_assoc]
  · exact ⟨fun h => ⟨_, ⟨by omega, rfl⟩, h⟩, fun ⟨_, ⟨_, e⟩, h⟩ => e ▸ h⟩

theorem Completion.constituent_iff (h : Completion D S S') {X b : Nat} (hX : X < S.classBlobBound) :
    S'.org.atoms.constituent X b ↔ b ∈ S'.bs ∧ ∃ k, ReadsClass S X k ∧ S'.cls k b = true := by
  have hX' : X < S'.classBlobBound := by simpa [Spec.classBlobBound, Spec.K, h.np_eq, h.ks_eq] using hX
  simp only [constituent_iff_readsClass hX', ReadsClass, Spec.K, h.np_eq, h.ks_eq]

theorem constituent_completion_iff {X : Nat} (hX : X < S.classBlobBound) (b : Nat) :
    (∀ S', Completion D S S' → (S.org.atoms.constituent X b ↔ S'.org.atoms.constituent X b)) ↔ Settled D S X b := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨⟨k₀, hk₀⟩, hn⟩ : (∃ k, ReadsClass S X k) ∧ _ := by simpa [Settled] using hn
    by_cases hb : b ∈ S.bs
    · obtain ⟨hy, k₁, hk₁, hD⟩ := hn hb
      -- every undecided entry at `b` takes the value opposite to the atom's
      let S₁ : Spec := ⟨S.np, S.ks, S.bs, fun k c => if D k c then S.cls k c else
        !decide (S.org.atoms.constituent X c)⟩
      have h₁ : Completion D S S₁ := ⟨rfl, rfl, fun _ h => h, fun _ _ _ hd => if_pos hd⟩
      have e := (h S₁ h₁).trans (h₁.constituent_iff hX)
      by_cases ha : S.org.atoms.constituent X b
      · obtain ⟨-, k, hk, hc⟩ := e.1 ha
        by_cases hd : D k b
        · simp [S₁, hd, hy k hk hd] at hc
        · simp [S₁, hd, ha] at hc
      · exact ha (e.2 ⟨hb, k₁, hk₁, by simp [S₁, hD, ha]⟩)
    · let S₁ : Spec := ⟨S.np, S.ks, b :: S.bs, fun k c => c = b || S.cls k c⟩
      have h₁ : Completion D S S₁ := ⟨rfl, rfl, fun _ h => List.mem_cons_of_mem _ h, fun _ c hc _ => by
        have : c ≠ b := fun e => hb (e ▸ hc)
        simp [S₁, this]⟩
      exact S.unlisted_holds_nowhere hb (.constituent X)
        ((h S₁ h₁).2 ((h₁.constituent_iff hX).2 ⟨List.mem_cons_self, k₀, hk₀, by simp [S₁]⟩))
  · rintro h S' hS
    rw [constituent_iff_readsClass hX, hS.constituent_iff hX]
    rcases h with h | ⟨hb, ⟨k, hk, hd, hc⟩ | h⟩
    · simp [h]
    · exact iff_of_true ⟨hb, k, hk, hc⟩ ⟨hS.listed b hb, k, hk, (hS.cls_eq k b hb hd).trans hc⟩
    · exact and_congr (iff_of_true hb (hS.listed b hb)) (exists_congr fun k => and_congr_right fun hk => by
        rw [hS.cls_eq k b hb (h k hk)])

theorem completion_invariant (h : Completion D S S') (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound ∧
      ∀ b ∈ I.toA.candBearers, Settled D S k.whole b) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  semanticAnswer_congr_constituent fun k hk' b hb =>
    (constituent_completion_iff (hk k hk').1 b).2 ((hk k hk').2 b hb) S' h

theorem root_distinguishes_iff {p b : Nat} (hp : p < S.np) (hb : b ∈ S.bs) :
    (∃ S', Completion (fun k _ => S.ks.getD k 0 ≠ p) S S' ∧ S'.bs = S.bs ∧
      ¬ (S.org.atoms.constituent 0 b ↔ S'.org.atoms.constituent 0 b)) ↔
    (∃ k < S.K, S.ks.getD k 0 = p) ∧ ∀ k < S.K, S.ks.getD k 0 < S.np → S.ks.getD k 0 ≠ p → S.cls k b = false := by
  have h := constituent_completion_iff (D := fun k _ => S.ks.getD k 0 ≠ p) (S := S) (X := 0)
    (by unfold Spec.classBlobBound; omega) b
  have hbs : (∃ S', Completion (fun k _ => S.ks.getD k 0 ≠ p) S S' ∧ S'.bs = S.bs ∧
        ¬ (S.org.atoms.constituent 0 b ↔ S'.org.atoms.constituent 0 b)) ↔
      ∃ S', Completion (fun k _ => S.ks.getD k 0 ≠ p) S S' ∧
        ¬ (S.org.atoms.constituent 0 b ↔ S'.org.atoms.constituent 0 b) := by
    refine ⟨fun ⟨S', h, _, hn⟩ => ⟨S', h, hn⟩, fun ⟨S', h, hn⟩ => ?_⟩
    have h' : Completion (fun k _ => S.ks.getD k 0 ≠ p) S { S' with bs := S.bs } :=
      ⟨h.np_eq, h.ks_eq, fun _ h => h, h.cls_eq⟩
    have h0 : 0 < S.classBlobBound := by unfold Spec.classBlobBound; omega
    refine ⟨_, h', rfl, fun e => hn (e.trans ?_)⟩
    rw [h'.constituent_iff h0, h.constituent_iff h0]
    simp [hb, h.listed b hb]
  rw [hbs, ← not_iff_not]
  simp only [not_exists, not_and, not_not]
  rw [h]
  simp only [Settled, ReadsClass, if_true, hb, true_and]
  constructor
  · rintro (h | ⟨k, ⟨hk, hp'⟩, hne, hc⟩ | h) ⟨j, hj, e⟩ hall
    · exact h j ⟨hj, e ▸ hp⟩
    · simp [hall k hk hp' hne] at hc
    · exact h j ⟨hj, e ▸ hp⟩ e
  · intro h
    by_cases hj : ∃ k < S.K, S.ks.getD k 0 = p
    · have := h hj
      push Not at this
      obtain ⟨k, hk, hp', hne, hc⟩ := this
      exact .inr (.inl ⟨k, ⟨hk, hp'⟩, hne, by simpa using hc⟩)
    · exact .inr (.inr fun k hk e => hj ⟨k, hk.1, e⟩)

theorem listing_and_filling_jointly : ∃ (S : Spec) (I : Input) (q : Question), ListingStable S I q ∧
    (∀ S', Completion (fun _ _ => False) S S' → S'.bs = S.bs →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ∧
    ∃ S', Completion (fun _ _ => False) S S' ∧
      semanticAnswer { I with org := S'.org } q ≠ semanticAnswer { I with org := S.org } q := by
  let S : Spec := ⟨1, [0], [10], fun _ _ => false⟩
  let I : Input := ⟨2, [[some 10], [some 13]], S.org, [], [], [], []⟩
  let q : Question := ⟨.tt, .and (.constituent 2 (.d 0)) (.constituent 2 (.d 1))⟩
  have hW (A : Atoms) : AdmissibleA A I.toA (world [some 10, some 13]) := world_admissible rfl rfl _ rfl (by decide)
  have h₀ {A W} (h : AdmissibleA A I.toA W) : W.ref 0 = some 10 := by simpa [I, InputA.candOf, Input.toA] using h.dom 0
  have h₁ {A W} (h : AdmissibleA A I.toA W) : W.ref 1 = some 13 := by simpa [I, InputA.candOf, Input.toA] using h.dom 1
  have no (S' : Spec) (h : ¬ (S'.org.atoms.constituent 2 10 ∧ S'.org.atoms.constituent 2 13)) :
      semanticAnswer { I with org := S'.org } q = .determined .no := by
    rw [Organization.Atoms.semanticAnswer_eq]
    exact verdict_no ⟨_, hW _⟩ fun W hA => ⟨by simp [q, fsemA], by simpa [q, fsemA, Tm.eval, h₀ hA, h₁ hA] using h⟩
  have hS : ¬ S.org.atoms.constituent 2 10 := by
    rw [constituent_iff_readsClass (by decide)]; simp [S]
  have h13 (S' : Spec) (e : S'.bs = [10]) : ¬ S'.org.atoms.constituent 2 13 :=
    S'.unlisted_holds_nowhere (by simp [e]) (.constituent 2)
  refine ⟨S, I, q, fun S' h => ?_, fun S' _ e => ?_, ⟨1, [0], [10, 13], fun _ _ => true⟩,
    ⟨rfl, rfl, by simp [S], fun _ _ _ h => h.elim⟩, ?_⟩
  · rw [no S fun h => hS h.1, no S' fun h' => hS ((h.holds_agree (k := .constituent 2) (by decide) (by decide)).2 h'.1)]
  · rw [no S fun h => hS h.1, no S' fun h' => h13 S' e h'.2]
  · have yes (b) (hb : b ∈ [10, 13]) : (Spec.org ⟨1, [0], [10, 13], fun _ _ => true⟩).atoms.constituent 2 b := by
      rw [constituent_iff_readsClass (by decide)]
      exact ⟨hb, 0, by simp [ReadsClass, Spec.K], rfl⟩
    rw [no S fun h => hS h.1, Organization.Atoms.semanticAnswer_eq]
    refine ne_of_eq_of_ne (verdict_yes ⟨_, hW _⟩ fun W hA => ⟨by simp [q, fsemA], ?_⟩) (by simp)
    simp [q, fsemA, Tm.eval, h₀ hA, h₁ hA, yes]

end Cascade.Organization.CellScope.Listing
