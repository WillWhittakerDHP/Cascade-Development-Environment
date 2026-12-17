import Mathlib

/-! # Witness families: extremes, signed join-closure, reuse, withdrawal, negation

Vocabulary as in `RestrictionDiscussion` (workspace `representatives-after-evidence`):
`Poss sat A q` (some member of `A` answers yes) and `Same sat Qs A B` (same positive
profile on the question class `Qs`). A witness family of a carrier `G` is a subfamily
`W ⊆ G` with `Same sat Qs W G`.

* A. Greatest elements and up-set evidence; a down-set cap that destroys the singleton.
* B. Signed join-closure: the explicit signed bound is a member and the greatest one;
  outside the closure it is sound only for "no".
* C. Fresh versus reusable witness families: `max fresh ≤ reuse ≤ Σ fresh`, with an
  example where every fresh value is ≤ 1 and reuse is 6.
* D. Withdrawal from a base family; source-supported premises.
* E. Strong and weak negation of a three-valued report.
-/

namespace WitnessExtremes

open Set

section Vocabulary
variable {M Q : Type*} (sat : M → Q → Prop) (Qs : Set Q)

/-- A yes answer is possible when some admitted member witnesses it. -/
def Poss (A : Set M) (q : Q) : Prop := ∃ x ∈ A, sat x q

/-- The two families give the same existence answers on the question class. -/
def Same (A B : Set M) : Prop := ∀ q ∈ Qs, Poss sat A q ↔ Poss sat B q

/-- `W` is a witness family for `G`: a subfamily with the same positive profile. -/
def Witness (G W : Set M) : Prop := W ⊆ G ∧ Same sat Qs W G

variable {sat Qs}

theorem Poss.mono {A B : Set M} (h : A ⊆ B) {q : Q} : Poss sat A q → Poss sat B q :=
  fun ⟨x, hx, hq⟩ => ⟨x, h hx, hq⟩

/-- A subfamily is a witness family iff it meets every nonempty answer set of the carrier. -/
theorem witness_iff {G W : Set M} (hW : W ⊆ G) :
    Witness sat Qs G W ↔ ∀ q ∈ Qs, Poss sat G q → Poss sat W q := by
  constructor
  · rintro ⟨-, h⟩ q hq hp
    exact (h q hq).2 hp
  · intro h
    exact ⟨hW, fun q hq => ⟨Poss.mono hW, h q hq⟩⟩

/-- Anything between a witness family and the carrier is a witness family. -/
theorem witness_of_between {G V W : Set M} (hV : Witness sat Qs G V) (hVW : V ⊆ W)
    (hWG : W ⊆ G) : Witness sat Qs G W :=
  (witness_iff hWG).2 fun q hq hp => Poss.mono hVW ((hV.2 q hq).2 hp)

end Vocabulary

/-! ## A. Extremes and the shape of evidence -/

section Extremes
variable {M Q : Type*} {sat : M → Q → Prop} {Qs : Set Q}

/-- Relation-generic form: if every question is an up-set for `r` and `t ∈ G` lies
`r`-above every member of `G`, then `{t}` is a witness family for `G`. -/
theorem top_witness (r : M → M → Prop) (hup : ∀ q ∈ Qs, ∀ x y, r x y → sat x q → sat y q)
    {G : Set M} {t : M} (ht : t ∈ G) (hbound : ∀ x ∈ G, r x t) : Witness sat Qs G {t} := by
  refine (witness_iff (by simpa using ht)).2 ?_
  rintro q hq ⟨x, hx, hxq⟩
  exact ⟨t, rfl, hup q hq x t (hbound x hx) hxq⟩

/-- One-sided soundness of a bound that need not be a member: if `t` lies `r`-above every
member of `G`, `q` is an `r`-up-set and `t` answers no, then no member answers yes. -/
theorem outside_bound_no (r : M → M → Prop) {q : Q}
    (hup : ∀ x y, r x y → sat x q → sat y q)
    {G : Set M} {t : M} (hbound : ∀ x ∈ G, r x t) (hno : ¬ sat t q) : ¬ Poss sat G q := by
  rintro ⟨x, hx, hxq⟩
  exact hno (hup x t (hbound x hx) hxq)

variable [Preorder M]

/-- A greatest element of the carrier witnesses every up-set question. -/
theorem greatest_witness (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q}) {G : Set M} {t : M}
    (ht : IsGreatest G t) : Witness sat Qs G {t} :=
  top_witness (· ≤ ·) (fun q hq _ _ hxy hx => hup q hq hxy hx) ht.1 (fun _ hx => ht.2 hx)

/-- (i) Up-set evidence that leaves something keeps the greatest element. -/
theorem upset_evidence_keeps_top {G e : Set M} {t : M} (ht : IsGreatest G t)
    (he : IsUpperSet e) (hne : (G ∩ e).Nonempty) : t ∈ e := by
  obtain ⟨x, hxG, hxe⟩ := hne
  exact he (ht.2 hxG) hxe

/-- (i) Hence `{t}` remains a witness family for `G ∩ e`. -/
theorem upset_evidence_carries_witness (hup : ∀ q ∈ Qs, IsUpperSet {x | sat x q})
    {G e : Set M} {t : M} (ht : IsGreatest G t) (he : IsUpperSet e) (hne : (G ∩ e).Nonempty) :
    Witness sat Qs (G ∩ e) {t} :=
  greatest_witness hup ⟨⟨ht.1, upset_evidence_keeps_top ht he hne⟩, fun _ hx => ht.2 hx.1⟩

end Extremes

/-! (ii), (iii): installations `{a}`, `{b}`, `{a,b}` with `a = 0`, `b = 1`. -/
namespace CapExample

/-- Question `i`: "the installation contains `i`". -/
def sat (x : Finset (Fin 2)) (i : Fin 2) : Prop := i ∈ x

def G : Set (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

/-- The cap: at most one item (a down-set). -/
def cap : Set (Finset (Fin 2)) := {x | x.card ≤ 1}

/-- Boolean negation of the cap: at least two items (an up-set). -/
def capNeg : Set (Finset (Fin 2)) := {x | 2 ≤ x.card}

theorem questions_upper : ∀ q ∈ (univ : Set (Fin 2)), IsUpperSet {x | sat x q} :=
  fun _ _ _ _ hab ha => hab ha

theorem top_greatest : IsGreatest G {0, 1} := by
  refine ⟨by simp [G], ?_⟩
  intro x hx
  simp only [G, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> decide

/-- `G` has a witness family of size one. -/
theorem G_top_witness : Witness sat univ G {{0, 1}} :=
  greatest_witness questions_upper top_greatest

theorem G_inter_cap : G ∩ cap = {{0}, {1}} := by
  ext x
  simp only [G, cap, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_setOf_eq]
  revert x
  decide

theorem cap_same_profile : Same sat univ (G ∩ cap) G := by
  rw [G_inter_cap]
  intro q _
  constructor
  · exact Poss.mono (by intro x hx; simp only [G, mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
  · rintro -
    exact ⟨{q}, by fin_cases q <;> simp, by simp [sat]⟩

theorem top_not_in_cap : ({0, 1} : Finset (Fin 2)) ∉ cap := by
  simp only [cap, mem_setOf_eq]; decide

/-- Every witness family of `G ∩ cap` has two distinct members. -/
theorem cap_witness_nontrivial (W : Set (Finset (Fin 2))) (hW : Witness sat univ (G ∩ cap) W) :
    W.Nontrivial := by
  have key : ∀ i : Fin 2, ({i} : Finset (Fin 2)) ∈ W := by
    intro i
    have hp : Poss sat (G ∩ cap) i := by
      rw [G_inter_cap]; exact ⟨{i}, by fin_cases i <;> simp, by simp [sat]⟩
    obtain ⟨x, hxW, hxi⟩ := (hW.2 i (mem_univ _)).2 hp
    have hx := hW.1 hxW
    rw [G_inter_cap] at hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    have : x = {i} := by
      rcases hx with rfl | rfl <;> simp only [sat, Finset.mem_singleton] at hxi <;> subst hxi <;> rfl
    exact this ▸ hxW
  exact ⟨{0}, key 0, {1}, key 1, by decide⟩

theorem cap_witness_two_le (W : Set (Finset (Fin 2))) (hW : Witness sat univ (G ∩ cap) W) :
    2 ≤ W.encard := by
  have := (Set.one_lt_encard_iff_nontrivial).2 (cap_witness_nontrivial W hW)
  exact Order.add_one_le_of_lt this

/-- (iii) The negated cap is an up-set. -/
theorem capNeg_upper : IsUpperSet capNeg := fun _ _ hab ha =>
  le_trans ha (Finset.card_le_card hab)

theorem G_inter_capNeg : G ∩ capNeg = {{0, 1}} := by
  ext x
  simp only [G, capNeg, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_setOf_eq]
  revert x
  decide

/-- (iii) The negated cap carries the singleton witness forward. -/
theorem capNeg_witness : Witness sat univ (G ∩ capNeg) {{0, 1}} :=
  upset_evidence_carries_witness questions_upper top_greatest capNeg_upper
    ⟨{0, 1}, by rw [G_inter_capNeg]; rfl⟩

end CapExample

/-! ## B. Signed join-closure -/

section Signed
variable {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]

/-- A coordinate order read through a sign: `true` keeps it, `false` reverses it. -/
def cle {β : Type*} [LinearOrder β] (s : Bool) (a b : β) : Prop := if s then a ≤ b else b ≤ a

/-- The join for the signed coordinate order. -/
def cmax {β : Type*} [LinearOrder β] (s : Bool) (a b : β) : β := if s then max a b else min a b

/-- Signed product order. -/
def sle (σ : ι → Bool) (x y : ∀ i, α i) : Prop := ∀ i, cle (σ i) (x i) (y i)

/-- Signed join: coordinatewise max in the signed order. -/
def sjoin (σ : ι → Bool) (x y : ∀ i, α i) : ∀ i, α i := fun i => cmax (σ i) (x i) (y i)

def SJoinClosed (σ : ι → Bool) (G : Set (∀ i, α i)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, sjoin σ x y ∈ G

/-- A question is a signed up-set. -/
def SignedUp (σ : ι → Bool) {Q : Type*} (sat : (∀ i, α i) → Q → Prop) (q : Q) : Prop :=
  ∀ x y, sle σ x y → sat x q → sat y q

/-- The explicit signed bounds of a finite nonempty carrier. -/
def sbound (σ : ι → Bool) (G : Finset (∀ i, α i)) (h : G.Nonempty) : ∀ i, α i :=
  fun i => if σ i then G.sup' h (fun x => x i) else G.inf' h (fun x => x i)

theorem sle_trans {σ : ι → Bool} {x y z : ∀ i, α i} (h₁ : sle σ x y) (h₂ : sle σ y z) :
    sle σ x z := by
  intro i
  have a := h₁ i; have b := h₂ i
  unfold cle at a b ⊢
  split_ifs at a b ⊢
  · exact le_trans a b
  · exact le_trans b a

theorem sle_sjoin_left {σ : ι → Bool} {x y : ∀ i, α i} : sle σ x (sjoin σ x y) := by
  intro i; unfold cle sjoin cmax
  split_ifs <;> simp

theorem sle_sjoin_right {σ : ι → Bool} {x y : ∀ i, α i} : sle σ y (sjoin σ x y) := by
  intro i; unfold cle sjoin cmax
  split_ifs <;> simp

theorem exists_upper_of_finset (σ : ι → Bool) {G : Set (∀ i, α i)} (hG : SJoinClosed σ G)
    {g₀ : ∀ i, α i} (hg₀ : g₀ ∈ G) (S : Finset (∀ i, α i)) (hS : (↑S : Set _) ⊆ G) :
    ∃ g ∈ G, ∀ x ∈ S, sle σ x g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨g₀, hg₀, by simp⟩
  | insert a S _ ih =>
    obtain ⟨g, hg, hb⟩ := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
    have haG : a ∈ G := hS (Finset.mem_insert_self a S)
    refine ⟨sjoin σ a g, hG a haG g hg, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact sle_sjoin_left
    · exact sle_trans (hb x hx) sle_sjoin_right

/-- Every member lies below the explicit signed bound (no closure needed). -/
theorem sbound_upper (σ : ι → Bool) (G : Finset (∀ i, α i)) (h : G.Nonempty) :
    ∀ x ∈ G, sle σ x (sbound σ G h) := by
  intro x hx i
  unfold cle sbound
  split_ifs
  · exact Finset.le_sup' (fun x => x i) hx
  · exact Finset.inf'_le (fun x => x i) hx

/-- Under signed join-closure the explicit signed bound is a member. -/
theorem sbound_mem (σ : ι → Bool) {G : Finset (∀ i, α i)} (h : G.Nonempty)
    (hG : SJoinClosed σ (↑G : Set (∀ i, α i))) : sbound σ G h ∈ G := by
  obtain ⟨g₀, hg₀⟩ := id h
  obtain ⟨g, hg, hb⟩ := exists_upper_of_finset σ hG hg₀ G subset_rfl
  have : sbound σ G h = g := by
    funext i
    have hbi : ∀ x ∈ G, cle (σ i) (x i) (g i) := fun x hx => hb x hx i
    unfold sbound
    unfold cle at hbi
    by_cases hs : σ i = true
    · simp only [if_pos hs] at hbi ⊢
      exact le_antisymm (Finset.sup'_le _ _ hbi) (Finset.le_sup' (fun x => x i) hg)
    · simp only [if_neg hs] at hbi ⊢
      exact le_antisymm (Finset.inf'_le _ hg) (Finset.le_inf' _ _ hbi)
  rw [this]; exact hg

/-- The explicit signed bound is the greatest member in the signed order. -/
theorem sbound_greatest (σ : ι → Bool) {G : Finset (∀ i, α i)} (h : G.Nonempty)
    (hG : SJoinClosed σ (↑G : Set (∀ i, α i))) :
    sbound σ G h ∈ G ∧ ∀ x ∈ G, sle σ x (sbound σ G h) :=
  ⟨sbound_mem σ h hG, sbound_upper σ G h⟩

/-- Hence it witnesses every signed up-set question. -/
theorem sbound_witness (σ : ι → Bool) {Q : Type*} {sat : (∀ i, α i) → Q → Prop} {Qs : Set Q}
    (hup : ∀ q ∈ Qs, SignedUp σ sat q) {G : Finset (∀ i, α i)} (h : G.Nonempty)
    (hG : SJoinClosed σ (↑G : Set (∀ i, α i))) :
    Witness sat Qs (↑G : Set (∀ i, α i)) {sbound σ G h} :=
  top_witness (sle σ) hup (sbound_mem σ h hG) (sbound_upper σ G h)

/-- One-sided soundness: for any carrier lying below `t`, a "no" at `t` is a "no" for all. -/
theorem signed_outside_no (σ : ι → Bool) {Q : Type*} {sat : (∀ i, α i) → Q → Prop} {q : Q}
    (hup : SignedUp σ sat q) {G : Set (∀ i, α i)} {t : ∀ i, α i}
    (hbound : ∀ x ∈ G, sle σ x t) (hno : ¬ sat t q) : ¬ Poss sat G q :=
  outside_bound_no (sle σ) hup hbound hno

/-- In particular the explicit signed bound of any finite nonempty carrier (closed or not)
is sound for "no". -/
theorem sbound_no_sound (σ : ι → Bool) {Q : Type*} {sat : (∀ i, α i) → Q → Prop} {q : Q}
    (hup : SignedUp σ sat q) (G : Finset (∀ i, α i)) (h : G.Nonempty)
    (hno : ¬ sat (sbound σ G h) q) : ¬ Poss sat (↑G : Set (∀ i, α i)) q :=
  signed_outside_no σ hup (sbound_upper σ G h) hno

end Signed

/-! Supplier instance: two Boolean coordinates `x, y`, question `x ∧ ¬y`, sign `(+,-)`. -/
namespace SupplierExample

abbrev Pt := Fin 2 → Bool

def σ : Fin 2 → Bool := ![true, false]

def pt (a b : Bool) : Pt := ![a, b]

/-- The single question `x ∧ ¬ y`. -/
def sat (p : Pt) (_ : Unit) : Prop := p 0 = true ∧ p 1 = false

theorem question_signed_up : SignedUp σ sat () := by
  intro x y hxy hx
  have a := hxy 0
  have b := hxy 1
  simp only [cle, σ, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    Bool.false_eq_true, ite_false] at a b
  obtain ⟨h0, h1⟩ := hx
  rw [h0] at a; rw [h1] at b
  have t1 : ∀ b : Bool, true ≤ b → b = true := by decide
  have t2 : ∀ b : Bool, b ≤ false → b = false := by decide
  exact ⟨t1 _ a, t2 _ b⟩

theorem corner_yes : sat (pt true false) () := by simp [sat, pt]
theorem low_end_no : ¬ sat (pt false false) () := by simp [sat, pt]
theorem high_end_no : ¬ sat (pt true true) () := by simp [sat, pt]

/-- The product carrier `{0,1}²`. -/
def P : Finset Pt := Finset.univ

theorem P_closed : SJoinClosed σ (↑P : Set Pt) := fun _ _ _ _ => Finset.mem_univ _

theorem P_bound : sbound σ P Finset.univ_nonempty = pt true false := by decide

/-- The corner is admitted and is the witness the closure theorem returns. -/
theorem P_corner_witness : Witness sat univ (↑P : Set Pt) {pt true false} := by
  rw [← P_bound]
  exact sbound_witness σ (fun _ _ => question_signed_up) _ P_closed

/-- Correlated evidence `x ≤ y`. -/
def C : Finset Pt := {pt false false, pt false true, pt true true}

theorem C_nonempty : C.Nonempty := ⟨pt false false, by decide⟩

theorem C_bound : sbound σ C C_nonempty = pt true false := by decide

theorem C_bound_outside : pt true false ∉ C := by decide

theorem C_not_closed : ¬ SJoinClosed σ (↑C : Set Pt) := by
  intro h
  have := h (pt false false) (by decide) (pt true true) (by decide)
  revert this; decide

/-- The outside bound answers yes while no member does. -/
theorem C_bound_yes_but_no_member : sat (sbound σ C C_nonempty) () ∧ ¬ Poss sat (↑C : Set Pt) () := by
  refine ⟨by rw [C_bound]; exact corner_yes, ?_⟩
  rintro ⟨x, hx, hq⟩
  revert hq
  simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [sat, pt]

end SupplierExample

/-! ## C. Reusable versus fresh witness families -/

section Reuse
open scoped Classical
variable {M Q ι : Type*} (sat : M → Q → Prop) (Qs : Set Q) (E : ι → Set M)

/-- `W ⊆ G` serves every history `E j`, `j ∈ J`: `W ∩ E j` has the profile of `G ∩ E j`. -/
def Serves (G : Finset M) (J : Finset ι) (W : Finset M) : Prop :=
  W ⊆ G ∧ ∀ j ∈ J, Same sat Qs ((↑W : Set M) ∩ E j) ((↑G : Set M) ∩ E j)

/-- Least size of a witness family of `G ∩ E j`. -/
noncomputable def fresh (G : Finset M) (j : ι) : ℕ :=
  sInf {n | ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧ V.card = n}

/-- Least size of a single subfamily serving every history in `J`. -/
noncomputable def reuse (G : Finset M) (J : Finset ι) : ℕ :=
  sInf {n | ∃ W : Finset M, Serves sat Qs E G J W ∧ W.card = n}

variable {sat Qs E}

theorem coe_filter_mem (W : Finset M) (S : Set M) :
    (↑(W.filter (· ∈ S)) : Set M) = ↑W ∩ S := by
  ext x; simp

/-- A serving family restricts to a witness family of each history. -/
theorem serves_witness {G W : Finset M} {J : Finset ι} (hW : Serves sat Qs E G J W)
    {j : ι} (hj : j ∈ J) : Witness sat Qs ((↑G : Set M) ∩ E j) ((↑W : Set M) ∩ E j) :=
  ⟨inter_subset_inter_left _ (by exact_mod_cast hW.1), hW.2 j hj⟩

/-- `W` serves all histories iff it meets every nonempty `G ∩ E j ∩ q`. -/
theorem serves_iff {G W : Finset M} {J : Finset ι} (hW : W ⊆ G) :
    Serves sat Qs E G J W ↔
      ∀ j ∈ J, ∀ q ∈ Qs, (∃ x ∈ G, x ∈ E j ∧ sat x q) → ∃ x ∈ W, x ∈ E j ∧ sat x q := by
  have hsub : ∀ j, (↑W : Set M) ∩ E j ⊆ (↑G : Set M) ∩ E j :=
    fun j => inter_subset_inter_left _ (by exact_mod_cast hW)
  constructor
  · intro h j hj q hq ⟨x, hxG, hxE, hxq⟩
    obtain ⟨y, ⟨hyW, hyE⟩, hyq⟩ := (h.2 j hj q hq).2 ⟨x, ⟨hxG, hxE⟩, hxq⟩
    exact ⟨y, hyW, hyE, hyq⟩
  · intro h
    refine ⟨hW, fun j hj => ((witness_iff (hsub j)).2 ?_).2⟩
    rintro q hq ⟨x, ⟨hxG, hxE⟩, hxq⟩
    obtain ⟨y, hyW, hyE, hyq⟩ := h j hj q hq ⟨x, hxG, hxE, hxq⟩
    exact ⟨y, ⟨hyW, hyE⟩, hyq⟩

theorem fresh_nonempty (G : Finset M) (j : ι) :
    {n | ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧ V.card = n}.Nonempty :=
  ⟨_, G.filter (· ∈ E j), by rw [coe_filter_mem]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩, rfl⟩

theorem reuse_nonempty (G : Finset M) (J : Finset ι) :
    {n | ∃ W : Finset M, Serves sat Qs E G J W ∧ W.card = n}.Nonempty :=
  ⟨_, G, ⟨subset_rfl, fun _ _ _ _ => Iff.rfl⟩, rfl⟩

/-- `fresh(E) ≤ reuse` for every history in the family. -/
theorem fresh_le_reuse (G : Finset M) {J : Finset ι} {j : ι} (hj : j ∈ J) :
    fresh sat Qs E G j ≤ reuse sat Qs E G J := by
  obtain ⟨W, hW, hc⟩ := Nat.sInf_mem (reuse_nonempty (sat := sat) (Qs := Qs) (E := E) G J)
  calc fresh sat Qs E G j ≤ (W.filter (· ∈ E j)).card :=
        Nat.sInf_le ⟨_, by rw [coe_filter_mem]; exact serves_witness hW hj, rfl⟩
    _ ≤ W.card := Finset.card_filter_le _ _
    _ = reuse sat Qs E G J := hc

/-- `max_E fresh(E) ≤ reuse`. -/
theorem sup_fresh_le_reuse (G : Finset M) (J : Finset ι) :
    J.sup (fresh sat Qs E G) ≤ reuse sat Qs E G J :=
  Finset.sup_le fun _ hj => fresh_le_reuse G hj

/-- `reuse ≤ Σ_E fresh(E)`: the union of fresh witness families serves every history. -/
theorem reuse_le_sum_fresh (G : Finset M) (J : Finset ι) :
    reuse sat Qs E G J ≤ ∑ j ∈ J, fresh sat Qs E G j := by
  have hV : ∀ j, ∃ V : Finset M, Witness sat Qs ((↑G : Set M) ∩ E j) ↑V ∧
      V.card = fresh sat Qs E G j := fun j => Nat.sInf_mem (fresh_nonempty G j)
  choose V hV hc using hV
  have hVG : ∀ j, V j ⊆ G := fun j x hx => ((hV j).1 hx).1
  have hserve : Serves sat Qs E G J (J.biUnion V) := by
    refine ⟨Finset.biUnion_subset.2 fun j _ => hVG j, fun j hj => ?_⟩
    refine (witness_of_between (hV j) ?_ ?_).2
    · intro x hx
      exact ⟨Finset.mem_biUnion.2 ⟨j, hj, hx⟩, ((hV j).1 hx).2⟩
    · exact inter_subset_inter_left _ (by exact_mod_cast Finset.biUnion_subset.2 fun j _ => hVG j)
  calc reuse sat Qs E G J ≤ (J.biUnion V).card := Nat.sInf_le ⟨_, hserve, rfl⟩
    _ ≤ ∑ j ∈ J, (V j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ J, fresh sat Qs E G j := Finset.sum_congr rfl fun j _ => hc j

/-- With only always-true questions every history has a fresh witness family of size ≤ 1. -/
theorem fresh_le_one_of_trivial (htriv : ∀ x q, sat x q) (G : Finset M) (j : ι) :
    fresh sat Qs E G j ≤ 1 := by
  by_cases hne : ((↑G : Set M) ∩ E j).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hw : Witness sat Qs ((↑G : Set M) ∩ E j) ↑({x} : Finset M) := by
      refine (witness_iff (by simpa using hx)).2 fun q _ _ => ⟨x, by simp, htriv x q⟩
    calc fresh sat Qs E G j ≤ ({x} : Finset M).card := Nat.sInf_le ⟨_, hw, rfl⟩
      _ ≤ 1 := by simp
  · have hw : Witness sat Qs ((↑G : Set M) ∩ E j) ↑(∅ : Finset M) := by
      refine (witness_iff (by simp)).2 fun q _ ⟨x, hx, _⟩ => (hne ⟨x, hx⟩).elim
    calc fresh sat Qs E G j ≤ (∅ : Finset M).card := Nat.sInf_le ⟨_, hw, rfl⟩
      _ ≤ 1 := by simp

end Reuse

/-! Premises `i ∈ Fin 4`; members are 2-element subsets `A`; premise `i` holds of `A` iff
`i ∉ A`; histories `E S` are conjunctions of the premises in `S`; one question `⊤`. -/
namespace GapExample

abbrev M := Finset (Fin 4)

def G : Finset M := (Finset.univ : Finset (Fin 4)).powersetCard 2

def prem (A : M) (i : Fin 4) : Prop := i ∉ A

def E (S : Finset (Fin 4)) : Set M := {A | ∀ i ∈ S, prem A i}

def sat (_ : M) (_ : Unit) : Prop := True

def J : Finset (Finset (Fin 4)) := Finset.univ

theorem G_card : G.card = 6 := by decide

theorem fresh_le_one (S : Finset (Fin 4)) : fresh sat univ E G S ≤ 1 :=
  fresh_le_one_of_trivial (fun _ _ => trivial) G S

/-- For `|S| = 2` the history `E S` leaves exactly the complement of `S`. -/
theorem singleton_history {A : M} (hA : A ∈ G) :
    (↑G : Set M) ∩ E (Finset.univ \ A) = {A} := by
  have hAc : A.card = 2 := (Finset.mem_powersetCard.1 hA).2
  ext x
  simp only [mem_inter_iff, Finset.mem_coe, E, prem, mem_setOf_eq, Finset.mem_sdiff,
    Finset.mem_univ, true_and, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hdis⟩
    have hxc : x.card = 2 := (Finset.mem_powersetCard.1 hx).2
    have hsub : x ⊆ A := fun i hi => by
      by_contra h; exact hdis i h hi
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · rintro rfl
    exact ⟨hA, fun i hi => hi⟩

theorem reuse_eq : reuse sat univ E G J = 6 := by
  apply le_antisymm
  · calc reuse sat univ E G J ≤ G.card :=
          Nat.sInf_le ⟨G, ⟨subset_rfl, fun _ _ _ _ => Iff.rfl⟩, rfl⟩
      _ = 6 := G_card
  · refine le_csInf (reuse_nonempty G J) ?_
    rintro n ⟨W, hW, rfl⟩
    have hGW : G ⊆ W := by
      intro A hA
      have hp : Poss sat ((↑G : Set M) ∩ E (Finset.univ \ A)) () := by
        rw [singleton_history hA]; exact ⟨A, rfl, trivial⟩
      obtain ⟨x, ⟨hxW, hxE⟩, -⟩ := (hW.2 _ (Finset.mem_univ _) () (mem_univ _)).2 hp
      have hx : x ∈ (↑G : Set M) ∩ E (Finset.univ \ A) := ⟨hW.1 hxW, hxE⟩
      rw [singleton_history hA] at hx
      exact (show x = A from hx) ▸ hxW
    exact G_card ▸ Finset.card_le_card hGW

theorem gap : (∀ S, fresh sat univ E G S ≤ 1) ∧ reuse sat univ E G J = 6 :=
  ⟨fresh_le_one, reuse_eq⟩

end GapExample

/-! ## D. Withdrawal with a base family -/

section Withdrawal
open scoped Classical
variable {M Q P : Type*} {sat : M → Q → Prop} {Qs : Set Q}

/-- The history asserting every premise in `S`. -/
def hist (prem : M → P → Prop) (S : Finset P) : Set M := {x | ∀ p ∈ S, prem x p}

/-- Withdrawal from a base family: if `W` serves every history in `𝓢`, then whatever history
is currently in force, retreating to `S' ∈ 𝓢` yields the witness family obtained by filtering
`W` by the members' premise valuations on `S'` alone. -/
theorem withdraw_from_base (prem : M → P → Prop) {G W : Finset M} {𝓢 : Finset (Finset P)}
    (hW : Serves sat Qs (hist prem) G 𝓢 W) (_current : Finset P) {S' : Finset P} (hS' : S' ∈ 𝓢) :
    Witness sat Qs ((↑G : Set M) ∩ hist prem S')
      ↑(W.filter (fun x => ∀ p ∈ S', prem x p)) := by
  have : (↑(W.filter (fun x => ∀ p ∈ S', prem x p)) : Set M) = ↑W ∩ hist prem S' := by
    ext x; simp [hist]
  rw [this]
  exact serves_witness hW hS'

end Withdrawal

/-! A fresh witness family for the current history does not determine the withdrawn one. -/
namespace WithdrawalExample

/-- Question `q`: the installation contains all of `q`. -/
def sat (x q : Finset (Fin 2)) : Prop := q ⊆ x

def G : Set (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

def cap : Set (Finset (Fin 2)) := {x | x.card ≤ 1}

theorem fresh_after_cap : Witness sat univ (G ∩ cap) {{0}, {1}} := by
  have h : G ∩ cap = {{0}, {1}} := by
    ext x
    simp only [G, cap, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_setOf_eq]
    revert x; decide
  rw [h]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

/-- After withdrawing the cap, that fresh family answers "contains both" wrongly. -/
theorem fresh_fails_after_withdrawal :
    ¬ Poss sat ({{0}, {1}} : Set (Finset (Fin 2))) {0, 1} ∧ Poss sat G {0, 1} := by
  refine ⟨?_, ⟨{0, 1}, by simp [G], subset_rfl⟩⟩
  rintro ⟨x, hx, hq⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  revert hq; rcases hx with rfl | rfl <;> unfold sat <;> decide

end WithdrawalExample

/-! ### Source-supported premises -/

section Sources
variable {M P Src : Type*} [DecidableEq P] [DecidableEq Src]

/-- Propositions with at least one remaining source. -/
def effective (L : List (P × Src)) : Set P := {p | ∃ s, (p, s) ∈ L}

/-- The effective evidence: the conjunction of the effective propositions. -/
def evidence (prem : M → P → Prop) (L : List (P × Src)) : Set M :=
  {x | ∀ p ∈ effective L, prem x p}

theorem effective_erase_of_two_sources {L : List (P × Src)} {p : P} {s₁ s₂ : Src}
    (h₂ : (p, s₂) ∈ L) (hne : s₁ ≠ s₂) : effective (L.erase (p, s₁)) = effective L := by
  ext q
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, List.mem_of_mem_erase hs⟩
  · rintro ⟨s, hs⟩
    by_cases h : (q, s) = (p, s₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨s₂, (List.mem_erase_of_ne (by simpa using hne.symm)).2 h₂⟩
    · exact ⟨s, (List.mem_erase_of_ne h).2 hs⟩

/-- Removing one source of a doubly-sourced proposition leaves the evidence unchanged. -/
theorem evidence_erase_of_two_sources (prem : M → P → Prop) {L : List (P × Src)} {p : P}
    {s₁ s₂ : Src} (h₂ : (p, s₂) ∈ L) (hne : s₁ ≠ s₂) :
    evidence prem (L.erase (p, s₁)) = evidence prem L := by
  unfold evidence; rw [effective_erase_of_two_sources h₂ hne]

end Sources

/-! The cap asserted by two sources. -/
namespace TwoSourceCap

def prem (x : Finset (Fin 2)) (_ : Unit) : Prop := x.card ≤ 1

def L : List (Unit × Fin 2) := [((), 0), ((), 1)]

theorem both_sources : evidence prem L = {x | x.card ≤ 1} := by
  ext x; simp [evidence, effective, L, prem]

theorem one_source_removed : evidence prem (L.erase ((), 0)) = evidence prem L :=
  evidence_erase_of_two_sources prem (p := ()) (s₂ := 1) (by simp [L]) (by decide)

theorem both_removed : evidence prem ((L.erase ((), 0)).erase ((), 1)) = univ := by
  ext x; simp [evidence, effective, L]

end TwoSourceCap

/-! ## E. Negation readings -/

section Negation
variable {M : Type*}

/-- A three-valued report on members. -/
structure Report (M : Type*) where
  tr : Set M
  fa : Set M
  un : Set M
  disj_tf : Disjoint tr fa
  disj_tu : Disjoint tr un
  disj_fu : Disjoint fa un
  cover : tr ∪ fa ∪ un = univ

/-- Strong negation: keep members where the report is false. -/
def strongNeg (R : Report M) (G : Set M) : Set M := G ∩ R.fa

/-- Weak negation: keep members where the report is not true. -/
def weakNeg (R : Report M) (G : Set M) : Set M := G ∩ (R.fa ∪ R.un)

theorem weakNeg_eq_compl_tr (R : Report M) (G : Set M) : weakNeg R G = G ∩ R.trᶜ := by
  ext x
  have hc : x ∈ R.tr ∪ R.fa ∪ R.un := R.cover ▸ mem_univ x
  have h1 : x ∈ R.tr → x ∉ R.fa := fun h => disjoint_left.1 R.disj_tf h
  have h2 : x ∈ R.tr → x ∉ R.un := fun h => disjoint_left.1 R.disj_tu h
  simp only [weakNeg, mem_inter_iff, mem_union, mem_compl_iff] at hc ⊢
  tauto

/-- The two readings filter the carrier alike iff no member is undetermined. -/
theorem strong_eq_weak_iff (R : Report M) (G : Set M) :
    strongNeg R G = weakNeg R G ↔ G ∩ R.un = ∅ := by
  constructor
  · intro h
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hG hu
    have : x ∈ strongNeg R G := h ▸ ⟨hG, Or.inr hu⟩
    exact disjoint_left.1 R.disj_fu this.2 hu
  · intro h
    ext x
    simp only [strongNeg, weakNeg, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hG, hf⟩; exact ⟨hG, Or.inl hf⟩
    · rintro ⟨hG, hf | hu⟩
      · exact ⟨hG, hf⟩
      · have hx : x ∈ G ∩ R.un := ⟨hG, hu⟩
        rw [h] at hx
        exact hx.elim

end Negation

/-! The cap "at most one item" is inapplicable on the empty installation. -/
namespace NegationExample

def R : Report (Finset (Fin 2)) where
  tr := {x | x ≠ ∅ ∧ x.card ≤ 1}
  fa := {x | 2 ≤ x.card}
  un := {∅}
  disj_tf := disjoint_left.2 fun x h1 h2 => by simp only [mem_setOf_eq] at h1 h2; omega
  disj_tu := disjoint_left.2 fun x h1 h2 => by
    simp only [mem_setOf_eq, mem_singleton_iff] at h1 h2; exact h1.1 h2
  disj_fu := disjoint_left.2 fun x h1 h2 => by
    simp only [mem_setOf_eq, mem_singleton_iff] at h1 h2; subst h2; simp at h1
  cover := by
    ext x
    simp only [mem_union, mem_setOf_eq, mem_singleton_iff, mem_univ, iff_true]
    by_cases h : x = ∅
    · exact Or.inr h
    · by_cases hc : x.card ≤ 1
      · exact Or.inl (Or.inl ⟨h, hc⟩)
      · exact Or.inl (Or.inr (by omega))

/-- `none`: "nothing is installed"; `some i`: "contains `i`". -/
def sat (x : Finset (Fin 2)) : Option (Fin 2) → Prop
  | none => x = ∅
  | some i => i ∈ x

def G : Set (Finset (Fin 2)) := univ

theorem strong_carrier : strongNeg R G = {{0, 1}} := by
  ext x
  simp only [strongNeg, R, G, mem_inter_iff, mem_univ, true_and, mem_setOf_eq, mem_singleton_iff]
  revert x; decide

/-- `{{a,b}}` is an exact witness family under strong negation. -/
theorem strong_witness : Witness sat univ (strongNeg R G) {{0, 1}} := by
  rw [strong_carrier]; exact ⟨subset_rfl, fun _ _ => Iff.rfl⟩

/-- Under weak negation the same family gives the wrong verdict on "nothing installed". -/
theorem weak_wrong_verdict :
    ¬ Poss sat ({{0, 1}} : Set (Finset (Fin 2))) none ∧ Poss sat (weakNeg R G) none := by
  refine ⟨?_, ⟨∅, ⟨mem_univ _, Or.inr rfl⟩, rfl⟩⟩
  rintro ⟨x, hx, hq⟩
  rw [mem_singleton_iff] at hx; subst hx
  exact absurd hq (by simp [sat])

theorem not_weak_witness : ¬ Witness sat univ (weakNeg R G) {{0, 1}} := fun h =>
  weak_wrong_verdict.1 ((h.2 none (mem_univ _)).2 weak_wrong_verdict.2)

theorem readings_differ : strongNeg R G ≠ weakNeg R G := by
  rw [Ne, strong_eq_weak_iff]
  intro h
  have : (∅ : Finset (Fin 2)) ∈ G ∩ R.un := ⟨mem_univ _, rfl⟩
  rw [h] at this; exact this

end NegationExample

end WitnessExtremes
