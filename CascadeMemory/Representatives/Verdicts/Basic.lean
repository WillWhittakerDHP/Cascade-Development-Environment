import Cascade.Assembly
import Cascade.Support

/-!
# Verdicts that decide what is possible in a family

Members `M`, questions `Q`, a satisfaction relation `sat : M → Q → Prop`, an admitted family
`Γ : Set M` and a class of questions `Qs : Set Q`.  A *representative* is a verdict
`v : Q → Prop`: a member `t` supplies `v := sat t`; a constructed case supplies its own reading.

* `Poss sat Γ q`: some member of `Γ` satisfies `q`.
* `Decides sat Γ Qs v`: on every question of `Qs`, `v` agrees with `Poss`.
* `Sound`, `Certified`, `CertifiedLe`: the two halves of the criterion; a certificate for `q` is a
  list of requirements (`satR : M → R → Prop`), each separately possible in `Γ`, that together
  force `q` in every member.
* `JointUpTo Γ satR m`, `Joint Γ satR`: separately possible requirements (at most `m` of them, or
  any finite number) are jointly satisfied by one member.

Main results.
* `decides_not_iff`: a verdict decides what is necessary in `Γ` exactly when its negation decides the possibility of the
  negated questions.
* `decides_of_certifiedLe_jointUpTo` (budget form) and `decides_of_certified_joint`: soundness,
  certificates and jointness give `Decides`.
* `decides_iff_sound_certifiedLe_self`: over a nonempty family, with requirements = questions, `Decides` is exactly
  soundness plus one-requirement certificates.  Over the empty family this fails (`empty_family_boundary`).
* `pairDirected_of_decides`, `nonempty_of_decides`: if `Qs` is closed under conjunction, a deciding verdict that
  respects it makes the family pairwise directed on `Qs`; a deciding verdict that affirms some question of `Qs` makes
  the family nonempty.
* `jointList_of_pairDirected`, `joint_of_pairDirected`: directed + nonempty + conjunction gives
  `Joint`.
* `member_decides_iff`: a member decides iff its profile on `Qs` is greatest.
* `exists_separating_list`: for a finite family and any `t`, some finite list of questions of `Qs` that `t` satisfies is
  satisfied only by members that satisfy every question of `Qs` that `t` does.
* `poss_inter_iff`, `member_decides_inter`: restriction to the members that satisfy a question `e`.  For `e` outside the
  class, the verdicts on the class need not determine those of the restricted family
  (`Examples.Subsets.continuation_not_determined`); `Limits.serves_restriction_iff` gives the exact condition.
-/

namespace Cascade.Representatives

universe u v w

variable {M : Type u} {Q : Type v} {R : Type w}

section Defs
variable (sat : M → Q → Prop) (Γ : Set M)

/-- Some member of `Γ` satisfies `q`. -/
def Poss (q : Q) : Prop := ∃ x ∈ Γ, sat x q

/-- The verdict `v` agrees with possibility in `Γ` on every question of `Qs`. -/
def Decides (Qs : Set Q) (v : Q → Prop) : Prop := ∀ q ∈ Qs, (Representatives.Poss sat Γ q ↔ v q)

/-- What is possible in `Γ` is affirmed by `v` (on `Qs`). -/
def Sound (Qs : Set Q) (v : Q → Prop) : Prop := ∀ q ∈ Qs, Representatives.Poss sat Γ q → v q

/-- `L` certifies `q` in `Γ`: each requirement of `L` is separately possible in `Γ`, and every member
satisfying all of `L` satisfies `q`. -/
def Cert (satR : M → R → Prop) (q : Q) (L : List R) : Prop :=
  (∀ r ∈ L, ∃ x ∈ Γ, satR x r) ∧ ∀ x ∈ Γ, (∀ r ∈ L, satR x r) → sat x q

/-- Every question of `Qs` affirmed by `v` has a certificate. -/
def Certified (satR : M → R → Prop) (Qs : Set Q) (v : Q → Prop) : Prop :=
  ∀ q ∈ Qs, v q → ∃ L : List R, Cert sat Γ satR q L

/-- Every question of `Qs` affirmed by `v` has a certificate of length at most `m`. -/
def CertifiedLe (satR : M → R → Prop) (m : ℕ) (Qs : Set Q) (v : Q → Prop) : Prop :=
  ∀ q ∈ Qs, v q → ∃ L : List R, L.length ≤ m ∧ Cert sat Γ satR q L

/-- Any list of at most `m` separately possible requirements is jointly satisfied by one member. -/
def JointUpTo (satR : M → R → Prop) (m : ℕ) : Prop :=
  ∀ L : List R, L.length ≤ m → (∀ r ∈ L, ∃ x ∈ Γ, satR x r) → ∃ x ∈ Γ, ∀ r ∈ L, satR x r

/-- Any finite list of separately possible requirements is jointly satisfied by one member. -/
def Joint (satR : M → R → Prop) : Prop := ∀ m, JointUpTo Γ satR m

/-- Pairwise directedness of `Γ` on `Qs`: two questions of `Qs` each possible are jointly
satisfied by one member. -/
def PairDirected (Qs : Set Q) : Prop :=
  ∀ q ∈ Qs, ∀ r ∈ Qs, Representatives.Poss sat Γ q → Representatives.Poss sat Γ r → ∃ x ∈ Γ, sat x q ∧ sat x r

end Defs

variable {sat : M → Q → Prop} {Γ : Set M} {Qs : Set Q} {v : Q → Prop}

theorem Decides.sound (h : Decides sat Γ Qs v) : Sound sat Γ Qs v :=
  fun q hq hp => (h q hq).1 hp

theorem decides_not_iff :
    Decides (fun x q => ¬ sat x q) Γ Qs (fun q => ¬ v q) ↔ ∀ q ∈ Qs, ((∀ x ∈ Γ, sat x q) ↔ v q) := by
  refine forall₂_congr fun q _ => ?_
  rw [← not_iff_not (a := ∀ x ∈ Γ, sat x q)]
  simp [Poss]

/-! ## The criterion -/

theorem poss_of_cert {satR : M → R → Prop} {q : Q} {L : List R} (hc : Cert sat Γ satR q L)
    (hj : ∃ x ∈ Γ, ∀ r ∈ L, satR x r) : Representatives.Poss sat Γ q := by
  obtain ⟨x, hx, hL⟩ := hj
  exact ⟨x, hx, hc.2 x hx hL⟩

theorem decides_of_certifiedLe_jointUpTo {satR : M → R → Prop} {m : ℕ}
    (hs : Sound sat Γ Qs v) (hc : CertifiedLe sat Γ satR m Qs v) (hj : JointUpTo Γ satR m) :
    Decides sat Γ Qs v := by
  intro q hq
  refine ⟨hs q hq, fun hv => ?_⟩
  obtain ⟨L, hL, hcert⟩ := hc q hq hv
  exact poss_of_cert hcert (hj L hL hcert.1)

theorem decides_of_certified_joint {satR : M → R → Prop}
    (hs : Sound sat Γ Qs v) (hc : Certified sat Γ satR Qs v) (hj : Joint Γ satR) :
    Decides sat Γ Qs v := by
  intro q hq
  refine ⟨hs q hq, fun hv => ?_⟩
  obtain ⟨L, hcert⟩ := hc q hq hv
  exact poss_of_cert hcert (hj L.length L le_rfl hcert.1)

theorem jointUpTo_zero_iff (satR : M → R → Prop) : JointUpTo Γ satR 0 ↔ Γ.Nonempty := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h [] le_rfl (fun _ h => absurd h List.not_mem_nil)
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩ L hL -
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)]
    exact ⟨x, hx, fun _ h => absurd h List.not_mem_nil⟩

theorem joint_singleton {satR : M → R → Prop} {r : R} (h : ∀ r' ∈ [r], ∃ x ∈ Γ, satR x r') :
    ∃ x ∈ Γ, ∀ r' ∈ [r], satR x r' := by
  obtain ⟨x, hx, h⟩ := h r (List.mem_singleton.2 rfl)
  exact ⟨x, hx, fun r' hr' => by rw [List.mem_singleton.1 hr']; exact h⟩

theorem jointUpTo_one (satR : M → R → Prop) (hne : Γ.Nonempty) : JointUpTo Γ satR 1 := by
  intro L hL hp
  match L, hL with
  | [], _ => exact (jointUpTo_zero_iff satR).2 hne [] le_rfl hp
  | [r], _ => exact joint_singleton hp
  | _ :: _ :: _, h => exact absurd h (by simp)

theorem decides_iff_sound_certifiedLe_self (hne : Γ.Nonempty) :
    Decides sat Γ Qs v ↔ Sound sat Γ Qs v ∧ CertifiedLe sat Γ sat 1 Qs v := by
  constructor
  · intro h
    refine ⟨h.sound, fun q hq hv => ?_⟩
    obtain ⟨x, hx, hs⟩ := (h q hq).2 hv
    refine ⟨[q], le_rfl, fun r hr => ?_, fun y _ hy => hy q (List.mem_singleton.2 rfl)⟩
    rw [List.mem_singleton.1 hr]; exact ⟨x, hx, hs⟩
  · rintro ⟨hs, hc⟩
    exact decides_of_certifiedLe_jointUpTo hs hc (jointUpTo_one sat hne)

theorem empty_family_boundary (q : Q) :
    Sound sat (∅ : Set M) {q} (fun _ => True) ∧ CertifiedLe sat (∅ : Set M) sat 0 {q} (fun _ => True) ∧
      ¬ Decides sat (∅ : Set M) {q} (fun _ => True) := by
  refine ⟨fun _ _ ⟨_, h, _⟩ => absurd h (Set.notMem_empty _), fun _ _ _ => ⟨[], le_rfl,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Set.notMem_empty _)⟩, fun h => ?_⟩
  obtain ⟨_, h, -⟩ := (h q rfl).2 trivial
  exact Set.notMem_empty _ h

/-! ## Directedness, conjunction and jointness -/

section Conj
variable (and : Q → Q → Q)

theorem exists_conj (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) :
    ∀ (L : List Q) (q : Q), q ∈ Qs → (∀ r ∈ L, r ∈ Qs) →
      ∃ c ∈ Qs, ∀ x, sat x c ↔ sat x q ∧ ∀ r ∈ L, sat x r
  | [], q, hq, _ => ⟨q, hq, fun x => by simp⟩
  | r :: L, q, hq, hL => by
    obtain ⟨c, hc, hcx⟩ := exists_conj hsat hcl L (and q r) (hcl q hq r (hL r (by simp)))
      (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    refine ⟨c, hc, fun x => ?_⟩
    rw [hcx, hsat]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h2
      · exact h3 s hs
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 r (List.mem_cons_self ..)⟩, fun s hs => h2 s (List.mem_cons_of_mem _ hs)⟩

theorem jointList_of_pairDirected (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hne : Γ.Nonempty) (hD : PairDirected sat Γ Qs) :
    ∀ L : List Q, (∀ q ∈ L, q ∈ Qs ∧ Representatives.Poss sat Γ q) → ∃ x ∈ Γ, ∀ q ∈ L, sat x q
  | [], _ => ⟨hne.some, hne.some_mem, fun _ h => absurd h List.not_mem_nil⟩
  | q :: L, h => by
    have hq := h q (by simp)
    have hL : ∀ r ∈ L, r ∈ Qs ∧ Representatives.Poss sat Γ r := fun r hr => h r (List.mem_cons_of_mem _ hr)
    obtain ⟨x0, hx0, h0⟩ := jointList_of_pairDirected hsat hcl hne hD L hL
    cases L with
    | nil =>
      obtain ⟨x, hx, hs⟩ := hq.2
      exact ⟨x, hx, fun r hr => by rw [List.mem_singleton.1 hr]; exact hs⟩
    | cons r L' =>
      obtain ⟨c, hc, hcx⟩ := exists_conj and hsat hcl L' r (hL r (by simp)).1
        (fun s hs => (hL s (List.mem_cons_of_mem _ hs)).1)
      have hpc : Representatives.Poss sat Γ c :=
        ⟨x0, hx0, (hcx x0).2 ⟨h0 r (by simp), fun s hs => h0 s (List.mem_cons_of_mem _ hs)⟩⟩
      obtain ⟨x, hx, hsq, hsc⟩ := hD q hq.1 c hc hq.2 hpc
      obtain ⟨hr, hL'⟩ := (hcx x).1 hsc
      refine ⟨x, hx, fun s hs => ?_⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact hsq
      · exact hr
      · exact hL' s hs

theorem pairDirected_of_decides (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hv : ∀ q r, v q → v r → v (and q r))
    (h : Decides sat Γ Qs v) : PairDirected sat Γ Qs := by
  intro q hq r hr hpq hpr
  obtain ⟨x, hx, hs⟩ := (h _ (hcl q hq r hr)).2 (hv q r ((h q hq).1 hpq) ((h r hr).1 hpr))
  exact ⟨x, hx, (hsat x q r).1 hs⟩

end Conj

theorem nonempty_of_decides {top : Q} (htop : top ∈ Qs) (hv : v top) (h : Decides sat Γ Qs v) :
    Γ.Nonempty := by
  obtain ⟨x, hx, -⟩ := (h top htop).2 hv
  exact ⟨x, hx⟩

theorem joint_of_pairDirected {satR : M → R → Prop} (andR : R → R → R)
    (hsat : ∀ x r s, satR x (andR r s) ↔ satR x r ∧ satR x s) (hne : Γ.Nonempty)
    (hD : PairDirected satR Γ Set.univ) : Joint Γ satR := by
  intro m L _ hp
  exact jointList_of_pairDirected (Qs := Set.univ) andR hsat (fun _ _ _ _ => trivial) hne hD L
    (fun r hr => ⟨trivial, hp r hr⟩)

/-! ## Member representatives -/

theorem member_decides_iff {t : M} (ht : t ∈ Γ) :
    Decides sat Γ Qs (sat t) ↔ ∀ x ∈ Γ, ∀ q ∈ Qs, sat x q → sat t q := by
  constructor
  · intro h x hx q hq hs
    exact (h q hq).1 ⟨x, hx, hs⟩
  · intro h q hq
    exact ⟨fun ⟨x, hx, hs⟩ => h x hx q hq hs, fun hs => ⟨t, ht, hs⟩⟩

theorem exists_separating_list (hfin : Γ.Finite) (t : M) :
    ∃ L : List Q, (∀ q ∈ L, q ∈ Qs ∧ sat t q) ∧
      ∀ y ∈ Γ, (∀ q ∈ L, sat y q) → ∀ q ∈ Qs, sat t q → sat y q := by
  classical
  have key (y : M) : ∃ L : List Q, (∀ q ∈ L, q ∈ Qs ∧ sat t q) ∧
      ((∀ q ∈ L, sat y q) → ∀ q ∈ Qs, sat t q → sat y q) := by
    by_cases h : ∀ q ∈ Qs, sat t q → sat y q
    · exact ⟨[], by simp, fun _ => h⟩
    · push Not at h
      obtain ⟨q, hq, ht, hy⟩ := h
      exact ⟨[q], by simp [hq, ht], fun h => absurd (h q (by simp)) hy⟩
  choose L hL hs using key
  refine ⟨hfin.toFinset.toList.flatMap L, fun q hq => ?_, fun y hy h => hs y fun q hq => h q ?_⟩
  · obtain ⟨y, -, hq⟩ := List.mem_flatMap.1 hq
    exact hL y q hq
  · exact List.mem_flatMap.2 ⟨y, by simpa using hy, hq⟩

/-! ## Restriction to the members satisfying a question -/

theorem poss_inter_iff (and : Q → Q → Q) (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (e q : Q) : Representatives.Poss sat (Γ ∩ {x | sat x e}) q ↔ Representatives.Poss sat Γ (and e q) := by
  constructor
  · rintro ⟨x, ⟨hx, he⟩, hq⟩
    exact ⟨x, hx, (hsat x e q).2 ⟨he, hq⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨he, hq⟩ := (hsat x e q).1 h
    exact ⟨x, ⟨hx, he⟩, hq⟩

theorem member_decides_inter {t : M} {e : Q} (ht : t ∈ Γ) (h : Decides sat Γ Qs (sat t))
    (he : e ∈ Qs) (hp : Representatives.Poss sat Γ e) :
    t ∈ Γ ∩ {x | sat x e} ∧ Decides sat (Γ ∩ {x | sat x e}) Qs (sat t) := by
  have hte : sat t e := (h e he).1 hp
  refine ⟨⟨ht, hte⟩, (member_decides_iff (Γ := Γ ∩ {x | sat x e}) ⟨ht, hte⟩).2 fun x hx q hq hs => ?_⟩
  exact (member_decides_iff ht).1 h x hx.1 q hq hs

end Cascade.Representatives
