import Cascade.Assembly
import Cascade.Support

/-!
# Representatives: when one case answers for a family

Members `M`, questions `Q`, a satisfaction relation `sat : M → Q → Prop`, an admitted family
`Γ : Set M` and a class of questions `Qs : Set Q`.  A *representative* is a verdict
`v : Q → Prop`: a member `t` supplies `v := sat t`; a constructed case supplies its own reading.

* `Poss sat Γ q`: some member of `Γ` satisfies `q`.
* `Decides sat Γ Qs v`: on every question of `Qs`, `v` agrees with `Poss`.
* `Sound`, `Certified`, `CertifiedLe`: the two halves of the criterion; a certificate for `q` is a
  list of requirements (`satR : M → R → Prop`), each separately possible in `Γ`, that together
  force `q` in every member.
* `JointUpTo satR Γ m`, `Joint satR Γ`: separately possible requirements (at most `m` of them, or
  any finite number) are jointly satisfied by one member.

Main results.
* `decides_of_certifiedLe_jointUpTo` (budget form) and `decides_of_certified_joint`: soundness,
  certificates and jointness give `Decides`.
* `decides_iff_sound_certifiedLe_self`: with requirements = questions, `Decides` is exactly
  soundness plus one-requirement certificates (so the criterion loses nothing; its content is in
  the choice of requirements).
* `pairDirected_of_decides`, `nonempty_of_decides`: the converse, through conjunction / top.
* `jointList_of_pairDirected`, `joint_of_pairDirected`: directed + nonempty + conjunction gives
  `Joint`.
* `member_decides_iff`: a member decides iff its profile on `Qs` is greatest.
* `exists_member_decides_iff`: for finite nonempty `Γ` and conjunction-closed `Qs`, a member
  decider exists iff `Γ` is pairwise directed on `Qs`.
* `Nat.*`: on `ℕ` with questions `x ≥ n` the family is directed, no member decides, the constant
  verdict `True` decides and is certified with one-requirement certificates.
* Continuation by evidence: `poss_inter_iff`, `member_decides_inter`, and the separation
  `Subsets.*`.

The file uses no Cascade definitions; the Cascade imports only supply the (partial) Mathlib that
the server's foundation build has compiled.
-/

namespace Cascade.Research.Representatives

universe u v w

variable {M : Type u} {Q : Type v} {R : Type w}

section Defs
variable (sat : M → Q → Prop) (Γ : Set M)

/-- Some member of `Γ` satisfies `q`. -/
def Poss (q : Q) : Prop := ∃ x ∈ Γ, sat x q

/-- The verdict `v` agrees with possibility in `Γ` on every question of `Qs`. -/
def Decides (Qs : Set Q) (v : Q → Prop) : Prop := ∀ q ∈ Qs, (Poss sat Γ q ↔ v q)

/-- What is possible in `Γ` is affirmed by `v` (on `Qs`). -/
def Sound (Qs : Set Q) (v : Q → Prop) : Prop := ∀ q ∈ Qs, Poss sat Γ q → v q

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
  ∀ q ∈ Qs, ∀ r ∈ Qs, Poss sat Γ q → Poss sat Γ r → ∃ x ∈ Γ, sat x q ∧ sat x r

end Defs

variable {sat : M → Q → Prop} {Γ : Set M} {Qs : Set Q} {v : Q → Prop}

theorem Decides.sound (h : Decides sat Γ Qs v) : Sound sat Γ Qs v :=
  fun q hq hp => (h q hq).1 hp

/-! ## The criterion -/

/-- A certificate whose requirements are jointly satisfied by one member yields possibility. -/
theorem poss_of_cert {satR : M → R → Prop} {q : Q} {L : List R} (hc : Cert sat Γ satR q L)
    (hj : ∃ x ∈ Γ, ∀ r ∈ L, satR x r) : Poss sat Γ q := by
  obtain ⟨x, hx, hL⟩ := hj
  exact ⟨x, hx, hc.2 x hx hL⟩

/-- **(b) Budget form.**  Soundness, certificates of length at most `m`, and jointness up to `m`
give `Decides`. -/
theorem decides_of_certifiedLe_jointUpTo {satR : M → R → Prop} {m : ℕ}
    (hs : Sound sat Γ Qs v) (hc : CertifiedLe sat Γ satR m Qs v) (hj : JointUpTo Γ satR m) :
    Decides sat Γ Qs v := by
  intro q hq
  refine ⟨hs q hq, fun hv => ?_⟩
  obtain ⟨L, hL, hcert⟩ := hc q hq hv
  exact poss_of_cert hcert (hj L hL hcert.1)

/-- **(a)** Soundness, certificates and jointness give `Decides`. -/
theorem decides_of_certified_joint {satR : M → R → Prop}
    (hs : Sound sat Γ Qs v) (hc : Certified sat Γ satR Qs v) (hj : Joint Γ satR) :
    Decides sat Γ Qs v := by
  intro q hq
  refine ⟨hs q hq, fun hv => ?_⟩
  obtain ⟨L, hcert⟩ := hc q hq hv
  exact poss_of_cert hcert (hj L.length L le_rfl hcert.1)

/-- Jointness for the empty list is nonemptiness of the family. -/
theorem jointUpTo_zero_iff (satR : M → R → Prop) : JointUpTo Γ satR 0 ↔ Γ.Nonempty := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h [] le_rfl (fun _ h => absurd h List.not_mem_nil)
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩ L hL -
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)]
    exact ⟨x, hx, fun _ h => absurd h List.not_mem_nil⟩

/-- A single separately possible requirement is satisfied by one member. -/
theorem joint_singleton {satR : M → R → Prop} {r : R} (h : ∀ r' ∈ [r], ∃ x ∈ Γ, satR x r') :
    ∃ x ∈ Γ, ∀ r' ∈ [r], satR x r' := by
  obtain ⟨x, hx, h⟩ := h r (List.mem_singleton.2 rfl)
  exact ⟨x, hx, fun r' hr' => by rw [List.mem_singleton.1 hr']; exact h⟩

/-- For a nonempty family, jointness up to one requirement always holds. -/
theorem jointUpTo_one (satR : M → R → Prop) (hne : Γ.Nonempty) : JointUpTo Γ satR 1 := by
  intro L hL hp
  match L, hL with
  | [], _ => exact (jointUpTo_zero_iff satR).2 hne [] le_rfl hp
  | [r], _ => exact joint_singleton hp
  | _ :: _ :: _, h => exact absurd h (by simp)

/-- **The criterion loses nothing.**  Taking the questions themselves as requirements, `Decides`
is exactly soundness plus certificates of length at most one, for a nonempty family.  (The
content of the criterion therefore lies in the choice of a requirement type for which jointness
can be shown.)  Nonemptiness is needed for `←`: over `Γ = ∅` the empty certificate certifies
every question. -/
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

/-- The boundary: over the empty family the constant verdict `True` is sound and certified (by
the empty certificate) for every class, yet decides no nonempty class. -/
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

/-- Finite conjunctions of a nonempty list stay in a conjunction-closed class. -/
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

/-- **Directed + nonempty + conjunction-closed gives joint satisfaction of every finite list.** -/
theorem jointList_of_pairDirected (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hne : Γ.Nonempty) (hD : PairDirected sat Γ Qs) :
    ∀ L : List Q, (∀ q ∈ L, q ∈ Qs ∧ Poss sat Γ q) → ∃ x ∈ Γ, ∀ q ∈ L, sat x q
  | [], _ => ⟨hne.some, hne.some_mem, fun _ h => absurd h List.not_mem_nil⟩
  | q :: L, h => by
    have hq := h q (by simp)
    have hL : ∀ r ∈ L, r ∈ Qs ∧ Poss sat Γ r := fun r hr => h r (List.mem_cons_of_mem _ hr)
    obtain ⟨x0, hx0, h0⟩ := jointList_of_pairDirected hsat hcl hne hD L hL
    cases L with
    | nil =>
      obtain ⟨x, hx, hs⟩ := hq.2
      exact ⟨x, hx, fun r hr => by rw [List.mem_singleton.1 hr]; exact hs⟩
    | cons r L' =>
      obtain ⟨c, hc, hcx⟩ := exists_conj and hsat hcl L' r (hL r (by simp)).1
        (fun s hs => (hL s (List.mem_cons_of_mem _ hs)).1)
      have hpc : Poss sat Γ c :=
        ⟨x0, hx0, (hcx x0).2 ⟨h0 r (by simp), fun s hs => h0 s (List.mem_cons_of_mem _ hs)⟩⟩
      obtain ⟨x, hx, hsq, hsc⟩ := hD q hq.1 c hc hq.2 hpc
      obtain ⟨hr, hL'⟩ := (hcx x).1 hsc
      refine ⟨x, hx, fun s hs => ?_⟩
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact hsq
      · exact hr
      · exact hL' s hs

/-- **(c) Converse, directedness.**  If `Qs` is closed under a conjunction `and` that `v`
respects (`v q → v r → v (and q r)`), a deciding verdict makes `Γ` pairwise directed on `Qs`. -/
theorem pairDirected_of_decides (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hv : ∀ q r, v q → v r → v (and q r))
    (h : Decides sat Γ Qs v) : PairDirected sat Γ Qs := by
  intro q hq r hr hpq hpr
  obtain ⟨x, hx, hs⟩ := (h _ (hcl q hq r hr)).2 (hv q r ((h q hq).1 hpq) ((h r hr).1 hpr))
  exact ⟨x, hx, (hsat x q r).1 hs⟩

end Conj

/-- **(c) Converse, nonemptiness.**  If some question `top ∈ Qs` is affirmed by `v`, a deciding
verdict forces `Γ` nonempty.  (No hypothesis on `sat _ top` is needed.) -/
theorem nonempty_of_decides {top : Q} (htop : top ∈ Qs) (hv : v top) (h : Decides sat Γ Qs v) :
    Γ.Nonempty := by
  obtain ⟨x, hx, -⟩ := (h top htop).2 hv
  exact ⟨x, hx⟩

/-- **(d)** Pairwise directed (on all requirements) + nonempty + a conjunction on requirements
gives `Joint`. -/
theorem joint_of_pairDirected {satR : M → R → Prop} (andR : R → R → R)
    (hsat : ∀ x r s, satR x (andR r s) ↔ satR x r ∧ satR x s) (hne : Γ.Nonempty)
    (hD : PairDirected satR Γ Set.univ) : Joint Γ satR := by
  intro m L _ hp
  exact jointList_of_pairDirected (Qs := Set.univ) andR hsat (fun _ _ _ _ => trivial) hne hD L
    (fun r hr => ⟨trivial, hp r hr⟩)

/-! ## Member representatives -/

/-- **(e)** A member `t ∈ Γ` decides `Qs` iff its profile on `Qs` contains every member's. -/
theorem member_decides_iff {t : M} (ht : t ∈ Γ) :
    Decides sat Γ Qs (sat t) ↔ ∀ x ∈ Γ, ∀ q ∈ Qs, sat x q → sat t q := by
  constructor
  · intro h x hx q hq hs
    exact (h q hq).1 ⟨x, hx, hs⟩
  · intro h q hq
    exact ⟨fun ⟨x, hx, hs⟩ => h x hx q hq hs, fun hs => ⟨t, ht, hs⟩⟩

/-- For a finite family, any `t` has a finite list of its own questions that, satisfied by a
member, forces that member's profile to contain `t`'s. -/
theorem exists_separating_list (hfin : Γ.Finite) (t : M) :
    ∃ L : List Q, (∀ q ∈ L, q ∈ Qs ∧ sat t q) ∧
      ∀ y ∈ Γ, (∀ q ∈ L, sat y q) → ∀ q ∈ Qs, sat t q → sat y q := by
  classical
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
  clear hfin
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert y S _ ih =>
    obtain ⟨L, hL, hsep⟩ := ih
    by_cases hy : ∃ q ∈ Qs, sat t q ∧ ¬ sat y q
    · obtain ⟨q, hq, htq, hyq⟩ := hy
      refine ⟨q :: L, ?_, fun z hz hzL => ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨hq, htq⟩
        · exact hL r hr
      · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
        · exact absurd (hzL q (by simp)) hyq
        · exact hsep z (Finset.mem_coe.2 hz) fun r hr => hzL r (List.mem_cons_of_mem _ hr)
    · refine ⟨L, hL, fun z hz hzL => ?_⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact fun q hq htq => Classical.byContradiction fun h => hy ⟨q, hq, htq, h⟩
      · exact hsep z (Finset.mem_coe.2 hz) hzL

/-- For a finite nonempty family, pairwise directed on a conjunction-closed class, some member's
profile on the class contains every member's. -/
theorem exists_greatest_profile (and : Q → Q → Q)
    (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hfin : Γ.Finite) (hne : Γ.Nonempty)
    (hD : PairDirected sat Γ Qs) : ∃ t ∈ Γ, ∀ x ∈ Γ, ∀ q ∈ Qs, sat x q → sat t q := by
  classical
  -- two members have a common upper bound of profiles
  have up : ∀ a ∈ Γ, ∀ b ∈ Γ, ∃ c ∈ Γ,
      (∀ q ∈ Qs, sat a q → sat c q) ∧ (∀ q ∈ Qs, sat b q → sat c q) := by
    intro a ha b hb
    obtain ⟨La, hLa, sa⟩ := exists_separating_list (sat := sat) (Qs := Qs) hfin a
    obtain ⟨Lb, hLb, sb⟩ := exists_separating_list (sat := sat) (Qs := Qs) hfin b
    obtain ⟨c, hc, hall⟩ := jointList_of_pairDirected and hsat hcl hne hD (La ++ Lb) (by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact ⟨(hLa r hr).1, a, ha, (hLa r hr).2⟩
      · exact ⟨(hLb r hr).1, b, hb, (hLb r hr).2⟩)
    exact ⟨c, hc, sa c hc (fun r hr => hall r (List.mem_append_left _ hr)),
      sb c hc (fun r hr => hall r (List.mem_append_right _ hr))⟩
  have key : ∀ T : Finset M, ∃ t ∈ Γ, ∀ x ∈ T, x ∈ Γ → ∀ q ∈ Qs, sat x q → sat t q := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨hne.some, hne.some_mem, fun x hx => by simp at hx⟩
    | insert y T _ ih =>
      obtain ⟨t, ht, htT⟩ := ih
      by_cases hy : y ∈ Γ
      · obtain ⟨c, hc, htc, hyc⟩ := up t ht y hy
        refine ⟨c, hc, fun x hx hxΓ q hq hs => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hyc q hq hs
        · exact htc q hq (htT x hx hxΓ q hq hs)
      · refine ⟨t, ht, fun x hx hxΓ => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact absurd hxΓ hy
        · exact htT x hx hxΓ
  obtain ⟨S, hS⟩ := hfin.exists_finset_coe
  obtain ⟨t, ht, h⟩ := key S
  refine ⟨t, ht, fun x hx => h x ?_ hx⟩
  rw [← hS] at hx
  exact Finset.mem_coe.1 hx

/-- **(f)** For a finite nonempty family and a conjunction-closed class, some member decides iff
the family is pairwise directed on the class. -/
theorem exists_member_decides_iff (and : Q → Q → Q)
    (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (hcl : ∀ q ∈ Qs, ∀ r ∈ Qs, and q r ∈ Qs) (hfin : Γ.Finite) (hne : Γ.Nonempty) :
    (∃ t ∈ Γ, Decides sat Γ Qs (sat t)) ↔ PairDirected sat Γ Qs := by
  constructor
  · rintro ⟨t, -, h⟩
    exact pairDirected_of_decides and hsat hcl (fun q r hq hr => (hsat t q r).2 ⟨hq, hr⟩) h
  · intro hD
    obtain ⟨t, ht, h⟩ := exists_greatest_profile and hsat hcl hfin hne hD
    exact ⟨t, ht, (member_decides_iff ht).2 h⟩

/-! ## Witness transfer, abstractly -/

/-- Adding one question to a decided class keeps it decided exactly when the representative's
verdict on that question is right. -/
theorem decides_insert_iff {q : Q} :
    Decides sat Γ (insert q Qs) v ↔ Decides sat Γ Qs v ∧ (Poss sat Γ q ↔ v q) := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (Set.mem_insert_of_mem _ hr), h q (Set.mem_insert _ _)⟩
  · rintro ⟨h, hq⟩ r hr
    rcases hr with rfl | hr
    · exact hq
    · exact h r hr

/-- **Witness transfer.**  A question affirmed by a representative that decides a class
containing it is satisfied by some member. -/
theorem poss_of_decides {q : Q} (h : Decides sat Γ Qs v) (hq : q ∈ Qs) (hv : v q) :
    Poss sat Γ q :=
  (h q hq).2 hv

/-! ## Continuation by evidence -/

/-- **(h)** Restricting to the members satisfying the evidence `e` is conjoining `e`. -/
theorem poss_inter_iff (and : Q → Q → Q) (hsat : ∀ x q r, sat x (and q r) ↔ sat x q ∧ sat x r)
    (e q : Q) : Poss sat (Γ ∩ {x | sat x e}) q ↔ Poss sat Γ (and e q) := by
  constructor
  · rintro ⟨x, ⟨hx, he⟩, hq⟩
    exact ⟨x, hx, (hsat x e q).2 ⟨he, hq⟩⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨he, hq⟩ := (hsat x e q).1 h
    exact ⟨x, ⟨hx, he⟩, hq⟩

/-- **(i)** A member decider survives evidence from its own class: if `t ∈ Γ` decides `Qs`,
`e ∈ Qs` and `e` is possible in `Γ`, then `t` satisfies `e` and decides `Qs` for the survivors.
(No closure of `Qs` under conjunction is needed.) -/
theorem member_decides_inter {t : M} {e : Q} (ht : t ∈ Γ) (h : Decides sat Γ Qs (sat t))
    (he : e ∈ Qs) (hp : Poss sat Γ e) :
    t ∈ Γ ∩ {x | sat x e} ∧ Decides sat (Γ ∩ {x | sat x e}) Qs (sat t) := by
  have hte : sat t e := (h e he).1 hp
  refine ⟨⟨ht, hte⟩, (member_decides_iff (Γ := Γ ∩ {x | sat x e}) ⟨ht, hte⟩).2 fun x hx q hq hs => ?_⟩
  exact (member_decides_iff ht).1 h x hx.1 q hq hs

end Cascade.Research.Representatives
