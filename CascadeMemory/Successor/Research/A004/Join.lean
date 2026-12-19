import Research.A004.ElementField
import Research.A004.SeparableLaws

/-!
# Joining the field formula (part A) to separable laws (part B) — A004 follow-up

* **J1** `field_lawFamily`, `field_admFamily`: if the classification laws are separable with
  per-bearer allowed sets `A b`, and a record reads the signature at the answer, the field of the
  answer is `{x | Lic x ∧ ∃ s ∈ A x, R s}` (all `A b` nonempty ⇔ the laws are consistent,
  `exists_iff_nonempty`).
* **J2** `famL_field_formula`: the released `Organization.IntegratedLaws.famL` under its three laws
  has landing field given by the formula with `A x = perspSet x ∩ interiorSet x ∩ crossSet`, the
  three laws' own per-bearer sets (`perspLaw_iff_sets`, `interiorLaw_iff_sets`,
  `crossLaw_iff_sets`).  `A_iff_lawA` derives the hand-built `ElementField.Integrated.A True` from
  these sets; `famL_field_eq_lawFamily` shows that the situation shape is idle.
* **J3** `amo_idle`: "at most one portion in `S`" added to `famL` leaves the landing field `{1}`
  (idle).  `impLaw_not_separable`, `imp_empties`: "if `p₂ ∈ S` then `p₁ ∈ S`" is not separable and
  empties the landing field of `famL` (formula of the separable laws: `{1}`);
  `persp_imp_absorbed`: with `perspLaw` it reduces to the separable fact `p₂ ∉ S`.
  `amo_with_ext_empties`: at-most-one binds once `q` is exterior (field `∅` vs formula `{1}`);
  `coupled_abstract`: a nonempty case where at-most-one shrinks the field from everything to `{2}`.
-/

namespace Organization.ElementField.Join
open Cascade.Answer Organization.Laws Organization.Perspectives Organization.SeparableLaws
  Organization.ElementField

section J1
variable {β P C : Type}

/-- Answers and classifications: the answer is licensed, the record holds of the answer's
signature, and the classification satisfies the law `L`. -/
def lawFamily (L : Law β P C) (Lic : β → Prop) (R : (P → Set C) → Prop) :
    Set (β × Classif β P C) :=
  {p | Lic p.1 ∧ R (sigC p.2 p.1) ∧ L p.2}

/-- A separable law family is an element family over signatures (through `sigC`/`ofSigs`). -/
theorem lawFamily_field_eq_element (L : Law β P C) (A : β → Set (P → Set C))
    (hA : ∀ c, L c ↔ ∀ b, sigC c b ∈ A b) (Lic : β → Prop) (R : (P → Set C) → Prop) :
    Field (lawFamily L Lic R) Prod.fst = Field (elementFamily A Lic R) Prod.fst :=
  field_eq_of_codes _ _ A Lic R (fun p => (p.1, sigC p.2)) (fun q => (q.1, ofSigs q.2))
    (fun p ⟨hl, hr, hL⟩ => ⟨⟨hl, hr, (hA p.2).1 hL⟩, rfl⟩)
    (fun q ⟨hl, hr, hv⟩ => ⟨⟨hl, hr, (hA _).2 hv⟩, rfl⟩)

/-- For a separable law, all per-bearer sets are nonempty iff the law has a model. -/
theorem exists_iff_nonempty (L : Law β P C) (A : β → Set (P → Set C))
    (hA : ∀ c, L c ↔ ∀ b, sigC c b ∈ A b) : (∃ c, L c) ↔ ∀ b, (A b).Nonempty := by
  constructor
  · rintro ⟨c, hc⟩ b; exact ⟨_, (hA c).1 hc b⟩
  · intro h; exact ⟨ofSigs fun b => (h b).some, (hA _).2 fun b => (h b).some_mem⟩

/-- **J1, the bridge**: separable laws plus a record at the answer give the field formula. -/
theorem field_lawFamily (L : Law β P C) (A : β → Set (P → Set C))
    (hA : ∀ c, L c ↔ ∀ b, sigC c b ∈ A b) (Lic : β → Prop) (R : (P → Set C) → Prop)
    (hL : ∃ c, L c) :
    Field (lawFamily L Lic R) Prod.fst = {x | Lic x ∧ ∃ s ∈ A x, R s} := by
  rw [lawFamily_field_eq_element L A hA, field_elementFamily A Lic R ((exists_iff_nonempty L A hA).1 hL)]
  rfl

/-- **J1 for `Adm`**: named data and a list of separable laws. -/
theorem field_admFamily (named : Set β) (c₀ : Classif β P C) (Ls : List (Law β P C))
    (h : ∀ L ∈ Ls, Separable L) (Lic : β → Prop) (R : (P → Set C) → Prop) :
    ∃ A : β → Set (P → Set C), (∀ c, c ∈ Adm named c₀ Ls ↔ ∀ b, sigC c b ∈ A b) ∧
      ((Adm named c₀ Ls).Nonempty →
        Field (lawFamily (fun c => c ∈ Adm named c₀ Ls) Lic R) Prod.fst =
          {x | Lic x ∧ ∃ s ∈ A x, R s}) := by
  obtain ⟨A, hA⟩ := adm_separable named c₀ Ls h
  exact ⟨A, hA, fun ⟨c, hc⟩ => field_lawFamily _ A hA Lic R ⟨c, hc⟩⟩

end J1

/-! ## J2: the integrated laws -/

section J2
open Organization.Integrated Organization.IntegratedLaws
open Organization.Indispensable (sOf)

abbrev Sig := Bool → Set ICl

/-- `perspLaw`'s per-bearer set. -/
def perspSet (b : ℕ) : Set Sig := {s | b = 0 → Sum.inr () ∉ s true}
/-- `interiorLaw`'s per-bearer set. -/
def interiorSet (b : ℕ) : Set Sig := {s | ¬ Named b → Sum.inl AClass.liner ∈ s false}
/-- `crossLaw`'s (bearer-independent) set, as in the released `crossLaw_pointwise`. -/
def crossSet : Set Sig :=
  {s | (Sum.inl AClass.liner ∈ s false → Sum.inr () ∉ s true) ∧
    (Sum.inl AClass.ext ∈ s false → Sum.inr () ∈ s true)}

/-- The per-bearer allowed signatures under the three laws. -/
def lawA (b : ℕ) : Set Sig := perspSet b ∩ interiorSet b ∩ crossSet

/-- The record: the landing is in `S`. -/
def Rsig (s : Sig) : Prop := Sum.inr () ∈ s true

theorem perspLaw_iff_sets (c : Classif ℕ Bool ICl) : perspLaw c ↔ ∀ b, sigC c b ∈ perspSet b :=
  ⟨fun h b hb => by subst hb; exact h, fun h => h 0 rfl⟩

theorem interiorLaw_iff_sets (c : Classif ℕ Bool ICl) :
    interiorLaw c ↔ ∀ b, sigC c b ∈ interiorSet b := Iff.rfl

theorem crossLaw_iff_sets (c : Classif ℕ Bool ICl) : crossLaw c ↔ ∀ b, sigC c b ∈ crossSet :=
  Iff.rfl

/-- The three laws, as supplied to `famL`, are the product of the `lawA b`. -/
theorem threeLaws_iff (c : Classif ℕ Bool ICl) :
    c ∈ Adm ∅ (classifOf base) [perspLaw, interiorLaw, crossLaw] ↔ ∀ b, sigC c b ∈ lawA b := by
  rw [mem_adm_none]
  constructor
  · intro h b
    exact ⟨⟨(perspLaw_iff_sets c).1 (h perspLaw (by simp)) b, (h interiorLaw (by simp)) b⟩,
      (h crossLaw (by simp)) b⟩
  · intro h L hL
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact (perspLaw_iff_sets c).2 fun b => (h b).1.1
    · exact fun n hn => (h n).1.2 hn
    · exact fun x => (h x).2

/-- The signature of a portion of a situation with supply bit `b` and assembly class `a`. -/
def sigOf (v : Bool × AClass) : Sig :=
  fun p => {k | (p = true ∧ k = Sum.inr () ∧ v.1 = true) ∨ (p = false ∧ k = Sum.inl v.2)}

/-- **The hand-built instance set is derived from the laws**: `ElementField.Integrated.A True x` is
the preimage of `lawA x` under the situation-shaped signatures, and the record is `Rsig`. -/
theorem A_iff_lawA (x : ℕ) (v : Bool × AClass) :
    v ∈ ElementField.Integrated.A True x ↔ sigOf v ∈ lawA x := by
  obtain ⟨b, a⟩ := v
  simp only [ElementField.Integrated.A, lawA, perspSet, interiorSet, crossSet, sigOf,
    Set.mem_inter_iff, Set.mem_setOf_eq]
  cases a <;> cases b <;> simp [Cross] <;> tauto

theorem R_iff_Rsig (v : Bool × AClass) : ElementField.Integrated.R v ↔ Rsig (sigOf v) := by
  obtain ⟨b, a⟩ := v
  simp [ElementField.Integrated.R, Rsig, sigOf]

/-- The formula's set for the three laws. -/
theorem lawReach_eq : {x | x ≠ 3 ∧ ∃ s ∈ lawA x, Rsig s} = {1} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h3, s, ⟨⟨hp, hi⟩, hc⟩, hr⟩
    by_cases hn : Named x
    · rcases hn with h | h | h
      · exact absurd hr (hp h)
      · exact h
      · exact absurd h h3
    · exact absurd hr (hc.1 (hi hn))
  · rintro rfl
    refine ⟨by decide, sigOf (true, .body), (A_iff_lawA 1 _).1 ?_, by simp [Rsig, sigOf]⟩
    exact ⟨trivial, fun h => absurd (Or.inr (Or.inl rfl)) h, fun _ h => absurd h (by decide)⟩

/-- **J2**: the landing field of the released law family is the field formula with the laws' own
per-bearer sets. -/
theorem famL_field_formula :
    Field (famL [perspLaw, interiorLaw, crossLaw]) Sit.land =
      {x | x ≠ 3 ∧ ∃ s ∈ lawA x, Rsig s} := by
  rw [famL_all, Organization.Integrated.land_field_eq, lawReach_eq]

/-- …and equals, through J1, the field of the law family over **all** classifications (not only
those a situation carries): the situation shape is idle. -/
theorem famL_field_eq_lawFamily :
    Field (famL [perspLaw, interiorLaw, crossLaw]) Sit.land =
      Field (lawFamily (fun c => c ∈ Adm ∅ (classifOf base) [perspLaw, interiorLaw, crossLaw])
        (· ≠ 3) Rsig) Prod.fst := by
  have hb : base ∈ famL [perspLaw, interiorLaw, crossLaw] := famL_all ▸ base_mem
  rw [famL_field_formula, field_lawFamily _ lawA threeLaws_iff _ _ ⟨classifOf base, hb.2.2.2⟩]

/-! ## J3: cross-bearer laws on the released family `famL`

(i) "At most one portion in `S`" is **idle** for the landing: the field stays `{1}`.
(ii) "If `p₂ ∈ S` then `p₁ ∈ S`" is not separable and, with `perspLaw` (`p₁ ∉ S`), **empties**
the landing family, whereas the separable laws' formula gives `{1}`.  Together with `perspLaw` it is
absorbed into the separable fact `p₂ ∉ S` (`persp_imp_absorbed`). -/

/-- At most one portion is in `S`. -/
def amoS : Law ℕ Bool ICl := AtMostOneLaw true (Sum.inr ())

/-- Cross-bearer implication: if `p₂` is in `S` then `p₁` is in `S`. -/
def impLaw : Law ℕ Bool ICl := fun c => c true 1 (Sum.inr ()) → c true 0 (Sum.inr ())

/-- Named portions of body class, all other portions liner (no exterior class at `q`). -/
def clsN (x : ℕ) : AClass := if Named x then .body else .liner

/-- Only `p₂` in `S`. -/
def sOnly : Sit := mk 1 1 true (sOf [1]) clsN

theorem sOnly_mem : sOnly ∈ famL [amoS, perspLaw, interiorLaw, crossLaw] := by
  refine ⟨by decide, ⟨rfl, rfl⟩, rfl, mem_adm_none.2 ?_⟩
  intro L hL
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · intro b b' hb hb'
    simp [classifOf, sOnly, mk, sOf] at hb hb'
    rw [hb, hb']
  · exact (perspLaw_iff _).2 rfl
  · exact (interiorLaw_iff _).2 fun n hn => by simp [sOnly, mk, clsN, hn]
  · refine (crossLaw_iff _).2 fun x => ?_
    by_cases hx : Named x
    · simp [sOnly, mk, clsN, hx, Cross]
    · have h1 : x ≠ 1 := fun h => hx (Or.inr (Or.inl h))
      simp [sOnly, mk, clsN, hx, Cross, sOf, h1]

/-- **J3 (i): at most one portion in `S` is idle for the landing.** -/
theorem amo_idle : Field (famL [amoS, perspLaw, interiorLaw, crossLaw]) Sit.land = {1} := by
  apply Set.Subset.antisymm
  · have h := Set.image_mono (f := Sit.land) (famL_cons_sub amoS [perspLaw, interiorLaw, crossLaw])
    rw [famL_all] at h
    have e := Organization.Integrated.land_field_eq
    unfold Cascade.Answer.Field at e
    rw [e] at h
    exact h
  · rintro x rfl; exact ⟨sOnly, sOnly_mem, rfl⟩

/-- **J3 (ii): the cross-bearer implication is not separable.** -/
theorem impLaw_not_separable : ¬ Separable (β := ℕ) impLaw := by
  classical
  intro hS
  let c₁ : Classif ℕ Bool ICl := fun p b k => p = true ∧ (b = 0 ∨ b = 1) ∧ k = Sum.inr ()
  let c₂ : Classif ℕ Bool ICl := fun _ _ _ => False
  let c : Classif ℕ Bool ICl := fun p b k => p = true ∧ b = 1 ∧ k = Sum.inr ()
  have h₁ : impLaw c₁ := fun _ => ⟨rfl, Or.inl rfl, rfl⟩
  have h₂ : impLaw c₂ := fun h => h
  have h := (separable_iff_mixing _).1 hS c fun b => by
    by_cases hb : b = 1
    · subst hb; exact ⟨c₁, h₁, by funext p; ext k; simp [sigC, sig, c₁, c]⟩
    · exact ⟨c₂, h₂, by funext p; ext k; simp [sigC, sig, c₂, c, hb]⟩
  have := h ⟨rfl, rfl, rfl⟩
  simp [c] at this

/-- **J3 (ii): adding the implication empties the landing family** (the separable laws' formula,
`famL_field_formula`, gives `{1}`). -/
theorem imp_empties : Field (famL [impLaw, perspLaw, interiorLaw, crossLaw]) Sit.land = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨s, hs, -⟩
  have hΓ : s ∈ Γ := famL_all ▸ famL_cons_sub _ _ hs
  have hl := landing_eq hΓ
  obtain ⟨-, ⟨-, hc⟩, ho, h4⟩ := hs
  have hS : s.inS s.land = true := hc ▸ ho
  rw [hl] at hS
  have himp : impLaw (classifOf s) := mem_adm_none.1 h4 impLaw (by simp)
  have h0 : s.inS 0 = true := himp hS
  have hp : s.inS 0 = false := hΓ.2.2.2.1
  rw [hp] at h0; exact absurd h0 (by decide)

/-- With `perspLaw`, the implication is the separable fact "`p₂ ∉ S`". -/
theorem persp_imp_absorbed (c : Classif ℕ Bool ICl) (hp : perspLaw c) :
    impLaw c ↔ ¬ c true 1 (Sum.inr ()) :=
  ⟨fun h h1 => hp (h h1), fun h h1 => absurd h1 h⟩

/-! ### A coupling law that binds: at most one in `S` together with `q` exterior -/

/-- `q = 3` is of exterior class (a separable fact; it holds in `Organization.Integrated.base`). -/
def extLaw : Law ℕ Bool ICl := fun c => c false 3 (Sum.inl AClass.ext)
def extSet (b : ℕ) : Set Sig := {s | b = 3 → Sum.inl AClass.ext ∈ s false}

theorem extLaw_iff_sets (c : Classif ℕ Bool ICl) : extLaw c ↔ ∀ b, sigC c b ∈ extSet b :=
  ⟨fun h b hb => by subst hb; exact h, fun h => h 3 rfl⟩

/-- The separable laws: the three, and `extLaw`. -/
def sepL (c : Classif ℕ Bool ICl) : Prop :=
  c ∈ Adm ∅ (classifOf base) [perspLaw, interiorLaw, crossLaw] ∧ extLaw c

def sepA (b : ℕ) : Set Sig := lawA b ∩ extSet b

theorem sepL_iff (c : Classif ℕ Bool ICl) : sepL c ↔ ∀ b, sigC c b ∈ sepA b := by
  rw [sepL, threeLaws_iff, extLaw_iff_sets]
  exact ⟨fun h b => ⟨h.1 b, h.2 b⟩, fun h => ⟨fun b => (h b).1, fun b => (h b).2⟩⟩

theorem sepA_nonempty (b : ℕ) : (sepA b).Nonempty := by
  by_cases h : b = 3
  · subst h
    refine ⟨sigOf (true, .ext), (A_iff_lawA 3 _).1 ⟨rfl, fun h => absurd (Or.inr (Or.inr rfl)) h,
      fun _ h => absurd h (by decide)⟩, fun _ => ?_⟩
    simp [sigOf]
  · refine ⟨sigOf (false, .liner), (A_iff_lawA b _).1 ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩,
      fun h' => absurd h' h⟩

/-- The coupled law: the separable laws with `q` exterior, and "at most one portion is in `S`". -/
def coupled (c : Classif ℕ Bool ICl) : Prop := sepL c ∧ AtMostOneLaw true (Sum.inr ()) c

/-- With the separable fact "`q` is exterior" (true of `Organization.Integrated.base`) the
separable laws give `{1}` by the formula; adding "at most one portion in `S`" then empties the
landing family (over all classifications), since `q` is forced into `S`. -/
theorem amo_with_ext_empties :
    {x | x ≠ 3 ∧ ∃ s ∈ sepA x, Rsig s} = {1} ∧
      Field (lawFamily sepL (· ≠ 3) Rsig) Prod.fst = {1} ∧
      Field (lawFamily coupled (· ≠ 3) Rsig) Prod.fst = ∅ := by
  have hreach : {x | x ≠ 3 ∧ ∃ s ∈ sepA x, Rsig s} = {1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨h3, s, hs, hr⟩
      rw [← lawReach_eq]; exact ⟨h3, s, hs.1, hr⟩
    · rintro x rfl
      refine ⟨by decide, sigOf (true, .body), ⟨(A_iff_lawA 1 _).1 ?_, fun h => absurd h (by decide)⟩,
        by simp [Rsig, sigOf]⟩
      exact ⟨trivial, fun h => absurd (Or.inr (Or.inl rfl)) h, fun _ h => absurd h (by decide)⟩
  refine ⟨hreach, ?_, ?_⟩
  · rw [field_lawFamily sepL sepA sepL_iff _ _
      ((exists_iff_nonempty sepL sepA sepL_iff).2 sepA_nonempty), hreach]
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨l, c⟩, ⟨hl, hr, ⟨hsep, hamo⟩⟩, rfl⟩
    have hb := (sepL_iff c).1 hsep 3
    have h3 : c true 3 (Sum.inr ()) := hb.1.2.2 (hb.2 rfl)
    exact hl (hamo l 3 hr h3)

/-- **J3, a nonempty abstract instance**: three bearers, one perspective, one class; the separable
law "bearer `2` is in the class"; record "the answer is in the class".  The formula gives every
bearer; with "at most one bearer in the class" the field is `{2}`. -/
theorem coupled_abstract :
    Field (lawFamily (fun c : Classif (Fin 3) Unit Unit => c () 2 ()) (fun _ => True)
        (fun s => () ∈ s ())) Prod.fst = Set.univ ∧
      Field (lawFamily (fun c : Classif (Fin 3) Unit Unit => c () 2 () ∧ AtMostOneLaw () () c)
        (fun _ => True) (fun s => () ∈ s ())) Prod.fst = {2} := by
  have hA : ∀ c : Classif (Fin 3) Unit Unit,
      c () 2 () ↔ ∀ b, sigC c b ∈ ({s | b = 2 → () ∈ s ()} : Set (Unit → Set Unit)) :=
    fun c => ⟨fun h b hb => by subst hb; exact h, fun h => h 2 rfl⟩
  refine ⟨?_, ?_⟩
  · rw [field_lawFamily _ _ hA _ _ ⟨fun _ _ _ => True, trivial⟩]
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, true_and]
    exact ⟨fun _ => Set.univ, fun _ => trivial, trivial⟩
  · ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨l, c⟩, ⟨-, hr, h2, hamo⟩, rfl⟩
      exact hamo l 2 hr h2
    · rintro rfl
      refine ⟨(2, fun _ b _ => b = 2), ⟨trivial, rfl, rfl, ?_⟩, rfl⟩
      rintro b b' rfl rfl; rfl

end J2

end Organization.ElementField.Join
