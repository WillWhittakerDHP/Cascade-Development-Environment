import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded
import BookIII.Source.Coordinates

/-!
# Gen2Standing — Gen2 *Elements* Book II (standing law, THM II.3–II.6) and Book VII items, as checked statements

Draft for parent rows `E-G2-II-b` and `E-G2-VII-e`.  No `sorry`, no new axiom.
Source: `history/collection_v2/earlier_generations/gen2/GEN2_ELEMENTS_SEALED_BOOKS_I-VII.md`
(Book II lines 289-636, Book VII lines 1491-1881, fixture pack 1885-2017).

Dispositions (per item; "native" = proved here, "cx" = counterexample to the text as written):

* `POST II.3` standing law — `Law`; total and unique on a well-founded naming relation: `live_law`,
  `live_unique`, `appendOnly_wf` (native).  Without `POST II.2`: `even_cycle_two_solutions`,
  `odd_cycle_no_solution`, `three_cycle_no_solution` (native; the text's own remark).
  Fixtures `S1`–`S3`: `S1_live`, `S2_live`, `S3_live`, `S2_S3_same_shape` (native).
  Against a recorder with admission time: `retract_absorbing` (native), `objection_not_monotone` (cx to
  "standing is monotone in record time"), `third_channel` (the text's SCH II.4, native).
* `THM II.3` — the homomorphism `S(R ∪ T) = S(R) ∩ S(T)` holds for the standing-free reading (`S0_union`,
  `S0_congr`) and for edge-free records (`S_eq_S0_of_no_edges`); with `DEF II.5` (live entries only) and one
  retraction it FAILS: `S_union_fails`, `S_not_congruence` (cx).  Cartesian-lift failure: `no_cartesian_lift`.
* `THM II.3a` — `GS_of_CG`, `grades_of_CG` (the inclusions), `joint_kernel_strict` (the strict one), under a
  stated reading of the undefined `E(R)`.
* `THM II.4` — `factorization_patch`, `factorization` (native, exact, under `ADM II.0` and the full product);
  withdrawn bare product: `bare_product_manufactures`; underdeclaration: `underdeclared_conflict_invisible`.
* `THM II.4a` — `unconditional_safety` (native).  `COR II.4a` — `family_finer_than_global`.
* `THM II.5` — `conflict_component_global` (native); over record components: `record_components_conflictless`.
* `THM II.6` — as a statement about survivor sets the formal content is `univ_dependsOnly_empty`,
  `zero_content_inert`, `bridge_keeps_fine_product` (native): a zero-content entry with ANY declared block
  excludes no joint state.  The text's proof step "any `K(e) ≠ ∅` asserts a correlation" is not a property of
  `S`; and "zero force ⇒ no effect" is false through standing (`third_channel`).
* Book VII: `HoldsOn`, `Comparable`, `comparable_relative_to_banding` (cx to version-free comparability),
  `state_change_of_reading_change` / `cover_reading_change_no_state_change`; version triple:
  `versionTriple_reuse`; law entry: `law_entry_resolves_archive`; epistemic age: `age_not_total`,
  `calendar_age_reverses`; rungs: `some_outcome_live`, `partition_middle_rung_empty`, `narrows_mono`,
  `rung_mono` (THM VI.7′), `rise_needs_outcome_change` (THM VII.5, repaired), `retraction_raises_rung` (cx to
  COR VII.5b as written), `conservative_inert` / `nonconservative_not_inert` (THM VII.5a, PROP VII.8);
  staleness: `staleCheck`, `staleCheck_sound`, `staleCheck_unsound_without_closure`,
  `staleCheck_unsound_without_monotone_record`, `fresh_of_bounded_drift`, `drift_unbounded_cx`;
  severity (rung 2b): `severity_not_from_order`, `certainWorse_singleton`, `overlap_not_certain`.
-/

set_option autoImplicit false

namespace Cascade.Port.Gen2

/-! ## 1. POST II.3 — the standing law -/

section Standing

variable {E : Type}

/-- **POST II.3.**  `ret e' e`: `e'` retracts `e`; `obj e' e`: `e'` objects to `e`.
`superseded(e) ⟺ (∃e′. retract(e′,e)) ∨ (∃e′. object(e′,e) ∧ live(e′))`, `live = ¬ superseded`. -/
def Law (ret obj : E → E → Prop) (live : E → Prop) : Prop :=
  ∀ e, live e ↔ ¬ ((∃ e', ret e' e) ∨ (∃ e', obj e' e ∧ live e'))

/-- **Uniqueness** (the `THM` under POST II.3): on a well-founded objection relation the law has at most one
solution.  Retraction edges need no well-foundedness (they are absorbing). -/
theorem live_unique {ret obj : E → E → Prop} (hwf : WellFounded fun e' e => obj e' e)
    {l₁ l₂ : E → Prop} (h₁ : Law ret obj l₁) (h₂ : Law ret obj l₂) : ∀ e, l₁ e ↔ l₂ e := by
  intro e
  induction e using hwf.induction with
  | _ e ih =>
    rw [h₁ e, h₂ e]
    have : (∃ e', obj e' e ∧ l₁ e') ↔ (∃ e', obj e' e ∧ l₂ e') :=
      exists_congr fun e' => and_congr_right fun h => ih e' h
    rw [this]

/-- The solution, by well-founded recursion. -/
noncomputable def live (ret obj : E → E → Prop) (hwf : WellFounded fun e' e => obj e' e) : E → Prop :=
  hwf.fix fun e rec => ¬ ((∃ e', ret e' e) ∨ (∃ e', ∃ h : obj e' e, rec e' h))

/-- **Totality**: the recursive solution satisfies the law. -/
theorem live_law (ret obj : E → E → Prop) (hwf : WellFounded fun e' e => obj e' e) :
    Law ret obj (live ret obj hwf) := by
  intro e
  have h := WellFounded.fix_eq hwf (C := fun _ => Prop)
    (fun e rec => ¬ ((∃ e', ret e' e) ∨ (∃ e', ∃ h : obj e' e, rec e' h))) e
  show live ret obj hwf e ↔ _
  unfold live
  rw [h]
  simp only [exists_prop]

/-- **POST II.2 gives the well-foundedness**: if every objection names an entry at a strictly earlier position
of a finite record (positions bounded by `N`), the objection relation is well-founded. -/
theorem appendOnly_wf {obj : E → E → Prop} (pos : E → ℕ) (N : ℕ) (hN : ∀ e, pos e ≤ N)
    (h : ∀ e' e, obj e' e → pos e < pos e') : WellFounded fun e' e => obj e' e :=
  Subrelation.wf (r := InvImage (· < ·) fun e => N - pos e)
    (fun {a b} hab => by
      have h1 := h a b hab
      have h2 := hN a
      show N - pos a < N - pos b
      omega)
    (InvImage.wf _ wellFounded_lt)

/-- Without POST II.2, an even objection cycle has two solutions. -/
theorem even_cycle_two_solutions :
    Law (fun _ _ : Bool => False) (fun a b => a ≠ b) (fun e => e = true) ∧
      Law (fun _ _ : Bool => False) (fun a b => a ≠ b) (fun e => e = false) := by
  constructor <;> intro e <;> cases e <;> simp

/-- Without POST II.2, a self-objection (an odd cycle of length one) has no solution. -/
theorem odd_cycle_no_solution : ¬ ∃ l : Unit → Prop, Law (fun _ _ => False) (fun _ _ => True) l := by
  rintro ⟨l, h⟩
  have h0 := h ()
  simp only [exists_false, false_or, true_and] at h0
  by_cases hl : l ()
  · exact (h0.1 hl) ⟨(), hl⟩
  · exact hl (h0.2 fun ⟨u, hu⟩ => by cases u; exact hl hu)

/-- Without POST II.2, an objection cycle of length three has no solution. -/
theorem three_cycle_no_solution :
    ¬ ∃ l : Fin 3 → Prop, Law (fun _ _ => False) (fun a b : Fin 3 => a = b + 1) l := by
  rintro ⟨l, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [exists_false, false_or, exists_eq_left] at h0 h1 h2
  have e1 : (0 : Fin 3) + 1 = 1 := by decide
  have e2 : (1 : Fin 3) + 1 = 2 := by decide
  have e3 : (2 : Fin 3) + 1 = 0 := by decide
  rw [e1] at h0
  rw [e2] at h1
  rw [e3] at h2
  tauto

end Standing

/-! ### The fixture histories S1–S3, on Boolean data (decidable) -/

/-- The law on `Fin n` with Boolean edges and a Boolean standing. -/
def LawB {n : ℕ} (ret obj : Fin n → Fin n → Bool) (l : Fin n → Bool) : Prop :=
  ∀ e, l e = (!(decide (∃ e', ret e' e = true)) && !(decide (∃ e', obj e' e = true ∧ l e' = true)))

instance {n : ℕ} (ret obj : Fin n → Fin n → Bool) (l : Fin n → Bool) : Decidable (LawB ret obj l) := by
  unfold LawB; infer_instance

/-- No edges. -/
def none3 : Fin 3 → Fin 3 → Bool := fun _ _ => false
/-- Entry 1 names entry 0, entry 2 names entry 1: the common digraph of `S2` and `S3`. -/
def chain3 : Fin 3 → Fin 3 → Bool := fun a b => decide (a.val = b.val + 1)
/-- Entry 1 names entry 0 only (entry 2 is an unrelated assertion): `S1`. -/
def one3 : Fin 3 → Fin 3 → Bool := fun a b => decide (a.val = 1 ∧ b.val = 0)

/-- **S1**: `e₂` retracts `e₁`; `e₁` is dead, the others live. -/
theorem S1_live : ∀ l : Fin 3 → Bool, LawB one3 none3 l ↔ l = ![false, true, true] := by decide

/-- **S2**: `e₂` retracts `e₁`, `e₃` retracts `e₂`: `live = {e₃}`; `e₁` stays dead (retraction is absorbing). -/
theorem S2_live : ∀ l : Fin 3 → Bool, LawB chain3 none3 l ↔ l = ![false, false, true] := by decide

/-- **S3**: `e₂` objects to `e₁`, `e₃` objects to `e₂`: `live = {e₁, e₃}`; `e₁` is revived. -/
theorem S3_live : ∀ l : Fin 3 → Bool, LawB none3 chain3 l ↔ l = ![true, false, true] := by decide

/-- **The lower bound for two primitives**: `S2` and `S3` are the same digraph with different required live
sets, so no function of the unlabelled digraph gives both. -/
theorem S2_S3_same_shape {α : Type} (F : (Fin 3 → Fin 3 → Bool) → α) (want2 want3 : α) (hne : want2 ≠ want3) :
    ¬ (F chain3 = want2 ∧ F chain3 = want3) := fun h => hne (h.1.symm.trans h.2)

/-! ### Standing against record (admission) time

Entry `i` of a finite record is admitted at record time `i`.  The record as of `τ` has the edges whose naming
entry is admitted by `τ`.  This is the reading of the standing law that a recorder with an admission
coordinate has to use: the law is evaluated on the prefix. -/

/-- Edges as of record time `τ`. -/
def asOf {n : ℕ} (edge : Fin n → Fin n → Bool) (τ : Fin n) : Fin n → Fin n → Bool :=
  fun a b => edge a b && decide (a ≤ τ)

/-- **Retraction is absorbing in record time**: once a retraction of `e` is admitted, `e` is superseded under
every later prefix, whatever else is admitted. -/
theorem retract_absorbing {n : ℕ} (ret obj : Fin n → Fin n → Bool) {e e' τ τ' : Fin n}
    (hr : ret e' e = true) (hτ : e' ≤ τ) (hττ : τ ≤ τ') (l : Fin n → Bool)
    (hl : LawB (asOf ret τ') (asOf obj τ') l) : l e = false := by
  have h := hl e
  have hex : ∃ a, asOf ret τ' a e = true := ⟨e', by simp [asOf, hr, le_trans hτ hττ]⟩
  rw [h]
  simp [hex]

/-- **Objection is not monotone in record time** (`S3` read along its prefixes): `e₁` stands at record time
`0`, does not stand at `1`, and stands again at `2`.  "Admitted and not yet withdrawn" is not a description of
Gen2 standing. -/
theorem objection_not_monotone :
    (∀ l : Fin 3 → Bool, LawB none3 (asOf chain3 0) l → l 0 = true) ∧
      (∀ l : Fin 3 → Bool, LawB none3 (asOf chain3 1) l → l 0 = false) ∧
      (∀ l : Fin 3 → Bool, LawB none3 (asOf chain3 2) l → l 0 = true) := by decide

/-- Contents for the third-channel history, on a one-bit world: `e₀` says `true`, `e₁` says `false`, `e₂` and
`e₃` exclude nothing. -/
def content4 : Fin 4 → Bool → Bool
  | 0 => fun w => w
  | 1 => fun w => !w
  | _ => fun _ => true

/-- `e₂` objects to `e₀`; `e₃` objects to `e₂`. -/
def obj4 : Fin 4 → Fin 4 → Bool := fun a b => decide ((a.val = 2 ∧ b.val = 0) ∨ (a.val = 3 ∧ b.val = 2))
def none4 : Fin 4 → Fin 4 → Bool := fun _ _ => false

/-- The survivor set as of record time `τ` (DEF II.5 on the prefix): the worlds every admitted live entry
allows. -/
def survAt (c : Fin 4 → Bool → Bool) (τ : Fin 4) (l : Fin 4 → Bool) (w : Bool) : Prop :=
  ∀ e, e ≤ τ → l e = true → c e w = true

instance (c : Fin 4 → Bool → Bool) (τ : Fin 4) (l : Fin 4 → Bool) (w : Bool) : Decidable (survAt c τ l w) := by
  unfold survAt; infer_instance

/-- **SCH II.4, "supersession is a third channel".**  As of record time `2` the survivor set is `{false}`;
admitting `e₃`, whose content excludes nothing and which declares no block, makes it empty: it revives `e₀`.
"Zero assertive force ⇒ no effect" is false. -/
theorem third_channel :
    (∀ l : Fin 4 → Bool, LawB none4 (asOf obj4 2) l → ∀ w, survAt content4 2 l w ↔ w = false) ∧
      (∀ l : Fin 4 → Bool, LawB none4 (asOf obj4 3) l → ∀ w, ¬ survAt content4 3 l w) := by decide

/-! ## 2. THM II.3 — quotient, and where it stops -/

section Quotient

variable {E Ω : Type}

/-- DEF I.2: the standing-free survivor set of a set of entries. -/
def S0 (c : E → Set Ω) (R : Set E) : Set Ω := {w | ∀ e ∈ R, w ∈ c e}

/-- Live entries of a record under retraction edges only (no recursion needed). -/
def liveRet (ret : E → E → Prop) (R : Set E) : Set E := {e | e ∈ R ∧ ¬ ∃ e' ∈ R, ret e' e}

/-- DEF II.5: the survivor set over live entries. -/
def S (c : E → Set Ω) (ret : E → E → Prop) (R : Set E) : Set Ω := S0 c (liveRet ret R)

/-- **THM II.3, the part that is a theorem**: the standing-free reading is a homomorphism
`(Rec, ∪, ∅) → (Set Ω, ∩, univ)`. -/
theorem S0_union (c : E → Set Ω) (R T : Set E) : S0 c (R ∪ T) = S0 c R ∩ S0 c T := by
  ext w
  simp only [S0, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem S0_empty (c : E → Set Ω) : S0 c ∅ = Set.univ := by
  ext w; simp [S0]

/-- Hence `≈_S` is a congruence for the standing-free reading. -/
theorem S0_congr (c : E → Set Ω) {R R' : Set E} (h : S0 c R = S0 c R') (T : Set E) :
    S0 c (R ∪ T) = S0 c (R' ∪ T) := by
  rw [S0_union, S0_union, h]

/-- **Scope of the equivalence with a constraint recorder**: on a record with no standing edge inside it,
Gen2's survivor set is the plain conjunction of the entries. -/
theorem S_eq_S0_of_no_edges (c : E → Set Ω) (ret : E → E → Prop) (R : Set E)
    (h : ∀ e ∈ R, ∀ e' ∈ R, ¬ ret e' e) : S c ret R = S0 c R := by
  have : liveRet ret R = R := by
    ext e
    simp only [liveRet, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.1, fun he => ⟨he, fun ⟨e', he', hr⟩ => h e he e' he' hr⟩⟩
  rw [S, this]

/-- With no standing edges at all, the record reading is antitone: more entries, fewer worlds. -/
theorem S0_antitone (c : E → Set Ω) {R T : Set E} (h : R ⊆ T) : S0 c T ⊆ S0 c R :=
  fun _ hw e he => hw e (h he)

end Quotient

/-- Three entries: `a` (index 0) and `a'` (index 1) both say `true`; `r` (index 2) excludes nothing and
retracts `a`. -/
def c3 : Fin 3 → Bool → Bool
  | 0 => fun w => w
  | 1 => fun w => w
  | _ => fun _ => true

def ret3 : Fin 3 → Fin 3 → Bool := fun x y => decide (x.val = 2 ∧ y.val = 0)

/-- DEF II.5 on Boolean data: `w` survives the record `R`. -/
def SB (R : Fin 3 → Bool) (w : Bool) : Prop :=
  ∀ e, R e = true → (¬ ∃ e', R e' = true ∧ ret3 e' e = true) → c3 e w = true

instance (R : Fin 3 → Bool) (w : Bool) : Decidable (SB R w) := by unfold SB; infer_instance

def recA : Fin 3 → Bool := ![true, false, false]
def recA' : Fin 3 → Bool := ![false, true, false]
def recT : Fin 3 → Bool := ![true, false, true]
def unionB (R T : Fin 3 → Bool) : Fin 3 → Bool := fun e => R e || T e

/-- **THM II.3 as written fails once DEF II.5 and one retraction are in force**: with `R = {a}` and
`T = {a, r}` (well-formed: `r` names an entry of `T`), `S(R ∪ T)` is everything while `S(R) ∩ S(T)` is
`{true}`. -/
theorem S_union_fails : SB (unionB recA recT) false ∧ ¬ (SB recA false ∧ SB recT false) := by decide

/-- **`≈_S` is not a congruence under DEF II.5**: `{a}` and `{a'}` have the same survivor set; their unions
with `T = {a, r}` do not. -/
theorem S_not_congruence :
    (∀ w, SB recA w ↔ SB recA' w) ∧ SB (unionB recA recT) false ∧ ¬ SB (unionB recA' recT) false := by
  decide

/-- **The cartesian-lift failure** (THM II.3, deletion (b)): `Ω = {0,1,2}`, one entry with content `{0}`,
`X = {0,1}`.  Neither sub-record has survivor set `X`. -/
theorem no_cartesian_lift :
    ∀ R' : Bool, ¬ ∀ w : Fin 3, (R' = true → w = 0) ↔ (w = 0 ∨ w = 1) := by decide

/-! ## 3. THM II.3a — the record is not recovered from its world image and its grade image

The extract does not define `E(R) : q ↦ (answer, grade)`.  Reading used here: the graded survivor family
`g ↦ GS R g`, the worlds allowed by the entries of grade at least `g`; every "answer at a grade" is a function
of it. -/

section Graded

variable {E Ω G : Type} [Preorder G]

/-- `CG(R)`: the content–grade pairs present. -/
def CG (c : E → Set Ω) (gr : E → G) (R : Set E) : Set (Set Ω × G) := (fun e => (c e, gr e)) '' R

/-- The graded survivor family. -/
def GS (c : E → Set Ω) (gr : E → G) (R : Set E) (g : G) : Set Ω := {w | ∀ e ∈ R, g ≤ gr e → w ∈ c e}

/-- The grades present. -/
def grades (gr : E → G) (R : Set E) : Set G := gr '' R

theorem GS_eq (c : E → Set Ω) (gr : E → G) (R : Set E) (g : G) :
    GS c gr R g = {w | ∀ p ∈ CG c gr R, g ≤ p.2 → w ∈ p.1} := by
  ext w
  simp only [GS, CG, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp]
  exact ⟨fun h p e he hp hg => by subst hp; exact h e he hg, fun h e he hg => h _ e he rfl hg⟩

/-- `ker(CG) ⊆ ker(E)`. -/
theorem GS_of_CG (c : E → Set Ω) (gr : E → G) {R R' : Set E} (h : CG c gr R = CG c gr R') :
    GS c gr R = GS c gr R' := by
  funext g; rw [GS_eq, GS_eq, h]

omit [Preorder G] in
/-- `ker(CG) ⊆ ker(Γ)`. -/
theorem grades_of_CG (c : E → Set Ω) (gr : E → G) {R R' : Set E} (h : CG c gr R = CG c gr R') :
    grades gr R = grades gr R' := by
  have key : ∀ T : Set E, grades gr T = Prod.snd '' CG c gr T := fun T => by
    ext g; simp [grades, CG]
  rw [key, key, h]

end Graded

/-- **The strict inclusion** `ker(E) ∧ ker(Γ) ⊋ ker(CG)`, on Boolean data.  Entries: `0` says `true` at the
high grade, `1` says `true` at the low grade, `2` excludes nothing at the low grade.  The records `{0,1}` and
`{0,1,2}` have the same graded survivor family and the same grades present; the pair `(everything, low)` is in
one content–grade image and not the other. -/
theorem joint_kernel_strict :
    let c : Fin 3 → Bool → Bool := fun e w => if e.val = 2 then true else w
    let gr : Fin 3 → Bool := fun e => decide (e.val = 0)
    let R : Fin 3 → Bool := ![true, true, false]
    let R' : Fin 3 → Bool := ![true, true, true]
    (∀ g w, (∀ e, R e = true → (g = true → gr e = true) → c e w = true) ↔
        (∀ e, R' e = true → (g = true → gr e = true) → c e w = true)) ∧
      (∀ g, (∃ e, R e = true ∧ gr e = g) ↔ (∃ e, R' e = true ∧ gr e = g)) ∧
      (∃ e, R' e = true ∧ gr e = false ∧ ∀ w, c e w = true) ∧
      ¬ (∃ e, R e = true ∧ gr e = false ∧ ∀ w, c e w = true) := by decide

/-! ## 4. THM II.4, II.4a, II.5, II.6 — factorization over the full product -/

section Factor

variable {U : Type} {D : U → Type} {ι K : Type}

/-- **ADM II.0**: membership in `C` depends only on the units in the declared block `B` (`supp(C) ⊆ B`). -/
def DependsOnly (C : Set ((u : U) → D u)) (B : Set U) : Prop :=
  ∀ x y : (u : U) → D u, (∀ u ∈ B, x u = y u) → (x ∈ C ↔ y ∈ C)

/-- The survivor set of a family of constraints (theory, structure and live entries alike: POST II.0′). -/
def Sat (Γ : ι → Set ((u : U) → D u)) : Set ((u : U) → D u) := {x | ∀ i, x ∈ Γ i}

/-- The states satisfying the constraints assigned to component `k`. -/
def Loc (Γ : ι → Set ((u : U) → D u)) (asg : ι → K) (k : K) : Set ((u : U) → D u) :=
  {x | ∀ i, asg i = k → x ∈ Γ i}

/-- Patch one state per component into one state.  Possible because the carrier is the full product. -/
def patch (comp : U → K) (x : K → (u : U) → D u) : (u : U) → D u := fun u => x (comp u) u

/-- **THM II.4, the `⊇` half**: local solutions patch to a global one.  Hypotheses: honest blocks (ADM II.0)
and every block inside one component of the partition `comp`. -/
theorem factorization_patch (Γ : ι → Set ((u : U) → D u)) (B : ι → Set U) (comp : U → K) (asg : ι → K)
    (hB : ∀ i, DependsOnly (Γ i) (B i)) (hasg : ∀ i, ∀ u ∈ B i, comp u = asg i)
    (x : K → (u : U) → D u) (hx : ∀ k, x k ∈ Loc Γ asg k) : patch comp x ∈ Sat Γ := by
  intro i
  have h1 : x (asg i) ∈ Γ i := hx (asg i) i rfl
  refine (hB i (patch comp x) (x (asg i)) fun u hu => ?_).2 h1
  show x (comp u) u = x (asg i) u
  rw [hasg i u hu]

/-- **THM II.4, exact**: a state survives iff on each component it agrees with a local solution of that
component.  No ambient intersection and no further hypothesis. -/
theorem factorization (Γ : ι → Set ((u : U) → D u)) (B : ι → Set U) (comp : U → K) (asg : ι → K)
    (hB : ∀ i, DependsOnly (Γ i) (B i)) (hasg : ∀ i, ∀ u ∈ B i, comp u = asg i) (x : (u : U) → D u) :
    x ∈ Sat Γ ↔ ∀ k, ∃ y ∈ Loc Γ asg k, ∀ u, comp u = k → y u = x u := by
  constructor
  · intro hx k
    exact ⟨x, fun i _ => hx i, fun _ _ => rfl⟩
  · intro h
    choose y hy hyx using h
    have hp : patch comp y = x := by
      funext u
      exact hyx (comp u) u rfl
    rw [← hp]
    exact factorization_patch Γ B comp asg hB hasg y hy

/-- **THM II.5**: the record is contradictory iff some component is. -/
theorem conflict_component_global (Γ : ι → Set ((u : U) → D u)) (B : ι → Set U) (comp : U → K)
    (asg : ι → K) (hB : ∀ i, DependsOnly (Γ i) (B i)) (hasg : ∀ i, ∀ u ∈ B i, comp u = asg i) :
    (Sat Γ).Nonempty ↔ ∀ k, (Loc Γ asg k).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ k
    exact ⟨x, fun i _ => hx i⟩
  · intro h
    choose y hy using h
    exact ⟨patch comp y, factorization_patch Γ B comp asg hB hasg y hy⟩

/-- **THM II.4a, unconditional safety**: dropping constraints (any selection `keep`, any block assignment,
no discipline) only enlarges the set, so a local reading asserts no more than the truth. -/
theorem unconditional_safety (Γ : ι → Set ((u : U) → D u)) (keep : ι → Prop) :
    Sat Γ ⊆ {x | ∀ i, keep i → x ∈ Γ i} := fun _ hx i _ => hx i

/-- Projection to a region `N`, as the cylinder over the projection; monotone, so safety survives it. -/
def cyl (N : Set U) (A : Set ((u : U) → D u)) : Set ((u : U) → D u) := {y | ∃ x ∈ A, ∀ u ∈ N, y u = x u}

theorem unconditional_safety_proj (Γ : ι → Set ((u : U) → D u)) (keep : ι → Prop) (N : Set U) :
    cyl N (Sat Γ) ⊆ cyl N {x | ∀ i, keep i → x ∈ Γ i} :=
  fun _ ⟨x, hx, hy⟩ => ⟨x, unconditional_safety Γ keep hx, hy⟩

/-- **THM II.6, formal content 1**: the full set depends on no unit; its minimal support is empty. -/
theorem univ_dependsOnly_empty : DependsOnly (Set.univ : Set ((u : U) → D u)) ∅ := fun _ _ _ => Iff.rfl

/-- **THM II.6, formal content 2**: adding an entry whose content is everything changes no survivor set. -/
theorem zero_content_inert (Γ : ι → Set ((u : U) → D u)) :
    Sat (fun o : Option ι => o.elim Set.univ Γ) = Sat Γ := by
  ext x
  simp only [Sat, Set.mem_ofPred_eq]
  constructor
  · intro h i
    exact h (some i)
  · intro h o
    cases o with
    | none => exact Set.mem_univ x
    | some i => exact h i

/-- **THM II.6, formal content 3**: a zero-content "bridge" entry with ANY declared block leaves the survivor
set a product over the components that existed before it.  The entry merges index sets; it excludes no joint
state, so it asserts no correlation.  (So refusing it is a rule about the index, not a consequence of the
assertion discipline for survivor sets.) -/
theorem bridge_keeps_fine_product (Γ : ι → Set ((u : U) → D u)) (B : ι → Set U) (comp : U → K) (asg : ι → K)
    (hB : ∀ i, DependsOnly (Γ i) (B i)) (hasg : ∀ i, ∀ u ∈ B i, comp u = asg i) (x : (u : U) → D u) :
    x ∈ Sat (fun o : Option ι => o.elim Set.univ Γ) ↔
      ∀ k, ∃ y ∈ Loc Γ asg k, ∀ u, comp u = k → y u = x u := by
  rw [zero_content_inert]
  exact factorization Γ B comp asg hB hasg x

end Factor

/-! ### The text's own counterwitnesses, on two one-bit units (`a = false`, `b = true` index the pair) -/

/-- **The withdrawn bare product** (THM II.4, counterwitness): the ambient constraint `a = 1 ⇒ b = 1` carries
no block; the product of the two projections of `Ω` contains `(1,0)`, which `Ω` excludes. -/
theorem bare_product_manufactures :
    let Om : Bool × Bool → Prop := fun s => s.1 = true → s.2 = true
    (∃ s, Om s ∧ s.1 = true) ∧ (∃ s, Om s ∧ s.2 = false) ∧ ¬ Om (true, false) := by decide

/-- **Underdeclaration destroys conflict detection** (ADM II.0): `C₁ = (a = b)` declared `{a}`,
`C₂ = (a ≠ b)` declared `{b}`.  The record is inconsistent and each local reading is full. -/
theorem underdeclared_conflict_invisible :
    let C1 : Bool × Bool → Prop := fun s => s.1 = s.2
    let C2 : Bool × Bool → Prop := fun s => s.1 ≠ s.2
    (¬ ∃ s, C1 s ∧ C2 s) ∧ (∀ v, ∃ s, C1 s ∧ s.1 = v) ∧ (∀ v, ∃ s, C2 s ∧ s.2 = v) := by decide

/-- The hypothesis of `conflict_component_global` that fails there: `a = b` does not depend only on `a`. -/
theorem underdeclared_not_dependsOnly :
    ¬ DependsOnly (U := Bool) (D := fun _ => Bool) {x | x false = x true} {false} := by
  intro h
  have := (h (fun _ => false) (fun u => u) (fun u hu => by
    simp only [Set.mem_singleton_iff] at hu; subst hu; rfl)).1 rfl
  exact Bool.noConfusion this

/-- **THM II.5 over record components is false**: entries `a = 0` and `b = 0` in two singleton components,
ambient constraint `a ≠ b` with no block.  Each component is satisfiable within the ambient set; the record
is not. -/
theorem record_components_conflictless :
    let Om : Bool × Bool → Prop := fun s => s.1 ≠ s.2
    (∃ s, Om s ∧ s.1 = false) ∧ (∃ s, Om s ∧ s.2 = false) ∧ ¬ ∃ s, Om s ∧ s.1 = false ∧ s.2 = false := by
  decide

/-- **COR II.4a**: two records with empty survivor set and different component families — record 1 has the
conflict at `a` and `b` free, record 2 the reverse.  (`La1`, `Lb1`: the local sets of record 1.) -/
theorem family_finer_than_global :
    let La1 : Bool → Prop := fun v => v = false ∧ v = true
    let Lb1 : Bool → Prop := fun _ => True
    let La2 : Bool → Prop := fun _ => True
    let Lb2 : Bool → Prop := fun v => v = false ∧ v = true
    (∀ s : Bool × Bool, (La1 s.1 ∧ Lb1 s.2) ↔ (La2 s.1 ∧ Lb2 s.2)) ∧ (¬ ∃ v, La1 v) ∧ (∃ v, La2 v) := by
  decide

/-! ## 5. Book VII — regime, versions, comparability -/

section Regime

variable {Occ World Reg : Type}

/-- **DEF VII.1**: a regime is a coordinate `ρ` of the world state at an occurrence.  `HoldsOn ρ w I r`: along
the world history `w`, the regime coordinate is constantly `r` on the set of occurrences `I`. -/
def HoldsOn (ρ : World → Reg) (w : Occ → World) (I : Set Occ) (r : Reg) : Prop := ∀ o ∈ I, ρ (w o) = r

/-- A regime known constant on an interval is known at each occurrence in it, and nowhere else: -/
theorem holdsOn_mono (ρ : World → Reg) (w : Occ → World) {I J : Set Occ} (h : J ⊆ I) {r : Reg}
    (hI : HoldsOn ρ w I r) : HoldsOn ρ w J r := fun o ho => hI o (h ho)

/-- **Silence is not stability**: a regime constant on `I` extends, off `I`, to any value at an occurrence
outside it.  (The order-free analogue of `Cascade.Time.forecast_free_beyond_domain`.) -/
theorem holdsOn_silent_outside [DecidableEq Occ] (ρ : World → Reg) (w : Occ → World) (I : Set Occ) (r : Reg)
    (hI : HoldsOn ρ w I r) (o' : Occ) (ho' : o' ∉ I) (x : World) :
    ∃ w' : Occ → World, HoldsOn ρ w' I r ∧ (∀ o ∈ I, w' o = w o) ∧ w' o' = x := by
  refine ⟨fun o => if o = o' then x else w o, fun o ho => ?_, fun o ho => ?_, by simp⟩
  · have : o ≠ o' := fun h => ho' (h ▸ ho)
    simp only [this, ite_false]
    exact hI o ho
  · have : o ≠ o' := fun h => ho' (h ▸ ho)
    simp only [this, ite_false]

end Regime

/-- **DEF VII.2 / THM VII.2, checked reuse**: the recovered `Preservation.Basis` witnesses (verbatim excerpts in
`BookIII.Source.Coordinates`) — exactly three coordinates, a triple is an assignment to them, each bump moves
its own coordinate only, and no single index tracks two of them. -/
theorem versionTriple_reuse :
    Fintype.card Preservation.Basis.Coord = 3 ∧
      Function.Bijective (fun v : Preservation.Basis.VerTriple => v.proj) ∧
      (∀ (c c' : Preservation.Basis.Coord) (v : Preservation.Basis.VerTriple),
        (Preservation.Basis.VerTriple.bump c v).proj c' = if c' = c then v.proj c' + 1 else v.proj c') ∧
      ∀ idx : Preservation.Basis.VerTriple → ℕ,
        ¬ (Preservation.Basis.TracksChange idx (fun v => v.T) ∧
            Preservation.Basis.TracksChange idx fun v => v.D) :=
  ⟨Preservation.Basis.three_coordinates, Preservation.Basis.proj_bijective,
    Preservation.Basis.bump_separate, Preservation.Basis.no_single_version_index⟩

/-- **DEF VII.3 / EX G, a law entry resolves the archive with no new act.**  Worlds are (model is ABC,
defective).  The archive holds one reading, "model is ABC".  Under the old theory the defect question is open
on the archive; under the theory with the recall rule it is settled — the archive (`E`) did not change, the
`T` coordinate did. -/
theorem law_entry_resolves_archive :
    let archive : Bool × Bool → Prop := fun s => s.1 = true
    let T0 : Bool × Bool → Prop := fun _ => True
    let T1 : Bool × Bool → Prop := fun s => s.1 = true → s.2 = true
    ((∃ s, T0 s ∧ archive s ∧ s.2 = true) ∧ (∃ s, T0 s ∧ archive s ∧ s.2 = false)) ∧
      (∀ s, T1 s ∧ archive s → s.2 = true) ∧ (∃ s, T1 s ∧ archive s) := by decide

section Comparable

variable {Reg Band : Type}

/-- **DEF VII.5**: two readings of one act are comparable iff taken at the same value of the regime
coordinates the act depends on.  `band` is that dependence: the validity-band decomposition of the act's
law (STALE-O1, S2). -/
def Comparable (band : Reg → Band) (r r' : Reg) : Prop := band r = band r'

theorem comparable_equivalence (band : Reg → Band) : Equivalence (Comparable band) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

end Comparable

/-- The text's meter, believed valid over `20–120` (banding under the old law). -/
def bandL0 : ℕ → Bool := fun t => decide (20 ≤ t ∧ t ≤ 120)
/-- The corrected manufacturer document: valid over `50–100` (banding under the new law). -/
def bandL1 : ℕ → Bool := fun t => decide (50 ≤ t ∧ t ≤ 100)

/-- **Comparability is relative to the law version.**  The same two readings, at `40` and at `60`, are
comparable under the old banding and not under the corrected one.  So "comparable" is a statement about `ρ`
only after the `T`-coordinate is fixed. -/
theorem comparable_relative_to_banding : Comparable bandL0 40 60 ∧ ¬ Comparable bandL1 40 60 := by
  unfold Comparable
  decide

section ReadingChange

variable {State Reg Band Out : Type}

/-- **What "the reading changed under comparable conditions" licenses, and under which law.**  If the outcome
of the act is a function of the state and the band (a deterministic instrument: partition semantics), two
comparable readings with different outcomes come from different states. -/
theorem state_change_of_reading_change (band : Reg → Band) (out : State → Band → Out) {s s' : State}
    {r r' : Reg} (hc : Comparable band r r') (hne : out s (band r) ≠ out s' (band r')) : s ≠ s' := by
  intro h
  apply hne
  rw [h, hc]

end ReadingChange

/-- **Under cover semantics (DEF VI.8, adopted by the text) the inference fails**: an instrument that may
read either way on a marginal state gives two different outcomes at one state in one regime. -/
theorem cover_reading_change_no_state_change :
    let consistent : Bool → Unit → Prop := fun _ _ => True
    ∃ (o o' : Bool) (s : Unit), o ≠ o' ∧ consistent o s ∧ consistent o' s := by decide

/-! ## 6. DEF VII.4 — epistemic age -/

section Age

variable {Tr : Type}

/-- **DEF VII.4**: an epistemic age is a set of unresolved transitions; ages are compared by inclusion, with
no weights. -/
abbrev Age (Tr : Type) := Set Tr

/-- Inclusion of ages is a partial order (reflexive, transitive, antisymmetric) — inherited from sets. -/
theorem age_partial (a b : Age Tr) (h : a ⊆ b) (h' : b ⊆ a) : a = b := Set.Subset.antisymm h h'

end Age

/-- **Not total**: two readings, each with one unresolved transition the other lacks. -/
theorem age_not_total : ∃ a b : Age Bool, ¬ a ⊆ b ∧ ¬ b ⊆ a :=
  ⟨{true}, {false}, by simp, by simp⟩

/-- **Calendar age is a different order** ("Roof E does not dominate Roof D because 20 > 1").  Reading `D`:
as of one year ago, one unresolved transition.  Reading `E`: as of twenty years ago, none.  `now − as-of`
ranks `E` older; epistemic age ranks `D` strictly older. -/
theorem calendar_age_reverses :
    let now : ℕ := 2026
    let asOfD : ℕ := 2025
    let asOfE : ℕ := 2006
    let ageD : Age Unit := {()}
    let ageE : Age Unit := ∅
    now - asOfD < now - asOfE ∧ ageE ⊂ ageD := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact Set.empty_subset _
  · intro h
    exact h (Set.mem_singleton ())

/-! ## 7. Rungs: DEF VI.8, THM VI.7′, THM VII.4, VII.5, VII.5a, COR VII.5b -/

section Rung

variable {Ω O : Type}

/-- Outcome `o` is live on `S`. -/
def LiveOut (K : O → Set Ω) (S : Set Ω) (o : O) : Prop := (K o ∩ S).Nonempty

/-- Some live outcome narrows `S`. -/
def Narrows (K : O → Set Ω) (S : Set Ω) : Prop := ∃ o, LiveOut K S o ∧ ¬ S ⊆ K o

/-- Some live outcome does not narrow `S`. -/
def Idle (K : O → Set Ω) (S : Set Ω) : Prop := ∃ o, LiveOut K S o ∧ S ⊆ K o

open Classical in
/-- **DEF VI.8**: `0` vacuous, `1` weakly informative, `2` decisive — a function of the two booleans. -/
noncomputable def rung (K : O → Set Ω) (S : Set Ω) : ℕ :=
  if Narrows K S then (if Idle K S then 1 else 2) else 0

/-- **THM VII.4, the content**: on a nonempty survivor set with a covering outcome family some outcome is live,
so one of the two booleans holds and the three rungs exhaust the cases. -/
theorem some_outcome_live (K : O → Set Ω) (S : Set Ω) (hS : S.Nonempty) (hcov : ∀ w, ∃ o, w ∈ K o) :
    Narrows K S ∨ Idle K S := by
  obtain ⟨w, hw⟩ := hS
  obtain ⟨o, ho⟩ := hcov w
  by_cases h : S ⊆ K o
  · exact Or.inr ⟨o, ⟨w, ho, hw⟩, h⟩
  · exact Or.inl ⟨o, ⟨w, ho, hw⟩, h⟩

/-- **LEMMA 0 of DEF VI.8**: under partition semantics (cells that meet are equal) the middle rung is empty. -/
theorem partition_middle_rung_empty (K : O → Set Ω) (S : Set Ω)
    (hpart : ∀ o o', (K o ∩ K o').Nonempty → K o = K o') : ¬ (Narrows K S ∧ Idle K S) := by
  rintro ⟨⟨o, ⟨w, hwo, hwS⟩, hn⟩, ⟨o', _, hsub⟩⟩
  have : K o = K o' := hpart o o' ⟨w, hwo, hsub hwS⟩
  exact hn (this ▸ hsub)

/-- Shrinking the survivor set cannot create a narrowing outcome. -/
theorem narrows_mono (K : O → Set Ω) {S S' : Set Ω} (h : S' ⊆ S) (hn : Narrows K S') : Narrows K S := by
  obtain ⟨o, ⟨w, hwo, hwS⟩, hns⟩ := hn
  refine ⟨o, ⟨w, hwo, h hwS⟩, fun hsub => hns fun x hx => hsub (h hx)⟩

/-- Shrinking a survivor set (to a nonempty one) keeps a non-narrowing live outcome. -/
theorem idle_mono (K : O → Set Ω) {S S' : Set Ω} (h : S' ⊆ S) (hS' : S'.Nonempty) (hi : Idle K S) :
    Idle K S' := by
  obtain ⟨o, _, hsub⟩ := hi
  obtain ⟨w, hw⟩ := hS'
  exact ⟨o, ⟨w, hsub (h hw), hw⟩, fun x hx => hsub (h hx)⟩

/-- **THM VI.7′**: with the outcome family fixed (act, regime, law and signature fixed), the rung does not
rise when the survivor set shrinks to a nonempty subset. -/
theorem rung_mono (K : O → Set Ω) {S S' : Set Ω} (h : S' ⊆ S) (hS' : S'.Nonempty) :
    rung K S' ≤ rung K S := by
  unfold rung
  by_cases hn' : Narrows K S'
  · have hn := narrows_mono K h hn'
    by_cases hi : Idle K S
    · have hi' := idle_mono K h hS' hi
      simp [hn, hn', hi, hi']
    · by_cases hi' : Idle K S' <;> simp [hn, hn', hi, hi']
  · simp [hn']

/-- **THM VII.5, the statement that survives**: if a rung rises while the survivor set has (weakly) shrunk,
the outcome family changed — that is, the act, the regime `ρ`, the law `L` or the signature `Σ` did. -/
theorem rise_needs_outcome_change (K K' : O → Set Ω) {S S' : Set Ω} (h : S' ⊆ S) (hS' : S'.Nonempty)
    (hrise : rung K S < rung K' S') : K' ≠ K := by
  intro hK
  rw [hK] at hrise
  exact absurd (rung_mono K h hS') (not_le.2 hrise)

/-- **THM VII.5a**: transport along a surjection `p` (the law by pullback, the record by preimage) preserves
both booleans, hence the rung.  Surjectivity is what "conservative" has to mean. -/
theorem conservative_inert {Ω' : Type} (p : Ω' → Ω) (hp : Function.Surjective p) (K : O → Set Ω)
    (S : Set Ω) :
    (Narrows (fun o => p ⁻¹' K o) (p ⁻¹' S) ↔ Narrows K S) ∧
      (Idle (fun o => p ⁻¹' K o) (p ⁻¹' S) ↔ Idle K S) := by
  have hlive : ∀ o, LiveOut (fun o => p ⁻¹' K o) (p ⁻¹' S) o ↔ LiveOut K S o := fun o => by
    constructor
    · rintro ⟨w, hwo, hwS⟩
      exact ⟨p w, hwo, hwS⟩
    · rintro ⟨w, hwo, hwS⟩
      obtain ⟨w', rfl⟩ := hp w
      exact ⟨w', hwo, hwS⟩
  have hsub : ∀ o, p ⁻¹' S ⊆ p ⁻¹' K o ↔ S ⊆ K o := fun o => by
    constructor
    · intro h w hw
      obtain ⟨w', rfl⟩ := hp w
      exact h hw
    · intro h w hw
      exact h hw
  constructor
  · exact exists_congr fun o => by rw [hlive o, hsub o]
  · exact exists_congr fun o => by rw [hlive o, hsub o]

theorem conservative_rung {Ω' : Type} (p : Ω' → Ω) (hp : Function.Surjective p) (K : O → Set Ω)
    (S : Set Ω) : rung (fun o => p ⁻¹' K o) (p ⁻¹' S) = rung K S := by
  have h := conservative_inert p hp K S
  unfold rung
  by_cases hn : Narrows K S
  · have hn' := h.1.2 hn
    by_cases hi : Idle K S
    · have hi' := h.2.2 hi
      simp [hn, hn', hi, hi']
    · have hi' : ¬ Idle (fun o => p ⁻¹' K o) (p ⁻¹' S) := fun x => hi (h.2.1 x)
      simp [hn, hn', hi, hi']
  · have hn' : ¬ Narrows (fun o => p ⁻¹' K o) (p ⁻¹' S) := fun x => hn (h.1.1 x)
    simp [hn, hn']

end Rung

/-- A test separating `{A}` from `{B, C}` (worlds `0`, `1`, `2`), on Boolean data. -/
def Ktest : Bool → Fin 3 → Bool := fun o w => if o then decide (w.val = 0) else decide (w.val ≠ 0)

def narrowsB (K : Bool → Fin 3 → Bool) (S : Fin 3 → Bool) : Prop :=
  ∃ o, (∃ w, K o w = true ∧ S w = true) ∧ ∃ w, S w = true ∧ K o w = false

instance (K : Bool → Fin 3 → Bool) (S : Fin 3 → Bool) : Decidable (narrowsB K S) := by
  unfold narrowsB; infer_instance

/-- **COR VII.5b as written fails under POST II.3.**  The record "not A" makes the test vacuous on `{B, C}`.
Appending a retraction of "not A" is record growth; the survivor set returns to `{A, B, C}` and the test is
decisive again.  "Record growth never creates staleness" needs the record to be monotone (STALE-O1, S1), i.e.
no standing act among the appended entries. -/
theorem retraction_raises_rung :
    ¬ narrowsB Ktest ![false, true, true] ∧ narrowsB Ktest ![true, true, true] := by decide

/-- **THM VII.5a without surjectivity / PROP VII.8**: a non-conservative extension.  The richer vocabulary
has no model over world `2`; the same record `{1, 2}`, transported, excludes more, and a test idle before
(both `1` and `2` in one cell) stays idle while a test separating `1` from `2`, live on both before, loses a
live outcome. -/
theorem nonconservative_not_inert :
    let p : Fin 2 → Fin 3 := fun i => if i.val = 0 then 0 else 1
    let S : Fin 3 → Bool := ![false, true, true]
    let K : Bool → Fin 3 → Bool := fun o w => if o then decide (w.val = 1) else decide (w.val ≠ 1)
    (∃ o, (∃ w, K o w = true ∧ S w = true) ∧ ∃ w, S w = true ∧ K o w = false) ∧
      ¬ ∃ o, (∃ w', K o (p w') = true ∧ S (p w') = true) ∧ ∃ w', S (p w') = true ∧ K o (p w') = false := by
  decide

/-! ## 8. CONSTR VII.1 — the staleness check -/

section Stale

variable {Band Ver Surv : Type} [DecidableEq Band] [DecidableEq Ver]

/-- What is stored with an archived reading at capture: the regime band, the version stamp of the law and
signature, and the rung. -/
structure Stamp (Band Ver : Type) where
  band : Band
  ver : Ver
  rung : ℕ

/-- **CONSTR VII.1 as a decidable procedure**: compare the stamp with the currently RECORDED band and version.
`true` = "no recorded change". -/
def staleCheck (s : Stamp Band Ver) (bandRecorded : Band) (verNow : Ver) : Bool :=
  decide (s.band = bandRecorded ∧ s.ver = verNow)

/-- **Soundness, with the two premises it needs.**
`hclosure` (the owed `P_evt`, OPEN VII.1): the recorded band is the true one — every regime event is in the
record.  `hmono` (STALE-O1, S1): the survivor order has not been reversed since capture, expressed through the
rung function being monotone along `le`.  Then a passing check means the rung has not risen. -/
theorem staleCheck_sound (rungOf : Band → Ver → Surv → ℕ) (le : Surv → Surv → Prop)
    (hmonoRung : ∀ b v S S', le S' S → rungOf b v S' ≤ rungOf b v S)
    (s : Stamp Band Ver) (S₀ S₁ : Surv) (bandRecorded bandTrue : Band) (verNow : Ver)
    (hcap : s.rung = rungOf s.band s.ver S₀)
    (hclosure : bandRecorded = bandTrue) (hmono : le S₁ S₀)
    (hpass : staleCheck s bandRecorded verNow = true) : rungOf bandTrue verNow S₁ ≤ s.rung := by
  simp only [staleCheck, decide_eq_true_eq] at hpass
  obtain ⟨hb, hv⟩ := hpass
  rw [hcap, ← hclosure, ← hb, ← hv]
  exact hmonoRung _ _ _ _ hmono

end Stale

/-- **Without closure the check is unsound** (the text's own finding: silence read as stability).  The log is
silent, so the recorded band is the captured one; the true band has moved and the rung is higher. -/
theorem staleCheck_unsound_without_closure :
    let rungOf : Bool → Unit → Unit → ℕ := fun b _ _ => if b then 2 else 0
    let s : Stamp Bool Unit := ⟨false, (), 0⟩
    staleCheck s false () = true ∧ s.rung = rungOf s.band s.ver () ∧ s.rung < rungOf true () () := by
  decide

/-- **Without a monotone record the check is unsound**: band and version unchanged and truly so; the survivor
set grew (a retraction), and the rung is higher. -/
theorem staleCheck_unsound_without_monotone_record :
    let rungOf : Unit → Unit → Bool → ℕ := fun _ _ big => if big then 2 else 0
    let s : Stamp Unit Unit := ⟨(), (), 0⟩
    staleCheck s () () = true ∧ s.rung = rungOf () () false ∧ s.rung < rungOf () () true := by
  decide

/-- **A clock-based check, and the law it needs** (NOT Gen2's check: the text refuses calendar age; this is
the alternative a recorder with times could use).  If the regime coordinate drifts at most `c` per unit time
and the reading was taken with margin `m` inside its band `[lo, hi]`, then while `c * (now − asOf) ≤ m` the
coordinate is still in the band.  The drift bound is a deposited law with a domain (NR′.3). -/
theorem fresh_of_bounded_drift (ρ : ℚ → ℚ) (c m lo hi asOf now : ℚ)
    (hdrift : |ρ now - ρ asOf| ≤ c * (now - asOf))
    (hmargin : lo + m ≤ ρ asOf ∧ ρ asOf ≤ hi - m) (hage : c * (now - asOf) ≤ m) :
    lo ≤ ρ now ∧ ρ now ≤ hi := by
  have h := abs_le.1 hdrift
  constructor <;> linarith [h.1, h.2, hmargin.1, hmargin.2]

/-- **Without the drift law, no age is small enough**: for every positive elapsed time there is a coordinate
history in the band at `asOf` (with full margin) and outside it at `now`. -/
theorem drift_unbounded_cx (asOf now : ℚ) (hlt : asOf < now) :
    ∃ ρ : ℚ → ℚ, ρ asOf = 0 ∧ ¬ (-1 ≤ ρ now ∧ ρ now ≤ 1) := by
  refine ⟨fun t => if t = asOf then 0 else 2, by simp, ?_⟩
  have : now ≠ asOf := ne_of_gt hlt
  simp only [this, ite_false]
  norm_num

/-! ## 9. Rung 2b — severity -/

/-- **`larger` does not give `worse`** (THM VII.6 rung 2a against 2b; NR′.4): on one value type with one
numeric order there are two severity preorders that disagree on the same pair of values (a crack width, where
larger is worse; a clearance, where larger is better).  The sign of the difference is arithmetic; the
severity order is a deposit (DEP VII.1). -/
theorem severity_not_from_order :
    ∃ sev₁ sev₂ : ℕ → ℕ → Prop, (∀ a, sev₁ a a) ∧ (∀ a b c, sev₁ a b → sev₁ b c → sev₁ a c) ∧
      (∀ a, sev₂ a a) ∧ (∀ a b c, sev₂ a b → sev₂ b c → sev₂ a c) ∧
      (1 : ℕ) < 2 ∧ sev₁ 1 2 ∧ ¬ sev₂ 1 2 :=
  ⟨fun a b => a ≤ b, fun a b => b ≤ a, fun a => le_refl a, fun _ _ _ h h' => le_trans h h',
    fun a => le_refl a, fun _ _ _ h h' => le_trans h' h, by decide, by decide, by decide⟩

section Severity

variable {State : Type}

/-- "The later state is worse", when each reading leaves a set of states: every state the later reading
allows is at least as bad as every state the earlier allows. -/
def CertainWorse (sev : State → State → Prop) (A B : Set State) : Prop := ∀ a ∈ A, ∀ b ∈ B, sev a b

/-- For point readings it is the deposited preorder itself. -/
theorem certainWorse_singleton (sev : State → State → Prop) (a b : State) :
    CertainWorse sev {a} {b} ↔ sev a b := by
  simp [CertainWorse]

end Severity

/-- **Overlapping readings do not give "worse"**, even with the severity order deposited: the earlier reading
allows `{1, 3}`, the later `{2, 4}` (both ends larger); the later state is not certainly worse. -/
theorem overlap_not_certain : ¬ CertainWorse (fun a b : ℕ => a ≤ b) {1, 3} {2, 4} := by
  intro h
  have := h 3 (by simp) 2 (by simp)
  omega

end Cascade.Port.Gen2

/-! ## Axiom audit -/
#print axioms Cascade.Port.Gen2.live_unique
#print axioms Cascade.Port.Gen2.live_law
#print axioms Cascade.Port.Gen2.S3_live
#print axioms Cascade.Port.Gen2.third_channel
#print axioms Cascade.Port.Gen2.S_not_congruence
#print axioms Cascade.Port.Gen2.factorization
#print axioms Cascade.Port.Gen2.conflict_component_global
#print axioms Cascade.Port.Gen2.bridge_keeps_fine_product
#print axioms Cascade.Port.Gen2.rung_mono
#print axioms Cascade.Port.Gen2.conservative_rung
#print axioms Cascade.Port.Gen2.staleCheck_sound
#print axioms Cascade.Port.Gen2.fresh_of_bounded_drift
#print axioms Cascade.Port.Gen2.versionTriple_reuse
