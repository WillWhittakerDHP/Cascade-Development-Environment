import Cascade.Language.Horn
import Cascade.Reference.Varying
import CascadeMemory.Language.Polarity.TupleOrientation
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Reference questions over an interval of suppliers with correlated entries

An answer possible at one supplier is possible at another if no structural key that the constraints or the condition of
the answer read changes against its polarity (`PossibleAnsA.of_occ`).  Attributes assembled with a relation,
`a(t) ↔ k(t)`, may be raised along with it: at each constraint that is such an assembly the relation may gain bearers,
if every report on the attribute affirms it and the other formulas read its value `true` only positively and `false`
only negatively (`PossibleAnsA.of_occ_raise`).

`AtomInterval.constrained V Cs` is the family of the suppliers in the interval `V` that satisfy ground clauses
between (key, bearer) entries.  Let `pol` orient the structural keys occurring in the constraints of the input
and in the condition of an answer (`KeyOriented`; other symbols may occur both ways).  That answer is then
possible over a family of suppliers iff it is possible over a given subfamily, whenever every member of the
family lies below some member of the subfamily along `pol` (`possibleAnsOver_iff_of_cofinal`).

* Dual Horn clauses with a common solution: one supplier decides, the meet along the opposite orientation
  (`AtomInterval.possibleAnsOver_iff_of_dualHorn`).
* Implications, none leading from `pol = true` to `pol = false`: the family is nonempty iff the closure of the
  known entries is possible (`AtomInterval.constrained_implications_nonempty_iff`), and then the constructed
  upper supplier decides (`AtomInterval.possibleAnsOver_iff_of_upward`).
* Any clauses, also those without one deciding member such as exclusive alternatives: the maximal members along
  `pol` are such a subfamily, since an interval has finitely many possible entries
  (`AtomInterval.exists_maximal_ge`, `AtomInterval.possibleAnsOver_iff_maximal`).
-/

set_option autoImplicit false

namespace Cascade.Reference
open Language Language.Referential

/-- One sort of bearers, and a unary symbol for each structural key. -/
abbrev keySig : Signature := ⟨Unit, Key, fun _ => [()]⟩

/-- Every bearer exists and names itself; no entry holds. -/
def keyBase : Interp keySig ℕ := ⟨fun _ => Set.univ, some, fun _ _ => False⟩

/-- The supplier that holds the entries of an interpretation of the keys. -/
def Atoms.ofInterp (J : Interp keySig ℕ) : Atoms := .ofHolds fun k b => J.holds k [b]

/-- The entries of a supplier, as an extent of the keys. -/
def Atoms.extent (A : Atoms) : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ A.holds k b

/-- The symbol of a structural key in the reference signature. -/
def Key.rel : Key → RefRel
  | .constituent X => .constituent X
  | .member X => .member X
  | .inComponent X c => .inComponent X c
  | .reaches Y ℓ => .reaches Y ℓ

/-- `pol` orients the structural keys of the formula; the other symbols may occur with either polarity. -/
def KeyOriented (pol : Key → Bool) (φ : Formula refSig) : Prop :=
  ∀ k : Key, (k.rel ∈ φ.occ true → pol k = true) ∧ (k.rel ∈ φ.occ false → pol k = false)

theorem refHolds_cases (r : RefRel) : (∃ k : Key, r = k.rel) ∨ ∀ A A' W, refHolds A W r = refHolds A' W r := by
  cases r with
  | constituent X => exact .inl ⟨.constituent X, rfl⟩
  | member X => exact .inl ⟨.member X, rfl⟩
  | inComponent X c => exact .inl ⟨.inComponent X c, rfl⟩
  | reaches Y ℓ => exact .inl ⟨.reaches Y ℓ, rfl⟩
  | _ => exact .inr fun _ _ _ => by funext es; unfold refHolds; split <;> simp_all

theorem refHolds_rel (A : Atoms) (W : World) (k : Key) (es : List RefElem) :
    refHolds A W k.rel es ↔ ∃ b, es = [.bearer b] ∧ A.holds k b := by
  cases k <;> rcases es with _ | ⟨_ | _, _ | _⟩ <;> simp [Key.rel, refHolds, Atoms.holds]

variable {pol : Key → Bool} {I : InputA} {q : Question} {a : Ans}

/-- The structural atom at a key. -/
def Key.fml (t : Tm) : Key → Fml
  | .constituent X => .constituent X t
  | .member X => .member X t
  | .inComponent X c => .inComponent X c t
  | .reaches Y ℓ => .reaches t Y ℓ

/-- The assembly of a reported attribute with a structural relation: `t` denotes, and its bearer has the
attribute iff the relation holds of it. -/
def assembly (a : ℕ) (k : Key) (t : Tm) : Fml :=
  .or (.and (.attrIs a t true) (k.fml t)) (.and (.attrIs a t false) (.not (k.fml t)))

open Classical in
/-- The interpretation in which each assembled attribute holds also wherever its relation does under `U`. -/
noncomputable def raise (U : Atoms) (κ : ℕ → Option Key) (W : World) : World :=
  { W with val := fun a b => W.val a b || decide (∃ k ∈ κ a, U.holds k b) }

/-- From `A` to `U` raised along `κ`, no symbol that the formula reads changes against its polarity: a structural key
read positively may only gain bearers and one read negatively only lose them, and of an attribute to which `κ` assigns a
key the value `true` is read only positively and `false` only negatively. -/
def Carries (κ : ℕ → Option Key) (A U : Atoms) (φ : Formula refSig) : Prop :=
  (∀ k : Key, (k.rel ∈ φ.occ true → ∀ b, A.holds k b → U.holds k b) ∧
    (k.rel ∈ φ.occ false → ∀ b, U.holds k b → A.holds k b)) ∧
  ∀ a v, κ a ≠ none → ∀ p, .attr a v ∈ φ.occ p → v = p

variable {A U : Atoms} {κ : ℕ → Option Key} {W : World}

theorem fsemA_key {n : ℕ} {L : List Law} {env : List ℕ} {t : Tm} (k : Key) :
    fsemA A n W L env (k.fml t) ↔ ∃ b, W.ref (t.eval env) = some b ∧ A.holds k b := by
  cases k <;> simp [Key.fml, fsemA, Atoms.holds]

theorem Carries.sat_raise {φ : Formula refSig} (hφ : Carries κ A U φ) (n : ℕ) :
    sat (refInterp A W n) Assign.empty φ → sat (refInterp U (raise U κ W) n) Assign.empty φ := by
  have hval (a b) (h : κ a = none) : (raise U κ W).val a b = W.val a b := by simp [raise, h]
  refine sat_mono_of_occ (I := refInterp A W n) (J := refInterp U (raise U κ W) n) rfl rfl φ _
    (fun r hr es => ?_) (fun r hr es => ?_)
  all_goals
    obtain ⟨k, rfl⟩ | h' := refHolds_cases r
    · simp only [refInterp, refHolds_rel]
      refine Exists.imp fun b => And.imp_right ?_
      first
        | exact (hφ.1 k).1 hr b
        | exact (hφ.1 k).2 hr b
    · simp only [refInterp, h' U A]
      cases r with
      | attr a v =>
        rcases es with _ | ⟨_ | b, _ | _⟩ <;> try exact id
        by_cases ha : κ a = none
        · simp [refHolds, hval a b ha]
        · obtain rfl := hφ.2 a v ha _ hr
          simp_all [refHolds, raise]
      | _ => rcases es with _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> exact id

theorem PossibleAnsA.of_occ_raise
    (hcons : ∀ c ∈ I.constraints, Carries κ A U (translate I.laws c) ∨
      ∃ a, ∃ k ∈ κ a, (∀ b, A.holds k b → U.holds k b) ∧ ∃ t, c = assembly a k t)
    (hrep : ∀ r ∈ I.reports, κ r.attr ≠ none → r.claim = true)
    (hq : Carries κ A U ((translateQ I.laws q).condOf a)) (h : PossibleAnsA A I q a) : PossibleAnsA U I q a := by
  obtain ⟨W, hW, ha⟩ := h
  have hans (J : Interp refSig RefElem) :
      (translateQ I.laws q).answer J = a ↔ sat J Assign.empty ((translateQ I.laws q).condOf a) := by
    have := (translateQ I.laws q).answer_eq_iff_cond J
    cases a
    exacts [this.1, this.2.1, this.2.2]
  refine ⟨raise U κ W, ⟨hW.dom, hW.exist, fun c hc => ?_, fun r hr => ?_⟩, ?_⟩
  · obtain h | ⟨a, k, hk, hle, t, rfl⟩ := hcons c hc
    · exact (fsemA_iff_sat _ _).2 (h.sat_raise _ ((fsemA_iff_sat _ _).1 (hW.cons c hc)))
    · have hA := hW.cons _ hc
      simp only [assembly, fsemA, fsemA_key] at hA ⊢
      obtain ⟨b, hb, hv⟩ : ∃ b, W.ref (t.eval []) = some b ∧ (W.val a b = true → A.holds k b) := by
        rcases hA with ⟨⟨b, hb, -⟩, b', hb', h⟩ | ⟨⟨b, hb, h⟩, -⟩
        · exact ⟨b', hb', fun _ => h⟩
        · exact ⟨b, hb, by simp [h]⟩
      have := hle b
      have hk : κ a = some k := hk
      by_cases hU : U.holds k b <;> cases hW : W.val a b <;> simp_all [raise]
  · have := hW.rep r hr
    have key (b) (h : W.val r.attr b = r.claim) : (raise U κ W).val r.attr b = r.claim := by
      by_cases hn : κ r.attr = none
      · simpa [raise, hn] using h
      · simp [raise, h, hrep r hr hn]
    cases hp : I.policyOf r.source <;> rw [hp] at this
    exacts [trivial, fun b hb => key b (this b hb), this.imp fun b h => ⟨h.1, key b h.2⟩]
  · rw [answerOfA_eq, hans] at ha ⊢
    exact hq.sat_raise _ ha

theorem PossibleAnsA.of_occ
    (h : ∀ φ ∈ (translateQ I.laws q).condOf a :: I.constraints.map (translate I.laws), ∀ k : Key,
      (k.rel ∈ φ.occ true → ∀ b, A.holds k b → U.holds k b) ∧ (k.rel ∈ φ.occ false → ∀ b, U.holds k b → A.holds k b))
    (hA : PossibleAnsA A I q a) : PossibleAnsA U I q a :=
  of_occ_raise (κ := fun _ => none) (fun _ hc => .inl ⟨h _ (.tail _ (List.mem_map_of_mem hc)), by simp⟩) (by simp)
    ⟨h _ (.head _), by simp⟩ hA

theorem possibleAnsOver_iff_of_cofinal {F G : Set (Interp keySig ℕ)} (hG : G ⊆ F)
    (hcof : ∀ J ∈ F, ∃ T ∈ G, PolLE pol J T) (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (Atoms.ofInterp '' F) I q a ↔ PossibleAnsOver (Atoms.ofInterp '' G) I q a := by
  refine ⟨?_, fun ⟨_, ⟨T, hT, e⟩, h⟩ => ⟨_, ⟨T, hG hT, e⟩, h⟩⟩
  rintro ⟨_, ⟨J, hJ, rfl⟩, hA⟩
  obtain ⟨T, hT, h⟩ := hcof J hJ
  refine ⟨_, ⟨T, hT, rfl⟩, PossibleAnsA.of_occ (fun φ hφ k => ?_) hA⟩
  have hφ : KeyOriented pol φ := by
    obtain rfl | ⟨c, hc, rfl⟩ := by simpa using hφ
    exacts [hq, hcons c hc]
  simp only [Atoms.ofInterp, Atoms.holds_ofHolds]
  exact ⟨fun hk b => h.up k ((hφ k).1 hk) [b], fun hk b => h.down k ((hφ k).2 hk) [b]⟩

namespace AtomInterval
variable (V : AtomInterval)

/-- The known entries, as an extent of the keys. -/
def lo : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ (k, b) ∈ V.known

/-- The possible entries, as an extent of the keys. -/
def up : Key → List ℕ → Prop := fun k es => ∃ b, es = [b] ∧ (k, b) ∈ V.possible

/-- The suppliers of the interval that satisfy every clause. -/
def constrained (Cs : Set (Clause keySig ℕ)) : Set Atoms := {A ∈ V.family | ∀ c ∈ Cs, c.Holds A.extent}

variable {V} {Cs : Set (Clause keySig ℕ)} {K : Set (Implication keySig ℕ)}

theorem constrained_eq : V.constrained Cs = Atoms.ofInterp '' Clause.family keyBase V.lo V.up Cs := by
  ext A
  constructor
  · rintro ⟨⟨hlo, hup⟩, hC⟩
    refine ⟨{ keyBase with holds := A.extent }, ⟨⟨rfl, rfl, ?_, ?_⟩, hC⟩, Atoms.ext_holds fun k b => ?_⟩
    · rintro k _ ⟨b, rfl, h⟩; exact ⟨b, rfl, hlo _ h⟩
    · rintro k _ ⟨b, rfl, h⟩; exact ⟨b, rfl, hup k b h⟩
    · simp [Atoms.ofInterp, Atoms.extent]
  · rintro ⟨J, ⟨⟨-, -, hlo, hup⟩, hC⟩, rfl⟩
    have he : (Atoms.ofInterp J).extent = J.holds := by
      funext k es
      refine propext ⟨?_, fun h => ?_⟩
      · rintro ⟨b, rfl, h⟩; simpa [Atoms.ofInterp] using h
      · obtain ⟨b, rfl, -⟩ := hup k es h; exact ⟨b, rfl, by simpa [Atoms.ofInterp] using h⟩
    refine ⟨⟨fun e h => ?_, fun k b h => ?_⟩, he ▸ hC⟩
    · simpa [Atoms.ofInterp] using hlo e.1 [e.2] ⟨_, rfl, h⟩
    · obtain ⟨b', hb, h⟩ := hup k [b] (by simpa [Atoms.ofInterp] using h)
      cases hb; exact h

theorem ext_of_possible {J J' : Interp keySig ℕ} (h : J ∈ Clause.family keyBase V.lo V.up Cs)
    (h' : J' ∈ Clause.family keyBase V.lo V.up Cs)
    (e : ∀ x ∈ V.possible, J.holds x.1 [x.2] ↔ J'.holds x.1 [x.2]) : J = J' := by
  obtain ⟨⟨hd, hc, -, hu⟩, -⟩ := h
  obtain ⟨⟨hd', hc', -, hu'⟩, -⟩ := h'
  have hh : J.holds = J'.holds := funext₂ fun k es => propext
    ⟨fun h => by obtain ⟨b, rfl, hb⟩ := hu k es h; exact (e _ hb).1 h,
      fun h => by obtain ⟨b, rfl, hb⟩ := hu' k es h; exact (e _ hb).2 h⟩
  cases J; cases J'
  exact congr (congr (congrArg Interp.mk (hd.trans hd'.symm)) (hc.trans hc'.symm)) hh

theorem exists_maximal_ge (pol : Key → Bool) {J : Interp keySig ℕ}
    (hJ : J ∈ Clause.family keyBase V.lo V.up Cs) :
    ∃ T ∈ {T ∈ Clause.family keyBase V.lo V.up Cs |
      ∀ T' ∈ Clause.family keyBase V.lo V.up Cs, PolLE pol T T' → T' = T}, PolLE pol J T := by
  classical
  have hfin : (Clause.family keyBase V.lo V.up Cs).Finite := by
    refine .of_finite_image (f := fun J => V.possible.toFinset.filter fun x => J.holds x.1 [x.2])
      (V.possible.toFinset.powerset.finite_toSet.subset ?_) fun J hJ J' hJ' h => ext_of_possible hJ hJ' fun x hx => ?_
    · rintro _ ⟨J, -, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
    · simpa [hx] using Finset.ext_iff.1 h x
  let _ : Preorder (Interp keySig ℕ) :=
    { le := PolLE pol
      le_refl := fun _ => ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ _ h => h⟩
      le_trans := fun _ _ _ h k => ⟨h.dom.trans k.dom, h.const.trans k.const,
        fun r hr es x => k.up r hr es (h.up r hr es x), fun r hr es x => h.down r hr es (k.down r hr es x)⟩ }
  obtain ⟨T, hJT, hT⟩ := hfin.exists_le_maximal hJ
  refine ⟨T, ⟨hT.1, fun T' hT' h => ext_of_possible hT' hT.1 fun x _ => ?_⟩, hJT⟩
  have h2 : PolLE pol T' T := hT.2 hT' h
  cases hp : pol x.1
  · exact ⟨h.down _ hp _, h2.down _ hp _⟩
  · exact ⟨h2.up _ hp _, h.up _ hp _⟩

theorem possibleAnsOver_iff_maximal (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (V.constrained Cs) I q a ↔
      PossibleAnsOver (Atoms.ofInterp '' {T ∈ Clause.family keyBase V.lo V.up Cs |
        ∀ T' ∈ Clause.family keyBase V.lo V.up Cs, PolLE pol T T' → T' = T}) I q a := by
  rw [constrained_eq]
  exact possibleAnsOver_iff_of_cofinal (Set.sep_subset _ _) (fun _ => exists_maximal_ge pol) hcons hq

theorem constrained_implications_nonempty_iff :
    (V.constrained (Implication.toClause '' K)).Nonempty ↔ Implication.Guard K V.lo V.up := by
  rw [constrained_eq, ← Implication.family_eq_clauses, Set.image_nonempty, Implication.guard_iff_nonempty]

theorem possibleAnsOver_iff_of_dualHorn (hCs : ∀ c ∈ Cs, c.Horn fun k => !pol k)
    (hne : (V.constrained Cs).Nonempty) (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (V.constrained Cs) I q a ↔ PossibleAnsA
      (.ofInterp (Clause.meet keyBase (fun k => !pol k) (Clause.family keyBase V.lo V.up Cs))) I q a := by
  rw [constrained_eq, Set.image_nonempty] at hne
  rw [constrained_eq, possibleAnsOver_iff_of_cofinal (Set.singleton_subset_iff.2 (Clause.meet_mem hCs hne))
    (fun J hJ => ⟨_, rfl, (Clause.meet_le hJ).flip fun _ => rfl⟩) hcons hq]
  simp [PossibleAnsOver, PossibleAnsA]

theorem possibleAnsOver_iff_of_upward (hK : Implication.Upward pol K) (hg : Implication.Guard K V.lo V.up)
    (hcons : ∀ c ∈ I.constraints, KeyOriented pol (translate I.laws c))
    (hq : KeyOriented pol ((translateQ I.laws q).condOf a)) :
    PossibleAnsOver (V.constrained (Implication.toClause '' K)) I q a ↔
      PossibleAnsA (.ofInterp (Implication.upper keyBase V.lo V.up K pol)) I q a := by
  rw [Implication.upper_eq_meet hg, Implication.family_eq_clauses]
  refine possibleAnsOver_iff_of_dualHorn ?_ (constrained_implications_nonempty_iff.2 hg) hcons hq
  rintro _ ⟨i, hi, rfl⟩
  rw [Implication.horn_toClause_iff]
  have := hK i hi
  cases h1 : pol i.prem.1 <;> cases h2 : pol i.concl.1 <;> simp_all

end AtomInterval

end Cascade.Reference
