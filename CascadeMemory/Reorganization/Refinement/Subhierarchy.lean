import CascadeMemory.Reorganization.Refinement.AtomCorrespondence
import CascadeMemory.Reorganization.Refinement.AnswerPreservation

/-!
# Restricting an organization to a closed set of blobs

If a set of blobs contains the immediate parts of its blobs and the sources of the edges into them, the organization
restricted to it is well formed when the whole is, and keeps every organizational atom about the blobs that remain, for
every bearer.  When no law reads the organization, a question therefore has the same answer on the restriction, provided
that it and the constraints name only blobs that remain (`semanticAnswer_restrict`): the closure, under parts and edge
sources, of the blobs that they name is enough.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

theorem wellFormed_iff (O : Org) : O.wellFormed = true ↔ O.H.Acyclic ∧
    (∀ x, ∀ y ∈ O.H.sub x, ∀ z ∈ O.H.sub x, O.H.comp x y ≠ O.H.comp x z → ∀ a, O.H.SubPlus y a → ¬ O.H.SubPlus z a) ∧
    ∀ x y b, O.H.sub x = [] → O.H.sub y = [] → b ∈ O.μ x → b ∈ O.μ y → x = y := by
  rw [O.wellFormed_eq_pairs, Bool.and_eq_true, Bool.and_eq_true, and_assoc, ← acyclicCheck_iff]
  refine and_congr_right fun hc => and_congr ?_ ?_
  · unfold disjointSource
    rw [decide_eq_true_iff]
    simp only [desc, mem_desc_iff _ hc]
  · simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff, List.contains_iff_mem]
    exact forall₂_congr fun x y => ⟨fun h b hx hy hb hb' => by have := h; tauto,
      fun h => by
        by_contra hn
        push Not at hn
        obtain ⟨⟨⟨hxy, hx⟩, hy⟩, b, hb, hb'⟩ := hn
        exact hxy (h b hx hy hb hb')⟩

variable {O : Org} {m : ℕ} {e : Fin m → Fin O.n}

/-- The blob of the restriction that names `y`, if there is one. -/
def restrictIndex {n : ℕ} (e : Fin m → Fin n) (y : Fin n) : Option (Fin m) := (List.finRange m).find? fun x => e x = y

/-- The hierarchy on the blobs listed by `e`: the parts and edges among them, with their labels. -/
def restrictH {n : ℕ} (H : FinHigraph n) (e : Fin m → Fin n) : FinHigraph m where
  sub x := (H.sub (e x)).filterMap (restrictIndex e)
  comp x y := H.comp (e x) (e y)
  edge := H.edge.filterMap fun p => (restrictIndex e p.1).bind fun x => (restrictIndex e p.2).map (x, ·)

/-- The organization on the blobs listed by `e`, with their placements. -/
abbrev restrict (O : Org) (e : Fin m → Fin O.n) : Org := ⟨m, restrictH O.H e, fun x => O.μ (e x)⟩

/-- The renaming of the restriction's blobs, with other indices kept out of range. -/
def restrictMap (e : Fin m → Fin O.n) (X : ℕ) : ℕ := if h : X < m then e ⟨X, h⟩ else O.n + X

theorem restrictIndex_eq_some (he : Function.Injective e) {x : Fin m} {y : Fin O.n} :
    restrictIndex e y = some x ↔ e x = y := by
  constructor
  · intro h; simpa using List.find?_some h
  · rintro rfl
    cases h : restrictIndex e (e x) with
    | none => simpa using List.find?_eq_none.1 h x (List.mem_finRange x)
    | some z => exact congrArg some (he (by simpa using List.find?_some h))

theorem mem_restrict_sub (he : Function.Injective e) {x y : Fin m} :
    y ∈ (restrictH O.H e).sub x ↔ e y ∈ O.H.sub (e x) := by
  simp [restrictH, restrictIndex_eq_some he]

theorem restrict_subPlus (he : Function.Injective e) {x y : Fin m} (h : (restrictH O.H e).SubPlus x y) :
    O.H.SubPlus (e x) (e y) :=
  Relation.TransGen.lift (p := O.H.SubRel) e (fun _ _ h => (mem_restrict_sub he).1 h) _ _ h

variable (he : Function.Injective e) (hsub : ∀ x, ∀ y ∈ O.H.sub (e x), y ∈ Set.range e)
include he hsub

theorem map_restrict_sub (x : Fin m) : ((restrictH O.H e).sub x).map e = O.H.sub (e x) := by
  have : ∀ l : List (Fin O.n), (∀ y ∈ l, y ∈ Set.range e) → (l.filterMap (restrictIndex e)).map e = l := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro h
      obtain ⟨z, rfl⟩ := h y (by simp)
      rw [List.filterMap_cons_some ((restrictIndex_eq_some he).2 rfl), List.map_cons, ih fun y hy => h y (by simp [hy])]
  exact this _ (hsub x)

theorem restrict_sub_eq_nil {x : Fin m} : (restrictH O.H e).sub x = [] ↔ O.H.sub (e x) = [] := by
  rw [← map_restrict_sub he hsub, List.map_eq_nil_iff]

theorem restrict_wellFormed (hw : O.wellFormed = true) : (restrict O e).wellFormed = true := by
  rw [wellFormed_iff] at hw ⊢
  exact ⟨fun x h => hw.1 _ (restrict_subPlus he h),
    fun x y hy z hz hne a hya hza => hw.2.1 (e x) (e y) ((mem_restrict_sub he).1 hy) (e z) ((mem_restrict_sub he).1 hz)
        hne (e a)
      (restrict_subPlus he hya) (restrict_subPlus he hza),
    fun x y b hx hy hb hb' => he (hw.2.2 _ _ b ((restrict_sub_eq_nil he hsub).1 hx)
        ((restrict_sub_eq_nil he hsub).1 hy) hb hb')⟩

theorem restrict_atomCorrespondence (hedge : ∀ u x, (u, e x) ∈ O.H.edge → u ∈ Set.range e) :
    AtomCorrespondence (restrict O e) O (restrictMap e) fun _ => True := by
  have hr : ∀ X, X < (restrict O e).n → restrictMap e X < O.n := fun X hX => by simp [restrictMap, show X < m from hX]
  have hg : ∀ x : Fin m, gF (O := restrict O e) (restrictMap e) hr x = e x :=
      fun x => Fin.ext (by simp [gF, restrictMap])
  have hg' : gF (O := restrict O e) (restrictMap e) hr = e := funext hg
  have hout : ∀ X, (restrict O e).n ≤ X → O.n ≤ restrictMap e X := fun X hX => by
    simp [restrictMap, show ¬ X < m from not_lt.2 hX]
  have hstar : ∀ (x : Fin m) a, O.H.SubStar (e x) a → ∃ z, e z = a ∧ (restrictH O.H e).SubStar x z := by
    intro x a h
    induction h with
    | refl => exact ⟨x, rfl, .refl⟩
    | tail _ hy ih =>
      obtain ⟨z, rfl, hz⟩ := ih
      obtain ⟨w, rfl⟩ := hsub z _ hy
      exact ⟨w, rfl, .tail hz ((mem_restrict_sub he).2 hy)⟩
  refine atomCorrespondence_of (hr := hr) (fun X b _ => ?_) hout ?_ ?_ ?_ ?_
  · by_cases hX : X < m
    · have : ConstituentOf O.H O.μ (e ⟨X, hX⟩) b ↔ ConstituentOf (restrictH O.H e) (restrict O e).μ ⟨X, hX⟩ b := by
        constructor
        · rintro ⟨a, ha, h0, hb⟩
          obtain ⟨z, rfl, hz⟩ := hstar _ _ ha
          exact ⟨z, hz, (restrict_sub_eq_nil he hsub).2 h0, hb⟩
        · rintro ⟨z, hz, h0, hb⟩
          exact ⟨e z, Relation.ReflTransGen.lift (p := O.H.SubRel) e (fun _ _ h => (mem_restrict_sub he).1 h) _ _ hz,
            (restrict_sub_eq_nil he hsub).1 h0, hb⟩
      rw [← hg ⟨X, hX⟩] at this
      exact ⟨fun ⟨_, h⟩ => ⟨hX, this.1 h⟩, fun ⟨_, h⟩ => ⟨hr X hX, this.2 h⟩⟩
    · exact ⟨fun ⟨h, _⟩ => absurd h (not_lt.2 (hout X (not_lt.1 hX))), fun ⟨h, _⟩ => absurd h hX⟩
  · intro x hx _ y hy
    rw [hg'] at hy
    have h0 := (restrict_sub_eq_nil he hsub).1 hx
    exact subStar_atomic h0 hy ▸ O.H.partitioned_false_of_sub_nil h0
  · refine keepsChildrenSet_of fun x _ => ?_
    rw [hg', ← map_restrict_sub he hsub]
  · intro x _ y _
    rw [hg']; rfl
  · intro u y
    rw [hg']
    simp only [restrictH, List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff, restrictIndex_eq_some he]
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := hedge _ _ h
      exact ⟨x, ⟨_, h, x, rfl, y, rfl, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨⟨a, b⟩, h, x', h1, y', h2, h3⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact h1 ▸ h2 ▸ h

omit he hsub in
theorem semanticAnswer_restrict (I : Input) {e : Fin m → Fin I.org.n} (he : Function.Injective e)
    (hsub : ∀ x, ∀ y ∈ I.org.H.sub (e x), y ∈ Set.range e) (hedge : ∀ u x, (u, e x) ∈ I.org.H.edge → u ∈ Set.range e)
    (hL : LawsOrgFree I.laws) {cs : List Fml} (hcs : I.constraints = cs.map (Fml.mapOrg (restrictMap e)))
    (q : Question) :
    semanticAnswer { I with org := restrict I.org e, constraints := cs } q =
      semanticAnswer I ⟨q.presup.mapOrg (restrictMap e), q.body.mapOrg (restrictMap e)⟩ := by
  have h := restrict_atomCorrespondence he hsub hedge
  have := semanticAnswer_org (I := { I with org := restrict I.org e, constraints := cs }) (O' := I.org)
    (g := restrictMap e)
    (bs := fun _ => True) (m := true) (ic := true) (r := true) (fun _ _ => trivial) h.constituent (fun _ => h.member)
    (fun _ => h.inComponent) (fun _ => h.reach) (fun _ _ => orgOK_true _) hL (q := q) ⟨orgOK_true _, orgOK_true _⟩
  rw [← this, ← hcs]

end Cascade.Reorganization.Refinement
