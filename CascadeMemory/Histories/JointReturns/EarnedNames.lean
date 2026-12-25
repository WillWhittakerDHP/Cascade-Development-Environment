import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# Which names of different records denote one kind

Every part names kinds in its own way, and the records come from one history (`Naming`); the parts are finitely many.
Two names of different parts denote one kind in some naming exactly when they occur equally often
(`exists_naming_eq_iff`), and in some naming no names of different parts do (`exists_naming_ne`).  So the records leave
only one identification exactly when no names of different parts occur equally often, and it identifies nothing
(`one_identification_iff`).

Identifications that are each possible can be impossible together, because the orders disagree: from the records `01`
and `10`, either name can be identified with its namesake, but not both (`Examples.not_both_namesakes`).

If two parts name the same kinds, a name that occurs denotes the same kind as the one in the same places of the other
record (`naming_eq_iff_of_same_kinds`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

open Classical in
/-- `f i x` is the kind that part `i` calls `x`.  Different names of one part denote different kinds, and one history
has the records `u`, each part recording every occurrence of the kinds it names. -/
def Naming {ι : Type*} {N : ι → Type*} {L : Type} (u : ∀ i, List (N i)) (f : ∀ i, N i → L) : Prop :=
  (∀ i, Function.Injective (f i)) ∧
    HasCommonHistory (fun i k => k ∈ Set.range (f i)) (fun i => (u i).map (f i)) Set.univ

theorem HasCommonHistory.insert {L : Type} {ι : Type*} {A : ι → L → Prop} [∀ i, DecidablePred (A i)]
    {u : ι → List L} (hu : RecordsWithin A u) {S : Set ι} {k : ι} (hk : ∀ i ∈ S, ∀ x, A i x → ¬ A k x)
    (h : HasCommonHistory A u S) : HasCommonHistory A u (insert k S) := by
  classical
  obtain ⟨w, hw⟩ := h
  refine ⟨proj (fun x => ¬ A k x) w ++ u k, ?_⟩
  rintro i (rfl | hi)
  · rw [proj_append]
    simp only [proj, List.filter_filter]
    rw [List.filter_eq_nil_iff.2 (by simp), List.filter_eq_self.2 (by simpa using hu i), List.nil_append]
  · have h0 : proj (A i) (u k) = [] := List.filter_eq_nil_iff.2 fun x hx => by
      simpa using fun h => hk i hi x h (hu k x hx)
    rw [proj_append, ← hw i hi, h0, List.append_nil]
    simp only [proj, List.filter_filter]
    exact List.filter_congr fun x _ => by by_cases h : A i x <;> simp [h, hk i hi x]

section
variable {ι : Type} {N : ι → Type} [∀ i, DecidableEq (N i)] {u : ∀ i, List (N i)} {L : Type} {f : ∀ i, N i → L}

theorem Naming.count_eq (h : Naming u f) {i j : ι} {x : N i} {y : N j} (e : f i x = f j y) :
    (u i).count x = (u j).count y := by
  classical
  obtain ⟨hf, w, hw⟩ := h
  have (i : ι) (x : N i) : (u i).count x = w.count (f i x) := by
    rw [← List.count_map_of_injective _ _ (hf i), show (u i).map (f i) = _ from (hw i trivial).symm,
      count_proj _ ⟨x, rfl⟩]
  rw [this, this, e]

omit [∀ i, DecidableEq (N i)] in
private theorem naming_of [Finite ι] (hf : ∀ i, Function.Injective (f i)) (S : Set ι)
    (hS : ∀ i, ∀ k ∉ S, i ≠ k → ∀ x y, f i x ≠ f k y)
    (h : open Classical in HasCommonHistory (fun i k => k ∈ Set.range (f i)) (fun i => (u i).map (f i)) S) :
    Naming u f := by
  classical
  refine ⟨hf, ?_⟩
  have key : ∀ T : Set ι, HasCommonHistory (fun i k => k ∈ Set.range (f i)) (fun i => (u i).map (f i)) (T ∪ S) := by
    intro T
    induction T, T.toFinite using Set.Finite.induction_on with
    | empty => simpa using h
    | @insert k T hk _ ih =>
      rw [Set.insert_union]
      by_cases hkS : k ∈ T ∪ S
      · rwa [Set.insert_eq_of_mem hkS]
      refine ih.insert (fun i x hx => ?_) ?_
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨y, rfl⟩
      · rintro i hi _ ⟨x, rfl⟩ ⟨y, e⟩
        exact hS i k (fun h => hkS (.inr h)) (fun h => hkS (h ▸ hi)) x y e.symm
  simpa using key Set.univ

omit [∀ i, DecidableEq (N i)] in
theorem exists_naming_ne [Finite ι] (u : ∀ i, List (N i)) :
    ∃ (L : Type) (f : ∀ i, N i → L), Naming u f ∧ ∀ i j, i ≠ j → ∀ x y, f i x ≠ f j y :=
  have h : ∀ i j, i ≠ j → ∀ (x : N i) (y : N j), (⟨i, x⟩ : Σ i, N i) ≠ ⟨j, y⟩ :=
    fun _ _ hij _ _ e => hij (congrArg Sigma.fst e)
  ⟨_, Sigma.mk, naming_of (fun _ => sigma_mk_injective) ∅ (fun i j _ => h i j) ⟨[], by simp⟩, h⟩

theorem exists_naming_eq_iff [Finite ι] {i j : ι} (hij : i ≠ j) (x : N i) (y : N j) :
    (∃ (L : Type) (f : ∀ i, N i → L), Naming u f ∧ f i x = f j y) ↔ (u i).count x = (u j).count y := by
  classical
  refine ⟨fun ⟨_, _, h, e⟩ => h.count_eq e, fun hc => ?_⟩
  -- `y` gets the kind of `x`; all other names keep kinds of their own
  let f : ∀ k, N k → Σ i, N i := fun k z => if (⟨k, z⟩ : Σ i, N i) = ⟨j, y⟩ then ⟨i, x⟩ else ⟨k, z⟩
  have fy : f j y = ⟨i, x⟩ := if_pos rfl
  have fne : ∀ k z, (⟨k, z⟩ : Σ i, N i) ≠ ⟨j, y⟩ → f k z = ⟨k, z⟩ := fun k z h => if_neg h
  have fk : ∀ k, k ≠ j → ∀ z, f k z = ⟨k, z⟩ := fun k h z => fne k z fun e => h (congrArg Sigma.fst e)
  have shared : ∀ k l z z', k ≠ l → f k z = f l z' →
      (k = i ∧ l = j ∨ k = j ∧ l = i) ∧ f k z = ⟨i, x⟩ := by
    intro k l z z' hkl e
    by_cases h : (⟨k, z⟩ : Σ i, N i) = ⟨j, y⟩ <;> by_cases h' : (⟨l, z'⟩ : Σ i, N i) = ⟨j, y⟩
    · exact absurd ((congrArg Sigma.fst h).trans (congrArg Sigma.fst h').symm) hkl
    · have hz : f k z = ⟨i, x⟩ := if_pos h
      rw [hz, fne _ _ h'] at e
      exact ⟨.inr ⟨congrArg Sigma.fst h, (congrArg Sigma.fst e).symm⟩, hz⟩
    · have hz : f l z' = ⟨i, x⟩ := if_pos h'
      refine ⟨.inl ⟨?_, congrArg Sigma.fst h'⟩, e.trans hz⟩
      rw [hz, fne _ _ h] at e
      exact congrArg Sigma.fst e
    · rw [fne _ _ h, fne _ _ h'] at e
      exact absurd (congrArg Sigma.fst e) hkl
  have hf : ∀ k, Function.Injective (f k) := by
    intro k z z' e
    by_cases hk : k = j
    · subst hk
      by_cases h : z = y <;> by_cases h' : z' = y
      · rw [h, h']
      · rw [h, fy, fne _ _ (by simpa using h')] at e; exact absurd (congrArg Sigma.fst e) hij
      · rw [h', fy, fne _ _ (by simpa using h)] at e; exact absurd (congrArg Sigma.fst e).symm hij
      · rw [fne _ _ (by simpa using h), fne _ _ (by simpa using h')] at e; simpa using e
    · rw [fk k hk, fk k hk] at e; simpa using e
  refine ⟨_, f, naming_of hf {i, j} (fun k l hl hkl z z' e => ?_) ?_, by rw [fy, fk i hij]⟩
  · rcases (shared k l z z' hkl e).1 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h] at hl
  · rw [hasCommonHistory_pair_iff (fun k z hz => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hz; exact ⟨z, rfl⟩)]
    have one : ∀ k l, k ≠ l → (∃ z, f l z = ⟨i, x⟩) → ∀ t, f k t = ⟨i, x⟩ →
        proj (fun a => a ∈ Set.range (f l)) ((u k).map (f k)) = List.replicate ((u k).count t) ⟨i, x⟩ := by
      rintro k l hkl ⟨z, hz⟩ t ht
      rw [← List.count_map_of_injective _ _ (hf k), ht, ← List.filter_beq]
      refine List.filter_congr fun a ha => ?_
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun ⟨s', e⟩ => (shared k l s s' hkl e.symm).2, fun e => ⟨z, hz.trans e.symm⟩⟩
    rw [one i j hij ⟨y, fy⟩ x (fk i hij x), one j i hij.symm ⟨x, fk i hij x⟩ y fy, hc]

theorem one_identification_iff [Finite ι] :
    (∀ (L L' : Type) (f : ∀ i, N i → L) (g : ∀ i, N i → L'), Naming u f → Naming u g →
        ∀ i j x y, f i x = f j y ↔ g i x = g j y) ↔
      ∀ i j, i ≠ j → ∀ x y, (u i).count x ≠ (u j).count y := by
  constructor
  · intro h i j hij x y hc
    obtain ⟨_, f, hf, e⟩ := (exists_naming_eq_iff hij x y).2 hc
    obtain ⟨_, g, hg, hne⟩ := exists_naming_ne u
    exact hne i j hij x y ((h _ _ f g hf hg i j x y).1 e)
  · intro h L L' f g hf hg i j x y
    by_cases hij : i = j
    · subst hij; rw [(hf.1 i).eq_iff, (hg.1 i).eq_iff]
    · exact iff_of_false (fun e => h i j hij x y (hf.count_eq e)) fun e => h i j hij x y (hg.count_eq e)

omit [∀ i, DecidableEq (N i)] in
theorem naming_eq_iff_of_same_kinds (h : Naming u f) {i j : ι} (hr : Set.range (f i) = Set.range (f j)) {x : N i}
    (hx : x ∈ u i) (y : N j) : f i x = f j y ↔ ∀ n : ℕ, (u i)[n]? = some x ↔ (u j)[n]? = some y := by
  classical
  obtain ⟨hf, w, hw⟩ := h
  have e : (u i).map (f i) = (u j).map (f j) := by
    refine (hw i trivial).symm.trans (.trans ?_ (hw j trivial)); simp only [hr]
  have at_ : ∀ n : ℕ, ((u i)[n]?).map (f i) = ((u j)[n]?).map (f j) := fun n => by
    rw [← List.getElem?_map, ← List.getElem?_map, e]
  constructor
  · intro hxy n
    rw [← (Option.map_injective (hf i)).eq_iff, at_, ← (Option.map_injective (hf j)).eq_iff]
    simp [hxy]
  · intro h
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    simpa [hn, (h n).1 hn] using at_ n
end

namespace Examples

theorem not_both_namesakes :
    let u : ∀ _ : Fin 2, List (Fin 2) := ![[0, 1], [1, 0]]
    (∀ x, ∃ (L : Type) (f : Fin 2 → Fin 2 → L), Naming u f ∧ f 0 x = f 1 x) ∧
      ¬ ∃ (L : Type) (f : Fin 2 → Fin 2 → L), Naming u f ∧ ∀ x, f 0 x = f 1 x := by
  intro u
  refine ⟨fun x => (exists_naming_eq_iff (N := fun _ => Fin 2) (u := u) (by decide) x x).2
    (by revert x; decide), ?_⟩
  rintro ⟨L, f, h, e⟩
  have := (naming_eq_iff_of_same_kinds (N := fun _ => Fin 2) h (by rw [funext e]) (x := 0) (by decide) 0).1 (e 0) 0
  revert this; decide

end Examples

end Cascade.Histories.JointReturns.CommonHistory
