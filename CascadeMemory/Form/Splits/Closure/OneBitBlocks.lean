import CascadeMemory.Form.Splits.ToleranceCuts

/-!
# Blocks that pass one bit

A criterion with no AND, OR or exclusive or can still depend on a block of coordinates only through a short message
(`Through`), as `if x && y then z else w` depends on `x, y` through one bit.  For one-bit messages these blocks behave
like the blocks of a tree, whatever the values of the coordinates: the intersection of two of them is one
(`Through.inter`), and so is the union if they share an essential coordinate (`Through.union`).  Two that overlap,
neither within the other, and together hold every coordinate force one of the three gates (`exists_gate_of_cover`).
So if every coordinate is essential and there is no gate, the maximal proper blocks, single coordinates allowed as
blocks whatever they pass, form a partition (`isPartition_maximal`).

For messages with three values this fails (`sum_three_maximal`): whether three summands modulo 3 have sum zero depends
on any two of them through their sum, and there is no gate, so the maximal proper blocks are the three pairs.
-/

set_option autoImplicit false

open scoped Classical

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

variable {ι : Type} {X : ι → Type} {C : Set (∀ i, X i)} {S T : Set ι}

/-- `C` depends on the coordinates in `S` only through a message with values in `M`. -/
def Through (M : Type) (S : Set ι) (C : Set (∀ i, X i)) : Prop :=
  ∃ m : (∀ i, X i) → M, (∀ x y, (∀ i ∈ S, x i = y i) → m x = m y) ∧
    ∀ x y, m x = m y → (∀ i ∉ S, x i = y i) → (x ∈ C ↔ y ∈ C)

theorem piecewise_congr {x x' y y' : ∀ i, X i} (h : ∀ i ∈ S, x i = x' i) (h' : ∀ i ∉ S, y i = y' i) :
    S.piecewise x y = S.piecewise x' y' := funext fun i => by
  by_cases hi : i ∈ S <;> simp [hi, h, h']

theorem through_bool_iff {p q : ∀ i, X i} (hp : p ∈ C) (hq : q ∉ C) (h : ∀ i ∉ S, p i = q i) :
    Through Bool S C ↔ ∀ x, ∃ e, (e = p ∨ e = q) ∧ ∀ z, S.piecewise x z ∈ C ↔ S.piecewise e z ∈ C := by
  constructor
  · rintro ⟨m, hm, hC⟩ x
    have hpq : m p ≠ m q := fun e => hq ((hC p q e h).1 hp)
    obtain ⟨e, he, hx⟩ : ∃ e, (e = p ∨ e = q) ∧ m x = m e := by
      by_cases hx : m x = m p
      · exact ⟨p, .inl rfl, hx⟩
      · exact ⟨q, .inr rfl, by revert hx hpq; cases m x <;> cases m p <;> cases m q <;> simp⟩
    refine ⟨e, he, fun z => hC _ _ ?_ fun i hi => by simp [hi]⟩
    rw [hm (S.piecewise x z) x fun i hi => by simp [hi], hx, hm (S.piecewise e z) e fun i hi => by simp [hi]]
  · intro H
    refine ⟨fun x => decide (S.piecewise x p ∈ C), fun x y hxy => ?_, fun x y e hxy => ?_⟩
    · exact congrArg (fun z => decide (z ∈ C)) (piecewise_congr hxy fun _ _ => rfl)
    · obtain ⟨a, ha, hx⟩ := H x
      obtain ⟨b, hb, hy⟩ := H y
      have hself (e) (he : e = p ∨ e = q) : S.piecewise e p = e := funext fun i => by
        by_cases hi : i ∈ S <;> rcases he with rfl | rfl <;> simp [hi, h]
      rw [decide_eq_decide, hx, hy, hself a ha, hself b hb] at e
      have hab : a = b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      have := (hx x).trans (hab ▸ (hy x).symm)
      rwa [Set.piecewise_same, show S.piecewise y x = y from funext fun i => by
        by_cases hi : i ∈ S <;> simp [hi, hxy]] at this

theorem Through.inter (hS : Through Bool S C) (hT : Through Bool T C) : Through Bool (S ∩ T) C := by
  by_cases h : ∃ p ∈ C, ∃ q ∉ C, ∀ i ∉ S, p i = q i
  · obtain ⟨p, hp, q, hq, hpq⟩ := h
    obtain ⟨n, hn, hC⟩ := hT
    rw [through_bool_iff hp hq hpq] at hS
    refine ⟨fun x => n (S.piecewise x p), fun x y hxy => ?_, fun x y e hxy => ?_⟩
    · refine hn _ _ fun i hi => ?_
      by_cases hi' : i ∈ S <;> simp [hi', hxy i, hi]
    · obtain ⟨a, ha, hx⟩ := hS x
      obtain ⟨b, hb, hy⟩ := hS y
      have e := hC _ _ e fun i hi => by by_cases hi' : i ∈ S <;> simp [hi', hxy i, hi]
      have hself (e) (he : e = p ∨ e = q) : S.piecewise e p = e := funext fun i => by
        by_cases hi : i ∈ S <;> rcases he with rfl | rfl <;> simp [hi, hpq]
      rw [hx, hy, hself a ha, hself b hb] at e
      have hab : a = b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      have := (hx x).trans (hab ▸ (hy x).symm)
      rwa [Set.piecewise_same, show S.piecewise y x = y from funext fun i => by
        by_cases hi : i ∈ S <;> simp [hi, hxy i]] at this
  · push Not at h
    refine ⟨fun _ => true, fun _ _ _ => rfl, fun x y _ hxy => ?_⟩
    have hxy i (hi : i ∉ S) : x i = y i := hxy i fun h => hi h.1
    by_contra hne
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp only [hx, hy, not_true, iff_self, iff_true, iff_false] at hne
    · obtain ⟨i, hi, e⟩ := h x hx y hy; exact e (hxy i hi)
    · obtain ⟨i, hi, e⟩ := h y hy x hx; exact e (hxy i hi).symm

theorem Through.union (hS : Through Bool S C) (hT : Through Bool T C) {i : ι} (hi : i ∈ S ∩ T)
    (hC : Equipped Set.univ C i) : Through Bool (S ∪ T) C := by
  obtain ⟨p, -, hp, q, -, hpq, hq⟩ := hC
  have hne {U : Set ι} (hU : i ∈ U) j (hj : j ∉ U) : p j = q j := hpq j fun e => hj (e ▸ hU)
  rw [through_bool_iff hp hq (hne hi.1)] at hS
  rw [through_bool_iff hp hq (hne hi.2)] at hT
  rw [through_bool_iff hp hq (hne (Or.inl hi.1 : i ∈ S ∪ T))]
  intro x
  obtain ⟨a, ha, hx⟩ := hS x
  obtain ⟨b, hb, hy⟩ := hT (S.piecewise a x)
  have hself (e) (he : e = p ∨ e = q) j (hj : j ∉ T) : e j = p j := by
    rcases he with rfl | rfl
    · rfl
    · exact (hne hi.2 j hj).symm
  refine ⟨b, hb, fun z => ?_⟩
  have h1 := hx ((S ∪ T).piecewise x z)
  have h2 := hy (S.piecewise p z)
  rw [show S.piecewise x ((S ∪ T).piecewise x z) = (S ∪ T).piecewise x z from funext fun j => by
    by_cases h : j ∈ S <;> simp [h, Set.piecewise]] at h1
  rw [show T.piecewise (S.piecewise a x) (S.piecewise p z) = S.piecewise a ((S ∪ T).piecewise x z) from
      funext fun j => by by_cases h : j ∈ S <;> by_cases h' : j ∈ T <;> simp [h, h', Set.piecewise, hself a ha],
    show T.piecewise b (S.piecewise p z) = (S ∪ T).piecewise b z from
      funext fun j => by by_cases h : j ∈ S <;> by_cases h' : j ∈ T <;> simp [h, h', Set.piecewise, hself b hb]] at h2
  convert h1.trans h2

theorem gate_of_commute {α : Type*} {h : α → Bool → Bool} {k : Bool → Bool} (H : ∀ a b, h a (k b) = k (h a b))
    (hk : ∃ b, k b ≠ b) :
    (∀ a, h a false = false) ∨ (∀ a, h a true = true) ∨ ∀ a, h a false = !h a true := by
  cases e1 : k true <;> cases e2 : k false
  · exact .inl fun a => by have := H a false; rw [e2] at this; exact this.trans (by cases h a false <;> assumption)
  · exact .inr (.inr fun a => by have := H a true; rw [e1] at this; exact this.trans (by cases h a true <;> assumption))
  · obtain ⟨b, hb⟩ := hk; cases b <;> simp_all
  · exact .inr (.inl fun a => by have := H a true; rw [e1] at this; exact this.trans (by cases h a true <;> assumption))

theorem exists_gate_of_cover [Finite ι] (hC : ∀ i, Equipped Set.univ C i) (hS : Through Bool S C)
    (hT : Through Bool T C) (hST : (S ∩ T).Nonempty) (hS' : S ≠ Set.univ) (hT' : T ≠ Set.univ)
    (hU : S ∪ T = Set.univ) : ∃ g r, r ≠ ⊤ ∧ GateSplits g r C := by
  obtain ⟨i, hi⟩ := hST
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem T).1 hT'
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS'
  have : Nonempty ι := ⟨i⟩
  have hU j : j ∈ S ∨ j ∈ T := (Set.ext_iff.1 hU j).2 trivial
  obtain ⟨p, -, hp, q, -, hpq, hq⟩ := hC i
  have hne {U : Set ι} (hU : i ∈ U) j (hj : j ∉ U) : p j = q j := hpq j fun e => hj (e ▸ hU)
  let e (b : Bool) := if b then p else q
  have he b : e b ∈ C ↔ b = true := by cases b <;> simp [e, hp, hq]
  have hep b {U : Set ι} (hU : i ∈ U) j (hj : j ∉ U) : e b j = p j := by
    cases b <;> simp [e, hne hU j hj]
  -- the bit of a block, and the verdict once the block is replaced by a representative of its bit
  have key {U : Set ι} (hiU : i ∈ U) (hU : Through Bool U C) (x) :
      x ∈ C ↔ U.piecewise (e (decide (U.piecewise x p ∈ C))) x ∈ C := by
    obtain ⟨a, ha, hx⟩ := (through_bool_iff hp hq (hne hiU)).1 hU x
    obtain ⟨b, rfl⟩ : ∃ b, a = e b := by
      rcases ha with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    have h1 := hx x
    have h2 := hx p
    rw [show U.piecewise (e b) p = e b from funext fun j => by
      by_cases h : j ∈ U <;> simp [h, hep b hiU], he] at h2
    rw [Set.piecewise_same] at h1
    rw [h1, show decide (U.piecewise x p ∈ C) = b by simp [h2]]
  let h (x) (b : Bool) := decide (T.piecewise (e b) x ∈ C)
  let k (x) (b : Bool) := decide (S.piecewise (e b) x ∈ C)
  let τ (x) := decide (T.piecewise x p ∈ C)
  have hh x : x ∈ C ↔ h x (τ x) = true := by rw [decide_eq_true_iff]; exact key hi.2 hT x
  have hk x : x ∈ C ↔ k x (decide (S.piecewise x p ∈ C)) = true := by
    rw [decide_eq_true_iff]; exact key hi.1 hS x
  have hloc {x y : ∀ i, X i} (hxy : ∀ j ∉ T, x j = y j) : h x = h y := funext fun b => by
    simp only [h]; rw [piecewise_congr (fun _ _ => rfl) hxy]
  have hloc' {x y : ∀ i, X i} (hxy : ∀ j ∈ T, x j = y j) : τ x = τ y := by
    simp only [τ]; rw [piecewise_congr hxy fun _ _ => rfl]
  have comm a c b : h a (k c b) = k c (h a b) := by
    let w := T.piecewise (S.piecewise (e b) c) a
    have h1 := hh w
    have h2 := hk w
    rw [hloc (y := a) fun j hj => by simp [w, hj],
      show τ w = k c b from decide_eq_decide.2 (by
        rw [show T.piecewise w p = S.piecewise (e b) c from funext fun j => by
          by_cases h1 : j ∈ T
          · simp [w, h1]
          · simp [w, h1, (hU j).resolve_right h1, hep b hi.2 j h1]])] at h1
    rw [show k w = k c from funext fun b' => decide_eq_decide.2 (by
        rw [piecewise_congr (y := w) (y' := c) (fun _ _ => rfl) fun j hj => by simp [w, hj, (hU j).resolve_left hj]]),
      show decide (S.piecewise w p ∈ C) = h a b from decide_eq_decide.2 (by
        rw [show S.piecewise w p = T.piecewise (e b) a from funext fun j => by
          by_cases h1 : j ∈ S
          · by_cases h2 : j ∈ T <;> simp [w, h1, h2]
          · simp [h1, (hU j).resolve_left h1, hep b hi.1 j h1]])] at h2
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
  obtain ⟨c, hc⟩ : ∃ c, ∃ b, k c b ≠ b := by
    by_contra! H
    obtain ⟨u, -, hu, v, -, huv, hv⟩ := hC l
    rw [hk, H, decide_eq_true_iff] at hu hv
    rw [piecewise_congr (fun m hm => huv m (by rintro rfl; exact hl hm)) fun _ _ => rfl] at hu
    exact hv hu
  let r : Setoid ι := Setoid.ker (· ∈ T)
  have hr : r ≠ ⊤ := fun e => hj ((iff_of_eq (show r i j from e ▸ trivial)).1 hi.2)
  have glueF (y : Prop → ∀ i, X i) : h (glue (· ∈ T) y) = h (y False) :=
    hloc fun j hj => by simp [glue, hj]
  have glueT (y : Prop → ∀ i, X i) : τ (glue (· ∈ T) y) = τ (y True) :=
    hloc' fun j hj => by simp [glue, hj]
  rcases gate_of_commute (fun a => comm a c) hc with H | H | H
  · refine ⟨some true, r, hr, ?_⟩
    change SplitsS r (side true C)
    rw [side_true]
    refine splits_of_ker (· ∈ T) _ ⟨p, hp⟩ (fun _ _ e => Quotient.sound e) fun y hy => ?_
    have F x : x ∈ C ↔ h x true = true ∧ τ x = true := by rw [hh]; cases τ x <;> simp [H]
    rw [F, glueF, glueT]
    exact ⟨((F _).1 (hy _)).1, ((F _).1 (hy _)).2⟩
  · refine ⟨some false, r, hr, ?_⟩
    change SplitsS r (side false C)
    rw [side_false]
    refine splits_of_ker (· ∈ T) _ ⟨q, hq⟩ (fun _ _ e => Quotient.sound e) fun y hy => ?_
    have F x : x ∈ Cᶜ ↔ h x false = false ∧ τ x = false := by
      rw [Set.mem_compl_iff, hh]; cases τ x <;> simp [H]
    rw [F, glueF, glueT]
    exact ⟨((F _).1 (hy _)).1, ((F _).1 (hy _)).2⟩
  · refine ⟨none, r, hr, xorSplits_iff.2 fun m x x' z z' h1 h2 => ?_⟩
    have hrm n : r m n ↔ (m ∈ T ↔ n ∈ T) := eq_iff_iff
    simp only [hrm] at h1 h2
    have F x : x ∈ C ↔ (h x true = true ↔ τ x = true) := by
      rw [hh]; cases e : τ x <;> simp [H]
    rw [F, F, F, F]
    by_cases hm : m ∈ T
    · rw [hloc (x := x) (y := x') fun n hn => (h1 n (by simp [hm, hn])).1,
        hloc (x := z) (y := z') fun n hn => (h1 n (by simp [hm, hn])).2,
        hloc' (x := x) (y := z) fun n hn => (h2 n (by simp [hm, hn])).1,
        hloc' (x := x') (y := z') fun n hn => (h2 n (by simp [hm, hn])).2]
      tauto
    · rw [hloc (x := x) (y := z) fun n hn => (h2 n (by simp [hm, hn])).1,
        hloc (x := x') (y := z') fun n hn => (h2 n (by simp [hm, hn])).2,
        hloc' (x := x) (y := x') fun n hn => (h1 n (by simp [hm, hn])).1,
        hloc' (x := z) (y := z') fun n hn => (h1 n (by simp [hm, hn])).2]
      tauto

theorem isPartition_maximal [Finite ι] [Nontrivial ι] (hC : ∀ i, Equipped Set.univ C i)
    (h : ∀ g r, GateSplits g r C → r = ⊤) :
    Setoid.IsPartition {S | Maximal (fun S => S ≠ Set.univ ∧ (S.Subsingleton ∨ Through Bool S C)) S} := by
  have single (i : ι) : ({i} : Set ι) ≠ Set.univ ∧ (({i} : Set ι).Subsingleton ∨ Through Bool {i} C) :=
    ⟨Set.singleton_ne_univ i, .inl Set.subsingleton_singleton⟩
  refine ⟨fun h0 => ?_, fun i => ?_⟩
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    exact h0.2 (single i) (Set.empty_subset _) rfl
  · obtain ⟨S, hiS, hS⟩ := (Set.toFinite {S : Set ι | S ≠ Set.univ ∧
      (S.Subsingleton ∨ Through Bool S C)}).exists_le_maximal (single i)
    have hiS : i ∈ S := hiS rfl
    refine ⟨S, ⟨hS, hiS⟩, fun T ⟨hT, hiT⟩ => ?_⟩
    replace hT : Maximal (fun S => S ≠ Set.univ ∧ (S.Subsingleton ∨ Through Bool S C)) T := hT
    rcases hS.prop.2 with h1 | h1
    · exact (hS.eq_of_subset hT.prop fun j hj => h1 hj hiS ▸ hiT).symm
    rcases hT.prop.2 with h2 | h2
    · exact hT.eq_of_subset hS.prop fun j hj => h2 hj hiT ▸ hiS
    by_cases hU : S ∪ T = Set.univ
    · obtain ⟨g, r, hr, hg⟩ := exists_gate_of_cover hC h1 h2 ⟨i, hiS, hiT⟩ hS.prop.1 hT.prop.1 hU
      exact (hr (h g r hg)).elim
    · have hU := And.intro hU (Or.inr (a := (S ∪ T).Subsingleton) (h1.union h2 ⟨hiS, hiT⟩ (hC i)))
      exact (hT.eq_of_subset hU Set.subset_union_right).trans (hS.eq_of_subset hU Set.subset_union_left).symm

theorem sum_three_maximal : let C := {x : Fin 3 → ZMod 3 | ∑ i, x i ∈ ({0} : Set (ZMod 3))}
    (∀ i, Equipped Set.univ C i) ∧ (∀ g r, GateSplits g r C → r = ⊤) ∧
      ∀ S, Maximal (fun S => S ≠ Set.univ ∧ (S.Subsingleton ∨ Through (Fin 3) S C)) S ↔ ∃ i, S = {i}ᶜ := by
  intro C
  have hco (i : Fin 3) : ({i}ᶜ : Set (Fin 3)) ≠ Set.univ ∧
      (({i}ᶜ : Set (Fin 3)).Subsingleton ∨ Through (Fin 3) {i}ᶜ C) := by
    refine ⟨by simp, .inr ⟨fun x => ∑ j ∈ Finset.univ.erase i, x j, fun x y h => ?_, fun x y e h => ?_⟩⟩
    · exact Finset.sum_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj)
    · change ∑ j, x j ∈ ({0} : Set (ZMod 3)) ↔ ∑ j, y j ∈ ({0} : Set (ZMod 3))
      rw [← Finset.add_sum_erase _ x (Finset.mem_univ i), ← Finset.add_sum_erase _ y (Finset.mem_univ i),
        h i (by simp)]
      exact iff_of_eq (congrArg (fun s : ZMod 3 => y i + s ∈ ({0} : Set (ZMod 3))) e)
  refine ⟨fun i => ⟨0, trivial, by simp [C], Pi.single i 1, trivial, fun j hj => by simp [hj], by simp [C]⟩, ?_,
    fun S => ⟨fun hS => ?_, ?_⟩⟩
  · rintro (_ | g) r hr
    · by_contra hne
      have := xorSplits_sum (W := ({0} : Set (ZMod 3))) hne hr 0 1 1
      revert this
      simp only [Set.mem_singleton_iff]
      decide
    · exact prime_sum (W := ({0} : Set (ZMod 3))) ⟨0, rfl⟩ ⟨1, by simp⟩ g r hr
  · obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS.prop.1
    exact ⟨i, hS.eq_of_subset (hco i) fun j hj e => hi (e ▸ hj)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨hco i, fun T hT hiT j hj e => hT.1 (Set.eq_univ_of_forall fun l => ?_)⟩
    by_cases hl : l = i
    · exact hl ▸ e ▸ hj
    · exact hiT hl

end Cascade.Form.Splits.Closure
