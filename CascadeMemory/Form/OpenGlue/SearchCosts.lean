import Form.OpenGlue.Local
import Mathlib

/-!
# Comparisons made by the summary searches

`Form.summ` summarizes a piece at its ports and `Form.sRouteB` searches a list of summary entries.  `summC` and
`searchC` do the same (`summC_fst`, `searchC_fst`) and count the comparisons of leaves and of lengths they make.  A
membership test compares with every element of the list, so a count depends on the lists only through what they hold:
rearranging the entries searched leaves it unchanged (`searchC_perm`).  With `e` connections, `i` ports and bound `ℓ`, a
summary costs at most `2(ℓ+1)·i·e·(i+e)` comparisons, and a search of `n` entries at most `ℓ·n·(ℓ+|S|+|T|+2n)`.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.SearchCosts
open _root_.Form Cascade.TreeFamily

variable {α β : Type}

/-! ## Counted lists -/

theorem mapCount_snd (f : α → β × ℕ) (l : List α) : (mapCount f l).2 = (l.map fun x => (f x).2).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [mapCount, ih]

theorem filterCount_snd (f : α → Bool × ℕ) (l : List α) :
    (filterCount f l).2 = (l.map fun x => (f x).2).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [filterCount, ih]

/-- Whether `a` is in the list, comparing it with every element. -/
def memC (a : ℕ) (l : List ℕ) : Bool × ℕ :=
  let r := mapCount (fun b => (decide (a = b), 1)) l
  (r.1.any id, r.2)

/-- `List.dedup`, comparing each element with all later ones. -/
def dedupC : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | a :: l =>
    let m := memC a l
    let r := dedupC l
    (if m.1 then r.1 else a :: r.1, m.2 + r.2)

theorem memC_eq (a : ℕ) (l : List ℕ) : memC a l = (decide (a ∈ l), l.length) := by
  simp only [memC, mapCount_fst, mapCount_snd, List.any_map, Prod.mk.injEq]
  constructor
  · rw [Bool.eq_iff_iff]; simp
  · simp

theorem dedupC_eq (l : List ℕ) : dedupC l = (l.dedup, l.length.choose 2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dedupC, ih, memC_eq, List.length_cons, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    by_cases h : a ∈ l <;> simp [h]

/-! ## Summaries -/

/-- `Form.succs`, counted. -/
def succsC (E : List Edge) (X : List ℕ) : List ℕ × ℕ :=
  let r := filterCount (fun e => memC e.1 X) E
  let d := dedupC (r.1.map Prod.snd)
  (d.1, r.2 + d.2)

/-- `Form.hlTab`, counted. -/
def hlTabC (E : List Edge) (I : List ℕ) (p : ℕ) : ℕ → List (List ℕ) × ℕ
  | 0 => let s := succsC E [p]; ([s.1], s.2)
  | k + 1 =>
    let t := hlTabC E I p k
    let f := filterCount (fun v => let m := memC v I; (!m.1, m.2)) (t.1.getD k [])
    let s := succsC E f.1
    (t.1 ++ [s.1], t.2 + f.2 + s.2)

/-- `Form.summ`, counted. -/
def summC (E : List Edge) (I : List ℕ) (ℓ : ℕ) : List (ℕ × ℕ × ℕ) × ℕ :=
  let r := mapCount (fun p =>
    let t := hlTabC E I p ℓ
    let s := mapCount (fun k => let f := filterCount (memC · I) (t.1.getD k []); (f.1.map (p, ·, k + 1), f.2))
      (List.range ℓ)
    (s.1.flatten, t.2 + s.2)) I
  (r.1.flatten, r.2)

section
variable (E : List Edge) (I : List ℕ)

theorem succsC_fst (X : List ℕ) : (succsC E X).1 = succs E X := by
  simp [succsC, dedupC_eq, filterCount_fst, memC_eq, succs]

theorem hlTabC_fst (p k : ℕ) : (hlTabC E I p k).1 = hlTab E I p k := by
  induction k with
  | zero => simp [hlTabC, hlTab, succsC_fst]
  | succ k ih => simp [hlTabC, hlTab, succsC_fst, ih, filterCount_fst, memC_eq]

theorem summC_fst (ℓ : ℕ) : (summC E I ℓ).1 = summ E I ℓ := by
  simp [summC, summ, mapCount_fst, filterCount_fst, memC_eq, hlTabC_fst, List.flatMap_def]

theorem length_succs_le (X : List ℕ) : (succs E X).length ≤ E.length :=
  ((List.dedup_sublist _).length_le.trans (by simp)).trans (List.length_filter_le (fun e => decide (e.1 ∈ X)) E)

theorem length_layer_le (p k j : ℕ) : ((hlTab E I p k).getD j []).length ≤ E.length := by
  induction k with
  | zero => cases j <;> simp [hlTab, length_succs_le]
  | succ k ih =>
    simp only [hlTab]
    rcases lt_or_ge j (hlTab E I p k).length with h | h
    · rwa [List.getD_append _ _ _ _ h]
    · rw [List.getD_append_right _ _ _ _ h]
      cases j - (hlTab E I p k).length <;> simp [length_succs_le]

theorem filterMem_snd (g : Bool → Bool) (l : List ℕ) :
    (filterCount (fun v => (g (memC v I).1, (memC v I).2)) l).2 = l.length * I.length := by
  simp [filterCount_snd, memC_eq]

theorem succsC_snd_le (X : List ℕ) : (succsC E X).2 ≤ E.length * X.length + E.length ^ 2 := by
  have h : ((filterCount (fun e => memC e.1 X) E).1.map Prod.snd).length ≤ E.length := by
    simp [filterCount_fst, List.length_filter_le]
  simp only [succsC, dedupC_eq]
  refine Nat.add_le_add (by simp [filterCount_snd, memC_eq]) ((Nat.choose_le_choose 2 h).trans (Nat.choose_le_pow _ _))

theorem hlTabC_snd_le (p k : ℕ) :
    (hlTabC E I p k).2 ≤ (k + 1) * (E.length * (I.length + 2 * E.length)) := by
  induction k with
  | zero =>
    have := succsC_snd_le E [p]
    simp only [hlTabC, List.length_singleton] at this ⊢
    nlinarith [Nat.le_self_pow two_ne_zero E.length]
  | succ k ih =>
    have hl := length_layer_le E I p k k
    have h₁ := filterMem_snd I (!·) ((hlTab E I p k).getD k [])
    have h₂ := succsC_snd_le E (filterCount (fun v => (!(memC v I).1, (memC v I).2)) ((hlTab E I p k).getD k [])).1
    have h₃ : (filterCount (fun v => (!(memC v I).1, (memC v I).2)) ((hlTab E I p k).getD k [])).1.length ≤
        E.length := by
      rw [filterCount_fst]; exact (List.length_filter_le _ _).trans hl
    simp only [hlTabC, hlTabC_fst] at ih ⊢
    rw [h₁]
    nlinarith [Nat.mul_le_mul_right I.length hl, Nat.mul_le_mul_left E.length h₃]

theorem summC_snd_le (ℓ : ℕ) :
    (summC E I ℓ).2 ≤ 2 * (ℓ + 1) * (I.length * E.length * (I.length + E.length)) := by
  simp only [summC, mapCount_snd, hlTabC_fst]
  refine (List.sum_le_card_nsmul _ (2 * (ℓ + 1) * (E.length * (I.length + E.length))) ?_).trans
    (by simp only [List.length_map, smul_eq_mul]; exact le_of_eq (by ring))
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro p _
  have h : ((List.range ℓ).map fun k => (filterCount (memC · I) ((hlTab E I p ℓ).getD k [])).2).sum ≤
      ℓ * (E.length * I.length) := by
    refine (List.sum_le_card_nsmul _ (E.length * I.length) ?_).trans (by simp)
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro k _
    exact (filterMem_snd I id _).le.trans (Nat.mul_le_mul_right _ (length_layer_le E I p ℓ k))
  nlinarith [hlTabC_snd_le E I p ℓ]

theorem nodup_summ (hI : I.Nodup) (ℓ : ℕ) : (summ E I ℓ).Nodup := by
  have hl (p k j : ℕ) : ((hlTab E I p k).getD j []).Nodup := by
    induction k with
    | zero => cases j <;> simp [hlTab, succs, List.nodup_dedup]
    | succ k ih =>
      simp only [hlTab]
      rcases lt_or_ge j (hlTab E I p k).length with h | h
      · rwa [List.getD_append _ _ _ _ h]
      · rw [List.getD_append_right _ _ _ _ h]
        cases j - (hlTab E I p k).length <;> simp [succs, List.nodup_dedup]
  refine List.nodup_flatMap.2 ⟨fun p _ => List.nodup_flatMap.2 ⟨fun k _ => ?_, ?_⟩, ?_⟩
  · exact ((hl p ℓ k).filter _).map fun a b h => by simpa using h
  · refine List.nodup_range.imp fun {a b} hab x h₁ h₂ => ?_
    simp only [List.mem_map] at h₁ h₂
    obtain ⟨_, _, rfl⟩ := h₁
    obtain ⟨_, _, h⟩ := h₂
    simp only [Prod.mk.injEq] at h
    omega
  · refine hI.imp fun {a b} hab x h₁ h₂ => ?_
    simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    obtain ⟨_, _, _, _, h⟩ := h₂
    exact hab (Prod.mk.inj h).1.symm

end

/-! ## Searches -/

/-- `Form.bwNext`, counted: a comparison of lengths for every entry and layer, and a membership test where they agree.
-/
def layerC (L : List (ℕ × ℕ × ℕ)) (t : List (List ℕ)) (d : ℕ) : List ℕ × ℕ :=
  let r := mapCount (fun j =>
    let f := filterCount (fun x : ℕ × ℕ × ℕ => if x.2.2 + j = d + 1 then
      let m := memC x.2.1 (t.getD j []); (m.1, 1 + m.2) else (false, 1)) L
    (f.1.map (·.1), f.2)) (List.range (d + 1))
  let s := dedupC r.1.flatten
  (s.1, r.2 + s.2)

/-- `Form.bwTab`, counted. -/
def layersC (L : List (ℕ × ℕ × ℕ)) (T : List ℕ) : ℕ → List (List ℕ) × ℕ
  | 0 => ([T], 0)
  | d + 1 =>
    let t := layersC L T d
    let s := layerC L t.1 d
    (t.1 ++ [s.1], t.2 + s.2)

/-- `Form.sRouteB`, counted. -/
def searchC (L : List (ℕ × ℕ × ℕ)) (S T : List ℕ) (ℓ : ℕ) : Bool × ℕ :=
  let t := layersC L T ℓ
  let r := mapCount (fun i => let m := mapCount (memC · S) (t.1.getD (i + 1) []); (m.1.any id, m.2)) (List.range ℓ)
  (r.1.any id, t.2 + r.2)

section
variable (L : List (ℕ × ℕ × ℕ)) (S T : List ℕ)

theorem layerC_fst (t : List (List ℕ)) (d : ℕ) : (layerC L t d).1 = bwNext L t d := by
  simp only [layerC, dedupC_eq, mapCount_fst, filterCount_fst, bwNext, List.flatMap_def]
  congr 3; funext j; congr 1
  refine List.filter_congr fun x _ => ?_
  by_cases h : x.2.2 + j = d + 1 <;> simp [h, memC_eq]

theorem layersC_fst (d : ℕ) : (layersC L T d).1 = bwTab L T d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [layersC, bwTab, layerC_fst, ih]

theorem searchC_fst (ℓ : ℕ) : (searchC L S T ℓ).1 = sRouteB L S T ℓ := by
  simp [searchC, sRouteB, mapCount_fst, layersC_fst, memC_eq, List.any_map]

private theorem sum_diag_le (a : ℕ → ℕ) (M n m : ℕ) (ha : ∀ j, a j ≤ M) :
    ((List.range m).map fun j => (L.map fun x => if x.2.2 + j = n then a j else 0).sum).sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h : ((List.range m).map fun j => if x.2.2 + j = n then a j else 0).sum ≤ M := by
      change (∑ j ∈ Finset.range m, if x.2.2 + j = n then a j else 0) ≤ M
      by_cases hx : x.2.2 ≤ n
      · have (j : ℕ) : x.2.2 + j = n ↔ j = n - x.2.2 := by omega
        simp only [this, Finset.sum_ite_eq']
        split <;> simp [ha]
      · rw [Finset.sum_eq_zero fun j _ => if_neg (by omega)]; omega
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, List.length_cons]
    nlinarith

private theorem length_next_le (t : List (List ℕ)) (d : ℕ) : ((List.range (d + 1)).flatMap fun j =>
    (L.filter fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ t.getD j [])).map (·.1)).length ≤ L.length := by
  rw [List.length_flatMap]
  refine (List.sum_le_sum fun j _ => ?_).trans ((sum_diag_le L (fun _ => 1) 1 (d + 1) (d + 1) fun _ => le_rfl).trans
    (mul_one _).le)
  rw [List.length_map]
  generalize t.getD j [] = q
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : x.2.2 + j = d + 1 <;> by_cases h' : x.2.1 ∈ q <;> simp [h, h'] at ih ⊢ <;> omega

theorem length_bwNext_le (t : List (List ℕ)) (d : ℕ) : (bwNext L t d).length ≤ L.length :=
  (List.dedup_sublist _).length_le.trans (length_next_le L t d)

theorem length_bwTab_le (d j : ℕ) : ((bwTab L T d).getD j []).length ≤ T.length + L.length := by
  induction d with
  | zero => cases j <;> simp [bwTab]
  | succ d ih =>
    simp only [bwTab]
    rcases lt_or_ge j (bwTab L T d).length with h | h
    · rwa [List.getD_append _ _ _ _ h]
    · rw [List.getD_append_right _ _ _ _ h]
      have := length_bwNext_le L (bwTab L T d) d
      cases j - (bwTab L T d).length <;> simp; omega

private theorem flatten_layer (t : List (List ℕ)) (d : ℕ) : (mapCount (fun j =>
    let f := filterCount (fun x : ℕ × ℕ × ℕ => if x.2.2 + j = d + 1 then
      let m := memC x.2.1 (t.getD j []); (m.1, 1 + m.2) else (false, 1)) L
    (f.1.map (·.1), f.2)) (List.range (d + 1))).1.flatten = (List.range (d + 1)).flatMap fun j =>
      (L.filter fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ t.getD j [])).map (·.1) := by
  simp only [mapCount_fst, filterCount_fst, List.flatMap_def]
  congr 2; funext j; congr 1
  refine List.filter_congr fun x _ => ?_
  by_cases h : x.2.2 + j = d + 1 <;> simp [h, memC_eq]

theorem layerC_snd (t : List (List ℕ)) (d : ℕ) : (layerC L t d).2 = (d + 1) * L.length +
    ((List.range (d + 1)).map fun j => (L.map fun x => if x.2.2 + j = d + 1 then (t.getD j []).length else 0).sum).sum +
    ((List.range (d + 1)).flatMap fun j =>
      (L.filter fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ t.getD j [])).map (·.1)).length.choose 2 := by
  have e (x : ℕ × ℕ × ℕ) (j : ℕ) : (if x.2.2 + j = d + 1 then ((memC x.2.1 (t.getD j [])).1,
      1 + (memC x.2.1 (t.getD j [])).2) else (false, 1)).2 =
      1 + if x.2.2 + j = d + 1 then (t.getD j []).length else 0 := by split <;> simp [memC_eq]
  simp only [layerC, dedupC_eq, flatten_layer]
  simp only [mapCount_snd, filterCount_snd, e, List.sum_map_add]
  simp

theorem layerC_snd_le (t : List (List ℕ)) (d M : ℕ) (h : ∀ j, (t.getD j []).length ≤ M) :
    (layerC L t d).2 ≤ L.length * (d + 1 + M + L.length) := by
  have h₁ := sum_diag_le L (fun j => (t.getD j []).length) M (d + 1) (d + 1) h
  have h₂ := (Nat.choose_le_choose 2 (length_next_le L t d)).trans (Nat.choose_le_pow _ _)
  rw [layerC_snd]
  nlinarith

theorem searchC_snd_le (ℓ : ℕ) :
    (searchC L S T ℓ).2 ≤ ℓ * (L.length * (ℓ + S.length + T.length + 2 * L.length)) := by
  have h₁ (d : ℕ) (hd : d ≤ ℓ) : (layersC L T d).2 ≤ d * (L.length * (ℓ + T.length + 2 * L.length)) := by
    induction d with
    | zero => simp [layersC]
    | succ d ih =>
      have := layerC_snd_le L (bwTab L T d) d _ (length_bwTab_le L T d)
      have h' := Nat.mul_le_mul_left L.length hd
      simp only [layersC, layersC_fst]
      nlinarith [ih (by omega)]
  have h₂ : ((List.range ℓ).map fun i => (mapCount (memC · S) ((bwTab L T ℓ).getD (i + 1) [])).2).sum ≤
      ℓ * (L.length * S.length) := by
    refine (List.sum_le_card_nsmul _ (L.length * S.length) ?_).trans (by simp)
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mapCount_snd, memC_eq]
    intro i _
    have h (d j : ℕ) : ((bwTab L T d).getD (j + 1) []).length ≤ L.length := by
      induction d with
      | zero => simp [bwTab]
      | succ d ih =>
        simp only [bwTab]
        rcases lt_or_ge (j + 1) (bwTab L T d).length with h | h
        · rwa [List.getD_append _ _ _ _ h]
        · rw [List.getD_append_right _ _ _ _ h]
          have := length_bwNext_le L (bwTab L T d) d
          cases j + 1 - (bwTab L T d).length <;> simp; omega
    simpa using Nat.mul_le_mul_right S.length (h ℓ i)
  have := h₁ ℓ le_rfl
  simp only [searchC, layersC_fst, mapCount_snd] at h₂ ⊢
  nlinarith

variable {L} in
theorem searchC_perm {L' : List (ℕ × ℕ × ℕ)} (h : L.Perm L') (ℓ : ℕ) : searchC L S T ℓ = searchC L' S T ℓ := by
  have next (t t' : List (List ℕ)) (ht : ∀ j, (t.getD j []).Perm (t'.getD j [])) (d : ℕ) :
      (bwNext L t d).Perm (bwNext L' t' d) ∧ (layerC L t d).2 = (layerC L' t' d).2 := by
    have hp : ((List.range (d + 1)).flatMap fun j =>
        (L.filter fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ t.getD j [])).map (·.1)).Perm
        ((List.range (d + 1)).flatMap fun j =>
        (L'.filter fun x => x.2.2 + j == d + 1 && decide (x.2.1 ∈ t'.getD j [])).map (·.1)) := by
      refine List.Perm.flatMap_left _ fun j _ => List.Perm.map _ ?_
      simp only [(ht j).mem_iff]
      exact h.filter _
    refine ⟨hp.dedup, ?_⟩
    simp only [layerC_snd, hp.length_eq, h.length_eq, (ht _).length_eq, (h.map _).sum_eq]
  have tab (d : ℕ) : (bwTab L T d).length = (bwTab L' T d).length ∧
      (∀ j, ((bwTab L T d).getD j []).Perm ((bwTab L' T d).getD j [])) ∧ (layersC L T d).2 = (layersC L' T d).2 := by
    induction d with
    | zero => exact ⟨rfl, fun _ => .refl _, rfl⟩
    | succ d ih =>
      have hn := next _ _ ih.2.1 d
      refine ⟨by simp [bwTab, ih.1], fun j => ?_, by simp only [layersC, layersC_fst, ih.2.2, hn.2]⟩
      simp only [bwTab]
      rcases lt_or_ge j (bwTab L T d).length with h | h
      · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (ih.1 ▸ h)]; exact ih.2.1 j
      · rw [List.getD_append_right _ _ _ _ h, List.getD_append_right _ _ _ _ (ih.1 ▸ h), ih.1]
        cases j - (bwTab L' T d).length <;> simp [hn.1]
  refine Prod.ext ?_ ?_
  · rw [searchC_fst, searchC_fst, Bool.eq_iff_iff, sRouteB_iff, sRouteB_iff]
    exact SRoute.congr fun _ => h.mem_iff
  · simp only [searchC, mapCount_snd, layersC_fst, memC_eq, (tab ℓ).2.2, ((tab ℓ).2.1 _).map _ |>.sum_eq]
end

end Cascade.Form.OpenGlue.SearchCosts
