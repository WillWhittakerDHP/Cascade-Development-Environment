import CascadeMemory.DescriptionCount.Intervals.ConstraintShapes
import CascadeMemory.DescriptionCount.Intervals.RealizableVectors

/-!
# Which sets of vectors an input realizes

On a free family that passes the guard, over an acyclic organization and for a unary formula, `countLo` and `countHi`
count the coordinates that every realized vector, or some realized vector, makes `true` (`countLo_countHi_eq_card`).
For a formula relating two descriptions, the realizable set of a free family over an acyclic organization need not be
flip-connected, although the counts are gap-free (`coref_not_flipConnected`).  Constraints alone can cut out any set of
vectors (`exists_constraints_realizable`).  So under constraints the counts can be gap-free without a flip-connected set
(`gapfree_not_flipConnected`), and a flip-connected set need not be graft-closed (`flipConnected_not_graftClosed`).
Even for a flip-connected set the endpoints of the count need not be
coordinatewise: in `endpoints_not_coordinatewise` each description can be in Gas and can fail to be, and the least
count is `1`.
The shape `{00, 01, 11}` (`Cascade.Support.Relevance.Limits.DD`) is flip-connected but settable at neither value
(`chain_not_settable`); imposed both ways round it leaves `{00, 11}` (`imposed_chain_diagonal`).
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount.Intervals.Realizable

open _root_.Cascade _root_.Cascade.Answer _root_.Cascade.DescriptionCount
open _root_.Cascade.DescriptionCount.Examples
open _root_.Cascade.Support.Relevance (GraftClosed)
open _root_.Cascade.Support.Relevance.Limits (DD)

/-! ## Free families -/

theorem coref_not_flipConnected : ∃ (I : Input) (φ : Fml), freeFamily I = true ∧ I.org.H.acyclicCheck = true ∧
    uf φ = false ∧ (∀ k, PossibleCount I φ k ↔ k = 2) ∧ ¬ FlipConnected (realizable I φ) := by
  let I : Input := ⟨3, [[some 0, some 1], [some 0], [some 1]], heaterOrg, [], [], [], []⟩
  let φ : Fml := .coref (.v 0) (.d 0)
  have hf : freeFamily I = true := by decide
  have val : ∀ W, Admissible I W → satVec I φ W = ![true, true, false] ∧ W.ref 0 = some 0 ∨
      satVec I φ W = ![true, false, true] ∧ W.ref 0 = some 1 := by
    intro W hW
    have h0 : W.ref 0 = some 0 ∨ W.ref 0 = some 1 := by simpa [Input.candOf, I] using hW.dom 0
    have h1 : W.ref 1 = some 0 := by simpa [Input.candOf, I] using hW.dom 1
    have h2 : W.ref 2 = some 1 := by simpa [Input.candOf, I] using hW.dom 2
    refine h0.imp (fun h0 => ⟨funext fun x => ?_, h0⟩) (fun h0 => ⟨funext fun x => ?_, h0⟩) <;>
      fin_cases x <;> simp [satVec, φ, fsem, Tm.eval, h0, h1, h2]
  have adm : ∀ b < 2, ∃ W, Admissible I W ∧ W.ref 0 = some b := by
    intro b hb
    refine ⟨⟨fun d => if d = 0 then some b else if d = 1 then some 0 else if d = 2 then some 1 else none,
      fun _ => true, fun _ _ => false⟩, (admissible_freeFamily_iff hf _).2 ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, rfl⟩
    match d with
    | 0 => interval_cases b <;> decide
    | 1 | 2 => simp [Input.candOf, I]
    | d + 3 => simp [Input.candOf, I]
  have wt2 : ∀ v ∈ realizable I φ, wt v = 2 := by
    rintro _ ⟨U, hU, rfl⟩
    rcases val U hU with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide
  obtain ⟨V, hV, eV⟩ := adm 0 (by decide)
  obtain ⟨W, hW, eW⟩ := adm 1 (by decide)
  refine ⟨I, φ, hf, by decide, by decide, fun k => ?_, fun h => ?_⟩
  · rw [possibleCount_iff_mem_image]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ wt2 v hv, fun e => e ▸ ⟨_, ⟨V, hV, rfl⟩, wt2 _ ⟨V, hV, rfl⟩⟩⟩
  have := subsingleton_of_flipConnected_of_wt_const _ 2 wt2 h _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩
  rcases val V hV with ⟨e, -⟩ | ⟨-, e⟩
  · rcases val W hW with ⟨-, e'⟩ | ⟨e', -⟩
    · simp [eW] at e'
    · rw [e, e'] at this; exact absurd this (by decide)
  · simp [eV] at e

open Classical in
theorem countLo_countHi_eq_card {I : Input} {φ : Fml} (hf : freeFamily I = true) (hg : globalGuard I = true)
    (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) :
    countLo I φ = (Finset.univ.filter fun x => ∀ v ∈ realizable I φ, v x = true).card ∧
      countHi I φ = (Finset.univ.filter fun x => ∃ v ∈ realizable I φ, v x = true).card := by
  have ex : ∀ (x : Fin I.nDesc), ∀ c ∈ I.candOf x, ∃ v ∈ realizable I φ, v x = uev I.org c φ := by
    intro x c hx
    have : ∀ d, ∃ r, r ∈ I.candOf d := fun d => by
      by_cases hd : d < I.nDesc
      · simpa [Input.candOf, hd] using List.exists_mem_of_ne_nil _ (globalGuard_spec hg d hd)
      · simp [Input.candOf, hd]
    choose r hr using this
    refine ⟨_, ⟨⟨Function.update r x c, fun _ => true, fun _ _ => false⟩, (admissible_freeFamily_iff hf _).2
      ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, rfl⟩, by simp [satVec_eq_uev hc hu]⟩
    by_cases hd : d = x
    · subst hd; simpa using hx
    · simpa [hd] using hr d
  have mem : ∀ (x : Fin I.nDesc), ∀ v ∈ realizable I φ, ∃ c ∈ I.candOf x, v x = uev I.org c φ := by
    rintro x _ ⟨W, hW, rfl⟩
    exact ⟨_, hW.dom x, satVec_eq_uev hc hu W x⟩
  have cnt : ∀ p : ℕ → Bool, cntR p I.nDesc = (Finset.univ.filter fun x : Fin I.nDesc => p x = true).card := by
    intro p
    rw [cntR_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => if p i = true then 1 else 0), Finset.card_filter]
  constructor
  · rw [countLo, cnt]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true]
    exact ⟨fun h v hv => by obtain ⟨c, hc, e⟩ := mem x v hv; rw [e, h c hc],
      fun h c hc => by obtain ⟨v, hv, e⟩ := ex x c hc; rw [← e, h v hv]⟩
  · rw [countHi, cnt]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true]
    exact ⟨fun ⟨c, hc, h⟩ => by obtain ⟨v, hv, e⟩ := ex x c hc; exact ⟨v, hv, e.trans h⟩,
      fun ⟨v, hv, h⟩ => by obtain ⟨c, hc, e⟩ := mem x v hv; exact ⟨c, hc, e ▸ h⟩⟩

/-! ## The shape `{00, 01, 11}` -/

theorem chain_not_settable (b : Bool) : ¬ Settable b DD := by
  simp only [Settable, DD, Set.mem_setOf_eq]
  revert b; decide

theorem imposed_chain_diagonal : Imposed {⟨2, DD⟩} ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) := by
  have e : ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) =
      {v | v ∘ (id : Fin 2 → Fin 2) ∈ DD} ∩ {v | v ∘ Equiv.swap (0 : Fin 2) 1 ∈ DD} := by
    ext v
    simp only [DD, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert v; decide
  rw [e]
  exact .inter (.one (r := ⟨2, DD⟩) rfl id) (.one (r := ⟨2, DD⟩) rfl (Equiv.swap 0 1))

/-! ## Constraints -/

/-- `n` descriptions, each the Gas bearer or nothing, under constraints `cs`. -/
def gasOrNone (n : ℕ) (cs : List Fml) : Input :=
  ⟨n, List.replicate n [some 0, none], heaterOrg, [], [], cs, []⟩

theorem exists_constraints_realizable {n : ℕ} (S : Set (Fin n → Bool)) :
    ∃ cs, realizable (gasOrNone n cs) inGas = S := by
  classical
  let lit (u : Fin n → Bool) (x : Fin n) : Fml := if u x then .not (.denotes (.d x)) else .denotes (.d x)
  let clause (u : Fin n → Bool) : Fml := (List.finRange n).foldr (fun x p => .or (lit u x) p) .ff
  let cs := (Finset.univ.filter (· ∉ S)).toList.map clause
  have sem : ∀ (W : World) u, fsem (gasOrNone n cs) W [] [] (clause u) ↔ ∃ x : Fin n, (W.ref x).isSome ≠ u x := by
    intro W u
    suffices ∀ l : List (Fin n), fsem (gasOrNone n cs) W [] [] (l.foldr (fun x p => .or (lit u x) p) .ff) ↔
        ∃ x ∈ l, (W.ref x).isSome ≠ u x by simpa using this (List.finRange n)
    intro l
    induction l with
    | nil => simp [fsem]
    | cons x l ih =>
      simp only [List.foldr_cons, fsem, ih, List.exists_mem_cons_iff]
      refine or_congr ?_ .rfl
      cases hx : u x <;> cases hW : W.ref x <;> simp [lit, hx, fsem, Tm.eval, hW]
  have cand : ∀ d, (gasOrNone n cs).candOf d = if d < n then [some 0, none] else [none] := by
    intro d; by_cases hd : d < n <;> simp [Input.candOf, gasOrNone, hd]
  have vec : ∀ W, (∀ d, W.ref d ∈ (gasOrNone n cs).candOf d) →
      satVec (gasOrNone n cs) inGas W = fun x : Fin n => (W.ref x).isSome := by
    intro W h
    funext x
    rw [satVec_eq_uev (I := gasOrNone n cs) (show heaterOrg.H.acyclicCheck = true by decide) uf_inGas]
    have := h x
    rw [cand, if_pos (show x.1 < n from x.2)] at this
    change uev heaterOrg (W.ref x) inGas = _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> rw [e] <;> decide
  refine ⟨cs, Set.ext fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨W, hW, rfl⟩
    rw [vec W hW.dom]
    by_contra h
    obtain ⟨x, hx⟩ := (sem W _).1 (hW.cons (clause fun x => (W.ref x).isSome) (List.mem_map_of_mem
      (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))))
    exact hx rfl
  · let W : World := ⟨fun d => if h : d < n then (if v ⟨d, h⟩ then some 0 else none) else none, fun _ => true,
      fun _ _ => false⟩
    have hW : ∀ x : Fin n, (W.ref x).isSome = v x := fun x => by
      cases h : v x <;> simp only [W, x.2, dite_true] <;> (erw [h]; rfl)
    have dom : ∀ d, W.ref d ∈ (gasOrNone n cs).candOf d := fun d => by
      rw [cand]; by_cases hd : d < n
      · cases h : v ⟨d, hd⟩ <;> simp [W, hd, h]
      · simp [W, hd]
    refine ⟨W, ⟨dom, fun _ _ _ _ => rfl, fun c hc => ?_, fun _ h => by simp [gasOrNone] at h⟩, by
      rw [vec W dom]; exact funext hW⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    refine (sem W u).2 ?_
    by_contra h
    push Not at h
    exact (by simpa using hu : u ∉ S) ((funext fun x => (h x).symm.trans (hW x) : u = v) ▸ hv)

theorem gapfree_not_flipConnected : ∃ cs, (∀ k, PossibleCount (gasOrNone 2 cs) inGas k ↔ k = 1) ∧
    ¬ FlipConnected (realizable (gasOrNone 2 cs) inGas) := by
  obtain ⟨cs, h⟩ := exists_constraints_realizable antiDiag
  refine ⟨cs, fun k => ?_, h ▸ antiDiag_not_flipConnected⟩
  rw [possibleCount_iff_mem_image, h]
  exact Set.ext_iff.1 antiDiag_image k

theorem flipConnected_not_graftClosed : ∃ cs, (∀ k, PossibleCount (gasOrNone 2 cs) inGas k ↔ k ≤ 2) ∧
    FlipConnected (realizable (gasOrNone 2 cs) inGas) ∧ ¬ GraftClosed (realizable (gasOrNone 2 cs) inGas) := by
  obtain ⟨cs, h⟩ := exists_constraints_realizable DD
  refine ⟨cs, fun k => ?_, h ▸ Support.Relevance.Limits.directlyJoined.flipConnected,
    h ▸ Support.Relevance.Limits.not_graftClosed⟩
  rw [possibleCount_iff_mem_image, h]
  constructor
  · rintro ⟨v, -, rfl⟩; exact (by decide : ∀ v : Fin 2 → Bool, wt v ≤ 2) v
  · intro hk; interval_cases k
    exacts [⟨![false, false], id, rfl⟩, ⟨![false, true], fun _ => rfl, rfl⟩,
      ⟨![true, true], fun _ => rfl, rfl⟩]

theorem endpoints_not_coordinatewise : ∃ cs, FlipConnected (realizable (gasOrNone 2 cs) inGas) ∧
    (∀ (i : Fin 2) (c : Bool), ∃ v ∈ realizable (gasOrNone 2 cs) inGas, v i = c) ∧
    ∀ k, PossibleCount (gasOrNone 2 cs) inGas k ↔ 1 ≤ k ∧ k ≤ 2 := by
  obtain ⟨cs, h⟩ := exists_constraints_realizable {v : Fin 2 → Bool | v 0 = true ∨ v 1 = true}
  have hS : Settable true {v : Fin 2 → Bool | v 0 = true ∨ v 1 = true} := by
    simp only [Settable, Set.mem_setOf_eq]; decide
  refine ⟨cs, h ▸ hS.flipConnected, fun i c => ?_, fun k => ?_⟩
  · have : ∀ (i : Fin 2) (c : Bool), ∃ v : Fin 2 → Bool, (v 0 = true ∨ v 1 = true) ∧ v i = c := by decide
    rw [h]; exact this i c
  · rw [possibleCount_iff_mem_image, h]
    constructor
    · have : ∀ v : Fin 2 → Bool, (v 0 = true ∨ v 1 = true) → 1 ≤ wt v ∧ wt v ≤ 2 := by decide
      rintro ⟨v, hv, rfl⟩; exact this v hv
    · rintro ⟨h1, h2⟩; interval_cases k
      exacts [⟨![true, false], .inl rfl, rfl⟩, ⟨![true, true], .inl rfl, rfl⟩]

end Cascade.DescriptionCount.Intervals.Realizable
