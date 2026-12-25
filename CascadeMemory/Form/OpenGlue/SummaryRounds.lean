import CascadeMemory.FinHigraph.Descendants.Cyclic
import Form.Assemble

/-!
# Interface summaries need no more rounds than there are targets

`Form.summ` lists every length up to its bound of a walk between interface leaves that avoids the interface in between.
Built only up to the number of distinct targets of connections, it answers every route question as it did, alone or
beside other entries such as the summary of another piece (`sRoute_summ_min`).  It is not the same list: a loop outside
the interface gives entries of every length (`summ_min_ne`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue

open _root_.Form

variable {E : List Edge} {I : List ℕ}

theorem exists_hwalk_le {k p q : ℕ} (h : HWalk E I k p q) :
    ∃ j ≤ (E.map Prod.snd).toFinset.card, HWalk E I j p q := by
  have last {j x} : HWalk E I (j + 1) p x ↔ (j = 0 ∧ (p, x) ∈ E) ∨ ∃ i y, j = i + 1 ∧ HWalk E I (i + 1) p y ∧ y ∉ I ∧
      (y, x) ∈ E := by
    rw [← mem_hl]
    cases j <;> simp [hl, mem_succs, mem_hl, and_assoc]
  have tgt {j x} (h : HWalk E I (j + 1) p x) : x ∈ (E.map Prod.snd).toFinset := by
    rw [List.mem_toFinset]
    obtain ⟨-, h⟩ | ⟨_, _, -, -, -, h⟩ := last.1 h <;> exact List.mem_map_of_mem (f := Prod.snd) h
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := h.pos; omega⟩
  refine FinHigraph.Descendants.fuel_of_card_le (V := (E.map Prod.snd).toFinset)
    (f := fun k x => ∃ j ≤ k, HWalk E I j p x) (base := fun x => (p, x.1) ∈ E)
    (r := fun x y => y.1 ∉ I ∧ (y.1, x.1) ∈ E) (x := ⟨q, tgt h⟩) ?_ (fun k x => ⟨?_, ?_⟩) ⟨_, le_rfl, h⟩ (by simp)
  · rintro x ⟨j, hj, h⟩
    have := h.pos; omega
  · rintro ⟨_ | j, hj, h⟩
    · have := h.pos; omega
    · obtain ⟨-, h⟩ | ⟨i, y, rfl, h, hy⟩ := last.1 h
      exacts [.inl h, .inr ⟨⟨y, tgt h⟩, hy, _, by omega, h⟩]
  · rintro (h | ⟨y, ⟨hy, hr⟩, j, hj, h⟩)
    exacts [⟨1, by omega, .edge h⟩, ⟨j + 1, by omega, h.snoc hy hr⟩]

theorem sRoute_of_shorter {L L' : List (ℕ × ℕ × ℕ)}
    (h : ∀ p q w, (p, q, w) ∈ L → 1 ≤ w → ∃ w' ≤ w, 1 ≤ w' ∧ (p, q, w') ∈ L') {S T : List ℕ} {ℓ : ℕ} :
    SRoute L S T ℓ → SRoute L' S T ℓ := by
  rintro ⟨s, hs, t, ht, k, h1, h2, w⟩
  suffices ∃ k' ≤ k, (1 ≤ k → 1 ≤ k') ∧ SWalk L' k' s t from
    let ⟨k', hk, h0, w⟩ := this; ⟨s, hs, t, ht, k', h0 h1, hk.trans h2, w⟩
  clear h1 h2 hs ht
  induction w with
  | nil p => exact ⟨0, le_rfl, by simp, .nil p⟩
  | cons hx hw _ ih =>
    obtain ⟨w', h1, h2, h3⟩ := h _ _ _ hx hw
    obtain ⟨k', h4, -, w⟩ := ih
    exact ⟨w' + k', by omega, fun _ => by omega, .cons h3 h2 w⟩

theorem sRoute_summ_min (L : List (ℕ × ℕ × ℕ)) (S T : List ℕ) (ℓ ℓ' : ℕ) :
    SRoute (L ++ summ E I (min ℓ (E.map Prod.snd).toFinset.card)) S T ℓ' ↔ SRoute (L ++ summ E I ℓ) S T ℓ' := by
  constructor <;> refine sRoute_of_shorter fun p q w h h1 => ?_ <;> rcases List.mem_append.1 h with h | h
  · exact ⟨w, le_rfl, h1, List.mem_append_left _ h⟩
  · obtain ⟨hp, hq, -, h2, h⟩ := mem_summ.1 h
    exact ⟨w, le_rfl, h1, List.mem_append_right _ (mem_summ.2 ⟨hp, hq, h1, by omega, h⟩)⟩
  · exact ⟨w, le_rfl, h1, List.mem_append_left _ h⟩
  · obtain ⟨hp, hq, -, h2, h⟩ := mem_summ.1 h
    obtain ⟨j, hj, h'⟩ := exists_hwalk_le h
    rcases le_total w j with hw | hw
    · exact ⟨w, le_rfl, h1, List.mem_append_right _ (mem_summ.2 ⟨hp, hq, h1, by omega, h⟩)⟩
    · exact ⟨j, hw, h'.pos, List.mem_append_right _ (mem_summ.2 ⟨hp, hq, h'.pos, by omega, h'⟩)⟩

theorem summ_min_ne : let E := [(0, 1), (1, 1), (1, 0)]
    (E.map Prod.snd).toFinset.card = 2 ∧ summ E [0] 2 = [(0, 0, 2)] ∧ summ E [0] 3 = [(0, 0, 2), (0, 0, 3)] := by
  decide

end Cascade.Form.OpenGlue
