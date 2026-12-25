import CascadeMemory.Language.Definability.FiniteTables
import Cascade.Language.Locality
import Organization.Language.Incidence
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Being joined by a chain of overlapping wholes is not first-order

Maps of incidences carry chains of overlapping wholes to such chains (`chain_preserved`).  But no positive existential
formula says, even of finite incidences only, that a chain joins two wholes, since such a formula reads a bounded number
of participants (`chain_not_posEx_finite`); and no first-order formula says it of all incidences, finite or infinite
(`chain_not_definable`).  So a relation preserved by homomorphisms need not be definable.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence

open Relation Filter Cascade.Language _root_.Organization.Language _root_.Organization.Incidence

theorem chain_preserved {M W M' W' : Type} {I : M → W → Prop} {J : M' → W' → Prop} (h : IncHom I J) {w w' : W}
    (hw : TransGen (ShareM I) w w') : TransGen (ShareM J) (h.onWholes w) (h.onWholes w') :=
  TransGen.lift h.onWholes (fun _ _ => h.shareM) _ _ hw

theorem chain_not_posEx_finite : ¬ ∃ φ : Formula incSig, φ.PosEx ∧ ∀ (M W : Type) [Finite M] [Finite W]
    (I : M → W → Prop) (w w' : W), sat (incInterp I) (wholes w w') φ ↔ TransGen (ShareM I) w w' := by
  rintro ⟨φ, hφ, h⟩
  let I : Fin (φ.exCount + 1) → Fin (φ.exCount + 2) → Prop := fun m w => w = m.castSucc ∨ w = m.succ
  have chain (n : Fin (φ.exCount + 2)) : TransGen (ShareM I) 0 n := by
    induction n using Fin.induction with
    | zero => exact .single ⟨0, .inl rfl, .inl rfl⟩
    | succ n ih => exact ih.tail ⟨n, .inl rfl, .inr rfl⟩
  obtain ⟨S, hS, hs⟩ := posEx_local φ _ hφ ((h _ _ I 0 (Fin.last _)).2 (chain _))
  obtain ⟨m, hm⟩ : ∃ m, Sum.inl m ∉ S := by
    by_contra! hn
    have := Finset.card_le_card (s := Finset.univ.map .inl) (t := S.toFinset) fun e he => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_map.1 he
      exact List.mem_toFinset.2 (hn m)
    have := this.trans S.toFinset_card_le
    simp at this
    omega
  let J : Fin (φ.exCount + 1) → Fin (φ.exCount + 2) → Prop := fun m' w => I m' w ∧ m' ≠ m
  let f : Hom ((incInterp I).restrict ((incInterp I).witnessed S (wholes 0 (Fin.last _)))) (incInterp J) :=
    { toFun := id
      dom := fun _ _ he => he.1
      const := fun _ _ => id
      holds := fun _ es he => match es, he with
        | [.inl m', .inr w], ⟨h1, h2⟩ => ⟨h1, fun e => by
          subst e
          rcases h2 _ (.head _) with h | ⟨x, hx⟩ | ⟨c, hc⟩
          · exact hm h
          · simp only [wholes] at hx; split_ifs at hx <;> cases hx
          · cases hc⟩ }
  have hJ := (h _ _ J 0 (Fin.last _)).1 (mapAssign_id (wholes _ _) ▸ f.sat_of_posEx φ _ hφ hs)
  have step {u v} (hu : u ≤ m.castSucc) : ShareM J u v → v ≤ m.castSucc := by
    rintro ⟨a, ⟨h1, ha⟩, h2, -⟩
    simp only [I, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
    omega
  have all (w) (hw : TransGen (ShareM J) 0 w) : w ≤ m.castSucc := by
    induction hw with
    | single h => exact step (Fin.zero_le _) h
    | tail _ h ih => exact step ih h
  have := all _ hJ
  simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc] at this
  omega

theorem chain_not_definable : ¬ ∃ φ : Formula incSig, ∀ (M W : Type) (I : M → W → Prop) (w w' : W),
    sat (incInterp I) (wholes w w') φ ↔ TransGen (ShareM I) w w' := by
  rintro ⟨φ, hφ⟩
  -- participant `n` belongs to the wholes `n` and `n + 1`; in an ultrapower no chain joins whole `0` to the diagonal
  let I : ℕ → ℕ → Prop := fun m w => w = m ∨ w = m + 1
  let U : Ultrafilter ℕ := .of atTop
  let K := Interp.reducedProduct (U : Filter ℕ) fun _ => incInterp I
  let MU := {g // g ∈ K.dom IncSort.participant}
  let WU := {g // g ∈ K.dom IncSort.whole}
  let J : MU → WU → Prop := fun m w => K.holds IncRel.inc [m.1, w.1]
  have disj (m : MU) (w : WU) : m.1 ≠ w.1 := fun e => by
    obtain ⟨i, ⟨a, ha⟩, b, hb⟩ := (m.2.and (e ▸ w.2)).exists
    exact Sum.inl_ne_inr (ha.trans hb.symm)
  have holds {gs} (h : K.holds IncRel.inc gs) : ∃ (m : MU) (w : WU), gs = [m.1, w.1] := by
    have bad {p : Prop} (h : ∀ᶠ _ in (U : Filter ℕ), False) : p := h.exists.elim fun _ => False.elim
    rcases gs with _ | ⟨g, _ | ⟨g', _ | ⟨_, _⟩⟩⟩
    · exact bad h
    · exact bad (Eventually.mono h fun i hi => by simp [incInterp, incHolds] at hi)
    rotate_left
    · exact bad (Eventually.mono h fun i hi => by simp [incInterp, incHolds] at hi)
    refine ⟨⟨g, Eventually.mono h fun i hi => ?_⟩, ⟨g', Eventually.mono h fun i hi => ?_⟩, rfl⟩ <;>
      simp only [incInterp, List.map_cons, List.map_nil] at hi ⊢ <;>
      revert hi <;> cases g.out i <;> cases g'.out i <;> simp [incHolds]
  let e : MU ⊕ WU ≃ (U : Filter ℕ).Germ (ℕ ⊕ ℕ) := .ofBijective (Sum.elim Subtype.val Subtype.val)
    ⟨Subtype.val_injective.sumElim Subtype.val_injective disj, fun g => by
      have : ∀ᶠ i in (U : Filter ℕ), g.out i ∈ Set.range Sum.inl ∨ g.out i ∈ Set.range Sum.inr :=
        .of_forall fun i => by cases g.out i <;> simp
      rcases Ultrafilter.eventually_or.1 this with h | h
      exacts [⟨.inl ⟨g, h⟩, rfl⟩, ⟨.inr ⟨g, h⟩, rfl⟩]⟩
  let iso : Iso (incInterp J) K :=
    { equiv := e
      dom_iff := by
        rintro (_ | _) (m | w)
        · exact iff_of_true m.2 ⟨m, rfl⟩
        · exact iff_of_false (fun h => disj ⟨_, h⟩ w rfl) (by simp [incInterp])
        · exact iff_of_false (fun h => disj m ⟨_, h⟩ rfl) (by simp [incInterp])
        · exact iff_of_true w.2 ⟨w, rfl⟩
      const_eq := fun c => by simp [K, Interp.reducedProduct, incInterp, U.neBot.ne]
      holds_iff := fun _ es => by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨m, w, h'⟩ := holds h
          obtain rfl : es = [.inl m, .inr w] := e.injective.list_map (h'.trans rfl)
          exact h
        · match es, h with
          | [.inl _, .inr _], h => exact h }
  have h0 := germ_out_ofFun (F := (U : Filter ℕ)) fun _ => (Sum.inr 0 : ℕ ⊕ ℕ)
  have hd := germ_out_ofFun (F := (U : Filter ℕ)) fun i => (Sum.inr i : ℕ ⊕ ℕ)
  let w : WU := ⟨_, h0.mono fun i h => ⟨0, h.symm⟩⟩
  let w' : WU := ⟨_, hd.mono fun i h => ⟨i, h.symm⟩⟩
  have chain (n : ℕ) : TransGen (ShareM I) 0 n := by
    induction n with
    | zero => exact .single ⟨0, .inl rfl, .inl rfl⟩
    | succ n ih => exact ih.tail ⟨n, .inl rfl, .inr rfl⟩
  have hs : TransGen (ShareM J) w w' := by
    refine (hφ _ _ J w w').1 ((iso.sat_iff φ _).1 ((sat_reducedProduct_iff φ _
      (.inr fun p => (em _).imp_right Ultrafilter.eventually_not.2)).2 ?_))
    filter_upwards [h0, hd] with i h0 hd
    convert (hφ _ _ I 0 i).2 (chain i) using 1
    funext x
    by_cases hx : x = 0
    · subst hx; exact congrArg some h0
    · by_cases hx' : x = 1
      · subst hx'; exact congrArg some hd
      · simp [mapAssign, wholes, hx, hx']
  have step {u v : WU} (h : ShareM J u v) {k : ℕ} (hu : ∀ᶠ i in (U : Filter ℕ), ∃ j ≤ k, u.1.out i = .inr j) :
      ∀ᶠ i in (U : Filter ℕ), ∃ j ≤ k + 1, v.1.out i = .inr j := by
    obtain ⟨m, h1, h2⟩ := h
    filter_upwards [h1, h2, hu, m.2, v.2] with i h1 h2 ⟨j, hj, hu⟩ ⟨a, ha⟩ ⟨c, hc⟩
    simp only [List.map_cons, List.map_nil, hu, ← ha, ← hc] at h1 h2
    have h1 : j = a ∨ j = a + 1 := h1
    have h2 : c = a ∨ c = a + 1 := h2
    exact ⟨c, by omega, hc.symm⟩
  have hb (v : WU) (hs : TransGen (ShareM J) w v) : ∃ k, ∀ᶠ i in (U : Filter ℕ), ∃ j ≤ k, v.1.out i = .inr j := by
    induction hs with
    | single h => exact ⟨1, step h (h0.mono fun i h => ⟨0, le_rfl, h⟩)⟩
    | tail _ h ih => exact ih.imp' (· + 1) fun _ => step h
  obtain ⟨k, hk⟩ := hb w' hs
  obtain ⟨i, ⟨j, hj, h1⟩, h2, h3⟩ := (hk.and (hd.and (Ultrafilter.of_le _ (eventually_gt_atTop k)))).exists
  have := Sum.inr_injective (h1.symm.trans h2)
  omega

end Cascade.Organization.Incidence
