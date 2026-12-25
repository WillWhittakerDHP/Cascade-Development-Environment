import Mathlib.Logic.Equiv.List
import CascadeMemory.Form.LeafClaim.FlagTranslation
import CascadeMemory.Form.Pres.DirectConnections

/-!
# The guarded flag translation is exact

Let the declared containment of `P` be coherent (`struct`), let the source of each same-site atom of `Φ` be a point, and
let the open holders below its target have no declared parts (`Guarded`).  Then every compiled witness has a situation
with the same answers to all formulas within `Φ` (`Exact`, `exact_of_guarded`).  Where that is so, the compiled test, on
`P` unchanged, of a formula whose atoms and features occur in `Φ` is satisfiable exactly when the formula holds in some
completion with a leaf valuation (`sat_test_iff`).  Encoding keeps the completion and needs no guard (`encode`).
Decoding keeps every old leaf, its owner and the connections among old leaves, and adds leaves with connections to them
(`decode`).  Each direction serves all formulas over the atoms and features of `Φ` at once, so whole joint profiles are
preserved too (`profile_iff`), though not always on the same completion (`no_fixed_graph_decoder`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres CodedFragment PortionFormulas

/-- The atoms and features of `χ` are among those of `Φ`. -/
def SF.Within (Φ χ : SF) : Prop := χ.sames ⊆ Φ.sames ∧ χ.cos ⊆ Φ.cos ∧ χ.feats ⊆ Φ.feats

theorem SF.feats_of_same : ∀ Φ : SF, ∀ t ∈ Φ.sames, ∀ a ∈ t.1, a ∈ Φ.feats
  | .same _ _ _, t, h, a, ha => by simp only [sames, List.mem_singleton] at h; subst h; exact ha
  | .not p, t, h, a, ha => feats_of_same p t h a ha
  | .and p q, t, h, a, ha | .or p q, t, h, a, ha => (List.mem_append.1 h).elim
      (fun h => List.mem_append_left _ (feats_of_same p t h a ha))
      (fun h => List.mem_append_right _ (feats_of_same q t h a ha))

theorem SF.feats_of_co : ∀ Φ : SF, ∀ t ∈ Φ.cos, t.1 ∈ Φ.feats ∧ t.2.1 ∈ Φ.feats
  | .co _ _ _, t, h => by simp only [cos, List.mem_singleton] at h; subst h; simp [feats]
  | .not p, t, h => feats_of_co p t h
  | .and p q, t, h | .or p q, t, h => (List.mem_append.1 h).elim
      (fun h => (feats_of_co p t h).imp (List.mem_append_left _) (List.mem_append_left _))
      (fun h => (feats_of_co q t h).imp (List.mem_append_right _) (List.mem_append_right _))

/-- The side conditions of the flags of `Φ`. -/
def flagLaws (P : Pres) (Φ : SF) : Lf := .and (axioms0 P Φ) (coupleC id P Φ.feats)

/-- The compiled test of `χ`, with codes for the atoms of `Φ`. -/
def test (P : Pres) (Φ χ : SF) : Lf := .and (cF0 P Φ χ) (flagLaws P Φ)

/-- `H` adds to `G` only leaves and connections that touch an added leaf. -/
structure Extends (G H : Comp) : Prop where
  leaves : G.leaves ⊆ H.leaves
  owner : ∀ a ∈ G.leaves, H.owner a = G.owner a
  edges : ∀ a ∈ G.leaves, ∀ b ∈ G.leaves, ((a, b) ∈ H.E ↔ (a, b) ∈ G.E)

variable {P : Pres} {G H : Comp} {v : Val} {w : LVal} {Φ : SF}

/-! ## Reading the compiled atoms -/

theorem den_point (hs : P.struct = true) (hG : P.Completes G) {p a : ℕ} (hp : P.isPoint p = true)
    (ha : a ∈ G.leaves) : P.den G p a ↔ a = p ∧ G.owner p = some p := by
  constructor
  · rintro ⟨o, ho, h⟩
    have hh := hG.own a ha o ho
    obtain rfl := P.point_bottom hs (P.mem_refs_of_isHolder hh.1) h hp
    obtain rfl := hh.2 hp
    exact ⟨rfl, ho⟩
  · rintro ⟨rfl, ho⟩; exact ⟨a, ho, P.self_mem_ups a⟩

theorem supC_iff {enc : ℕ → ℕ} {a x : ℕ} :
    (supC enc P a x).holds P G v ↔ ∃ h, P.isHolder h = true ∧ x ∈ P.ups h ∧ v.attr (enc a) h = true := by
  simp [supC, Lf.holds_disj, Lf.holds, AHolds, P.mem_holdersBelow, and_assoc]

theorem siteLfL_iff (hs : P.struct = true) (hG : P.Completes G) {enc : ℕ → ℕ} {as : List ℕ} {s r : ℕ} :
    (siteLfL enc P as s r).holds P G v ↔ ∃ f ∈ G.E, P.den G s f.1 ∧ P.isPoint f.2 = true ∧
      G.owner f.2 = some f.2 ∧ r ∈ P.ups f.2 ∧ ∀ a ∈ as, v.attr (enc a) f.2 = true := by
  simp only [siteLfL, attrsAt, Lf.holds_disj, List.mem_map, List.mem_filter, P.mem_holdersBelow]
  constructor
  · rintro ⟨_, ⟨p, ⟨⟨-, hr⟩, hp⟩, rfl⟩, h1, h2⟩
    obtain ⟨f, hf, h3, h4⟩ := Cascade.Form.Pres.ans_one_iff.1 h1
    obtain ⟨e, ho⟩ := (den_point hs hG hp (hG.edges f hf).2).1 h4
    subst e
    exact ⟨f, hf, h3, hp, ho, hr, by simpa [Lf.holds_conj, Lf.holds, AHolds] using h2⟩
  · rintro ⟨f, hf, h1, hp, ho, hr, h2⟩
    exact ⟨_, ⟨f.2, ⟨⟨P.isHolder_of_isPoint hp, hr⟩, hp⟩, rfl⟩,
      Cascade.Form.Pres.ans_one_iff.2 ⟨f, hf, h1, _, ho, P.self_mem_ups _⟩,
      by simpa [Lf.holds_conj, Lf.holds, AHolds] using h2⟩

theorem coLf_iff (hs : P.struct = true) (hG : P.Completes G) {enc : ℕ → ℕ} {a b x : ℕ} :
    (coLf enc P a b x).holds P G v ↔ ∃ p ∈ G.leaves, P.isPoint p = true ∧ G.owner p = some p ∧ x ∈ P.ups p ∧
      v.attr (enc a) p = true ∧ v.attr (enc b) p = true := by
  simp only [coLf, Lf.holds_disj, List.mem_map, List.mem_filter, P.mem_holdersBelow]
  constructor
  · rintro ⟨_, ⟨p, ⟨⟨-, hr⟩, hp⟩, rfl⟩, ⟨a, ha, h1⟩, h2⟩
    obtain ⟨rfl, ho⟩ := (den_point hs hG hp ha).1 h1
    exact ⟨a, ha, hp, ho, hr, h2⟩
  · rintro ⟨p, hl, hp, ho, hr, h2⟩
    exact ⟨_, ⟨p, ⟨⟨P.isHolder_of_isPoint hp, hr⟩, hp⟩, rfl⟩, ⟨p, hl, p, ho, P.self_mem_ups _⟩, h2⟩

theorem coupleC_iff {enc : ℕ → ℕ} {fs : List ℕ} : (coupleC enc P fs).holds P G v ↔
    ∀ h, P.isHolder h = true → ∀ a ∈ fs, v.attr (enc a) h = true → P.Exists G h := by
  simp only [coupleC, Lf.holds_conj, List.mem_flatMap, List.mem_map, P.mem_holders]
  constructor
  · intro H h hh a ha; exact Lf.holds_imp.1 (H _ ⟨h, hh, a, ha, rfl⟩)
  · rintro H _ ⟨h, hh, a, ha, rfl⟩; exact Lf.holds_imp.2 (H h hh a ha)

theorem mem_opensBelow {x h : ℕ} : h ∈ opensBelow P x ↔ P.isHolder h = true ∧ x ∈ P.ups h ∧ h ∈ P.openI := by
  simp [opensBelow, P.mem_holdersBelow, and_assoc]

theorem axioms0_iff : (axioms0 P Φ).holds P G v ↔ ∀ h, P.isHolder h = true → h ∈ P.openI →
    let S := fun t : List ℕ × ℕ × ℕ => t ∈ Φ.sames ∧ t.1 ≠ [] ∧ t.2.2 ∈ P.ups h
    let C := fun t : ℕ × ℕ × ℕ => t ∈ Φ.cos ∧ t.1 ≠ t.2.1 ∧ t.2.2 ∈ P.ups h
    (∀ t, S t → v.attr (codeS Φ t) h = true → P.Ans G [t.2.1] [h] 1 ∧ ∀ a ∈ t.1, v.attr a h = true) ∧
    (∀ t, C t → v.attr (codeC Φ t) h = true → v.attr t.1 h = true ∧ v.attr t.2.1 h = true) ∧
    (∀ k, S k → ∀ j, S j → impS P k j = true → v.attr (codeS Φ k) h = true → v.attr (codeS Φ j) h = true) ∧
    (∀ k, S k → ∀ j, C j → impSC k j = true → v.attr (codeS Φ k) h = true → v.attr (codeC Φ j) h = true) ∧
    (∀ k, C k → ∀ j, C j → impC k j = true → v.attr (codeC Φ k) h = true → v.attr (codeC Φ j) h = true) := by
  simp only [axioms0, Lf.holds_conj, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter, sd, cd,
    List.mem_dedup, P.mem_holders, decide_eq_true_eq]
  constructor
  · intro H h hh ho
    have H := fun p hp => H p ⟨h, ⟨hh, ho⟩, hp⟩
    refine ⟨fun t ht hv => ?_, fun t ht hv => ?_, fun k hk j hj e hv => ?_, fun k hk j hj e hv => ?_,
      fun k hk j hj e hv => ?_⟩
    · simpa [Lf.holds, Lf.holds_conj, AHolds] using
        Lf.holds_imp.1 (H _ (.inl (.inl (.inl (.inl ⟨t, ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩, rfl⟩))))) hv
    · exact Lf.holds_imp.1 (H _ (.inl (.inl (.inl (.inr ⟨t, ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩, rfl⟩))))) hv
    · exact Lf.holds_imp.1 (H _ (.inl (.inl (.inr ⟨k, ⟨⟨hk.1, hk.2.1⟩, hk.2.2⟩, j,
        ⟨⟨⟨hj.1, hj.2.1⟩, hj.2.2⟩, e⟩, rfl⟩)))) hv
    · exact Lf.holds_imp.1 (H _ (.inl (.inr ⟨k, ⟨⟨hk.1, hk.2.1⟩, hk.2.2⟩, j,
        ⟨⟨⟨hj.1, hj.2.1⟩, hj.2.2⟩, e⟩, rfl⟩))) hv
    · exact Lf.holds_imp.1 (H _ (.inr ⟨k, ⟨⟨hk.1, hk.2.1⟩, hk.2.2⟩, j,
        ⟨⟨⟨hj.1, hj.2.1⟩, hj.2.2⟩, e⟩, rfl⟩)) hv
  · rintro H p ⟨h, ⟨hh, ho⟩, hp⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := H h hh ho
    rcases hp with (((⟨t, ⟨⟨a, b⟩, c⟩, rfl⟩ | ⟨t, ⟨⟨a, b⟩, c⟩, rfl⟩) | ⟨k, ⟨⟨a, b⟩, c⟩, j, ⟨⟨⟨a', b'⟩, c'⟩, e⟩, rfl⟩) |
      ⟨k, ⟨⟨a, b⟩, c⟩, j, ⟨⟨⟨a', b'⟩, c'⟩, e⟩, rfl⟩) | ⟨k, ⟨⟨a, b⟩, c⟩, j, ⟨⟨⟨a', b'⟩, c'⟩, e⟩, rfl⟩
    · refine Lf.holds_imp.2 fun hv => ?_
      simpa [Lf.holds, Lf.holds_conj, AHolds] using h1 t ⟨a, b, c⟩ hv
    · exact Lf.holds_imp.2 (h2 t ⟨a, b, c⟩)
    · exact Lf.holds_imp.2 (h3 k ⟨a, b, c⟩ j ⟨a', b', c'⟩ e)
    · exact Lf.holds_imp.2 (h4 k ⟨a, b, c⟩ j ⟨a', b', c'⟩ e)
    · exact Lf.holds_imp.2 (h5 k ⟨a, b, c⟩ j ⟨a', b', c'⟩ e)

/-- Some open holder below `x` carries the flag `c`. -/
def Flagged (P : Pres) (v : Val) (c x : ℕ) : Prop :=
  ∃ h, P.isHolder h = true ∧ x ∈ P.ups h ∧ h ∈ P.openI ∧ v.attr c h = true

theorem cF0_iff (hr : ∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ) (he : ∀ x, P.Exists G x ↔ P.Exists H x)
    (hf : ∀ a ∈ Φ.feats, ∀ x, (supC id P a x).holds P G v ↔ SomeSup P H w a x)
    (hs : ∀ t ∈ Φ.sames, t.1 ≠ [] → ((siteLfL id P t.1 t.2.1 t.2.2).holds P G v ∨ Flagged P v (codeS Φ t) t.2.2 ↔
      SameSiteL P H w t.1 t.2.1 t.2.2))
    (hc : ∀ t ∈ Φ.cos, t.1 ≠ t.2.1 → ((coLf id P t.1 t.2.1 t.2.2).holds P G v ∨ Flagged P v (codeC Φ t) t.2.2 ↔
      CoSup P H w t.1 t.2.1 t.2.2)) :
    ∀ χ, Φ.Within χ → ((cF0 P Φ χ).holds P G v ↔ χ.holds P H w) := by
  have fl : ∀ c x, (Lf.disj ((opensBelow P x).map fun h => .atom (.attr c h))).holds P G v ↔ Flagged P v c x := by
    intro c x; simp [Lf.holds_disj, Lf.holds, AHolds, mem_opensBelow, Flagged, and_assoc]
  intro χ
  induction χ with
  | tt | ff => exact fun _ => Iff.rfl
  | route S T ℓ => exact fun _ => hr S T ℓ
  | ex x => exact fun _ => he x
  | some a x => exact fun h => hf a (h.2.2 (by simp [SF.feats])) x
  | same as s r =>
    intro h
    by_cases e : as = []
    · subst e
      simp only [cF0, if_true, SF.holds, SameSiteL, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact (hr _ _ _).trans Cascade.Form.Pres.ans_one_iff
    · simp only [cF0, e, if_false, Lf.holds, fl]
      exact hs (as, s, r) (h.1 (by simp [SF.sames])) e
  | co a b x =>
    intro h
    by_cases e : a = b
    · subst e
      simp only [cF0, if_true, SF.holds, CoSup, and_self]
      exact hf a (h.2.2 (by simp [SF.feats])) x
    · simp only [cF0, e, if_false, Lf.holds, fl]
      exact hc (a, b, x) (h.2.1 (by simp [SF.cos])) e
  | not p ih => exact fun h => not_congr (ih h)
  | and p q ih ih' | or p q ih ih' =>
    intro h
    simp only [SF.Within, SF.sames, SF.cos, SF.feats, List.append_subset] at h
    first
    | exact and_congr (ih ⟨h.1.1, h.2.1.1, h.2.2.1⟩) (ih' ⟨h.1.2, h.2.1.2, h.2.2.2⟩)
    | exact or_congr (ih ⟨h.1.1, h.2.1.1, h.2.2.1⟩) (ih' ⟨h.1.2, h.2.1.2, h.2.2.2⟩)

/-! ## Encoding -/

theorem lt_B {a : ℕ} (h : a ∈ Φ.feats) : a < B Φ := Nat.lt_succ_of_le (len_le_foldr_max _ _ h)

theorem codeS_inj {t t' : List ℕ × ℕ × ℕ} (h : t ∈ Φ.sames) (e : codeS Φ t = codeS Φ t') : t = t' :=
  (List.idxOf_inj (List.mem_dedup.2 h)).1 (Nat.add_left_cancel e)

theorem codeC_inj {t t' : ℕ × ℕ × ℕ} (h : t ∈ Φ.cos) (e : codeC Φ t = codeC Φ t') : t = t' :=
  (List.idxOf_inj (List.mem_dedup.2 h)).1 (Nat.add_left_cancel e)

theorem codeS_ne_codeC {t : List ℕ × ℕ × ℕ} {t' : ℕ × ℕ × ℕ} (h : t ∈ Φ.sames) : codeS Φ t ≠ codeC Φ t' := by
  have := List.idxOf_lt_length_of_mem (List.mem_dedup.2 h)
  simp only [codeS, codeC, sd] at this ⊢; omega

theorem openI_of_holder {h : ℕ} (hh : P.isHolder h = true) (hp : P.isPoint h = false) : h ∈ P.openI := by
  simp only [isHolder, isPoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh hp
  by_contra hn; simp_all

theorem not_point {h : ℕ} (hh : h ∈ P.openI) : P.isPoint h = false := by simp [isPoint, hh]

theorem encode (hs : P.struct = true) (hG : P.Completes G) (w : LVal) (Φ : SF) :
    ∃ v, (flagLaws P Φ).holds P G v ∧ ∀ χ, Φ.Within χ → ((cF0 P Φ χ).holds P G v ↔ χ.holds P G w) := by
  classical
  let lands := fun (t : List ℕ × ℕ × ℕ) l => (∃ f ∈ G.E, P.den G t.2.1 f.1 ∧ f.2 = l) ∧ ∀ a ∈ t.1, w a l = true
  let mark := fun c l => (c < B Φ ∧ w c l = true) ∨ (∃ t ∈ Φ.sames, codeS Φ t = c ∧ lands t l) ∨
    ∃ t ∈ Φ.cos, codeC Φ t = c ∧ w t.1 l = true ∧ w t.2.1 l = true
  let v : Val := { val0 with attr := fun c h => decide (∃ l ∈ G.leaves, G.owner l = some h ∧ mark c l) }
  have hv : ∀ c h, v.attr c h = true ↔ ∃ l ∈ G.leaves, G.owner l = some h ∧ mark c l := fun c h => decide_eq_true_iff
  have mf : ∀ a ∈ Φ.feats, ∀ l, mark a l ↔ w a l = true := by
    intro a ha l
    have := lt_B ha
    refine ⟨?_, fun h => .inl ⟨this, h⟩⟩
    rintro (h | ⟨t, -, e, -⟩ | ⟨t, -, e, -⟩)
    · exact h.2
    all_goals simp only [codeS, codeC] at e; omega
  have ms : ∀ t ∈ Φ.sames, ∀ l, mark (codeS Φ t) l ↔ lands t l := by
    intro t ht l
    refine ⟨?_, fun h => .inr (.inl ⟨t, ht, rfl, h⟩)⟩
    rintro (h | ⟨t', h', e, h⟩ | ⟨t', -, e, -⟩)
    · exact absurd h.1 (by simp [codeS])
    · exact codeS_inj h' e ▸ h
    · exact absurd e.symm (codeS_ne_codeC ht)
  have mc : ∀ t ∈ Φ.cos, ∀ l, mark (codeC Φ t) l ↔ w t.1 l = true ∧ w t.2.1 l = true := by
    intro t ht l
    refine ⟨?_, fun h => .inr (.inr ⟨t, ht, rfl, h⟩)⟩
    rintro (h | ⟨t', h', e, -⟩ | ⟨t', h', e, h⟩)
    · exact absurd h.1 (by simp only [codeC]; omega)
    · exact absurd e (codeS_ne_codeC h')
    · exact codeC_inj h' e ▸ h
  have fs : ∀ t ∈ Φ.sames, ∀ a ∈ t.1, a ∈ Φ.feats := SF.feats_of_same Φ
  have fc : ∀ t ∈ Φ.cos, t.1 ∈ Φ.feats ∧ t.2.1 ∈ Φ.feats := SF.feats_of_co Φ
  refine ⟨v, ⟨axioms0_iff.2 fun h hh ho => ⟨?_, ?_, ?_, ?_, ?_⟩, coupleC_iff.2 ?_⟩, cF0_iff (fun _ _ _ => Iff.rfl)
    (fun _ => Iff.rfl) ?_ ?_ ?_⟩
  · intro t ht hv'
    obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
    obtain ⟨⟨f, hf, h1, rfl⟩, h2⟩ := (ms t ht.1 l).1 hm
    exact ⟨Cascade.Form.Pres.ans_one_iff.2 ⟨f, hf, h1, h, hlo, P.self_mem_ups h⟩,
      fun a ha => (hv _ _).2 ⟨_, hl, hlo, (mf a (fs t ht.1 a ha) _).2 (h2 a ha)⟩⟩
  · intro t ht hv'
    obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
    have h2 := (mc t ht.1 l).1 hm
    exact ⟨(hv _ _).2 ⟨_, hl, hlo, (mf _ (fc t ht.1).1 _).2 h2.1⟩,
      (hv _ _).2 ⟨_, hl, hlo, (mf _ (fc t ht.1).2 _).2 h2.2⟩⟩
  · intro k hk j hj e hv'
    obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
    obtain ⟨⟨f, hf, h1, rfl⟩, h2⟩ := (ms k hk.1 l).1 hm
    simp only [impS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at e
    exact (hv _ _).2 ⟨_, hl, hlo, (ms j hj.1 _).2 ⟨⟨f, hf, P.den_up hs hG (hG.edges f hf).1 h1 e.1, rfl⟩,
      fun a ha => h2 a (e.2 a ha)⟩⟩
  · intro k hk j hj e hv'
    obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
    have h2 := ((ms k hk.1 l).1 hm).2
    simp only [impSC, Bool.and_eq_true, decide_eq_true_eq] at e
    exact (hv _ _).2 ⟨_, hl, hlo, (mc j hj.1 _).2 ⟨h2 _ e.1, h2 _ e.2⟩⟩
  · intro k hk j hj e hv'
    obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
    have h2 := (mc k hk.1 l).1 hm
    simp only [impC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    refine (hv _ _).2 ⟨_, hl, hlo, (mc j hj.1 _).2 ⟨?_, ?_⟩⟩
    · rcases e.1 with e | e <;> rw [e]; exacts [h2.1, h2.2]
    · rcases e.2 with e | e <;> rw [e]; exacts [h2.1, h2.2]
  · intro h hh a ha hv'
    obtain ⟨l, hl, hlo, -⟩ := (hv _ _).1 hv'
    exact ⟨l, hl, h, hlo, P.self_mem_ups h⟩
  · intro a ha x
    rw [supC_iff]
    constructor
    · rintro ⟨h, -, hx, hv'⟩
      obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
      exact ⟨l, hl, ⟨h, hlo, hx⟩, (mf a ha l).1 hm⟩
    · rintro ⟨l, hl, ⟨h, hlo, hx⟩, hw⟩
      exact ⟨h, (hG.own l hl h hlo).1, hx, (hv _ _).2 ⟨l, hl, hlo, (mf a ha l).2 hw⟩⟩
  · intro t ht _
    rw [siteLfL_iff hs hG]
    constructor
    · rintro (⟨f, hf, h1, hp, ho, hr, h2⟩ | ⟨h, hh, hr, ho, hv'⟩)
      · refine ⟨f, hf, h1, ⟨_, ho, hr⟩, fun a ha => ?_⟩
        obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 (h2 a ha)
        rw [← (hG.own l hl _ hlo).2 hp]
        exact (mf a (fs t ht a ha) l).1 hm
      · obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
        obtain ⟨⟨f, hf, h1, rfl⟩, h2⟩ := (ms t ht l).1 hm
        exact ⟨f, hf, h1, ⟨h, hlo, hr⟩, h2⟩
    · rintro ⟨f, hf, h1, ⟨o, ho, hr⟩, h2⟩
      have hl := (hG.edges f hf).2
      have hh := hG.own _ hl o ho
      cases hp : P.isPoint o
      · exact .inr ⟨o, hh.1, hr, openI_of_holder hh.1 hp, (hv _ _).2 ⟨_, hl, ho, (ms t ht _).2 ⟨⟨f, hf, h1, rfl⟩, h2⟩⟩⟩
      · obtain rfl := hh.2 hp
        exact .inl ⟨f, hf, h1, hp, ho, hr, fun a ha => (hv _ _).2 ⟨_, hl, ho, (mf a (fs t ht a ha) _).2 (h2 a ha)⟩⟩
  · intro t ht _
    rw [coLf_iff hs hG]
    constructor
    · rintro (⟨p, hl, hp, ho, hr, h1, h2⟩ | ⟨h, hh, hr, ho, hv'⟩)
      · obtain ⟨l, hl', hlo, hm⟩ := (hv _ _).1 h1
        obtain ⟨m, hm', hmo, hm2⟩ := (hv _ _).1 h2
        obtain rfl := (hG.own l hl' _ hlo).2 hp
        obtain rfl := (hG.own m hm' _ hmo).2 hp
        exact ⟨_, hl, ⟨_, ho, hr⟩, (mf _ (fc t ht).1 _).1 hm, (mf _ (fc t ht).2 _).1 hm2⟩
      · obtain ⟨l, hl, hlo, hm⟩ := (hv _ _).1 hv'
        exact ⟨l, hl, ⟨h, hlo, hr⟩, (mc t ht l).1 hm⟩
    · rintro ⟨l, hl, ⟨o, ho, hr⟩, h1, h2⟩
      have hh := hG.own _ hl o ho
      cases hp : P.isPoint o
      · exact .inr ⟨o, hh.1, hr, openI_of_holder hh.1 hp, (hv _ _).2 ⟨_, hl, ho, (mc t ht _).2 ⟨h1, h2⟩⟩⟩
      · obtain rfl := hh.2 hp
        exact .inl ⟨l, hl, hp, ho, hr, (hv _ _).2 ⟨_, hl, ho, (mf _ (fc t ht).1 _).2 h1⟩,
          (hv _ _).2 ⟨_, hl, ho, (mf _ (fc t ht).2 _).2 h2⟩⟩

/-! ## Adding leaves -/

/-- A leaf to be added: its holder, the features meant for it, and a source of a connection to it. -/
abbrev New := ℕ × List ℕ × Option ℕ

/-- `G` with, for each entry `(h, as, s)` of `N`, a new leaf of `h` numbered from `M`, connected from `s` if given. -/
def addLeaves (G : Comp) (M : ℕ) (N : List New) : Comp where
  leaves := G.leaves ++ N.map fun n => M + Encodable.encode n
  owner a := if a < M then G.owner a else
    (Encodable.decode (α := New) (a - M)).map (·.1)
  E := G.E ++ N.flatMap fun n => n.2.2.toList.map fun s => (s, M + Encodable.encode n)

theorem mem_addLeaves {M : ℕ} {N : List New} {a : ℕ} : a ∈ (addLeaves G M N).leaves ↔
    a ∈ G.leaves ∨ ∃ n ∈ N, a = M + Encodable.encode n := by
  simp only [addLeaves, List.mem_append, List.mem_map, @eq_comm _ a]

theorem addLeaves_owner_new {M : ℕ} {N : List New} (n : New) :
    (addLeaves G M N).owner (M + Encodable.encode n) = some n.1 := by
  simp only [addLeaves, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, Encodable.encodek,
    Option.map_some]

theorem mem_addLeaves_E {M : ℕ} {N : List New} {e : Edge} : e ∈ (addLeaves G M N).E ↔
    e ∈ G.E ∨ ∃ n ∈ N, ∃ s, n.2.2 = some s ∧ e = (s, M + Encodable.encode n) := by
  simp [addLeaves, eq_comm]

theorem addLeaves_spec (hs : P.struct = true) (hG : P.Completes G) {M : ℕ} (hM : ∀ a ∈ G.leaves, a < M)
    {N : List New} (hN : ∀ n ∈ N, P.isHolder n.1 = true ∧ P.isPoint n.1 = false ∧
      ∃ c ∈ G.leaves, P.den G n.1 c ∧ ∀ s, n.2.2 = some s → (s, c) ∈ G.E ∧ P.lic (G.owner s) (some n.1) = true) :
    P.Completes (addLeaves G M N) ∧ Extends G (addLeaves G M N) ∧
      (∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans (addLeaves G M N) S T ℓ) ∧
      ∀ x, P.Exists G x ↔ P.Exists (addLeaves G M N) x := by
  classical
  have o1 : ∀ a ∈ G.leaves, (addLeaves G M N).owner a = G.owner a := fun a ha => if_pos (hM a ha)
  have d1 : ∀ x, ∀ a ∈ G.leaves, (P.den (addLeaves G M N) x a ↔ P.den G x a) := fun x a ha => by
    simp only [den, o1 a ha]
  have hE : ∀ e ∈ (addLeaves G M N).E, e.1 ∈ G.leaves ∧ e.2 ∈ (addLeaves G M N).leaves := by
    intro e he
    rcases mem_addLeaves_E.1 he with he | ⟨n, hn, s, hns, rfl⟩
    · exact ⟨(hG.edges e he).1, mem_addLeaves.2 (.inl (hG.edges e he).2)⟩
    · obtain ⟨-, -, c, -, -, hc⟩ := hN n hn
      exact ⟨(hG.edges _ (hc s hns).1).1, mem_addLeaves.2 (.inr ⟨n, hn, rfl⟩)⟩
  -- fold each new leaf onto the old one it repeats
  have hf : ∀ a, ∃ b, a ∈ (addLeaves G M N).leaves → b ∈ G.leaves ∧ (∀ x, P.den (addLeaves G M N) x a → P.den G x b) ∧
      (a ∈ G.leaves → b = a) ∧ ∀ s, (s, a) ∈ (addLeaves G M N).E → (s, b) ∈ G.E := by
    intro a
    by_cases ha : a ∈ (addLeaves G M N).leaves
    · rcases mem_addLeaves.1 ha with h | ⟨n, hn, rfl⟩
      · refine ⟨a, fun _ => ⟨h, fun x => (d1 x a h).1, fun _ => rfl, fun s he => ?_⟩⟩
        rcases mem_addLeaves_E.1 he with he | ⟨n, -, s, -, e⟩
        · exact he
        · have := hM a h; simp only [Prod.mk.injEq] at e; omega
      · obtain ⟨-, -, c, hc, hd, hs'⟩ := hN n hn
        refine ⟨c, fun _ => ⟨hc, ?_, fun h => absurd (hM _ h) (by omega), fun s he => ?_⟩⟩
        · rintro x ⟨o, ho, hx⟩
          rw [addLeaves_owner_new, Option.some.injEq] at ho; subst ho
          exact P.den_up hs hG hc hd hx
        · rcases mem_addLeaves_E.1 he with he | ⟨m, -, s, hms, e⟩
          · exact absurd (hM _ (hG.edges _ he).2) (by simp)
          · simp only [Prod.mk.injEq, Nat.add_left_cancel_iff, Encodable.encode_inj] at e
            obtain ⟨rfl, rfl⟩ := e
            exact (hs' _ hms).1
    · exact ⟨0, fun h => absurd h ha⟩
  choose f hf using hf
  have hC : P.Completes (addLeaves G M N) := by
    refine ⟨fun e he => ⟨mem_addLeaves.2 (.inl (hE e he).1), (hE e he).2⟩, fun a ha o ho => ?_, fun x hx hu => ?_,
      fun e he => ?_, fun e he => ?_⟩
    · rcases mem_addLeaves.1 ha with h | ⟨n, hn, rfl⟩
      · exact hG.own a h o (o1 a h ▸ ho)
      · rw [addLeaves_owner_new, Option.some.injEq] at ho; subst ho
        exact ⟨(hN n hn).1, fun hp => by simp [(hN n hn).2.1] at hp⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
      exact ⟨a, mem_addLeaves.2 (.inl ha), (d1 x a ha).2 hd⟩
    · rcases mem_addLeaves_E.1 he with he | ⟨n, hn, s, hns, rfl⟩
      · rw [o1 _ (hG.edges e he).1, o1 _ (hG.edges e he).2]; exact hG.lic e he
      · obtain ⟨-, -, c, -, -, hc⟩ := hN n hn
        rw [o1 _ (hG.edges _ (hc s hns).1).1, addLeaves_owner_new]; exact (hc s hns).2
    · obtain ⟨g, hg, h1, h2⟩ := hG.kn e he
      exact ⟨g, mem_addLeaves_E.2 (.inl hg), (d1 _ _ (hG.edges g hg).1).2 h1, (d1 _ _ (hG.edges g hg).2).2 h2⟩
  refine ⟨hC, ⟨fun a ha => mem_addLeaves.2 (.inl ha), o1, fun a ha b hb => ?_⟩, fun S T ℓ => ⟨fun h => ?_, fun h => ?_⟩,
    fun x => ⟨fun ⟨a, ha, h⟩ => ⟨a, mem_addLeaves.2 (.inl ha), (d1 x a ha).2 h⟩,
      fun ⟨a, ha, h⟩ => ⟨f a, (hf a ha).1, (hf a ha).2.1 x h⟩⟩⟩
  · refine ⟨fun h => ?_, fun h => mem_addLeaves_E.2 (.inl h)⟩
    have := (hf b (mem_addLeaves.2 (.inl hb))).2.2
    exact this.1 hb ▸ this.2 a h
  · unfold Pres.Ans at h ⊢
    rw [P.RouteP_leaves hG] at h
    exact h.map id (fun e he => mem_addLeaves_E.2 (.inl he)) (fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (d1 x a ha).2 h⟩)
      fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (d1 x a ha).2 h⟩
  · unfold Pres.Ans at h ⊢
    rw [P.RouteP_leaves hC] at h
    refine h.map f (fun e he => ?_) (fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (hf a ha).2.1 x h⟩)
      fun a ⟨⟨x, hx, h⟩, ha⟩ => ⟨x, hx, (hf a ha).2.1 x h⟩
    have h1 := (hE e he).1
    rw [(hf e.1 (mem_addLeaves.2 (.inl h1))).2.2.1 h1]
    exact (hf e.2 (hE e he).2).2.2.2 _ he

/-! ## Decoding -/

theorem decode (hs : P.struct = true) (hG : P.Completes G) (hv : (flagLaws P Φ).holds P G v)
    (hg : ∀ t ∈ Φ.sames, ∀ h ∈ opensBelow P t.2.2, v.attr (codeS Φ t) h = true →
      P.isPoint t.2.1 = true ∧ P.hasChild h = false) :
    ∃ H w, P.Completes H ∧ Extends G H ∧ ∀ χ, Φ.Within χ → ((cF0 P Φ χ).holds P G v ↔ χ.holds P H w) := by
  classical
  obtain ⟨ax, cp⟩ := hv
  rw [axioms0_iff] at ax
  rw [coupleC_iff] at cp
  -- one new leaf for each flag at an open holder
  let new := fun h => (Φ.feats.filter fun a => v.attr a h).map (fun a => (h, [a], (none : Option ℕ))) ++
    (Φ.sames.filter fun t => t.1 ≠ [] ∧ t.2.2 ∈ P.ups h ∧ v.attr (codeS Φ t) h = true).map
      (fun t => (h, t.1, some t.2.1)) ++
    (Φ.cos.filter fun t => t.1 ≠ t.2.1 ∧ t.2.2 ∈ P.ups h ∧ v.attr (codeC Φ t) h = true).map
      (fun t => (h, [t.1, t.2.1], none))
  let N := (P.holders.filter fun h => h ∈ P.openI).flatMap new
  have mN : ∀ n, n ∈ N ↔ P.isHolder n.1 = true ∧ n.1 ∈ P.openI ∧
      ((∃ a ∈ Φ.feats, v.attr a n.1 = true ∧ n.2 = ([a], none)) ∨
      (∃ t ∈ Φ.sames, t.1 ≠ [] ∧ t.2.2 ∈ P.ups n.1 ∧ v.attr (codeS Φ t) n.1 = true ∧ n.2 = (t.1, some t.2.1)) ∨
      ∃ t ∈ Φ.cos, t.1 ≠ t.2.1 ∧ t.2.2 ∈ P.ups n.1 ∧ v.attr (codeC Φ t) n.1 = true ∧ n.2 = ([t.1, t.2.1], none)) := by
    rintro ⟨h, n⟩
    simp only [N, new, List.mem_flatMap, List.mem_filter, P.mem_holders, decide_eq_true_eq, List.mem_append,
      List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨h', ⟨hh, ho⟩, (⟨a, ⟨ha, hv⟩, rfl, rfl⟩ | ⟨t, ⟨ht, h1, h2, h3⟩, rfl, rfl⟩) |
        ⟨t, ⟨ht, h1, h2, h3⟩, rfl, rfl⟩⟩
      · exact ⟨hh, ho, .inl ⟨a, ha, hv, rfl⟩⟩
      · exact ⟨hh, ho, .inr (.inl ⟨t, ht, h1, h2, h3, rfl⟩)⟩
      · exact ⟨hh, ho, .inr (.inr ⟨t, ht, h1, h2, h3, rfl⟩)⟩
    · rintro ⟨hh, ho, ⟨a, ha, hv, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩⟩
      · exact ⟨h, ⟨hh, ho⟩, .inl (.inl ⟨a, ⟨ha, hv⟩, rfl, rfl⟩)⟩
      · exact ⟨h, ⟨hh, ho⟩, .inl (.inr ⟨t, ⟨ht, h1, h2, h3⟩, rfl, rfl⟩)⟩
      · exact ⟨h, ⟨hh, ho⟩, .inr ⟨t, ⟨ht, h1, h2, h3⟩, rfl, rfl⟩⟩
  have at1 : ∀ n ∈ N, ∀ a ∈ n.2.1, a ∈ Φ.feats ∧ v.attr a n.1 = true := by
    rintro ⟨h, n⟩ hn a ha
    obtain ⟨hh, ho, ⟨b, hb, hv, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩⟩ := (mN _).1 hn
    · obtain rfl := List.mem_singleton.1 ha; exact ⟨hb, hv⟩
    · exact ⟨SF.feats_of_same Φ t ht a ha, ((ax h hh ho).1 t ⟨ht, h1, h2⟩ h3).2 a ha⟩
    · have := (ax h hh ho).2.1 t ⟨ht, h1, h2⟩ h3
      have := SF.feats_of_co Φ t ht
      rcases List.mem_pair.1 ha with rfl | rfl <;> tauto
  -- the source of a new connection, and the old connection it repeats
  have src : ∀ t ∈ Φ.sames, t.1 ≠ [] → ∀ h, P.isHolder h = true → h ∈ P.openI → t.2.2 ∈ P.ups h →
      v.attr (codeS Φ t) h = true →
      ∃ c ∈ G.leaves, G.owner c = some h ∧ (t.2.1, c) ∈ G.E ∧ G.owner t.2.1 = some t.2.1 := by
    intro t ht h1 h hh ho h2 h3
    obtain ⟨f, hf, d, o, hfo, hho⟩ := Cascade.Form.Pres.ans_one_iff.1 ((ax h hh ho).1 t ⟨ht, h1, h2⟩ h3).1
    obtain ⟨hp, hc⟩ := hg t ht h (mem_opensBelow.2 ⟨hh, h2, ho⟩) h3
    have hl := hG.edges f hf
    obtain ⟨e1, e2⟩ := (den_point hs hG hp hl.1).1 d
    obtain rfl : h = o := by
      rcases (P.struct_up hs (P.mem_refs_of_isHolder (hG.own _ hl.2 o hfo).1) hho).2.2 with e | ⟨c, -, e⟩
      · exact e
      · simp [P.hasChild_of_parentOf e] at hc
    exact ⟨f.2, hl.2, hfo, e1 ▸ hf, e2⟩
  let M := G.leaves.foldr max 0 + 1
  have hM : ∀ a ∈ G.leaves, a < M := fun a ha => Nat.lt_succ_of_le (len_le_foldr_max _ _ ha)
  obtain ⟨hH, hX, hr, he⟩ := addLeaves_spec hs hG hM (N := N) (by
    rintro ⟨h, n⟩ hn
    obtain ⟨hh, ho, h'⟩ := (mN _).1 hn
    refine ⟨hh, not_point ho, ?_⟩
    rcases h' with ⟨a, ha, hv, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩ | ⟨t, ht, h1, h2, h3, rfl⟩
    · obtain ⟨c, hc, hd⟩ := cp h hh a ha hv
      exact ⟨c, hc, hd, by simp⟩
    · obtain ⟨c, hc, hco, hE, -⟩ := src t ht h1 h hh ho h2 h3
      refine ⟨c, hc, ⟨h, hco, P.self_mem_ups h⟩, fun s hs => ?_⟩
      obtain rfl : t.2.1 = s := by simpa using hs
      exact ⟨hE, hco ▸ hG.lic _ hE⟩
    · obtain ⟨c, hc, hd⟩ := cp h hh _ (SF.feats_of_co Φ t ht).1 ((ax h hh ho).2.1 t ⟨ht, h1, h2⟩ h3).1
      exact ⟨c, hc, hd, by simp⟩)
  -- old leaves keep features only at points
  let w : LVal := fun c a => if a < M then decide (P.isPoint a = true ∧ G.owner a = some a ∧ v.attr c a = true) else
    decide (∃ n : New, Encodable.decode (a - M) = some n ∧ c ∈ n.2.1)
  have w1 : ∀ c, ∀ a ∈ G.leaves, w c a = true ↔ P.isPoint a = true ∧ G.owner a = some a ∧ v.attr c a = true :=
    fun c a ha => by simp [w, hM a ha]
  have w2 : ∀ c (n : New), w c (M + Encodable.encode n) = true ↔ c ∈ n.2.1 := by
    intro c n
    simp only [w, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, Encodable.encodek,
      Option.some.injEq, exists_eq_left', decide_eq_true_eq]
  have d2 : ∀ x (n : New), P.den (addLeaves G M N) x (M + Encodable.encode n) ↔ x ∈ P.ups n.1 := by
    intro x n; simp only [den, addLeaves_owner_new, Option.some.injEq, exists_eq_left']
  have d1 : ∀ x, ∀ a ∈ G.leaves, (P.den (addLeaves G M N) x a ↔ P.den G x a) :=
    fun x a ha => by simp only [den, hX.owner a ha]
  refine ⟨_, w, hH, hX, cF0_iff hr he ?_ ?_ ?_⟩
  · intro a ha x
    rw [supC_iff]
    constructor
    · rintro ⟨h, hh, hx, hva⟩
      cases hp : P.isPoint h
      · have hn : (h, [a], none) ∈ N := (mN _).2 ⟨hh, openI_of_holder hh hp, .inl ⟨a, ha, hva, rfl⟩⟩
        exact ⟨_, mem_addLeaves.2 (.inr ⟨_, hn, rfl⟩), (d2 _ _).2 hx, (w2 _ _).2 (List.mem_singleton.2 rfl)⟩
      · obtain ⟨c, hc, hd⟩ := cp h hh a ha hva
        obtain ⟨rfl, ho⟩ := (den_point hs hG hp hc).1 hd
        exact ⟨c, mem_addLeaves.2 (.inl hc), (d1 _ _ hc).2 ⟨c, ho, hx⟩, (w1 _ _ hc).2 ⟨hp, ho, hva⟩⟩
    · rintro ⟨l, hl, hd, hw⟩
      rcases mem_addLeaves.1 hl with hl | ⟨n, hn, rfl⟩
      · obtain ⟨hp, ho, hva⟩ := (w1 _ _ hl).1 hw
        obtain ⟨o, ho', hx⟩ := (d1 _ _ hl).1 hd
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact ⟨l, P.isHolder_of_isPoint hp, hx, hva⟩
      · exact ⟨n.1, ((mN n).1 hn).1, (d2 _ _).1 hd, (at1 n hn a ((w2 _ _).1 hw)).2⟩
  · intro t ht h1
    rw [siteLfL_iff hs hG]
    constructor
    · rintro (⟨f, hf, h2, hp, ho, hx, h3⟩ | ⟨h, hh, h2, ho, h3⟩)
      · have hl := hG.edges f hf
        exact ⟨f, mem_addLeaves_E.2 (.inl hf), (d1 _ _ hl.1).2 h2, (d1 _ _ hl.2).2 ⟨_, ho, hx⟩,
          fun a ha => (w1 _ _ hl.2).2 ⟨hp, ho, h3 a ha⟩⟩
      · obtain ⟨c, -, -, hE, hso⟩ := src t ht h1 h hh ho h2 h3
        have hn : (h, t.1, some t.2.1) ∈ N := (mN _).2 ⟨hh, ho, .inr (.inl ⟨t, ht, h1, h2, h3, rfl⟩)⟩
        exact ⟨_, mem_addLeaves_E.2 (.inr ⟨_, hn, _, rfl, rfl⟩),
          (d1 _ _ (hG.edges _ hE).1).2 ⟨_, hso, P.self_mem_ups _⟩, (d2 _ _).2 h2, fun a ha => (w2 _ _).2 ha⟩
    · rintro ⟨f, hf, h2, h3, h4⟩
      rcases mem_addLeaves_E.1 hf with hf | ⟨⟨h, n⟩, hn, s, hns, rfl⟩
      · have hl := hG.edges f hf
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h1
        obtain ⟨hp, ho, -⟩ := (w1 _ _ hl.2).1 (h4 a ha)
        obtain ⟨o, ho', hx⟩ := (d1 _ _ hl.2).1 h3
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact .inl ⟨f, hf, (d1 _ _ hl.1).1 h2, hp, ho, hx, fun a ha => ((w1 _ _ hl.2).1 (h4 a ha)).2.2⟩
      · obtain ⟨hh, ho, ⟨a, -, -, e⟩ | ⟨k, hk, k1, k2, k3, e⟩ | ⟨k, -, -, -, -, e⟩⟩ := (mN _).1 hn <;>
          simp only at e <;> subst e <;> simp only [reduceCtorEq, Option.some.injEq] at hns
        subst hns
        obtain ⟨c, -, -, hE, hso⟩ := src k hk k1 h hh ho k2 k3
        obtain ⟨o, ho', hx⟩ := (d1 _ _ (hG.edges _ hE).1).1 h2
        obtain rfl := Option.some.inj (hso.symm.trans ho')
        have h3 := (d2 _ _).1 h3
        refine .inr ⟨h, hh, h3, ho, (ax h hh ho).2.2.1 k ⟨hk, k1, k2⟩ t ⟨ht, h1, h3⟩ ?_ k3⟩
        simp only [impS, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨hx, fun a ha => (w2 _ _).1 (h4 a ha)⟩
  · intro t ht h1
    rw [coLf_iff hs hG]
    constructor
    · rintro (⟨p, hl, hp, ho, hx, h2, h3⟩ | ⟨h, hh, h2, ho, h3⟩)
      · exact ⟨p, mem_addLeaves.2 (.inl hl), (d1 _ _ hl).2 ⟨_, ho, hx⟩, (w1 _ _ hl).2 ⟨hp, ho, h2⟩,
          (w1 _ _ hl).2 ⟨hp, ho, h3⟩⟩
      · have hn : (h, [t.1, t.2.1], none) ∈ N := (mN _).2 ⟨hh, ho, .inr (.inr ⟨t, ht, h1, h2, h3, rfl⟩)⟩
        exact ⟨_, mem_addLeaves.2 (.inr ⟨_, hn, rfl⟩), (d2 _ _).2 h2, (w2 _ _).2 (by simp), (w2 _ _).2 (by simp)⟩
    · rintro ⟨l, hl, hd, h2, h3⟩
      rcases mem_addLeaves.1 hl with hl | ⟨⟨h, n⟩, hn, rfl⟩
      · obtain ⟨hp, ho, h2⟩ := (w1 _ _ hl).1 h2
        obtain ⟨o, ho', hx⟩ := (d1 _ _ hl).1 hd
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        exact .inl ⟨l, hl, hp, ho, hx, h2, ((w1 _ _ hl).1 h3).2.2⟩
      · have hd := (d2 _ _).1 hd
        have h2 := (w2 _ _).1 h2
        have h3 := (w2 _ _).1 h3
        obtain ⟨hh, ho, ⟨a, -, -, rfl⟩ | ⟨k, hk, k1, k2, k3, rfl⟩ | ⟨k, hk, k1, k2, k3, rfl⟩⟩ := (mN _).1 hn
        · exact absurd ((List.mem_singleton.1 h2).trans (List.mem_singleton.1 h3).symm) h1
        · exact .inr ⟨h, hh, hd, ho, (ax h hh ho).2.2.2.1 k ⟨hk, k1, k2⟩ t ⟨ht, h1, hd⟩
            (by simp only [impSC, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h2, h3⟩) k3⟩
        · exact .inr ⟨h, hh, hd, ho, (ax h hh ho).2.2.2.2 k ⟨hk, k1, k2⟩ t ⟨ht, h1, hd⟩
            (by simpa [impC] using And.intro h2 h3) k3⟩

/-! ## Satisfiability -/

/-- The source of each same-site atom is a point, and the open holders below its target have no declared parts. -/
def Guarded (P : Pres) (Φ : SF) : Prop :=
  ∀ t ∈ Φ.sames, P.isPoint t.2.1 = true ∧ ∀ h ∈ opensBelow P t.2.2, P.hasChild h = false

theorem guarded_of_frag0 (h : frag0 P Φ = true) : Guarded P Φ := by
  simp only [frag0, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact h.1

/-- Every compiled witness has a situation with the same answers to all formulas within `Φ`. -/
def Exact (P : Pres) (Φ : SF) : Prop :=
  ∀ G v, P.Completes G → (flagLaws P Φ).holds P G v →
    ∃ H w, P.Completes H ∧ ∀ χ, Φ.Within χ → ((cF0 P Φ χ).holds P G v ↔ χ.holds P H w)

theorem exact_of_guarded (hs : P.struct = true) (hg : Guarded P Φ) : Exact P Φ := fun _ _ hG hv =>
  let ⟨H, w, hH, _, e⟩ := decode hs hG hv fun t ht h hh _ => ⟨(hg t ht).1, (hg t ht).2 h hh⟩
  ⟨H, w, hH, e⟩

theorem profile_iff (hs : P.struct = true) (hx : Exact P Φ) (s : Set SF) (hw : ∀ χ ∈ s, Φ.Within χ) (b : SF → Prop) :
    (∃ G w, P.Completes G ∧ ∀ χ ∈ s, (χ.holds P G w ↔ b χ)) ↔
      ∃ G v, P.Completes G ∧ (flagLaws P Φ).holds P G v ∧ ∀ χ ∈ s, ((cF0 P Φ χ).holds P G v ↔ b χ) := by
  constructor
  · rintro ⟨G, w, hG, h⟩
    obtain ⟨v, hv, e⟩ := encode hs hG w Φ
    exact ⟨G, v, hG, hv, fun χ hχ => (e χ (hw χ hχ)).trans (h χ hχ)⟩
  · rintro ⟨G, v, hG, hv, h⟩
    obtain ⟨H, w, hH, e⟩ := hx G v hG hv
    exact ⟨H, w, hH, fun χ hχ => (e χ (hw χ hχ)).symm.trans (h χ hχ)⟩

theorem sat_test_iff (hs : P.struct = true) (hx : Exact P Φ) {χ : SF} (hw : Φ.Within χ) :
    P.sat (test P Φ χ) = true ↔ ∃ G w, P.Completes G ∧ χ.holds P G w := by
  have := profile_iff hs hx {χ} (by simpa using hw) fun _ => True
  simp only [Set.mem_singleton_iff, forall_eq, iff_true] at this
  rw [P.sat_iff hs, this]
  simp only [test, Lf.holds, and_comm]

end Cascade.Form.LeafClaim.FlagTranslation
