import Form.Glue
import Mathlib.Data.Finset.Max

/-!
# The checks of a glued presentation

A well-declared presentation always passes the consistency check `presOK` (`presOK_of_wellDeclared`). Under
the sealed gluing contract `Form.Pres.GlueOK`, a glued presentation passes the realizability check `knownOK`, or the
resolution check `resolved`, exactly when both pieces do (`knownOK_glue`, `resolved_glue`), so it has a completion
exactly when each piece has one (`nonempty_glue_iff`).

For two sealed assemblies over one interface and one cut set, with equal summaries at one bound and endpoints in the
cut set, the answers agree exactly when realizability agrees and, if the glued presentation is realizable and the top
search finds a route, resolution agrees too (`ask_glue_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.CheckLocality

open _root_.Form _root_.Form.Pres

theorem presOK_of_wellDeclared {P : Pres} (hw : P.wellDeclared = true) : P.presOK = true := by
  simp only [presOK, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine fun x hx => .inr ?_
  obtain ⟨h, hh, hmax⟩ := (P.refs.toFinset.filter (x ∈ P.ups ·)).exists_max_image (fun h => (P.ups h).length)
    ⟨x, by simp [hx, P.self_mem_ups]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hh hmax
  refine ⟨h, P.mem_holders.2 ?_, hh.2⟩
  suffices P.hasChild h = false by simp [isHolder, hh.1, this]
  by_contra hc
  obtain ⟨c, hq⟩ : ∃ c, (c, h) ∈ P.parent := by simpa [hasChild] using hc
  have hcr := (mentions_parent (wellDeclared_mentions _ hw) hq).1
  have hp : P.parentOf c = some h := by
    simp only [wellDeclared, Bool.and_eq_true, decide_eq_true_eq] at hw
    cases hf : P.parent.find? (fun p => p.1 == c) with
    | none => simpa using List.find?_eq_none.1 hf _ hq
    | some r =>
      have := List.inj_on_of_nodup_map hw.2 (List.mem_of_find?_eq_some hf) hq (by simpa using List.find?_some hf)
      simp [parentOf, hf, this]
  have ht := List.all_eq_true.1 (wellDeclared_term _ hw) c hcr
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_mem hcr).ne'
  have hu : P.ups c = c :: P.ups h := by
    simp only [hk, termB, hp] at ht
    simp only [ups, hk, upsF, hp, ← P.upsF_stable k h ht (k + 1) (by omega)]
  have := hmax c ⟨hcr, by simp [hu, hh.2]⟩
  simp only [hu, List.length_cons] at this
  omega

private theorem all_append_congr {α : Type} {l m : List α} {f p q : α → Bool} (hl : ∀ a ∈ l, f a = p a)
    (hm : ∀ a ∈ m, f a = q a) : (l ++ m).all f = (l.all p && m.all q) := by
  rw [List.all_append, Bool.eq_iff_iff]
  simp +contextual [hl, hm]

section
variable {P Q R R' : Pres} {I : List Nat}

theorem holder_above_iff (g : GlueOK P Q I) (hR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {x h : Nat} (hx : x ∈ R.refs) :
    h ∈ (P.glue Q).holders ∧ x ∈ (P.glue Q).ups h ↔ h ∈ R.holders ∧ x ∈ R.ups h := by
  have aux : ∀ {S S' : Pres}, (S = P ∨ S = Q) → (S' = P ∨ S' = Q) → (x ∈ S.refs → x ∈ S'.refs → x ∈ I) →
      x ∈ S.refs → h ∈ S'.holders → x ∈ S'.ups h → h ∈ S.holders ∧ x ∈ S.ups h := by
    intro S S' hS hS' hI hx hh hu
    have hs : S'.struct = true := wellDeclared_struct _ (by rcases hS' with rfl | rfl; exacts [g.wdP, g.wdQ])
    have hi := hI hx (ups_sub_refs hs (holders_sub hh).1 hu)
    obtain rfl := iface_bottom g hS' (holders_sub hh).1 hu hi
    exact ⟨by rcases hS with rfl | rfl; exacts [(iface_holders g hi).1, (iface_holders g hi).2], S.self_mem_ups _⟩
  have hu : ∀ {S : Pres}, (S = P ∨ S = Q) → h ∈ S.holders → (P.glue Q).ups h = S.ups h :=
    fun hS hh => ups_glue g hS (holders_sub hh).1
  rw [mem_holders_glue g]
  rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨hh | hh, hxh⟩
      · exact ⟨hh, hu (.inl rfl) hh ▸ hxh⟩
      · exact aux (.inl rfl) (.inr rfl) (g.shared x) hx hh (hu (.inr rfl) hh ▸ hxh)
    · exact fun ⟨hh, hxh⟩ => ⟨.inl hh, (hu (.inl rfl) hh).symm ▸ hxh⟩
  · constructor
    · rintro ⟨hh | hh, hxh⟩
      · exact aux (.inr rfl) (.inl rfl) (fun a b => g.shared x b a) hx hh (hu (.inl rfl) hh ▸ hxh)
      · exact ⟨hh, hu (.inr rfl) hh ▸ hxh⟩
    · exact fun ⟨hh, hxh⟩ => ⟨.inr hh, (hu (.inr rfl) hh).symm ▸ hxh⟩

theorem unsettled_glue_iff (g : GlueOK P Q I) (hR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {x : Nat} (hx : x ∈ R.refs) :
    x ∈ (P.glue Q).unsettled ↔ x ∈ R.unsettled := by
  have hm : ∀ {S : Pres}, S.wellDeclared = true → x ∈ S.unsettled → x ∈ S.refs := fun hw h => by
    have := wellDeclared_mentions _ hw
    simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1.2 x h
  simp only [glue, List.mem_append]
  rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact or_iff_left fun h => (g.ifQ x (g.shared x hx (hm g.wdQ h))).2.2.2.2 h
  · exact or_iff_right fun h => (g.ifP x (g.shared x (hm g.wdP h) hx)).2.2.2.2 h

private theorem edge_refs (g : GlueOK P Q I) (hR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {e : Edge} (he : e ∈ R.known) :
    e.1 ∈ R.refs ∧ e.2 ∈ R.refs :=
  mentions_edge (wellDeclared_mentions _ (by rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [g.wdP, g.wdQ])) (.inl he)

private theorem lic_glue_some (g : GlueOK P Q I) (hR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {a b : Nat}
    (ha : a ∈ R.refs) (hb : b ∈ R.refs) : (P.glue Q).lic (some a) (some b) = R.lic (some a) (some b) :=
  lic_glue g hR (by rintro _ ⟨⟩; exact ha) (by rintro _ ⟨⟩; exact hb)

theorem knownOK_glue (g : GlueOK P Q I) : (P.glue Q).knownOK = (P.knownOK && Q.knownOK) := by
  have side : ∀ {R R' : Pres}, (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P) → ∀ e ∈ R.known,
      ((P.glue Q).holders.any fun h => (P.glue Q).holders.any fun h' => decide (e.1 ∈ (P.glue Q).ups h) &&
        decide (e.2 ∈ (P.glue Q).ups h') && (P.glue Q).lic (some h) (some h')) =
      R.holders.any fun h => R.holders.any fun h' => decide (e.1 ∈ R.ups h) && decide (e.2 ∈ R.ups h') &&
        R.lic (some h) (some h') := by
    intro R R' hR e he
    have hr := edge_refs g hR he
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hh, h', hh', ⟨h1, h2⟩, hl⟩
      have a := (holder_above_iff g hR hr.1).1 ⟨hh, h1⟩
      have b := (holder_above_iff g hR hr.2).1 ⟨hh', h2⟩
      exact ⟨h, a.1, h', b.1, ⟨a.2, b.2⟩, lic_glue_some g hR (holders_sub a.1).1 (holders_sub b.1).1 ▸ hl⟩
    · rintro ⟨h, hh, h', hh', ⟨h1, h2⟩, hl⟩
      have a := (holder_above_iff g hR hr.1).2 ⟨hh, h1⟩
      have b := (holder_above_iff g hR hr.2).2 ⟨hh', h2⟩
      exact ⟨h, a.1, h', b.1, ⟨a.2, b.2⟩, (lic_glue_some g hR (holders_sub hh).1 (holders_sub hh').1).symm ▸ hl⟩
  exact all_append_congr (side (.inl ⟨rfl, rfl⟩)) (side (.inr ⟨rfl, rfl⟩))

theorem resolved_glue (g : GlueOK P Q I) : (P.glue Q).resolved = (P.resolved && Q.resolved) := by
  have edge : ∀ {R R' : Pres}, (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P) → ∀ e ∈ R.known,
      ((P.glue Q).isHolder e.1 && (P.glue Q).isHolder e.2 && !decide (e.1 ∈ (P.glue Q).unsettled) &&
        !decide (e.2 ∈ (P.glue Q).unsettled) && (P.glue Q).lic (some e.1) (some e.2)) =
      (R.isHolder e.1 && R.isHolder e.2 && !decide (e.1 ∈ R.unsettled) && !decide (e.2 ∈ R.unsettled) &&
        R.lic (some e.1) (some e.2)) := by
    intro R R' hR e he
    have hr := edge_refs g hR he
    have hR' : R = P ∨ R = Q := hR.imp And.left And.left
    simp only [isHolder_glue g hR' hr.1, isHolder_glue g hR' hr.2, unsettled_glue_iff g hR hr.1,
      unsettled_glue_iff g hR hr.2, lic_glue_some g hR hr.1 hr.2]
  have ref : ∀ {R R' : Pres}, (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P) → ∀ x ∈ R.refs,
      (decide (x ∈ (P.glue Q).unsettled) || (P.glue Q).holders.any fun h =>
        !decide (h ∈ (P.glue Q).unsettled) && decide (x ∈ (P.glue Q).ups h)) =
      (decide (x ∈ R.unsettled) || R.holders.any fun h => !decide (h ∈ R.unsettled) && decide (x ∈ R.ups h)) := by
    intro R R' hR x hx
    simp only [unsettled_glue_iff g hR hx]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, and_left_comm (b := _ ∉ _), holder_above_iff g hR hx]
    exact exists_congr fun h => and_congr_left fun hh => not_congr (unsettled_glue_iff g hR (holders_sub hh.1).1)
  have h := congrArg₂ and (all_append_congr (edge (.inl ⟨rfl, rfl⟩)) (edge (.inr ⟨rfl, rfl⟩)))
    (all_append_congr (ref (.inl ⟨rfl, rfl⟩)) (ref (.inr ⟨rfl, rfl⟩)))
  exact h.trans (by unfold resolved; ac_rfl)

theorem nonempty_glue_iff (g : GlueOK P Q I) :
    (∃ G, (P.glue Q).Completes G) ↔ (∃ G, P.Completes G) ∧ ∃ G, Q.Completes G := by
  simp [nonempty_iff, presOK_of_wellDeclared, glue_wellDeclared g, g.wdP, g.wdQ, knownOK_glue g]

end

theorem askSumm_eq_iff (R R' : Pres) (tP tQ bP bQ tP' tQ' bP' bQ' : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) :
    R.askSumm tP tQ bP bQ S T ℓ = R'.askSumm tP' tQ' bP' bQ' S T ℓ ↔
      (R.presOK && R.knownOK) = (R'.presOK && R'.knownOK) ∧ ((R.presOK && R.knownOK) = true →
        sRouteB (tP ++ tQ) S T ℓ = sRouteB (tP' ++ tQ') S T ℓ ∧ (sRouteB (tP ++ tQ) S T ℓ = true →
          R.resolved = R'.resolved ∧ (R.resolved = true →
            sRouteB (bP ++ bQ) S T ℓ = sRouteB (bP' ++ bQ') S T ℓ))) := by
  unfold askSumm
  generalize (R.presOK && R.knownOK) = c, (R'.presOK && R'.knownOK) = c', sRouteB (tP ++ tQ) S T ℓ = t,
    sRouteB (tP' ++ tQ') S T ℓ = t', R.resolved = r, R'.resolved = r', sRouteB (bP ++ bQ) S T ℓ = b,
    sRouteB (bP' ++ bQ') S T ℓ = b'
  cases c <;> cases c' <;> cases t <;> cases t' <;> cases r <;> cases r' <;> cases b <;> cases b' <;> simp

theorem ask_glue_eq_iff {P Q P' Q' : Pres} {I C : List Nat} (g : GlueOK P Q I) (hc : CutOK P Q I C)
    (g' : GlueOK P' Q' I) (hc' : CutOK P' Q' I C) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat)
    (htP : ∀ x, x ∈ summ (localTop P') C ℓ ↔ x ∈ summ (localTop P) C ℓ)
    (htQ : ∀ x, x ∈ summ (localTop Q') C ℓ ↔ x ∈ summ (localTop Q) C ℓ)
    (hbP : ∀ x, x ∈ summ (botPart P' (P'.glue Q').base 0) C ℓ ↔ x ∈ summ (botPart P (P.glue Q).base 0) C ℓ)
    (hbQ : ∀ x, x ∈ summ (botPart Q' (P'.glue Q').base P'.known.length) C ℓ ↔
      x ∈ summ (botPart Q (P.glue Q).base P.known.length) C ℓ) :
    (P'.glue Q').ask S T ℓ = (P.glue Q).ask S T ℓ ↔
      (P'.glue Q').knownOK = (P.glue Q).knownOK ∧ ((P'.glue Q').knownOK = true →
        sRouteB (summ (localTop P) C ℓ ++ summ (localTop Q) C ℓ) S T ℓ = true →
          (P'.glue Q').resolved = (P.glue Q).resolved) := by
  rw [ask_glue_stored g' hc' hS hT ℓ htP htQ hbP hbQ, ask_glue g hc hS hT ℓ, askSumm_eq_iff]
  simp [presOK_of_wellDeclared, glue_wellDeclared g, glue_wellDeclared g']

end Cascade.Form.Glue.CheckLocality
