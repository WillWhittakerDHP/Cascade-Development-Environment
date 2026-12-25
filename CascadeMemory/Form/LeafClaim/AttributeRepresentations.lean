import CascadeMemory.Form.LeafClaim.AttachmentSupport
import CascadeMemory.Form.LeafClaim.FlagExactness

/-!
# What a representation of the attributes of unnamed leaves preserves

* Flags on holders realize every joint profile of existential support facts, but on the greatest completion
  (`support_flags_iff`); on the supplied one they can fail (`no_fixed_graph_decoder`, `fixed_graph_flags_iff`).
* Matching each question separately, with a new valuation each time, can give each of two questions its right possible
  answers and still allow a joint profile that no situation has (`answers_not_profiles`).
* The answers to all shared-portion formulas on one known completion do not say which leaf has a feature
  (`answers_do_not_locate`).
* At a fixed completion, no claim about the bare completion says that some leaf of an occupied holder has a freely
  varying feature (`no_claim_for_free_feature`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.AttributeRepresentations
open _root_.Form _root_.Form.Pres AttachmentSupport FlagTranslation FlagTranslation.CodedFragment PortionFormulas
  PortionFormulas.OneHolder

theorem support_flags_iff (P : Pres) {enc : ℕ → ℕ} (hinj : enc.Injective) (Q : (ℕ → ℕ → Prop) → Prop) (fs : List ℕ) :
    ((∃ G w, P.Completes G ∧ Q (SomeSup P G w)) ↔
      ∃ G v, P.Completes G ∧ Q fun a x => (supC enc P a x).holds P G v) ∧
    ((∃ G w, P.Completes G ∧ Q (SomeSup P G w)) ↔
      ∃ G v, P.Completes G ∧ (coupleC enc P fs).holds P G v ∧ Q fun a x => (supC enc P a x).holds P G v) := by
  classical
  have read : ∀ G v, (fun a x => (supC enc P a x).holds P G v) = flagReading P fun a h => v.attr (enc a) h = true :=
    fun G v => by funext a x; simp [supC_iff, flagReading, P.mem_holders]
  have back : (∃ G v, P.Completes G ∧ Q fun a x => (supC enc P a x).holds P G v) →
      ∃ G w, P.Completes G ∧ Q (SomeSup P G w) := by
    rintro ⟨G, v, hG, h⟩
    obtain ⟨H, w, hH, h⟩ := (unrestricted_flag_family P Q).2 ⟨⟨G, hG⟩, _, read G v ▸ h⟩
    have e : SomeSup P H (fun a l => decide (w a l)) = Support P H w := by
      funext a x; simp [SomeSup, Support]
    exact ⟨H, _, hH, e ▸ h⟩
  have forth : (∃ G w, P.Completes G ∧ Q (SomeSup P G w)) →
      ∃ G v, P.Completes G ∧ (coupleC enc P fs).holds P G v ∧ Q fun a x => (supC enc P a x).holds P G v := by
    rintro ⟨G, w, hG, h⟩
    obtain ⟨⟨G, hG⟩, bits, h⟩ := (unrestricted_flag_family P Q).1 ⟨G, fun a l => w a l = true, hG, h⟩
    obtain ⟨h1, h2⟩ := P.nonempty_iff.1 ⟨G, hG⟩
    refine ⟨P.top, { val0 with attr := fun c h => decide (∃ a, enc a = c ∧ bits a h) }, P.top_completes h1 h2,
      coupleC_iff.2 fun h hh _ _ _ => ?_, ?_⟩
    · have hh := P.mem_holders.2 hh
      exact ⟨h, List.mem_append_left _ hh, P.den_top.2 ⟨hh, P.self_mem_ups h⟩⟩
    · rw [read]; simpa [hinj.eq_iff] using h
  exact ⟨⟨fun h => (forth h).imp fun _ ⟨v, h1, _, h2⟩ => ⟨v, h1, h2⟩, back⟩,
    forth, fun ⟨G, v, h1, _, h2⟩ => back ⟨G, v, h1, h2⟩⟩

theorem answers_not_profiles : let Φ : SF := .and (.some 0 2) (.co 0 1 2)
    (∀ χ ∈ [SF.some 0 2, .co 0 1 2], ∀ b : Bool, (∃ w, χ.holds OneHolder.P Gr w ↔ b = true) ∧
      ∃ v, (cF0 OneHolder.P Φ χ).holds OneHolder.P Gr v ↔ b = true) ∧
    (∃ v, (cF0 OneHolder.P Φ (.co 0 1 2)).holds OneHolder.P Gr v ∧
      ¬ (cF0 OneHolder.P Φ (.some 0 2)).holds OneHolder.P Gr v) ∧
    ¬ ∃ G w, (SF.co 0 1 2).holds OneHolder.P G w ∧ ¬ (SF.some 0 2).holds OneHolder.P G w := by
  intro Φ
  have e1 : cF0 OneHolder.P Φ (.some 0 2) = .or (.atom (.attr 0 2)) .ff := by decide
  have e2 : cF0 OneHolder.P Φ (.co 0 1 2) = .or .ff (.or (.atom (.attr 2 2)) .ff) := by decide
  have d : OneHolder.P.den Gr 2 100 := ⟨2, rfl, OneHolder.P.self_mem_ups _⟩
  have m : 100 ∈ Gr.leaves := by decide
  refine ⟨fun χ hχ b => ⟨⟨fun _ _ => b, ?_⟩, { val0 with attr := fun _ _ => b }, ?_⟩,
    ⟨{ val0 with attr := fun c _ => c == 2 }, ?_⟩, fun ⟨G, w, ⟨l, hl, hd, ha, _⟩, hn⟩ => hn ⟨l, hl, hd, ha⟩⟩
  · rcases List.mem_pair.1 hχ with rfl | rfl <;>
      exact ⟨fun ⟨_, _, _, h⟩ => by simpa using h, fun h => ⟨100, m, d, by simpa using h⟩⟩
  · rcases List.mem_pair.1 hχ with rfl | rfl <;> simp [e1, e2, Lf.holds, AHolds]
  · simp [e1, e2, Lf.holds, AHolds]

theorem answers_do_not_locate : ¬ ∃ pick : (SF → Prop) → ℕ, ∀ w : LVal,
    (SF.some 0 2).holds OneHolder.P (dupC Gr 100 101) w →
      w 0 (pick fun χ => χ.holds OneHolder.P (dupC Gr 100 101) w) = true := by
  rintro ⟨pick, h⟩
  let G := dupC Gr 100 101
  have den : ∀ x, OneHolder.P.den G x 101 ↔ OneHolder.P.den G x 100 := fun x => Iff.rfl
  have key : ∀ χ : SF, χ.holds OneHolder.P G (fun _ l => l == 100) ↔ χ.holds OneHolder.P G (fun _ l => l == 101) := by
    have hl : G.leaves = [101, 100] := rfl
    have hE : G.E = [] := rfl
    intro χ
    induction χ with
    | not p ih => exact not_congr ih
    | and p q ih ih' => exact and_congr ih ih'
    | or p q ih ih' => exact or_congr ih ih'
    | some | co => simp [SF.holds, SomeSup, CoSup, hl, den]
    | same => simp [SF.holds, SameSiteL, hE]
    | _ => exact Iff.rfl
  have occ : ∀ l ∈ G.leaves, (SF.some 0 2).holds OneHolder.P G (fun _ k => k == l) := fun l hl =>
    ⟨l, hl, ⟨2, by revert l; decide, OneHolder.P.self_mem_ups _⟩, by simp⟩
  have h1 := h _ (occ 100 (by decide))
  have h2 := h _ (occ 101 (by decide))
  rw [← funext fun χ => propext (key χ)] at h2
  exact absurd ((beq_iff_eq.1 h1).symm.trans (beq_iff_eq.1 h2)) (by decide)

theorem no_claim_for_free_feature {P : Pres} {G : Comp} {x : ℕ} (hx : P.Exists G x) (a : ℕ)
    (ρ : _root_.Form.LeafClaim.Env) (p : _root_.Form.LeafClaim.Claim) :
    ¬ ∀ w, _root_.Form.LeafClaim.Claim.holds P G ρ p ↔ (QF.exs x (.feat a)).holds P G w := by
  intro h
  obtain ⟨l, hl, hd⟩ := hx
  obtain ⟨_, _, _, h⟩ := (h fun _ _ => false).1 ((h fun _ _ => true).2 ⟨l, hl, hd, rfl⟩)
  exact Bool.noConfusion h

end Cascade.Form.LeafClaim.AttributeRepresentations
