import CascadeMemory.DutyAssignment.Rules.WeakestRule
import CascadeMemory.DutyAssignment.Services.DivisionWindowChoice
import CascadeMemory.DutyAssignment.Services.VerdictClassifier

/-!
# A failed link between two parts, and a duty on the link

The lost call `(m, s, r, d) = (1, 1, 0, 0)` fails the service.  It breaches no duty when the link is unassigned, is no
history when sending and receipt are one event, is excluded by the transmission law, and is a breach located to the
channel when the channel has the duty `s → r` (`lost_call_readings`).  That duty is sound beside `m → s` and `r → d` and
clears the two intended nights, while no sound rule on `(s, r)` clears every success
(`channel_duty_clears_only_intended`).  With a coordinate for the presence of a connection, the lost call without one
breaches only the configuration's duty, and with one only the channel's (`missing_connection_vs_lost_call`).  The pump's
duty can be undetermined in each of the three ways of `undetermined_iff_field` (`undetermined_kinds_occur`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open WindowChoice LawTransport Correspondence.Transfer.FamilyTransfer

theorem lost_call_readings :
    h3 ∉ W ∧ (∀ j, h3 ∈ dutyB j) ∧ h3 ∉ Set.range embA ∧ {h3} ∩ ΓLaw = ∅ ∧
      ∀ K, LocatedTo {h3} chain K ↔ .channel ∈ K := by
  have hl : h3 ∉ ΓLaw := by simp [h3, ΓLaw]
  refine ⟨h3_not_W, fun j => by cases j <;> simp [h3, dutyB, imp], ?_, Set.singleton_inter_eq_empty.2 hl, fun K => ?_⟩
  · rintro ⟨x, hx⟩
    exact hl (hx ▸ embA_mem_law x)
  · simp only [LocatedTo, Set.mem_singleton_iff, forall_eq]
    refine ⟨?_, fun h => ⟨_, h, by simp [h3, chain, imp]⟩⟩
    rintro ⟨(_ | _ | _), hj, hn⟩
    · simp [h3, chain, imp] at hn
    · exact hj
    · simp [h3, chain, imp] at hn

theorem undetermined_kinds_occur [DecidablePred called] [DecidablePred delivered] :
    Answer.Field Eunk (polar called delivered) = {.no, .inapplicable} ∧
      Answer.Field {mk true true true true, mk true true true false} (polar called delivered) = {.no, .yes} ∧
      Answer.Field (insert (mk true true true true) Eunk) (polar called delivered) = {.no, .yes, .inapplicable} := by
  simp [Answer.Field, Eunk, polar, called, delivered, Set.image_insert_eq, Set.insert_comm, Set.pair_comm]

theorem channel_duty_clears_only_intended :
    let L := imp .m .s ∩ imp .r .d
    let p : Hist → Bool × Bool := fun x => (x .s, x .r)
    (∃ A, imp .s .r = p ⁻¹' A) ∧ (∃ x ∈ L, x ∉ imp .s .r) ∧ L ∩ imp .s .r ⊆ W ∧ Division.G ⊆ imp .s .r ∧
      ¬ ∃ A : Set (Bool × Bool), (∀ x ∈ L, p x ∈ A → x ∈ W) ∧ p '' (L ∩ W) ⊆ A := by
  refine ⟨⟨{q | q.1 = true → q.2 = true}, rfl⟩, ⟨h3, by simp [h3, imp]⟩, fun x hx hm => hx.1.2 (hx.2 (hx.1.1 hm)),
    ?_, ?_⟩
  · rintro x (rfl | rfl) <;> simp [h1, h2, imp]
  · rintro ⟨A, hs, hc⟩
    exact h3_not_W (hs h3 (by simp [h3, imp]) (hc ⟨mk false true false false, by simp [imp, W], rfl⟩))

/-- The chain duties with one more coordinate, `none`: a connection is in place.  Keeping it in place is the
configuration's duty (`none`); the channel owes `s → r` only of a connection that is there. -/
def connectedChain : Option Three → Set (Option Coord → Bool)
  | none => {x | x none = true}
  | some .channel => {x | x none = true → x ∘ some ∈ chain .channel}
  | some j => {x | x ∘ some ∈ chain j}

theorem connectedChain_sound : (⋂ j, connectedChain j) ⊆ {x | x ∘ some ∈ W} := fun _ hx =>
  have h := Set.mem_iInter.1 hx
  sound_chain ⟨trivial, Set.mem_iInter.2 fun
    | .controller => h (some .controller)
    | .channel => h (some .channel) (h none)
    | .pump => h (some .pump)⟩

theorem missing_connection_vs_lost_call (c : Bool) (K : Set (Option Three)) :
    LocatedTo {fun i => i.elim c h3} connectedChain K ↔ (if c then some .channel else none) ∈ K := by
  simp only [LocatedTo, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨(_ | _ | _ | _), hj, hn⟩ <;> cases c <;>
      simp_all [connectedChain, chain, imp, h3]
  · intro h
    refine ⟨_, h, ?_⟩
    cases c <;> simp [connectedChain, chain, imp, h3]

end Cascade.DutyAssignment.Services.Division
