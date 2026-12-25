import Form.Witness
import CascadeMemory.Form.Pres.PointWalks

/-!
# When the bottom is itself a completion

The bottom is made from the known connections and the settled holders.  It completes the presentation exactly when the
known connections join holders under licence and every settled referent contains a settled holder or an end of a known
connection (`bot_completes_iff`).  `Form.Pres.resolved` also asks the ends of known connections to be settled, and is
not needed (`bot_completes_not_resolved`).  Whenever the bottom is a completion and containment is sound, it decides
whether no is possible, by `Cascade.Language.Completions.ans_of_ans_bot_struct`.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

theorem bot_completes_iff {P : Pres} : P.Completes P.bot ↔
    (∀ e ∈ P.known, P.isHolder e.1 = true ∧ P.isHolder e.2 = true ∧ P.lic (some e.1) (some e.2) = true) ∧
      ∀ x ∈ P.refs, x ∉ P.unsettled → ∃ h, x ∈ P.ups h ∧
        (P.isHolder h = true ∧ h ∉ P.unsettled ∨ ∃ e ∈ P.known, h = e.1 ∨ h = e.2) := by
  have edge {i} (hi : i < P.known.length) : (P.srcLeaf i, P.dstLeaf i) ∈ P.bot.E :=
    List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  constructor
  · refine fun h => ⟨fun e he => ?_, fun x hx hu => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := exists_kE he
      have hl := h.edges _ (edge hi)
      have := h.lic _ (edge hi)
      simp only [bot, P.botOwner_src hi, P.botOwner_dst hi] at this
      exact ⟨(h.own _ hl.1 _ (P.botOwner_src hi)).1, (h.own _ hl.2 _ (P.botOwner_dst hi)).1, this⟩
    · obtain ⟨a, ha, o, ho, hxo⟩ := h.pres x hx hu
      refine ⟨o, hxo, ?_⟩
      change P.botOwner a = some o at ho
      obtain ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩ := P.mem_botLeaves.1 ha
      · cases (P.botOwner_src hi).symm.trans ho; exact .inr ⟨_, P.kE_mem hi, .inl rfl⟩
      · cases (P.botOwner_dst hi).symm.trans ho; exact .inr ⟨_, P.kE_mem hi, .inr rfl⟩
      · cases (P.botOwner_core hh).symm.trans ho; exact .inl (P.mem_coreHolders.1 hh)
  · rintro ⟨hk, hp⟩
    refine ⟨P.bot_edges, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
    · change P.botOwner a = some o at ho
      obtain ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩ := P.mem_botLeaves.1 ha
      · cases (P.botOwner_src hi).symm.trans ho; exact ⟨(hk _ (P.kE_mem hi)).1, fun h => if_pos h⟩
      · cases (P.botOwner_dst hi).symm.trans ho; exact ⟨(hk _ (P.kE_mem hi)).2.1, fun h => if_pos h⟩
      · cases (P.botOwner_core hh).symm.trans ho; exact ⟨(P.mem_coreHolders.1 hh).1, fun h => if_pos h⟩
    · obtain ⟨h, hxh, hh | ⟨e, he, rfl | rfl⟩⟩ := hp x hx hu
      · have hh := P.mem_coreHolders.2 hh
        exact ⟨_, P.mem_botLeaves.2 (.inr ⟨h, hh, rfl⟩), h, P.botOwner_core hh, hxh⟩
      all_goals obtain ⟨i, hi, rfl⟩ := exists_kE he
      · exact ⟨_, (P.bot_edges _ (edge hi)).1, _, P.botOwner_src hi, hxh⟩
      · exact ⟨_, (P.bot_edges _ (edge hi)).2, _, P.botOwner_dst hi, hxh⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have hi := List.mem_range.1 hi
      simp only [bot, P.botOwner_src hi, P.botOwner_dst hi]
      exact (hk _ (P.kE_mem hi)).2.2
    · obtain ⟨i, hi, rfl⟩ := exists_kE he
      exact ⟨_, edge hi, ⟨_, P.botOwner_src hi, P.self_mem_ups _⟩, _, P.botOwner_dst hi, P.self_mem_ups _⟩

theorem bot_completes_not_resolved :
    let P : Pres := ⟨[1, 2], [], [], [], [1], [(1, 2)], [], []⟩
    P.Completes P.bot ∧ P.resolved = false :=
  ⟨(completesB_iff _ _).1 (by decide), by decide⟩

end Cascade.Form.Pres
