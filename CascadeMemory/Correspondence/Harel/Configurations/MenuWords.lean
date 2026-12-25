import CascadeMemory.Correspondence.Harel.Configurations.MenuBlocks
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Words of guarded flips

For a menu whose only moves are its guarded flips, two configurations that share their present `A` and agree on every
single attempt agree after every word of attempts (`menuEquiv_iff_words`).  If they differ in `D`, neither `D` mode is
tested at their source, so no attempt fires on either and both stay as they are.  With an unguarded move this fails
(`unguarded_move_needs_sequences`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations.GuardedMenus

open Configurations
open Withdrawal.Ledgers.EntryLedger (Fut le_fut)

theorem menuEquiv_iff_words (available : AMode → DMode → Prop) (c c' : Cfg) :
    menuEquiv available c c' ↔
      Fut (fun S (t : Trans) => (t.fire S).1) (cmem AMode.B.blob)
        {t | ∃ s g, available s g ∧ t = ⟨s.blob, (flipA s).blob, some g.blob⟩} (ι c) (ι c') := by
  have present : ∀ c c' : Cfg, cmem AMode.B.blob (ι c) = cmem AMode.B.blob (ι c') ↔ viewA c = viewA c' := by decide
  have moves : ∀ (s : AMode) (g : DMode) (c : Cfg), ∃ d : Cfg,
      ((Trans.mk s.blob (flipA s).blob (some g.blob)).fire (ι c)).1 = ι d := by decide
  have stays : ∀ (s : AMode) (g : DMode) (c : Cfg), ¬ (s = c.1 ∧ g = c.2) →
      ((Trans.mk s.blob (flipA s).blob (some g.blob)).fire (ι c)).1 = ι c := by decide
  constructor
  · intro h
    refine le_fut (fun S S' => ∃ c c', S = ι c ∧ S' = ι c' ∧ menuEquiv available c c') ?_ ?_ ⟨c, c', rfl, rfl, h⟩
    · rintro _ _ ⟨c, c', rfl, rfl, h⟩
      exact (present c c').2 h.1
    · rintro _ _ _ ⟨s, g, hg, rfl⟩ ⟨c, c', rfl, rfl, h⟩
      rcases (menuEquiv_iff_eq_or available c c').1 h with rfl | ⟨e, hc, hc'⟩
      · obtain ⟨d, hd⟩ := moves s g c
        exact ⟨d, d, hd, hd, rfl, fun _ _ _ => rfl⟩
      · exact ⟨c, c', stays s g c (by rintro ⟨rfl, rfl⟩; exact hc hg),
          stays s g c' (by rintro ⟨rfl, rfl⟩; exact hc' (e ▸ hg)), h⟩
  · exact fun h => ⟨(present c c').1 (h [] (by simp)),
      fun s g hg => h [_] (List.forall_mem_singleton.2 ⟨s, g, hg, rfl⟩)⟩

end Cascade.Correspondence.Harel.Configurations.GuardedMenus
