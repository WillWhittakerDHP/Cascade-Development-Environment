import RECOVERIES.RelevancePilot.HistoricalCounting

open Form Form.Pres BookIIAttachment BookIIQ BookIIR
namespace RelevancePilot

def eraseLocal : LF → LF
  | .inFrom _ => .ff
  | .not p => .not (eraseLocal p)
  | .and p q => .and (eraseLocal p) (eraseLocal q)
  | .or p q => .or (eraseLocal p) (eraseLocal q)
  | .tt => .tt
  | .ff => .ff
  | .feat a => .feat a
  | .under x => .under x

theorem eraseLocal_free (p : LF) : (eraseLocal p).edgeFree = true := by
  induction p <;> simp_all [eraseLocal, LF.edgeFree]

theorem eraseLocal_sound {G : Comp} (h : G.E = []) (P : Pres) (w : LVal) (l : Nat) (p : LF) :
    (eraseLocal p).holds P G w l ↔ p.holds P G w l := by
  induction p <;> simp_all [eraseLocal, LF.holds]

def eraseInc : QF → QF
  | .exs x p => .exs x (eraseLocal p)
  | .alls x p => .alls x (eraseLocal p)
  | .not p => .not (eraseInc p)
  | .and p q => .and (eraseInc p) (eraseInc q)
  | .or p q => .or (eraseInc p) (eraseInc q)
  | .tt => .tt
  | .ff => .ff
  | .route s t n => .route s t n
  | .ex x => .ex x

theorem eraseInc_free (p : QF) : (eraseInc p).edgeFree = true := by
  induction p <;> simp_all [eraseInc, QF.edgeFree, eraseLocal_free]

theorem eraseInc_sound {G : Comp} (h : G.E = []) (P : Pres) (w : LVal) (p : QF) :
    (eraseInc p).holds P G w ↔ p.holds P G w := by
  induction p <;> simp_all [eraseInc, QF.holds, eraseLocal_sound h]

theorem edgeless_pair_agrees (p : QF) :
    p.holds OneHolder.P (dupC Gr 100 101) (dupW wr2 100 101) ↔ p.holds OneHolder.P Gr wr2 := by
  rw [← eraseInc_sound (G := dupC Gr 100 101) rfl, ← eraseInc_sound (G := Gr) rfl]
  exact CriticR.dup_invariant_routes (by decide) (by decide) (by simp [Gr]) (by simp [Gr])
    (eraseInc p) (eraseInc_free p)

theorem allQF_cannot_count :
    ¬ ∃ p : QF, ∀ G w, OneHolder.P.Completes G → (p.holds OneHolder.P G w ↔ AtMostOne OneHolder.P G w 2 30) := by
  rintro ⟨p, h⟩
  have one : AtMostOne OneHolder.P Gr wr2 2 30 := by
    intro l hl m hm _ _ _ _
    simp only [Gr, List.mem_singleton] at hl hm
    exact hl.trans hm.symm
  have two := (h _ _ Gr2_completes).1 ((edgeless_pair_agrees p).2 ((h _ _ Gr_completes).2 one))
  have eqn := two 101 (by decide) 100 (by decide)
    ⟨2, rfl, OneHolder.P.self_mem_ups _⟩ ⟨2, rfl, OneHolder.P.self_mem_ups _⟩ (by decide) (by decide)
  omega

end RelevancePilot
