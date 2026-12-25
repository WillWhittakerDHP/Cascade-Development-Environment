import CascadeMemory.DutyAssignment.Services.Division

/-!
# The lost call under other windows, intended histories and admitted histories

* `lost_call_iff`: for the lost-call windows on the full cube, a sound clearing division exists iff
  `G` does not contain both a night with the mark reached and a night without delivery.
* `pump_sees_send`: if the pump's window is `{s, r, d}`, a sound clearing division exists for `G = {1111, 0000}`, and
  its canonical pump duty is breached by the lost call `1100`.
* `law_restricts_Eunk`, `law_blames_pump`: the evidence `Eunk`, with receipt unknown, meets the transmission law in
  `{1110}`, where the breach is located to the pump.
* `embA`: histories with one event for sending and receipt correspond to the histories under the transmission law, and
  the service, the duties and the intended histories correspond.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division.WindowChoice

open Form.Splits.LocalHull Division

/-! ## The lost call, for every `G` -/

theorem lost_call_iff (G' : Set Hist) :
    (∃ D : Two → Set Hist, WindowLocal win2 D ∧ Clears G' D ∧ Sound Set.univ W D) ↔
      ¬ ((∃ g ∈ G', g .m = true) ∧ (∃ g ∈ G', g .d = false)) := by
  rw [division]
  constructor
  · rintro h ⟨⟨g1, hg1, hm⟩, ⟨g2, hg2, hd⟩⟩
    have hx : mk (g1 .m) (g1 .s) (g2 .r) (g2 .d) ∈ H win2 G' := by
      intro j; cases j
      · refine ⟨g1, hg1, ?_⟩
        intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl <;> rfl
      · refine ⟨g2, hg2, ?_⟩
        intro i hi; simp only [win2, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl <;> rfl
    have := h ⟨Set.mem_univ _, hx⟩
    simp only [W, Set.mem_setOf_eq, mk_m, mk_d] at this
    rw [hd] at this; exact Bool.false_ne_true (this hm)
  · rintro hn x ⟨-, hx⟩ hm
    obtain ⟨g1, hg1, h1⟩ := hx .controller
    obtain ⟨g2, hg2, h2⟩ := hx .pump
    have e1 : x .m = g1 .m := h1 .m (by simp [win2])
    have e2 : x .d = g2 .d := h2 .d (by simp [win2])
    by_contra hd
    have hd' : g2 .d = «false» := by rw [← e2]; simpa using hd
    exact hn ⟨⟨g1, hg1, e1 ▸ hm⟩, ⟨g2, hg2, hd'⟩⟩

/-! ## A pump window that holds the sending -/

def winS : Two → Set Coord
  | .controller => {.m, .s}
  | .pump => {.s, .r, .d}

theorem hull_winS_G : H winS Division.G ⊆ Division.G := by
  intro x hx
  obtain ⟨g1, hg1, h1⟩ := hx .controller
  obtain ⟨g2, hg2, h2⟩ := hx .pump
  have em := h1 .m (by simp [winS]); have es := h1 .s (by simp [winS])
  have es' := h2 .s (by simp [winS]); have er := h2 .r (by simp [winS])
  have ed := h2 .d (by simp [winS])
  rw [eta x]
  rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;>
    simp_all [Division.G, Services.Division.h1, Services.Division.h2]

theorem pump_sees_send :
    (∃ D : Two → Set Hist, WindowLocal winS D ∧ Clears Division.G D ∧ Sound Set.univ W D) ∧
      h3 ∉ canon winS Division.G .pump := by
  constructor
  · rw [division]
    exact fun x hx => G_sub_W (hull_winS_G hx.2)
  · rintro ⟨g, hg, hag⟩
    have es := hag .s (by simp [winS]); have er := hag .r (by simp [winS])
    rcases hg with rfl | rfl <;> simp_all [h3, Services.Division.h1, Services.Division.h2]

/-! ## The transmission law when receipt is unknown -/

theorem law_restricts_Eunk : Eunk ∩ ΓLaw = {mk true true true false} := by
  ext x; constructor
  · rintro ⟨(rfl | rfl), hx⟩
    · rfl
    · simp [ΓLaw] at hx
  · intro hx; rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨Or.inl rfl, by simp [ΓLaw]⟩

theorem law_blames_pump : (Eunk ∩ ΓLaw).Nonempty ∧ LocatedTo (Eunk ∩ ΓLaw) dutyB {.pump} := by
  rw [law_restricts_Eunk]
  refine ⟨⟨_, rfl⟩, ?_⟩
  intro v hv; rw [Set.mem_singleton_iff] at hv; subst hv
  exact ⟨.pump, rfl, by simp [dutyB, imp]⟩

/-! ## One event for sending and receipt is the transmission law, along `HistA ≃ {s = r}` -/

def embA (x : HistA) : Hist := mk (x .m) (x .s) (x .s) (x .d)

theorem embA_mem_law (x : HistA) : embA x ∈ ΓLaw := by simp [embA, ΓLaw]

theorem embA_surj (y : Hist) (hy : y ∈ ΓLaw) : ∃ x, embA x = y := by
  refine ⟨mkA (y .m) (y .s) (y .d), ?_⟩
  simp only [ΓLaw, Set.mem_setOf_eq] at hy
  rw [eta y]; simp [embA, mkA, hy]

theorem embA_inj (x x' : HistA) (h : embA x = embA x') : x = x' := by
  funext i
  have hm := congrFun h .m; have hs := congrFun h .s; have hd := congrFun h .d
  cases i <;> simp_all [embA]

theorem embA_W (x : HistA) : embA x ∈ W ↔ x ∈ WA := by simp [embA, W, WA]

theorem embA_duty (x : HistA) (j : Two) : embA x ∈ dutyB j ↔ x ∈ dutyA j := by
  cases j <;> simp [embA, dutyB, dutyA, imp]

theorem embA_G : embA '' GA = Division.G := by
  ext y; constructor
  · rintro ⟨x, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mkA true true true, Or.inl rfl, by funext i; cases i <;> rfl⟩
    · exact ⟨mkA false false false, Or.inr rfl, by funext i; cases i <;> rfl⟩

end Cascade.DutyAssignment.Services.Division.WindowChoice

#print axioms Cascade.DutyAssignment.Services.Division.WindowChoice.lost_call_iff
#print axioms Cascade.DutyAssignment.Services.Division.WindowChoice.pump_sees_send
#print axioms Cascade.DutyAssignment.Services.Division.WindowChoice.law_blames_pump
#print axioms Cascade.DutyAssignment.Services.Division.WindowChoice.embA_G
