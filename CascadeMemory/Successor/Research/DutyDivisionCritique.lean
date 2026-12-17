import Research.DutyDivision

/-!
# Critique of je8trn4m (B055 critic-2): window choice, choice of G, and the remedies compared

1. `hull_mono`, `division_mono_G`: widening G never makes an undividable service dividable
   (the card's Open item, proved).
2. `lost_call_iff`: for the lost-call windows on the full cube, a sound clearing division exists iff
   G does not contain both a night with the mark reached and a night without delivery.
3. `pump_sees_send`: if the pump's window is {s, r, d} (it can read whether the call was sent),
   a sound clearing division exists for G = {1111, 0000} and its canonical pump duty is breached by
   the lost call 1100: window-locality attributes the lost call to a part that never received it.
4. `admit_G_idle`, `law_not_idle`: admitting only G makes the empty demand (no duties) sound;
   under the transmission law the empty demand is not sound. Restricting Γ to G and to {s = r} are
   different restrictions with different consequences.
5. `law_blames_pump`: with receipt unknown (Eunk), the law-restricted evidence Eunk ∩ {s = r} is
   {1110}, nonempty, and the breach is located to the pump alone.
6. `embA`: remedy (a) is remedy (b) transported along the bijection HistA ≃ {s = r}.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace B055.DutyDivisionCritique

open RR18.LocalHull B055.DutyDivision

section General
variable {ι J : Type} {X : ι → Type} (u : J → Set ι)

theorem hull_mono {G G' : Set (∀ i, X i)} (h : G ⊆ G') : H u G ⊆ H u G' := by
  intro x hx j
  obtain ⟨d, hd, hxd⟩ := hx j
  exact ⟨d, h hd, hxd⟩

/-- Widening G never makes an undividable service dividable. -/
theorem division_mono_G (Γ W : Set (∀ i, X i)) {G G' : Set (∀ i, X i)} (h : G ⊆ G')
    (hd : ∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Clears G' D ∧ Sound Γ W D) :
    ∃ D : J → Set (∀ i, X i), WindowLocal u D ∧ Clears G D ∧ Sound Γ W D := by
  rw [division] at hd ⊢
  exact fun x hx => hd ⟨hx.1, hull_mono u h hx.2⟩

end General

/-! ## 2. The lost call holds for every G with a high-water night and a no-delivery night -/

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
    have hd' : g2 .d = false := by rw [← e2]; simpa using hd
    exact hn ⟨⟨g1, hg1, e1 ▸ hm⟩, ⟨g2, hg2, hd'⟩⟩

/-! ## 3. Give the pump a view of the send: the lost call becomes the pump's breach -/

def winS : Two → Set Coord
  | .controller => {.m, .s}
  | .pump => {.s, .r, .d}

theorem hull_winS_G : H winS G ⊆ G := by
  intro x hx
  obtain ⟨g1, hg1, h1⟩ := hx .controller
  obtain ⟨g2, hg2, h2⟩ := hx .pump
  have em := h1 .m (by simp [winS]); have es := h1 .s (by simp [winS])
  have es' := h2 .s (by simp [winS]); have er := h2 .r (by simp [winS])
  have ed := h2 .d (by simp [winS])
  rw [eta x]
  rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl <;>
    simp_all [G, B055.DutyDivision.h1, B055.DutyDivision.h2]

theorem pump_sees_send :
    (∃ D : Two → Set Hist, WindowLocal winS D ∧ Clears G D ∧ Sound Set.univ W D) ∧
      h3 ∉ canon winS G .pump := by
  constructor
  · rw [division]
    exact fun x hx => G_sub_W (hull_winS_G hx.2)
  · rintro ⟨g, hg, hag⟩
    have es := hag .s (by simp [winS]); have er := hag .r (by simp [winS])
    rcases hg with rfl | rfl <;> simp_all [h3, B055.DutyDivision.h1, B055.DutyDivision.h2]

/-! ## 4. Admitting only G versus the transmission law -/

/-- The empty demand: no part has any duty. -/
def idle : Two → Set Hist := fun _ => Set.univ

theorem admit_G_idle : WindowLocal win2 idle ∧ Clears G idle ∧ Sound G W idle := by
  refine ⟨fun _ _ _ _ => Iff.rfl, fun _ _ => Set.mem_iInter.2 fun _ => trivial, ?_⟩
  exact fun x hx => G_sub_W hx.1

theorem law_not_idle : ¬ Sound ΓLaw W idle := by
  intro h
  have := h ⟨(show mk true false false false ∈ ΓLaw by simp [ΓLaw]),
    Set.mem_iInter.2 fun _ => trivial⟩
  simp [W] at this

/-! ## 5. An unwarranted law blames the pump when receipt is unknown -/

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

/-! ## 6. Remedy (a) is remedy (b) transported along HistA ≃ {s = r} -/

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

theorem embA_G : embA '' GA = G := by
  ext y; constructor
  · rintro ⟨x, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mkA true true true, Or.inl rfl, by funext i; cases i <;> rfl⟩
    · exact ⟨mkA false false false, Or.inr rfl, by funext i; cases i <;> rfl⟩

end B055.DutyDivisionCritique

#print axioms B055.DutyDivisionCritique.division_mono_G
#print axioms B055.DutyDivisionCritique.lost_call_iff
#print axioms B055.DutyDivisionCritique.pump_sees_send
#print axioms B055.DutyDivisionCritique.admit_G_idle
#print axioms B055.DutyDivisionCritique.law_not_idle
#print axioms B055.DutyDivisionCritique.law_blames_pump
#print axioms B055.DutyDivisionCritique.embA_G
