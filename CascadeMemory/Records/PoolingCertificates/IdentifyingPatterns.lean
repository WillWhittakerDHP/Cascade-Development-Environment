import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# The order that suffices for every claim, and readings consulted separately

Every claim is locally refutable at order `d` over `B` exactly when each case of `B` is singled out in `B` by its values
at some `d` bays or fewer (`forall_locallyRefutable_iff`).  Order 0 suffices for a claim exactly when it has one truth
value throughout `B` (`locallyRefutable_zero_iff`).  When exactly one of four bays is good, order 1 suffices for every
claim (`Comparisons.MarkOrder.locallyRefutable_one`) and the claim that bay 0 is good needs it
(`Mark.not_locallyRefutable_zero_bay`), while the success of the plan that reads the mark first needs only order 0, by
`Mark.plan_wins`.

A family of one reading is determined by its order-1 record among such families (`same_single_iff`).  If the
observations of an adaptive plan that succeeds on every single reading are answered from different ones, it can name a
bay that is good in none of them (`Mark.plan_across_readings`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*}

theorem forall_locallyRefutable_iff {d : ℕ} {B : Family I V} :
    (∀ C, LocallyRefutable d B C) ↔
      ∀ x, B x → ∃ s : Finset I, s.card ≤ d ∧ ∀ y, B y → (∀ i ∈ s, x i = y i) → y = x := by
  constructor
  · intro h x hx
    obtain ⟨s, hs, r⟩ := h (· ≠ x) x hx (by simp)
    exact ⟨s, hs, fun y hy e => by_contra fun hne => r y hy hne e⟩
  · intro h C x hx hC
    obtain ⟨s, hs, r⟩ := h x hx
    exact ⟨s, hs, fun y hy hCy e => hC (r y hy e ▸ hCy)⟩

theorem locallyRefutable_zero_iff {B : Family I V} {C : Case I V → Prop} :
    LocallyRefutable 0 B C ↔ (∀ x, B x → C x) ∨ ∀ x, B x → ¬ C x := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨⟨x, hx, hC⟩, y, hy, hCy⟩ := hn
    obtain ⟨s, hs, r⟩ := h x hx hC
    exact r y hy hCy (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hs)])
  · rintro (h | h) x hx hC
    · exact (hC (h x hx)).elim
    · exact ⟨∅, by simp, fun y hy hCy => (h y hy hCy).elim⟩

theorem Mark.not_locallyRefutable_zero_bay : ¬ LocallyRefutable 0 ExactlyOne fun x => x 0 = true := by
  rw [locallyRefutable_zero_iff]
  rintro (h | h)
  · exact absurd (h (e 1) (exactlyOne_e 1)) (by simp [e])
  · exact h (e 0) (exactlyOne_e 0) (by simp [e])

theorem same_single_iff {d : ℕ} (hd : 1 ≤ d) {x y : Case I V} : Same d (· = x) (· = y) ↔ x = y := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact ⟨fun z hz _ _ => ⟨z, hz, fun _ _ => rfl⟩,
    fun z hz _ _ => ⟨z, hz, fun _ _ => rfl⟩⟩⟩
  obtain ⟨_, rfl, e⟩ := h.1 x rfl {i} (by simpa)
  exact e i (by simp)

theorem Mark.plan_across_readings : ∃ r : Obs → Case (Fin 4) Bool, (∀ o, ExactlyOne (r o)) ∧
    ∀ (o : Obs) (x : Case (Fin 4) Bool), r o (run (fun o' _ => ev o' (r o')) plan x) = false := by
  refine ⟨fun o : Option (Fin 4) => o.elim (e 2) fun _ => e 0, fun o => ?_, fun o x => ?_⟩
  · cases o <;> exact exactlyOne_e _
  · cases o <;> simp [run, Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.run, plan, ev, e]

end Cascade.Records.PoolingCertificates
