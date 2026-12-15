import Form.JointPotential
open Cascade Cascade.Answer.Readings

namespace Form.Joint.JInput

/-- (A) The base field is immaterial between Potential and Frame: replacing crSpace's stratum by the
listed stratum `Base` changes neither relative readings nor fields. -/
theorem arch_base_immaterial (J : JInput) (q : JQ) (M : JSit → String → List Nat → Prop) :
    (({ J.crSpace q with base := J.Base } : Space JSit (String → List Nat → Prop) Ans).Relative M ↔
      (J.crSpace q).Relative M) ∧
    ({ J.crSpace q with base := J.Base } : Space JSit (String → List Nat → Prop) Ans).field M =
      (J.crSpace q).field M :=
  J.stratum_insensitive q (fun _ h => J.potential_base h)
    (fun _ h => ⟨h.dom, h.exist, h.comp, h.rep, h.typ⟩) M

/-- (B) listedSpace agrees on its stratum with the space (Base, WithinAll, crSpace.cons, crSpace.ans):
the listed space differs from crSpace-with-base-Base only in `within`. -/
theorem arch_listed_agreeOn (J : JInput) (q : JQ) :
    (J.listedSpace q).AgreeOn
      { base := J.Base, within := fun s σ => J.WithinAll s q σ,
        cons := (J.crSpace q).cons, ans := (J.crSpace q).ans } :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ hb σ => (J.consUnder_iff_slotCons hb σ).symm,
    fun _ _ _ => rfl⟩

/-- (C) The generic Space lemma both `exists_listedAdequate_iff` and `exists_adequate_iff` instantiate. -/
theorem _root_.Cascade.Answer.Readings.Space.arch_exists_adequate_iff {X Sig : Type}
    (S : Space X Sig Ans) (M0 : X → Sig) :
    (∃ v, S.Relative M0 ∧ ∀ M, S.Relative M → S.verdict M = v) ↔ S.Relative M0 ∧ S.Invariant := by
  constructor
  · rintro ⟨v, hs, h⟩; exact ⟨hs, Space.invariant_of_verdicts h⟩
  · rintro ⟨hs, hi⟩
    exact ⟨S.verdict M0, hs, fun M hM => by
      rw [Space.verdict_of_invariant hi hM, Space.verdict_of_invariant hi hs]⟩

example (J : JInput) (q : JQ) :
    (∃ v, J.SuppliedRelative q ∧ J.CRAdequate q v) ↔ J.SuppliedRelative q ∧ J.CRInvariant q :=
  (J.crSpace q).arch_exists_adequate_iff J.slotSem

example (J : JInput) (q : JQ) :
    (∃ v, J.ListedSuppliedRelative q ∧ J.ListedAdequate q v) ↔
      J.ListedSuppliedRelative q ∧ J.ListedInvariant q :=
  (J.listedSpace q).arch_exists_adequate_iff J.slotSem

/-- (D) Essential instances are the least sufficient site set: any set of instances on which
agreement forces the same contribution contains every essential instance. -/
theorem arch_essential_least (J : JInput) (s : JSit) (q : JQ) (I : String × List Nat → Prop)
    (hI : ∀ σ σ', (∀ p, I p → (σ p.1 p.2 ↔ σ' p.1 p.2)) → J.SameOut s q σ σ')
    (p : String × List Nat) (he : J.Essential s q p) : I p := by
  by_contra hp
  obtain ⟨σ, σ', hag, hn⟩ := he
  exact hn (hI σ σ' (fun x hx => hag x.1 x.2 (fun e => hp (by rw [← e]; exact hx))))

/-- (E) readInsts is a sufficient site set (so WithinAll is "within on a sufficient superset"). -/
example (J : JInput) (s : JSit) (q : JQ) (σ σ' : String → List Nat → Prop)
    (h : ∀ p, p ∈ J.readInsts s.ref q → (σ p.1 p.2 ↔ σ' p.1 p.2)) : J.SameOut s q σ σ' :=
  J.sameOut_of_read h

end Form.Joint.JInput
