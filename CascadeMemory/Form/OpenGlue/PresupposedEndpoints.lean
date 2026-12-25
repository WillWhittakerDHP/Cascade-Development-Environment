import CascadeMemory.Form.Glue.CheckLocality
import Form.LeafClaim
import Form.OpenGlue.Local

/-!
# Endpoints that may not exist

The split procedure declines a route question exactly when its inputs are outside its class or when, the checks passing,
yes is possible and the presentation is not resolved (`askLocal_declines_iff`).  An endpoint of unsettled existence is
outside the class.  Asked with the presupposition that the referents of a list `U` exist, such a question is still
answered from local summaries (`qVerdict_presupposed`), when settling the existence of `U` gives a presentation that is
resolved and puts the question in the class.  Yes and no are read from the pieces of the presentation with `U` settled,
whose top summary is the old one (`topSumm_settle`); *inapplicable* is a check like `knownOK`, on the holders not below
the absent referent (`absent_iff`).

In a list of endpoints one absent member does not make the route atom false, since another can carry the route
(`OneAbsent.verdicts`); all of one end absent does (`Cascade.Form.Pres.qAns_route_of_absent`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.PresupposedEndpoints
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open _root_.Form.Pres.Open.Split _root_.Form.LeafClaim

variable (σ : Split) (R : Pres) (U : List ℕ)

theorem askLocal_declines_iff (S T : List ℕ) (ℓ : ℕ) : (∃ m, σ.askLocal R S T ℓ = .unsupported m) ↔
    σ.classB R S T = false ∨ (R.presOK && R.knownOK) = true ∧ R.resolved = false ∧
      σ.yesWith R (σ.topSumm R ℓ) S T ℓ = true := by
  unfold askLocal askWith classB
  generalize R.wellDeclared = a, (S ++ T).all _ = b, settledB R S T = c, σ.innerB R S = d, σ.innerB R T = e,
    (R.presOK && R.knownOK) = f, σ.yesWith R _ S T ℓ = g, R.resolved = i, σ.botWith R _ S T ℓ = j
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases i <;> cases j <;> simp

/-- Some completion has no leaf of `y`: every settled referent, and each end of every known connection, has a holder
that is not below `y`, the two ends by a licensed pair. -/
def absentOK (y : ℕ) : Bool :=
  let H := R.holders.filter fun h => !decide (y ∈ R.ups h)
  R.refs.all (fun x => decide (x ∈ R.unsettled) || H.any fun h => decide (x ∈ R.ups h)) &&
    R.known.all fun e => H.any fun h => H.any fun h' =>
      decide (e.1 ∈ R.ups h) && decide (e.2 ∈ R.ups h') && R.lic (some h) (some h')

theorem absent_iff (y : ℕ) : (∃ G, R.Completes G ∧ ¬ R.Exists G y) ↔ absentOK R y = true := by
  simp only [absentOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨G, hG, hy⟩
    have own {a o} (ha : a ∈ G.leaves) (ho : G.owner a = some o) : o ∈ R.holders ∧ y ∉ R.ups o :=
      ⟨R.mem_holders.2 (hG.own a ha o ho).1, fun h => hy ⟨a, ha, o, ho, h⟩⟩
    refine ⟨fun x hx => or_iff_not_imp_left.2 fun hu => ?_, fun e he => ?_⟩
    · obtain ⟨a, ha, o, ho, hxo⟩ := hG.pres x hx hu
      exact ⟨o, own ha ho, hxo⟩
    · obtain ⟨f, hf, ⟨o, ho, h₁⟩, o', ho', h₂⟩ := hG.kn e he
      have hl := hG.edges f hf
      exact ⟨o, own hl.1 ho, o', own hl.2 ho', ⟨h₁, h₂⟩, by have := hG.lic f hf; rwa [ho, ho'] at this⟩
  · rintro ⟨hp, hk⟩
    let H := R.holders.filter fun h => !decide (y ∈ R.ups h)
    have mem {a} : a ∈ H ↔ a ∈ R.holders ∧ y ∉ R.ups a := by simp [H]
    refine ⟨⟨H, some, (H ×ˢ H).filter fun e => R.lic (some e.1) (some e.2)⟩,
      ⟨fun e he => ?_, ?_, fun x hx hu => ?_, fun e he => (List.mem_filter.1 he).2, fun e he => ?_⟩, ?_⟩
    · exact List.mem_product.1 (List.mem_filter.1 he).1
    · rintro a ha _ ⟨⟩
      exact ⟨R.mem_holders.1 (mem.1 ha).1, fun _ => rfl⟩
    · obtain ⟨h, hh, hxh⟩ := (hp x hx).resolve_left hu
      exact ⟨h, mem.2 hh, h, rfl, hxh⟩
    · obtain ⟨h, hh, h', hh', hx, hl⟩ := hk e he
      exact ⟨(h, h'), List.mem_filter.2 ⟨List.mem_product.2 ⟨mem.2 hh, mem.2 hh'⟩, hl⟩, ⟨h, rfl, hx.1⟩, h', rfl, hx.2⟩
    · rintro ⟨a, ha, _, ⟨⟩, hy⟩
      exact (mem.1 ha).2 hy

theorem topSumm_settle (ℓ : ℕ) : σ.topSumm (R.settle U) ℓ = σ.topSumm R ℓ := by
  have hh : (R.settle U).holders = R.holders := rfl
  have hs : σ.sside (R.settle U) = σ.sside R := by
    funext h; simp only [sside, outward, settle_lic, hh]; exact if_congr Iff.rfl rfl rfl
  have ho : (R.settle U).topOwner = R.topOwner := rfl
  have hub : (R.settle U).hub = R.hub := rfl
  simp only [topSumm, sealT_eq, topOutOf, outerOf, hs, hh, ho, hub, settle_lic]

theorem qVerdict_presupposed (hU : ∀ x ∈ U, x ∈ R.refs) {S T : List ℕ} {ℓ : ℕ}
    (hc : σ.classB (R.settle U) S T = true) (hr : (R.settle U).resolved = true) :
    R.qVerdict (.conj (U.map fun x => .atom (.ex x))) (.atom (.route S T ℓ)) = Cascade.Verdict.ofPoss
      ⟨R.knownOK && σ.yesWith (R.settle U) (σ.topSumm R ℓ) S T ℓ,
        R.knownOK && !σ.botWith (R.settle U) (σ.botSumm (R.settle U) ℓ) S T ℓ, U.any (absentOK R)⟩ := by
  simp only [classB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hw, -⟩, -⟩, hS⟩, hT⟩ := hc
  have hp := Glue.CheckLocality.presOK_of_wellDeclared hw
  have hk : (R.settle U).knownOK = R.knownOK := by simp only [knownOK, settle_ups, settle_lic]; rfl
  have hs := (R.settle U).wellDeclared_struct hw
  have pre : ∀ G v, (Lf.conj (U.map fun x => .atom (.ex x))).holds R G v ↔ ∀ x ∈ U, R.Exists G x := fun G v => by
    simp [Lf.holds_conj, Lf.holds, AHolds]
  have set : ∀ G, (R.settle U).Completes G ↔ R.Completes G ∧ ∀ x ∈ U, R.Exists G x := fun G =>
    completes_settle_iff.trans (and_congr_right fun _ => forall₂_congr fun x hx => by
      simp only [hU x hx, leafOf, Option.some.injEq, exists_eq_left', forall_const]; rfl)
  have ans : ∀ G, (R.settle U).Ans G S T ℓ ↔ R.Ans G S T ℓ := fun G => by simp only [Pres.Ans, settle_den]
  have val : ∀ p : Comp → Prop, (∃ G, ∃ _ : Val, p G) ↔ ∃ G, p G := fun p =>
    exists_congr fun G => ⟨fun ⟨_, h⟩ => h, fun h => ⟨val0, h⟩⟩
  have none : R.knownOK = false → ∀ G, ¬ (R.settle U).Completes G := fun h G hG => by
    have := ((R.settle U).nonempty_iff.1 ⟨G, hG⟩).2
    simp [hk, h] at this
  classical
  unfold qVerdict
  congr 2 <;> rw [Bool.eq_iff_iff, decide_eq_true_eq]
  · rw [qPossible_yes]
    simp only [Lf.holds, AHolds, pre]
    rw [val fun G => R.Completes G ∧ (∀ x ∈ U, R.Exists G x) ∧ R.Ans G S T ℓ]
    simp only [← and_assoc, ← set, ← ans]
    rw [possYes_iff, ans_top_iff, hk, hp, ← topSumm_settle σ R U]
    cases h : R.knownOK
    · simp
    · simp [σ.yesWith_eq (R.settle U) hp (hk.trans h) hS hT ℓ]
  · rw [qPossible_no]
    simp only [Lf.holds, AHolds, pre]
    rw [val fun G => R.Completes G ∧ (∀ x ∈ U, R.Exists G x) ∧ ¬ R.Ans G S T ℓ]
    simp only [← and_assoc, ← set, ← ans]
    cases h : R.knownOK
    · simpa using fun G hG => (none h G hG).elim
    · rw [possNo_iff _ hs hr, ans_bot_iff, σ.botWith_eq (R.settle U) hr hS hT ℓ]; simp
  · rw [qPossible_inap]
    simp only [Lf.holds, pre]
    rw [val fun G => R.Completes G ∧ ¬ ∀ x ∈ U, R.Exists G x, List.any_eq_true]
    simp only [← absent_iff]
    push Not
    exact ⟨fun ⟨G, hG, x, hx, h⟩ => ⟨x, hx, G, hG, h⟩, fun ⟨x, hx, G, hG, h⟩ => ⟨G, hG, x, hx, h⟩⟩

namespace OneAbsent

/-- Closed points `1`, `4`, `5`, the last of unsettled existence, with `1` known to connect to `4`. -/
def P : Pres := ⟨[1, 4, 5], [], [], [1, 4, 5], [5], [(1, 4)], [(1, 4)], []⟩

theorem verdicts : P.askQ .tt (.atom (.route [1] [4, 5] 1)) = some (.determined .yes) ∧
    P.askQ (.atom (.ex 5)) (.atom (.route [1] [4, 5] 1)) = some (.underdetermined ⟨true, false, true⟩) ∧
    P.askQ .tt (.atom (.route [1] [5] 1)) = some (.determined .no) := by decide

end OneAbsent
end Cascade.Form.OpenGlue.PresupposedEndpoints
