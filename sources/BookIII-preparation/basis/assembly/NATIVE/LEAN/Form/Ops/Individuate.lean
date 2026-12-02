import Form.Ops.Revise

/-!
# Form.Ops.Individuate — introducing a fresh top-level referent

`introduce` declares a fresh top-level referent with an open interior, an open boundary and
unsettled existence (pure unfolding); answer fields of questions about the old referents are
unchanged (`fieldA_introduce_eq`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Individuate a fresh top-level referent (pure unfolding) -/

/-- Declare `x` as a fresh top-level referent with an open interior, an open boundary and unsettled
existence — e.g. an undeclared exterior member, or a role referent whose containment in the
bearer is *not* observed.  Nothing is connected to it. -/
def introduce (P : Pres) (x : Nat) : Pres :=
  { P with refs := P.refs ++ [x], openI := P.openI ++ [x], unsettled := P.unsettled ++ [x] }

/-- Executable premise: `x` is fresh and the presentation is sane. -/
def introB (P : Pres) (x : Nat) : Bool := !decide (x ∈ P.refs) && P.mentionsOK && P.struct && P.term

section Introduce
variable {P : Pres} {x : Nat}

theorem introB_spec (h : P.introB x = true) :
    x ∉ P.refs ∧ P.mentionsOK = true ∧ P.struct = true ∧ P.term = true := by
  simp only [introB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem parentOf_introduce (y : Nat) : (P.introduce x).parentOf y = P.parentOf y := rfl

theorem ups_introduce_old (h : P.introB x = true) {o : Nat} (ho : o ∈ P.refs) :
    (P.introduce x).ups o = P.ups o := by
  obtain ⟨_, _, _, ht⟩ := introB_spec h
  have hterm : P.termB P.refs.length o = true := by
    simp only [term, List.all_eq_true] at ht; exact ht o ho
  have hst := P.upsF_stable _ o hterm
  unfold ups
  have hlen : (P.introduce x).refs.length = P.refs.length + 1 := by simp [introduce]
  rw [hlen, upsF_congr P _ _ _ (fun y _ => parentOf_introduce y), hst _ (by omega)]

theorem ups_introduce_new (h : P.introB x = true) : (P.introduce x).ups x = [x] := by
  obtain ⟨hx, hm, _, _⟩ := introB_spec h
  have hp : P.parentOf x = none := by
    unfold parentOf
    rw [find_parent_none hm hx]; rfl
  unfold ups
  have hlen : (P.introduce x).refs.length = P.refs.length + 1 := by simp [introduce]
  rw [hlen]
  simp [upsF, parentOf_introduce, hp]

/-- The reduct: the introduced referent's leaves become undeclared exterior leaves. -/
def rx (x : Nat) (oa : Option Nat) : Option Nat := if oa = some x then none else oa

theorem mem_upsO_introduce (h : P.introB x = true) {oa : Option Nat}
    (ho : ∀ o, oa = some o → o ∈ P.refs ∨ o = x) {y : Nat} (hy : y ∈ P.refs) :
    y ∈ (P.introduce x).upsO oa ↔ y ∈ P.upsO (rx x oa) := by
  have hx := (introB_spec h).1
  cases oa with
  | none => simp [upsO, rx]
  | some o =>
    rcases ho o rfl with ho | rfl
    · have hne : o ≠ x := fun e => hx (e ▸ ho)
      simp only [rx, Option.some.injEq, hne, if_false, upsO, ups_introduce_old h ho]
    · simp only [rx, if_true, upsO, ups_introduce_new h, List.mem_singleton, List.not_mem_nil, iff_false]
      exact fun e => hx (e ▸ hy)

theorem lic_introduce (h : P.introB x = true) {oa oc : Option Nat}
    (ha : ∀ o, oa = some o → o ∈ P.refs ∨ o = x) (hc : ∀ o, oc = some o → o ∈ P.refs ∨ o = x) :
    (P.introduce x).lic oa oc = P.lic (rx x oa) (rx x oc) := by
  obtain ⟨_, hm, _, _⟩ := introB_spec h
  have tA := fun y hy => mem_upsO_introduce h ha (y := y) hy
  have tC := fun y hy => mem_upsO_introduce h hc (y := y) hy
  have tU : ∀ d y, d ∈ P.refs → (y ∈ (P.introduce x).ups d ↔ y ∈ P.ups d) :=
    fun d y hd => by rw [ups_introduce_old h hd]
  rw [Bool.eq_iff_iff, lic_iff, lic_iff]
  show ((¬ ∃ e ∈ P.excluded, _) ∧ ∀ y ∈ P.closedB, _) ↔ _
  constructor
  · rintro ⟨hx', hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun y hyc => ?_⟩
    · have hr := mentions_edge hm (Or.inr (Or.inr he))
      exact hx' ⟨e, he, (tA _ hr.1).2 h1, (tC _ hr.2).2 h2⟩
    · have hyr := mentions_closedB hm hyc
      rcases hall y hyc with hs | ⟨d, hd, h1, h2, h3⟩
      · left; rw [← tA y hyr, ← tC y hyr]; exact hs
      · right
        have hr := mentions_edge hm (Or.inr (Or.inl hd))
        exact ⟨d, hd, (tA _ hr.1).1 h1, (tC _ hr.2).1 h2, by rwa [tU _ _ hr.1, tU _ _ hr.2] at h3⟩
  · rintro ⟨hx', hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun y hyc => ?_⟩
    · have hr := mentions_edge hm (Or.inr (Or.inr he))
      exact hx' ⟨e, he, (tA _ hr.1).1 h1, (tC _ hr.2).1 h2⟩
    · have hyr := mentions_closedB hm hyc
      rcases hall y hyc with hs | ⟨d, hd, h1, h2, h3⟩
      · left; rw [tA y hyr, tC y hyr]; exact hs
      · right
        have hr := mentions_edge hm (Or.inr (Or.inl hd))
        exact ⟨d, hd, (tA _ hr.1).2 h1, (tC _ hr.2).2 h2, by rwa [tU _ _ hr.1, tU _ _ hr.2]⟩

theorem isHolder_introduce_old (h : P.introB x = true) {o : Nat} (ho : o ∈ P.refs) :
    (P.introduce x).isHolder o = P.isHolder o := by
  have hx := (introB_spec h).1
  have hne : o ≠ x := fun e => hx (e ▸ ho)
  simp [isHolder, introduce, hasChild, ho, hne]

theorem isPoint_introduce_old (h : P.introB x = true) {o : Nat} (ho : o ∈ P.refs) :
    (P.introduce x).isPoint o = P.isPoint o := by
  have hx := (introB_spec h).1
  have hne : o ≠ x := fun e => hx (e ▸ ho)
  simp [isPoint, introduce, hasChild, ho, hne]

/-- The reduct completion. -/
def redX (x : Nat) (G : Comp) : Comp := { G with owner := fun a => rx x (G.owner a) }

theorem owner_cases_introduce {G : Comp} (hG : (P.introduce x).Completes G) {a : Nat}
    (ha : a ∈ G.leaves) : ∀ o, G.owner a = some o → o ∈ P.refs ∨ o = x := by
  intro o ho
  have := mem_refs_of_isHolder _ (hG.own a ha o ho).1
  simpa [introduce] using this

theorem den_redX (h : P.introB x = true) {G : Comp} (hG : (P.introduce x).Completes G) {y a : Nat}
    (hy : y ∈ P.refs) (ha : a ∈ G.leaves) :
    (P.introduce x).den G y a ↔ P.den (redX x G) y a := by
  rw [den_iff_upsO, den_iff_upsO]
  exact mem_upsO_introduce h (owner_cases_introduce hG ha) hy

/-- **Introducing a referent is a pure unfolding**: the answer field of every old question is
unchanged. -/
theorem fieldA_introduce_eq (h : P.introB x = true) {S T : List Nat} (hS : ∀ y ∈ S, y ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : Nat) : (P.introduce x).fieldA S T ℓ = P.fieldA S T ℓ := by
  obtain ⟨hx, hm, hs, ht⟩ := introB_spec h
  apply Set.Subset.antisymm
  · rintro b ⟨G, hG, hb⟩
    have hred : P.Completes (redX x G) := by
      refine ⟨hG.edges, fun a ha o ho => ?_, fun y hy hu => ?_, fun e he => ?_, fun e he => ?_⟩
      · simp only [redX, rx] at ho
        split at ho
        · cases ho
        · rename_i hne
          have hc := owner_cases_introduce hG ha o ho
          have hor : o ∈ P.refs := hc.resolve_right (fun e => hne (by rw [ho, e]))
          rw [← isHolder_introduce_old h hor, ← isPoint_introduce_old h hor]
          exact hG.own a ha o ho
      · obtain ⟨a, ha, hd⟩ := hG.pres y (by simp [introduce, hy])
          (by simp only [introduce, List.mem_append, List.mem_singleton, not_or]
              exact ⟨hu, fun e => hx (e ▸ hy)⟩)
        exact ⟨a, ha, (den_redX h hG hy ha).1 hd⟩
      · obtain ⟨l1, l2⟩ := hG.edges e he
        have := hG.lic e he
        rw [lic_introduce h (owner_cases_introduce hG l1) (owner_cases_introduce hG l2)] at this
        exact this
      · obtain ⟨f, hf, h1, h2⟩ := hG.kn e (by simpa [introduce] using he)
        have hr := mentions_edge hm (Or.inl he)
        obtain ⟨l1, l2⟩ := hG.edges f hf
        exact ⟨f, hf, (den_redX h hG hr.1 l1).1 h1, (den_redX h hG hr.2 l2).1 h2⟩
    refine ⟨_, hred, ?_⟩
    rw [← hb]
    unfold Ans
    apply RouteP.congr_on (L := G.leaves) hG.edges
    · intro a ha
      exact ⟨fun ⟨y, hy, hd⟩ => ⟨y, hy, (den_redX h hG (hS y hy) ha).2 hd⟩,
        fun ⟨y, hy, hd⟩ => ⟨y, hy, (den_redX h hG (hS y hy) ha).1 hd⟩⟩
    · intro a ha
      exact ⟨fun ⟨y, hy, hd⟩ => ⟨y, hy, (den_redX h hG (hT y hy) ha).2 hd⟩,
        fun ⟨y, hy, hd⟩ => ⟨y, hy, (den_redX h hG (hT y hy) ha).1 hd⟩⟩
  · rintro b ⟨G, hG, hb⟩
    have hown : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → o ∈ P.refs := fun a ha o ho =>
      mem_refs_of_isHolder _ (hG.own a ha o ho).1
    have hdenE : ∀ y a, a ∈ G.leaves → ((P.introduce x).den G y a ↔ P.den G y a) := by
      intro y a ha
      rw [den_iff_upsO, den_iff_upsO]
      cases ho : G.owner a with
      | none => simp [upsO]
      | some o => simp [upsO, ups_introduce_old h (hown a ha o ho)]
    have hG' : (P.introduce x).Completes G := by
      refine ⟨hG.edges, fun a ha o ho => ?_, fun y hy hu => ?_, fun e he => ?_, fun e he => ?_⟩
      · rw [isHolder_introduce_old h (hown a ha o ho), isPoint_introduce_old h (hown a ha o ho)]
        exact hG.own a ha o ho
      · simp only [introduce, List.mem_append, List.mem_singleton, not_or] at hy hu
        rcases hy with hy | rfl
        · obtain ⟨a, ha, hd⟩ := hG.pres y hy hu.1
          exact ⟨a, ha, (hdenE y a ha).2 hd⟩
        · exact absurd rfl hu.2
      · obtain ⟨l1, l2⟩ := hG.edges e he
        have ho1 : ∀ o, G.owner e.1 = some o → o ∈ P.refs ∨ o = x := fun o ho => Or.inl (hown _ l1 o ho)
        have ho2 : ∀ o, G.owner e.2 = some o → o ∈ P.refs ∨ o = x := fun o ho => Or.inl (hown _ l2 o ho)
        rw [lic_introduce h ho1 ho2]
        have e1 : rx x (G.owner e.1) = G.owner e.1 := by
          unfold rx; split
          · rename_i hh; exact absurd (hown _ l1 x hh) hx
          · rfl
        have e2 : rx x (G.owner e.2) = G.owner e.2 := by
          unfold rx; split
          · rename_i hh; exact absurd (hown _ l2 x hh) hx
          · rfl
        rw [e1, e2]; exact hG.lic e he
      · obtain ⟨f, hf, h1, h2⟩ := hG.kn e (by simpa [introduce] using he)
        obtain ⟨l1, l2⟩ := hG.edges f hf
        exact ⟨f, hf, (hdenE _ _ l1).2 h1, (hdenE _ _ l2).2 h2⟩
    refine ⟨G, hG', ?_⟩
    rw [← hb]
    unfold Ans
    apply RouteP.congr_on (L := G.leaves) hG.edges
    · intro a ha
      exact ⟨fun ⟨y, hy, hd⟩ => ⟨y, hy, (hdenE y a ha).1 hd⟩, fun ⟨y, hy, hd⟩ => ⟨y, hy, (hdenE y a ha).2 hd⟩⟩
    · intro a ha
      exact ⟨fun ⟨y, hy, hd⟩ => ⟨y, hy, (hdenE y a ha).1 hd⟩, fun ⟨y, hy, hd⟩ => ⟨y, hy, (hdenE y a ha).2 hd⟩⟩

end Introduce

end Pres
end Form
