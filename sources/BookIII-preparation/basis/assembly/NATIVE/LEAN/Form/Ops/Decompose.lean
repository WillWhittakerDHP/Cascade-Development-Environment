import Form.Ops.Basic

/-!
# Form.Ops.Decompose — exposing the declared parts of a whole

`expose` decomposes an open whole into declared parts, keeping its identity.  The reduct `redC` maps new completions to old ones (`expose_red`), old questions are answered through it unchanged (`expose_ans`), and with parts of unsettled existence old answer fields are preserved exactly (`fieldA_expose_eq`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Expose the parts of a whole -/

/-- Declare `parts` (new referents) as parts of `w`.  `opn`: the parts' interiors are open
(otherwise they are points).  `present`: the parts are asserted to exist (otherwise their
existence is unsettled).  `w` keeps its identity and stays open (undeclared remainder allowed);
no connection is created or moved. -/
def expose (P : Pres) (w : Nat) (parts : List Nat) (opn present : Bool) : Pres :=
  { P with
    refs := P.refs ++ parts
    parent := P.parent ++ parts.map (fun p => (p, w))
    openI := P.openI ++ (if opn then parts else [])
    unsettled := P.unsettled ++ (if present then [] else parts) }

section ExposeProj
variable (P : Pres) (w : Nat) (parts : List Nat) (opn present : Bool)
@[simp] theorem expose_refs : (P.expose w parts opn present).refs = P.refs ++ parts := rfl
@[simp] theorem expose_parent :
    (P.expose w parts opn present).parent = P.parent ++ parts.map (fun p => (p, w)) := rfl
@[simp] theorem expose_openI :
    (P.expose w parts opn present).openI = P.openI ++ (if opn then parts else []) := rfl
@[simp] theorem expose_closedB : (P.expose w parts opn present).closedB = P.closedB := rfl
@[simp] theorem expose_maybe :
    (P.expose w parts opn present).unsettled = P.unsettled ++ (if present then [] else parts) := rfl
@[simp] theorem expose_known : (P.expose w parts opn present).known = P.known := rfl
@[simp] theorem expose_possible : (P.expose w parts opn present).possible = P.possible := rfl
@[simp] theorem expose_excluded : (P.expose w parts opn present).excluded = P.excluded := rfl
end ExposeProj

/-- The premises under which exposure is the operation described above. -/
structure ExposeOK (P : Pres) (w : Nat) (parts : List Nat) : Prop where
  w_ref : w ∈ P.refs
  w_open : w ∈ P.openI
  fresh : ∀ p ∈ parts, p ∉ P.refs
  /-- the new part names are distinct (otherwise a part would get two declared wholes) -/
  nodup : parts.Nodup
  ment : P.mentionsOK = true
  st : P.struct = true
  tm : P.term = true

/-- **The correspondence**: forget the exposed parts (their leaves are the whole's again). -/
def redC (w : Nat) (parts : List Nat) (G : Comp) : Comp :=
  { G with owner := fun a => (G.owner a).map (fun o => if o ∈ parts then w else o) }

def rd (w : Nat) (parts : List Nat) (o : Nat) : Nat := if o ∈ parts then w else o

section Expose
variable {P : Pres} {w : Nat} {parts : List Nat} {opn present : Bool}

theorem parentOf_expose_old (h : ExposeOK P w parts) {x : Nat} (hx : x ∉ parts) :
    (P.expose w parts opn present).parentOf x = P.parentOf x := by
  simp only [parentOf, expose_parent, List.find?_append]
  cases hf : P.parent.find? (fun p => p.1 == x) with
  | some q => simp
  | none =>
    simp only [Option.none_or]
    have : (parts.map (fun p => (p, w))).find? (fun p => p.1 == x) = none := by
      rw [List.find?_eq_none]
      intro q hq
      simp only [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      simp only [beq_iff_eq]; rintro rfl; exact hx hp
    simp [this]

theorem parentOf_expose_part (h : ExposeOK P w parts) {p : Nat} (hp : p ∈ parts) :
    (P.expose w parts opn present).parentOf p = some w := by
  simp only [parentOf, expose_parent, List.find?_append]
  have h1 : P.parent.find? (fun q => q.1 == p) = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]; rintro rfl
    exact h.fresh _ hp (mentions_parent h.ment hq).1
  rw [h1, Option.none_or]
  cases hf : (parts.map (fun p => (p, w))).find? (fun q => q.1 == p) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf (p, w) (List.mem_map.2 ⟨p, hp, rfl⟩))
  | some q =>
    have hm := List.mem_of_find?_eq_some hf
    simp only [List.mem_map] at hm
    obtain ⟨_, _, rfl⟩ := hm
    rfl

theorem ups_expose_old (h : ExposeOK P w parts) {o : Nat} (ho : o ∈ P.refs) :
    (P.expose w parts opn present).ups o = P.ups o := by
  have hterm : P.termB P.refs.length o = true := by
    have := h.tm; simp only [term, List.all_eq_true] at this; exact this o ho
  have hst := P.upsF_stable _ o hterm
  unfold ups
  have hlen : (P.expose w parts opn present).refs.length = P.refs.length + parts.length := by
    simp
  rw [hlen, upsF_congr P _ _ _ ?_, hst _ (by omega)]
  intro x hx
  rw [hst _ (by omega)] at hx
  have hxr := (P.struct_up h.st ho hx).1
  exact parentOf_expose_old h (fun hp => h.fresh x hp hxr)

theorem ups_expose_part (h : ExposeOK P w parts) {p : Nat} (hp : p ∈ parts) :
    (P.expose w parts opn present).ups p = p :: P.ups w := by
  have hterm : P.termB P.refs.length w = true := by
    have := h.tm; simp only [term, List.all_eq_true] at this; exact this w h.w_ref
  have hst := P.upsF_stable _ w hterm
  have hlen : (P.expose w parts opn present).refs.length = P.refs.length + parts.length := by
    simp
  have hpos : 0 < parts.length := List.length_pos_of_mem hp
  unfold ups
  rw [hlen]
  obtain ⟨k, hk⟩ : ∃ k, P.refs.length + parts.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (by omega : 0 < P.refs.length + parts.length)).symm⟩
  rw [hk]
  simp only [upsF, parentOf_expose_part h hp]
  rw [upsF_congr P _ _ _ ?_, hst _ (by omega)]
  intro x hx
  rw [hst _ (by omega)] at hx
  have hxr := (P.struct_up h.st h.w_ref hx).1
  exact parentOf_expose_old h (fun hp => h.fresh x hp hxr)

/-- Membership of an old referent in the containment chain is transported by `rd`. -/
theorem mem_ups_expose (h : ExposeOK P w parts) {o x : Nat}
    (ho : o ∈ P.refs ∨ o ∈ parts) (hx : x ∈ P.refs) :
    x ∈ (P.expose w parts opn present).ups o ↔ x ∈ P.ups (rd w parts o) := by
  rcases ho with ho | ho
  · have hnp : o ∉ parts := fun hp => h.fresh o hp ho
    simp only [rd, hnp, if_false, ups_expose_old h ho]
  · simp only [rd, ho, if_true, ups_expose_part h ho, List.mem_cons]
    constructor
    · rintro (rfl | h'); exact absurd hx (h.fresh _ ho); exact h'
    · exact Or.inr

theorem mem_upsO_expose (h : ExposeOK P w parts) {oa : Option Nat}
    (ho : ∀ o, oa = some o → o ∈ P.refs ∨ o ∈ parts) {x : Nat} (hx : x ∈ P.refs) :
    x ∈ (P.expose w parts opn present).upsO oa ↔ x ∈ P.upsO (oa.map (rd w parts)) := by
  cases oa with
  | none => simp [upsO]
  | some o => simpa [upsO] using mem_ups_expose h (ho o rfl) hx

theorem hasChild_expose_old {x : Nat} (hxw : x ≠ w) :
    (P.expose w parts opn present).hasChild x = P.hasChild x := by
  unfold hasChild
  rw [expose_parent, List.any_append]
  have : (parts.map (fun p => (p, w))).any (fun q => q.2 == x) = false := by
    rw [List.any_eq_false]
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq
    simpa using fun h' => hxw h'.symm
  rw [this, Bool.or_false]

theorem isHolder_expose_old (h : ExposeOK P w parts) {o : Nat} (ho : o ∈ P.refs) :
    (P.expose w parts opn present).isHolder o = P.isHolder o := by
  by_cases how : o = w
  · subst how
    have h1 : P.isHolder o = true := by simp [isHolder, ho, h.w_open]
    have h2 : (P.expose o parts opn present).isHolder o = true := by
      simp [isHolder, ho, h.w_open]
    rw [h1, h2]
  · have hnp : o ∉ parts := fun hp => h.fresh o hp ho
    unfold isHolder
    rw [hasChild_expose_old how]
    by_cases hi : o ∈ P.openI <;> simp [hi, hnp, ho]

theorem isPoint_expose_old (h : ExposeOK P w parts) {o : Nat} (ho : o ∈ P.refs) :
    (P.expose w parts opn present).isPoint o = P.isPoint o := by
  by_cases how : o = w
  · subst how
    simp [isPoint, h.w_open]
  · have hnp : o ∉ parts := fun hp => h.fresh o hp ho
    unfold isPoint
    rw [hasChild_expose_old how]
    by_cases hi : o ∈ P.openI <;> simp [hi, hnp, ho]

/-- Owners of leaves in an exposed completion are old referents or parts. -/
theorem owner_cases (h : ExposeOK P w parts) {G : Comp}
    (hG : (P.expose w parts opn present).Completes G) {a : Nat} (ha : a ∈ G.leaves) :
    ∀ o, G.owner a = some o → o ∈ P.refs ∨ o ∈ parts := by
  intro o ho
  have := mem_refs_of_isHolder _ (hG.own a ha o ho).1
  simpa using this

/-- **Licensing is transported by the reduct, exactly**: for owners among the old referents and
the new parts, licensing in the exposed presentation is licensing of the reduct owners.  (Closure
claims, the declared scope and exclusions mention old referents only, and an old referent lies
inside a part's leaf exactly when it lies inside the whole's.) -/
theorem lic_expose (h : ExposeOK P w parts) {oa oc : Option Nat}
    (ha : ∀ o, oa = some o → o ∈ P.refs ∨ o ∈ parts)
    (hc : ∀ o, oc = some o → o ∈ P.refs ∨ o ∈ parts) :
    (P.expose w parts opn present).lic oa oc = P.lic (oa.map (rd w parts)) (oc.map (rd w parts)) := by
  have tA := fun x hx => mem_upsO_expose (opn := opn) (present := present) h ha (x := x) hx
  have tC := fun x hx => mem_upsO_expose (opn := opn) (present := present) h hc (x := x) hx
  have tU : ∀ d x, d ∈ P.refs → (x ∈ (P.expose w parts opn present).ups d ↔ x ∈ P.ups d) :=
    fun d x hd => by rw [ups_expose_old h hd]
  rw [Bool.eq_iff_iff, lic_iff, lic_iff]
  simp only [expose_excluded, expose_closedB, expose_possible]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun x hxc => ?_⟩
    · have hr := mentions_edge h.ment (Or.inr (Or.inr he))
      exact hx ⟨e, he, (tA _ hr.1).2 h1, (tC _ hr.2).2 h2⟩
    · have hxr := mentions_closedB h.ment hxc
      rcases hall x hxc with hs | ⟨d, hd, h1, h2, h3⟩
      · left; rw [← tA x hxr, ← tC x hxr]; exact hs
      · right
        have hr := mentions_edge h.ment (Or.inr (Or.inl hd))
        refine ⟨d, hd, (tA _ hr.1).1 h1, (tC _ hr.2).1 h2, ?_⟩
        rwa [tU _ _ hr.1, tU _ _ hr.2] at h3
  · rintro ⟨hx, hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun x hxc => ?_⟩
    · have hr := mentions_edge h.ment (Or.inr (Or.inr he))
      exact hx ⟨e, he, (tA _ hr.1).1 h1, (tC _ hr.2).1 h2⟩
    · have hxr := mentions_closedB h.ment hxc
      rcases hall x hxc with hs | ⟨d, hd, h1, h2, h3⟩
      · left; rw [tA x hxr, tC x hxr]; exact hs
      · right
        have hr := mentions_edge h.ment (Or.inr (Or.inl hd))
        refine ⟨d, hd, (tA _ hr.1).2 h1, (tC _ hr.2).2 h2, ?_⟩
        rwa [tU _ _ hr.1, tU _ _ hr.2]

/-- The reduct does not move owners that are old referents. -/
theorem map_rd_old (h : ExposeOK P w parts) {oa : Option Nat} (ho : ∀ o, oa = some o → o ∈ P.refs) :
    oa.map (rd w parts) = oa := by
  cases oa with
  | none => rfl
  | some o =>
    have hnp : o ∉ parts := fun hp => h.fresh o hp (ho o rfl)
    simp [rd, hnp]

theorem den_redC (h : ExposeOK P w parts) {G : Comp}
    (hG : (P.expose w parts opn present).Completes G) {x a : Nat} (hx : x ∈ P.refs)
    (ha : a ∈ G.leaves) :
    (P.expose w parts opn present).den G x a ↔ P.den (redC w parts G) x a := by
  simp only [den, redC, Option.map_eq_some_iff]
  constructor
  · rintro ⟨o, ho, hxo⟩
    exact ⟨rd w parts o, ⟨o, ho, rfl⟩, (mem_ups_expose h (owner_cases h hG ha o ho) hx).1 hxo⟩
  · rintro ⟨o', ⟨o, ho, rfl⟩, hxo⟩
    exact ⟨o, ho, (mem_ups_expose h (owner_cases h hG ha o ho) hx).2 hxo⟩

/-- **Soundness of exposure**: the reduct of every new completion is an old completion. -/
theorem expose_red (h : ExposeOK P w parts) {G : Comp}
    (hG : (P.expose w parts opn present).Completes G) : P.Completes (redC w parts G) where
  edges := hG.edges
  own a ha o ho := by
    simp only [redC, Option.map_eq_some_iff] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := ho
    have hc := owner_cases h hG ha o₀ ho₀
    have hown := hG.own a ha o₀ ho₀
    by_cases hp : o₀ ∈ parts
    · simp only [rd, hp, if_true]
      refine ⟨by simp [isHolder, h.w_ref, h.w_open], fun hpt => ?_⟩
      simp [isPoint, h.w_open] at hpt
    · have ho₀r : o₀ ∈ P.refs := hc.resolve_right hp
      simp only [rd, hp, if_false]
      rw [← isHolder_expose_old h ho₀r, ← isPoint_expose_old h ho₀r]
      exact hown
  pres x hx hm := by
    have hm' : x ∉ (P.expose w parts opn present).unsettled := by
      simp only [expose_maybe, List.mem_append, not_or]
      refine ⟨hm, ?_⟩
      split
      · simp
      · exact fun hp => h.fresh x hp hx
    obtain ⟨a, ha, hd⟩ := hG.pres x (by simp [hx]) hm'
    exact ⟨a, ha, (den_redC h hG hx ha).1 hd⟩
  lic e he := by
    obtain ⟨h1, h2⟩ := hG.edges e he
    have := hG.lic e he
    rw [lic_expose h (owner_cases h hG h1) (owner_cases h hG h2)] at this
    exact this
  kn e he := by
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e (by simpa using he)
    have hr := mentions_edge h.ment (Or.inl he)
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (den_redC h hG hr.1 l1).1 h1, (den_redC h hG hr.2 l2).1 h2⟩

/-- **Old questions are answered through the reduct, unchanged** (`q' = q ∘ red` is computed,
not assumed). -/
theorem expose_ans (h : ExposeOK P w parts) {G : Comp}
    (hG : (P.expose w parts opn present).Completes G) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : Nat) :
    (P.expose w parts opn present).Ans G S T ℓ ↔ P.Ans (redC w parts G) S T ℓ := by
  unfold Ans
  apply RouteP.congr_on (L := G.leaves) hG.edges
  · intro a ha
    exact ⟨fun ⟨x, hx, hd⟩ => ⟨x, hx, (den_redC h hG (hS x hx) ha).1 hd⟩,
      fun ⟨x, hx, hd⟩ => ⟨x, hx, (den_redC h hG (hS x hx) ha).2 hd⟩⟩
  · intro a ha
    exact ⟨fun ⟨x, hx, hd⟩ => ⟨x, hx, (den_redC h hG (hT x hx) ha).1 hd⟩,
      fun ⟨x, hx, hd⟩ => ⟨x, hx, (den_redC h hG (hT x hx) ha).2 hd⟩⟩

/-- Exposure can only narrow the answer field of an old question. -/
theorem fieldA_expose_sub (h : ExposeOK P w parts) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : Nat) :
    (P.expose w parts opn present).fieldA S T ℓ ⊆ P.fieldA S T ℓ := by
  rintro b ⟨G, hG, hb⟩
  exact ⟨_, expose_red h hG, (expose_ans h hG hS hT ℓ).symm.trans hb⟩

/-- **Pure unfolding**: when the exposed parts' existence is unsettled, every old completion is
itself a new completion with the same answers, so old answer fields are preserved exactly. -/
theorem expose_cover (h : ExposeOK P w parts) {G : Comp} (hG : P.Completes G) :
    (P.expose w parts opn false).Completes G := by
  have hown : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → o ∈ P.refs := fun a ha o ho =>
    mem_refs_of_isHolder _ (hG.own a ha o ho).1
  have hups : ∀ o ∈ P.refs, (P.expose w parts opn false).ups o = P.ups o :=
    fun o ho => ups_expose_old h ho
  have hdenE : ∀ x a, a ∈ G.leaves → ((P.expose w parts opn false).den G x a ↔ P.den G x a) := by
    intro x a ha
    simp only [den]
    constructor
    · rintro ⟨o, ho, hx⟩; exact ⟨o, ho, by rwa [hups o (hown a ha o ho)] at hx⟩
    · rintro ⟨o, ho, hx⟩; exact ⟨o, ho, by rwa [hups o (hown a ha o ho)]⟩
  have hupsO : ∀ a ∈ G.leaves, (P.expose w parts opn false).upsO (G.owner a) = P.upsO (G.owner a) := by
    intro a ha
    cases ho : G.owner a with
    | none => rfl
    | some o => simp [upsO, hups o (hown a ha o ho)]
  refine ⟨hG.edges, ?_, ?_, ?_, ?_⟩
  · intro a ha o ho
    rw [isHolder_expose_old h (hown a ha o ho), isPoint_expose_old h (hown a ha o ho)]
    exact hG.own a ha o ho
  · intro x hx hm
    simp only [expose_refs, expose_maybe, List.mem_append, Bool.false_eq_true, if_false] at hx hm
    rcases hx with hx | hx
    · obtain ⟨a, ha, hd⟩ := hG.pres x hx (fun h' => hm (Or.inl h'))
      exact ⟨a, ha, (hdenE x a ha).2 hd⟩
    · exact absurd (Or.inr hx) hm
  · intro e he
    obtain ⟨l1, l2⟩ := hG.edges e he
    have ho1 : ∀ o, G.owner e.1 = some o → o ∈ P.refs := fun o ho => hown _ l1 o ho
    have ho2 : ∀ o, G.owner e.2 = some o → o ∈ P.refs := fun o ho => hown _ l2 o ho
    rw [lic_expose h (fun o ho => Or.inl (ho1 o ho)) (fun o ho => Or.inl (ho2 o ho)),
      map_rd_old h ho1, map_rd_old h ho2]
    exact hG.lic e he
  · intro e he
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e (by simpa using he)
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (hdenE _ _ l1).2 h1, (hdenE _ _ l2).2 h2⟩

theorem fieldA_expose_eq (h : ExposeOK P w parts) {S T : List Nat} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : Nat) :
    (P.expose w parts opn false).fieldA S T ℓ = P.fieldA S T ℓ := by
  apply Set.Subset.antisymm (fieldA_expose_sub h hS hT ℓ)
  rintro b ⟨G, hG, hb⟩
  refine ⟨G, expose_cover h hG, ?_⟩
  have hG' := expose_cover (opn := opn) h hG
  rw [expose_ans h hG' hS hT ℓ]
  -- the reduct of an old completion has the same answers
  have : P.Ans (redC w parts G) S T ℓ ↔ P.Ans G S T ℓ := by
    unfold Ans
    apply RouteP.congr_on (L := G.leaves) hG.edges
    · intro a ha
      have hn : ∀ o, G.owner a = some o → o ∉ parts := fun o ho hp =>
        h.fresh o hp (mem_refs_of_isHolder _ (hG.own a ha o ho).1)
      simp only [den, redC]
      constructor
      · rintro ⟨x, hx, o', ho', hxo⟩
        simp only [Option.map_eq_some_iff] at ho'
        obtain ⟨o, ho, rfl⟩ := ho'
        exact ⟨x, hx, o, ho, by simpa [hn o ho] using hxo⟩
      · rintro ⟨x, hx, o, ho, hxo⟩
        exact ⟨x, hx, o, by simp [ho, hn o ho], hxo⟩
    · intro a ha
      have hn : ∀ o, G.owner a = some o → o ∉ parts := fun o ho hp =>
        h.fresh o hp (mem_refs_of_isHolder _ (hG.own a ha o ho).1)
      simp only [den, redC]
      constructor
      · rintro ⟨x, hx, o', ho', hxo⟩
        simp only [Option.map_eq_some_iff] at ho'
        obtain ⟨o, ho, rfl⟩ := ho'
        exact ⟨x, hx, o, ho, by simpa [hn o ho] using hxo⟩
      · rintro ⟨x, hx, o, ho, hxo⟩
        exact ⟨x, hx, o, by simp [ho, hn o ho], hxo⟩
  rw [this]; exact hb

end Expose

end Pres
end Form
