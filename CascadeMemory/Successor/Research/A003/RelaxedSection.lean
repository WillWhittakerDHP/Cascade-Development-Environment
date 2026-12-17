import Organization.Redescription.Joint
import Organization.Redescription

/-!
# A003 — relaxed sections: extras may be settled points

`Organization.Redescription.Gen.Section` requires every extra fine holder to be a **non-point**
(`extras_holder : P.isHolder h ∧ P.isPoint h = false`), because its lift gives each extra the fresh
leaf `fresh G + h`, and a point must be its own single leaf (`Completes.own`: a leaf owned by a point
`o` is the leaf `o`).

`RelSection` drops `P.isPoint h = false`.  A point extra `h` receives the leaf `h` itself.  That
leaf name can collide with a leaf of the coarse completion, so the lift first renames the coarse
completion admissibly (`Form.Pres.rename`): leaves owned by a coarse point stay (they must), every other
leaf is shifted past every extra.  The only collision left is a coarse point leaf `h` equal to a
point extra `h`; the new premise `extras_point` (a point extra that is also a coarse point is its own
chosen holder) makes the two owners agree there.  It is automatic when the fine containment is
sound (`extras_point_auto`).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Research.A003.RelaxedSection
open Form Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint

/-- **A relaxed section**: as `Section`, except that extras may be points (premise `extras_holder`
weakened to `P.isHolder h`), with the side premise `extras_point`. -/
structure RelSection {P Pc : Pres} (K : Coarsening P Pc) where
  sec : Nat → Nat
  extras : List Nat
  sec_holder : ∀ o, Pc.isHolder o = true → P.isHolder (sec o) = true ∧ K.cmap (sec o) = o ∧
    (P.isPoint (sec o) = true → Pc.isPoint o = true)
  extras_holder : ∀ h ∈ extras, P.isHolder h = true
  extras_point : ∀ h ∈ extras, P.isPoint h = true → Pc.isPoint h = true → sec h = h
  pres : ∀ x ∈ P.refs, x ∉ P.unsettled → (∃ h ∈ extras, x ∈ P.ups h) ∨
    ∃ y ∈ Pc.refs, y ∉ Pc.unsettled ∧ ∀ o, Pc.isHolder o = true → y ∈ Pc.ups o → x ∈ P.ups (sec o)
  lic : ∀ oa oc, HolderOpt Pc oa → HolderOpt Pc oc → Pc.lic oa oc = true →
    P.lic (oa.map sec) (oc.map sec) = true
  kn : ∀ e ∈ P.known, ∃ e' ∈ Pc.known,
    (∀ o, Pc.isHolder o = true → e'.1 ∈ Pc.ups o → e.1 ∈ P.ups (sec o)) ∧
    (∀ o, Pc.isHolder o = true → e'.2 ∈ Pc.ups o → e.2 ∈ P.ups (sec o))

/-- **Every section is a relaxed section.** -/
def ofSection {P Pc : Pres} {K : Coarsening P Pc} (Sc : Section K) : RelSection K where
  sec := Sc.sec
  extras := Sc.extras
  sec_holder := Sc.sec_holder
  extras_holder h hh := (Sc.extras_holder h hh).1
  extras_point h hh hp := by
    have := (Sc.extras_holder h hh).2; rw [hp] at this; cases this
  pres := Sc.pres
  lic := Sc.lic
  kn := Sc.kn

/-- **The side premise is automatic for sound fine containment**: a fine holder whose image is a
point `h` that is also a fine point is `h` itself. -/
theorem extras_point_auto {P Pc : Pres} (K : Coarsening P Pc) (hs : P.struct = true) {h s : Nat}
    (hp : P.isPoint h = true) (hpc : Pc.isPoint h = true) (hsh : P.isHolder s = true)
    (hc : K.cmap s = h) : s = h := by
  have hr : h ∈ Pc.refs := Pc.mem_refs_of_isHolder (Pc.isHolder_of_isPoint hpc)
  have : h ∈ P.ups s := (K.ups s hsh h hr).1 (by rw [hc]; exact Pc.self_mem_ups h)
  exact P.point_bottom hs (P.mem_refs_of_isHolder hsh) this hp

/-- The executable certificate of a relaxed section (`sectionB` with the extras clause relaxed). -/
def relSectionB {P Pc : Pres} (K : Coarsening P Pc) (sec : Nat → Nat) (extras : List Nat) : Bool :=
  Pc.holders.all (fun o => P.isHolder (sec o) && K.cmap (sec o) == o && (!P.isPoint (sec o) || Pc.isPoint o)) &&
  extras.all (fun h => P.isHolder h && (!P.isPoint h || !Pc.isPoint h || sec h == h)) &&
  P.refs.all (fun x => decide (x ∈ P.unsettled) || extras.any (fun h => decide (x ∈ P.ups h)) ||
    Pc.refs.any (fun y => !decide (y ∈ Pc.unsettled) &&
      Pc.holders.all (fun o => !decide (y ∈ Pc.ups o) || decide (x ∈ P.ups (sec o))))) &&
  optsAll Pc (fun oa => optsAll Pc (fun oc => !Pc.lic oa oc || P.lic (oa.map sec) (oc.map sec))) &&
  P.known.all (fun e => Pc.known.any (fun e' => Pc.holders.all (fun o =>
    (!decide (e'.1 ∈ Pc.ups o) || decide (e.1 ∈ P.ups (sec o))) &&
    (!decide (e'.2 ∈ Pc.ups o) || decide (e.2 ∈ P.ups (sec o))))))

/-- **The relaxed certificate is sound.** -/
def RelSection.ofCheck {P Pc : Pres} (K : Coarsening P Pc) (sec : Nat → Nat) (extras : List Nat)
    (h : relSectionB K sec extras = true) : RelSection K where
  sec := sec
  extras := extras
  sec_holder o ho := by
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.1 o (Pc.mem_holders.2 ho)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    refine ⟨this.1.1, this.1.2, fun hp => ?_⟩
    rcases this.2 with h' | h'
    · rw [hp] at h'; cases h'
    · exact h'
  extras_holder hh hm := by
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.2 hh hm
    revert this; cases P.isHolder hh <;> simp
  extras_point hh hm hp hpc := by
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.1.2 hh hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    rcases this.2 with (h' | h') | h'
    · rw [hp] at h'; cases h'
    · rw [hpc] at h'; cases h'
    · exact h'
  pres x hx hu := by
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true] at h
    have := h.1.1.2 x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at this
    rcases this with (h' | h') | h'
    · exact absurd h' hu
    · exact Or.inl h'
    · obtain ⟨y, hy, hyu, hall⟩ := h'
      refine Or.inr ⟨y, hy, hyu, fun o ho hyo => ?_⟩
      rcases hall o (Pc.mem_holders.2 ho) with h'' | h''
      · exact absurd hyo h''
      · exact h''
  lic oa oc ha hc hl := by
    simp only [relSectionB, Bool.and_eq_true] at h
    have := (optsAll_iff.1 ((optsAll_iff.1 h.1.2) oa ha)) oc hc
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h' | h'
    · rw [hl] at h'; cases h'
    · exact h'
  kn e he := by
    simp only [relSectionB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨e', he', hall⟩ := h.2 e he
    refine ⟨e', he', fun o ho h1 => ?_, fun o ho h2 => ?_⟩
    · have := (hall o (Pc.mem_holders.2 ho))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      rcases this.1 with h' | h'
      · exact absurd h1 h'
      · exact h'
    · have := (hall o (Pc.mem_holders.2 ho))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      rcases this.2 with h' | h'
      · exact absurd h2 h'
      · exact h'

namespace RelSection
variable {P Pc : Pres} {K : Coarsening P Pc} (R : RelSection K)

local notation "fresh" => Organization.Redescription.fresh

theorem lt_fresh' {G : Comp} {a : Nat} (ha : a ∈ G.leaves) : a < fresh G := by
  have := Organization.Redescription.le_sum_of_mem' ha
  unfold Organization.Redescription.fresh; omega


/-- A leaf owned by a coarse point (it must keep its name). -/
def pinned (Pc : Pres) (G : Comp) (a : Nat) : Bool := (G.owner a).any Pc.isPoint

/-- The shift: past every leaf of `G` and every extra. -/
def shiftM (G : Comp) : Nat := fresh G + R.extras.sum

def ρ (G : Comp) (a : Nat) : Nat := if pinned Pc G a then a else a + R.shiftM G
def ι (G : Comp) (b : Nat) : Nat := if b < R.shiftM G then b else b - R.shiftM G

/-- The renamed coarse completion. -/
def G' (G : Comp) : Comp := rename (R.ρ G) (R.ι G) G

/-- The base of the fresh leaves of non-point extras. -/
def F (G : Comp) : Nat := fresh (R.G' G) + R.extras.sum

/-- The leaf an extra receives: a point its own name, a non-point a fresh leaf. -/
def leafOf (G : Comp) (h : Nat) : Nat := if P.isPoint h = true then h else R.F G + h

/-- **The relaxed lift.** -/
def lift (G : Comp) : Comp :=
  ⟨R.extras.map (R.leafOf G) ++ (R.G' G).leaves,
    fun a => if a ∈ R.extras ∧ P.isPoint a = true then some a
      else if R.F G ≤ a ∧ a - R.F G ∈ R.extras then some (a - R.F G)
      else ((R.G' G).owner a).map R.sec,
    (R.G' G).E⟩

theorem renameOK {G : Comp} (hG : Pc.Completes G) : RenameOK Pc G (R.ρ G) (R.ι G) where
  inv a ha := by
    have := lt_fresh' ha
    unfold ρ ι shiftM
    by_cases hp : pinned Pc G a = true
    · rw [if_pos hp, if_pos (by omega)]
    · rw [if_neg hp, if_neg (by omega)]; omega
  fix a _ o ho hp := by
    have : pinned Pc G a = true := by simp [pinned, ho, hp]
    unfold ρ; rw [if_pos this]

theorem G'_completes {G : Comp} (hG : Pc.Completes G) : Pc.Completes (R.G' G) :=
  rename_completes hG (R.renameOK hG)

/-- A leaf of the renamed completion that is the name of a point extra is a coarse point owned by
itself. -/
theorem G'_point_extra {G : Comp} (hG : Pc.Completes G) {b : Nat} (hb : b ∈ (R.G' G).leaves)
    (hx : b ∈ R.extras) : (R.G' G).owner b = some b ∧ Pc.isPoint b = true := by
  simp only [G', rename, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have hle := Organization.Redescription.le_sum_of_mem' hx
  have hf : 0 < fresh G := by unfold Organization.Redescription.fresh; omega
  by_cases hp : pinned Pc G a = true
  · have hρ : R.ρ G a = a := by unfold ρ; rw [if_pos hp]
    rw [hρ] at hle ⊢
    have hinv := (R.renameOK hG).inv a ha
    rw [hρ] at hinv
    simp only [pinned, Option.any_eq_true] at hp
    obtain ⟨o, ho, hpo⟩ := hp
    have hao := (hG.own a ha o ho).2 hpo
    subst hao
    refine ⟨?_, hpo⟩
    show G.owner (R.ι G a) = some a
    rw [hinv]; exact ho
  · exfalso
    have : R.ρ G a = a + R.shiftM G := by unfold ρ; rw [if_neg hp]
    rw [this] at hle
    unfold shiftM at hle; omega

theorem extras_lt_F {G : Comp} {h : Nat} (hh : h ∈ R.extras) : h < R.F G := by
  have := Organization.Redescription.le_sum_of_mem' hh
  unfold F Organization.Redescription.fresh; omega

theorem G'_lt_F {G : Comp} {b : Nat} (hb : b ∈ (R.G' G).leaves) : b < R.F G := by
  have := lt_fresh' hb; unfold F; omega

theorem lift_owner_old {G : Comp} (hG : Pc.Completes G) {b : Nat} (hb : b ∈ (R.G' G).leaves) :
    (R.lift G).owner b = ((R.G' G).owner b).map R.sec := by
  have hlt := R.G'_lt_F hb
  simp only [lift]
  by_cases h1 : b ∈ R.extras ∧ P.isPoint b = true
  · rw [if_pos h1]
    obtain ⟨ho, hpc⟩ := R.G'_point_extra hG hb h1.1
    rw [ho]; simp [R.extras_point b h1.1 h1.2 hpc]
  · rw [if_neg h1, if_neg (by omega)]

theorem lift_owner_extra {G : Comp} {h : Nat} (hh : h ∈ R.extras) :
    (R.lift G).owner (R.leafOf G h) = some h := by
  simp only [lift, leafOf]
  by_cases hp : P.isPoint h = true
  · rw [if_pos hp, if_pos ⟨hh, hp⟩]
  · rw [if_neg hp]
    have hlt := R.extras_lt_F (G := G) hh
    have hn : ¬ (R.F G + h ∈ R.extras ∧ P.isPoint (R.F G + h) = true) := by
      rintro ⟨hm, -⟩
      have := R.extras_lt_F (G := G) hm; omega
    rw [if_neg hn, if_pos ⟨by omega, by simpa using hh⟩]; simp

/-- **Every coarse completion lifts to a fine completion** (relaxed section). -/
theorem lift_completes {G : Comp} (hG : Pc.Completes G) : P.Completes (R.lift G) := by
  have hG' := R.G'_completes hG
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · have := hG'.edges e he
    exact ⟨List.mem_append_right _ this.1, List.mem_append_right _ this.2⟩
  · rcases List.mem_append.1 ha with hx | hx
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
      rw [R.lift_owner_extra hh] at ho
      have hoh : h = o := Option.some.inj ho
      subst hoh
      refine ⟨R.extras_holder h hh, fun hp => ?_⟩
      simp [leafOf, hp]
    · rw [R.lift_owner_old hG hx] at ho
      cases hG'' : (R.G' G).owner a with
      | none => rw [hG''] at ho; cases ho
      | some o' =>
        rw [hG''] at ho
        simp only [Option.map_some, Option.some.injEq] at ho
        subst ho
        have hown := hG'.own a hx o' hG''
        obtain ⟨h1, h2, h3⟩ := R.sec_holder o' hown.1
        refine ⟨h1, fun hp => ?_⟩
        have hao : a = o' := hown.2 (h3 hp)
        have hpt := (K.holder (R.sec o') h1).2 (by rw [h2]; exact h3 hp)
        rw [hao]; exact h2.symm.trans hpt.2
  · rcases R.pres x hx hu with ⟨h, hh, hxh⟩ | ⟨y, hy, hyu, hall⟩
    · exact ⟨R.leafOf G h, List.mem_append_left _ (List.mem_map.2 ⟨h, hh, rfl⟩), h,
        R.lift_owner_extra hh, hxh⟩
    · obtain ⟨a, ha, o, ho, hyo⟩ := hG'.pres y hy hyu
      exact ⟨a, List.mem_append_right _ ha, R.sec o, by rw [R.lift_owner_old hG ha, ho]; rfl,
        hall o (hG'.own a ha o ho).1 hyo⟩
  · have hl := hG'.edges e he
    have h1 : HolderOpt Pc ((R.G' G).owner e.1) := fun o ho => (hG'.own _ hl.1 o ho).1
    have h2 : HolderOpt Pc ((R.G' G).owner e.2) := fun o ho => (hG'.own _ hl.2 o ho).1
    show P.lic ((R.lift G).owner e.1) ((R.lift G).owner e.2) = true
    rw [R.lift_owner_old hG hl.1, R.lift_owner_old hG hl.2]
    exact R.lic _ _ h1 h2 (hG'.lic e he)
  · obtain ⟨e', he', k1, k2⟩ := R.kn e he
    obtain ⟨f, hf, ⟨o1, ho1, hx1⟩, ⟨o2, ho2, hx2⟩⟩ := hG'.kn e' he'
    have hl := hG'.edges f hf
    exact ⟨f, hf, ⟨R.sec o1, by rw [R.lift_owner_old hG hl.1, ho1]; rfl,
        k1 o1 (hG'.own _ hl.1 o1 ho1).1 hx1⟩,
      ⟨R.sec o2, by rw [R.lift_owner_old hG hl.2, ho2]; rfl, k2 o2 (hG'.own _ hl.2 o2 ho2).1 hx2⟩⟩

/-- Coarsening the lift restores the owners of the renamed leaves. -/
theorem coarsen_lift_owner {G : Comp} (hG : Pc.Completes G) {b : Nat} (hb : b ∈ (R.G' G).leaves) :
    (K.coarsen (R.lift G)).owner b = (R.G' G).owner b := by
  simp only [Coarsening.coarsen]
  rw [R.lift_owner_old hG hb]
  cases ho : (R.G' G).owner b with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    exact (R.sec_holder o ((R.G'_completes hG).own b hb o ho).1).2.1

/-- **Route-conservativity from a relaxed section**: the coarsened lift answers every route question
as the coarse completion does. -/
theorem route_conservative {G : Comp} (hG : Pc.Completes G) (S T : List Nat) (ℓ : Nat) :
    Pc.Ans (K.coarsen (R.lift G)) S T ℓ ↔ Pc.Ans G S T ℓ := by
  have hG' := R.G'_completes hG
  rw [ans_congr Pc (G := K.coarsen (R.lift G)) (H := R.G' G) rfl
    (fun e he => ⟨R.coarsen_lift_owner hG (hG'.edges e he).1,
      R.coarsen_lift_owner hG (hG'.edges e he).2⟩) S T ℓ]
  exact ans_rename hG (R.renameOK hG) S T ℓ

/-- **A relaxed section gives joint conservativity.** -/
theorem jointConservative {P Pc : Pres} {K : Coarsening P Pc} (R : RelSection K) :
    JointConservative K :=
  (jointConservative_iff_lift K).2 fun _ hG =>
    ⟨R.lift _, R.lift_completes hG, agree_route_iff.2 (R.route_conservative hG)⟩

end RelSection

/-- The release's `Section.jointConservative` is recovered through the relaxation (kept as an
`example`; this file first named it `section_jointConservative`). -/
example {P Pc : Pres} {K : Coarsening P Pc} (Sc : Section K) :
    JointConservative K := (ofSection Sc).jointConservative

/-! ## `WithoutSection` has a relaxed section -/

namespace WithoutSection
open Organization.Redescription.WithoutSection

/-- The relaxed section of `WithoutSection.K`: `2 ↦ 2`, and the settled point `9` as an extra. -/
def RS : RelSection K := RelSection.ofCheck K id [9] (by decide)

theorem RS_extras : RS.extras = [9] := rfl

/-- **`WithoutSection` has a relaxed section and no section**: the relaxation is strict. -/
theorem relaxed_strict : Nonempty (RelSection K) ∧ (Section K → False) :=
  ⟨⟨RS⟩, no_section⟩

/-- Joint conservativity of `WithoutSection` (the release's
`Organization.Redescription.Joint.WithoutSection.jointConservative`), here as a corollary of the
relaxed section (kept as an `example`: the statement is the release's theorem). -/
example : JointConservative K := RS.jointConservative

end WithoutSection

/-! ## Boundary case: a point extra that is also a coarse point (`extras_point` is used)

Coarse: open settled `2` and a point `9` of unsettled existence.  Fine: the same, with `9` settled.
A coarse completion may already contain the leaf `9` (owned by `9`); the relaxed lift keeps it, and
the point extra `9` is given the same leaf with the same owner. -/

namespace Settle

def Pc : Pres := ⟨[2, 9], [], [2], [], [9], [], [], []⟩
def Pf : Pres := ⟨[2, 9], [], [2], [], [], [], [], []⟩

theorem wd : Pc.wellDeclared = true ∧ Pf.wellDeclared = true := by decide

def K : Coarsening Pf Pc := Coarsening.ofCheck id (by decide)

/-- The relaxed section: `sec = id`, the point `9` as an extra (it is also a coarse point). -/
def RS : RelSection K := RelSection.ofCheck K id [9] (by decide)

theorem nine_points : Pf.isPoint 9 = true ∧ Pc.isPoint 9 = true := by decide

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 2 ∨ o = 9 := by
  have hm := Pf.mem_refs_of_isHolder h
  simpa [Pf] using hm

/-- **No section**: the settled fine point `9` cannot be covered by a non-point extra, nor by the
chosen holder of `2`. -/
theorem no_section : Section K → False := by
  intro Sc
  obtain ⟨hh, hc, -⟩ := Sc.sec_holder 2 (by decide)
  have hs : Sc.sec 2 = 2 := hc
  rcases Sc.pres 9 (by decide) (by decide) with ⟨h, hmem, h9⟩ | ⟨y, hy, hyu, hall⟩
  · obtain ⟨hhol, hnp⟩ := Sc.extras_holder h hmem
    rcases Pf_holder hhol with rfl | rfl
    · exact absurd h9 (by decide)
    · exact absurd hnp (by decide)
  · have hy2 : y = 2 := by
      simp only [Pc, List.mem_cons, List.not_mem_nil, or_false] at hy hyu
      omega
    subst hy2
    have := hall 2 (by decide) (by decide)
    rw [hs] at this
    exact absurd this (by decide)

theorem jointConservative : JointConservative K := RS.jointConservative

/-- A coarse completion that already uses the leaf `9`. -/
def G9 : Comp := ⟨[9, 1], fun a => if a = 9 then some 9 else if a = 1 then some 2 else none, [(1, 9)]⟩

theorem G9_completes : Pc.Completes G9 := (Pc.completesB_iff G9).1 (by decide)

/-- On `G9` the relaxed lift is a fine completion whose coarsening answers every route question as
`G9` does. -/
theorem G9_lift : Pf.Completes (RS.lift G9) ∧
    ∀ S T ℓ, (Pc.Ans (K.coarsen (RS.lift G9)) S T ℓ ↔ Pc.Ans G9 S T ℓ) :=
  ⟨RS.lift_completes G9_completes, RS.route_conservative G9_completes⟩

end Settle

end Research.A003.RelaxedSection
