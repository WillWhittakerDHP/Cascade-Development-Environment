import Combined.Public

/-! # Combined.PublicClass — the view-relative class contains the direct class

`Combined.Public.ClassT` is the class of requests the combined-cone public route answers; it is
`Ops.ClassOK` with the `fixed` and `iso` conditions required only for the gates the combined cone
`T` retains.  The inclusion `ClassOK ⇒ ClassT` follows from `es2T ⊆ es2` (`es2T_sub_es2`); it is
proved here (`classT_of_classOK`), so the comparison of the two routes' classes is a theorem.

Only the inclusion is proved.  Its strictness for some inputs (a declared but unfixed gate
description on an edge that `T` prunes; compare `Combined.classFixed_view_dependence`) is not
stated as a theorem in this module. -/

namespace Combined.Public
open Cascade Prep Reduce Ops Combined

/-- `FBS` is monotone in its gate-description list. -/
theorem FBS_mono {I : Input} {K : List Lit} {g g' : List Nat} (hsub : ∀ d ∈ g', d ∈ g) :
    ∀ b ∈ FBS I K g', b ∈ FBS I K g := by
  intro b hb
  unfold FBS at hb ⊢
  obtain ⟨d, hd, hfb⟩ := List.mem_filterMap.mp hb
  refine List.mem_filterMap.mpr ⟨d, ?_, hfb⟩
  rcases List.mem_append.mp hd with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (hsub d h)

/-- **`Isolated` is antitone** in the gate descriptions it must avoid. -/
theorem Isolated_anti {I : Input} {K : List Lit} {g g' : List Nat} (hsub : ∀ d ∈ g', d ∈ g)
    (h : Isolated I K g) : Isolated I K g' := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  exact ⟨fun b hb hm => h1 b hb (FBS_mono hsub b hm), h2⟩

/-- The gate descriptions retained by `T` are among those of the route-cone view (`gds`). -/
theorem gdsT_sub_gds {I : Input} {sh : Shape} : ∀ d ∈ gdsT I sh, d ∈ gds I sh := by
  intro d hd
  unfold gdsT at hd
  unfold gds
  obtain ⟨e, he, hde⟩ := List.mem_flatMap.mp hd
  exact List.mem_flatMap.mpr ⟨e, es2T_sub_es2 I sh e he, hde⟩

/-- **The direct class `Ops.ClassOK` of the route-cone direct route is contained in the
view-relative class `ClassT` of the combined-cone route.** -/
theorem classT_of_classOK {S : Catalogue} {I : Input} {r : Request} {sh : Shape} {h : Array Nat}
    (hc : Ops.ClassOK S I r sh h) : ClassT S I r sh h where
  shape := hc.shape
  cons := hc.cons
  rank1 := hc.rank1
  rank2 := hc.rank2
  fixed := fun e he => hc.fixed e (es2T_sub_es2 I sh e he)
  iso := Isolated_anti gdsT_sub_gds hc.iso

end Combined.Public
