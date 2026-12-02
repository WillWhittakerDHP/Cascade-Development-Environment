import Form.Check
import Cascade.Agreement

/-!
# Form.Identity — when two completions count as the same

A completion is a structure with literal leaf names.  Which completions count as the same is not
fixed by the definitions; it depends on the questions asked (`Cascade.Agreement`).  This module
studies three relations between completions of one presentation and the question languages they
respect.

* **Admissible renaming** (`rename`, `RenameOK`): rename the leaves injectively, keeping every leaf
  owned by a point (points are their own leaves).  Completions are closed under it
  (`rename_completes`); it preserves every route answer (`ans_rename`) and the counting question
  "`x` has two distinct leaves" (`twoLeaves_rename`).
* **Identification up to isolated leaves** (`IsoLeafEquiv`): the same connections, the same owners at
  connection endpoints, the same referents present; leaves on no connection may be added or removed.
  It is an equivalence (`IsoLeafEquiv.refl`, `.symm`, `.trans`) and preserves every route answer
  (`ans_of_isoLeafEquiv`), but not the counting question.
* **Route agreement**: agreement on the language of route questions (`routeObs`,
  `agree_route_iff`).  Both relations above are contained in it (`agree_route_of_rename`,
  `agree_route_of_isoLeaf`).

The two identifications are different and neither contains the other (`OneHolder`): a renaming
changes literal connections, so it is not an identification up to isolated leaves
(`OneHolder.rename_not_isoLeaf`); an added isolated leaf changes the count, which no admissible
renaming does, so it is not a renaming (`OneHolder.isoLeaf_not_rename`).  Counting is a finer
observation than routes: it separates completions that agree on every route question
(`OneHolder.counting_separates`).

`walk_ends` and `ans_congr` are the elementary facts used throughout: a positive walk starts and ends
on connections, and route answers depend only on connections and on the owners of their endpoints.
-/

namespace Form

/-- A walk of positive length starts and ends on connections. -/
theorem walk_ends {E : List Edge} {k a c : Nat} (w : Walk E k a c) (hk : 1 ≤ k) :
    (∃ m, (a, m) ∈ E) ∧ (∃ m, (m, c) ∈ E) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨w.src_mem, w.dst_mem⟩

namespace Pres

/-- **Route answers depend only on connections and on the owners of their endpoints.** -/
theorem ans_congr (P : Pres) {G H : Comp} (hE : G.E = H.E)
    (hown : ∀ e ∈ G.E, G.owner e.1 = H.owner e.1 ∧ G.owner e.2 = H.owner e.2)
    (S T : List Nat) (ℓ : Nat) : P.Ans G S T ℓ ↔ P.Ans H S T ℓ := by
  unfold Pres.Ans RouteP Pres.den
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, w⟩
    obtain ⟨⟨m, ha⟩, ⟨m', hc⟩⟩ := walk_ends w h1
    refine ⟨a, c, k, ⟨x, hx, o, ?_, hxo⟩, ⟨y, hy, o', ?_, hyo⟩, h1, h2, hE ▸ w⟩
    · rw [← (hown _ ha).1]; exact ho
    · rw [← (hown _ hc).2]; exact ho'
  · rintro ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, w⟩
    obtain ⟨⟨m, ha⟩, ⟨m', hc⟩⟩ := walk_ends w h1
    rw [← hE] at ha hc
    refine ⟨a, c, k, ⟨x, hx, o, ?_, hxo⟩, ⟨y, hy, o', ?_, hyo⟩, h1, h2, hE.symm ▸ w⟩
    · rw [(hown _ ha).1]; exact ho
    · rw [(hown _ hc).2]; exact ho'

/-! ## Admissible renaming -/

section Rename
variable {R : Pres}

/-- Rename the leaves of a complete structure along `ρ`, reading owners back along `ι`. -/
def rename (ρ ι : Nat → Nat) (G : Comp) : Comp :=
  ⟨G.leaves.map ρ, fun b => G.owner (ι b), G.E.map (fun e => (ρ e.1, ρ e.2))⟩

/-- An admissible renaming: `ι` inverts `ρ` on the leaves, and `ρ` fixes every leaf owned by a
point (points are their own leaves). -/
structure RenameOK (R : Pres) (G : Comp) (ρ ι : Nat → Nat) : Prop where
  inv : ∀ a ∈ G.leaves, ι (ρ a) = a
  fix : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → R.isPoint o = true → ρ a = a

theorem den_rename {G : Comp} {ρ ι : Nat → Nat} (h : RenameOK R G ρ ι) {x a : Nat}
    (ha : a ∈ G.leaves) : R.den (rename ρ ι G) x (ρ a) ↔ R.den G x a := by
  unfold den rename; simp only; rw [h.inv a ha]

/-- **Completions are closed under admissible renaming.** -/
theorem rename_completes {G : Comp} {ρ ι : Nat → Nat} (hG : R.Completes G) (h : RenameOK R G ρ ι) :
    R.Completes (rename ρ ι G) where
  edges e he := by
    simp only [rename, List.mem_map] at he ⊢
    obtain ⟨e₀, he₀, rfl⟩ := he
    exact ⟨⟨e₀.1, (hG.edges e₀ he₀).1, rfl⟩, ⟨e₀.2, (hG.edges e₀ he₀).2, rfl⟩⟩
  own b hb o ho := by
    simp only [rename, List.mem_map] at hb ho
    obtain ⟨a, ha, rfl⟩ := hb
    rw [h.inv a ha] at ho
    refine ⟨(hG.own a ha o ho).1, fun hp => ?_⟩
    rw [h.fix a ha o ho hp]; exact (hG.own a ha o ho).2 hp
  pres x hx hu := by
    obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
    exact ⟨ρ a, List.mem_map.2 ⟨a, ha, rfl⟩, (den_rename h ha).2 hd⟩
  lic e he := by
    simp only [rename, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hl := hG.edges e₀ he₀
    show R.lic (G.owner (ι (ρ e₀.1))) (G.owner (ι (ρ e₀.2))) = true
    rw [h.inv _ hl.1, h.inv _ hl.2]; exact hG.lic e₀ he₀
  kn e he := by
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
    have hl := hG.edges f hf
    exact ⟨(ρ f.1, ρ f.2), List.mem_map.2 ⟨f, hf, rfl⟩, (den_rename h hl.1).2 h1, (den_rename h hl.2).2 h2⟩

/-- **Admissible renaming preserves every route answer.** -/
theorem ans_rename {G : Comp} {ρ ι : Nat → Nat} (hG : R.Completes G) (h : RenameOK R G ρ ι)
    (S T : List Nat) (ℓ : Nat) : R.Ans (rename ρ ι G) S T ℓ ↔ R.Ans G S T ℓ := by
  unfold Ans
  rw [RouteP.restrict hG.edges, RouteP.restrict (rename_completes hG h).edges]
  constructor
  · refine RouteP.map ι ?_ ?_ ?_
    · intro e he
      simp only [rename, List.mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      have hl := hG.edges e₀ he₀
      simp only [h.inv _ hl.1, h.inv _ hl.2]; exact he₀
    · rintro b ⟨⟨x, hx, hd⟩, hb⟩
      simp only [rename, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      rw [h.inv a ha]; exact ⟨⟨x, hx, (den_rename h ha).1 hd⟩, ha⟩
    · rintro b ⟨⟨x, hx, hd⟩, hb⟩
      simp only [rename, List.mem_map] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      rw [h.inv a ha]; exact ⟨⟨x, hx, (den_rename h ha).1 hd⟩, ha⟩
  · refine RouteP.map ρ ?_ ?_ ?_
    · intro e he; exact List.mem_map.2 ⟨e, he, rfl⟩
    · rintro a ⟨⟨x, hx, hd⟩, ha⟩
      exact ⟨⟨x, hx, (den_rename h ha).2 hd⟩, List.mem_map.2 ⟨a, ha, rfl⟩⟩
    · rintro a ⟨⟨x, hx, hd⟩, ha⟩
      exact ⟨⟨x, hx, (den_rename h ha).2 hd⟩, List.mem_map.2 ⟨a, ha, rfl⟩⟩

end Rename

/-! ## Identification up to isolated leaves -/

/-- **Two completions agree up to isolated leaves**: the same connections, the same owners at
connection endpoints, and the same referents present (some leaf of `x`; the existence question
`Form.Pres.Exists`).  Leaves on no connection may be added or removed, provided no referent's
presence changes. -/
def IsoLeafEquiv (P : Pres) (G H : Comp) : Prop :=
  (∀ e, e ∈ G.E ↔ e ∈ H.E) ∧ (∀ e ∈ G.E, G.owner e.1 = H.owner e.1 ∧ G.owner e.2 = H.owner e.2) ∧
    ∀ x, (∃ a ∈ G.leaves, P.den G x a) ↔ (∃ a ∈ H.leaves, P.den H x a)

theorem IsoLeafEquiv.refl (P : Pres) (G : Comp) : IsoLeafEquiv P G G :=
  ⟨fun _ => Iff.rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => Iff.rfl⟩

theorem IsoLeafEquiv.symm {P : Pres} {G H : Comp} (h : IsoLeafEquiv P G H) : IsoLeafEquiv P H G :=
  ⟨fun e => (h.1 e).symm, fun e he => by
    have := h.2.1 e ((h.1 e).2 he); exact ⟨this.1.symm, this.2.symm⟩, fun x => (h.2.2 x).symm⟩

theorem IsoLeafEquiv.trans {P : Pres} {G H J : Comp} (h₁ : IsoLeafEquiv P G H)
    (h₂ : IsoLeafEquiv P H J) : IsoLeafEquiv P G J :=
  ⟨fun e => (h₁.1 e).trans (h₂.1 e), fun e he => by
    have a := h₁.2.1 e he; have b := h₂.2.1 e ((h₁.1 e).1 he)
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩, fun x => (h₁.2.2 x).trans (h₂.2.2 x)⟩

/-- **Route questions are invariant up to isolated leaves.** -/
theorem ans_of_isoLeafEquiv {P : Pres} {G H : Comp} (h : IsoLeafEquiv P G H) (S T : List Nat)
    (ℓ : Nat) : P.Ans G S T ℓ ↔ P.Ans H S T ℓ := by
  unfold Pres.Ans
  have step : RouteP G.E (fun a => ∃ x ∈ S, P.den G x a) (fun c => ∃ y ∈ T, P.den G y c) ℓ ↔
      RouteP H.E (fun a => ∃ x ∈ S, P.den G x a) (fun c => ∃ y ∈ T, P.den G y c) ℓ :=
    ⟨RouteP.map id (fun e he => by simpa using (h.1 e).1 he) (fun _ h => h) (fun _ h => h),
     RouteP.map id (fun e he => by simpa using (h.1 e).2 he) (fun _ h => h) (fun _ h => h)⟩
  rw [step]
  constructor
  · rintro ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, w⟩
    obtain ⟨⟨m, ha⟩, ⟨m', hc⟩⟩ := walk_ends w h1
    have ha' := (h.1 _).2 ha; have hc' := (h.1 _).2 hc
    exact ⟨a, c, k, ⟨x, hx, o, by rw [← (h.2.1 _ ha').1]; exact ho, hxo⟩,
      ⟨y, hy, o', by rw [← (h.2.1 _ hc').2]; exact ho', hyo⟩, h1, h2, w⟩
  · rintro ⟨a, c, k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, w⟩
    obtain ⟨⟨m, ha⟩, ⟨m', hc⟩⟩ := walk_ends w h1
    have ha' := (h.1 _).2 ha; have hc' := (h.1 _).2 hc
    exact ⟨a, c, k, ⟨x, hx, o, by rw [(h.2.1 _ ha').1]; exact ho, hxo⟩,
      ⟨y, hy, o', by rw [(h.2.1 _ hc').2]; exact ho', hyo⟩, h1, h2, w⟩

/-! ## Counting and route agreement -/

/-- **The counting question**: `x` has two distinct leaves. -/
def TwoLeaves (P : Pres) (G : Comp) (x : Nat) : Prop :=
  ∃ a ∈ G.leaves, ∃ b ∈ G.leaves, a ≠ b ∧ P.den G x a ∧ P.den G x b

/-- **Admissible renaming preserves the count.** -/
theorem twoLeaves_rename {R : Pres} {G : Comp} {ρ ι : Nat → Nat} (h : RenameOK R G ρ ι) (x : Nat) :
    R.TwoLeaves (rename ρ ι G) x ↔ R.TwoLeaves G x := by
  constructor
  · rintro ⟨a', ha', b', hb', hne, hda, hdb⟩
    simp only [rename, List.mem_map] at ha' hb'
    obtain ⟨a, ha, rfl⟩ := ha'
    obtain ⟨b, hb, rfl⟩ := hb'
    exact ⟨a, ha, b, hb, fun e => hne (e ▸ rfl), (den_rename h ha).1 hda, (den_rename h hb).1 hdb⟩
  · rintro ⟨a, ha, b, hb, hne, hda, hdb⟩
    refine ⟨ρ a, List.mem_map.2 ⟨a, ha, rfl⟩, ρ b, List.mem_map.2 ⟨b, hb, rfl⟩, fun e => hne ?_,
      (den_rename h ha).2 hda, (den_rename h hb).2 hdb⟩
    rw [← h.inv a ha, ← h.inv b hb, e]

/-- The language of route questions: one observation per question `(S, T, ℓ)`. -/
def routeObs (P : Pres) (q : List Nat × List Nat × Nat) (G : Comp) : Prop := P.Ans G q.1 q.2.1 q.2.2

/-- Agreement on the route language is agreement on every route question. -/
theorem agree_route_iff {P : Pres} {G H : Comp} :
    Cascade.Agreement.Agree (routeObs P) G H ↔ ∀ S T ℓ, (P.Ans G S T ℓ ↔ P.Ans H S T ℓ) := by
  constructor
  · intro h S T ℓ; exact iff_of_eq (h (S, T, ℓ))
  · intro h q; exact propext (h q.1 q.2.1 q.2.2)

theorem agree_route_of_rename {R : Pres} {G : Comp} {ρ ι : Nat → Nat} (hG : R.Completes G)
    (h : RenameOK R G ρ ι) : Cascade.Agreement.Agree (routeObs R) (rename ρ ι G) G :=
  agree_route_iff.2 (ans_rename hG h)

theorem agree_route_of_isoLeaf {P : Pres} {G H : Comp} (h : IsoLeafEquiv P G H) :
    Cascade.Agreement.Agree (routeObs P) G H :=
  agree_route_iff.2 (ans_of_isoLeafEquiv h)

/-! ## The two identifications differ -/

namespace OneHolder

/-- One open, settled holder `2`, no declared connection. -/
def P : Pres := ⟨[2], [], [2], [], [], [], [], []⟩

/-- One leaf `7` of `2`, connected to itself. -/
def G₁ : Comp := ⟨[7], fun a => if a = 7 then some 2 else none, [(7, 7)]⟩
/-- The same, with an isolated second leaf `8` of `2`. -/
def G₂ : Comp := ⟨[7, 8], fun a => if a = 7 ∨ a = 8 then some 2 else none, [(7, 7)]⟩

/-- Rename `7` to `9`. -/
def ρ (a : Nat) : Nat := if a = 7 then 9 else a
def ι (b : Nat) : Nat := if b = 9 then 7 else b

theorem G₁_completes : P.Completes G₁ := (P.completesB_iff G₁).1 (by decide)
theorem G₂_completes : P.Completes G₂ := (P.completesB_iff G₂).1 (by decide)

theorem renameOK : RenameOK P G₁ ρ ι :=
  ⟨by intro a ha; simp only [G₁, List.mem_singleton] at ha; subst ha; rfl,
   by intro a ha o ho hp; simp only [G₁, List.mem_singleton] at ha; subst ha
      simp [G₁] at ho; subst ho; exact absurd hp (by decide)⟩

/-- **A renaming is not an identification up to isolated leaves**: it changes the connections. -/
theorem rename_not_isoLeaf : ¬ IsoLeafEquiv P (rename ρ ι G₁) G₁ := by
  intro h
  have := (h.1 (9, 9)).1 (by simp [rename, G₁, ρ])
  simp [G₁] at this

theorem den_iff (G : Comp) (hG : G = G₁ ∨ G = G₂) (x a : Nat) :
    P.den G x a ↔ x = 2 ∧ G.owner a = some 2 := by
  unfold den
  constructor
  · rintro ⟨o, ho, hx⟩
    have ho2 : o = 2 := by
      rcases hG with rfl | rfl <;> simp only [G₁, G₂] at ho <;> split_ifs at ho <;> simp_all
    subst ho2
    have : P.ups 2 = [2] := by decide
    rw [this, List.mem_singleton] at hx
    exact ⟨hx, ho⟩
  · rintro ⟨rfl, ho⟩; exact ⟨2, ho, by decide⟩

theorem exists_iff (G : Comp) (hG : G = G₁ ∨ G = G₂) (x : Nat) :
    (∃ a ∈ G.leaves, P.den G x a) ↔ x = 2 := by
  constructor
  · rintro ⟨a, -, hd⟩; exact ((den_iff G hG x a).1 hd).1
  · rintro rfl
    refine ⟨7, by rcases hG with rfl | rfl <;> decide, (den_iff G hG 2 7).2 ⟨rfl, ?_⟩⟩
    rcases hG with rfl | rfl <;> rfl

/-- `G₂` and `G₁` agree up to the isolated leaf `8`. -/
theorem isoLeaf : IsoLeafEquiv P G₂ G₁ :=
  ⟨fun _ => Iff.rfl, fun e he => by
    simp only [G₂, List.mem_singleton] at he; subst he; exact ⟨rfl, rfl⟩,
   fun x => by rw [exists_iff G₂ (Or.inr rfl), exists_iff G₁ (Or.inl rfl)]⟩

/-- **Counting separates what route agreement identifies**: `G₂` and `G₁` agree on every route
question, `G₂` has two leaves of `2` and `G₁` has one. -/
theorem counting_separates :
    Cascade.Agreement.Agree (routeObs P) G₂ G₁ ∧ P.TwoLeaves G₂ 2 ∧ ¬ P.TwoLeaves G₁ 2 := by
  refine ⟨agree_route_of_isoLeaf isoLeaf,
    ⟨7, by decide, 8, by decide, by decide, (den_iff G₂ (Or.inr rfl) 2 7).2 ⟨rfl, rfl⟩,
      (den_iff G₂ (Or.inr rfl) 2 8).2 ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨a, ha, b, hb, hne, -, -⟩
  simp only [G₁, List.mem_singleton] at ha hb
  exact hne (ha.trans hb.symm)

/-- **An identification up to isolated leaves is not a renaming**: no admissible renaming of `G₁` is
`G₂`, since renaming preserves the count. -/
theorem isoLeaf_not_rename : ¬ ∃ ρ ι, RenameOK P G₁ ρ ι ∧ rename ρ ι G₁ = G₂ := by
  rintro ⟨ρ, ι, h, he⟩
  have := (twoLeaves_rename h 2).1 (he ▸ counting_separates.2.1)
  exact counting_separates.2.2 this

/-- Both identifications are inside route agreement. -/
theorem both_route_agree :
    Cascade.Agreement.Agree (routeObs P) (rename ρ ι G₁) G₁ ∧
      Cascade.Agreement.Agree (routeObs P) G₂ G₁ :=
  ⟨agree_route_of_rename G₁_completes renameOK, agree_route_of_isoLeaf isoLeaf⟩

end OneHolder

end Pres
end Form
