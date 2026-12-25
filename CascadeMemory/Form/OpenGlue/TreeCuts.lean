import Form.OpenGlue
import Cascade.Assembly.JoinTree
import CascadeMemory.Form.Pres.HolderLeaves

/-!
# Sealed cuts and cuts of tree families

The disciplined completions of a sealed cut (`Cut.amalg`) and the assignments of a tree cut at its root
(`Tree.amalg_cut`) both amalgamate, by separate proofs.  Up to renaming the parts of each side, an amalgamating family
has the pairs of parts of some tree cut exactly when it has finitely many of them (`samePairs_treeCut_iff`); `Cut.pre`
with `Cut.amalg` is the case of a sealed cut.

The converse fails: some tree cuts have the pairs of parts of no sealed cut (`no_sealed_cut`).  If the family of a
sealed cut is covered by the completions with one given inside and those with one given outside, and neither class
determines the other part, the two have the same interface value (`faceOf_eq_of_two_fibres`).  A root with
two values, one with one inside and two outsides and the other with two insides and one outside, violates this.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.TreeCuts
open Cascade.Assembly Cascade.TreeFamily _root_.Form _root_.Form.Pres.Open

/-- The two families have the same pairs of an inside and an outside part, up to renaming the parts of each side.  When
both amalgamate, the renaming then also matches their interface values, since realized parts share an interface value
exactly when they occur together. -/
def SamePairs {M X Y I M' X' Y' I' : Type} {Γ : Set M} {Γ' : Set M'} (S : PreSurgery Γ X Y I)
    (S' : PreSurgery Γ' X' Y' I') : Prop :=
  ∃ (f : X → X') (g : Y → Y'), Set.InjOn f (S.ins '' Γ) ∧ Set.InjOn g (S.out '' Γ) ∧
    (fun m => (f (S.ins m), g (S.out m))) '' Γ = (fun m => (S'.ins m, S'.out m)) '' Γ'

theorem samePairs_treeCut_iff {M X Y I : Type} {Γ : Set M} {S : PreSurgery Γ X Y I} (hS : Amalg S) :
    (∃ (α : Type) (vals : List α) (F G : Forest α), SamePairs S (Tree.cut ⟨vals, F.append G⟩ F.len)) ↔
      ((fun m => (S.ins m, S.out m)) '' Γ).Finite := by
  classical
  constructor
  · rintro ⟨α, vals, F, G, f, g, hf, hg, h⟩
    have fin : {s | (⟨vals, F.append G⟩ : Tree α).Fits s}.Finite :=
      (List.finite_toSet (⟨vals, F.append G⟩ : Tree α).joint).subset fun s hs => (Tree.mem_joint _ s).2 hs
    refine Set.Finite.of_finite_image (f := Prod.map f g) ?_ ?_
    · rw [Set.image_image]; exact h ▸ fin.image _
    · rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ e
      exact Prod.ext (hf ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ (congrArg Prod.fst e))
        (hg ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ (congrArg Prod.snd e))
  · intro fin
    -- the root carries the interface value, its two children the inside and the outside part
    let L := fin.toFinset.toList
    have hL : ∀ x y, (x, y) ∈ L ↔ ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y := by simp [L]
    let F : Forest (I ⊕ X ⊕ Y) := .cons (fun i x => decide (∃ x', x = .inr (.inl x') ∧ i = .inl (S.ι x')))
      (L.map fun p => .inr (.inl p.1)) .nil .nil
    let G : Forest (I ⊕ X ⊕ Y) := .cons (fun i y => decide (∃ y', y = .inr (.inr y') ∧ i = .inl (S.κ y')))
      (L.map fun p => .inr (.inr p.2)) .nil .nil
    refine ⟨_, L.map fun p => .inl (S.ι p.1), F, G, fun x => (.inl (S.ι x), .cons (.inr (.inl x)) .nil .nil),
      fun y => (.inl (S.κ y), .cons (.inr (.inr y)) .nil .nil), fun x _ x' _ e => by simpa using congrArg Prod.snd e,
      fun y _ y' _ e => by simpa using congrArg Prod.snd e,
      (Set.Subset.antisymm ?_ ?_).trans (Tree.cut_image _ F G).symm⟩
    · rintro _ ⟨m, hm, rfl⟩
      have hp := (hL _ _).2 ⟨m, hm, rfl, rfl⟩
      have hc := S.compat m hm
      have hv : Sum.inl (S.ι (S.ins m)) ∈ L.map fun p => (Sum.inl (S.ι p.1) : I ⊕ X ⊕ Y) := List.mem_map_of_mem hp
      exact ⟨⟨hv, List.mem_map_of_mem hp, by simp, trivial, trivial⟩,
        ⟨show Sum.inl (S.κ (S.out m)) ∈ _ from hc ▸ hv, List.mem_map_of_mem hp, by simp, trivial, trivial⟩,
        congrArg Sum.inl hc⟩
    · rintro ⟨⟨i, l⟩, ⟨j, l'⟩⟩ ⟨⟨-, h⟩, ⟨-, h'⟩, e⟩
      match l, l', h, h' with
      | .cons u .nil .nil, .cons v .nil .nil, ⟨hu, cu, _, _⟩, ⟨hv, cv, _, _⟩ =>
        obtain ⟨⟨x, y₀⟩, hx, rfl⟩ := List.mem_map.1 hu
        obtain ⟨⟨x₀, y⟩, hy, rfl⟩ := List.mem_map.1 hv
        obtain ⟨m, hm, rfl, -⟩ := (hL _ _).1 hx
        obtain ⟨m', hm', -, rfl⟩ := (hL _ _).1 hy
        simp only [decide_eq_true_eq, Sum.inr.injEq, Sum.inl.injEq, exists_eq_left'] at cu cv
        subst cu cv
        obtain ⟨n, hn, h₁, h₂⟩ := hS m hm m' hm' (Sum.inl.inj e)
        exact ⟨n, hn, by simp only [h₁, h₂]⟩

variable {R : Pres} {C : Cut R} {nm : ℕ → Side}

theorem leafFace {K : Comp} (hK : K ∈ C.fam nm) {a : ℕ} (ha : a ∈ K.leaves) (hn : nm a = .face) :
    ∃ o, K.owner a = some o ∧ C.side o = .face := C.owner_of_cls_face ((hK.2 a ha).trans hn)

theorem ups_face_eq {K : Comp} (hK : K ∈ C.fam nm) {a o x : ℕ} (ha : a ∈ K.leaves) (ho : K.owner a = some o)
    (hs : C.side o = .face) (hd : R.den K x a) : x = o := by
  obtain ⟨o', ho', hx⟩ := hd
  rw [ho] at ho'; cases ho'
  exact C.ups_face o (R.mem_refs_of_isHolder (hK.1.own a ha o ho).1) hs x hx

/-- The completion with its leaves renamed by `φ` and owned by `ow`. -/
def push (φ : ℕ → ℕ) (ow : ℕ → Option ℕ) (K : Comp) : Comp :=
  ⟨K.leaves.map φ, ow, K.E.map fun e => (φ e.1, φ e.2)⟩

theorem push_fam {K : Comp} (hK : K ∈ C.fam nm) {φ : ℕ → ℕ} {ow : ℕ → Option ℕ}
    (h : ∀ a ∈ K.leaves, ow (φ a) = K.owner a) (hn : ∀ a ∈ K.leaves, nm (φ a) = nm a)
    (hp : ∀ a ∈ K.leaves, ∀ o, K.owner a = some o → R.isPoint o = true → φ a = o) : push φ ow K ∈ C.fam nm := by
  have hd : ∀ a ∈ K.leaves, ∀ x, R.den K x a → R.den (push φ ow K) x (φ a) := by
    rintro a ha x ⟨o, ho, hx⟩; exact ⟨o, (h a ha).trans ho, hx⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact ⟨List.mem_map_of_mem (hK.1.edges f hf).1, List.mem_map_of_mem (hK.1.edges f hf).2⟩
  · intro b hb o ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    have ho' : K.owner a = some o := (h a ha).symm.trans ho
    exact ⟨(hK.1.own a ha o ho').1, hp a ha o ho'⟩
  · intro x hx hu
    obtain ⟨a, ha, h'⟩ := hK.1.pres x hx hu
    exact ⟨φ a, List.mem_map_of_mem ha, hd a ha x h'⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    have := hK.1.edges f hf
    show R.lic (ow _) (ow _) = true
    rw [h _ this.1, h _ this.2]; exact hK.1.lic f hf
  · intro e he
    obtain ⟨f, hf, h1, h2⟩ := hK.1.kn e he
    have := hK.1.edges f hf
    exact ⟨_, List.mem_map_of_mem hf, hd _ this.1 _ h1, hd _ this.2 _ h2⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    rw [hn a ha, ← hK.2 a ha]
    show (match ow (φ a) with | some o => C.side o | none => _) = _
    rw [h a ha]; rfl

/-- The completion with a further leaf `a`, owned by `o` and unconnected. -/
def add (a o : ℕ) (K : Comp) : Comp := Cascade.Form.Pres.addLeaves K [a] (some o)

theorem add_fam {K : Comp} (hK : K ∈ C.fam nm) {a o : ℕ} (ha : a ∉ K.leaves) (ho : R.isHolder o = true)
    (hp : R.isPoint o = true → a = o) (hs : C.side o = nm a) : add a o K ∈ C.fam nm := by
  refine ⟨Cascade.Form.Pres.addLeaves_completes hK.1 (by simpa using ha) fun w e => by
    cases e; exact ⟨ho, by simpa using hp⟩, fun b hb => ?_⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · simp [Cut.cls, add, Pres.addLeaves, hs]
  · have hne : b ≠ a := fun h => ha (h ▸ hb)
    rw [← hK.2 b hb]; simp [Cut.cls, add, Pres.addLeaves, hne]

/-- The completion without the leaf `a` and its connections. -/
def del (a : ℕ) (K : Comp) : Comp :=
  ⟨K.leaves.filter (· ≠ a), K.owner, K.E.filter fun e => e.1 ≠ a ∧ e.2 ≠ a⟩

theorem del_fam {K H : Comp} (hK : K ∈ C.fam nm) (hH : H ∈ C.fam nm) {a o : ℕ} (ha : a ∈ K.leaves)
    (ho : K.owner a = some o) (hs : C.side o = .face) (hno : ∀ b ∈ H.leaves, H.owner b ≠ some o) :
    del a K ∈ C.fam nm := by
  have no : ∀ b ∈ H.leaves, ¬ R.den H o b := by
    rintro b hb ⟨o', ho', hx⟩
    have := C.face_bottom o' (R.mem_refs_of_isHolder (hH.1.own b hb o' ho').1) o hx hs
    exact hno b hb (this ▸ ho')
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    simp only [del, List.mem_filter, decide_eq_true_eq] at he ⊢
    exact ⟨⟨(hK.1.edges e he.1).1, by simpa using he.2.1⟩, ⟨(hK.1.edges e he.1).2, by simpa using he.2.2⟩⟩
  · exact fun b hb => hK.1.own b (List.mem_of_mem_filter hb)
  · intro x hx hu
    obtain ⟨b, hb, h⟩ := hK.1.pres x hx hu
    refine ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, h⟩
    simp only [decide_eq_true_eq]; rintro rfl
    obtain ⟨c, hc, h'⟩ := hH.1.pres x hx hu
    exact no c hc (ups_face_eq hK ha ho hs h ▸ h')
  · exact fun e he => hK.1.lic e (List.mem_of_mem_filter he)
  · intro e he
    obtain ⟨f, hf, h1, h2⟩ := hK.1.kn e he
    obtain ⟨g, hg, h1', h2'⟩ := hH.1.kn e he
    refine ⟨f, List.mem_filter.2 ⟨hf, ?_⟩, h1, h2⟩
    simp only [decide_eq_true_eq]
    refine ⟨fun e' => ?_, fun e' => ?_⟩
    · exact no _ (hH.1.edges g hg).1 (ups_face_eq hK ha ho hs (e' ▸ h1) ▸ h1')
    · exact no _ (hH.1.edges g hg).2 (ups_face_eq hK ha ho hs (e' ▸ h2) ▸ h2')
  · exact fun b hb => hK.2 b (List.mem_of_mem_filter hb)

theorem out_iff {K L : Comp} (hK : K ∈ C.fam nm) (hL : L ∈ C.fam nm) : C.out K = C.out L ↔
    (∀ a, nm a ≠ .ins → (a ∈ K.leaves ↔ a ∈ L.leaves) ∧ (a ∈ K.leaves → K.owner a = L.owner a)) ∧
    ∀ e : Edge, nm e.1 ≠ .ins → nm e.2 ≠ .ins → (e ∈ K.E ↔ e ∈ L.E) := by
  have l : ∀ {K}, K ∈ C.fam nm → ∀ a, C.OutLeaf K a ↔ a ∈ K.leaves ∧ nm a ≠ .ins := fun h a =>
    ⟨fun ⟨x, y⟩ => ⟨x, h.2 a x ▸ y⟩, fun ⟨x, y⟩ => ⟨x, (h.2 a x).symm ▸ y⟩⟩
  have ed : ∀ {K}, K ∈ C.fam nm → ∀ e, (e ∈ K.E ∧ ¬ C.InEdge K e) ↔ e ∈ K.E ∧ nm e.1 ≠ .ins ∧ nm e.2 ≠ .ins :=
    fun h e => and_congr_right fun he => by
      rw [Cut.InEdge, h.2 _ (h.1.edges e he).1, h.2 _ (h.1.edges e he).2, not_or]
  constructor
  · intro h
    have h1 := congrArg Cut.Part.leaves h
    have h2 := congrArg Cut.Part.owner h
    have h3 := congrArg Cut.Part.E h
    refine ⟨fun a ha => ?_, fun e e1 e2 => ?_⟩
    · have k : C.OutLeaf K a ↔ C.OutLeaf L a := Set.ext_iff.1 h1 a
      have k' := k; rw [l hK, l hL] at k'
      refine ⟨by tauto, fun m => ?_⟩
      have q := congrFun h2 a
      have m' : C.OutLeaf K a := (l hK a).2 ⟨m, ha⟩
      simpa [Cut.out, m', k.1 m'] using q
    · have k : (e ∈ K.E ∧ ¬ C.InEdge K e) ↔ (e ∈ L.E ∧ ¬ C.InEdge L e) := Set.ext_iff.1 h3 e
      rw [ed hK, ed hL] at k; tauto
  · rintro ⟨h1, h2⟩
    have k : ∀ a, C.OutLeaf K a ↔ C.OutLeaf L a := fun a => by
      rw [l hK, l hL]; have := h1 a; tauto
    refine Cut.Part.ext' (Set.ext k) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases m : C.OutLeaf K a
      · have m' := (l hK a).1 m
        simp [Cut.out, m, (k a).1 m, (h1 a m'.2).2 m'.1]
      · have m2 : ¬ _ := fun x => m ((k a).2 x)
        simp only [Cut.out, if_neg m, if_neg m2]
    · show (e ∈ K.E ∧ ¬ C.InEdge K e) ↔ (e ∈ L.E ∧ ¬ C.InEdge L e)
      rw [ed hK, ed hL]; have := h2 e; tauto

theorem ins_iff {K L : Comp} (hK : K ∈ C.fam nm) (hL : L ∈ C.fam nm) : C.ins K = C.ins L ↔
    (∀ a, nm a ≠ .out → (a ∈ K.leaves ↔ a ∈ L.leaves) ∧ (a ∈ K.leaves → K.owner a = L.owner a)) ∧
    ∀ e : Edge, nm e.1 = .ins ∨ nm e.2 = .ins → (e ∈ K.E ↔ e ∈ L.E) := by
  have l : ∀ {K}, K ∈ C.fam nm → ∀ a, C.InLeaf K a ↔ a ∈ K.leaves ∧ nm a ≠ .out := fun h a =>
    ⟨fun ⟨x, y⟩ => ⟨x, h.2 a x ▸ y⟩, fun ⟨x, y⟩ => ⟨x, (h.2 a x).symm ▸ y⟩⟩
  have ed : ∀ {K}, K ∈ C.fam nm → ∀ e, (e ∈ K.E ∧ C.InEdge K e) ↔ e ∈ K.E ∧ (nm e.1 = .ins ∨ nm e.2 = .ins) :=
    fun h e => and_congr_right fun he => by
      rw [Cut.InEdge, h.2 _ (h.1.edges e he).1, h.2 _ (h.1.edges e he).2]
  constructor
  · intro h
    have h1 := congrArg Cut.Part.leaves h
    have h2 := congrArg Cut.Part.owner h
    have h3 := congrArg Cut.Part.E h
    refine ⟨fun a ha => ?_, fun e e1 => ?_⟩
    · have k : C.InLeaf K a ↔ C.InLeaf L a := Set.ext_iff.1 h1 a
      have k' := k; rw [l hK, l hL] at k'
      refine ⟨by tauto, fun m => ?_⟩
      have q := congrFun h2 a
      have m' : C.InLeaf K a := (l hK a).2 ⟨m, ha⟩
      simpa [Cut.ins, m', k.1 m'] using q
    · have k : (e ∈ K.E ∧ C.InEdge K e) ↔ (e ∈ L.E ∧ C.InEdge L e) := Set.ext_iff.1 h3 e
      rw [ed hK, ed hL] at k; tauto
  · rintro ⟨h1, h2⟩
    have k : ∀ a, C.InLeaf K a ↔ C.InLeaf L a := fun a => by
      rw [l hK, l hL]; have := h1 a; tauto
    refine Cut.Part.ext' (Set.ext k) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases m : C.InLeaf K a
      · have m' := (l hK a).1 m
        simp [Cut.ins, m, (k a).1 m, (h1 a m'.2).2 m'.1]
      · have m2 : ¬ _ := fun x => m ((k a).2 x)
        simp only [Cut.ins, if_neg m, if_neg m2]
    · show (e ∈ K.E ∧ C.InEdge K e) ↔ (e ∈ L.E ∧ C.InEdge L e)
      rw [ed hK, ed hL]; have := h2 e; tauto

theorem mem_face {K : Comp} (hK : K ∈ C.fam nm) {a o : ℕ} :
    (a, o) ∈ C.faceOf K ↔ a ∈ K.leaves ∧ K.owner a = some o ∧ nm a = .face :=
  ⟨fun ⟨h, h', s⟩ => ⟨h, h', by rw [← hK.2 a h, C.cls_some h', s]⟩,
   fun ⟨h, h', s⟩ => ⟨h, h', by rw [← C.cls_some h', hK.2 a h, s]⟩⟩

theorem face_out_eq {K L : Comp} (h : C.out K = C.out L) : C.faceOf K = C.faceOf L := by
  rw [← C.face_out, ← C.face_out, h]
theorem face_ins_eq {K L : Comp} (h : C.ins K = C.ins L) : C.faceOf K = C.faceOf L := by
  rw [← C.face_ins, ← C.face_ins, h]

theorem faceOf_eq_of_two_fibres {G₁ G₂ H₁ H₂ : Comp} (g₁ : G₁ ∈ C.fam nm) (g₂ : G₂ ∈ C.fam nm)
    (h₁ : H₁ ∈ C.fam nm) (h₂ : H₂ ∈ C.fam nm)
    (gi : C.ins G₁ = C.ins G₂) (go : C.out G₁ ≠ C.out G₂) (ho : C.out H₁ = C.out H₂) (hi : C.ins H₁ ≠ C.ins H₂)
    (hall : ∀ K ∈ C.fam nm, C.ins K = C.ins G₁ ∨ C.out K = C.out H₁) :
    C.faceOf G₁ = C.faceOf H₁ := by
  by_contra hne
  have fg := face_ins_eq gi
  have fh := face_out_eq ho
  have two : ∀ K ∈ C.fam nm, C.faceOf K = C.faceOf G₁ ∨ C.faceOf K = C.faceOf H₁ := fun K hK =>
    (hall K hK).imp face_ins_eq face_out_eq
  have nl : ∀ {K}, K ∈ C.fam nm → ∀ {a}, nm a = .face → (∀ o, (a, o) ∉ C.faceOf K) → a ∉ K.leaves := by
    intro K hK a ha h m
    obtain ⟨o, ho, -⟩ := leafFace hK m ha
    exact h o ((mem_face hK).2 ⟨m, ho, ha⟩)
  -- no leaf of `H₁`'s face is missing from `G₁`
  have c1 : ∀ a o, (a, o) ∈ C.faceOf H₁ → ∃ o', (a, o') ∈ C.faceOf G₁ := by
    intro a o hm
    by_contra hn
    have hn : ∀ o', (a, o') ∉ C.faceOf G₁ := fun o' h => hn ⟨o', h⟩
    obtain ⟨m, mo, mf⟩ := (mem_face h₁).1 hm
    have n1 := nl g₁ mf hn
    have n2 := nl g₂ mf (fg ▸ hn)
    have w := h₁.1.own a m o mo
    have s : C.side o = nm a := by rw [← C.cls_some mo, h₁.2 a m]
    have k1 := add_fam g₁ n1 w.1 w.2 s
    have k2 := add_fam g₂ n2 w.1 w.2 s
    have out : ∀ {G}, add a o G ∈ C.fam nm → (∀ o', (a, o') ∉ C.faceOf G₁) → C.out (add a o G) = C.out H₁ := by
      intro G hG hn'
      refine (hall _ hG).resolve_left fun h => hn' o ?_
      rw [← face_ins_eq h]
      exact (mem_face hG).2 ⟨.head _, if_pos (.head _), mf⟩
    have e := (out k1 hn).trans (out k2 hn).symm
    apply go
    rw [out_iff k1 k2] at e
    rw [out_iff g₁ g₂]
    refine ⟨fun b hb => ?_, e.2⟩
    by_cases hba : b = a
    · subst hba; exact ⟨iff_of_false n1 n2, fun h => (n1 h).elim⟩
    · simpa [add, Pres.addLeaves, hba] using e.1 b hb
  have c2 : ∀ a o, (a, o) ∈ C.faceOf G₁ → ∃ o', (a, o') ∈ C.faceOf H₁ := by
    intro a o hm
    by_contra hn
    have hn : ∀ o', (a, o') ∉ C.faceOf H₁ := fun o' h => hn ⟨o', h⟩
    obtain ⟨m, mo, mf⟩ := (mem_face g₁).1 hm
    have n1 := nl h₁ mf hn
    have n2 := nl h₂ mf (fh ▸ hn)
    have w := g₁.1.own a m o mo
    have s : C.side o = nm a := by rw [← C.cls_some mo, g₁.2 a m]
    have k1 := add_fam h₁ n1 w.1 w.2 s
    have k2 := add_fam h₂ n2 w.1 w.2 s
    have out : ∀ {G}, add a o G ∈ C.fam nm → C.ins (add a o G) = C.ins G₁ := by
      intro G hG
      refine (hall _ hG).resolve_right fun h => hn o ?_
      rw [← face_out_eq h]
      exact (mem_face hG).2 ⟨.head _, if_pos (.head _), mf⟩
    have e := (out k1).trans (out k2).symm
    apply hi
    rw [ins_iff k1 k2] at e
    rw [ins_iff h₁ h₂]
    refine ⟨fun b hb => ?_, e.2⟩
    by_cases hba : b = a
    · subst hba; exact ⟨iff_of_false n1 n2, fun h => (n1 h).elim⟩
    · simpa [add, Pres.addLeaves, hba] using e.1 b hb
  -- so every member has the same interface leaves
  have dom : ∀ K ∈ C.fam nm, ∀ a o, (a, o) ∈ C.faceOf G₁ ∨ (a, o) ∈ C.faceOf H₁ → a ∈ K.leaves := by
    intro K hK a o h
    have : ∃ o', (a, o') ∈ C.faceOf K := by
      rcases two K hK with e | e <;> rw [e]
      · exact h.elim (fun h => ⟨o, h⟩) (c1 a o)
      · exact h.elim (c2 a o) (fun h => ⟨o, h⟩)
    obtain ⟨o', h'⟩ := this
    exact h'.1
  -- one leaf per interface owner
  have inj : ∀ K ∈ C.fam nm, (C.faceOf K = C.faceOf G₁ ∨ C.faceOf K = C.faceOf H₁) → ∀ a b o,
      (a, o) ∈ C.faceOf K → (b, o) ∈ C.faceOf K → a = b := by
    intro K hK hf a b o ha hb
    by_contra hab
    obtain ⟨ma, oa, fa⟩ := (mem_face hK).1 ha
    obtain ⟨mb, ob, fb⟩ := (mem_face hK).1 hb
    have k := push_fam (φ := fun x => if x = a then b else x) (ow := K.owner) hK
      (fun x _ => by split
                     · next h => rw [h, oa, ob]
                     · rfl)
      (fun x _ => by split
                     · next h => rw [h, fa, fb]
                     · rfl)
      (fun x hx o' ho' hp => by
        split
        · next h => subst h; rw [oa] at ho'; cases ho'; exact (hK.1.own b mb o ob).2 hp
        · exact (hK.1.own x hx o' ho').2 hp)
    have := dom _ k a o (hf.imp (fun h => by rw [← h]; exact ha) (fun h => by rw [← h]; exact ha))
    obtain ⟨x, -, hx⟩ := List.mem_map.1 this
    split at hx
    · exact hab hx.symm
    · next h => exact h hx
  have ran : ∀ a o, (a, o) ∈ C.faceOf G₁ → ∃ b, (b, o) ∈ C.faceOf H₁ := by
    intro a o hm
    by_contra hn
    obtain ⟨m, mo, mf⟩ := (mem_face g₁).1 hm
    have k := del_fam g₁ h₁ m mo hm.2.2 (fun b hb hb' => hn ⟨b, hb, hb', hm.2.2⟩)
    have := dom _ k a o (.inl hm)
    simp [del] at this
  -- transport `G₁`, `G₂` along the owners
  classical
  let φ : ℕ → ℕ := fun a => if h : ∃ b o, (a, o) ∈ C.faceOf G₁ ∧ (b, o) ∈ C.faceOf H₁ then h.choose else a
  have φf : ∀ a o, (a, o) ∈ C.faceOf G₁ → (φ a, o) ∈ C.faceOf H₁ := by
    intro a o h
    obtain ⟨b, hb⟩ := ran a o h
    have hx : ∃ b o, (a, o) ∈ C.faceOf G₁ ∧ (b, o) ∈ C.faceOf H₁ := ⟨b, o, h, hb⟩
    obtain ⟨o', h1, h2⟩ := hx.choose_spec
    have : o' = o := Option.some.inj (h1.2.1.symm.trans h.2.1)
    simp only [φ, dif_pos hx]; exact this ▸ h2
  have φn : ∀ a, nm a ≠ .face → φ a = a := by
    intro a h
    exact dif_neg fun ⟨b, o, h1, _⟩ => h ((mem_face g₁).1 h1).2.2
  let ow : Comp → ℕ → Option ℕ := fun K b => if nm b = .face then H₁.owner b else K.owner b
  have hg : ∀ K ∈ C.fam nm, C.faceOf K = C.faceOf G₁ → push φ (ow K) K ∈ C.fam nm := by
    intro K hK hf
    have fc : ∀ a ∈ K.leaves, nm a = .face → ∃ o, K.owner a = some o ∧ (φ a, o) ∈ C.faceOf H₁ := by
      intro a ha hn
      obtain ⟨o, ho, -⟩ := leafFace hK ha hn
      exact ⟨o, ho, φf a o (hf ▸ (mem_face hK).2 ⟨ha, ho, hn⟩)⟩
    refine push_fam hK ?_ ?_ ?_
    · intro a ha
      by_cases hn : nm a = .face
      · obtain ⟨o, ho, h⟩ := fc a ha hn
        have := (mem_face h₁).1 h
        simp only [ow, if_pos this.2.2, this.2.1, ho]
      · simp only [φn a hn, ow, if_neg hn]
    · intro a ha
      by_cases hn : nm a = .face
      · obtain ⟨o, ho, h⟩ := fc a ha hn
        rw [((mem_face h₁).1 h).2.2, hn]
      · rw [φn a hn]
    · intro a ha o' ho' hp
      by_cases hn : nm a = .face
      · obtain ⟨o, ho, h⟩ := fc a ha hn
        rw [ho] at ho'; cases ho'
        exact (h₁.1.own _ h.1 _ h.2.1).2 hp
      · rw [φn a hn]; exact (hK.1.own a ha o' ho').2 hp
  have k1 := hg G₁ g₁ rfl
  have k2 := hg G₂ g₂ fg.symm
  have fo : ∀ K (hK : K ∈ C.fam nm) (hf : C.faceOf K = C.faceOf G₁), C.out (push φ (ow K) K) = C.out H₁ := by
    intro K hK hf
    refine (hall _ (hg K hK hf)).resolve_left fun h => hne ?_
    have hF := face_ins_eq h
    have sub : ∀ a o, (a, o) ∈ C.faceOf G₁ → (a, o) ∈ C.faceOf H₁ := by
      intro a o hm
      have h1 := φf a o hm
      have h1' := (mem_face h₁).1 h1
      have : (φ a, o) ∈ C.faceOf G₁ := by
        rw [← hF]
        refine (mem_face (hg K hK hf)).2 ⟨List.mem_map_of_mem (hf ▸ hm : (a, o) ∈ C.faceOf K).1, ?_, h1'.2.2⟩
        show ow K (φ a) = _
        simp only [ow, if_pos h1'.2.2, h1'.2.1]
      exact inj _ g₁ (.inl rfl) _ _ _ this hm ▸ h1
    ext ⟨a, o⟩
    refine ⟨sub a o, fun hm => ?_⟩
    obtain ⟨o', h'⟩ := c1 a o hm
    have : o' = o := Option.some.inj ((sub a o' h').2.1.symm.trans hm.2.1)
    exact this ▸ h'
  have e := (fo G₁ g₁ rfl).trans (fo G₂ g₂ fg.symm).symm
  rw [out_iff k1 k2] at e
  apply go
  -- `φ` is injective on leaves off the inside
  have φi : ∀ a b, (nm a = .face → ∃ o, (a, o) ∈ C.faceOf G₁) → (nm b = .face → ∃ o, (b, o) ∈ C.faceOf G₁) →
      φ a = φ b → a = b := by
    intro a b ha hb hab
    by_cases na : nm a = .face <;> by_cases nb : nm b = .face
    · obtain ⟨o, ho⟩ := ha na
      obtain ⟨o', ho'⟩ := hb nb
      have h1 := φf a o ho
      have h2 := φf b o' ho'
      have : o = o' := Option.some.inj (h1.2.1.symm.trans (hab ▸ h2.2.1))
      exact inj _ g₁ (.inl rfl) _ _ o ho (this ▸ ho')
    · obtain ⟨o, ho⟩ := ha na
      have h1 := ((mem_face h₁).1 (φf a o ho)).2.2
      rw [hab, φn b nb] at h1; exact (nb h1).elim
    · obtain ⟨o, ho⟩ := hb nb
      have h1 := ((mem_face h₁).1 (φf b o ho)).2.2
      rw [← hab, φn a na] at h1; exact (na h1).elim
    · rwa [φn a na, φn b nb] at hab
  have fl : ∀ K ∈ C.fam nm, C.faceOf K = C.faceOf G₁ → ∀ a ∈ K.leaves, nm a = .face → ∃ o, (a, o) ∈ C.faceOf G₁ := by
    intro K hK hf a ha hn
    obtain ⟨o, ho, -⟩ := leafFace hK ha hn
    exact ⟨o, hf ▸ (mem_face hK).2 ⟨ha, ho, hn⟩⟩
  have nφ : ∀ a, nm a ≠ .ins → nm (φ a) ≠ .ins := by
    intro a ha
    by_cases hx : ∃ b o, (a, o) ∈ C.faceOf G₁ ∧ (b, o) ∈ C.faceOf H₁
    · obtain ⟨b, o, h, -⟩ := hx
      rw [((mem_face h₁).1 (φf a o h)).2.2]; decide
    · simpa only [φ, dif_neg hx] using ha
  have half : ∀ K ∈ C.fam nm, ∀ L ∈ C.fam nm, C.faceOf K = C.faceOf G₁ → C.faceOf L = C.faceOf G₁ →
      ((∀ a, nm a ≠ .ins → (a ∈ (push φ (ow K) K).leaves → a ∈ (push φ (ow L) L).leaves)) →
        ∀ a, nm a ≠ .ins → a ∈ K.leaves → a ∈ L.leaves) ∧
      ((∀ e : Edge, nm e.1 ≠ .ins → nm e.2 ≠ .ins → e ∈ (push φ (ow K) K).E → e ∈ (push φ (ow L) L).E) →
        ∀ e : Edge, nm e.1 ≠ .ins → nm e.2 ≠ .ins → e ∈ K.E → e ∈ L.E) := by
    intro K hK L hL fK fL
    constructor
    · intro h a ha m
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 (h (φ a) (nφ a ha) (List.mem_map_of_mem m))
      exact φi b a (fl L hL fL b hb) (fl K hK fK a m) hab ▸ hb
    · intro h e e1 e2 m
      obtain ⟨f, hf, hfe⟩ := List.mem_map.1 (h (φ e.1, φ e.2) (nφ _ e1) (nφ _ e2) (List.mem_map.2 ⟨e, m, rfl⟩))
      have mf := hL.1.edges f hf
      have me := hK.1.edges e m
      have : f = e := Prod.ext (φi _ _ (fl L hL fL _ mf.1) (fl K hK fK _ me.1) (congrArg Prod.fst hfe))
        (φi _ _ (fl L hL fL _ mf.2) (fl K hK fK _ me.2) (congrArg Prod.snd hfe))
      exact this ▸ hf
  have A := half G₁ g₁ G₂ g₂ rfl fg.symm
  have B := half G₂ g₂ G₁ g₁ fg.symm rfl
  rw [out_iff g₁ g₂]
  refine ⟨fun a ha => ⟨⟨A.1 (fun a h => (e.1 a h).1.1) a ha, B.1 (fun a h => (e.1 a h).1.2) a ha⟩, fun m => ?_⟩,
    fun x h1 h2 => ⟨A.2 (fun x h h' => (e.2 x h h').1) x h1 h2, B.2 (fun x h h' => (e.2 x h h').2) x h1 h2⟩⟩
  by_cases hn : nm a = .face
  · exact (((ins_iff g₁ g₂).1 gi).1 a (by rw [hn]; decide)).2 m
  · have := (e.1 a ha).2 (List.mem_map.2 ⟨a, m, φn a hn⟩)
    simpa [push, ow, hn] using this

/-- The inside child: one value under `false`, two under `true`. -/
def insideChild : Forest Bool := .cons (fun p x => p || !x) [false, true] .nil .nil
/-- The outside child: two values under `false`, one under `true`. -/
def outsideChild : Forest Bool := .cons (fun p x => !p || !x) [false, true] .nil .nil

theorem no_sealed_cut : ¬ ∃ (R : Pres) (C : Cut R) (nm : ℕ → Side),
    SamePairs (C.pre nm) (Tree.cut ⟨[false, true], insideChild.append outsideChild⟩ insideChild.len) := by
  rintro ⟨R, C, nm, f, g, hf, hg, e⟩
  let lf (b : Bool) : Labels Bool := .cons b .nil .nil
  rw [Tree.cut_image] at e
  have mk : ∀ p x y, (p || !x) = true → (!p || !y) = true →
      ∃ K ∈ C.fam nm, f (C.ins K) = (p, lf x) ∧ g (C.out K) = (p, lf y) := by
    intro p x y hx hy
    have : ((p, lf x), (p, lf y)) ∈ (fun m => (f ((C.pre nm).ins m), g ((C.pre nm).out m))) '' C.fam nm := by
      rw [e]
      exact ⟨⟨by cases p <;> simp, by cases x <;> simp, hx, trivial, trivial⟩,
        ⟨by cases p <;> simp, by cases y <;> simp, hy, trivial, trivial⟩, rfl⟩
    obtain ⟨K, hK, h⟩ := this
    exact ⟨K, hK, congrArg Prod.fst h, congrArg Prod.snd h⟩
  obtain ⟨G₁, g₁, a1, b1⟩ := mk false false false rfl rfl
  obtain ⟨G₂, g₂, a2, b2⟩ := mk false false true rfl rfl
  obtain ⟨H₁, h₁, c1, d1⟩ := mk true false false rfl rfl
  obtain ⟨H₂, h₂, c2, d2⟩ := mk true true false rfl rfl
  have fi : ∀ K ∈ C.fam nm, ∀ L ∈ C.fam nm, f (C.ins K) = f (C.ins L) → C.ins K = C.ins L :=
    fun K hK L hL h => hf ⟨K, hK, rfl⟩ ⟨L, hL, rfl⟩ h
  have gi : ∀ K ∈ C.fam nm, ∀ L ∈ C.fam nm, g (C.out K) = g (C.out L) → C.out K = C.out L :=
    fun K hK L hL h => hg ⟨K, hK, rfl⟩ ⟨L, hL, rfl⟩ h
  have all : ∀ K ∈ C.fam nm, ∃ p x y, (p || !x) = true ∧ (!p || !y) = true ∧
      f (C.ins K) = (p, lf x) ∧ g (C.out K) = (p, lf y) := by
    intro K hK
    have := e.subset ⟨K, hK, rfl⟩
    change (f (C.ins K), g (C.out K)) ∈ _ at this
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, h3⟩ := this
    rcases hx : f (C.ins K) with ⟨p, l⟩
    rcases hy : g (C.out K) with ⟨q, l'⟩
    rw [hx] at h1 h3; rw [hy] at h2 h3
    simp only at h1 h2 h3; subst h3
    match l, l', h1, h2 with
    | .cons x .nil .nil, .cons y .nil .nil, h1, h2 => exact ⟨p, x, y, h1.2.1, h2.2.1, rfl, rfl⟩
  have same : C.faceOf G₁ = C.faceOf H₁ := by
    refine faceOf_eq_of_two_fibres g₁ g₂ h₁ h₂ (fi _ g₁ _ g₂ (a1.trans a2.symm)) (fun h => ?_)
      (gi _ h₁ _ h₂ (d1.trans d2.symm)) (fun h => ?_) (fun K hK => ?_)
    · have := b1.symm.trans ((congrArg g h).trans b2); simp [lf] at this
    · have := c1.symm.trans ((congrArg f h).trans c2); simp [lf] at this
    · obtain ⟨p, x, y, hx, hy, h1, h2⟩ := all K hK
      cases p
      · left; cases x <;> simp at hx; exact fi _ hK _ g₁ (h1.trans a1.symm)
      · right; cases y <;> simp at hy; exact gi _ hK _ h₁ (h2.trans d1.symm)
  obtain ⟨K, hK, hi, ho⟩ := C.amalg nm G₁ g₁ H₁ h₁ (by
    show C.face (C.ins G₁) = C.face (C.out H₁); rw [C.face_ins, C.face_out, same])
  obtain ⟨p, x, y, -, -, h1, h2⟩ := all K hK
  have q1 := h1.symm.trans ((congrArg f hi).trans a1)
  have q2 := h2.symm.trans ((congrArg g ho).trans d1)
  simp at q1 q2; exact absurd (q1.1.symm.trans q2.1) (by decide)

end Cascade.Form.OpenGlue.TreeCuts
