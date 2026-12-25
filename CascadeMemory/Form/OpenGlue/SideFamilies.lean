import Form.OpenGlue

/-!
# A sealed cut as the fibre product of independently declared sides

The inside and outside halves of a sealed cut are described here from the demands of their own side, without the
family of whole completions.  When no known connection joins an inside referent to an outside one, the family is the
fibre product of the two side families over interface values; otherwise it is so only if that fibre product is empty
(`image_eq_join_sides_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.SideFamilies
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open Cascade.Assembly

/-- `R` with only the demands on referents satisfying `p`: other referents need not be present, and a known connection
is required only when both its ends satisfy `p`.  Referents, containment and licensing are those of `R`. -/
def demanding (R : Pres) (p : Nat → Bool) : Pres :=
  { R with unsettled := R.unsettled ++ R.refs.filter (!p ·), known := R.known.filter fun e => p e.1 && p e.2 }

variable {R : Pres} (C : Cut R) (nm : Nat → Side) {p : Nat → Bool} {G G₁ G₂ : Comp}

theorem ups_demanding : (demanding R p).ups = R.ups := by
  have h : ∀ k o, (demanding R p).upsF k o = R.upsF k o := by
    intro k
    induction k with
    | zero => intro o; rfl
    | succ k ih =>
      intro o
      show o :: (match R.parentOf o with | some w => (demanding R p).upsF k w | none => []) = _
      simp only [ih, Pres.upsF]
      rfl
  exact funext fun o => h _ o

theorem lic_demanding : (demanding R p).lic = R.lic := by
  have h : (demanding R p).upsO = R.upsO := by
    funext o; cases o <;> simp [Pres.upsO, ups_demanding]
  funext a b
  simp only [Pres.lic, Pres.excl, Pres.sameSide, Pres.auth, Pres.sepD, h, ups_demanding]
  rfl

theorem completes_demanding_iff : (demanding R p).Completes G ↔
    (∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) ∧
    (∀ a ∈ G.leaves, ∀ o, G.owner a = some o → R.isHolder o = true ∧ (R.isPoint o = true → a = o)) ∧
    (∀ e ∈ G.E, R.lic (G.owner e.1) (G.owner e.2) = true) ∧
    (∀ x ∈ R.refs, p x = true → x ∉ R.unsettled → ∃ a ∈ G.leaves, R.den G x a) ∧
    ∀ e ∈ R.known, p e.1 = true → p e.2 = true → ∃ f ∈ G.E, R.den G e.1 f.1 ∧ R.den G e.2 f.2 := by
  have hd : ∀ x a, (demanding R p).den G x a ↔ R.den G x a := fun x a => by simp [Pres.den, ups_demanding]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, by simpa only [lic_demanding] using h₄, fun x hx hp hu => ?_, fun e he hp hq => ?_⟩
    · simpa only [hd] using h₃ x hx (by simp [demanding, hu, hp])
    · simpa only [hd] using h₅ e (by simp [demanding, he, hp, hq])
  · rintro ⟨h₁, h₂, h₄, h₃, h₅⟩
    refine ⟨h₁, h₂, fun x hx hu => ?_, by simpa only [lic_demanding] using h₄, fun e he => ?_⟩
    · have hx' : x ∈ R.refs := hx
      simp only [demanding, List.mem_append, List.mem_filter, not_or, not_and, Bool.not_eq_true'] at hu
      simpa only [hd] using h₃ x hx (by simpa using hu.2 hx') hu.1
    · simp only [demanding, List.mem_filter, Bool.and_eq_true] at he
      simpa only [hd] using h₅ e he.1 he.2.1 he.2.2

/-- The same cut for the reduced demands. -/
def cut (p : Nat → Bool) : Cut (demanding R p) where
  side := C.side
  ups_ins := by rw [ups_demanding]; exact C.ups_ins
  ups_out := by rw [ups_demanding]; exact C.ups_out
  ups_face := by rw [ups_demanding]; exact C.ups_face
  face_bottom := by rw [ups_demanding]; exact C.face_bottom
  sealed_ext := by rw [lic_demanding]; exact C.sealed_ext
  sealed_out := by rw [lic_demanding]; exact C.sealed_out

/-- The inside halves admitted by the demands on inside and interface referents. -/
def insides : Set Cut.Part := C.ins '' (cut C (C.side · != .out)).fam nm

/-- The outside halves admitted by the demands on outside and interface referents. -/
def outsides : Set Cut.Part := C.out '' (cut C (C.side · != .ins)).fam nm

/-- A known connection joins an inside referent to an outside one. -/
def Crossing : Prop :=
  ∃ e ∈ R.known, (C.side e.1 = .ins ∧ C.side e.2 = .out) ∨ (C.side e.1 = .out ∧ C.side e.2 = .ins)

theorem image_eq_join_sides_iff :
    (fun G => (C.ins G, C.out G)) '' C.fam nm =
        join (insides C nm) (outsides C nm) (fun x y => C.face x = C.face y) ↔
      (Crossing C → join (insides C nm) (outsides C nm) (fun x y => C.face x = C.face y) = ∅) := by
  have weaken {G} (p) (h : R.Completes G) : (demanding R p).Completes G :=
    completes_demanding_iff.2 ⟨h.edges, h.own, h.lic, fun x hx _ => h.pres x hx, fun e he _ _ => h.kn e he⟩
  constructor
  · rintro h ⟨e, he, hs⟩
    rw [← h, Set.image_eq_empty]
    refine Set.eq_empty_of_forall_notMem fun G hG => ?_
    obtain ⟨f, hf, h₁, h₂⟩ := hG.1.kn e he
    have hl := hG.1.edges f hf
    have hz := C.sealed_edge hG.1 hf
    rcases hs with ⟨s₁, s₂⟩ | ⟨s₁, s₂⟩
    · exact hz.1 ((C.den_side hG.1 hl.1 h₁).1 s₁) ((C.den_side hG.1 hl.2 h₂).2.1 s₂)
    · exact hz.2 ((C.den_side hG.1 hl.2 h₂).1 s₂) ((C.den_side hG.1 hl.1 h₁).2.1 s₁)
  · intro hx
    by_cases hX : Crossing C
    · rw [hx hX, Set.image_eq_empty]
      refine Set.eq_empty_of_forall_notMem fun G hG => ?_
      have : (C.ins G, C.out G) ∈ (∅ : Set (Cut.Part × Cut.Part)) := hx hX ▸
        ⟨⟨G, ⟨weaken _ hG.1, hG.2⟩, rfl⟩, ⟨G, ⟨weaken _ hG.1, hG.2⟩, rfl⟩, C.face_compat G⟩
      exact this
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨G, hG, rfl⟩
      exact ⟨⟨G, ⟨weaken _ hG.1, hG.2⟩, rfl⟩, ⟨G, ⟨weaken _ hG.1, hG.2⟩, rfl⟩, C.face_compat G⟩
    · rintro ⟨_, _⟩ ⟨⟨G₁, ⟨hG₁, d₁⟩, rfl⟩, ⟨G₂, ⟨hG₂, d₂⟩, rfl⟩, hf⟩
      have hf : C.faceOf G₁ = C.faceOf G₂ := by simpa only [Cut.face_ins, Cut.face_out] using hf
      -- with no demands at all, both complete and recombine
      let C₀ := cut C fun _ => false
      obtain ⟨e₁, o₁, l₁, pr₁, kn₁⟩ := completes_demanding_iff.1 hG₁
      obtain ⟨e₂, o₂, l₂, pr₂, kn₂⟩ := completes_demanding_iff.1 hG₂
      have c₁ : (demanding R fun _ => false).Completes G₁ :=
        completes_demanding_iff.2 ⟨e₁, o₁, l₁, by simp, by simp⟩
      have c₂ : (demanding R fun _ => false).Completes G₂ :=
        completes_demanding_iff.2 ⟨e₂, o₂, l₂, by simp, by simp⟩
      obtain ⟨e₃, o₃, l₃, -, -⟩ := completes_demanding_iff.1 (C₀.recomb_completes c₁ c₂ d₁ d₂ hf)
      -- leaves of a referent off the other side are kept
      have k₁ : ∀ x a, a ∈ G₁.leaves → R.den G₁ x a → C.side x ≠ .out →
          a ∈ (C.recomb G₁ G₂).leaves ∧ R.den (C.recomb G₁ G₂) x a := by
        rintro x a ha hd hs
        have hc := C₀.den_side c₁ ha (by simpa [Pres.den, ups_demanding] using hd)
        obtain ⟨o, ho, hxo⟩ := hd
        cases h : C.side x with
        | out => exact (hs h).elim
        | ins =>
          exact ⟨C.mem_recomb_leaves.2 (.inl ⟨ha, hc.1 h⟩), o, (C.owner_recomb_ins ha (hc.1 h)).trans ho, hxo⟩
        | face =>
          have := C.owner_recomb_face hf d₁ d₂ ha ((C.cls_some (hc.2.2 h)).trans h)
          exact ⟨C.mem_recomb_leaves.2 (.inr ⟨this.2.1, by rw [this.2.2]; decide⟩), o, this.1.trans ho, hxo⟩
      have n₂ : ∀ x a, a ∈ G₂.leaves → R.den G₂ x a → C.side x ≠ .ins → C.cls G₂ a ≠ .ins := by
        intro x a ha hd hs
        have hc := C₀.den_side c₂ ha (by simpa [Pres.den, ups_demanding] using hd)
        cases h : C.side x with
        | ins => exact (hs h).elim
        | out => exact fun e => Side.noConfusion (e.symm.trans (hc.2.1 h))
        | face => exact fun e => Side.noConfusion (e.symm.trans ((C.cls_some (hc.2.2 h)).trans h))
      have k₂ : ∀ x a, a ∈ G₂.leaves → R.den G₂ x a → C.side x ≠ .ins →
          a ∈ (C.recomb G₁ G₂).leaves ∧ R.den (C.recomb G₁ G₂) x a := by
        rintro x a ha ⟨o, ho, hxo⟩ hs
        have hc := n₂ x a ha ⟨o, ho, hxo⟩ hs
        exact ⟨C.mem_recomb_leaves.2 (.inr ⟨ha, hc⟩), o, (C.owner_recomb_out d₁ d₂ ha hc).trans ho, hxo⟩
      refine ⟨C.recomb G₁ G₂, ⟨⟨e₃, o₃, fun x hxR hu => ?_, l₃, fun e he => ?_⟩, C.recomb_disc d₁ d₂⟩,
        Prod.ext (C₀.ins_recomb c₁ c₂ d₁ d₂ hf) (C₀.out_recomb c₁ c₂ d₁ d₂ hf)⟩
      · by_cases hs : C.side x = .ins
        · obtain ⟨a, ha, hd⟩ := pr₁ x hxR (by simp [hs]) hu
          exact ⟨a, k₁ x a ha hd (by simp [hs])⟩
        · obtain ⟨a, ha, hd⟩ := pr₂ x hxR (by simp [hs]) hu
          exact ⟨a, k₂ x a ha hd hs⟩
      · by_cases hs : C.side e.1 = .ins ∨ C.side e.2 = .ins
        · have s₁ : C.side e.1 ≠ .out := fun h => hX ⟨e, he, .inr ⟨h, hs.resolve_left (by simp [h])⟩⟩
          have s₂ : C.side e.2 ≠ .out := fun h => hX ⟨e, he, .inl ⟨hs.resolve_right (by simp [h]), h⟩⟩
          obtain ⟨f, hf, h₁, h₂⟩ := kn₁ e he (by simp [s₁]) (by simp [s₂])
          have hl := e₁ f hf
          have hin : C.InEdge G₁ f := hs.imp
            (C₀.den_side c₁ hl.1 (by simpa [Pres.den, ups_demanding] using h₁)).1
            (C₀.den_side c₁ hl.2 (by simpa [Pres.den, ups_demanding] using h₂)).1
          exact ⟨f, C.mem_recomb_E.2 (.inl ⟨hf, hin⟩), (k₁ _ _ hl.1 h₁ s₁).2, (k₁ _ _ hl.2 h₂ s₂).2⟩
        · obtain ⟨s₁, s₂⟩ := not_or.1 hs
          obtain ⟨f, hf, h₁, h₂⟩ := kn₂ e he (by simp [s₁]) (by simp [s₂])
          have hl := e₂ f hf
          exact ⟨f, C.mem_recomb_E.2 (.inr ⟨hf, not_or.2 ⟨n₂ _ _ hl.1 h₁ s₁, n₂ _ _ hl.2 h₂ s₂⟩⟩),
            (k₂ _ _ hl.1 h₁ s₁).2, (k₂ _ _ hl.2 h₂ s₂).2⟩

end Cascade.Form.OpenGlue.SideFamilies
