import Form.OpenGlue

/-!
# Recombination when only the inside's completion keeps to its side

The inside of one completion and the outside of another recombine to a completion when sides are constant along
containment above each holder, leaf names determine sides, the two interface values agree, and the completion supplying
the inside has no connection between an inside leaf and an outside one (`recomb_completes`).  The presentation may
license such connections, and the other completion may have them.  The premise on the first completion cannot be dropped
(`Unsealed.no_recombination`), nor can constancy along containment, even for a resolved presentation
(`Form.Pres.Open.Straddle.nested_no_recombination`).

Without constancy along containment the recombination is a completion iff every settled referent and every known
connection is supplied by the inside of the first or by the rest of the second (`recomb_completes_iff`).  Every
completion belongs to a case, a choice of the settled referents and known connections that the inside supplies
(`exists_supplied`), and within a case completions with equal interface values recombine, staying in it
(`recomb_supplied`), when the first keeps to its side.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.OneSidedSeal
open _root_.Form _root_.Form.Pres _root_.Form.Pres.Open

/-- The parts and recombination of a side assignment that need not be a sealed cut of the presentation at hand: it is
one of the presentation that declares nothing. -/
def sides (s : ℕ → Side) : Cut ⟨[], [], [], [], [], [], [], []⟩ where
  side := s
  ups_ins := by simp
  ups_out := by simp
  ups_face := by simp
  face_bottom := by simp
  sealed_ext := by simp [holders]
  sealed_out := by simp [holders]

/-- The settled referent `x` has a leaf below it in the inside part of `G` (`i` true), or one outside it. -/
def Meets (R : Pres) (s : ℕ → Side) (G : Comp) (i : Prop) (x : ℕ) : Prop :=
  ∃ a ∈ G.leaves, ((sides s).cls G a = .ins ↔ i) ∧ R.den G x a

/-- The known connection `e` is realized by a connection of `G` touching the inside (`i` true), or by another one. -/
def Joins (R : Pres) (s : ℕ → Side) (G : Comp) (i : Prop) (e : Edge) : Prop :=
  ∃ f ∈ G.E, ((sides s).InEdge G f ↔ i) ∧ R.den G e.1 f.1 ∧ R.den G e.2 f.2

/-- The completions in which the settled referents in `X` and the known connections in `K` are supplied by the inside,
and the others by the rest. -/
def Supplied (R : Pres) (s : ℕ → Side) (X : ℕ → Prop) (K : Edge → Prop) (G : Comp) : Prop :=
  R.Completes G ∧ (∀ x ∈ R.refs, x ∉ R.unsettled → Meets R s G (X x) x) ∧ ∀ e ∈ R.known, Joins R s G (K e) e

theorem exists_supplied {R : Pres} {G : Comp} (s : ℕ → Side) (hG : R.Completes G) :
    ∃ X K, Supplied R s X K G := by
  refine ⟨fun x => Meets R s G True x, fun e => Joins R s G True e, hG, fun x hx hu => ?_, fun e he => ?_⟩
  · by_cases h : Meets R s G True x
    · simp only [h]
    · obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
      exact ⟨a, ha, iff_of_false (fun hc => h ⟨a, ha, iff_true_intro hc, hd⟩) h, hd⟩
  · by_cases h : Joins R s G True e
    · simp only [h]
    · obtain ⟨f, hf, hd⟩ := hG.kn e he
      exact ⟨f, hf, iff_of_false (fun hc => h ⟨f, hf, iff_true_intro hc, hd⟩) h, hd⟩

private theorem kept₁ {s nm : ℕ → Side} {G₁ G₂ : Comp} (h₁ : (sides s).Disc nm G₁) (h₂ : (sides s).Disc nm G₂)
    (hf : (sides s).faceOf G₁ = (sides s).faceOf G₂) (a : ℕ) (ha : a ∈ G₁.leaves) (hc : (sides s).cls G₁ a ≠ .out) :
    a ∈ ((sides s).recomb G₁ G₂).leaves ∧ ((sides s).recomb G₁ G₂).owner a = G₁.owner a := by
  cases h : (sides s).cls G₁ a with
  | ins => exact ⟨(sides s).mem_recomb_leaves.2 (.inl ⟨ha, h⟩), (sides s).owner_recomb_ins ha h⟩
  | face =>
    have := (sides s).owner_recomb_face hf h₁ h₂ ha h
    exact ⟨(sides s).mem_recomb_leaves.2 (.inr ⟨this.2.1, by simp [this.2.2]⟩), this.1⟩
  | out => exact (hc h).elim

private theorem kept₂ {s nm : ℕ → Side} {G₁ G₂ : Comp} (h₁ : (sides s).Disc nm G₁) (h₂ : (sides s).Disc nm G₂)
    (a : ℕ) (ha : a ∈ G₂.leaves) (hc : (sides s).cls G₂ a ≠ .ins) :
    a ∈ ((sides s).recomb G₁ G₂).leaves ∧ ((sides s).recomb G₁ G₂).owner a = G₂.owner a :=
  ⟨(sides s).mem_recomb_leaves.2 (.inr ⟨ha, hc⟩), (sides s).owner_recomb_out h₁ h₂ ha hc⟩

private theorem ends {s : ℕ → Side} {G : Comp} (keeps : ∀ e ∈ G.E,
    ((sides s).cls G e.1 = .ins → (sides s).cls G e.2 ≠ .out) ∧
      ((sides s).cls G e.2 = .ins → (sides s).cls G e.1 ≠ .out))
    (e : Edge) (he : e ∈ G.E) (h : (sides s).InEdge G e) : (sides s).cls G e.1 ≠ .out ∧ (sides s).cls G e.2 ≠ .out := by
  rcases h with h | h
  · exact ⟨by simp [h], (keeps e he).1 h⟩
  · exact ⟨(keeps e he).2 h, by simp [h]⟩

section
variable {R : Pres} {s nm : ℕ → Side} {G₁ G₂ : Comp} (hG₁ : R.Completes G₁) (hG₂ : R.Completes G₂)
  (keeps : ∀ e ∈ G₁.E, ((sides s).cls G₁ e.1 = .ins → (sides s).cls G₁ e.2 ≠ .out) ∧
    ((sides s).cls G₁ e.2 = .ins → (sides s).cls G₁ e.1 ≠ .out))
  (h₁ : (sides s).Disc nm G₁) (h₂ : (sides s).Disc nm G₂) (hf : (sides s).faceOf G₁ = (sides s).faceOf G₂)
include hG₁ hG₂ keeps h₁ h₂ hf

theorem recomb_completes_iff : R.Completes ((sides s).recomb G₁ G₂) ↔
    (∀ x ∈ R.refs, x ∉ R.unsettled → Meets R s G₁ True x ∨ Meets R s G₂ False x) ∧
      ∀ e ∈ R.known, Joins R s G₁ True e ∨ Joins R s G₂ False e := by
  set C := sides s
  set K := C.recomb G₁ G₂
  have k₁ : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → a ∈ K.leaves ∧ K.owner a = G₁.owner a := kept₁ h₁ h₂ hf
  have k₂ : ∀ a ∈ G₂.leaves, C.cls G₂ a ≠ .ins → a ∈ K.leaves ∧ K.owner a = G₂.owner a := kept₂ h₁ h₂
  have e₁ : ∀ e ∈ G₁.E, C.InEdge G₁ e → C.cls G₁ e.1 ≠ .out ∧ C.cls G₁ e.2 ≠ .out := ends keeps
  have l₁ {x a : ℕ} (ha : a ∈ G₁.leaves) (hc : C.cls G₁ a ≠ .out) : R.den K x a ↔ R.den G₁ x a := by
    simp only [Pres.den, (k₁ a ha hc).2]
  have l₂ {x a : ℕ} (ha : a ∈ G₂.leaves) (hc : C.cls G₂ a ≠ .ins) : R.den K x a ↔ R.den G₂ x a := by
    simp only [Pres.den, (k₂ a ha hc).2]
  constructor
  · refine fun hK => ⟨fun x hx hu => ?_, fun e he => ?_⟩
    · obtain ⟨a, ha, hd⟩ := hK.pres x hx hu
      rcases C.mem_recomb_leaves.1 ha with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · exact .inl ⟨a, ha, iff_true_intro hc, (l₁ ha (by simp [hc])).1 hd⟩
      · exact .inr ⟨a, ha, iff_false_intro hc, (l₂ ha hc).1 hd⟩
    · obtain ⟨f, hf, d₁, d₂⟩ := hK.kn e he
      rcases C.mem_recomb_E.1 hf with ⟨hf, hi⟩ | ⟨hf, hi⟩
      · have hl := hG₁.edges f hf
        exact .inl ⟨f, hf, iff_true_intro hi, (l₁ hl.1 (e₁ f hf hi).1).1 d₁, (l₁ hl.2 (e₁ f hf hi).2).1 d₂⟩
      · have hl := hG₂.edges f hf
        exact .inr ⟨f, hf, iff_false_intro hi, (l₂ hl.1 (not_or.1 hi).1).1 d₁, (l₂ hl.2 (not_or.1 hi).2).1 d₂⟩
  rintro ⟨hx', he'⟩
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rcases C.mem_recomb_E.1 he with ⟨he, hi⟩ | ⟨he, hi⟩
    · exact ⟨(k₁ _ (hG₁.edges e he).1 (e₁ e he hi).1).1, (k₁ _ (hG₁.edges e he).2 (e₁ e he hi).2).1⟩
    · exact ⟨(k₂ _ (hG₂.edges e he).1 (not_or.1 hi).1).1, (k₂ _ (hG₂.edges e he).2 (not_or.1 hi).2).1⟩
  · rcases C.mem_recomb_leaves.1 ha with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · exact hG₁.own a ha o ((k₁ a ha (by simp [hc])).2 ▸ ho)
    · exact hG₂.own a ha o ((k₂ a ha hc).2 ▸ ho)
  · rcases hx' x hx hu with ⟨a, ha, hc, hd⟩ | ⟨a, ha, hc, hd⟩
    · have hc : C.cls G₁ a = .ins := hc.2 trivial
      have hc : C.cls G₁ a ≠ .out := by simp [hc]
      exact ⟨a, (k₁ a ha hc).1, (l₁ ha hc).2 hd⟩
    · exact ⟨a, (k₂ a ha hc.1).1, (l₂ ha hc.1).2 hd⟩
  · rcases C.mem_recomb_E.1 he with ⟨he, hi⟩ | ⟨he, hi⟩
    · rw [(k₁ _ (hG₁.edges e he).1 (e₁ e he hi).1).2, (k₁ _ (hG₁.edges e he).2 (e₁ e he hi).2).2]
      exact hG₁.lic e he
    · rw [(k₂ _ (hG₂.edges e he).1 (not_or.1 hi).1).2, (k₂ _ (hG₂.edges e he).2 (not_or.1 hi).2).2]
      exact hG₂.lic e he
  · rcases he' e he with ⟨f, hf, hi, d₁, d₂⟩ | ⟨f, hf, hi, d₁, d₂⟩
    · have hi := hi.2 trivial
      have hl := hG₁.edges f hf
      exact ⟨f, C.mem_recomb_E.2 (.inl ⟨hf, hi⟩), (l₁ hl.1 (e₁ f hf hi).1).2 d₁, (l₁ hl.2 (e₁ f hf hi).2).2 d₂⟩
    · have hi : ¬ C.InEdge G₂ f := hi.1
      have hl := hG₂.edges f hf
      exact ⟨f, C.mem_recomb_E.2 (.inr ⟨hf, hi⟩), (l₂ hl.1 (not_or.1 hi).1).2 d₁, (l₂ hl.2 (not_or.1 hi).2).2 d₂⟩

theorem recomb_parts : (sides s).ins ((sides s).recomb G₁ G₂) = (sides s).ins G₁ ∧
    (sides s).out ((sides s).recomb G₁ G₂) = (sides s).out G₂ := by
  set C := sides s
  set K := C.recomb G₁ G₂
  have k₁ : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → a ∈ K.leaves ∧ K.owner a = G₁.owner a := kept₁ h₁ h₂ hf
  have k₂ : ∀ a ∈ G₂.leaves, C.cls G₂ a ≠ .ins → a ∈ K.leaves ∧ K.owner a = G₂.owner a := kept₂ h₁ h₂
  have cls {G : Comp} {a : ℕ} (e : K.owner a = G.owner a) : C.cls K a = C.cls G a := by simp only [Cut.cls, e]
  have e₁ : ∀ e ∈ G₁.E, C.InEdge G₁ e → C.cls G₁ e.1 ≠ .out ∧ C.cls G₁ e.2 ≠ .out := ends keeps
  constructor
  · have hl : ∀ a, C.InLeaf K a ↔ C.InLeaf G₁ a := fun a => by
      refine ⟨fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ⟨(k₁ a ha hc).1, by rwa [cls (k₁ a ha hc).2]⟩⟩
      rcases C.mem_recomb_leaves.1 ha with ⟨ha, h⟩ | ⟨ha, h⟩
      · exact ⟨ha, by simp [h]⟩
      · rw [cls (k₂ a ha h).2] at hc
        cases e : C.cls G₂ a with
        | ins => exact (h e).elim
        | out => exact (hc e).elim
        | face =>
          have := C.owner_recomb_face hf.symm h₂ h₁ ha e
          exact ⟨this.2.1, by simp [this.2.2]⟩
    refine Cut.Part.ext' (Set.ext hl) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases h : C.InLeaf G₁ a
      · simp [Cut.ins, h, (hl a).2 h, (k₁ a h.1 h.2).2]
      · simp [Cut.ins, h, mt (hl a).1 h]
    · constructor
      · rintro ⟨he, hi⟩
        rcases C.mem_recomb_E.1 he with h | ⟨he, h⟩
        · exact h
        · have hl := hG₂.edges e he
          rw [Cut.InEdge, cls (k₂ _ hl.1 (not_or.1 h).1).2, cls (k₂ _ hl.2 (not_or.1 h).2).2] at hi
          exact (h hi).elim
      · rintro ⟨he, hi⟩
        have hl := hG₁.edges e he
        refine ⟨C.mem_recomb_E.2 (.inl ⟨he, hi⟩), ?_⟩
        rwa [Cut.InEdge, cls (k₁ _ hl.1 (e₁ e he hi).1).2, cls (k₁ _ hl.2 (e₁ e he hi).2).2]
  · have hl : ∀ a, C.OutLeaf K a ↔ C.OutLeaf G₂ a := fun a => by
      refine ⟨fun ⟨ha, hc⟩ => ?_, fun ⟨ha, hc⟩ => ⟨(k₂ a ha hc).1, by rwa [cls (k₂ a ha hc).2]⟩⟩
      rcases C.mem_recomb_leaves.1 ha with ⟨ha, h⟩ | h
      · exact (hc (C.cls_recomb_ins ha h)).elim
      · exact h
    refine Cut.Part.ext' (Set.ext hl) (funext fun a => ?_) (Set.ext fun e => ?_)
    · by_cases h : C.OutLeaf G₂ a
      · simp [Cut.out, h, (hl a).2 h, (k₂ a h.1 h.2).2]
      · simp [Cut.out, h, mt (hl a).1 h]
    · constructor
      · rintro ⟨he, hi⟩
        rcases C.mem_recomb_E.1 he with ⟨he, h⟩ | h
        · have hl := hG₁.edges e he
          exact (hi (h.imp (C.cls_recomb_ins hl.1) (C.cls_recomb_ins hl.2))).elim
        · exact h
      · rintro ⟨he, hi⟩
        have hl := hG₂.edges e he
        refine ⟨C.mem_recomb_E.2 (.inr ⟨he, hi⟩), ?_⟩
        rwa [Cut.InEdge, cls (k₂ _ hl.1 (not_or.1 hi).1).2, cls (k₂ _ hl.2 (not_or.1 hi).2).2]

theorem recomb_supplied {X : ℕ → Prop} {K : Edge → Prop} (d₁ : Supplied R s X K G₁) (d₂ : Supplied R s X K G₂) :
    Supplied R s X K ((sides s).recomb G₁ G₂) := by
  set C := sides s
  set K' := C.recomb G₁ G₂
  have k₁ : ∀ a ∈ G₁.leaves, C.cls G₁ a ≠ .out → a ∈ K'.leaves ∧ K'.owner a = G₁.owner a := kept₁ h₁ h₂ hf
  have k₂ : ∀ a ∈ G₂.leaves, C.cls G₂ a ≠ .ins → a ∈ K'.leaves ∧ K'.owner a = G₂.owner a := kept₂ h₁ h₂
  have e₁ : ∀ e ∈ G₁.E, C.InEdge G₁ e → C.cls G₁ e.1 ≠ .out ∧ C.cls G₁ e.2 ≠ .out := ends keeps
  have c {G : Comp} {a : ℕ} (e : K'.owner a = G.owner a) : C.cls K' a = C.cls G a := by simp only [Cut.cls, e]
  have l {G : Comp} {x a : ℕ} (e : K'.owner a = G.owner a) (hd : R.den G x a) : R.den K' x a := by
    simpa only [Pres.den, e] using hd
  refine ⟨(recomb_completes_iff hG₁ hG₂ keeps h₁ h₂ hf).2 ⟨fun x hx hu => ?_, fun e he => ?_⟩, fun x hx hu => ?_,
    fun e he => ?_⟩
  · by_cases h : X x
    · exact .inl (by simpa only [h] using d₁.2.1 x hx hu)
    · exact .inr (by simpa only [h] using d₂.2.1 x hx hu)
  · by_cases h : K e
    · exact .inl (by simpa only [h] using d₁.2.2 e he)
    · exact .inr (by simpa only [h] using d₂.2.2 e he)
  · by_cases h : X x
    · obtain ⟨a, ha, hc, hd⟩ := d₁.2.1 x hx hu
      have hc : C.cls G₁ a = .ins := hc.2 h
      have := k₁ a ha (by simp [hc])
      exact ⟨a, this.1, iff_of_true ((c this.2).trans hc) h, l this.2 hd⟩
    · obtain ⟨a, ha, hc, hd⟩ := d₂.2.1 x hx hu
      have hc : C.cls G₂ a ≠ .ins := mt hc.1 h
      have := k₂ a ha hc
      exact ⟨a, this.1, iff_of_false (by rwa [c this.2]) h, l this.2 hd⟩
  · by_cases h : K e
    · obtain ⟨f, hf, hi, a, b⟩ := d₁.2.2 e he
      have hi : C.InEdge G₁ f := hi.2 h
      have o₁ := k₁ _ (hG₁.edges f hf).1 (e₁ f hf hi).1
      have o₂ := k₁ _ (hG₁.edges f hf).2 (e₁ f hf hi).2
      exact ⟨f, C.mem_recomb_E.2 (.inl ⟨hf, hi⟩), iff_of_true (by rwa [Cut.InEdge, c o₁.2, c o₂.2]) h,
        l o₁.2 a, l o₂.2 b⟩
    · obtain ⟨f, hf, hi, a, b⟩ := d₂.2.2 e he
      have hi : ¬ C.InEdge G₂ f := mt hi.1 h
      have o₁ := k₂ _ (hG₂.edges f hf).1 (not_or.1 hi).1
      have o₂ := k₂ _ (hG₂.edges f hf).2 (not_or.1 hi).2
      exact ⟨f, C.mem_recomb_E.2 (.inr ⟨hf, hi⟩), iff_of_false (by rwa [Cut.InEdge, c o₁.2, c o₂.2]) h, l o₁.2 a,
        l o₂.2 b⟩

theorem recomb_completes (hs : ∀ o ∈ R.holders, ∀ x ∈ R.ups o, s x = s o) :
    R.Completes ((sides s).recomb G₁ G₂) := by
  have side {G : Comp} (hG : R.Completes G) {x a : ℕ} (ha : a ∈ G.leaves) (hd : R.den G x a) :
      (sides s).cls G a = s x := by
    obtain ⟨o, ho, hx⟩ := hd
    exact ((sides s).cls_some ho).trans (hs o (R.mem_holders.2 (hG.own a ha o ho).1) x hx).symm
  refine (recomb_completes_iff hG₁ hG₂ keeps h₁ h₂ hf).2 ⟨fun x hx hu => ?_, fun e he => ?_⟩
  · by_cases h : s x = .ins
    · obtain ⟨a, ha, hd⟩ := hG₁.pres x hx hu
      exact .inl ⟨a, ha, by simp [side hG₁ ha hd, h], hd⟩
    · obtain ⟨a, ha, hd⟩ := hG₂.pres x hx hu
      exact .inr ⟨a, ha, by simp [side hG₂ ha hd, h], hd⟩
  · by_cases h : s e.1 = .ins ∨ s e.2 = .ins
    · obtain ⟨f, hf, d₁, d₂⟩ := hG₁.kn e he
      have hl := hG₁.edges f hf
      exact .inl ⟨f, hf, by simpa only [Cut.InEdge, side hG₁ hl.1 d₁, side hG₁ hl.2 d₂, iff_true] using h, d₁, d₂⟩
    · obtain ⟨f, hf, d₁, d₂⟩ := hG₂.kn e he
      have hl := hG₂.edges f hf
      exact .inr ⟨f, hf, by simpa only [Cut.InEdge, side hG₂ hl.1 d₁, side hG₂ hl.2 d₂, iff_false] using h, d₁, d₂⟩
end

end Cascade.Form.OpenGlue.OneSidedSeal
