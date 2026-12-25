import CascadeMemory.Agreement.ProfileTests.FiniteMatching
import CascadeMemory.Form.LeafClaim.FlagExactness

/-!
# Crossed classifications: the flags hold where leaves are missing

Take two finite classifications by distinct feature codes, each exclusive on the leaves of an open holder `x`, and
prescribe which cross pairs occur on a leaf of `x` (`crossed`).  One valuation, read off the prescription alone, makes
the compiled test hold on every completion with a leaf of `x` (`crossed_test_holds`), while the formula itself has a
leaf valuation on `G` exactly when `x` has at least as many leaves as there are prescribed pairs (`crossed_holds_iff`).
The formula has no same-site atom (`sames_crossed`), so it is `Guarded`.  So for every `k` some
such formula has a test that holds on every completion with a leaf of `x`, and needs `k` leaves of `x` itself
(`exists_flags_hold_needing`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres CodedFragment PortionFormulas Agreement.ProfileTests

namespace SF

/-- The conjunction of a list of formulas. -/
def all (φs : List SF) : SF := φs.foldr .and .tt

theorem holds_all {P : Pres} {G : Comp} {w : LVal} (φs : List SF) :
    (all φs).holds P G w ↔ ∀ φ ∈ φs, φ.holds P G w := by
  induction φs with
  | nil => simp [all, holds]
  | cons φ φs ih => rw [List.forall_mem_cons, ← ih]; rfl

theorem sames_all {φs : List SF} (h : ∀ φ ∈ φs, φ.sames = []) : (all φs).sames = [] := by
  induction φs with
  | nil => rfl
  | cons φ φs ih =>
    exact List.append_eq_nil_iff.2 ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

theorem cos_all (φs : List SF) (t) : t ∈ (all φs).cos ↔ ∃ φ ∈ φs, t ∈ φ.cos := by
  induction φs with
  | nil => simp [all, cos]
  | cons φ φs ih => simp only [List.mem_cons, exists_eq_or_imp, ← ih]; exact List.mem_append

end SF

theorem cF0_all {P : Pres} {Φ : SF} {G : Comp} {v : Val} (φs : List SF) :
    (cF0 P Φ (SF.all φs)).holds P G v ↔ ∀ φ ∈ φs, (cF0 P Φ φ).holds P G v := by
  induction φs with
  | nil => simp [SF.all, cF0, Lf.holds]
  | cons φ φs ih => rw [List.forall_mem_cons, ← ih]; rfl

variable {m n : ℕ}

/-- No leaf of `x` carries two of the codes `a`, and none two of the codes `b`; `a i` and `b j` meet on a leaf of `x`
exactly when `R i j`. -/
def crossed (a : Fin m → ℕ) (b : Fin n → ℕ) (R : Fin m → Fin n → Bool) (x : ℕ) : SF :=
  .and (.all ((List.finRange m ×ˢ List.finRange n).map fun p =>
      if R p.1 p.2 then .co (a p.1) (b p.2) x else .not (.co (a p.1) (b p.2) x)))
    (.and (.all (((List.finRange m ×ˢ List.finRange m).filter fun p => p.1 ≠ p.2).map fun p =>
        .not (.co (a p.1) (a p.2) x)))
      (.all (((List.finRange n ×ˢ List.finRange n).filter fun p => p.1 ≠ p.2).map fun p =>
        .not (.co (b p.1) (b p.2) x))))

variable {P : Pres} {G : Comp} {a : Fin m → ℕ} {b : Fin n → ℕ} {R : Fin m → Fin n → Bool} {x : ℕ}

theorem sames_crossed : (crossed a b R x).sames = [] := by
  refine List.append_eq_nil_iff.2 ⟨SF.sames_all ?_, List.append_eq_nil_iff.2 ⟨SF.sames_all ?_, SF.sames_all ?_⟩⟩ <;>
    simp only [List.mem_map] <;> rintro _ ⟨p, -, rfl⟩
  · split_ifs <;> rfl
  all_goals rfl

/-- The leaves of `x` in `G`. -/
abbrev LeavesOf (P : Pres) (G : Comp) (x : ℕ) := {l // l ∈ G.leaves ∧ P.den G x l}

theorem crossed_holds_iff (hab : Function.Injective (Sum.elim a b)) :
    (∃ w, (crossed a b R x).holds P G w) ↔ Nonempty (Pairs (fun i j => R i j = true) ↪ LeavesOf P G x) := by
  rw [← realizesPairs_iff]
  have read (w : LVal) : (crossed a b R x).holds P G w ↔ (∀ i j, R i j = true ↔ CoSup P G w (a i) (b j) x) ∧
      (∀ i j, i ≠ j → ¬ CoSup P G w (a i) (a j) x) ∧ ∀ i j, i ≠ j → ¬ CoSup P G w (b i) (b j) x := by
    simp only [crossed, SF.holds, SF.holds_all, List.forall_mem_map, List.mem_filter, List.mem_product,
      List.mem_finRange, Prod.forall, true_and, true_implies, decide_eq_true_eq]
    refine and_congr_left fun _ => forall₂_congr fun i j => ?_
    cases R i j <;> simp [SF.holds]
  simp only [read]
  constructor
  · rintro ⟨w, h, ha, hb⟩
    refine ⟨fun l i => w (a i) l = true, fun l j => w (b j) l = true, fun l i i' h₁ h₂ => ?_, fun l j j' h₁ h₂ => ?_,
      fun i j => (h i j).trans ?_⟩
    · by_contra hne; exact ha i i' hne ⟨l, l.2.1, l.2.2, h₁, h₂⟩
    · by_contra hne; exact hb j j' hne ⟨l, l.2.1, l.2.2, h₁, h₂⟩
    · exact ⟨fun ⟨l, hl, hd, h⟩ => ⟨⟨l, hl, hd⟩, h⟩, fun ⟨l, h⟩ => ⟨l, l.2.1, l.2.2, h⟩⟩
  · classical
    rintro ⟨left, right, ha, hb, h⟩
    let w : LVal := fun c l => decide (∃ hl : l ∈ G.leaves ∧ P.den G x l,
      (∃ i, a i = c ∧ left ⟨l, hl⟩ i) ∨ ∃ j, b j = c ∧ right ⟨l, hl⟩ j)
    have wa (i) (l : LeavesOf P G x) : w (a i) l = true ↔ left l i := by
      simp only [w, decide_eq_true_eq]
      refine ⟨?_, fun h => ⟨l.2, .inl ⟨i, rfl, h⟩⟩⟩
      rintro ⟨_, ⟨i', e, h⟩ | ⟨j, e, h⟩⟩
      · cases hab (a₁ := .inl i') (a₂ := .inl i) e; exact h
      · cases hab (a₁ := .inr j) (a₂ := .inl i) e
    have wb (j) (l : LeavesOf P G x) : w (b j) l = true ↔ right l j := by
      simp only [w, decide_eq_true_eq]
      refine ⟨?_, fun h => ⟨l.2, .inr ⟨j, rfl, h⟩⟩⟩
      rintro ⟨_, ⟨i, e, h⟩ | ⟨j', e, h⟩⟩
      · cases hab (a₁ := .inl i) (a₂ := .inr j) e
      · cases hab (a₁ := .inr j') (a₂ := .inr j) e; exact h
    refine ⟨w, fun i j => (h i j).trans ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨l, h₁, h₂⟩; exact ⟨l, l.2.1, l.2.2, (wa i l).2 h₁, (wb j l).2 h₂⟩
    · rintro ⟨l, hl, hd, h₁, h₂⟩; exact ⟨⟨l, hl, hd⟩, (wa i _).1 h₁, (wb j ⟨l, hl, hd⟩).1 h₂⟩
    · rintro i j hne ⟨l, hl, hd, h₁, h₂⟩; exact hne (ha ⟨l, hl, hd⟩ i j ((wa i _).1 h₁) ((wa j _).1 h₂))
    · rintro i j hne ⟨l, hl, hd, h₁, h₂⟩; exact hne (hb ⟨l, hl, hd⟩ i j ((wb i _).1 h₁) ((wb j _).1 h₂))

theorem crossed_test_holds (hx : x ∈ P.openI) (hh : P.isHolder x = true) (hab : Function.Injective (Sum.elim a b)) :
    ∃ v, ∀ G, P.Exists G x → (test P (crossed a b R x) (crossed a b R x)).holds P G v := by
  classical
  set Φ := crossed a b R x with hΦ
  have cosΦ : ∀ t, t ∈ Φ.cos ↔ (∃ i j, t = (a i, b j, x)) ∨
      (∃ i j, i ≠ j ∧ t = (a i, a j, x)) ∨ ∃ i j, i ≠ j ∧ t = (b i, b j, x) := by
    intro t
    rw [hΦ, crossed]
    simp only [SF.cos, List.mem_append, SF.cos_all, List.mem_map, List.mem_filter, List.mem_product,
      List.mem_finRange, Prod.exists, true_and, decide_eq_true_eq]
    refine or_congr ?_ (or_congr ?_ ?_)
    · constructor
      · rintro ⟨_, ⟨i, j, rfl⟩, h⟩; refine ⟨i, j, ?_⟩; split_ifs at h <;> simpa [SF.cos] using h
      · rintro ⟨i, j, rfl⟩; refine ⟨_, ⟨i, j, rfl⟩, ?_⟩; split_ifs <;> simp [SF.cos]
    · constructor
      · rintro ⟨_, ⟨i, j, hne, rfl⟩, h⟩; exact ⟨i, j, hne, by simpa [SF.cos] using h⟩
      · rintro ⟨i, j, hne, rfl⟩; exact ⟨_, ⟨i, j, hne, rfl⟩, by simp [SF.cos]⟩
    · constructor
      · rintro ⟨_, ⟨i, j, hne, rfl⟩, h⟩; exact ⟨i, j, hne, by simpa [SF.cos] using h⟩
      · rintro ⟨i, j, hne, rfl⟩; exact ⟨_, ⟨i, j, hne, rfl⟩, by simp [SF.cos]⟩
  have ia : ∀ i i', a i = a i' → i = i' := fun i i' e => by simpa using @hab (.inl i) (.inl i') e
  have ib : ∀ i i', b i = b i' → i = i' := fun i i' e => by simpa using @hab (.inr i) (.inr i') e
  have iab : ∀ i j, a i ≠ b j := fun i j e => by simpa using @hab (.inl i) (.inr j) e
  have sm : Φ.sames = [] := sames_crossed
  let on : ℕ → Prop := fun c => c < B Φ ∨ ∃ i j, R i j = true ∧ codeC Φ (a i, b j, x) = c
  let v : Val := { val0 with attr := fun c h => decide (h = x ∧ on c) }
  have hv : ∀ c h, v.attr c h = true ↔ h = x ∧ on c := fun _ _ => decide_eq_true_iff
  have onC : ∀ t ∈ Φ.cos, on (codeC Φ t) ↔ ∃ i j, R i j = true ∧ t = (a i, b j, x) := by
    intro t ht
    constructor
    · rintro (h | ⟨i, j, hr, e⟩)
      · simp only [codeC] at h; omega
      · exact ⟨i, j, hr, (codeC_inj ((cosΦ _).2 (.inl ⟨i, j, rfl⟩)) e).symm⟩
    · rintro ⟨i, j, hr, rfl⟩; exact .inr ⟨i, j, hr, rfl⟩
  have xp : P.isPoint x = false := not_point hx
  refine ⟨v, fun G hG => ⟨?_, axioms0_iff.2 fun h hh' ho => ⟨?_, ?_, ?_, ?_, ?_⟩, coupleC_iff.2 ?_⟩⟩
  · have co : ∀ p q, p ≠ q → (p, q, x) ∈ Φ.cos → ((cF0 P Φ (.co p q x)).holds P G v ↔
        ∃ i j, R i j = true ∧ (p, q, x) = (a i, b j, x)) := by
      intro p q hpq ht
      rw [← onC _ ht]
      simp only [cF0, hpq, if_false, Lf.holds, coLf, Lf.holds_disj, List.mem_map, List.mem_filter]
      constructor
      · rintro (⟨_, ⟨y, ⟨-, hy⟩, rfl⟩, -, h, -⟩ | ⟨_, ⟨y, hy, rfl⟩, h⟩)
        · have := ((hv _ _).1 h).1; subst this; rw [xp] at hy; cases hy
        · exact ((hv _ _).1 h).2
      · intro h; exact .inr ⟨_, ⟨x, mem_opensBelow.2 ⟨hh, P.self_mem_ups x, hx⟩, rfl⟩, (hv _ _).2 ⟨rfl, h⟩⟩
    refine ⟨(cF0_all _).2 ?_, (cF0_all _).2 ?_, (cF0_all _).2 ?_⟩ <;>
      simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange, Prod.exists, true_and,
        decide_eq_true_eq]
    · rintro _ ⟨i, j, rfl⟩
      have := co _ _ (iab i j) ((cosΦ _).2 (.inl ⟨i, j, rfl⟩))
      split_ifs with hr
      · exact this.2 ⟨i, j, hr, rfl⟩
      · intro h; obtain ⟨i', j', hr', e⟩ := this.1 h
        simp only [Prod.mk.injEq, and_true] at e
        rw [ia _ _ e.1, ib _ _ e.2] at hr; exact hr hr'
    · rintro _ ⟨i, j, hne, rfl⟩ h
      obtain ⟨i', j', -, e⟩ := (co _ _ (fun e => hne (ia _ _ e)) ((cosΦ _).2 (.inr (.inl ⟨i, j, hne, rfl⟩)))).1 h
      simp only [Prod.mk.injEq, and_true] at e; exact iab _ _ e.2
    · rintro _ ⟨i, j, hne, rfl⟩ h
      obtain ⟨i', j', -, e⟩ := (co _ _ (fun e => hne (ib _ _ e)) ((cosΦ _).2 (.inr (.inr ⟨i, j, hne, rfl⟩)))).1 h
      simp only [Prod.mk.injEq, and_true] at e; exact iab _ _ e.1.symm
  · intro t ht; rw [sm] at ht; simp at ht
  · intro t ht h
    have f := SF.feats_of_co Φ t ht.1
    have := (hv _ _).1 h
    exact ⟨(hv _ _).2 ⟨this.1, .inl (lt_B f.1)⟩, (hv _ _).2 ⟨this.1, .inl (lt_B f.2)⟩⟩
  · intro t ht; rw [sm] at ht; simp at ht
  · intro t ht; rw [sm] at ht; simp at ht
  · intro k hk j hj e h
    have h := (hv _ _).1 h
    obtain ⟨p, q, hr, rfl⟩ := (onC _ hk.1).1 h.2
    refine (hv _ _).2 ⟨h.1, (onC _ hj.1).2 ⟨p, q, hr, ?_⟩⟩
    have hj2 := hj.2.1
    simp only [impC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    rcases (cosΦ _).1 hj.1 with ⟨i, l, rfl⟩ | ⟨i, l, hne, rfl⟩ | ⟨i, l, hne, rfl⟩ <;> simp only at e hj2
    · obtain ⟨e1 | e1, e2 | e2⟩ := e
      · exact absurd e2.symm (iab _ _)
      · rw [e1, e2]
      · exact absurd e1 (iab _ _)
      · exact absurd e1 (iab _ _)
    · obtain ⟨e1 | e1, e2 | e2⟩ := e
      · exact absurd (e1.trans e2.symm) hj2
      · exact absurd e2 (iab _ _)
      · exact absurd e1 (iab _ _)
      · exact absurd e1 (iab _ _)
    · obtain ⟨e1 | e1, e2 | e2⟩ := e
      · exact absurd e1.symm (iab _ _)
      · exact absurd e1.symm (iab _ _)
      · exact absurd e2.symm (iab _ _)
      · exact absurd (e1.trans e2.symm) hj2
  · intro h _ c _ hc
    rw [((hv _ _).1 hc).1]; exact hG

theorem exists_flags_hold_needing (hx : x ∈ P.openI) (hh : P.isHolder x = true) (k : ℕ) :
    ∃ Φ : SF, Φ.sames = [] ∧ (∃ v, ∀ G, P.Exists G x → (test P Φ Φ).holds P G v) ∧
      ∀ G, (∃ w, Φ.holds P G w) ↔ Nonempty (Fin k ↪ LeavesOf P G x) := by
  have hab : Function.Injective (Sum.elim (fun i : Fin k => (i : ℕ)) fun _ : Fin 1 => k) := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (Fin.ext h)
    · exact absurd h i.2.ne
    · exact absurd h.symm j.2.ne
    · exact congrArg _ (Subsingleton.elim _ _)
  refine ⟨crossed _ _ (fun _ _ => true) x, sames_crossed, crossed_test_holds hx hh hab, fun G => ?_⟩
  rw [crossed_holds_iff hab]
  let e : Pairs (fun (_ : Fin k) (_ : Fin 1) => true = true) ≃ Fin k :=
    (Equiv.subtypeUnivEquiv fun _ => rfl).trans (Equiv.prodUnique _ _)
  exact ⟨fun ⟨f⟩ => ⟨e.symm.toEmbedding.trans f⟩, fun ⟨f⟩ => ⟨e.toEmbedding.trans f⟩⟩

end Cascade.Form.LeafClaim.FlagTranslation
