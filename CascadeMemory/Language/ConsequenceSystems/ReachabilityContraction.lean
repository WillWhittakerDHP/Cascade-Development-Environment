import CascadeMemory.Language.ConsequenceSystems.ClosedSets

/-!
# Reachability relative to granted arcs

Undirected reachability is identification (`ident_cl_eq_reachR_symm`).  Directed reachability, with any set of arcs
granted beforehand and with or without paths of length zero, contains no three facts of which each follows from the
other two and none from another one alone (`Reach.not_isLine_contraction`, `ReachR.not_isLine_contraction`), so
identification on three distinct handles has no elementwise translation into it (`no_map_ident_contraction`).  Two of
the three facts can follow, with four granted arcs (`two_of_three_after_contraction`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation

variable {V W : Type*}

theorem ident_cl_eq_reachR_symm (S : Set (V × V)) : Ident.cl S = ReachR.cl (S ∪ Prod.swap '' S) := by
  have h : pairRel (S ∪ Prod.swap '' S) = SymmGen (pairRel S) := by
    ext x y
    simp [pairRel, SymmGen]
  ext ⟨x, y⟩
  change EqvGen (pairRel S) x y ↔ ReflTransGen (pairRel (S ∪ Prod.swap '' S)) x y
  rw [h, EqvGen.reflTransGen_symmGen]

theorem ReachR.not_mem_cl_pair_of_mem {e f g : V × V} (hef : e ≠ f) (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2)
    (h : e ∈ cl {f, g}) : f ∉ cl {e, g} := by
  intro h'
  have hg : e ∉ cl {g} := by
    intro heg
    obtain rfl := (mem_cl_singleton he).1 heg
    rw [pair_eq_singleton] at h'
    exact hef ((mem_cl_singleton hf).1 h').symm
  exact no_triangle e f g ⟨h, fun h => hef ((mem_cl_singleton he).1 h), hg, h'⟩

/-- Three facts, each a consequence of the other two and none of another one alone: a restriction of `cl` to the
uniform matroid of rank two on three points. -/
def IsLine {E : Type*} (cl : Set E → Set E) (e f g : E) : Prop :=
  (e ∈ cl {f, g} ∧ f ∈ cl {e, g} ∧ g ∈ cl {e, f}) ∧
    (e ∉ cl {f} ∧ e ∉ cl {g}) ∧ (f ∉ cl {e} ∧ f ∉ cl {g}) ∧ g ∉ cl {e} ∧ g ∉ cl {f}

theorem isLine_map {E E' : Type*} {cl : Set E → Set E} {cl' : Set E' → Set E'} (φ : E → E')
    (hφ : ∀ (S : Set E) (e : E), e ∈ cl S ↔ φ e ∈ cl' (φ '' S)) {e f g : E} (h : IsLine cl e f g) :
    IsLine cl' (φ e) (φ f) (φ g) := by
  simpa only [IsLine, hφ, image_pair, image_singleton] using h

theorem Ident.isLine {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsLine (cl (V := V)) (a, c) (a, b) (b, c) := by
  refine ⟨⟨(triangle hab hbc hac).1, (triangle hab hbc hac).2.2.2, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact .trans _ _ _ (.symm _ _ (.rel _ _ (by simp [pairRel]) : EqvGen _ a b)) (.rel _ _ (by simp [pairRel]))
  all_goals exact not_mem_cl_single ‹_› (by simp_all [eq_comm])

theorem Reach.mem_cl_insert {S : Set (W × W)} {f : W × W} {x y : W} :
    (x, y) ∈ cl (insert f S) ↔ (x, y) ∈ cl S ∨ (x, f.1) ∈ ReachR.cl S ∧ (f.2, y) ∈ ReachR.cl S := by
  constructor
  · intro h
    change TransGen (pairRel (insert f S)) x y at h
    induction h with
    | single h' =>
      rcases h' with rfl | h'
      · exact Or.inr ⟨.refl, .refl⟩
      · exact Or.inl (.single h')
    | tail _ h' ih =>
      rcases h' with rfl | h' <;> rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inr ⟨TransGen.to_reflTransGen ih, .refl⟩
      · exact Or.inr ⟨h1, .refl⟩
      · exact Or.inl (.tail ih h')
      · exact Or.inr ⟨h1, .tail h2 h'⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact isConsequence.mono (subset_insert _ _) h
    · have hs := subset_insert f S
      exact (TransGen.tail' (ReachR.isConsequence.mono hs h1) (mem_insert f S)).trans_left
        (ReachR.isConsequence.mono hs h2)

theorem ReachR.mem_cl_insert {S : Set (W × W)} {f : W × W} {x y : W} :
    (x, y) ∈ cl (insert f S) ↔ (x, y) ∈ cl S ∨ (x, f.1) ∈ cl S ∧ (f.2, y) ∈ cl S := by
  by_cases h : x = y
  · subst h; simp [loop_mem]
  · rw [mem_iff h, mem_iff h, Reach.mem_cl_insert]

theorem Reach.order_of_mem_pair {C : Set (W × W)} {e f g : W × W} (h : e ∈ Reach.cl ({f, g} ∪ C))
    (hf : e ∉ Reach.cl ({f} ∪ C)) (hg : e ∉ Reach.cl ({g} ∪ C)) :
    ((e.1, f.1) ∈ ReachR.cl C ∧ (f.2, g.1) ∈ ReachR.cl C ∧ (g.2, e.2) ∈ ReachR.cl C) ∨
      ((e.1, g.1) ∈ ReachR.cl C ∧ (g.2, f.1) ∈ ReachR.cl C ∧ (f.2, e.2) ∈ ReachR.cl C) := by
  obtain ⟨x, y⟩ := e
  simp only [insert_union, singleton_union, Reach.mem_cl_insert, ReachR.mem_cl_insert] at h hf hg
  tauto

private theorem order_conflict {P : Type*} [Preorder P] {a₁ a₂ a₃ b₁ b₂ b₃ : P}
    (h1 : a₁ ≤ a₂ ∧ b₃ ≤ b₁ ∨ a₁ ≤ a₃ ∧ b₂ ≤ b₁) (h2 : a₂ ≤ a₁ ∧ b₃ ≤ b₂ ∨ a₂ ≤ a₃ ∧ b₁ ≤ b₂)
    (h3 : a₃ ≤ a₁ ∧ b₂ ≤ b₃ ∨ a₃ ≤ a₂ ∧ b₁ ≤ b₃) (n12 : ¬ (a₁ ≤ a₂ ∧ b₂ ≤ b₁)) (n13 : ¬ (a₁ ≤ a₃ ∧ b₃ ≤ b₁))
    (n21 : ¬ (a₂ ≤ a₁ ∧ b₁ ≤ b₂)) : False := by
  rcases h1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases h2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
    rcases h3 with ⟨p3, q3⟩ | ⟨p3, q3⟩ <;>
    first
    | (apply n12; constructor <;> order) | (apply n13; constructor <;> order) | (apply n21; constructor <;> order)

theorem Reach.not_isLine_contraction (C : Set (W × W)) (e f g : W × W) :
    ¬ IsLine (fun S => cl (S ∪ C)) e f g := by
  rintro ⟨⟨h1, h2, h3⟩, ⟨h12, h13⟩, ⟨h21, h23⟩, h31, h32⟩
  have o1 := order_of_mem_pair h1 h12 h13
  have o2 := order_of_mem_pair h2 h21 h23
  have o3 := order_of_mem_pair h3 h31 h32
  have single : ∀ {x y : W × W}, x ∉ cl ({y} ∪ C) →
      ¬ ((x.1, y.1) ∈ ReachR.cl C ∧ (y.2, x.2) ∈ ReachR.cl C) := fun h p =>
    h (by rw [singleton_union]; exact mem_cl_insert.2 (Or.inr p))
  let _ : Preorder W :=
    { le := fun x y => (x, y) ∈ ReachR.cl C, le_refl := fun _ => .refl, le_trans := fun _ _ _ h h' => h.trans h' }
  exact order_conflict (a₁ := e.1) (a₂ := f.1) (a₃ := g.1) (b₁ := e.2) (b₂ := f.2) (b₃ := g.2)
    (o1.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)
    (o2.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩) (o3.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)
    (single h12) (single h13) (single h21)

theorem ReachR.not_isLine_contraction (C : Set (W × W)) (e f g : W × W) :
    ¬ IsLine (fun S => cl (S ∪ C)) e f g := by
  rintro ⟨⟨h1, h2, h3⟩, ⟨h12, h13⟩, ⟨h21, h23⟩, h31, h32⟩
  have low : ∀ {x : W × W} {S T}, x ∉ cl S → x ∈ cl T → x ∈ Reach.cl T := fun {x S T} hS hT =>
    (mem_iff (x := x.1) (y := x.2) fun h =>
      hS (by obtain ⟨u, v⟩ := x; obtain rfl : u = v := h; exact loop_mem _ _)).1 hT
  have up : ∀ {x : W × W} {S}, x ∉ cl S → x ∉ Reach.cl S := fun h h' => h (TransGen.to_reflTransGen h')
  exact Reach.not_isLine_contraction C e f g
    ⟨⟨low h12 h1, low h21 h2, low h31 h3⟩, ⟨up h12, up h13⟩, ⟨up h21, up h23⟩, up h31, up h32⟩

theorem no_map_ident_contraction {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (C : Set (W × W))
    (φ : V × V → W × W) :
    (¬ ∀ (S : Set (V × V)) (e : V × V), e ∈ Ident.cl S ↔ φ e ∈ Reach.cl (φ '' S ∪ C)) ∧
      ¬ ∀ (S : Set (V × V)) (e : V × V), e ∈ Ident.cl S ↔ φ e ∈ ReachR.cl (φ '' S ∪ C) :=
  ⟨fun h => Reach.not_isLine_contraction C _ _ _
      (isLine_map (cl' := fun S => Reach.cl (S ∪ C)) φ h (Ident.isLine hab hbc hac)),
    fun h => ReachR.not_isLine_contraction C _ _ _
      (isLine_map (cl' := fun S => ReachR.cl (S ∪ C)) φ h (Ident.isLine hab hbc hac))⟩

theorem contr_triangle_not_isLine :
    (1, 2) ∉ contr {(0, 2), (0, 1)} ∧ (0, 1) ∈ contr {(0, 2)} := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨w, hw⟩, -⟩ := Reach.endpoints (S := ({(0, 2), (0, 1)} ∪ {(2, 1)} : Set (Fin 3 × Fin 3))) h
    simp at hw
  · exact (TransGen.single (show pairRel _ (0 : Fin 3) 2 by simp [pairRel])).tail
      (show pairRel _ (2 : Fin 3) 1 by simp [pairRel])

theorem two_of_three_after_contraction :
    ∃ (C : Set (Fin 5 × Fin 5)) (e f g : Fin 5 × Fin 5),
      e ∈ Reach.cl ({f, g} ∪ C) ∧ f ∈ Reach.cl ({e, g} ∪ C) ∧
        ∀ x ∈ ({e, f, g} : Set (Fin 5 × Fin 5)), ∀ y ∈ ({e, f, g} : Set (Fin 5 × Fin 5)), x ≠ y →
          x ∉ ReachR.cl ({y} ∪ C) := by
  let C : Set (Fin 5 × Fin 5) := {(1, 3), (2, 3), (4, 1), (4, 2)}
  have sep : ∀ {S : Set (Fin 5 × Fin 5)} (A : Fin 5 → Bool) {x y : Fin 5}, (∀ p ∈ S, A p.1 → A p.2) →
      A x = true → A y = false → (x, y) ∉ ReachR.cl S := by
    intro S A x y hS hx hy h
    change ReflTransGen (pairRel S) x y at h
    have : A y = true := by
      clear hy
      induction h with
      | refl => exact hx
      | tail _ h' ih => exact hS _ h' ih
    simp [this] at hy
  have path : ∀ {S : Set (Fin 5 × Fin 5)} (u : Fin 5) {v : Fin 5}, (0, u) ∈ S → (u, 3) ∈ S → (3, 4) ∈ S → (4, v) ∈ S →
      (0, v) ∈ Reach.cl S := fun _ _ h1 h2 h3 h4 => .tail (.tail (.tail (.single h1) h2) h3) h4
  refine ⟨C, (0, 1), (0, 2), (3, 4), ?_, ?_, ?_⟩
  · exact path 2 (by simp) (by simp [C]) (by simp) (by simp [C])
  · exact path 1 (by simp) (by simp [C]) (by simp) (by simp [C])
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact sep ![true, false, true, true, false] (by simp [C]) rfl rfl
    · exact sep ![true, false, false, false, false] (by simp [C]) rfl rfl
    · exact sep ![true, true, false, true, false] (by simp [C]) rfl rfl
    · exact (hne rfl).elim
    · exact sep ![true, false, false, false, false] (by simp [C]) rfl rfl
    · exact sep ![false, false, false, true, false] (by simp [C]) rfl rfl
    · exact sep ![false, false, false, true, false] (by simp [C]) rfl rfl
    · exact (hne rfl).elim

end Cascade.Language.ConsequenceSystems
