import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# The fewest states at which strategies and lists come apart

For a family of states consider three claims: some list of tests tells apart all that any list does; every question
some strategy settles is settled by some list; the same for yes-or-no questions. Each implies the next. Counted in
states, the smallest models with a fork have four (`four_le_card_of_fork`, `Four`), the smallest that satisfy the
second claim and not the first have three (`exists_greatest_of_card_le_two`, `fixed_of_adaptive_of_card_lt_four`,
`Three`), and the smallest that satisfy the third and not the second have five (`fixed_of_boolean_of_card_le_four`,
`Five`). In each case two tests with yes-or-no readings are enough.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y Z : Type}

namespace Model
variable (M : Model X E Y)

theorem length_run_preset (w : List E) (x : X) : (M.run (preset w) x).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simp [run_preset_cons, ih]

theorem exists_pairs_of_fork {D : Pairs X} (h : M.fork D) : ∃ e a b c d, D a b ∧ D c d ∧
    M.read e a = M.read e b ∧ M.read e c = M.read e d ∧ M.read e a ≠ M.read e c ∧
      ∀ y, M.fixed (M.branch D e y) := by
  obtain ⟨hn, e, he⟩ := h
  by_contra! hc
  have hs : ∀ a b c d, D a b → D c d → M.read e a = M.read e b → M.read e c = M.read e d →
      M.read e a = M.read e c := fun a b c d h₁ h₂ h₃ h₄ => by
    by_contra h₅
    exact (hc e a b c d h₁ h₂ h₃ h₄ h₅).elim fun y hy => hy (he y)
  by_cases hD : ∃ a b, D a b ∧ M.read e a = M.read e b
  · obtain ⟨a, b, hab, hr⟩ := hD
    obtain ⟨w, hw⟩ := he (M.read e a)
    refine hn ⟨e :: w, (M.preset_cons_iff _ _ _).2 ?_⟩
    rintro u v ⟨y, x, x', hd, h₁, h₂, h₃⟩
    exact hw u v ⟨x, x', hd, hs _ _ _ _ hd hab (h₁.trans h₂.symm) hr,
      h₂.trans (h₁.symm.trans (hs _ _ _ _ hd hab (h₁.trans h₂.symm) hr)), h₃⟩
  · exact hn ⟨[e], fun x x' hd hr => hD ⟨x, x', hd, (List.cons.inj hr).1⟩⟩

theorem effect_ne_of_fixed_branch {D : Pairs X} {e : E} {a b : X} (h : D a b) (hr : M.read e a = M.read e b)
    (hf : M.fixed (M.branch D e (M.read e a))) : M.effect e a ≠ M.effect e b := fun he => by
  obtain ⟨w, hw⟩ := hf
  exact hw _ _ ⟨a, b, h, rfl, hr.symm, rfl, rfl⟩ (by rw [he])

private theorem nodup_of_pairs {D : Pairs X} {e : E} {a b c d : X} (hab : D a b) (hcd : D c d)
    (h₁ : M.read e a = M.read e b) (h₂ : M.read e c = M.read e d) (h₃ : M.read e a ≠ M.read e c)
    (hf : ∀ y, M.fixed (M.branch D e y)) : [a, b, c, d].Nodup := by
  have h₄ := mt (congrArg (M.effect e)) (M.effect_ne_of_fixed_branch hab h₁ (hf _))
  have h₅ := mt (congrArg (M.effect e)) (M.effect_ne_of_fixed_branch hcd h₂ (hf _))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff, List.nodup_nil,
    and_true]
  refine ⟨⟨h₄, ?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> rintro rfl <;> simp_all

theorem four_le_card_of_fork [Fintype X] {D : Pairs X} (h : M.fork D) : 4 ≤ Fintype.card X := by
  obtain ⟨e, a, b, c, d, hab, hcd, h₁, h₂, h₃, hf⟩ := M.exists_pairs_of_fork h
  exact (M.nodup_of_pairs hab hcd h₁ h₂ h₃ hf).length_le_card

theorem fixed_of_adaptive_of_card_lt_four [Fintype X] (hX : Fintype.card X < 4) {D : Pairs X}
    (h : M.adaptive D) : M.fixed D := by
  by_contra hn
  obtain ⟨C, -, hC⟩ := M.last_choice h hn
  exact absurd (M.four_le_card_of_fork hC) (by omega)

theorem exists_greatest_of_card_le_two [Fintype X] (hX : Fintype.card X ≤ 2) :
    ∃ w : List E, ∀ w' x x', M.run (preset w) x = M.run (preset w) x' → M.run (preset w') x = M.run (preset w') x' := by
  by_cases h : ∃ w a b, M.run (preset w) a ≠ M.run (preset w) b
  · obtain ⟨w, a, b, hw⟩ := h
    refine ⟨w, fun w' x x' hx => ?_⟩
    by_contra hn
    have h₁ : a ≠ b := by rintro rfl; exact hw rfl
    have h₂ : x ≠ x' := by rintro rfl; exact hn rfl
    have h₃ : ∀ z, z = a ∨ z = b := fun z => by
      by_contra! hz
      have : [z, a, b].Nodup := by simp [hz, h₁]
      exact absurd this.length_le_card (by simp; omega)
    rcases h₃ x with rfl | rfl <;> rcases h₃ x' with rfl | rfl <;> simp_all
  · push Not at h
    exact ⟨[], fun w' x x' _ => h w' x x'⟩

private theorem exists_run_of_reached {D C : Pairs X} (h : M.Reached D C) : ∃ p s, ∀ u v, C u v →
    ∃ x x', D x x' ∧ M.run (preset p) x = s ∧ M.run (preset p) x' = s ∧ M.final p x = u ∧ M.final p x' = v := by
  induction h with
  | start => exact ⟨[], [], fun u v h => ⟨u, v, h, rfl, rfl, rfl, rfl⟩⟩
  | step _ e y ih =>
    obtain ⟨p, s, ih⟩ := ih
    refine ⟨p ++ [e], s ++ [y], ?_⟩
    rintro _ _ ⟨u, v, h, h₁, h₂, rfl, rfl⟩
    obtain ⟨x, x', hd, rfl, h₃, rfl, rfl⟩ := ih u v h
    exact ⟨x, x', hd, by simp [run_preset_append, run, preset, h₁], by simp [run_preset_append, run, preset, h₂, h₃],
      by simp [final], by simp [final]⟩

theorem fixed_of_boolean_of_card_le_four [Fintype X] (hX : Fintype.card X ≤ 4) {F : X → Prop}
    (hF : ∀ g : X → Bool, M.adaptive (disagreements F g) → M.fixed (disagreements F g)) (q : X → Z)
    (h : M.adaptive (disagreements F q)) : M.fixed (disagreements F q) := by
  classical
  by_contra hn
  obtain ⟨C, hr, hC⟩ := M.last_choice h hn
  obtain ⟨p, s, hp⟩ := M.exists_run_of_reached hr
  obtain ⟨e, a', b', c', d', hab, hcd, h₁, h₂, h₃, hf⟩ := M.exists_pairs_of_fork hC
  have hnd := M.nodup_of_pairs hab hcd h₁ h₂ h₃ hf
  have hw₁ := hf (M.read e a')
  have hw₂ := hf (M.read e c')
  obtain ⟨a, b, ⟨ha, hb, hqab⟩, sa, sb, rfl, rfl⟩ := hp _ _ hab
  obtain ⟨c, d, ⟨hc, hd, hqcd⟩, sc, sd, rfl, rfl⟩ := hp _ _ hcd
  have hall : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d := fun x => by
    have h₄ : [a, b, c, d].Nodup := .of_map (M.final p) hnd
    by_contra hx
    have : (x :: [a, b, c, d]).Nodup := List.nodup_cons.2 ⟨by simpa using hx, h₄⟩
    exact absurd this.length_le_card (by simp; omega)
  -- `G` tells the pair `a, b` from the pair `c, d`, and `A, B` and `C, D` are where it leaves them
  let G := p ++ [e]
  have hG : ∀ x x', M.run (preset G) x = M.run (preset G) x' ↔ M.read e (M.final p x) = M.read e (M.final p x') := by
    have : ∀ x, M.run (preset p) x = s := fun x => by rcases hall x with rfl | rfl | rfl | rfl <;> assumption
    simp [G, run_preset_append, this, run, preset]
  have happ : ∀ L x x', M.run (preset (G ++ L)) x = M.run (preset (G ++ L)) x' ↔
      M.run (preset G) x = M.run (preset G) x' ∧ M.run (preset L) (M.final G x) = M.run (preset L) (M.final G x') :=
    fun L x x' => by
      rw [M.run_preset_append G L x, M.run_preset_append G L x']
      exact ⟨fun h => List.append_inj h (by simp [length_run_preset]), fun h => by rw [h.1, h.2]⟩
  have hpair : ∀ x x', x ≠ x' → M.run (preset G) x = M.run (preset G) x' →
      (x = a ∧ x' = b ∨ x = b ∧ x' = a) ∨ (x = c ∧ x' = d ∨ x = d ∧ x' = c) := fun x x' hne he => by
    rw [hG] at he
    rcases hall x with rfl | rfl | rfl | rfl <;> rcases hall x' with rfl | rfl | rfl | rfl <;> simp_all
  have two : ∀ L, M.run (preset L) (M.final G a) ≠ M.run (preset L) (M.final G b) →
      M.run (preset L) (M.final G c) ≠ M.run (preset L) (M.final G d) → False := by
    refine fun L hL₁ hL₂ => hn ⟨G ++ L, fun x x' hd' he => ?_⟩
    obtain ⟨he, hL⟩ := (happ L x x').1 he
    rcases hpair x x' (fun h => hd'.2.2 (congrArg q h)) he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hL₁ hL, hL₁ hL.symm, hL₂ hL, hL₂ hL.symm]
  have hf' : ∀ x, M.final G x = M.effect e (M.final p x) := fun x => by simp [G, final]
  obtain ⟨w₁, hw₁⟩ := hw₁
  obtain ⟨w₂, hw₂⟩ := hw₂
  have hw₁ := hw₁ _ _ ⟨_, _, hab, rfl, h₁.symm, rfl, rfl⟩
  have hw₂ := hw₂ _ _ ⟨_, _, hcd, rfl, h₂.symm, rfl, rfl⟩
  rw [← hf', ← hf'] at hw₁ hw₂
  have one : ∀ x x', x ≠ x' → ∃ L, M.run (preset (G ++ L)) x ≠ M.run (preset (G ++ L)) x' := fun x x' hne => by
    by_cases he : M.run (preset G) x = M.run (preset G) x'
    · rcases hpair x x' hne he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨w₁, fun h => hw₁ ((happ _ _ _).1 h).2⟩, ⟨w₁, fun h => hw₁ ((happ _ _ _).1 h).2.symm⟩,
        ⟨w₂, fun h => hw₂ ((happ _ _ _).1 h).2⟩, ⟨w₂, fun h => hw₂ ((happ _ _ _).1 h).2.symm⟩]
    · exact ⟨[], fun h => he ((happ _ _ _).1 h).1⟩
  have hne₁ : M.final G a ≠ M.final G b := fun h => hw₁ (by rw [h])
  have hne₂ : M.final G c ≠ M.final G d := fun h => hw₂ (by rw [h])
  by_cases hA : M.run (preset G) (M.final G a) = M.run (preset G) (M.final G b)
  · by_cases hB : M.run (preset G) (M.final G c) = M.run (preset G) (M.final G d)
    · -- both are left inside the two pairs, where one yes-or-no question tells both apart
      have hq : ∀ x x', x ≠ x' → M.run (preset G) x = M.run (preset G) x' → q x ≠ q x' := fun x x' hne he => by
        rcases hpair x x' hne he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hqab, hqab.symm, hqcd, hqcd.symm]
      have hall' : ∀ x, F x := fun x => by rcases hall x with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨g, hg₁, hg₂⟩ : ∃ g : Z → Bool, g (q (M.final G a)) ≠ g (q (M.final G b)) ∧
          g (q (M.final G c)) ≠ g (q (M.final G d)) := by
        have h₁ := hq _ _ hne₁ hA
        have h₂ := hq _ _ hne₂ hB
        generalize q (M.final G a) = z₁ at *
        generalize q (M.final G b) = z₂ at *
        generalize q (M.final G c) = z₃ at *
        generalize q (M.final G d) = z₄ at *
        by_cases h₃ : z₂ = z₃
        · exact ⟨fun z => z = z₂, by simp_all, by simp_all [eq_comm]⟩
        · by_cases h₄ : z₁ = z₄
          · exact ⟨fun z => z = z₁, by simp_all [eq_comm], by simp_all⟩
          · exact ⟨fun z => z = z₁ ∨ z = z₃, by simp_all [eq_comm], by simp_all [eq_comm]⟩
      obtain ⟨t, ht⟩ := h
      obtain ⟨w, hw⟩ := hF (fun x => g (q x)) ⟨t, fun x x' hx => ht x x' ⟨hx.1, hx.2.1, fun h => hx.2.2 (congrArg g h)⟩⟩
      exact two w (hw _ _ ⟨hall' _, hall' _, hg₁⟩) (hw _ _ ⟨hall' _, hall' _, hg₂⟩)
    · obtain ⟨L, hL⟩ := one _ _ hne₁
      exact two _ hL fun h => hB ((happ _ _ _).1 h).1
  · obtain ⟨L, hL⟩ := one _ _ hne₂
    exact two _ (fun h => hA ((happ _ _ _).1 h).1) hL

theorem not_fixed_of_positions (K : List (List (X × X))) (h₀ : [] ∉ K)
    (h : ∀ P ∈ K, ∀ e, (∃ p ∈ P, M.read e p.1 = M.read e p.2 ∧ M.effect e p.1 = M.effect e p.2) ∨
      ∃ P' ∈ K, ∀ p' ∈ P', ∃ p ∈ P, M.read e p.1 = M.read e p.2 ∧ (M.effect e p.1, M.effect e p.2) = p')
    {D : Pairs X} (hD : ∃ P ∈ K, ∀ p ∈ P, D p.1 p.2) : ¬ M.fixed D := by
  refine (M.no_fixed_iff D).2 ⟨fun D => (∃ P ∈ K, ∀ p ∈ P, D p.1 p.2) ∨ ∃ x, D x x, ?_, .inl hD⟩
  rintro D (⟨P, hP, hD⟩ | ⟨x, hx⟩)
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P fun h => h₀ (h ▸ hP)
    refine ⟨⟨_, _, hD p hp⟩, fun e => ?_⟩
    rcases h P hP e with ⟨p, hp, hr, he⟩ | ⟨P', hP', h'⟩
    · exact .inr ⟨_, _, _, _, hD p hp, rfl, hr.symm, rfl, he.symm⟩
    · refine .inl ⟨P', hP', fun p' hp' => ?_⟩
      obtain ⟨p, hp, hr, rfl⟩ := h' p' hp'
      exact ⟨_, _, _, hD p hp, rfl, hr.symm, rfl, rfl⟩
  · exact ⟨⟨x, x, hx⟩, fun e => .inr ⟨_, _, x, x, hx, rfl, rfl, rfl, rfl⟩⟩

end Model

/-- One test reads the parity and turns the order round; the other reads nothing. -/
def Four.model : Model (Fin 4) Bool Bool where
  read e x := e && x.val % 2 == 1
  effect e := cond e ![3, 2, 1, 0] ![1, 0, 0, 0]

theorem Four.fork : Four.model.fork (disagreements (fun _ => True) fun x => decide (2 ≤ x.val)) := by
  refine ⟨Model.not_fixed_of_positions _ [[(0, 2), (2, 0), (1, 3), (3, 1)]] (by decide) (by decide) ?_, true,
    fun y => ⟨cond y [false, true] [true, false, true], ?_⟩⟩
  · exact ⟨_, List.mem_singleton_self _, by simp [disagreements]⟩
  · rintro _ _ ⟨x, x', ⟨-, -, h⟩, h₁, h₂, rfl, rfl⟩
    revert y x x'
    decide

/-- One test tells `1` from the rest and spoils everything; the other reads nothing and exchanges `0` with the
rest. -/
def Three.model : Model (Fin 3) Bool Bool where
  read e x := e && x == 1
  effect e := cond e ![0, 0, 0] ![1, 0, 0]

theorem Three.no_greatest : ¬ ∃ w, ∀ w' x x', Three.model.run (preset w) x = Three.model.run (preset w) x' →
    Three.model.run (preset w') x = Three.model.run (preset w') x' := by
  rintro ⟨w, hw⟩
  refine Model.not_fixed_of_positions Three.model [[(0, 2), (1, 2)]] (by decide) (by decide)
    (D := fun x x' => x' = 2 ∧ x ≠ 2) ⟨_, List.mem_singleton_self _, by simp⟩ ⟨w, ?_⟩
  rintro x _ ⟨rfl, hx⟩ h
  have h₁ := hw [true] _ _ h
  have h₂ := hw [false, true] _ _ h
  clear h hw w
  revert x
  decide

/-- One test tells `2` and `4` from the rest and spoils much; the other reads nothing and moves the states. -/
def Five.model : Model (Fin 5) Bool Bool where
  read e x := e && !(x == 2 || x == 4)
  effect e := cond e ![1, 3, 3, 0, 0] ![2, 1, 0, 1, 3]

theorem Five.boolean_not_all : (∀ g : Fin 5 → Bool, Five.model.fixed (disagreements (fun _ => True) g)) ∧
    Five.model.adaptive (disagreements (fun _ => True) ![0, 1, 2, 1, 3]) ∧
    ¬ Five.model.fixed (disagreements (fun _ => True) ![0, 1, 2, 1, 3]) := by
  refine ⟨fun g => ?_, ⟨.ask true fun y => preset (cond y [true, true, false, true] [false, true]), ?_⟩,
    Model.not_fixed_of_positions _ [[(0, 1), (1, 0), (0, 3), (3, 0), (1, 2), (2, 1), (1, 4), (4, 1), (2, 4), (4, 2)],
      [(0, 1), (1, 0), (0, 3), (3, 0), (1, 3), (3, 1)]] (by decide) (by decide)
      ⟨_, List.mem_cons_self, by simp [disagreements]⟩⟩
  · obtain ⟨w, -, hw⟩ : ∃ w ∈ [[true, false, true], [false, true, false, true], [true, true, false, true],
        [false, true, true, false, true], [false, false, true, true, false, true]],
        ∀ x x', g x ≠ g x' → Five.model.run (preset w) x ≠ Five.model.run (preset w) x' := by
      revert g
      decide +kernel
    exact ⟨w, fun x x' h => hw x x' h.2.2⟩
  · rintro x x' ⟨-, -, h⟩
    revert x x'
    decide

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
