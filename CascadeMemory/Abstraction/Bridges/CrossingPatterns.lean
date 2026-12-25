import CascadeMemory.Abstraction.Bridges.DetourBlocks

/-!
# When every choice of crossings keeps unmediated steps

Fix the blocks, none of them empty, and the arcs `I` inside them, and let the arcs between blocks vary. If the coarse
relation `Q` is fixed too, every unmediated step from block `b` to block `c` stays unmediated in `Q`, for every choice
of the vertices at which the coarse steps cross, exactly when `Q` has no detour from `b` to `c` or has one all of
whose blocks, `b` and `c` included, are strong (`forall_crossings_iff`). Not every detour has to lift. If the coarse
relation varies as well and there are at least three blocks, the condition is that every block is strong
(`forall_patterns_iff`).
For one given relation the condition is weaker and depends on the points of entry and exit
(`coarse_adjUnmediated_iff_entry_exit`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

variable {V β : Type*} {I : V → V → Prop} {f : V → β}

theorem forall_crossings_iff (hf : f.Surjective) {Q : β → β → Prop} (hQ : ∀ x, ¬ Q x x) {b c : β} (hbc : Q b c) :
    (∀ R : V → V → Prop, (∀ p q, f p = f q → (R p q ↔ I p q)) → Coarse R f = Q →
      ∀ u v, f u = b → f v = c → AdjUnmediated R u v → AdjUnmediated Q b c) ↔
    (ReflTransGen (DelArc Q b c) b c →
      ReflTransGen (fun x y => DelArc Q b c x y ∧ BlockStrong I f x ∧ BlockStrong I f y) b c) := by
  have hne : b ≠ c := fun h => hQ c (h ▸ hbc)
  constructor
  · intro H hD
    by_contra hS
    -- cross into each block that is not strong at a point which does not reach the point of exit
    have hpq : ∀ x, ∃ p q, f p = x ∧ f q = x ∧ (ReflTransGen (InBlock I f x) p q → BlockStrong I f x) := by
      intro x
      by_cases hx : BlockStrong I f x
      · obtain ⟨p, hp⟩ := hf x
        exact ⟨p, p, hp, hp, fun _ => hx⟩
      · simp only [BlockStrong, not_forall] at hx
        obtain ⟨p, q, hp, hq, h⟩ := hx
        exact ⟨p, q, hp, hq, fun h' => absurd h' h⟩
    choose p q hp hq hs using hpq
    let R : V → V → Prop := fun a a' => f a = f a' ∧ I a a' ∨
      DelArc Q b c (f a) (f a') ∧ a = q (f a) ∧ a' = p (f a') ∨ a = p b ∧ a' = q c
    have hR : AdjUnmediated R (p b) (q c) := by
      refine adjUnmediated_iff_not_rtg_delArc.2
        ⟨fun h => hne (by rw [← hp b, h, hq]), .inr (.inr ⟨rfl, rfl⟩), fun h => hS ?_⟩
      have key : ∀ z, ReflTransGen (DelArc R (p b) (q c)) (p b) z →
          ReflTransGen (InBlock I f (f z)) (p (f z)) z ∧ (BlockStrong I f (f z) →
            ReflTransGen (fun x y => DelArc Q b c x y ∧ BlockStrong I f x ∧ BlockStrong I f y) b (f z)) := by
        intro z hz
        induction hz with
        | refl => rw [hp]; exact ⟨.refl, fun _ => .refl⟩
        | @tail a z _ haz ih =>
          obtain ⟨⟨e, h⟩ | ⟨h, ha, hz⟩ | h, hn⟩ := haz
          · rw [← e]; exact ⟨ih.1.tail ⟨h, rfl, e.symm⟩, ih.2⟩
          · have hstr := hs (f a) (ha ▸ ih.1)
            exact ⟨hz ▸ .refl, fun h' => (ih.2 hstr).tail ⟨h, hstr, h'⟩⟩
          · exact absurd h hn
      have := key _ h
      rw [hq] at this
      exact this.2 (hs c this.1)
    refine (adjUnmediated_iff_not_rtg_delArc.1 (H R ?_ ?_ _ _ (hp b) (hq c) hR)).2.2 hD
    · intro a a' e
      refine ⟨?_, fun h => .inl ⟨e, h⟩⟩
      rintro (h | h | ⟨rfl, rfl⟩)
      exacts [h.2, absurd (e ▸ h.1.1) (hQ _), absurd (by rw [← hp b, e, hq]) hne]
    · ext x y
      constructor
      · rintro ⟨h, a, a', rfl, rfl, h' | h' | ⟨rfl, rfl⟩⟩
        exacts [absurd h'.1 h, h'.1.1, by rwa [hp, hq]]
      · intro h
        refine ⟨fun e => hQ y (e ▸ h), ?_⟩
        by_cases e : x = b ∧ y = c
        · obtain ⟨rfl, rfl⟩ := e
          exact ⟨_, _, hp x, hq y, .inr (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨_, _, hq x, hp y, .inr (.inl ⟨by rw [hq, hp]; exact ⟨h, e⟩, by rw [hq], by rw [hp]⟩)⟩
  · rintro H R hI rfl u v rfl rfl h
    rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
    refine ⟨hne, hbc, fun hD => h.2.2 ?_⟩
    have lift {x : β} (hx : BlockStrong I f x) {a a' : V} (ha : f a = x) (ha' : f a' = x) :
        ReflTransGen (DelArc R u v) a a' :=
      rtg_inBlock_delArc hne (ReflTransGen.mono
        (fun _ _ h => ⟨(hI _ _ (h.2.1.trans h.2.2.symm)).2 h.1, h.2⟩) _ _ (hx a a' ha ha'))
    have key : ∀ x, ReflTransGen (fun x y => DelArc (Coarse R f) (f u) (f v) x y ∧ BlockStrong I f x ∧
        BlockStrong I f y) (f u) x → x = f u ∨ ∀ w, f w = x → ReflTransGen (DelArc R u v) u w := by
      intro x hx
      induction hx with
      | refl => exact .inl rfl
      | @tail x y _ hxy ih =>
        obtain ⟨⟨⟨_, a, a', rfl, rfl, hR⟩, hn⟩, hsx, hsy⟩ := hxy
        refine .inr fun w hw => ReflTransGen.trans (ReflTransGen.tail ?_
          ⟨hR, fun ⟨e, e'⟩ => hn ⟨congrArg f e, congrArg f e'⟩⟩) (lift hsy rfl hw)
        exact ih.elim (fun e => lift hsx e.symm rfl) (· a rfl)
    exact (key _ (H hD)).resolve_left hne.symm v rfl

theorem forall_patterns_iff (hf : f.Surjective) (h3 : ∀ b c : β, ∃ d, d ≠ b ∧ d ≠ c) :
    (∀ R : V → V → Prop, (∀ p q, f p = f q → (R p q ↔ I p q)) → ∀ u v, f u ≠ f v →
      AdjUnmediated R u v → AdjUnmediated (Coarse R f) (f u) (f v)) ↔ ∀ b, BlockStrong I f b := by
  constructor
  · intro H x
    obtain ⟨b, hb, -⟩ := h3 x x
    obtain ⟨c, hc, hcb⟩ := h3 x b
    let Q : β → β → Prop := fun y z => y = b ∧ z = c ∨ y = b ∧ z = x ∨ y = x ∧ z = c
    have := (forall_crossings_iff (I := I) hf (Q := Q) (b := b) (c := c) (by grind) (.inl ⟨rfl, rfl⟩)).1
      (by rintro R hI hQ u v rfl rfl h; exact hQ ▸ H R hI u v hcb.symm h)
      (.tail (.single ⟨.inr (.inl ⟨rfl, rfl⟩), fun h => hc h.2.symm⟩) ⟨.inr (.inr ⟨rfl, rfl⟩), fun h => hb h.1.symm⟩)
    obtain h | ⟨y, -, ⟨h, hn⟩, hy, -⟩ := this.cases_tail
    · exact absurd h hcb
    · obtain rfl : y = x := by grind
      exact hy
  · intro H R hI u v hne h
    exact coarse_adjUnmediated_of_adjUnmediated hne (fun b p q hp hq => ReflTransGen.mono
      (fun _ _ h => ⟨(hI _ _ (h.2.1.trans h.2.2.symm)).2 h.1, h.2⟩) _ _ (H b p q hp hq)) h

end Cascade.Abstraction.Bridges
