import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Functional bisimulations, and why no transition system is final

A map between labelled transition systems is a functional bisimulation (`IsFunctional`) when it carries steps to steps
and every step from an image comes from a step of the original state.  These are the homomorphisms of coalgebras of the
powerset functor.  As relations, for each label the graph of the map followed by a step is a step followed by the graph
of the map (`isFunctional_iff_comp`).

Two states are bisimilar iff one state of some system is sent to them by two functional bisimulations
(`bisimilar_iff_span`).

No system receives exactly one functional bisimulation from every system (`no_final`): in a final system the states
would be the sets of their successors, one for each set of states, against Cantor's theorem.  So bisimilarity of
arbitrary systems is not equality of behaviours in one of them, as it is for deterministic systems
(`Deterministic.csr_iff_beh`, `Deterministic.beh_unique`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation

universe u v w

/-- `f` carries steps to steps, and every step from `f x` is the image of a step from `x`. -/
def IsFunctional {S : Type u} {S' : Type w} {L : Type v} (T : LTS S L) (T' : LTS S' L) (f : S → S') : Prop :=
  ∀ a x y', T'.step a (f x) y' ↔ ∃ y, T.step a x y ∧ f y = y'

theorem bisimilar_iff_span {S : Type u} {L : Type v} (T : LTS S L) (p : Setoid S) (x y : S) :
    Bisimilar T p x y ↔ ∃ (W : Type u) (U : LTS W L) (f g : W → S) (w : W),
      IsFunctional U T f ∧ IsFunctional U T g ∧ (∀ w, p (f w) (g w)) ∧ f w = x ∧ g w = y := by
  constructor
  · rintro ⟨R, ⟨hR, hp⟩, h⟩
    refine ⟨{q : S × S // R q.1 q.2}, ⟨fun a q r => T.step a q.1.1 r.1.1 ∧ T.step a q.1.2 r.1.2⟩, fun q => q.1.1,
      fun q => q.1.2, ⟨(x, y), h⟩, fun a q t => ⟨fun ht => ?_, ?_⟩, fun a q t => ⟨fun ht => ?_, ?_⟩,
      fun q => hp _ _ q.2, rfl, rfl⟩
    · obtain ⟨t', h1, h2⟩ := (hR _ _ q.2 a).1 t ht
      exact ⟨⟨(t, t'), h2⟩, ⟨ht, h1⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr.1
    · obtain ⟨t', h1, h2⟩ := (hR _ _ q.2 a).2 t ht
      exact ⟨⟨(t', t), h2⟩, ⟨h1, ht⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩; exact hr.2
  · rintro ⟨W, U, f, g, w, hf, hg, hp, rfl, rfl⟩
    refine ⟨fun a b => ∃ w, f w = a ∧ g w = b, ⟨?_, ?_⟩, w, rfl, rfl⟩
    · rintro _ _ ⟨w, rfl, rfl⟩ a
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨w', h, rfl⟩ := (hf a w t).1 ht
        exact ⟨_, (hg a w _).2 ⟨w', h, rfl⟩, w', rfl, rfl⟩
      · obtain ⟨w', h, rfl⟩ := (hg a w t).1 ht
        exact ⟨_, (hf a w _).2 ⟨w', h, rfl⟩, w', rfl, rfl⟩
    · rintro _ _ ⟨w, rfl, rfl⟩; exact hp w

theorem no_final {L : Type v} [Nonempty L] :
    ¬ ∃ (Z : Type (max u v)) (U : LTS Z L), ∀ (S : Type (max u v)) (T : LTS S L), ∃! f, IsFunctional T U f := by
  rintro ⟨Z, U, h⟩
  -- the system whose states are the families of sets of states of `U`, and its map `g` to `U`, inverse to `d`
  let d : Z → L → Set Z := fun z a => {y | U.step a z y}
  let P : LTS (L → Set Z) L := ⟨fun a A B => ∃ z ∈ A a, d z = B⟩
  obtain ⟨g, hg, -⟩ := h _ P
  have hid : g ∘ d = id := by
    obtain ⟨k, -, hk⟩ := h Z U
    rw [hk (g ∘ d) fun a s z => (hg a (d s) z).trans ⟨?_, ?_⟩, hk id fun a s z => by simp]
    · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩; exact ⟨y, hy, e⟩
    · rintro ⟨y, hy, e⟩; exact ⟨d y, ⟨y, hy, rfl⟩, e⟩
  have key (A : L → Set Z) : d (g A) = A := by
    funext a
    ext z
    refine (hg a A z).trans ⟨?_, fun hz => ⟨d z, ⟨z, hz, rfl⟩, congrFun hid z⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
    exact ((congrFun hid y).symm.trans e : y = z) ▸ hy
  refine Function.cantor_injective (fun A : Set Z => g fun _ => A) fun A B e => ?_
  exact congrFun ((key _).symm.trans ((congrArg d e).trans (key _))) (Classical.arbitrary L)

theorem isFunctional_iff_comp {S : Type u} {S' : Type w} {L : Type v} (T : LTS S L) (T' : LTS S' L) (f : S → S') :
    IsFunctional T T' f ↔
      ∀ a, Relation.Comp (f · = ·) (T'.step a) = Relation.Comp (T.step a) (f · = ·) := by
  refine ⟨fun h a => ?_, fun h a x y' => ?_⟩
  · funext x y'
    exact propext ⟨fun ⟨_, e, h'⟩ => (h a x y').1 (e ▸ h'), fun h' => ⟨_, rfl, (h a x y').2 h'⟩⟩
  · have := congrFun (congrFun (h a) x) y'
    exact ⟨fun h' => this.mp ⟨_, rfl, h'⟩, fun h' => let ⟨_, e, h''⟩ := this.mpr h'; e ▸ h''⟩

end Cascade.Dynamics.Bisimulation
