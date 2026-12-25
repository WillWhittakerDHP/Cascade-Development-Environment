import CascadeMemory.Assembly.FieldLocality.LocalAmalgamation

/-!
# Which classes of evidence pairs force amalgamation

For a class `C` of pairs of an inside and an outside evidence, `forces_iff` says when the field equations of a question
`q` on `C` imply amalgamation in every family with given interface readouts, and `forcesAll_iff` when they do so over
every interface.  Families of pairs suffice to test forcing over given readouts (`forces_iff_pairs`).  By
`exists_least_forcing_iff` a least class that forces over every interface exists iff `q` is constant or there is at most
one outside part.

If `C` restricts only the inside evidence, forcing over given readouts is `LocalAmalgamation.Isolates`
(`forces_inside_iff`).  If it restricts only the outside evidence, it is the dual condition, in which the question plays
no role (`forces_outside_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.FieldLocality.EvidencePairs
open Cascade.Assembly Cascade.Assembly.LocalAmalgamation

variable {M X Y I A : Type} {Γ : Set M}

/-- The equations of `q` on `C` imply amalgamation in every family with interface readouts `ι`, `κ`. -/
def Forces (ι : X → I) (κ : Y → I) (q : X → A) (C : Set ((X → Prop) × (Y → Prop))) : Prop :=
  ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ →
    (∀ p ∈ C, FieldEqQ S q p.1 p.2) → Amalg S

/-- The equations of `q` on `C` imply amalgamation in every family, over every interface. -/
def ForcesAll (q : X → A) (C : Set ((X → Prop) × (Y → Prop))) : Prop :=
  ∀ (I : Type) (ι : X → I) (κ : Y → I), Forces ι κ q C

/-- A pair of `C` holds at `(x, y)` and at no other matching pair whose inside part has the answer of `x`. -/
def Isolated (ι : X → I) (κ : Y → I) (q : X → A) (C : Set ((X → Prop) × (Y → Prop))) (x : X) (y : Y) : Prop :=
  ∃ p ∈ C, p.1 x ∧ p.2 y ∧ ∀ x' y', ι x' = κ y' → p.1 x' → p.2 y' → q x' = q x → x' = x ∧ y' = y

theorem forces_iff {ι : X → I} {κ : Y → I} {q : X → A} {C : Set ((X → Prop) × (Y → Prop))} :
    Forces ι κ q C ↔ ∀ x y, ι x = κ y → (∃ x₁, x₁ ≠ x ∧ ι x₁ = ι x) → (∃ y₁, y₁ ≠ y ∧ κ y₁ = κ y) →
      Isolated ι κ q C x y := by
  constructor
  · rintro h x y e ⟨x₁, hx, ex⟩ ⟨y₁, hy, ey⟩
    by_contra hno
    -- all matching pairs but `(x, y)`
    let Δ : Set (X × Y) := {p | ι p.1 = κ p.2 ∧ p ≠ (x, y)}
    have hA := h _ Δ (pairS Δ ι κ fun p hp => hp.1) rfl rfl fun p hp => by
      rw [fieldEqQ_iff]
      intro m hm m' hm' hi ho he
      by_cases hxy : (m.1, m'.2) = (x, y)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
        by_contra hn
        refine hno ⟨p, hp, hi, ho, fun a b eab ha hb hq => ?_⟩
        by_contra hab
        exact hn ⟨(a, b), ⟨eab, fun e => hab (Prod.mk.inj e)⟩, ha, hb, hq⟩
      · exact ⟨(m.1, m'.2), ⟨he, hxy⟩, hi, ho, rfl⟩
    obtain ⟨m, hm, h₁, h₂⟩ := hA (x, y₁) ⟨e.trans ey.symm, fun h => hy (Prod.mk.inj h).2⟩
      (x₁, y) ⟨ex.trans e, fun h => hx (Prod.mk.inj h).1⟩ e
    exact hm.2 (Prod.ext h₁ h₂)
  · rintro h M Γ S rfl rfl hC m hm m' hm' e
    by_cases hx : S.ins m' = S.ins m
    · exact ⟨m', hm', hx, rfl⟩
    by_cases hy : S.out m = S.out m'
    · exact ⟨m, hm, rfl, hy⟩
    obtain ⟨p, hp, hi, ho, his⟩ := h _ _ e ⟨_, hx, (S.compat m' hm').trans e.symm⟩
      ⟨_, hy, (S.compat m hm).symm.trans e⟩
    obtain ⟨n, hn, hi', ho', hq⟩ := (fieldEqQ_iff S q _ _).1 (hC p hp) m hm m' hm' hi ho e
    exact ⟨n, hn, his _ _ (S.compat n hn) hi' ho' hq⟩

theorem forces_iff_pairs {ι : X → I} {κ : Y → I} {q : X → A} {C : Set ((X → Prop) × (Y → Prop))} :
    Forces ι κ q C ↔ ∀ (Γ : Set (X × Y)) (hc : ∀ p ∈ Γ, ι p.1 = κ p.2),
      (∀ p ∈ C, FieldEqQ (pairS Γ ι κ hc) q p.1 p.2) → Amalg (pairS Γ ι κ hc) := by
  refine ⟨fun h Γ hc => h _ Γ (pairS Γ ι κ hc) rfl rfl, ?_⟩
  rintro h M Γ S rfl rfl hC m hm m' hm' e
  obtain ⟨_, ⟨n, hn, rfl⟩, h₁, h₂⟩ := h ((fun m => (S.ins m, S.out m)) '' Γ)
    (by rintro _ ⟨m, hm, rfl⟩; exact S.compat m hm) (fun p hp => (fieldEqQ_iff ..).2 (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hi ho e
      obtain ⟨n, hn, h⟩ := (fieldEqQ_iff ..).1 (hC p hp) a ha b hb hi ho e
      exact ⟨_, ⟨n, hn, rfl⟩, h⟩)) _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ e
  exact ⟨n, hn, h₁, h₂⟩

theorem forces_inside_iff {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)} :
    Forces ι κ q {p | p.1 ∈ 𝓘} ↔ Isolates ι κ q 𝓘 := by
  rw [forces_iff]
  constructor
  · rintro h x ⟨y, y₂, hne, e, e₂⟩ hx
    obtain ⟨⟨i, o⟩, hi, hix, ho, his⟩ := h x y e.symm hx ⟨y₂, hne.symm, e₂.trans e.symm⟩
    exact ⟨i, hi, hix, fun x' e' hq hi' => (his x' y (e'.trans e.symm) hi' ho hq).1⟩
  · rintro h x y e hx ⟨y₁, hy, ey⟩
    obtain ⟨i, hi, hix, his⟩ := h x ⟨y, y₁, hy.symm, e.symm, ey.trans e.symm⟩ hx
    refine ⟨(i, (· = y)), hi, hix, rfl, ?_⟩
    rintro x' _ e' hi' rfl hq
    exact ⟨his x' (e'.trans e.symm) hq hi', rfl⟩

theorem forces_outside_iff {ι : X → I} {κ : Y → I} {q : X → A} {𝓞 : Set (Y → Prop)} :
    Forces ι κ q {p | p.2 ∈ 𝓞} ↔ Isolates κ ι (fun _ => ()) 𝓞 := by
  rw [forces_iff]
  constructor
  · rintro h y ⟨x, x₂, hne, e, e₂⟩ hy
    obtain ⟨⟨i, o⟩, ho, hix, hoy, his⟩ := h x y e ⟨x₂, hne.symm, e₂.trans e.symm⟩ hy
    exact ⟨o, ho, hoy, fun y' e' _ ho' => (his x y' (e.trans e'.symm) hix ho' rfl).2⟩
  · rintro h x y e ⟨x₁, hx, ex⟩ hy
    obtain ⟨o, ho, hoy, his⟩ := h y ⟨x, x₁, hx.symm, e, ex.trans e⟩ hy
    refine ⟨((· = x), o), ho, rfl, hoy, ?_⟩
    rintro _ y' e' rfl ho' -
    exact ⟨rfl, his y' (e'.symm.trans e) rfl ho'⟩

theorem forcesAll_iff {q : X → A} {C : Set ((X → Prop) × (Y → Prop))} :
    ForcesAll q C ↔ Subsingleton X ∨ Subsingleton Y ∨
      ∀ x y, ∃ p ∈ C, p.1 x ∧ p.2 = (· = y) ∧ ∀ x', p.1 x' → q x' = q x → x' = x := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact .inl hX
    rcases subsingleton_or_nontrivial Y with hY | hY
    · exact .inr (.inl hY)
    refine .inr (.inr fun x y => ?_)
    obtain ⟨x₁, hx⟩ := exists_ne x
    obtain ⟨y₁, hy⟩ := exists_ne y
    obtain ⟨p, hp, hi, ho, his⟩ := forces_iff.1 (h Unit (fun _ => ()) fun _ => ()) x y rfl ⟨x₁, hx, rfl⟩ ⟨y₁, hy, rfl⟩
    exact ⟨p, hp, hi, funext fun y' => propext ⟨fun h' => (his x y' rfl hi h' rfl).2, fun e => e ▸ ho⟩,
      fun x' h' hq => (his x' y rfl h' ho hq).1⟩
  · intro h I ι κ
    refine forces_iff.2 fun x y _ ⟨x₁, hx, _⟩ ⟨y₁, hy, _⟩ => ?_
    rcases h with h | h | h
    · exact (hx (Subsingleton.elim _ _)).elim
    · exact (hy (Subsingleton.elim _ _)).elim
    · obtain ⟨⟨i, _⟩, hp, hi, rfl, his⟩ := h x y
      exact ⟨_, hp, hi, rfl, fun x' y' _ h₁ h₂ hq => ⟨his x' h₁ hq, h₂⟩⟩

/-- All pairs of point evidences. -/
def points (X Y : Type) : Set ((X → Prop) × (Y → Prop)) := Set.range fun z : X × Y => ((· = z.1), (· = z.2))

theorem isLeast_points [Nontrivial X] [Nontrivial Y] {q : X → A} (hq : ∀ x x', q x = q x') :
    IsLeast {C | ForcesAll q C} (points X Y) := by
  refine ⟨forcesAll_iff.2 (.inr (.inr fun x y => ⟨_, ⟨(x, y), rfl⟩, rfl, rfl, fun _ h _ => h⟩)), ?_⟩
  rintro C hC _ ⟨⟨x, y⟩, rfl⟩
  rcases forcesAll_iff.1 hC with h | h | h
  · exact (not_subsingleton X h).elim
  · exact (not_subsingleton Y h).elim
  · obtain ⟨⟨i, o⟩, hp, hi, rfl, his⟩ := h x y
    obtain rfl : i = (· = x) := funext fun x' => propext ⟨fun h' => his x' h' (hq _ _), fun e => e ▸ hi⟩
    exact hp

theorem exists_least_forcing_iff {q : X → A} :
    (∃ C : Set ((X → Prop) × (Y → Prop)), IsLeast {C | ForcesAll q C} C) ↔
      Subsingleton Y ∨ ∀ x x', q x = q x' := by
  constructor
  · rintro ⟨C, hC, hmin⟩
    refine or_iff_not_imp_left.2 fun hY z x => ?_
    by_contra hne
    have hX : ¬ Subsingleton X := fun h => hne (congrArg q (Subsingleton.elim _ _))
    obtain ⟨y⟩ : Nonempty Y := not_isEmpty_iff.1 fun _ => hY inferInstance
    -- the point pairs, with the one at `(x, y)` replaced by a wider evidence that still isolates `x`
    have hP' : ForcesAll q (insert ((fun a => a = x ∨ a = z), (· = y))
        (points X Y \ {((· = x), (· = y))})) := forcesAll_iff.2 <| .inr <| .inr fun a b => by
      by_cases h : ((· = a), (· = b)) = (((· = x), (· = y)) : (X → Prop) × (Y → Prop))
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        obtain rfl : a = x := (congrFun h₁ a).mp rfl
        exact ⟨_, .inl rfl, .inl rfl, h₂.symm, fun x' hx' hq => hx'.resolve_right fun e => hne (e ▸ hq)⟩
      · exact ⟨_, .inr ⟨⟨(a, b), rfl⟩, h⟩, rfl, rfl, fun _ h _ => h⟩
    have hP : ForcesAll q (points X Y) :=
      forcesAll_iff.2 (.inr (.inr fun x y => ⟨_, ⟨(x, y), rfl⟩, rfl, rfl, fun _ h _ => h⟩))
    obtain ⟨p, hp, hi, ho, -⟩ := ((forcesAll_iff.1 hC).resolve_left hX).resolve_left hY x y
    obtain ⟨⟨a, b⟩, rfl⟩ := hmin hP hp
    obtain rfl : x = a := hi
    rcases hmin hP' hp with h | h
    · exact hne (congrArg q ((congrFun (Prod.mk.inj h).1 z).mpr (.inr rfl)))
    · exact h.2 (Prod.ext rfl ho)
  · intro h
    have empty (h : Subsingleton X ∨ Subsingleton Y) : IsLeast {C | ForcesAll (Y := Y) q C} ∅ :=
      ⟨forcesAll_iff.2 (h.imp_right .inl), fun _ _ => Set.empty_subset _⟩
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact ⟨∅, empty (.inl hX)⟩
    rcases subsingleton_or_nontrivial Y with hY | hY
    · exact ⟨∅, empty (.inr hY)⟩
    · exact ⟨_, isLeast_points (h.resolve_left (not_subsingleton Y))⟩

/-! ## Unions of evidences, and evidences below one that holds -/

theorem fieldEqQ_iUnion {J K : Sort*} (S : PreSurgery Γ X Y I) (q : X → A) {i : J → X → Prop} {o : K → Y → Prop}
    (h : ∀ j k, FieldEqQ S q (i j) (o k)) : FieldEqQ S q (fun x => ∃ j, i j x) (fun y => ∃ k, o k y) := by
  rw [fieldEqQ_iff]
  rintro m hm m' hm' ⟨j, hi⟩ ⟨k, ho⟩ e
  obtain ⟨n, hn, hi', ho', hq⟩ := (fieldEqQ_iff S q _ _).1 (h j k) m hm m' hm' hi ho e
  exact ⟨n, hn, ⟨j, hi'⟩, ⟨k, ho'⟩, hq⟩

theorem holds_above_fails_at_point :
    (∀ o, FieldEqQ diagS (fun _ => ()) (fun _ => True) o) ∧
      ¬ FieldEqQ diagS (fun _ => ()) (· = true) (· = false) := by
  refine ⟨fieldEqQ_const diagS (), fun h => ?_⟩
  obtain ⟨n, hn, h₁, h₂, -⟩ := (fieldEqQ_iff ..).1 h (true, true) rfl (false, false) rfl rfl rfl rfl
  exact Bool.noConfusion (h₁.symm.trans ((show n.1 = n.2 from hn).trans h₂))

end Cascade.Assembly.FieldLocality.EvidencePairs
