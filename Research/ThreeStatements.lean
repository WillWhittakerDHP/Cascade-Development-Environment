import Mathlib
open Set
namespace ThreeStatements
universe u₁ u₂ u₃ u₄
variable {X : Type u₁} {V : Type u₂} {Y : Type u₃} {Z : Type u₄}

def Adm (τ : X → Z → Prop) (A : Set X) (H : Set (X × Z)) : Prop := H ⊆ {p | p.1 ∈ A ∧ τ p.1 p.2}
def cut (ψ : Set X) (H : Set (X × Z)) : Set (X × Z) := {p ∈ H | p.1 ∈ ψ}
def img (v : Z → Y) (H : Set (X × Z)) : Set Y := (fun p => v p.2) '' H
def pre (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (y : Y) : Set X := {x ∈ A | ∃ z, τ x z ∧ v z = y}

/-- The right side of T1. -/
def Crit (S : X → Set V) (Q : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x'

/-- The right side of T2 and T3. -/
def Sat (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X) : Prop :=
  ∀ y, ∀ x₁ ∈ pre τ A v y, ∀ x₂ ∈ pre τ A v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)

/-- On the family `𝒢`, the union of `S` determines the union of `Q`. -/
def Det (S : X → Set V) (Q : X → Set Y) (𝒢 : Set (Set X)) : Prop :=
  ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x

def T1 (X : Type u₁) (V : Type u₂) (Y : Type u₃) : Prop :=
  ∀ (S : X → Set V) (Q : X → Set Y) (D : Set X),
  (∃ Φ : Set V → Set Y, ∀ G ⊆ D, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, S x)) ↔
    ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x'

def T2 (X : Type u₁) (Z : Type u₄) (Y : Type u₃) : Prop :=
  ∀ (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X),
  (∀ H H' : Set (X × Z), Adm τ A H → Adm τ A H' → img v H = img v H' → img v (cut ψ H) = img v (cut ψ H')) ↔
    ∀ y, ∀ x₁ ∈ pre τ A v y, ∀ x₂ ∈ pre τ A v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)

def T3 (X : Type u₁) (Z : Type u₄) (Y : Type u₃) : Prop :=
  ∀ (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X) (𝒞 : Set (Set (X × Z))),
  (∀ H ∈ 𝒞, Adm τ A H) → (∀ x ∈ A, ∀ z, τ x z → {(x, z)} ∈ 𝒞) →
  ((∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, img v H = img v H' → img v (cut ψ H) = img v (cut ψ H')) ↔
    ∀ y, ∀ x₁ ∈ pre τ A v y, ∀ x₂ ∈ pre τ A v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ))

/-! ### The translation of T2 and T3 into the terms of T1 -/

/-- The reading of an event. -/
def evS (X : Type u₁) (v : Z → Y) : X × Z → Set Y := fun p => {v p.2}
/-- The reading of an event, kept only when its source is in `ψ`. -/
def evQ (v : Z → Y) (ψ : Set X) : X × Z → Set Y := fun p => {y | p.1 ∈ ψ ∧ v p.2 = y}

theorem union_evS (v : Z → Y) (H : Set (X × Z)) : ⋃ p ∈ H, evS X v p = img v H := by
  ext y
  simp only [evS, img, mem_iUnion, mem_singleton_iff, mem_image, exists_prop]
  exact ⟨fun ⟨p, h, e⟩ => ⟨p, h, e.symm⟩, fun ⟨p, h, e⟩ => ⟨p, h, e.symm⟩⟩

theorem union_evQ (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    ⋃ p ∈ H, evQ v ψ p = img v (cut ψ H) := by
  ext y
  simp only [evQ, img, cut, mem_iUnion, mem_ofPred_eq, mem_image, exists_prop, and_assoc]

theorem crit_ev_iff_sat (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X) :
    Crit (evS X v) (evQ v ψ) {p | p.1 ∈ A ∧ τ p.1 p.2} ↔ Sat τ A v ψ := by
  constructor
  · intro h
    have key : ∀ y, ∀ x₁ ∈ pre τ A v y, ∀ x₂ ∈ pre τ A v y, x₁ ∈ ψ → x₂ ∈ ψ := by
      rintro y x₁ ⟨a₁, z₁, t₁, e₁⟩ x₂ ⟨a₂, z₂, t₂, e₂⟩ m₁
      by_contra m₂
      refine h (x₁, z₁) ⟨a₁, t₁⟩ y ⟨m₁, e₁⟩ ?_
      intro w hw
      have hw : w = v z₁ := hw
      refine mem_iUnion₂.2 ⟨(x₂, z₂), ⟨⟨a₂, t₂⟩, fun q => m₂ q.1⟩, ?_⟩
      change w = v z₂
      rw [hw, e₁, e₂]
    exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ h₁ x₂ h₂, key y x₂ h₂ x₁ h₁⟩
  · rintro h ⟨x, z⟩ ⟨a, t⟩ y ⟨m, e⟩ hcov
    obtain ⟨⟨x', z'⟩, ⟨⟨a', t'⟩, n⟩, e'⟩ := mem_iUnion₂.1 (hcov (show v z ∈ evS X v (x, z) from rfl))
    have e' : v z = v z' := e'
    have e : v z = y := e
    exact n ⟨(h y x ⟨a, z, t, e⟩ x' ⟨a', z', t', e' ▸ e⟩).1 m, e' ▸ e⟩

/-! ### Derivations among the three -/

theorem factors_iff_det (S : X → Set V) (Q : X → Set Y) (𝒢 : Set (Set X)) :
    (∃ Φ : Set V → Set Y, ∀ G ∈ 𝒢, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, S x)) ↔ Det S Q 𝒢 := by
  constructor
  · rintro ⟨Φ, h⟩ G hG G' hG' e
    rw [h G hG, h G' hG', e]
  · intro h
    refine ⟨fun W => {y | ∃ G ∈ 𝒢, ⋃ x ∈ G, S x = W ∧ y ∈ ⋃ x ∈ G, Q x}, fun G hG => ?_⟩
    ext y
    constructor
    · exact fun hy => ⟨G, hG, rfl, hy⟩
    · rintro ⟨G', hG', e, hy⟩
      rwa [h G hG G' hG' e.symm]

/-- T1 gives T2: take events as indices. -/
theorem T2_of_T1 (h : T1 (X × Z) Y Y) : T2 X Z Y := by
  intro τ A v ψ
  refine Iff.trans ?_ ((h (evS X v) (evQ v ψ) {p | p.1 ∈ A ∧ τ p.1 p.2}).trans
    (crit_ev_iff_sat τ A v ψ))
  refine Iff.trans ?_ (factors_iff_det (evS X v) (evQ v ψ) {G | Adm τ A G}).symm
  simp only [Det, union_evS, union_evQ, mem_ofPred_eq]
  exact ⟨fun h G a G' b => h G G' a b, fun h G G' a b => h G a G' b⟩

/-- T3 gives T2: take every admissible history. -/
theorem T2_of_T3 (h : T3 X Z Y) : T2 X Z Y := by
  intro τ A v ψ
  refine Iff.trans ?_ (h τ A v ψ {H | Adm τ A H} (fun _ h => h) ?_)
  · exact ⟨fun h G a G' b => h G G' a b, fun h G G' a b => h G a G' b⟩
  · rintro x a z t _ rfl
    exact ⟨a, t⟩

/-- What T2 gives on every family of admissible histories. -/
theorem T3_half_of_T2 (h : T2 X Z Y) (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X)
    (𝒞 : Set (Set (X × Z))) (had : ∀ H ∈ 𝒞, Adm τ A H) (hs : Sat τ A v ψ) :
    ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, img v H = img v H' → img v (cut ψ H) = img v (cut ψ H') :=
  fun H m H' m' => (h τ A v ψ).2 hs H H' (had H m) (had H' m')

/-- T2 gives T3: agreement on single events extends to every admissible history. -/
theorem T3_of_T2 (h : T2 X Z Y) : T3 X Z Y := by
  intro τ A v ψ 𝒞 had hsing
  refine ⟨fun hd => (h τ A v ψ).1 ?_, T3_half_of_T2 h τ A v ψ 𝒞 had⟩
  have key : ∀ H H' : Set (X × Z), Adm τ A H → Adm τ A H' → img v H = img v H' →
      img v (cut ψ H) ⊆ img v (cut ψ H') := by
    rintro H H' a a' e _ ⟨p, ⟨hp, hm⟩, rfl⟩
    have : v p.2 ∈ img v H' := e ▸ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', e'⟩ := this
    have e' : v p'.2 = v p.2 := e'
    have h1 := hd {p} (hsing p.1 (a hp).1 p.2 (a hp).2) {p'} (hsing p'.1 (a' hp').1 p'.2 (a' hp').2)
      (by simp [img, e'])
    have h2 : v p.2 ∈ img v (cut ψ {p'}) := h1 ▸ ⟨p, ⟨rfl, hm⟩, rfl⟩
    obtain ⟨q, ⟨hq, hqm⟩, _⟩ := h2
    have hq : q = p' := hq
    exact ⟨p', ⟨hp', hq ▸ hqm⟩, e'⟩
  exact fun H H' a a' e => (key H H' a a' e).antisymm (key H' H a' a e.symm)

/-- The other half of T3 fails without a supply of histories. -/
theorem T3_needs_supply : ∃ (τ : Bool → Unit → Prop) (A : Set Bool) (v : Unit → Unit) (ψ : Set Bool)
    (𝒞 : Set (Set (Bool × Unit))), (∀ H ∈ 𝒞, Adm τ A H) ∧ 𝒞.Nonempty ∧
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, img v H = img v H' → img v (cut ψ H) = img v (cut ψ H')) ∧
    ¬ Sat τ A v ψ := by
  refine ⟨fun _ _ => True, univ, id, {true}, {univ}, ?_, ⟨_, rfl⟩, ?_, ?_⟩
  · exact fun _ _ _ _ => ⟨trivial, trivial⟩
  · rintro _ rfl _ rfl _; rfl
  · intro h
    have := (h () true ⟨trivial, (), trivial, rfl⟩ false ⟨trivial, (), trivial, rfl⟩).1 rfl
    exact Bool.noConfusion this

/-! ### A common theorem: the exact families on which the criterion is right -/

theorem det_of_crit {S : X → Set V} {Q : X → Set Y} {D : Set X} {𝒢 : Set (Set X)}
    (h𝒢 : ∀ G ∈ 𝒢, G ⊆ D) (h : Crit S Q D) : Det S Q 𝒢 := by
  have key : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x →
      ⋃ x ∈ G, Q x ⊆ ⋃ x ∈ G', Q x := by
    intro G hG G' hG' e y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    by_contra hn
    refine h x (h𝒢 G hG hx) y hyx fun w hw => ?_
    have hw' : w ∈ ⋃ x ∈ G', S x := e ▸ mem_iUnion₂.2 ⟨x, hx, hw⟩
    obtain ⟨x', hx', hwx'⟩ := mem_iUnion₂.1 hw'
    exact mem_iUnion₂.2 ⟨x', ⟨h𝒢 G' hG' hx', fun q => hn (mem_iUnion₂.2 ⟨x', hx', q⟩)⟩, hwx'⟩
  exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)

/-- `𝒢` separates: whenever some index outside `F` is covered by `F`, two members of `𝒢` with equal
`S`-unions differ in whether they stay inside `F`. -/
def Separates (S : X → Set V) (D : Set X) (𝒢 : Set (Set X)) : Prop :=
  ∀ F ⊆ D, (∃ x ∈ D, x ∉ F ∧ S x ⊆ ⋃ x' ∈ F, S x') →
    ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x ∧ ¬ G ⊆ F ∧ G' ⊆ F

theorem det_iff_crit_of_separates {S : X → Set V} {D : Set X} {𝒢 : Set (Set X)}
    (h𝒢 : ∀ G ∈ 𝒢, G ⊆ D) (hsep : Separates S D 𝒢) (Q : X → Set Y) :
    Det S Q 𝒢 ↔ Crit S Q D := by
  refine ⟨fun h x hx y hy hcov => ?_, det_of_crit h𝒢⟩
  obtain ⟨G, hG, G', hG', e, h1, h2⟩ :=
    hsep {x' ∈ D | y ∉ Q x'} (fun _ h => h.1) ⟨x, hx, fun q => q.2 hy, hcov⟩
  obtain ⟨g, hg, hgF⟩ := not_subset.1 h1
  have hyg : y ∈ Q g := by
    by_contra q
    exact hgF ⟨h𝒢 G hG hg, q⟩
  have : y ∈ ⋃ x ∈ G', Q x := h G hG G' hG' e ▸ mem_iUnion₂.2 ⟨g, hg, hyg⟩
  obtain ⟨g', hg', q⟩ := mem_iUnion₂.1 this
  exact (h2 hg').2 q

/-- The criterion is right for every `Q` exactly when the family separates. -/
theorem family_exact [Nonempty Y] (S : X → Set V) (D : Set X) (𝒢 : Set (Set X))
    (h𝒢 : ∀ G ∈ 𝒢, G ⊆ D) :
    (∀ Q : X → Set Y, (Det S Q 𝒢 ↔ Crit S Q D)) ↔ Separates S D 𝒢 := by
  refine ⟨fun h F hF hx => ?_, fun h Q => det_iff_crit_of_separates h𝒢 h Q⟩
  obtain ⟨x, hxD, hxF, hcov⟩ := hx
  by_contra hno
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hdet : Det S (fun x => {_y : Y | x ∉ F}) 𝒢 := by
    have key : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x →
        (⋃ x ∈ G, {_y : Y | x ∉ F}) ⊆ ⋃ x ∈ G', {_y : Y | x ∉ F} := by
      intro G hG G' hG' e y hy
      obtain ⟨g, hg, hgF⟩ := mem_iUnion₂.1 hy
      have : ¬ G' ⊆ F := fun q => hno ⟨G, hG, G', hG', e, fun r => hgF (r hg), q⟩
      obtain ⟨g', hg', q⟩ := not_subset.1 this
      exact mem_iUnion₂.2 ⟨g', hg', q⟩
    exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)
  refine (h _).1 hdet x hxD y₀ hxF fun w hw => ?_
  obtain ⟨x', hx', q⟩ := mem_iUnion₂.1 (hcov hw)
  exact mem_iUnion₂.2 ⟨x', ⟨hF hx', fun r => r hx'⟩, q⟩

/-- T1 is the case of all subsets of `D`. -/
theorem T1_from_family : T1 X V Y := by
  intro S Q D
  refine (factors_iff_det S Q {G | G ⊆ D}).trans
    (det_iff_crit_of_separates (fun _ h => h) ?_ Q)
  rintro F hF ⟨x, hx, hxF, hcov⟩
  refine ⟨insert x F, insert_subset hx hF, F, hF, ?_, fun q => hxF (q (mem_insert _ _)), subset_rfl⟩
  rw [biUnion_insert]
  exact union_eq_right.2 hcov

/-- Singletons separate when readings are nonempty and any two are equal or disjoint. -/
theorem separates_of_singletons {S : X → Set V} {D : Set X} {𝒢 : Set (Set X)}
    (hne : ∀ x ∈ D, (S x).Nonempty)
    (hpart : ∀ x ∈ D, ∀ x' ∈ D, (S x ∩ S x').Nonempty → S x = S x')
    (hsing : ∀ x ∈ D, {x} ∈ 𝒢) : Separates S D 𝒢 := by
  rintro F hF ⟨x, hx, hxF, hcov⟩
  obtain ⟨w, hw⟩ := hne x hx
  obtain ⟨x', hx', hw'⟩ := mem_iUnion₂.1 (hcov hw)
  refine ⟨{x}, hsing x hx, {x'}, hsing x' (hF hx'), ?_, fun q => hxF (q rfl), ?_⟩
  · simpa using hpart x hx x' (hF hx') ⟨w, hw, hw'⟩
  · rintro _ rfl; exact hx'

/-- T3 is the case of events with point readings and a family containing the singletons. -/
theorem T3_from_family : T3 X Z Y := by
  intro τ A v ψ 𝒞 had hsing
  refine Iff.trans ?_ ((det_iff_crit_of_separates (S := evS X v)
    (D := {p | p.1 ∈ A ∧ τ p.1 p.2}) (𝒢 := 𝒞) had ?_ (evQ v ψ)).trans (crit_ev_iff_sat τ A v ψ))
  · simp only [Det, union_evS, union_evQ]
  · refine separates_of_singletons (fun p _ => ⟨v p.2, rfl⟩) ?_ (fun p hp => hsing p.1 hp.1 p.2 hp.2)
    rintro p _ q _ ⟨w, h1, h2⟩
    have h1 : w = v p.2 := h1
    have h2 : w = v q.2 := h2
    simp only [evS, ← h1, ← h2]

/-- Finite subsets separate when every reading is finite. -/
theorem separates_of_finite {S : X → Set V} {D : Set X} (hfin : ∀ x ∈ D, (S x).Finite) :
    Separates S D {G | G ⊆ D ∧ G.Finite} := by
  rintro F hF ⟨x, hx, hxF, hcov⟩
  have : Nonempty X := ⟨x⟩
  have hc : ∀ w ∈ S x, ∃ f, f ∈ F ∧ w ∈ S f := fun w hw => by
    simpa using hcov hw
  choose! f hf using hc
  have hsub : f '' S x ⊆ F := by rintro _ ⟨w, hw, rfl⟩; exact (hf w hw).1
  have hfi : (f '' S x).Finite := (hfin x hx).image f
  refine ⟨insert x (f '' S x), ⟨insert_subset hx (hsub.trans hF), hfi.insert x⟩, f '' S x,
    ⟨hsub.trans hF, hfi⟩, ?_, fun q => hxF (q (mem_insert _ _)), hsub⟩
  rw [biUnion_insert]
  exact union_eq_right.2 fun w hw => mem_iUnion₂.2 ⟨f w, ⟨w, hw, rfl⟩, (hf w hw).2⟩

/-! ### What T2 and T3 do not reach in T1 -/

/-- T2 recovers T1 when every reading is a single point. -/
theorem T1_point_of_T2 (h : T2 X V V) (s : X → V) (Q : X → Set Y) (D : Set X) :
    (∃ Φ : Set V → Set Y, ∀ G ⊆ D, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, {s x})) ↔
      Crit (fun x => {s x}) Q D := by
  have hT := fun y => h (fun x w => s x = w) D id {x | y ∈ Q x}
  refine (factors_iff_det (fun x => {s x}) Q {G | G ⊆ D}).trans ⟨fun hd => ?_, fun hc => ?_⟩
  · intro x hx y hy hcov
    obtain ⟨x', ⟨hx', hn⟩, e⟩ := mem_iUnion₂.1 (hcov rfl)
    have e : s x = s x' := e
    refine hn (((hT y).1 ?_ (s x) x ⟨hx, _, rfl, rfl⟩ x' ⟨hx', _, rfl, e.symm⟩).1 hy)
    have key : ∀ H H' : Set (X × V), Adm (fun x w => s x = w) D H →
        Adm (fun x w => s x = w) D H' → img id H = img id H' →
        img id (cut {x | y ∈ Q x} H) ⊆ img id (cut {x | y ∈ Q x} H') := by
      rintro H H' a a' e _ ⟨p, ⟨hp, hq⟩, rfl⟩
      have : id p.2 ∈ img id H' := e ▸ ⟨p, hp, rfl⟩
      obtain ⟨p', hp', e'⟩ := this
      have e' : p'.2 = p.2 := e'
      refine ⟨p', ⟨hp', ?_⟩, e'⟩
      have hs : s p.1 = s p'.1 := (a hp).2.trans (e'.symm.trans (a' hp').2.symm)
      have hQ := hd {p.1} (singleton_subset_iff.2 (a hp).1) {p'.1}
        (singleton_subset_iff.2 (a' hp').1) (by simp [hs])
      simp only [mem_singleton_iff, iUnion_iUnion_eq_left] at hQ
      change y ∈ Q p'.1
      rw [← hQ]
      exact hq
    exact fun H H' a a' e => (key H H' a a' e).antisymm (key H' H a' a e.symm)
  · exact det_of_crit (fun _ h => h) hc

/-- For readings that are sets, the T2 criterion on incidences is sufficient. -/
theorem crit_of_sat (S : X → Set V) (Q : X → Set Y) (D : Set X) (hne : ∀ x ∈ D, (S x).Nonempty)
    (h : ∀ y, Sat (fun x w => w ∈ S x) D (id : V → V) {x | y ∈ Q x}) : Crit S Q D := by
  intro x hx y hy hcov
  obtain ⟨w, hw⟩ := hne x hx
  obtain ⟨x', ⟨hx', hn⟩, hw'⟩ := mem_iUnion₂.1 (hcov hw)
  exact hn ((h y w x ⟨hx, w, hw, rfl⟩ x' ⟨hx', w, hw', rfl⟩).1 hy)

/-- Index 0 reads both values, 1 reads `true`, 2 reads `false`. -/
def S₃ : Fin 3 → Set Bool := fun i => {b | i = 0 ∨ (i = 1 ∧ b = true) ∨ (i = 2 ∧ b = false)}
def Q₃ : Fin 3 → Set Unit := fun i => {_u | i = 0}

/-- It is not necessary: here T1 answers yes and the incidence criterion no. -/
theorem sat_not_necessary : Crit S₃ Q₃ {0, 1} ∧
    ¬ Sat (fun x w => w ∈ S₃ x) {0, 1} (id : Bool → Bool) {x | () ∈ Q₃ x} := by
  constructor
  · rintro x hx y hy hcov
    have hy : x = 0 := hy
    obtain ⟨x', ⟨hx', hn⟩, e⟩ := mem_iUnion₂.1 (hcov (show false ∈ S₃ x from Or.inl hy))
    have hn : ¬ x' = 0 := hn
    rcases hx' with r | r
    · exact hn r
    · have r : x' = 1 := r
      subst r
      simp [S₃] at e
  · intro h
    have := (h true 0 ⟨Or.inl rfl, true, Or.inl rfl, rfl⟩
      1 ⟨Or.inr rfl, true, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩).1 rfl
    exact absurd this (by simp [Q₃])

theorem not_crit₃ : ¬ Crit S₃ Q₃ univ := by
  intro h
  refine h 0 trivial () rfl fun w _ => ?_
  cases w
  · exact mem_iUnion₂.2 ⟨2, ⟨trivial, by simp [Q₃]⟩, by simp [S₃]⟩
  · exact mem_iUnion₂.2 ⟨1, ⟨trivial, by simp [Q₃]⟩, by simp [S₃]⟩

/-- T3's singleton hypothesis does not transfer to set-valued readings. -/
theorem singletons_insufficient : Det S₃ Q₃ {G | ∃ i, G = {i}} ∧ ¬ Crit S₃ Q₃ univ := by
  refine ⟨?_, not_crit₃⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left] at h ⊢
  have ht := Set.ext_iff.1 h true
  have hf := Set.ext_iff.1 h false
  have : i = j := by
    revert ht hf
    fin_cases i <;> fin_cases j <;> simp [S₃]
  rw [this]

/-- T1's criterion is not decided by pairs of indices. -/
theorem crit_not_pairwise : (∀ i j, Crit S₃ Q₃ {i, j}) ∧ ¬ Crit S₃ Q₃ univ := by
  refine ⟨?_, not_crit₃⟩
  intro i j x hx y hy hcov
  have hy : x = 0 := hy
  obtain ⟨a, ⟨ha, hna⟩, ea⟩ := mem_iUnion₂.1 (hcov (show true ∈ S₃ x from Or.inl hy))
  obtain ⟨b, ⟨hb, hnb⟩, eb⟩ := mem_iUnion₂.1 (hcov (show false ∈ S₃ x from Or.inl hy))
  have hna : ¬ a = 0 := hna
  have hnb : ¬ b = 0 := hnb
  have ea : a = 1 := by simpa [S₃, hna] using ea
  have eb : b = 2 := by simpa [S₃, hnb] using eb
  simp only [mem_insert_iff, mem_singleton_iff] at hx ha hb
  subst hy ea eb
  omega

/-- The T2 criterion is decided by pairs. -/
theorem sat_pairwise (τ : X → Z → Prop) (A : Set X) (v : Z → Y) (ψ : Set X) :
    Sat τ A v ψ ↔ ∀ a ∈ A, ∀ b ∈ A, Sat τ {a, b} v ψ := by
  constructor
  · intro h a ha b hb y x₁ h₁ x₂ h₂
    have hs : ({a, b} : Set X) ⊆ A := insert_subset ha (singleton_subset_iff.2 hb)
    exact h y x₁ ⟨hs h₁.1, h₁.2⟩ x₂ ⟨hs h₂.1, h₂.2⟩
  · intro h y x₁ h₁ x₂ h₂
    exact h x₁ h₁.1 x₂ h₂.1 y x₁ ⟨Or.inl rfl, h₁.2⟩ x₂ ⟨Or.inr rfl, h₂.2⟩

/-- Hence no choice of T2 data on the same indices has T1's criterion for its own on every domain. -/
theorem no_index_preserving_T2 {Z : Type u₄} {Y : Type u₃} :
    ¬ ∃ (τ : Fin 3 → Z → Prop) (v : Z → Y) (ψ : Set (Fin 3)),
      ∀ D, Crit S₃ Q₃ D ↔ Sat τ D v ψ := by
  rintro ⟨τ, v, ψ, h⟩
  exact crit_not_pairwise.2 ((h univ).2 ((sat_pairwise τ univ v ψ).2
    fun a _ b _ => (h {a, b}).1 (crit_not_pairwise.1 a b)))

/-- With an infinite reading, finite histories do not suffice either. -/
theorem finite_insufficient :
    let S : Option ℕ → Set ℕ := fun o => {n | o = none ∨ o = some n}
    let Q : Option ℕ → Set Unit := fun o => {_u | o = none}
    Det S Q {G | G.Finite} ∧ ¬ Crit S Q univ := by
  intro S Q
  constructor
  · have key : ∀ G G' : Set (Option ℕ), G'.Finite → ⋃ x ∈ G, S x = ⋃ x ∈ G', S x →
        ⋃ x ∈ G, Q x ⊆ ⋃ x ∈ G', Q x := by
      intro G G' hG' e y hy
      obtain ⟨g, hg, r⟩ := mem_iUnion₂.1 hy
      have r : g = none := r
      subst r
      by_contra hn
      have hnone : none ∉ G' := fun q => hn (mem_iUnion₂.2 ⟨none, q, rfl⟩)
      have hall : ∀ n : ℕ, some n ∈ G' := by
        intro n
        have : n ∈ ⋃ x ∈ G', S x := e ▸ mem_iUnion₂.2 ⟨none, hg, Or.inl rfl⟩
        obtain ⟨x, hx, q⟩ := mem_iUnion₂.1 this
        rcases q with q | q
        · exact absurd (q ▸ hx) hnone
        · exact q ▸ hx
      exact Set.infinite_range_of_injective (Option.some_injective ℕ)
        (hG'.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
    exact fun G hG G' hG' e => (key G G' hG' e).antisymm (key G' G hG e.symm)
  · intro h
    exact h none trivial () rfl fun n _ =>
      mem_iUnion₂.2 ⟨some n, ⟨trivial, fun q => Option.some_ne_none n q⟩, Or.inr rfl⟩

end ThreeStatements
