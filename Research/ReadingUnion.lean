import CascadeMemory.Histories.Records.UnionSummaries

set_option autoImplicit false
namespace Research.ReadingUnion
open Set Cascade.Histories.Records

variable {X V Y Z : Type*}

/-! ## The two readings as unions over the attributed pairs -/

theorem reading_eq_iUnion (v : Z → Y) (H : Set (X × Z)) : R v H = ⋃ p ∈ H, {v p.2} := by
  ext y
  simp only [R, mem_image, mem_iUnion, mem_singleton_iff, exists_prop, eq_comm]

theorem reading_adm_eq_iUnion (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    R v (adm ψ H) = ⋃ p ∈ H, {y | y = v p.2 ∧ p.1 ∈ ψ} := by
  ext y
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨hp, hψ⟩, rfl⟩
    exact ⟨p, hp, rfl, hψ⟩
  · rintro ⟨p, hp, rfl, hψ⟩
    exact ⟨p, ⟨hp, hψ⟩, rfl⟩

/-- For pairs, a contribution can be hidden exactly when two admissible pasts of one reading differ on the ground. -/
theorem covering_iff_constant (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ p ∈ {p : X × Z | p.1 ∈ A₀ ∧ τ p.1 p.2}, ∀ y ∈ {y | y = v p.2 ∧ p.1 ∈ ψ},
        ¬ ({v p.2} : Set Y) ⊆
          ⋃ q ∈ {q ∈ {p : X × Z | p.1 ∈ A₀ ∧ τ p.1 p.2} | y ∉ {y | y = v q.2 ∧ q.1 ∈ ψ}}, {v q.2}) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · intro h
    have key : ∀ y x₁ x₂, x₁ ∈ P τ A₀ v y → x₂ ∈ P τ A₀ v y → x₁ ∈ ψ → x₂ ∈ ψ := by
      rintro y x₁ x₂ ⟨hx₁, z₁, t₁, rfl⟩ ⟨hx₂, z₂, t₂, e⟩ hψ
      by_contra hn
      refine h (x₁, z₁) ⟨hx₁, t₁⟩ (v z₁) ⟨rfl, hψ⟩ (singleton_subset_iff.2 ?_)
      exact mem_iUnion₂.2 ⟨(x₂, z₂), ⟨⟨hx₂, t₂⟩, fun hc => hn hc.2⟩, e.symm⟩
    exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ x₂ h₁ h₂, key y x₂ x₁ h₂ h₁⟩
  · rintro h ⟨x, z⟩ ⟨hx, t⟩ y ⟨rfl, hψ⟩ hS
    obtain ⟨⟨x', z'⟩, ⟨⟨hx', t'⟩, hn⟩, e⟩ := mem_iUnion₂.1 (hS rfl)
    exact hn ⟨e, (h _ x ⟨hx, z, t, rfl⟩ x' ⟨hx', z', t', Eq.symm e⟩).1 hψ⟩

/-! ## Genuine reuse -/

theorem reading_from_union (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Admissible τ A₀ H → Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← covering_iff_constant, ← iUnion_determines_iff,
    exists_factor_iff (· ⊆ {p : X × Z | p.1 ∈ A₀ ∧ τ p.1 p.2})]
  simp only [reading_adm_eq_iUnion]
  simp only [reading_eq_iUnion]
  rfl

/-! ## The exceptional case: a class that need not hold every subfamily -/

/-- It is enough that the class exhibits each contribution that can be hidden. -/
theorem congr_iff_of_exhibits (S : X → Set V) (Q : X → Set Y) (D : Set X) {𝒞 : Set (Set X)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D)
    (hex : ∀ x ∈ D, ∀ y ∈ Q x, S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' →
      ∃ G ∈ 𝒞, ∃ G' ∈ 𝒞, x ∈ G ∧ (∀ x' ∈ G', y ∉ Q x') ∧ ⋃ x ∈ G, S x = ⋃ x ∈ G', S x) :
    (∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  constructor
  · intro h x hx y hy hS
    obtain ⟨G, hG, G', hG', hxG, hn, e⟩ := hex x hx y hy hS
    have hm : y ∈ ⋃ x ∈ G', Q x := h G hG G' hG' e ▸ mem_iUnion₂.2 ⟨x, hxG, hy⟩
    obtain ⟨x', hx', hy'⟩ := mem_iUnion₂.1 hm
    exact hn x' hx' hy'
  · intro h G hG G' hG' e
    exact (exists_factor_iff (· ⊆ D) (fun G => ⋃ x ∈ G, Q x) fun G => ⋃ x ∈ G, S x).1
      ((iUnion_determines_iff S Q D).2 h) G G' (h𝒞 G hG) (h𝒞 G' hG') e

theorem singletons_from_exhibits (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H) (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← covering_iff_constant, ← congr_iff_of_exhibits (fun p : X × Z => ({v p.2} : Set Y))
    (fun p => {y | y = v p.2 ∧ p.1 ∈ ψ}) {p | p.1 ∈ A₀ ∧ τ p.1 p.2} h𝒞 ?_]
  · simp only [reading_adm_eq_iUnion]
    simp only [reading_eq_iUnion]
  · rintro ⟨x, z⟩ ⟨hx, t⟩ y ⟨rfl, hψ⟩ hS
    obtain ⟨⟨x', z'⟩, ⟨⟨hx', t'⟩, hn⟩, e⟩ := mem_iUnion₂.1 (hS rfl)
    refine ⟨{(x, z)}, h₁ x hx z t, {(x', z')}, h₁ x' hx' z' t', rfl, ?_, ?_⟩
    · rintro _ rfl
      exact hn
    · rw [biUnion_singleton, biUnion_singleton]
      exact congrArg _ e

/-! ## The misleading proposal and its refutation -/

/-- The proposal: a class of subfamilies that contains the single members already gives the covering criterion. -/
def SingletonsSuffice : Prop :=
  ∀ (X V Y : Type) (S : X → Set V) (Q : X → Set Y) (D : Set X) (𝒞 : Set (Set X)),
    (∀ G ∈ 𝒞, G ⊆ D) → (∀ x ∈ D, {x} ∈ 𝒞) →
      ((∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x) ↔
        ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x')

theorem not_singletonsSuffice : ¬ SingletonsSuffice := by
  intro h
  let S : Fin 3 → Set Bool := fun i => {b | i = 0 ∨ (i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true)}
  let Q : Fin 3 → Set Unit := fun i => {_u | i = 0}
  have hdec : ∀ i j : Fin 3, (∀ b : Bool, (i = 0 ∨ (i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true)) ↔
      (j = 0 ∨ (j = 1 ∧ b = false) ∨ (j = 2 ∧ b = true))) → i = j := by decide
  have hinj : ∀ i j, S i = S j → i = j := fun i j e => hdec i j fun b => Set.ext_iff.1 e b
  refine (h (Fin 3) Bool Unit S Q univ (range fun i => {i}) (fun _ _ => subset_univ _)
    (fun i _ => ⟨i, rfl⟩)).1 ?_ 0 trivial () rfl ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    simp only [biUnion_singleton] at e ⊢
    rw [hinj i j e]
  · intro b _
    cases b
    · exact mem_iUnion₂.2 ⟨1, ⟨trivial, show ¬ (1 : Fin 3) = 0 by decide⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact mem_iUnion₂.2 ⟨2, ⟨trivial, show ¬ (2 : Fin 3) = 0 by decide⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-! ## The proposal's surviving scope -/

/-- When every kept contribution is a single value, the single members suffice, whatever is asked. -/
theorem singletons_suffice_of_single_values (s : X → V) (Q : X → Set Y) (D : Set X) {𝒞 : Set (Set X)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) (h₁ : ∀ x ∈ D, {x} ∈ 𝒞) :
    (∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, {s x} = ⋃ x ∈ G', ({s x} : Set V) → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x) ↔
      ∀ x ∈ D, ∀ x' ∈ D, s x = s x' → Q x = Q x' := by
  constructor
  · intro h x hx x' hx' e
    simpa only [biUnion_singleton] using h _ (h₁ x hx) _ (h₁ x' hx') (by simp only [biUnion_singleton, e])
  · intro h G hG G' hG' e
    have key : ∀ G G' : Set X, G ⊆ D → G' ⊆ D → ⋃ x ∈ G, {s x} = ⋃ x ∈ G', ({s x} : Set V) →
        ⋃ x ∈ G, Q x ⊆ ⋃ x ∈ G', Q x := by
      intro G G' hG hG' e
      refine iUnion₂_subset fun x hx y hy => ?_
      obtain ⟨x', hx', e'⟩ := mem_iUnion₂.1 (e.subset (mem_iUnion₂.2 ⟨x, hx, rfl⟩))
      exact mem_iUnion₂.2 ⟨x', hx', h x (hG hx) x' (hG' hx') e' ▸ hy⟩
    exact (key G G' (h𝒞 G hG) (h𝒞 G' hG') e).antisymm (key G' G (h𝒞 G' hG') (h𝒞 G hG) e.symm)

end Research.ReadingUnion
