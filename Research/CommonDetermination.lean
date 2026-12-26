import CascadeMemory.Histories.Records.UnionSummaries

set_option autoImplicit false

namespace Research.CommonDetermination

open Set Cascade.Histories.Records

variable {I V W X Y Z : Type*}

/-- Whenever `E` covers the contribution of a member outside it, the class has two families with the same union, one
inside `E` and one not. -/
def Rich (S : I → Set V) (D : Set I) (𝒞 : Set (Set I)) : Prop :=
  ∀ E ⊆ D, ∀ x ∈ D, x ∉ E → S x ⊆ ⋃ i ∈ E, S i →
    ∃ G ∈ 𝒞, ∃ G' ∈ 𝒞, ¬ G ⊆ E ∧ G' ⊆ E ∧ ⋃ i ∈ G, S i = ⋃ i ∈ G', S i

theorem determines_on_iff (S : I → Set V) (Q : I → Set W) (D : Set I) {𝒞 : Set (Set I)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) (hr : Rich S D 𝒞) :
    (∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ i ∈ G, S i = ⋃ i ∈ G', S i → ⋃ i ∈ G, Q i = ⋃ i ∈ G', Q i) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  constructor
  · intro h x hx y hy hS
    obtain ⟨G, hG, G', hG', hn, hE, e⟩ :=
      hr {x' ∈ D | y ∉ Q x'} (sep_subset _ _) x hx (fun hx' => hx'.2 hy) hS
    obtain ⟨x'', hx'', hn''⟩ := not_subset.1 hn
    have hy'' : y ∈ Q x'' := by_contra fun hq => hn'' ⟨h𝒞 G hG hx'', hq⟩
    have hy' : y ∈ ⋃ i ∈ G', Q i := (h G hG G' hG' e).subset (mem_biUnion hx'' hy'')
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy'
    exact (hE hi).2 hyi
  · intro h
    have key : ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ i ∈ G, S i = ⋃ i ∈ G', S i → ⋃ i ∈ G, Q i ⊆ ⋃ i ∈ G', Q i := by
      intro G hG G' hG' e
      refine iUnion₂_subset fun x hx y hy => ?_
      by_contra hn
      simp only [mem_iUnion, not_exists] at hn
      exact h x (h𝒞 G hG hx) y hy (((subset_biUnion_of_mem (u := S) hx).trans e.subset).trans
        (biUnion_subset_biUnion_left fun x' hx' => ⟨h𝒞 G' hG' hx', hn x' hx'⟩))
    exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)

/-- `Rich` is exactly what the criterion needs if it is to hold for every question. -/
theorem rich_of_criterion (S : I → Set V) (D : Set I) {𝒞 : Set (Set I)}
    (hiff : ∀ Q : I → Set Unit,
      (∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ i ∈ G, S i = ⋃ i ∈ G', S i → ⋃ i ∈ G, Q i = ⋃ i ∈ G', Q i) ↔
        ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x') : Rich S D 𝒞 := by
  classical
  intro E hE x hx hxE hS
  let Q : I → Set Unit := fun i => {_u | i ∉ E}
  have hnot : ¬ ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := fun h =>
    h x hx () hxE (hS.trans (biUnion_subset_biUnion_left fun i hi => ⟨hE hi, fun hq => hq hi⟩))
  have hc := mt (hiff Q).1 hnot
  push_neg at hc
  obtain ⟨G, hG, G', hG', e, hne⟩ := hc
  have hm : ∀ H : Set I, (⋃ i ∈ H, Q i) = {_u | ¬ H ⊆ E} := fun H => by
    ext u; simp [Q, not_subset]
  rw [hm, hm] at hne
  by_cases h1 : G ⊆ E <;> by_cases h2 : G' ⊆ E
  · exact absurd (by simp [h1, h2]) hne
  · exact ⟨G', hG', G, hG, h2, h1, e.symm⟩
  · exact ⟨G, hG, G', hG', h1, h2, e⟩
  · exact absurd (by simp [h1, h2]) hne

theorem rich_powerset (S : I → Set V) (D : Set I) : Rich S D {G | G ⊆ D} := by
  intro E hE x hx hxE hS
  exact ⟨insert x E, insert_subset hx hE, E, hE, fun h => hxE (h (mem_insert x E)), Subset.rfl, by
    rw [biUnion_insert, union_eq_right.2 hS]⟩

theorem rich_of_singletons (s : I → V) (D : Set I) {𝒞 : Set (Set I)} (h₁ : ∀ x ∈ D, {x} ∈ 𝒞) :
    Rich (fun i => {s i}) D 𝒞 := by
  intro E hE x hx hxE hS
  obtain ⟨x', hx', e⟩ := mem_iUnion₂.1 (hS (mem_singleton (s x)))
  have e' : s x = s x' := e
  exact ⟨{x}, h₁ x hx, {x'}, h₁ x' (hE hx'), fun h => hxE (h rfl), singleton_subset_iff.2 hx', by
    simp [e']⟩

/-- Containing the single members is not necessary: with no two members alike, even the empty class is rich. -/
theorem rich_empty_of_injective (s : I → V) (hs : Function.Injective s) (D : Set I) :
    Rich (fun i => {s i}) D ∅ := by
  intro E _ x _ hxE hS
  obtain ⟨x', hx', e⟩ := mem_iUnion₂.1 (hS (mem_singleton (s x)))
  have e' : s x = s x' := e
  exact absurd (hs e' ▸ hx') hxE

/-! ## The three results -/

theorem iUnion_determines_iff' (S : X → Set V) (Q : X → Set Y) (D : Set X) :
    (∃ Φ : Set V → Set Y, ∀ G ⊆ D, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, S x)) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  rw [exists_factor_iff (· ⊆ D) (fun G => ⋃ x ∈ G, Q x) fun G => ⋃ x ∈ G, S x,
    ← determines_on_iff S Q D (𝒞 := {G | G ⊆ D}) (fun _ h => h) (rich_powerset S D)]
  exact ⟨fun h G hG G' hG' => h G G' hG hG', fun h G G' hG hG' => h G hG G' hG'⟩

/-- The question asked by admitting `ψ`. -/
def ask (v : Z → Y) (ψ : Set X) (p : X × Z) : Set Y := {y | y = v p.2 ∧ p.1 ∈ ψ}

theorem R_eq (v : Z → Y) (H : Set (X × Z)) : R v H = ⋃ p ∈ H, {v p.2} := by
  ext y; simp only [R, mem_image, mem_iUnion, mem_singleton_iff, exists_prop, eq_comm]

theorem R_adm_eq (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) : R v (adm ψ H) = ⋃ p ∈ H, ask v ψ p := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hψ⟩, rfl⟩
    exact mem_biUnion hp ⟨rfl, hψ⟩
  · intro h
    obtain ⟨p, hp, rfl, hψ⟩ := mem_iUnion₂.1 h
    exact ⟨p, ⟨hp, hψ⟩, rfl⟩

theorem criterion_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ p ∈ {p : X × Z | p.1 ∈ A₀ ∧ τ p.1 p.2}, ∀ y ∈ ask v ψ p,
        ¬ ({v p.2} : Set Y) ⊆ ⋃ p' ∈ {p' ∈ {p : X × Z | p.1 ∈ A₀ ∧ τ p.1 p.2} | y ∉ ask v ψ p'}, {v p'.2}) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · intro h
    have key : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, x₁ ∈ ψ → x₂ ∈ ψ := by
      rintro y x₁ ⟨hx₁, z₁, ht₁, rfl⟩ x₂ ⟨hx₂, z₂, ht₂, hz⟩ hψ
      by_contra hn
      refine h (x₁, z₁) ⟨hx₁, ht₁⟩ (v z₁) ⟨rfl, hψ⟩ (singleton_subset_iff.2 (mem_iUnion₂.2 ?_))
      exact ⟨(x₂, z₂), ⟨⟨hx₂, ht₂⟩, fun hq => hn hq.2⟩, hz.symm⟩
    exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ h₁ x₂ h₂, key y x₂ h₂ x₁ h₁⟩
  · rintro h p hp y ⟨rfl, hψ⟩ hS
    obtain ⟨p', ⟨hp', hn⟩, e⟩ := mem_iUnion₂.1 (hS (mem_singleton _))
    have e' : v p.2 = v p'.2 := e
    exact hn ⟨e', (h _ p.1 ⟨hp.1, p.2, hp.2, rfl⟩ p'.1 ⟨hp'.1, p'.2, hp'.2, e'.symm⟩).1 hψ⟩

/-- The reading criterion on every rich class of admissible attributions. -/
theorem reading_congr_iff_of_rich (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (hr : Rich (fun p : X × Z => {v p.2}) {p | p.1 ∈ A₀ ∧ τ p.1 p.2} 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← criterion_iff, ← determines_on_iff (fun p : X × Z => {v p.2}) (ask v ψ) _ h𝒞 hr]
  simp only [R_adm_eq v ψ]
  simp only [R_eq v]

theorem reading_congr_iff_of_singletons' (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  reading_congr_iff_of_rich τ A₀ v ψ h𝒞
    (rich_of_singletons (fun p : X × Z => v p.2) _ fun p hp => h₁ p.1 hp.1 p.2 hp.2)

theorem reading_congr_iff' (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Admissible τ A₀ H → Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  rw [← reading_congr_iff_of_rich τ A₀ v ψ (𝒞 := {H | H ⊆ {p | p.1 ∈ A₀ ∧ τ p.1 p.2}}) (fun _ h => h)
    (rich_powerset _ _)]
  exact ⟨fun h H hH H' hH' => h H H' hH hH', fun h H H' hH hH' => h H hH H' hH'⟩

end Research.CommonDetermination
