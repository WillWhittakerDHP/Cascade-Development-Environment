import CascadeMemory.Histories.Records.UnionSummaries

set_option autoImplicit false

namespace CE43Critic

open Set Cascade.Histories.Records

variable {X V Y Z : Type*}

def Rich (S : X → Set V) (D : Set X) (𝒞 : Set (Set X)) : Prop :=
  ∀ B ⊆ D, ∀ x ∈ D, x ∉ B → S x ⊆ ⋃ b ∈ B, S b →
    ∃ G ∈ 𝒞, ∃ G' ∈ 𝒞, ¬ G ⊆ B ∧ G' ⊆ B ∧ ⋃ x ∈ G, S x = ⋃ x ∈ G', S x

/-- The right-hand side of `iUnion_determines_iff`. -/
def Crit (S : X → Set V) (Q : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x'

def Cong (S : X → Set V) (Q : X → Set Y) (𝒞 : Set (Set X)) : Prop :=
  ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x

/-! ## (a) -/

theorem cong_of_crit {S : X → Set V} {Q : X → Set Y} {D : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) (h : Crit S Q D) : Cong S Q 𝒞 := by
  obtain ⟨Φ, hΦ⟩ := (iUnion_determines_iff S Q D).2 h
  intro G hG G' hG' e
  rw [hΦ G (h𝒞 G hG), hΦ G' (h𝒞 G' hG'), e]

theorem crit_of_cong {S : X → Set V} {Q : X → Set Y} {D : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) (hR : Rich S D 𝒞) (hc : Cong S Q 𝒞) : Crit S Q D := by
  intro x hx y hy hS
  obtain ⟨G, hG, G', hG', hn, hs, e⟩ :=
    hR {x' ∈ D | y ∉ Q x'} (sep_subset _ _) x hx (fun h => h.2 hy) hS
  obtain ⟨g, hg, hgB⟩ := not_subset.1 hn
  have hyg : y ∈ Q g := by
    by_contra h
    exact hgB ⟨h𝒞 G hG hg, h⟩
  have h2 : y ∈ ⋃ x ∈ G', Q x := (hc G hG G' hG' e).subset (mem_biUnion hg hyg)
  simp only [mem_iUnion] at h2
  obtain ⟨g', hg', h⟩ := h2
  exact (hs hg').2 h

theorem rich_of_forall [Nonempty Y] {S : X → Set V} {D : Set X} {𝒞 : Set (Set X)}
    (h : ∀ Q : X → Set Y, Cong S Q 𝒞 → Crit S Q D) : Rich S D 𝒞 := by
  intro B hB x hx hxB hS
  obtain ⟨y0⟩ := ‹Nonempty Y›
  let Q : X → Set Y := fun z => {y | y = y0 ∧ z ∉ B}
  have hQ : ∀ (G : Set X) (y : Y), y ∈ ⋃ z ∈ G, Q z ↔ y = y0 ∧ ¬ G ⊆ B := by
    intro G y
    simp only [Q, mem_iUnion, mem_setOf_eq, not_subset]
    constructor
    · rintro ⟨z, hz, hy, hzB⟩; exact ⟨hy, z, hz, hzB⟩
    · rintro ⟨hy, z, hz, hzB⟩; exact ⟨z, hz, hy, hzB⟩
  by_contra hne
  have hc : Cong S Q 𝒞 := by
    intro G hG G' hG' e
    have hB' : G ⊆ B ↔ G' ⊆ B := by
      constructor
      · intro hg; by_contra hg'; exact hne ⟨G', hG', G, hG, hg', hg, e.symm⟩
      · intro hg; by_contra hg'; exact hne ⟨G, hG, G', hG', hg', hg, e⟩
    ext y
    rw [hQ, hQ, hB']
  exact h Q hc x hx y0 ⟨rfl, hxB⟩
    (hS.trans (biUnion_subset_biUnion_left fun b hb => ⟨hB hb, fun hq => hq.2 hb⟩))

theorem part_a [Nonempty Y] {S : X → Set V} {D : Set X} {𝒞 : Set (Set X)} (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) :
    (∀ Q : X → Set Y, (Cong S Q 𝒞 ↔ Crit S Q D)) ↔ Rich S D 𝒞 :=
  ⟨fun h => rich_of_forall fun Q => (h Q).1,
   fun hR _ => ⟨crit_of_cong h𝒞 hR, cong_of_crit h𝒞⟩⟩

/-- `Nonempty Y` is needed when `Y` is fixed. -/
theorem part_a_empty :
    (∀ Q : Bool → Set Empty, (Cong (fun _ => (univ : Set Unit)) Q ∅ ↔
        Crit (fun _ => (univ : Set Unit)) Q univ)) ∧
      ¬ Rich (fun _ : Bool => (univ : Set Unit)) univ ∅ := by
  constructor
  · intro Q
    exact ⟨fun _ _ _ y => y.elim, fun _ _ hG => hG.elim⟩
  · intro h
    obtain ⟨G, hG, -⟩ := h {true} (subset_univ _) false trivial (by simp)
      (fun u _ => mem_biUnion (mem_singleton true) trivial)
    exact hG

theorem rich_powerset (S : X → Set V) (D : Set X) : Rich S D {G | G ⊆ D} := by
  intro B hB x hx hxB hS
  refine ⟨insert x B, insert_subset hx hB, B, hB, fun h => hxB (h (mem_insert _ _)), Subset.rfl, ?_⟩
  rw [biUnion_insert, union_eq_right.2 hS]

/-! ## (b) -/

def pairs (τ : X → Z → Prop) (A₀ : Set X) : Set (X × Z) := {p | p.1 ∈ A₀ ∧ τ p.1 p.2}
def Sv (v : Z → Y) : X × Z → Set Y := fun p => {v p.2}
def Qv (v : Z → Y) (ψ : Set X) : X × Z → Set Y := fun p => {y | y = v p.2 ∧ p.1 ∈ ψ}

/-- The constancy criterion. -/
def Const (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) : Prop :=
  ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)

def RCong (v : Z → Y) (ψ : Set X) (𝒞 : Set (Set (X × Z))) : Prop :=
  ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')

theorem R_eq (v : Z → Y) (H : Set (X × Z)) : R v H = ⋃ p ∈ H, Sv v p := by
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨p, hp, h.symm⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, hp, Eq.symm h⟩

theorem R_adm_eq (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    R v (adm ψ H) = ⋃ p ∈ H, Qv v ψ p := by
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, ⟨hp, hψ⟩, h⟩; exact ⟨p, hp, h.symm, hψ⟩
  · rintro ⟨p, hp, h, hψ⟩; exact ⟨p, ⟨hp, hψ⟩, h.symm⟩

theorem rcong_iff (v : Z → Y) (ψ : Set X) (𝒞 : Set (Set (X × Z))) :
    RCong v ψ 𝒞 ↔ Cong (Sv v) (Qv v ψ) 𝒞 := by
  simp only [RCong, Cong, ← R_adm_eq, ← R_eq]

theorem crit_iff_const (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    Crit (Sv v) (Qv v ψ) (pairs τ A₀) ↔ Const τ A₀ v ψ := by
  constructor
  · intro h
    have key : ∀ x₁ ∈ A₀, ∀ z₁, τ x₁ z₁ → ∀ x₂ ∈ A₀, ∀ z₂, τ x₂ z₂ → v z₁ = v z₂ →
        x₁ ∈ ψ → x₂ ∈ ψ := by
      intro x₁ hx₁ z₁ ht₁ x₂ hx₂ z₂ ht₂ hz h1
      by_contra hn
      refine h (x₁, z₁) ⟨hx₁, ht₁⟩ (v z₁) ⟨rfl, h1⟩ fun y hy => ?_
      have hy' : y = v z₁ := hy
      exact mem_biUnion (x := (x₂, z₂)) ⟨⟨hx₂, ht₂⟩, fun hq => hn hq.2⟩ (hy'.trans hz)
    rintro y x₁ ⟨hx₁, z₁, ht₁, h₁⟩ x₂ ⟨hx₂, z₂, ht₂, h₂⟩
    exact ⟨key x₁ hx₁ z₁ ht₁ x₂ hx₂ z₂ ht₂ (h₁.trans h₂.symm),
      key x₂ hx₂ z₂ ht₂ x₁ hx₁ z₁ ht₁ (h₂.trans h₁.symm)⟩
  · rintro h p hp y ⟨hy, hψ⟩ hS
    have h2 := hS (show v p.2 ∈ Sv v p from rfl)
    simp only [mem_iUnion] at h2
    obtain ⟨q, ⟨hqD, hq⟩, hv⟩ := h2
    have hv' : v p.2 = v q.2 := hv
    exact hq ⟨hy.trans hv', (h (v p.2) p.1 ⟨hp.1, p.2, hp.2, rfl⟩ q.1
      ⟨hqD.1, q.2, hqD.2, hv'.symm⟩).1 hψ⟩

/-- The half of (c) that survives: `Rich` suffices for the reading criterion. -/
theorem reading_of_rich (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H) (hR : Rich (Sv v) (pairs τ A₀) 𝒞) (ψ : Set X) :
    RCong v ψ 𝒞 ↔ Const τ A₀ v ψ := by
  rw [rcong_iff, ← crit_iff_const]
  exact ⟨crit_of_cong h𝒞 hR, cong_of_crit h𝒞⟩

theorem rich_of_singletons (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) : Rich (Sv v) (pairs τ A₀) 𝒞 := by
  intro B hB p hp hpB hS
  have h2 := hS (show v p.2 ∈ Sv v p from rfl)
  simp only [mem_iUnion] at h2
  obtain ⟨q, hq, hv⟩ := h2
  have hv' : v p.2 = v q.2 := hv
  refine ⟨{p}, h₁ p.1 hp.1 p.2 hp.2, {q}, h₁ q.1 (hB hq).1 q.2 (hB hq).2,
    fun h => hpB (h rfl), singleton_subset_iff.2 hq, ?_⟩
  simp [Sv, hv']

/-- The statement of `reading_congr_iff_of_singletons`, from the union criterion. -/
theorem of_singletons_rederived (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  reading_of_rich τ A₀ v h𝒞 (rich_of_singletons τ A₀ v h₁) ψ

/-- The statement of `reading_congr_iff`, from `𝒞 = 𝒫 D`. -/
theorem reading_congr_rederived (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Admissible τ A₀ H → Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) :=
  Iff.trans ⟨fun h H hH H' hH' => h H H' hH hH', fun h H H' hH hH' => h H hH H' hH'⟩
    (reading_of_rich τ A₀ v (𝒞 := {H | H ⊆ pairs τ A₀}) (fun _ h => h) (rich_powerset _ _) ψ)

/-! ## (c): `Rich` is not necessary -/

/-- Two continuations of one past with the same reading: no ground on the past separates them. -/
theorem c_fails_same_past :
    let τ : Unit → Bool → Prop := fun _ _ => True
    let v : Bool → Unit := fun _ => ()
    let 𝒞 : Set (Set (Unit × Bool)) := {{((), false)}}
    (∀ H ∈ 𝒞, Admissible τ univ H) ∧ (∀ ψ, RCong v ψ 𝒞 ↔ Const τ univ v ψ) ∧
      ¬ Rich (Sv v) (pairs τ univ) 𝒞 := by
  intro τ v 𝒞
  refine ⟨fun H _ p _ => ⟨trivial, trivial⟩, fun ψ => ⟨fun _ _ _ _ _ _ => Iff.rfl, ?_⟩, ?_⟩
  · intro _ H hH H' hH' _
    rw [mem_singleton_iff.1 hH, mem_singleton_iff.1 hH']
  · intro h
    obtain ⟨-, -, G', hG', -, hs, -⟩ := h {((), true)} (fun _ _ => ⟨trivial, trivial⟩) ((), false)
      ⟨trivial, trivial⟩ (by simp) (fun u _ => mem_biUnion (mem_singleton ((), true)) (show u = () from rfl))
    rw [mem_singleton_iff.1 hG'] at hs
    have := hs (mem_singleton _)
    simp at this

/-- The class of `c_fails_same_past` is closed under cutting to one reading. -/
theorem same_past_cut : ∀ H ∈ ({{((), false)}} : Set (Set (Unit × Bool))), ∀ y : Unit,
    {p ∈ H | (fun _ : Bool => ()) p.2 = y} ∈ ({{((), false)}} : Set (Set (Unit × Bool))) := by
  intro H hH y
  rw [mem_singleton_iff.1 hH]
  exact mem_singleton_iff.2 (Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩)

theorem mem_R_adm_pair (ψ : Set (Bool × Bool)) (p q : Bool × Bool) (y : Bool) :
    y ∈ R (Prod.fst : Bool × Bool → Bool) (adm ψ {(p, p), (q, q)}) ↔
      (p ∈ ψ ∧ p.1 = y) ∨ (q ∈ ψ ∧ q.1 = y) := by
  constructor
  · rintro ⟨r, ⟨hr, hrψ⟩, h⟩
    rcases hr with rfl | hr
    · exact Or.inl ⟨hrψ, h⟩
    · rw [mem_singleton_iff.1 hr] at hrψ h
      exact Or.inr ⟨hrψ, h⟩
  · rintro (⟨h, hy⟩ | ⟨h, hy⟩)
    · exact ⟨(p, p), ⟨Or.inl rfl, h⟩, hy⟩
    · exact ⟨(q, q), ⟨Or.inr rfl, h⟩, hy⟩

/-- Each past has exactly one continuation (itself), so grounds on pasts are grounds on pairs; `Rich` still fails. -/
theorem c_fails_deterministic :
    let τ : Bool × Bool → Bool × Bool → Prop := Eq
    let v : Bool × Bool → Bool := Prod.fst
    let a : Bool × Bool := (false, false)
    let b : Bool × Bool := (false, true)
    let c : Bool × Bool := (true, false)
    let d : Bool × Bool := (true, true)
    let 𝒞 : Set (Set ((Bool × Bool) × (Bool × Bool))) :=
      {{(a, a), (c, c)}, {(b, b), (c, c)}, {(a, a), (d, d)}}
    (∀ H ∈ 𝒞, Admissible τ univ H) ∧ (∀ ψ, RCong v ψ 𝒞 ↔ Const τ univ v ψ) ∧
      ¬ Rich (Sv v) (pairs τ univ) 𝒞 := by
  intro τ v a b c d 𝒞
  have hadm : ∀ H ∈ 𝒞, Admissible τ univ H := by
    rintro H (rfl | rfl | rfl) p (rfl | rfl) <;> exact ⟨trivial, rfl⟩
  refine ⟨hadm, fun ψ => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h1 := h _ (Or.inl rfl) _ (Or.inr (Or.inl rfl)) (by
      ext y; cases y <;> simp [R, v, a, b, c])
    have h2 := h _ (Or.inl rfl) _ (Or.inr (Or.inr rfl)) (by
      ext y; cases y <;> simp [R, v, a, c, d])
    have hab : a ∈ ψ ↔ b ∈ ψ := by
      have := Set.ext_iff.1 h1 false
      rw [mem_R_adm_pair, mem_R_adm_pair] at this
      simpa [a, b, c] using this
    have hcd : c ∈ ψ ↔ d ∈ ψ := by
      have := Set.ext_iff.1 h2 true
      rw [mem_R_adm_pair, mem_R_adm_pair] at this
      simpa [a, c, d] using this
    rintro y ⟨x₁, x₁'⟩ ⟨-, _, rfl, h₁⟩ ⟨x₂, x₂'⟩ ⟨-, _, rfl, h₂⟩
    have e₁ : x₁ = y := h₁
    have e₂ : x₂ = y := h₂
    subst e₁
    subst e₂
    cases x₂ <;> cases x₁' <;> cases x₂' <;> first | exact Iff.rfl | exact hab | exact hab.symm | exact hcd | exact hcd.symm
  · rw [rcong_iff]
    exact cong_of_crit hadm ((crit_iff_const τ univ v ψ).2 h)
  · intro h
    obtain ⟨-, -, G', hG', -, hs, -⟩ := h {(b, b), (d, d)}
      (by rintro p (rfl | rfl) <;> exact ⟨trivial, rfl⟩) (a, a) ⟨trivial, rfl⟩ (by simp [a, b, d])
      (fun u hu => mem_biUnion (x := (b, b)) (Or.inl rfl) hu)
    rcases hG' with rfl | rfl | rfl
    · have := hs (Or.inl rfl); simp [a, b, d] at this
    · have := hs (Or.inr rfl); simp [b, c, d] at this
    · have := hs (Or.inl rfl); simp [a, b, d] at this

/-- A repair: one continuation per past, and a class closed under cutting to one reading. -/
theorem c_repaired (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (hfun : ∀ x ∈ A₀, ∀ z z', τ x z → τ x z' → z = z')
    (hcut : ∀ H ∈ 𝒞, ∀ y, {p ∈ H | v p.2 = y} ∈ 𝒞) :
    (∀ ψ, RCong v ψ 𝒞 ↔ Const τ A₀ v ψ) ↔ Rich (Sv v) (pairs τ A₀) 𝒞 := by
  refine ⟨fun h => ?_, fun hR => reading_of_rich τ A₀ v h𝒞 hR⟩
  intro B hB p hp hpB hS
  have h2 := hS (show v p.2 ∈ Sv v p from rfl)
  simp only [mem_iUnion] at h2
  obtain ⟨q, hq, hv⟩ := h2
  have hv' : v p.2 = v q.2 := hv
  let ψ : Set X := {x | ∃ z, (x, z) ∈ pairs τ A₀ ∧ (x, z) ∉ B}
  have hψ : ∀ r ∈ pairs τ A₀, r.1 ∈ ψ ↔ r ∉ B := by
    rintro ⟨x, z⟩ hr
    constructor
    · rintro ⟨z', hz', hB'⟩
      have := hfun x hr.1 z z' hr.2 hz'.2
      subst this
      exact hB'
    · intro hB'
      exact ⟨z, hr, hB'⟩
  by_contra hne
  have key : ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) ⊆ R v (adm ψ H') := by
    rintro H hH H' hH' e _ ⟨r, ⟨hr, hrψ⟩, rfl⟩
    by_contra hn
    refine hne ⟨_, hcut H hH (v r.2), _, hcut H' hH' (v r.2),
      fun hs => (hψ r (h𝒞 H hH hr)).1 hrψ (hs ⟨hr, rfl⟩), ?_, ?_⟩
    · rintro s ⟨hs, hvs⟩
      by_contra hsB
      exact hn ⟨s, ⟨hs, (hψ s (h𝒞 H' hH' hs)).2 hsB⟩, hvs⟩
    · obtain ⟨s, hs, hvs⟩ : v r.2 ∈ R v H' := e.subset ⟨r, hr, rfl⟩
      rw [← R_eq, ← R_eq]
      ext w
      constructor
      · rintro ⟨t, ⟨-, ht⟩, rfl⟩
        exact ⟨s, ⟨hs, hvs⟩, hvs.trans ht.symm⟩
      · rintro ⟨t, ⟨-, ht⟩, rfl⟩
        exact ⟨r, ⟨hr, rfl⟩, ht.symm⟩
  have hc : Const τ A₀ v ψ :=
    (h ψ).1 fun H hH H' hH' e => (key H hH H' hH' e).antisymm (key H' hH' H hH e.symm)
  exact (hψ q (hB hq)).1 ((hc (v p.2) p.1 ⟨hp.1, p.2, hp.2, rfl⟩ q.1
    ⟨(hB hq).1, q.2, (hB hq).2, hv'.symm⟩).1 ((hψ p hp).2 hpB)) hq

end CE43Critic
