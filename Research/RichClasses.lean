import CascadeMemory.Histories.Records.UnionSummaries

set_option autoImplicit false

namespace Research.RichClasses

open Set Cascade.Histories.Records

variable {X V Y Z : Type*}

def Rich (S : X → Set V) (D : Set X) (𝒞 : Set (Set X)) : Prop :=
  ∀ B ⊆ D, ∀ x ∈ D, x ∉ B → S x ⊆ ⋃ b ∈ B, S b →
    ∃ G ∈ 𝒞, ∃ G' ∈ 𝒞, ¬ G ⊆ B ∧ G' ⊆ B ∧ ⋃ x ∈ G, S x = ⋃ x ∈ G', S x

def CongrOn (S : X → Set V) (Q : X → Set Y) (𝒞 : Set (Set X)) : Prop :=
  ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x

def Crit (S : X → Set V) (Q : X → Set Y) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x'

theorem congrOn_iff_crit_of_rich {S : X → Set V} {D : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) (hR : Rich S D 𝒞) (Q : X → Set Y) : CongrOn S Q 𝒞 ↔ Crit S Q D := by
  constructor
  · intro h x hx y hy hS
    obtain ⟨G, hG, G', hG', hn, hs, e⟩ :=
      hR {x' ∈ D | y ∉ Q x'} (sep_subset _ _) x hx (fun q => q.2 hy) hS
    obtain ⟨g, hg, hgB⟩ := not_subset.1 hn
    have hgy : y ∈ Q g := by
      by_contra q
      exact hgB ⟨h𝒞 G hG hg, q⟩
    obtain ⟨g', hg', hy'⟩ := mem_iUnion₂.1 ((h G hG G' hG' e).subset (mem_iUnion₂.2 ⟨g, hg, hgy⟩))
    exact (hs hg').2 hy'
  · intro h G hG G' hG' e
    obtain ⟨Φ, hΦ⟩ := (iUnion_determines_iff S Q D).2 h
    rw [hΦ G (h𝒞 G hG), hΦ G' (h𝒞 G' hG'), e]

/-- One-point answers already force richness. -/
theorem rich_of_congrOn_iff_crit {S : X → Set V} {D : Set X} {𝒞 : Set (Set X)}
    (h : ∀ Q : X → Set Unit, CongrOn S Q 𝒞 ↔ Crit S Q D) : Rich S D 𝒞 := by
  intro B hB x hx hxB hS
  by_contra hno
  have hc : CongrOn S (fun x' => {_u : Unit | x' ∉ B}) 𝒞 := by
    have key : ∀ G ∈ 𝒞, ∀ G' ∈ 𝒞, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x →
        ⋃ x ∈ G, {_u : Unit | x ∉ B} ⊆ ⋃ x ∈ G', {_u : Unit | x ∉ B} := by
      intro G hG G' hG' e u hu
      obtain ⟨g, hg, hgB⟩ := mem_iUnion₂.1 hu
      by_contra hn
      refine hno ⟨G, hG, G', hG', fun hs => hgB (hs hg), fun g' hg' => ?_, e⟩
      by_contra hb
      exact hn (mem_iUnion₂.2 ⟨g', hg', hb⟩)
    exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)
  refine (h _).1 hc x hx () hxB fun w hw => ?_
  obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 (hS hw)
  exact mem_iUnion₂.2 ⟨b, ⟨hB hb, fun q => q hb⟩, hwb⟩

theorem rich_iff {S : X → Set V} {D : Set X} {𝒞 : Set (Set X)} (h𝒞 : ∀ G ∈ 𝒞, G ⊆ D) :
    (∀ Q : X → Set Unit, CongrOn S Q 𝒞 ↔ Crit S Q D) ↔ Rich S D 𝒞 :=
  ⟨rich_of_congrOn_iff_crit, fun hR Q => congrOn_iff_crit_of_rich h𝒞 hR Q⟩

/-! ## Readings: only the grounds on the past are asked -/

def ReadingRich (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (𝒞 : Set (Set (X × Z))) : Prop :=
  ∀ (ψ : Set X) (y : Y), ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, x₁ ∈ ψ → x₂ ∉ ψ →
    ∃ H ∈ 𝒞, ∃ H' ∈ 𝒞, R v H = R v H' ∧
      ∃ p ∈ H, p.1 ∈ ψ ∧ ∀ p' ∈ H', v p'.2 = v p.2 → p'.1 ∉ ψ

theorem reading_criterion_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H) :
    (∀ ψ : Set X, (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)) ↔ ReadingRich τ A₀ v 𝒞 := by
  constructor
  · intro h ψ y x₁ h₁ x₂ h₂ a b
    by_contra hno
    have key : ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) ⊆ R v (adm ψ H') := by
      rintro H hH H' hH' e _ ⟨p, ⟨hp, hpψ⟩, rfl⟩
      by_contra hn
      exact hno ⟨H, hH, H', hH', e, p, hp, hpψ, fun p' hp' e' hψ => hn ⟨p', ⟨hp', hψ⟩, e'⟩⟩
    exact b (((h ψ).1 fun H hH H' hH' e =>
      (key H hH H' hH' e).antisymm (key H' hH' H hH e.symm)) y x₁ h₁ x₂ h₂ |>.1 a)
  · intro h ψ
    constructor
    · intro hc
      have key : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, x₁ ∈ ψ → x₂ ∈ ψ := by
        intro y x₁ h₁ x₂ h₂ a
        by_contra b
        obtain ⟨H, hH, H', hH', e, p, hp, hpψ, hn⟩ := h ψ y x₁ h₁ x₂ h₂ a b
        obtain ⟨p', ⟨hp', hψ'⟩, e'⟩ : v p.2 ∈ R v (adm ψ H') :=
          (hc H hH H' hH' e).subset ⟨p, ⟨hp, hpψ⟩, rfl⟩
        exact hn p' hp' e' hψ'
      exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ h₁ x₂ h₂, key y x₂ h₂ x₁ h₁⟩
    · exact fun hc H hH H' hH' e => (reading_congr_iff τ A₀ v ψ).2 hc H H' (h𝒞 H hH) (h𝒞 H' hH') e

theorem readingRich_of_rich (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) {𝒞 : Set (Set (X × Z))}
    (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (hR : Rich (fun p : X × Z => ({v p.2} : Set Y)) {p | p.1 ∈ A₀ ∧ τ p.1 p.2} 𝒞) :
    ReadingRich τ A₀ v 𝒞 := by
  rintro ψ y x₁ ⟨hx₁, z₁, ht₁, e₁⟩ x₂ ⟨hx₂, z₂, ht₂, e₂⟩ a b
  obtain ⟨H, hH, H', hH', hn, hs, e⟩ :=
    hR {p | (p.1 ∈ A₀ ∧ τ p.1 p.2) ∧ (v p.2 = y → p.1 ∉ ψ)} (fun p hp => hp.1) (x₁, z₁) ⟨hx₁, ht₁⟩
      (fun q => q.2 e₁ a) (fun w hw => by
        have hw' : w = v z₁ := hw
        exact mem_iUnion₂.2 ⟨(x₂, z₂), ⟨⟨hx₂, ht₂⟩, fun _ => b⟩, hw'.trans (e₁.trans e₂.symm)⟩)
  have hU : ∀ K : Set (X × Z), R v K = ⋃ p ∈ K, ({v p.2} : Set Y) := fun K => by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_iUnion₂.2 ⟨p, hp, rfl⟩
    · intro h
      obtain ⟨p, hp, q⟩ := mem_iUnion₂.1 h
      exact ⟨p, hp, Eq.symm q⟩
  obtain ⟨p, hp, hpB⟩ := not_subset.1 hn
  have hp2 : v p.2 = y ∧ p.1 ∈ ψ := by
    by_contra q
    exact hpB ⟨h𝒞 H hH hp, fun q1 q2 => q ⟨q1, q2⟩⟩
  exact ⟨H, hH, H', hH', by rw [hU, hU]; exact e, p, hp, hp2.2,
    fun p' hp' e' => (hs hp').2 (e'.trans hp2.1)⟩

/-! ## A class with the reading criterion that is not rich, and without the one-past condition -/

def rows : Set (Set (Bool × Bool)) := range fun x => {p | p.1 = x}

theorem rows_reading_criterion (ψ : Set Bool) :
    (∀ H ∈ rows, ∀ H' ∈ rows, R id H = R id H' → R id (adm ψ H) = R id (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P (fun (_ _ : Bool) => True) univ id y,
        ∀ x₂ ∈ P (fun (_ _ : Bool) => True) univ id y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · intro h y x₁ _ x₂ _
    have hu : ∀ x : Bool, R id {p : Bool × Bool | p.1 = x} = univ := fun x =>
      eq_univ_of_forall fun w => ⟨(x, w), rfl, rfl⟩
    have k : ∀ x : Bool, true ∈ R id (adm ψ {p : Bool × Bool | p.1 = x}) ↔ x ∈ ψ := by
      intro x
      constructor
      · rintro ⟨p, ⟨hp, hψ⟩, -⟩
        have hp' : p.1 = x := hp
        exact hp' ▸ hψ
      · exact fun hψ => ⟨(x, true), ⟨rfl, hψ⟩, rfl⟩
    rw [← k x₁, ← k x₂, h _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ ((hu x₁).trans (hu x₂).symm)]
  · exact fun h H _ H' _ e => (reading_congr_iff (fun (_ _ : Bool) => True) univ id ψ).2 h H H'
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩) e

theorem rows_not_rich :
    ¬ Rich (fun p : Bool × Bool => ({id p.2} : Set Bool)) {p | p.1 ∈ (univ : Set Bool) ∧ True} rows := by
  intro h
  obtain ⟨_, _, _, ⟨c, rfl⟩, _, hs, _⟩ := h {(true, true)} (fun _ _ => ⟨trivial, trivial⟩) (false, true)
    ⟨trivial, trivial⟩ (fun q => Bool.false_ne_true (congrArg Prod.fst (show (false, true) = (true, true) from q)))
    (fun w hw => mem_iUnion₂.2 ⟨(true, true), rfl, hw⟩)
  have h1 : (c, false) ∈ ({(true, true)} : Set (Bool × Bool)) := hs (show (c, false) ∈ {p : Bool × Bool | p.1 = c} from rfl)
  exact Bool.false_ne_true (congrArg Prod.snd (show (c, false) = (true, true) from h1))

theorem rows_not_one_past :
    ¬ ∀ y, ∀ x ∈ P (fun (_ _ : Bool) => True) univ id y,
      ∃ H ∈ rows, R id H = {y} ∧ ∀ p ∈ H, p.1 = x := by
  intro h
  obtain ⟨_, ⟨c, rfl⟩, e, _⟩ := h true true ⟨trivial, true, trivial, rfl⟩
  have h1 : false ∈ R id {p : Bool × Bool | p.1 = c} := ⟨(c, false), rfl, rfl⟩
  have h2 : false = true := e.subset h1
  exact Bool.false_ne_true h2

end Research.RichClasses
