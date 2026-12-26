import CascadeMemory.Histories.Records.UnionSummaries

set_option autoImplicit false

namespace Research.CompareReadings

open Set Cascade.Histories.Records

variable {X V Y Z : Type*}

/-! ## A common theorem for a class of subfamilies -/

theorem union_class_iff (S : X → Set V) (Q : X → Set Y) (D : Set X) {𝒢 : Set (Set X)}
    (h𝒢 : ∀ G ∈ 𝒢, G ⊆ D)
    (hw : ∀ x ∈ D, ∀ y ∈ Q x, S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' →
      ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x ∧ y ∈ ⋃ x ∈ G, Q x ∧ y ∉ ⋃ x ∈ G', Q x) :
    (∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  constructor
  · intro h x hx y hy hS
    obtain ⟨G, hG, G', hG', e, h1, h2⟩ := hw x hx y hy hS
    exact h2 ((h G hG G' hG' e).subset h1)
  · intro h G hG G' hG' e
    obtain ⟨Φ, hΦ⟩ := (iUnion_determines_iff S Q D).2 h
    rw [hΦ G (h𝒢 G hG), hΦ G' (h𝒢 G' hG'), e]

/-- Finite contributions: any class containing the finite subfamilies will do. -/
theorem union_class_iff_of_finite (S : X → Set V) (Q : X → Set Y) (D : Set X) {𝒢 : Set (Set X)}
    (h𝒢 : ∀ G ∈ 𝒢, G ⊆ D) (hS : ∀ x ∈ D, (S x).Finite) (hfin : ∀ G ⊆ D, G.Finite → G ∈ 𝒢) :
    (∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, S x = ⋃ x ∈ G', S x → ⋃ x ∈ G, Q x = ⋃ x ∈ G', Q x) ↔
      ∀ x ∈ D, ∀ y ∈ Q x, ¬ S x ⊆ ⋃ x' ∈ {x' ∈ D | y ∉ Q x'}, S x' := by
  refine union_class_iff S Q D h𝒢 fun x hx y hy hc => ?_
  have : Nonempty X := ⟨x⟩
  have h' : ∀ w ∈ S x, ∃ x', (x' ∈ D ∧ y ∉ Q x') ∧ w ∈ S x' := fun w hw => by
    obtain ⟨x', h1, h2⟩ := mem_iUnion₂.1 (hc hw)
    exact ⟨x', h1, h2⟩
  choose! f hf using h'
  have hsub : f '' S x ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hf w hw).1.1
  refine ⟨insert x (f '' S x), hfin _ (insert_subset hx hsub) (((hS x hx).image f).insert x),
    f '' S x, hfin _ hsub ((hS x hx).image f), ?_, mem_iUnion₂.2 ⟨x, mem_insert _ _, hy⟩, ?_⟩
  · rw [biUnion_insert, union_eq_right]
    exact fun w hw => mem_iUnion₂.2 ⟨f w, mem_image_of_mem f hw, (hf w hw).2⟩
  · intro h
    obtain ⟨_, ⟨w, hw, rfl⟩, h2⟩ := mem_iUnion₂.1 h
    exact (hf w hw).1.2 h2

/-! ## Readings as unions over lawful pairs -/

def sA (v : Z → Y) (p : X × Z) : Set Y := {v p.2}
def qA (v : Z → Y) (ψ : Set X) (p : X × Z) : Set Y := {y | y = v p.2 ∧ p.1 ∈ ψ}
def dA (τ : X → Z → Prop) (A₀ : Set X) : Set (X × Z) := {p | p.1 ∈ A₀ ∧ τ p.1 p.2}

theorem R_eq (v : Z → Y) (H : Set (X × Z)) : R v H = ⋃ p ∈ H, sA v p := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact mem_iUnion₂.2 ⟨p, hp, rfl⟩
  · intro h
    obtain ⟨p, hp, e⟩ := mem_iUnion₂.1 h
    exact ⟨p, hp, Eq.symm e⟩

theorem R_adm_eq (v : Z → Y) (ψ : Set X) (H : Set (X × Z)) :
    R v (adm ψ H) = ⋃ p ∈ H, qA v ψ p := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hψ⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨p, hp, rfl, hψ⟩
  · intro h
    obtain ⟨p, hp, e, hψ⟩ := mem_iUnion₂.1 h
    exact ⟨p, ⟨hp, hψ⟩, Eq.symm e⟩

/-- For point contributions the covering criterion is constancy on predecessors. -/
theorem crit_iff (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ p ∈ dA τ A₀, ∀ y ∈ qA v ψ p, ¬ sA v p ⊆ ⋃ p' ∈ {p' ∈ dA τ A₀ | y ∉ qA v ψ p'}, sA v p') ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · intro h
    have key : ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, x₁ ∈ ψ → x₂ ∈ ψ := by
      rintro y x₁ ⟨hx₁, z₁, ht₁, e₁⟩ x₂ ⟨hx₂, z₂, ht₂, e₂⟩ h1
      by_contra hn
      refine h (x₁, z₁) ⟨hx₁, ht₁⟩ y ⟨e₁.symm, h1⟩ fun w hw => ?_
      have hw' : w = v z₁ := hw
      exact mem_iUnion₂.2 ⟨(x₂, z₂), ⟨⟨hx₂, ht₂⟩, fun q => hn q.2⟩, hw'.trans (e₁.trans e₂.symm)⟩
    exact fun y x₁ h₁ x₂ h₂ => ⟨key y x₁ h₁ x₂ h₂, key y x₂ h₂ x₁ h₁⟩
  · rintro h p hp y ⟨hy, hψ⟩ hS
    obtain ⟨p', ⟨hp', hn⟩, e⟩ := mem_iUnion₂.1 (hS (show v p.2 ∈ sA v p from rfl))
    have e' : v p.2 = v p'.2 := e
    exact hn ⟨hy.trans e', (h y p.1 ⟨hp.1, p.2, hp.2, hy.symm⟩ p'.1
      ⟨hp'.1, p'.2, hp'.2, (hy.trans e').symm⟩).1 hψ⟩

/-- `reading_congr_iff`, from `iUnion_determines_iff`. -/
theorem reading_congr_iff_from_union (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X) :
    (∀ H H' : Set (X × Z), Admissible τ A₀ H → Admissible τ A₀ H' → R v H = R v H' →
        R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  refine Iff.trans ?_ ((exists_factor_iff (· ⊆ dA τ A₀) (fun G => ⋃ p ∈ G, qA v ψ p)
    (fun G => ⋃ p ∈ G, sA v p)).symm.trans ((iUnion_determines_iff _ _ _).trans (crit_iff τ A₀ v ψ)))
  constructor
  · intro h G G' hG hG' e
    simpa only [R_adm_eq] using h G G' hG hG' (by simpa only [R_eq] using e)
  · intro h G G' hG hG' e
    simpa only [R_adm_eq] using h G G' hG hG' (by simpa only [R_eq] using e)

/-- `reading_congr_iff_of_singletons`, from `iUnion_determines_iff` through `union_class_iff`. -/
theorem of_singletons_from_union (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (h₁ : ∀ x ∈ A₀, ∀ z, τ x z → {(x, z)} ∈ 𝒞) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  simp only [R_adm_eq]
  simp only [R_eq]
  refine (union_class_iff (sA v) (qA v ψ) (dA τ A₀) h𝒞 ?_).trans (crit_iff τ A₀ v ψ)
  intro p hp y hy hS
  obtain ⟨p', ⟨hp', hn⟩, e⟩ := mem_iUnion₂.1 (hS (show v p.2 ∈ sA v p from rfl))
  refine ⟨{p}, h₁ p.1 hp.1 p.2 hp.2, {p'}, h₁ p'.1 hp'.1 p'.2 hp'.2, ?_, ?_, ?_⟩
  · rw [biUnion_singleton, biUnion_singleton]
    exact congrArg (fun t => ({t} : Set Y)) e
  · rw [biUnion_singleton]; exact hy
  · rw [biUnion_singleton]; exact hn

/-- A weaker hypothesis on the class: one attribution to `x` alone, with reading `{y}`, for each predecessor. The
sufficiency half is `reading_congr_iff` restricted to the class. -/
theorem reading_congr_iff_of_one_past (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (ψ : Set X)
    {𝒞 : Set (Set (X × Z))} (h𝒞 : ∀ H ∈ 𝒞, Admissible τ A₀ H)
    (h₁ : ∀ y, ∀ x ∈ P τ A₀ v y, ∃ H ∈ 𝒞, R v H = {y} ∧ ∀ p ∈ H, p.1 = x) :
    (∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, R v H = R v H' → R v (adm ψ H) = R v (adm ψ H')) ↔
      ∀ y, ∀ x₁ ∈ P τ A₀ v y, ∀ x₂ ∈ P τ A₀ v y, (x₁ ∈ ψ ↔ x₂ ∈ ψ) := by
  constructor
  · intro h y x₁ hx₁ x₂ hx₂
    have key : ∀ (x : X) (H : Set (X × Z)), R v H = {y} → (∀ p ∈ H, p.1 = x) →
        (y ∈ R v (adm ψ H) ↔ x ∈ ψ) := by
      intro x H e hx
      constructor
      · rintro ⟨p, ⟨hp, hψ⟩, -⟩
        exact hx p hp ▸ hψ
      · intro hψ
        obtain ⟨p, hp, ep⟩ : y ∈ R v H := e.symm.subset rfl
        exact ⟨p, ⟨hp, (hx p hp).symm ▸ hψ⟩, ep⟩
    obtain ⟨H, hH, e, hx⟩ := h₁ y x₁ hx₁
    obtain ⟨H', hH', e', hx'⟩ := h₁ y x₂ hx₂
    rw [← key x₁ H e hx, ← key x₂ H' e' hx', h H hH H' hH' (e.trans e'.symm)]
  · exact fun h H hH H' hH' e => (reading_congr_iff τ A₀ v ψ).2 h H H' (h𝒞 H hH) (h𝒞 H' hH') e

/-! ## Boundaries -/

/-- Without a condition on the class the necessity half fails. -/
theorem class_condition_needed :
    (∀ H ∈ ({univ} : Set (Set (Bool × Unit))), ∀ H' ∈ ({univ} : Set (Set (Bool × Unit))),
        R id H = R id H' → R id (adm {true} H) = R id (adm {true} H')) ∧
      ¬ ∀ y, ∀ x₁ ∈ P (fun (_ : Bool) (_ : Unit) => True) univ id y,
        ∀ x₂ ∈ P (fun (_ : Bool) (_ : Unit) => True) univ id y,
          (x₁ ∈ ({true} : Set Bool) ↔ x₂ ∈ ({true} : Set Bool)) := by
  constructor
  · rintro _ rfl _ rfl _
    rfl
  · intro h
    have := (h () true ⟨trivial, (), trivial, rfl⟩ false ⟨trivial, (), trivial, rfl⟩).1 rfl
    exact Bool.false_ne_true this

/-- The one-past hypothesis holds of a class that lacks the admissible singletons. -/
theorem one_past_weaker :
    (∀ y, ∀ x ∈ P (fun (_ : Unit) (_ : Bool) => True) univ (fun _ => ()) y,
        ∃ H ∈ ({univ} : Set (Set (Unit × Bool))), R (fun _ => ()) H = {y} ∧ ∀ p ∈ H, p.1 = x) ∧
      ({((), true)} : Set (Unit × Bool)) ∉ ({univ} : Set (Set (Unit × Bool))) := by
  refine ⟨fun y x _ => ⟨univ, rfl, ?_, fun _ _ => rfl⟩, fun h => ?_⟩
  · ext u
    exact ⟨fun _ => rfl, fun _ => ⟨((), true), trivial, rfl⟩⟩
  · have h' : ({((), true)} : Set (Unit × Bool)) = univ := h
    have h2 : ((), false) ∈ ({((), true)} : Set (Unit × Bool)) := h'.symm.subset trivial
    have h3 : (((), false) : Unit × Bool) = ((), true) := h2
    exact Bool.false_ne_true (congrArg Prod.snd h3)

def Sx (V : Type) (o : Option V) : Set V := {w | o = none ∨ o = some w}
def Qx (V : Type) (o : Option V) : Set Unit := {_u | o = none}

theorem crit_fails (V : Type) :
    ¬ ∀ x ∈ (univ : Set (Option V)), ∀ y ∈ Qx V x,
      ¬ Sx V x ⊆ ⋃ x' ∈ {x' ∈ (univ : Set (Option V)) | y ∉ Qx V x'}, Sx V x' := by
  intro h
  exact h none trivial () rfl fun w _ =>
    mem_iUnion₂.2 ⟨some w, ⟨trivial, fun q => Option.some_ne_none w q⟩, Or.inr rfl⟩

theorem congr_of_none_seen (V : Type) (𝒢 : Set (Set (Option V)))
    (hc : ∀ G ∈ 𝒢, ⋃ x ∈ G, Sx V x = univ → none ∈ G) :
    ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, Sx V x = ⋃ x ∈ G', Sx V x → ⋃ x ∈ G, Qx V x = ⋃ x ∈ G', Qx V x := by
  have key : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, Sx V x = ⋃ x ∈ G', Sx V x →
      ⋃ x ∈ G, Qx V x ⊆ ⋃ x ∈ G', Qx V x := by
    intro G _ G' hG' e u hu
    obtain ⟨o, ho, ho'⟩ := mem_iUnion₂.1 hu
    have ho'' : o = none := ho'
    subst ho''
    have hall : ⋃ x ∈ G, Sx V x = univ :=
      eq_univ_of_forall fun w => mem_iUnion₂.2 ⟨none, ho, Or.inl rfl⟩
    exact mem_iUnion₂.2 ⟨none, hc G' hG' (e.symm.trans hall), rfl⟩
  exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)

/-- With larger contributions, containing the singletons is not enough. -/
theorem singletons_not_enough :
    (∀ G ∈ {G : Set (Option Bool) | G.Subsingleton}, ∀ G' ∈ {G : Set (Option Bool) | G.Subsingleton},
        ⋃ x ∈ G, Sx Bool x = ⋃ x ∈ G', Sx Bool x → ⋃ x ∈ G, Qx Bool x = ⋃ x ∈ G', Qx Bool x) ∧
      ¬ ∀ x ∈ (univ : Set (Option Bool)), ∀ y ∈ Qx Bool x,
        ¬ Sx Bool x ⊆ ⋃ x' ∈ {x' ∈ (univ : Set (Option Bool)) | y ∉ Qx Bool x'}, Sx Bool x' := by
  refine ⟨congr_of_none_seen Bool _ fun G hG e => ?_, crit_fails Bool⟩
  obtain ⟨o, ho, rfl | rfl⟩ := mem_iUnion₂.1 (e.symm.subset (mem_univ true))
  · exact ho
  · obtain ⟨o', ho', rfl | rfl⟩ := mem_iUnion₂.1 (e.symm.subset (mem_univ false))
    · exact ho'
    · have hG' : G.Subsingleton := hG
      exact absurd (hG' ho ho') (by simp)

/-- With an infinite contribution, containing the finite subfamilies is not enough. -/
theorem finite_not_enough :
    (∀ G ∈ {G : Set (Option ℕ) | G.Finite}, ∀ G' ∈ {G : Set (Option ℕ) | G.Finite},
        ⋃ x ∈ G, Sx ℕ x = ⋃ x ∈ G', Sx ℕ x → ⋃ x ∈ G, Qx ℕ x = ⋃ x ∈ G', Qx ℕ x) ∧
      ¬ ∀ x ∈ (univ : Set (Option ℕ)), ∀ y ∈ Qx ℕ x,
        ¬ Sx ℕ x ⊆ ⋃ x' ∈ {x' ∈ (univ : Set (Option ℕ)) | y ∉ Qx ℕ x'}, Sx ℕ x' := by
  refine ⟨congr_of_none_seen ℕ _ fun G hG e => ?_, crit_fails ℕ⟩
  by_contra hn
  have hG' : G.Finite := hG
  have hp : (some ⁻¹' G : Set ℕ) = univ := eq_univ_of_forall fun w => by
    obtain ⟨o, ho, rfl | rfl⟩ := mem_iUnion₂.1 (e.symm.subset (mem_univ w))
    · exact (hn ho).elim
    · exact ho
  have hf : (some ⁻¹' G : Set ℕ).Finite := hG'.preimage (Option.some_injective ℕ).injOn
  rw [hp] at hf
  exact infinite_univ hf

/-! ## The other direction -/

/-- The left side of `iUnion_determines_iff` as reading congruences, with subfamilies as the pasts. The covering
criterion does not come out of this. -/
theorem union_determines_as_readings (S : X → Set V) (Q : X → Set Y) (D : Set X) :
    (∃ Φ : Set V → Set Y, ∀ G ⊆ D, ⋃ x ∈ G, Q x = Φ (⋃ x ∈ G, S x)) ↔
      ∀ y₀ : Y, ∀ H H' : Set (Set X × Set X),
        Admissible (fun G G' => G ⊆ D ∧ G' = G) univ H → Admissible (fun G G' => G ⊆ D ∧ G' = G) univ H' →
        R (fun G => ⋃ x ∈ G, S x) H = R (fun G => ⋃ x ∈ G, S x) H' →
        R (fun G => ⋃ x ∈ G, S x) (adm {G | y₀ ∈ ⋃ x ∈ G, Q x} H) =
          R (fun G => ⋃ x ∈ G, S x) (adm {G | y₀ ∈ ⋃ x ∈ G, Q x} H') := by
  rw [exists_factor_iff (· ⊆ D) (fun G => ⋃ x ∈ G, Q x) fun G => ⋃ x ∈ G, S x]
  constructor
  · intro h y₀
    refine (reading_congr_iff _ _ _ _).2 ?_
    rintro y G₁ ⟨_, z₁, ⟨hd₁, rfl⟩, e₁⟩ G₂ ⟨_, z₂, ⟨hd₂, rfl⟩, e₂⟩
    exact Set.ext_iff.1 (h _ _ hd₁ hd₂ (e₁.trans e₂.symm)) y₀
  · intro h G G' hG hG' e
    ext y₀
    exact (reading_congr_iff _ _ _ _).1 (h y₀) (⋃ x ∈ G, S x) G ⟨trivial, G, ⟨hG, rfl⟩, rfl⟩ G'
      ⟨trivial, G', ⟨hG', rfl⟩, Eq.symm e⟩

end Research.CompareReadings
