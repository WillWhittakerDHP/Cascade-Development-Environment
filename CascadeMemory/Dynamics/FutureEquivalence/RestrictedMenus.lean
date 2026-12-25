import CascadeMemory.Dynamics.FutureEquivalence.LeastTranslation

/-!
# What separates latent families, and states without different futures

* Reports of the drops of the pressure path alone do not separate its latent families (`drops_miss_inlet`).
* If finitely many readings and the observation fix the latent point, the finite conjunctions of the readings separate
  (`separating_meets_of_fibres`).
* With several occasions the latent points are tuples.  Finite conjunctions of node readings on every
  occasion separate their families whatever is observed, also when contents that relate occasions are added
  (`occasions_separating`).
* States with the same joint content under each label are future equivalent (`fut_of_label_meets`).  Under one
  label the contradictory readings 60 and 61 of a node have the same futures as 60 and 62 (`fut_contradictory`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.LeastTranslation

open Assembly.Ports (Latent base pressure)

variable {X Y L : Type*}

theorem separating_meets_of_fibres {ι : Type*} [Finite ι] {Z : ι → Type*} (B : Set X) {C : Set (Set X)} (π : X → Y)
    (σ : ∀ i, X → Z i) (hinj : ∀ x y, (∀ i, σ i x = σ i y) → π x = π y → x = y) (hC : ∀ i z, {x | σ i x = z} ∈ C) :
    Separating B (FiniteMeets C) π := by
  cases nonempty_fintype ι
  refine separating_of_fibres B _ π (fun x i => σ i x) (fun x y h => hinj x y (congrFun h)) fun z =>
    ⟨Finset.univ.toList.map fun i => {x | σ i x = z i}, by simpa using fun i => hC i (z i), ?_⟩
  ext x
  simp [funext_iff]

variable [DecidableEq L] {B : Set X} {π : X → Y} {S S' : State L X}

theorem fut_of_label_meets (A : Op L X → Prop)
    (h : ∀ x l, (∀ t ∈ S, t.label = l → x ∈ t.holds) ↔ ∀ t ∈ S', t.label = l → x ∈ t.holds) : Fut B π A S S' := by
  refine fut_of_withdrawals fun W _ => ?_
  have (T : State L X) (x : X) : x ∈ Fam B (remove T W) ↔ x ∈ B ∧ ∀ l ∉ W, ∀ t ∈ T, t.label = l → x ∈ t.holds := by
    simp only [Fam, Set.mem_setOf_eq, mem_remove]
    exact and_congr_right fun _ => ⟨fun h l hl t ht e => h t ⟨ht, e ▸ hl⟩, fun h t ht => h _ ht.2 t ht.1 rfl⟩
  ext x
  simp only [this, h]

/-! ## The pressure path -/

theorem fut_contradictory (A : Op Label Latent → Prop) :
    [rep .a (.node 0) 60, rep .a (.node 0) 61] ≠ [rep .a (.node 0) 60, rep .a (.node 0) 62] ∧
      Fut base Prod.snd A [rep .a (.node 0) 60, rep .a (.node 0) 61] [rep .a (.node 0) 60, rep .a (.node 0) 62] := by
  constructor
  · intro h
    have := (Set.ext_iff.1 (congrArg Lit.φ (List.cons.inj (List.cons.inj h).2).1) (61, 0)).1
    norm_num [rep, Assembly.Ports.Quantity.eval] at this
  · refine fut_of_label_meets A fun x l => ?_
    by_cases hl : Label.a = l
    · simp only [List.forall_mem_cons, rep, hl, Lit.holds, Assembly.Ports.Quantity.eval]
      norm_num
      intro h
      constructor <;> intro h' <;> linarith
    · simp [rep, hl]

theorem drops_miss_inlet {C : Set (Set Latent)} (hC : ∀ φ ∈ C, ∃ ψ, φ = Prod.snd ⁻¹' ψ) :
    Fut base Prod.snd (Menu C ∅) [rep .a (.node 0) 60] [rep .a (.node 0) 61] ∧
      Fam base [rep .a (.node 0) 60] ≠ Fam base [rep .a (.node 0) 61] := by
  constructor
  · refine (fut_menu_iff_obs hC).2 fun W hW => ?_
    obtain rfl : W = ∅ := by simpa using hW
    ext d
    simp [obs, Fam, base, rep, Lit.holds, Assembly.Ports.Quantity.eval]
  · intro h
    have := (Set.ext_iff.1 h (60, 0)).1 (by simp [Fam, base, rep, Lit.holds, Assembly.Ports.Quantity.eval])
    norm_num [Fam, rep, Lit.holds, Assembly.Ports.Quantity.eval] at this

theorem occasions_separating {Ω : Type*} [Finite Ω] (B : Set (Ω → Latent)) {C : Set (Set (Ω → Latent))}
    (hC : ∀ ω k r, {u | pressure (u ω) k = r} ∈ C) (π : (Ω → Latent) → Y) : Separating B (FiniteMeets C) π := by
  refine separating_meets_of_fibres (ι := Ω × Fin 4) B π (fun i u => pressure (u i.1) i.2) (fun u v h _ => ?_)
    fun i => hC i.1 i.2
  funext ω
  have h₀ := h (ω, 0); have h₁ := h (ω, 1); have h₂ := h (ω, 2); have h₃ := h (ω, 3)
  simp only [Assembly.Ports.pressure_zero, Assembly.Ports.pressure_one, Assembly.Ports.pressure_two,
    Assembly.Ports.pressure_three] at h₀ h₁ h₂ h₃
  exact Prod.ext h₀ (Assembly.Ports.fin3_ext (by linarith) (by linarith) (by linarith))

end Cascade.Dynamics.FutureEquivalence.LeastTranslation
