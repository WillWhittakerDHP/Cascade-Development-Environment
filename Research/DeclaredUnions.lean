import CascadeMemory.Histories.Records.DeclaredFamilies
import CascadeMemory.Histories.Records.JointStep
import Research.CommonDetermination

set_option autoImplicit false

namespace Research.DeclaredUnions

open Set Cascade.Histories.Records Research.CommonDetermination

variable {Hist X Y Y' Z Z' : Type*}

/-! ## The records as sets of cells -/

/-- The cells of the joint record. -/
def pre (v : Hist → Y) (Ψ : Set (Set Hist)) (H : Set Hist) : Set (Y × Finset (Set Hist)) :=
  {p | p.2 ∈ D v Ψ H p.1}

/-- The cells of the joint record after the step. -/
def post (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (Ψ : Set (Set Hist)) (H : Set Hist) :
    Set (Y' × Finset (Set Hist)) :=
  {p | p.2 ∈ D' fin σ v' Ψ H p.1}

section Cells

variable {v : Hist → Y} {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {Ψ : Set (Set Hist)}

theorem mem_pre {H : Set Hist} {p : Y × Finset (Set Hist)} :
    p ∈ pre v Ψ H ↔ ↑p.2 ⊆ Ψ ∧ ∃ h ∈ H, v h = p.1 ∧ ∀ ψ ∈ p.2, h ∈ ψ := Iff.rfl

theorem mem_post {H : Set Hist} {p : Y' × Finset (Set Hist)} :
    p ∈ post fin σ v' Ψ H ↔
      ↑p.2 ⊆ Ψ ∧ ∃ h ∈ H, ∃ z', σ (fin h) z' ∧ v' z' = p.1 ∧ ∀ ψ ∈ p.2, h ∈ ψ := Iff.rfl

theorem pre_biUnion (B : X → Set Hist) (G : Set X) :
    pre v Ψ (⋃ x ∈ G, B x) = ⋃ x ∈ G, pre v Ψ (B x) := by
  ext p
  simp only [mem_pre, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hF, h, ⟨x, hx, hh⟩, r⟩; exact ⟨x, hx, hF, h, hh, r⟩
  · rintro ⟨x, hx, hF, h, hh, r⟩; exact ⟨hF, h, ⟨x, hx, hh⟩, r⟩

theorem post_biUnion (B : X → Set Hist) (G : Set X) :
    post fin σ v' Ψ (⋃ x ∈ G, B x) = ⋃ x ∈ G, post fin σ v' Ψ (B x) := by
  ext p
  simp only [mem_post, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hF, h, ⟨x, hx, hh⟩, r⟩; exact ⟨x, hx, hF, h, hh, r⟩
  · rintro ⟨x, hx, hF, h, hh, r⟩; exact ⟨hF, h, ⟨x, hx, hh⟩, r⟩

theorem pre_subset {H H' : Set Hist} : pre v Ψ H ⊆ pre v Ψ H' ↔ ∀ y, D v Ψ H y ⊆ D v Ψ H' y :=
  ⟨fun h y F hF => h (show (y, F) ∈ pre v Ψ H from hF), fun h p hp => h p.1 hp⟩

theorem post_subset {H H' : Set Hist} :
    post fin σ v' Ψ H ⊆ post fin σ v' Ψ H' ↔ ∀ y', D' fin σ v' Ψ H y' ⊆ D' fin σ v' Ψ H' y' :=
  ⟨fun h y F hF => h (show (y, F) ∈ post fin σ v' Ψ H from hF), fun h p hp => h p.1 hp⟩

theorem pre_inj {H H' : Set Hist} : pre v Ψ H = pre v Ψ H' ↔ D v Ψ H = D v Ψ H' :=
  ⟨fun e => funext fun y => (pre_subset.1 e.subset y).antisymm (pre_subset.1 e.symm.subset y),
    fun e => by unfold pre; rw [e]⟩

theorem post_inj {H H' : Set Hist} :
    post fin σ v' Ψ H = post fin σ v' Ψ H' ↔ D' fin σ v' Ψ H = D' fin σ v' Ψ H' :=
  ⟨fun e => funext fun y => (post_subset.1 e.subset y).antisymm (post_subset.1 e.symm.subset y),
    fun e => by unfold post; rw [e]⟩

end Cells

/-! ## The class and the block criterion -/

/-- The unions of the block sets in `𝒢`. -/
def Unions (B : X → Set Hist) (𝒢 : Set (Set X)) : Set (Set Hist) := {H | ∃ G ∈ 𝒢, ⋃ x ∈ G, B x = H}

/-- The right-hand side of `stepDet_unions_iff`. -/
def Block (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y) (Ψ : Set (Set Hist))
    (B : X → Set Hist) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y' F, F ∈ D' fin σ v' Ψ (B x) y' → ∃ y, ∃ E ∈ D (w ∘ fin) Ψ (B x) y,
    ∀ x' ∈ A, E ∈ D (w ∘ fin) Ψ (B x') y → F ∈ D' fin σ v' Ψ (B x') y'

section Criteria

variable {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {w : Z → Y} {Ψ : Set (Set Hist)}
  {B : X → Set Hist} {A : Set X} {𝒢 : Set (Set X)}

theorem stepDet_iff_cells :
    StepDet (Unions B 𝒢) fin σ v' w Ψ ↔ ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢,
      ⋃ x ∈ G, pre (w ∘ fin) Ψ (B x) = ⋃ x ∈ G', pre (w ∘ fin) Ψ (B x) →
        ⋃ x ∈ G, post fin σ v' Ψ (B x) = ⋃ x ∈ G', post fin σ v' Ψ (B x) := by
  constructor
  · intro h G hG G' hG' e
    rw [← pre_biUnion, ← pre_biUnion] at e
    rw [← post_biUnion, ← post_biUnion]
    exact post_inj.2 (h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩ (pre_inj.1 e))
  · rintro h _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩ e
    apply post_inj.1
    rw [post_biUnion, post_biUnion]
    refine h G hG G' hG' ?_
    rw [← pre_biUnion, ← pre_biUnion]
    exact pre_inj.2 e

theorem block_iff_not_hidden :
    Block fin σ v' w Ψ B A ↔ ∀ x ∈ A, ∀ q ∈ post fin σ v' Ψ (B x),
      ¬ pre (w ∘ fin) Ψ (B x) ⊆ ⋃ x' ∈ {x' ∈ A | q ∉ post fin σ v' Ψ (B x')}, pre (w ∘ fin) Ψ (B x') := by
  constructor
  · rintro h x hx ⟨y', F⟩ hq hS
    obtain ⟨y, E, hE, k⟩ := h x hx y' F hq
    obtain ⟨x', hx', hE'⟩ := mem_iUnion₂.1 (hS (show (y, E) ∈ pre (w ∘ fin) Ψ (B x) from hE))
    exact hx'.2 (k x' hx'.1 hE')
  · intro h x hx y' F hF
    obtain ⟨⟨y, E⟩, hE, hn⟩ := not_subset.1 (h x hx (y', F) hF)
    exact ⟨y, E, hE, fun x' hx' hE' => by_contra fun hF' => hn (mem_iUnion₂.2 ⟨x', ⟨hx', hF'⟩, hE'⟩)⟩

/-! ## What the given theorem yields -/

theorem stepDet_iff_block_of_rich (h𝒢 : ∀ G ∈ 𝒢, G ⊆ A)
    (hr : Rich (fun x => pre (w ∘ fin) Ψ (B x)) A 𝒢) :
    StepDet (Unions B 𝒢) fin σ v' w Ψ ↔ Block fin σ v' w Ψ B A := by
  rw [stepDet_iff_cells, block_iff_not_hidden]
  exact determines_on_iff (fun x => pre (w ∘ fin) Ψ (B x)) (fun x => post fin σ v' Ψ (B x)) A h𝒢 hr

/-- `stepDet_unions_iff`, recovered. -/
theorem stepDet_unions_iff' (B : X → Set Hist) (A : Set X) :
    StepDet {H | ∃ G ⊆ A, ⋃ x ∈ G, B x = H} fin σ v' w Ψ ↔
      ∀ x ∈ A, ∀ y' F, F ∈ D' fin σ v' Ψ (B x) y' → ∃ y, ∃ E ∈ D (w ∘ fin) Ψ (B x) y,
        ∀ x' ∈ A, E ∈ D (w ∘ fin) Ψ (B x') y → F ∈ D' fin σ v' Ψ (B x') y' :=
  stepDet_iff_block_of_rich (𝒢 := {G | G ⊆ A}) (fun _ h => h) (rich_powerset _ _)

/-- The block criterion suffices on every class. -/
theorem stepDet_of_block (h𝒢 : ∀ G ∈ 𝒢, G ⊆ A) (h : Block fin σ v' w Ψ B A) :
    StepDet (Unions B 𝒢) fin σ v' w Ψ := by
  refine StepDet.mono ?_ ((stepDet_unions_iff' B A).2 h)
  rintro _ ⟨G, hG, e⟩
  exact ⟨G, h𝒢 G hG, e⟩

theorem rich_finite (hfin : ∀ x ∈ A, ∃ T : Set (Y × Finset (Set Hist)), T.Finite ∧
      T ⊆ pre (w ∘ fin) Ψ (B x) ∧ ∀ p ∈ pre (w ∘ fin) Ψ (B x), ∃ q ∈ T, q.1 = p.1 ∧ p.2 ⊆ q.2) :
    Rich (fun x => pre (w ∘ fin) Ψ (B x)) A {G | G ⊆ A ∧ G.Finite} := by
  intro E hE x hx hxE hS
  obtain ⟨T, hT, hTS, hgen⟩ := hfin x hx
  have hc : ∀ q ∈ T, ∃ i ∈ E, q ∈ pre (w ∘ fin) Ψ (B i) := fun q hq => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (hS (hTS hq))
    exact ⟨i, hi, h⟩
  have : Nonempty X := ⟨x⟩
  choose! f hf hfq using hc
  have hfE : f '' T ⊆ E := image_subset_iff.2 hf
  have key : pre (w ∘ fin) Ψ (B x) ⊆ ⋃ i ∈ f '' T, pre (w ∘ fin) Ψ (B i) := by
    intro p hp
    obtain ⟨q, hq, e, hs⟩ := hgen p hp
    obtain ⟨hΨ, h, hh, hv, sat⟩ := hfq q hq
    exact mem_iUnion₂.2 ⟨f q, mem_image_of_mem f hq,
      fun ψ hψ => hΨ (Finset.mem_coe.2 (hs (Finset.mem_coe.1 hψ))), h, hh, hv.trans e,
      fun ψ hψ => sat ψ (hs hψ)⟩
  refine ⟨insert x (f '' T), ⟨insert_subset hx (hfE.trans hE), (hT.image f).insert x⟩, f '' T,
    ⟨hfE.trans hE, hT.image f⟩, fun h => hxE (h (mem_insert _ _)), hfE, ?_⟩
  rw [biUnion_insert]
  exact union_eq_right.2 key

theorem finitely_generated {v : Hist → Y} {H : Set Hist} (hH : H.Finite) (ht : ∀ h ∈ H, (typeOf Ψ h).Finite) :
    ∃ T : Set (Y × Finset (Set Hist)), T.Finite ∧ T ⊆ pre v Ψ H ∧
      ∀ p ∈ pre v Ψ H, ∃ q ∈ T, q.1 = p.1 ∧ p.2 ⊆ q.2 := by
  classical
  let t : Hist → Finset (Set Hist) := fun h => if k : (typeOf Ψ h).Finite then k.toFinset else ∅
  have ht' : ∀ h ∈ H, ∀ ψ, ψ ∈ t h ↔ ψ ∈ typeOf Ψ h := fun h hh ψ => by simp [t, ht h hh]
  refine ⟨(fun h => (v h, t h)) '' H, hH.image _, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨fun ψ hψ => ((ht' h hh ψ).1 (Finset.mem_coe.1 hψ)).1, h, hh, rfl,
      fun ψ hψ => ((ht' h hh ψ).1 hψ).2⟩
  · rintro ⟨y, F⟩ ⟨hF, h, hh, e, hs⟩
    exact ⟨_, ⟨h, hh, rfl⟩, e, fun ψ hψ => (ht' h hh ψ).2 ⟨hF (Finset.mem_coe.2 hψ), hs ψ hψ⟩⟩

/-- Finite unions of finite blocks of histories with finite types: the block criterion is correct. -/
theorem stepDet_finite_unions_iff_block (hB : ∀ x ∈ A, (B x).Finite)
    (ht : ∀ x ∈ A, ∀ h ∈ B x, (typeOf Ψ h).Finite) :
    StepDet (Unions B {G | G ⊆ A ∧ G.Finite}) fin σ v' w Ψ ↔ Block fin σ v' w Ψ B A :=
  stepDet_iff_block_of_rich (fun _ h => h.1)
    (rich_finite fun x hx => finitely_generated (hB x hx) (ht x hx))

/-! ## Criteria that need no richness -/

/-- For a class closed under adding one block. -/
theorem stepDet_iff_of_insert (h𝒢 : ∀ G ∈ 𝒢, G ⊆ A) (hins : ∀ x ∈ A, ∀ G ∈ 𝒢, insert x G ∈ 𝒢) :
    StepDet (Unions B 𝒢) fin σ v' w Ψ ↔ ∀ x ∈ A, ∀ G ∈ 𝒢,
      (∀ y, D (w ∘ fin) Ψ (B x) y ⊆ D (w ∘ fin) Ψ (⋃ x' ∈ G, B x') y) →
        ∀ y', D' fin σ v' Ψ (B x) y' ⊆ D' fin σ v' Ψ (⋃ x' ∈ G, B x') y' := by
  rw [stepDet_iff_cells]
  constructor
  · intro h x hx G hG hs
    rw [← pre_subset, pre_biUnion] at hs
    rw [← post_subset, post_biUnion]
    have := h (insert x G) (hins x hx G hG) G hG (by rw [biUnion_insert]; exact union_eq_right.2 hs)
    rw [biUnion_insert] at this
    exact union_eq_right.1 this
  · intro h
    have key : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, pre (w ∘ fin) Ψ (B x) = ⋃ x ∈ G', pre (w ∘ fin) Ψ (B x) →
        ⋃ x ∈ G, post fin σ v' Ψ (B x) ⊆ ⋃ x ∈ G', post fin σ v' Ψ (B x) := by
      intro G hG G' hG' e
      refine iUnion₂_subset fun x hx => ?_
      rw [← post_biUnion]
      refine post_subset.2 (h x (h𝒢 G hG hx) G' hG' (pre_subset.1 ?_))
      rw [pre_biUnion, ← e]
      exact subset_biUnion_of_mem (u := fun x => pre (w ∘ fin) Ψ (B x)) hx
    exact fun G hG G' hG' e => (key G hG G' hG' e).antisymm (key G' hG' G hG e.symm)

theorem stepDet_finite_unions_iff :
    StepDet (Unions B {G | G ⊆ A ∧ G.Finite}) fin σ v' w Ψ ↔ ∀ x ∈ A, ∀ G : Set X, G ⊆ A → G.Finite →
      (∀ y, D (w ∘ fin) Ψ (B x) y ⊆ D (w ∘ fin) Ψ (⋃ x' ∈ G, B x') y) →
        ∀ y', D' fin σ v' Ψ (B x) y' ⊆ D' fin σ v' Ψ (⋃ x' ∈ G, B x') y' := by
  rw [stepDet_iff_of_insert (A := A) (𝒢 := {G | G ⊆ A ∧ G.Finite}) (fun _ h => h.1)
    fun x hx G hG => ⟨insert_subset hx hG.1, hG.2.insert x⟩]
  exact forall₂_congr fun x _ => ⟨fun h G a b => h G ⟨a, b⟩, fun h G hG => h G hG.1 hG.2⟩

/-- For any class of families closed under unions of two. -/
theorem stepDet_iff_of_union {𝒞 : Set (Set Hist)} (hun : ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, H ∪ H' ∈ 𝒞) :
    StepDet 𝒞 fin σ v' w Ψ ↔ ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, (∀ y, D (w ∘ fin) Ψ H y ⊆ D (w ∘ fin) Ψ H' y) →
      ∀ y', D' fin σ v' Ψ H y' ⊆ D' fin σ v' Ψ H' y' := by
  constructor
  · intro h H hH H' hH' hs y'
    have e : D (w ∘ fin) Ψ (H ∪ H') = D (w ∘ fin) Ψ H' := by
      funext y; ext F; constructor
      · rintro ⟨hF, k, hk | hk, r⟩
        · exact hs y ⟨hF, k, hk, r⟩
        · exact ⟨hF, k, hk, r⟩
      · rintro ⟨hF, k, hk, r⟩; exact ⟨hF, k, .inr hk, r⟩
    rw [← h _ (hun H hH H' hH') _ hH' e]
    rintro F ⟨hF, k, hk, r⟩; exact ⟨hF, k, .inl hk, r⟩
  · exact fun h H hH H' hH' e => funext fun y' =>
      (h H hH H' hH' (fun y => (congrFun e y).subset) y').antisymm
        (h H' hH' H hH (fun y => (congrFun e y).symm.subset) y')

end Criteria

/-! ## Exactly when the block criterion is correct for every step -/

/-- The blocks of `A` with no history that satisfies `F` and ends in `N`. -/
def Miss (fin : Hist → Z) (B : X → Set Hist) (A : Set X) (F : Finset (Set Hist)) (N : Set Z) : Set X :=
  {x ∈ A | ¬ ∃ h ∈ B x, fin h ∈ N ∧ ∀ ψ ∈ F, h ∈ ψ}

/-- For each set `N` of ends: if some block that can satisfy an `F` in `N` is covered by those that cannot, then the class
has two members with the same record that differ in whether they can satisfy some `F'` in `N`. -/
def StepRich (fin : Hist → Z) (w : Z → Y) (Ψ : Set (Set Hist)) (B : X → Set Hist) (A : Set X)
    (𝒢 : Set (Set X)) : Prop :=
  ∀ N : Set Z,
    (∃ F : Finset (Set Hist), ↑F ⊆ Ψ ∧ ∃ x ∈ A, x ∉ Miss fin B A F N ∧
      pre (w ∘ fin) Ψ (B x) ⊆ ⋃ x' ∈ Miss fin B A F N, pre (w ∘ fin) Ψ (B x')) →
    ∃ F : Finset (Set Hist), ↑F ⊆ Ψ ∧ ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ¬ G ⊆ Miss fin B A F N ∧ G' ⊆ Miss fin B A F N ∧
      ⋃ x ∈ G, pre (w ∘ fin) Ψ (B x) = ⋃ x ∈ G', pre (w ∘ fin) Ψ (B x)

section Exact

variable {fin : Hist → Z} {w : Z → Y} {Ψ : Set (Set Hist)}
  {B : X → Set Hist} {A : Set X} {𝒢 : Set (Set X)}

theorem miss_eq (σ : Z → Z' → Prop) (v' : Z' → Y') (y' : Y') {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ) :
    {x ∈ A | (y', F) ∉ post fin σ v' Ψ (B x)} = Miss fin B A F {z | ∃ z', σ z z' ∧ v' z' = y'} := by
  ext x
  refine and_congr_right fun _ => not_congr ?_
  exact ⟨fun ⟨_, h, hh, z', a, b, c⟩ => ⟨h, hh, ⟨z', a, b⟩, c⟩,
    fun ⟨h, hh, ⟨z', a, b⟩, c⟩ => ⟨hF, h, hh, z', a, b, c⟩⟩

theorem stepDet_iff_block_of_stepRich {σ : Z → Z' → Prop} {v' : Z' → Y'} (h𝒢 : ∀ G ∈ 𝒢, G ⊆ A)
    (hr : StepRich fin w Ψ B A 𝒢) :
    StepDet (Unions B 𝒢) fin σ v' w Ψ ↔ Block fin σ v' w Ψ B A := by
  refine ⟨fun hd => ?_, stepDet_of_block h𝒢⟩
  rw [block_iff_not_hidden]
  rw [stepDet_iff_cells] at hd
  rintro x hx ⟨y', F⟩ hq hS
  have hF : ↑F ⊆ Ψ := hq.1
  have e₀ := miss_eq (fin := fin) (B := B) (A := A) σ v' y' hF
  rw [e₀] at hS
  obtain ⟨F', hF', G, hG, G', hG', hn, hs, e⟩ := hr _ ⟨F, hF, x, hx, fun hm => (e₀.symm.subset hm).2 hq, hS⟩
  have e₁ := miss_eq (fin := fin) (B := B) (A := A) σ v' y' hF'
  rw [← e₁] at hn hs
  obtain ⟨x₁, h₁, hn₁⟩ := not_subset.1 hn
  have hq₁ : (y', F') ∈ post fin σ v' Ψ (B x₁) := by_contra fun k => hn₁ ⟨h𝒢 G hG h₁, k⟩
  obtain ⟨x₂, h₂, hq₂⟩ := mem_iUnion₂.1 ((hd G hG G' hG' e).subset (mem_iUnion₂.2 ⟨x₁, h₁, hq₁⟩))
  exact (hs h₂).2 hq₂

/-- The block criterion is correct for every step exactly on the step-rich classes. -/
theorem stepRich_iff (h𝒢 : ∀ G ∈ 𝒢, G ⊆ A) :
    StepRich fin w Ψ B A 𝒢 ↔ ∀ σ : Z → Unit → Prop,
      (StepDet (Unions B 𝒢) fin σ id w Ψ ↔ Block fin σ id w Ψ B A) := by
  refine ⟨fun hr σ => stepDet_iff_block_of_stepRich h𝒢 hr, fun h N ⟨F, hF, x, hx, hm, hS⟩ => ?_⟩
  let σ : Z → Unit → Prop := fun z _ => z ∈ N
  have hN : {z | ∃ z', σ z z' ∧ id z' = ()} = N := by
    ext z; exact ⟨fun ⟨_, a, _⟩ => a, fun a => ⟨(), a, rfl⟩⟩
  have hmiss : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ →
      {x ∈ A | ((), F) ∉ post fin σ id Ψ (B x)} = Miss fin B A F N := fun F hF => by
    rw [miss_eq σ id () hF, hN]
  have hb : ¬ Block fin σ id w Ψ B A := fun hb => by
    rw [block_iff_not_hidden] at hb
    have hq : ((), F) ∈ post fin σ id Ψ (B x) := by_contra fun k => hm ((hmiss F hF).subset ⟨hx, k⟩)
    refine hb x hx _ hq ?_
    rw [hmiss F hF]; exact hS
  have key : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, ⋃ x ∈ G, pre (w ∘ fin) Ψ (B x) = ⋃ x ∈ G', pre (w ∘ fin) Ψ (B x) →
      ¬ ⋃ x ∈ G, post fin σ id Ψ (B x) ⊆ ⋃ x ∈ G', post fin σ id Ψ (B x) →
      ∃ F : Finset (Set Hist), ↑F ⊆ Ψ ∧ ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ¬ G ⊆ Miss fin B A F N ∧ G' ⊆ Miss fin B A F N ∧
        ⋃ x ∈ G, pre (w ∘ fin) Ψ (B x) = ⋃ x ∈ G', pre (w ∘ fin) Ψ (B x) := by
    intro G hG G' hG' e hn
    obtain ⟨⟨⟨⟩, F'⟩, hq, hq'⟩ := not_subset.1 hn
    obtain ⟨x₁, h₁, hq₁⟩ := mem_iUnion₂.1 hq
    have hF' : ↑F' ⊆ Ψ := hq₁.1
    exact ⟨F', hF', G, hG, G', hG', fun hs => ((hmiss F' hF').symm.subset (hs h₁)).2 hq₁,
      fun x₂ h₂ => (hmiss F' hF').subset ⟨h𝒢 G' hG' h₂, fun k => hq' (mem_iUnion₂.2 ⟨x₂, h₂, k⟩)⟩, e⟩
  have hd := mt (h σ).1 hb
  rw [stepDet_iff_cells] at hd
  push Not at hd
  obtain ⟨G, hG, G', hG', e, hne⟩ := hd
  by_cases hs : ⋃ x ∈ G, post fin σ id Ψ (B x) ⊆ ⋃ x ∈ G', post fin σ id Ψ (B x)
  · exact key G' hG' G hG e.symm fun h' => hne (hs.antisymm h')
  · exact key G hG G' hG' e hs

theorem stepRich_of_rich (hr : Rich (fun x => pre (w ∘ fin) Ψ (B x)) A 𝒢) : StepRich fin w Ψ B A 𝒢 :=
  fun _ ⟨F, hF, x, hx, hm, hS⟩ => ⟨F, hF, hr _ (sep_subset _ _) x hx hm hS⟩

end Exact

/-! ## Limits -/

/-- `Rich` is not necessary here: two copies of one block, and the empty class. -/
theorem stepRich_not_rich :
    StepRich (id : Unit → Unit) id ∅ (fun _ : Bool => univ) univ ∅ ∧
      ¬ Rich (fun _ : Bool => pre ((id : Unit → Unit) ∘ id) ∅ univ) univ ∅ := by
  constructor
  · rintro N ⟨F, hF, x, hx, hm, hS⟩
    have h0 : ((), (∅ : Finset (Set Unit))) ∈ pre ((id : Unit → Unit) ∘ id) ∅ univ :=
      ⟨by simp, (), trivial, rfl, by simp⟩
    obtain ⟨x', hx', -⟩ := mem_iUnion₂.1 (hS h0)
    exact absurd ⟨trivial, hx'.2⟩ hm
  · intro h
    obtain ⟨_, hG, _⟩ := h {false} (subset_univ _) true trivial (by simp)
      (fun p hp => mem_iUnion₂.2 ⟨false, rfl, hp⟩)
    exact hG.elim

theorem block_singletons_iff {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {w : Z → Y}
    {Ψ : Set (Set Hist)} :
    Block fin σ v' w Ψ (fun h : Hist => {h}) univ ↔ StepDet univ fin σ v' w Ψ := by
  have e : ({H | ∃ G ⊆ (univ : Set Hist), ⋃ x ∈ G, {x} = H} : Set (Set Hist)) = univ :=
    eq_univ_of_forall fun H => ⟨H, subset_univ _, biUnion_of_singleton H⟩
  rw [← e]
  exact (stepDet_unions_iff' _ _).symm

open Cascade.Histories.Records.JointStep.Examples in
/-- Finite unions of one-history blocks with infinite types: the block criterion fails. -/
theorem finite_unions_infinite_types :
    StepDet (Unions (fun h => {h}) {G | G ⊆ univ ∧ G.Finite}) id InfiniteTypes.σ id InfiniteTypes.w
        InfiniteTypes.Ψ ∧
      ¬ Block id InfiniteTypes.σ id InfiniteTypes.w InfiniteTypes.Ψ (fun h => {h}) univ := by
  refine ⟨InfiniteTypes.mono_not_sufficient.1.mono ?_, fun h =>
    InfiniteTypes.mono_not_sufficient.2 (block_singletons_iff.1 h)⟩
  rintro _ ⟨G, hG, rfl⟩
  show (⋃ x ∈ G, {x}).Finite
  rw [biUnion_of_singleton]; exact hG.2

namespace InfiniteBlock

def σ (z : ℕ × Bool) (b : Bool) : Prop := b = true → z.2 = true

def B : Option ℕ → Set (ℕ × Bool)
  | none => {h | h.2 = true}
  | some n => {(n, false)}

/-- Finite unions with no grounds at all, one block infinite: the block criterion fails. -/
theorem finite_unions_infinite_block :
    StepDet (Unions B {G | G ⊆ univ ∧ G.Finite}) id σ id Prod.fst ∅ ∧
      ¬ Block id σ id Prod.fst ∅ B univ := by
  constructor
  · rw [stepDet_finite_unions_iff]
    rintro x - G - hG hs y' F ⟨hF, h, hh, z', hσ, rfl, hsat⟩
    have hF0 : F = ∅ := Finset.eq_empty_of_forall_notMem fun ψ hψ => hF (Finset.mem_coe.2 hψ)
    subst hF0
    suffices ∃ k ∈ ⋃ x' ∈ G, B x', σ k z' by
      obtain ⟨k, hk, hz⟩ := this
      exact ⟨hF, k, hk, z', hz, rfl, by simp⟩
    cases z' with
    | false =>
      obtain ⟨-, k, hk, -⟩ := hs h.1 (show ∅ ∈ D (Prod.fst ∘ id) ∅ (B x) h.1 from
        ⟨by simp, h, hh, rfl, by simp⟩)
      exact ⟨k, hk, fun e => absurd e (by simp)⟩
    | «true» =>
      have h2 : h.2 = true := hσ rfl
      cases x with
      | some n =>
        have e : h = (n, false) := hh
        rw [e] at h2; simp at h2
      | none =>
        by_cases hn : none ∈ G
        · exact ⟨h, mem_iUnion₂.2 ⟨none, hn, hh⟩, hσ⟩
        · exfalso
          obtain ⟨n, hn'⟩ := (hG.preimage (Option.some_injective ℕ).injOn).exists_notMem
          obtain ⟨-, k, hk, hkn, -⟩ := hs n (show ∅ ∈ D (Prod.fst ∘ id) ∅ (B none) n from
            ⟨by simp, (n, true), rfl, rfl, by simp⟩)
          obtain ⟨x', hx', hk'⟩ := mem_iUnion₂.1 hk
          cases x' with
          | none => exact hn hx'
          | some m =>
            have e : k = (m, false) := hk'
            have e' : k.1 = n := hkn
            rw [e] at e'
            have e'' : m = n := e'
            subst e''
            exact hn' hx'
  · intro h
    obtain ⟨y, E, ⟨hE, -⟩, k⟩ := h none trivial true ∅ ⟨by simp, (0, true), rfl, true, fun _ => rfl, rfl, by simp⟩
    obtain ⟨-, l, hl, z', hσ, e, -⟩ := k (some y) trivial
      ⟨hE, (y, false), rfl, rfl, fun ψ hψ => (hE (Finset.mem_coe.2 hψ)).elim⟩
    have hl' : l = (y, false) := hl
    subst hl'
    have := hσ e
    simp at this

end InfiniteBlock

open Cascade.Histories.Records.Examples in
/-- Everything finite, and only the single blocks supplied: the block criterion fails. -/
theorem single_blocks :
    StepDet (Unions (fun h : Bool => {h}) {G | ∃ b, G = {b}}) id TypeIndexedRefutation.σ id
        TypeIndexedRefutation.w TypeNotMinimal.Ψ ∧
      ¬ Block id TypeIndexedRefutation.σ id TypeIndexedRefutation.w TypeNotMinimal.Ψ
        (fun h : Bool => {h}) univ := by
  refine ⟨?_, fun h => TypeIndexedRefutation.typeT_not_enough.2 (block_singletons_iff.1 h)⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ e
  simp only [biUnion_singleton] at e ⊢
  have key : ∀ a b : Bool, D (TypeIndexedRefutation.w ∘ id) TypeNotMinimal.Ψ {a} =
      D (TypeIndexedRefutation.w ∘ id) TypeNotMinimal.Ψ {b} → a = true → b = true := by
    rintro a b e rfl
    have hm : ({{true}} : Finset (Set Bool)) ∈ D (TypeIndexedRefutation.w ∘ id) TypeNotMinimal.Ψ {true} () :=
      ⟨by simp [TypeNotMinimal.Ψ], true, rfl, rfl, by simp⟩
    rw [e] at hm
    obtain ⟨-, k, hk, -, hs⟩ := hm
    have hk' : k = b := hk
    exact hk' ▸ hs {true} (by simp)
  rw [Bool.eq_iff_iff.2 ⟨key a b e, key b a e.symm⟩]

end Research.DeclaredUnions
