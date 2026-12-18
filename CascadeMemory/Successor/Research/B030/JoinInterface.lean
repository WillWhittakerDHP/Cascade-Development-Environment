import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Set.Image
import Cascade.Assembly

/-!
# The join interface of reading kernels (B030)

Setting: a carrier type `S`, readings `v i : S → L i`. The kernel setoid of `v i` is
`Setoid.ker (v i)` (Mathlib). For a pair `i j` the *join interface* is the setoid
`ker (v i) ⊔ ker (v j)` (Mathlib's setoid lattice: the equivalence closure of the union).

1. Pushout interface: the join quotient receives both readings, and every sound equality
   interface factors through it uniquely.
2. Exactness of the pairwise interface: co-occurrence `K` is contained in join-class
   agreement `Kσ`; equality holds iff `K` is difunctional (`Cascade.Assembly.Difunctional`)
   iff the two kernels permute iff two-reading gluing holds iff `K` is equality of two
   single-valued interface readouts (`Cascade.Assembly.difunctional_iff_readouts`).
3. Ear elimination: adding a reading `i` to a set `R` whose join-consistent families are
   realized preserves realization, under the two kernel conditions; corollary by induction.
-/

namespace Research.B030.JoinInterface

open Setoid

/-! ## Two setoids permuting, and their join -/

section Permute
variable {S : Type*}

/-- Two setoids permute as relations: `r ∘ q = q ∘ r`. -/
def Permute (r q : Setoid S) : Prop := Relation.Comp ⇑r ⇑q = Relation.Comp ⇑q ⇑r

theorem permute_iff {r q : Setoid S} :
    Permute r q ↔ ∀ s u, (∃ t, r s t ∧ q t u) ↔ (∃ t, q s t ∧ r t u) := by
  constructor
  · intro h s u
    have := congrFun (congrFun h s) u
    exact Iff.of_eq this
  · intro h
    funext s u
    exact propext (h s u)

/-- **Permuting setoids join by composition.** If `r` and `q` permute, then
`(r ⊔ q) s u ↔ ∃ t, r s t ∧ q t u`. -/
theorem sup_rel_iff_of_permute {r q : Setoid S} (h : Permute r q) {s u : S} :
    (r ⊔ q) s u ↔ ∃ t, r s t ∧ q t u := by
  have hp := permute_iff.mp h
  constructor
  · intro hsu
    let T : Setoid S :=
      { r := fun s u => ∃ t, r s t ∧ q t u
        iseqv :=
          { refl := fun s => ⟨s, r.refl' s, q.refl' s⟩
            symm := by
              rintro s u ⟨t, h1, h2⟩
              exact (hp u s).mpr ⟨t, q.symm' h2, r.symm' h1⟩
            trans := by
              rintro s u w ⟨t1, h1, h2⟩ ⟨t2, h3, h4⟩
              obtain ⟨m, hm1, hm2⟩ := (hp t1 t2).mpr ⟨u, h2, h3⟩
              exact ⟨m, r.trans' h1 hm1, q.trans' hm2 h4⟩ } }
    have hr : r ≤ T := Setoid.le_def.mpr fun {x y} hxy => ⟨y, hxy, q.refl' y⟩
    have hq : q ≤ T := Setoid.le_def.mpr fun {x y} hxy => ⟨x, r.refl' x, hxy⟩
    exact Setoid.le_def.mp (sup_le hr hq) hsu
  · rintro ⟨t, h1, h2⟩
    exact (r ⊔ q).trans' (Setoid.le_def.mp le_sup_left h1) (Setoid.le_def.mp le_sup_right h2)

end Permute

/-! ## The setting -/

variable {S : Type} {ι : Type*} {L : ι → Type} (v : ∀ i, S → L i)

/-- The join interface of readings `i` and `j`: `ker (v i) ⊔ ker (v j)`. -/
def joinSetoid (i j : ι) : Setoid S := ker (v i) ⊔ ker (v j)

/-- Image of a local set `A` (along a reading `f`) in the quotient by `r`. -/
def jimg (r : Setoid S) {β : Type*} (f : S → β) (A : Set β) : Set (Quotient r) :=
  Quotient.mk r '' (f ⁻¹' A)

/-- The kernel of the readings in `R`: `⨅ k ∈ R, ker (v k)`. -/
def kerOn (R : Set ι) : Setoid S := ⨅ k ∈ R, ker (v k)

/-- Cases compatible with a family on `R`: `C_R(e) = {s | ∀ k ∈ R, v k s ∈ e k}`. -/
def CR (R : Set ι) (e : ∀ i, Set (L i)) : Set S := {s | ∀ k ∈ R, v k s ∈ e k}

/-- Each local set on `R` is attainable: `e k ⊆ range (v k)`. -/
def Attainable (R : Set ι) (e : ∀ i, Set (L i)) : Prop := ∀ k ∈ R, e k ⊆ Set.range (v k)

/-- Join-consistency on `R`: for distinct `k l ∈ R`, the images of `e k` and `e l` in the
join quotient of `ker (v k) ⊔ ker (v l)` agree. -/
def JoinConsistent (R : Set ι) (e : ∀ i, Set (L i)) : Prop :=
  ∀ k ∈ R, ∀ l ∈ R, k ≠ l →
    jimg (joinSetoid v k l) (v k) (e k) = jimg (joinSetoid v k l) (v l) (e l)

/-- Realization on `R`: `v k '' C_R(e) = e k` for every `k ∈ R`. -/
def RealizedOn (R : Set ι) (e : ∀ i, Set (L i)) : Prop := ∀ k ∈ R, v k '' CR v R e = e k

variable {v}

theorem joinSetoid_of_left {i j : ι} {s t : S} (h : v i s = v i t) : joinSetoid v i j s t :=
  Setoid.le_def.mp le_sup_left (ker_def.mpr h)

theorem joinSetoid_of_right {i j : ι} {s t : S} (h : v j s = v j t) : joinSetoid v i j s t :=
  Setoid.le_def.mp le_sup_right (ker_def.mpr h)

theorem kerOn_rel {R : Set ι} {s t : S} : kerOn v R s t ↔ ∀ k ∈ R, v k s = v k t := by
  constructor
  · intro h k hk
    exact ker_def.mp (Setoid.le_def.mp (iInf₂_le k hk : kerOn v R ≤ ker (v k)) h)
  · intro h
    have hle : ker (fun s (k : R) => v k s) ≤ kerOn v R :=
      le_iInf₂ fun k hk => Setoid.le_def.mpr fun {x y} hxy =>
        ker_def.mpr (congrFun (ker_def.mp hxy) ⟨k, hk⟩)
    exact Setoid.le_def.mp hle (ker_def.mpr (funext fun k => h k k.2))

theorem mem_jimg {r : Setoid S} {β : Type*} {f : S → β} {A : Set β} {q : Quotient r} :
    q ∈ jimg r f A ↔ ∃ s, f s ∈ A ∧ Quotient.mk r s = q := Iff.rfl

/-- Equality of join images, pointwise. -/
theorem jimg_eq_iff {r : Setoid S} {β γ : Type*} {f : S → β} {g : S → γ} {A : Set β}
    {B : Set γ} :
    jimg r f A = jimg r g B ↔
      (∀ s, f s ∈ A → ∃ t, g t ∈ B ∧ r s t) ∧ (∀ t, g t ∈ B → ∃ s, f s ∈ A ∧ r s t) := by
  constructor
  · intro h
    constructor
    · intro s hs
      have hq : Quotient.mk r s ∈ jimg r g B := h ▸ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, htq⟩ := hq
      exact ⟨t, ht, r.symm' (Quotient.exact htq)⟩
    · intro t ht
      have hq : Quotient.mk r t ∈ jimg r f A := h.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hsq⟩ := hq
      exact ⟨s, hs, Quotient.exact hsq⟩
  · rintro ⟨h1, h2⟩
    ext q
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, ht, hst⟩ := h1 s hs
      exact ⟨t, ht, Quotient.sound (r.symm' hst)⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hst⟩ := h2 t ht
      exact ⟨s, hs, Quotient.sound hst⟩

/-- Computing a join setoid from a class function `c`: if `c` is constant on both kernels and
any two cases with the same `c`-value are linked by a chain of at most two kernel steps, then
the join is the kernel of `c`. (Used to make finite examples decidable.) -/
theorem joinSetoid_iff_of_class {i j : ι} {γ : Type*} (c : S → γ)
    (hi : ∀ s t, v i s = v i t → c s = c t) (hj : ∀ s t, v j s = v j t → c s = c t)
    (hch : ∀ s t, c s = c t →
      ∃ m, (v i s = v i m ∨ v j s = v j m) ∧ (v i m = v i t ∨ v j m = v j t))
    {s t : S} : joinSetoid v i j s t ↔ c s = c t := by
  constructor
  · intro h
    have hle : joinSetoid v i j ≤ ker c := by
      apply sup_le
      · exact Setoid.le_def.mpr fun {x y} hxy => ker_def.mpr (hi x y (ker_def.mp hxy))
      · exact Setoid.le_def.mpr fun {x y} hxy => ker_def.mpr (hj x y (ker_def.mp hxy))
    exact ker_def.mp (Setoid.le_def.mp hle h)
  · intro h
    obtain ⟨m, h1, h2⟩ := hch s t h
    have e1 : joinSetoid v i j s m := by
      rcases h1 with h1 | h1
      · exact joinSetoid_of_left h1
      · exact joinSetoid_of_right h1
    have e2 : joinSetoid v i j m t := by
      rcases h2 with h2 | h2
      · exact joinSetoid_of_left h2
      · exact joinSetoid_of_right h2
    exact (joinSetoid v i j).trans' e1 e2

/-- Realization, pointwise, for attainable families. -/
theorem realizedOn_iff {R : Set ι} {e : ∀ i, Set (L i)} (hA : Attainable v R e) :
    RealizedOn v R e ↔ ∀ k ∈ R, ∀ s, v k s ∈ e k → ∃ u ∈ CR v R e, v k u = v k s := by
  constructor
  · intro h k hk s hs
    rw [← h k hk] at hs
    exact hs
  · intro h k hk
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩; exact hs k hk
    · intro a ha
      obtain ⟨s, rfl⟩ := hA k hk ha
      exact h k hk s ha

/-! ## 1. Pushout interface -/

section Pushout
variable (v)

/-- The join-class map on the image of `v i`. -/
noncomputable def pushL (i j : ι) (a : Set.range (v i)) : Quotient (joinSetoid v i j) :=
  Quotient.mk _ a.2.choose

/-- The join-class map on the image of `v j`. -/
noncomputable def pushR (i j : ι) (b : Set.range (v j)) : Quotient (joinSetoid v i j) :=
  Quotient.mk _ b.2.choose

variable {v}

/-- **The join quotient receives both readings:** `pushL ∘ v i = Quotient.mk = pushR ∘ v j`. -/
theorem pushL_apply (i j : ι) (s : S) :
    pushL v i j ⟨v i s, s, rfl⟩ = Quotient.mk _ s := by
  unfold pushL
  apply Quotient.sound
  exact joinSetoid_of_left (Exists.choose_spec (⟨s, rfl⟩ : ∃ t, v i t = v i s))

theorem pushR_apply (i j : ι) (s : S) :
    pushR v i j ⟨v j s, s, rfl⟩ = Quotient.mk _ s := by
  unfold pushR
  apply Quotient.sound
  exact joinSetoid_of_right (Exists.choose_spec (⟨s, rfl⟩ : ∃ t, v j t = v j s))

theorem push_commute (i j : ι) (s : S) :
    pushL v i j ⟨v i s, s, rfl⟩ = pushR v i j ⟨v j s, s, rfl⟩ := by
  rw [pushL_apply, pushR_apply]

/-- **Plain form.** Any sound equality interface (`f' ∘ v i = g' ∘ v j` on `S`) is implied by
join-interface agreement: join-related cases have equal interface values. -/
theorem sound_interface_of_join {i j : ι} {β : Type*} {f' : L i → β} {g' : L j → β}
    (h : ∀ s, f' (v i s) = g' (v j s)) {s t : S} (hst : joinSetoid v i j s t) :
    f' (v i s) = g' (v j t) := by
  have hle : joinSetoid v i j ≤ ker (fun s => f' (v i s)) := by
    apply sup_le
    · exact Setoid.le_def.mpr fun {x y} hxy => ker_def.mpr (by rw [ker_def.mp hxy])
    · exact Setoid.le_def.mpr fun {x y} hxy => ker_def.mpr (by rw [h x, h y, ker_def.mp hxy])
  rw [ker_def.mp (Setoid.le_def.mp hle hst), h t]

/-- **Pushout (finest sound interface).** For any `f', g'` into any type with
`f' ∘ v i = g' ∘ v j` on `S`, there is a unique map `φ` out of the join quotient with
`φ ∘ pushL = f'` and `φ ∘ pushR = g'` on the images. -/
theorem pushout_universal {i j : ι} {β : Type*} (f' : L i → β) (g' : L j → β)
    (h : ∀ s, f' (v i s) = g' (v j s)) :
    ∃! φ : Quotient (joinSetoid v i j) → β,
      (∀ a : Set.range (v i), φ (pushL v i j a) = f' a) ∧
      (∀ b : Set.range (v j), φ (pushR v i j b) = g' b) := by
  let φ : Quotient (joinSetoid v i j) → β :=
    Quotient.lift (fun s => f' (v i s)) fun s t hst => by
      rw [sound_interface_of_join h hst, h t]
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, s, rfl⟩
    show φ (pushL v i j ⟨v i s, s, rfl⟩) = f' (v i s)
    rw [pushL_apply]; rfl
  · rintro ⟨b, s, rfl⟩
    show φ (pushR v i j ⟨v j s, s, rfl⟩) = g' (v j s)
    rw [pushR_apply]; exact h s
  · rintro ψ ⟨hψ, -⟩
    funext q
    induction q using Quotient.inductionOn with
    | h s =>
      have := hψ ⟨v i s, s, rfl⟩
      rw [pushL_apply] at this
      rw [this]; rfl

end Pushout

/-! ## 2. Exactness of the pairwise interface -/

section Exactness

/-- Co-occurrence: `K a b ↔ ∃ s, v i s = a ∧ v j s = b`. -/
def K (v : ∀ i, S → L i) (i j : ι) : L i → L j → Prop := fun a b => ∃ s, v i s = a ∧ v j s = b

/-- Join-class agreement on the images. -/
def Kσ (v : ∀ i, S → L i) (i j : ι) : L i → L j → Prop :=
  fun a b => ∃ s t, v i s = a ∧ v j t = b ∧ joinSetoid v i j s t

/-- Two-reading gluing: every pair of attainable sets with equal join images is realized. -/
def TwoGlue (v : ∀ i, S → L i) (i j : ι) : Prop :=
  ∀ (A : Set (L i)) (B : Set (L j)), A ⊆ Set.range (v i) → B ⊆ Set.range (v j) →
    jimg (joinSetoid v i j) (v i) A = jimg (joinSetoid v i j) (v j) B →
    v i '' {s | v i s ∈ A ∧ v j s ∈ B} = A ∧ v j '' {s | v i s ∈ A ∧ v j s ∈ B} = B

theorem K_le_Kσ (i j : ι) (a : L i) (b : L j) : K v i j a b → Kσ v i j a b := by
  rintro ⟨s, rfl, rfl⟩
  exact ⟨s, s, rfl, rfl, (joinSetoid v i j).refl' s⟩

/-- `Kσ` is always difunctional. -/
theorem Kσ_difunctional (i j : ι) : Cascade.Assembly.Difunctional (Kσ v i j) := by
  rintro x x' y y' ⟨s1, t1, rfl, rfl, h1⟩ ⟨s2, t2, h2x, h2y, h2⟩ ⟨s3, t3, h3x, rfl, h3⟩
  refine ⟨s1, t3, rfl, rfl, ?_⟩
  have e1 : joinSetoid v i j t1 t2 := joinSetoid_of_right h2y.symm
  have e2 : joinSetoid v i j s2 s3 := joinSetoid_of_left (h2x.trans h3x.symm)
  exact (joinSetoid v i j).trans' h1 <| (joinSetoid v i j).trans' e1 <|
    (joinSetoid v i j).trans' ((joinSetoid v i j).symm' h2) <| (joinSetoid v i j).trans' e2 h3

/-- Difunctional co-occurrence is closed under the join. -/
theorem Kσ_le_K_of_difunctional {i j : ι} (hd : Cascade.Assembly.Difunctional (K v i j))
    (a : L i) (b : L j) : Kσ v i j a b → K v i j a b := by
  rintro ⟨s, t, rfl, rfl, hst⟩
  let P : Setoid S :=
    { r := fun s t => K v i j (v i s) (v j t)
      iseqv :=
        { refl := fun s => ⟨s, rfl, rfl⟩
          symm := fun {s t} h => hd _ _ _ _ ⟨t, rfl, rfl⟩ h ⟨s, rfl, rfl⟩
          trans := fun {s t u} h1 h2 => hd _ _ _ _ h1 ⟨t, rfl, rfl⟩ h2 } }
  have hle : joinSetoid v i j ≤ P := by
    apply sup_le
    · exact Setoid.le_def.mpr fun {x y} hxy => ⟨y, (ker_def.mp hxy).symm, rfl⟩
    · exact Setoid.le_def.mpr fun {x y} hxy => ⟨x, rfl, ker_def.mp hxy⟩
  exact Setoid.le_def.mp hle hst

/-- **`K = Kσ` iff `K` is difunctional.** -/
theorem K_eq_Kσ_iff_difunctional (i j : ι) :
    K v i j = Kσ v i j ↔ Cascade.Assembly.Difunctional (K v i j) := by
  constructor
  · intro h; rw [h]; exact Kσ_difunctional i j
  · intro hd
    funext a b
    exact propext ⟨K_le_Kσ i j a b, Kσ_le_K_of_difunctional hd a b⟩

/-- **Via the foundation:** `K = Kσ` iff `K` is equality of single interface values, by
`Cascade.Assembly.difunctional_iff_readouts`. -/
theorem K_eq_Kσ_iff_readouts (i j : ι) :
    K v i j = Kσ v i j ↔
      ∃ (I : Type) (f : L i → I) (g : L j → I), ∀ x y, K v i j x y ↔ f x = g y := by
  rw [K_eq_Kσ_iff_difunctional, Cascade.Assembly.difunctional_iff_readouts]

/-- **Difunctional iff the two kernels permute.** -/
theorem difunctional_iff_permute (i j : ι) :
    Cascade.Assembly.Difunctional (K v i j) ↔ Permute (ker (v i)) (ker (v j)) := by
  rw [permute_iff]
  constructor
  · intro hd
    have half : ∀ {a b : ι} (hd' : Cascade.Assembly.Difunctional (K v a b)) (s u : S),
        (∃ t, ker (v a) s t ∧ ker (v b) t u) → (∃ t, ker (v b) s t ∧ ker (v a) t u) := by
      rintro a b hd' s u ⟨t, h1, h2⟩
      rw [ker_def] at h1 h2
      obtain ⟨t', h3, h4⟩ := hd' (v a u) (v a s) (v b u) (v b s) ⟨u, rfl, rfl⟩
        ⟨t, h1.symm, h2⟩ ⟨s, rfl, rfl⟩
      exact ⟨t', ker_def.mpr h4.symm, ker_def.mpr h3⟩
    have hd2 : Cascade.Assembly.Difunctional (K v j i) := by
      rintro x x' y y' ⟨s1, h1, h1'⟩ ⟨s2, h2, h2'⟩ ⟨s3, h3, h3'⟩
      obtain ⟨u, hu, hu'⟩ := hd y' y x' x ⟨s3, h3', h3⟩ ⟨s2, h2', h2⟩ ⟨s1, h1', h1⟩
      exact ⟨u, hu', hu⟩
    exact fun s u => ⟨half hd s u, half hd2 s u⟩
  · intro hp
    rintro x x' y y' ⟨s1, rfl, rfl⟩ ⟨s2, h2x, h2y⟩ ⟨s3, h3x, rfl⟩
    obtain ⟨t, ht1, ht2⟩ := (hp s1 s3).mpr
      ⟨s2, ker_def.mpr h2y.symm, ker_def.mpr (h2x.trans h3x.symm)⟩
    exact ⟨t, (ker_def.mp ht1).symm, ker_def.mp ht2⟩

/-- **Difunctional iff two-reading gluing.** -/
theorem difunctional_iff_twoGlue (i j : ι) :
    Cascade.Assembly.Difunctional (K v i j) ↔ TwoGlue v i j := by
  constructor
  · intro hd A B hA hB hAB
    have hK := Kσ_le_K_of_difunctional hd
    constructor
    · apply Set.Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩; exact hs.1
      · intro a ha
        obtain ⟨s0, rfl⟩ := hA ha
        have hq : Quotient.mk _ s0 ∈ jimg (joinSetoid v i j) (v j) B := hAB ▸ ⟨s0, ha, rfl⟩
        obtain ⟨t, htB, htq⟩ := hq
        obtain ⟨u, hu1, hu2⟩ := hK _ _ ⟨s0, t, rfl, rfl, (joinSetoid v i j).symm' (Quotient.exact htq)⟩
        exact ⟨u, ⟨hu1 ▸ ha, hu2 ▸ htB⟩, hu1⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩; exact hs.2
      · intro b hb
        obtain ⟨t0, rfl⟩ := hB hb
        have hq : Quotient.mk _ t0 ∈ jimg (joinSetoid v i j) (v i) A := hAB.symm ▸ ⟨t0, hb, rfl⟩
        obtain ⟨s, hsA, hsq⟩ := hq
        obtain ⟨u, hu1, hu2⟩ := hK _ _ ⟨s, t0, rfl, rfl, Quotient.exact hsq⟩
        exact ⟨u, ⟨hu1 ▸ hsA, hu2 ▸ hb⟩, hu2⟩
  · intro hg
    rintro x x' y y' ⟨s1, rfl, rfl⟩ ⟨s2, h2x, h2y⟩ ⟨s3, h3x, rfl⟩
    have h13 : joinSetoid v i j s1 s3 :=
      (joinSetoid v i j).trans' (joinSetoid_of_right h2y.symm)
        (joinSetoid_of_left (h2x.trans h3x.symm))
    have himg : jimg (joinSetoid v i j) (v i) {v i s1} = jimg (joinSetoid v i j) (v j) {v j s3} := by
      ext q
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s3, rfl, Quotient.sound ?_⟩
        exact (joinSetoid v i j).symm' <| (joinSetoid v i j).trans' (joinSetoid_of_left hs) h13
      · rintro ⟨t, ht, rfl⟩
        refine ⟨s1, rfl, Quotient.sound ?_⟩
        exact (joinSetoid v i j).trans' h13 (joinSetoid_of_right ht.symm)
    have hA : ({v i s1} : Set (L i)) ⊆ Set.range (v i) := by
      rintro _ rfl; exact ⟨s1, rfl⟩
    have hB : ({v j s3} : Set (L j)) ⊆ Set.range (v j) := by
      rintro _ rfl; exact ⟨s3, rfl⟩
    have := (hg _ _ hA hB himg).1
    have hx : v i s1 ∈ v i '' {s | v i s ∈ ({v i s1} : Set (L i)) ∧ v j s ∈ ({v j s3} : Set (L j))} := by
      rw [this]; rfl
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := hx
    exact ⟨u, hu, hu2⟩

end Exactness

/-! ## 3. Ear elimination -/

section Ear

/-- **Ear elimination step.** Let `i ∉ R`, `j ∈ R`, with
(a) `ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j)` and
(b) `ker (v i)` and `kerOn v R` permute.
If every attainable join-consistent family on `R` is realized, then so is every attainable
join-consistent family on `insert i R`. -/
theorem ear_step {R : Set ι} {i j : ι} (hi : i ∉ R) (hj : j ∈ R)
    (ha : ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j))
    (hb : Permute (ker (v i)) (kerOn v R))
    (hR : ∀ e, Attainable v R e → JoinConsistent v R e → RealizedOn v R e) :
    ∀ e, Attainable v (insert i R) e → JoinConsistent v (insert i R) e →
      RealizedOn v (insert i R) e := by
  intro e hA hJ
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hRe : RealizedOn v R e :=
    hR e (fun k hk => hA k (Or.inr hk))
      (fun k hk l hl hkl => hJ k (Or.inr hk) l (Or.inr hl) hkl)
  have hJij := hJ i (Or.inl rfl) j (Or.inr hj) hij
  have key : ∀ s0 t, v i s0 ∈ e i → t ∈ CR v R e → joinSetoid v i j s0 t →
      ∃ u ∈ CR v (insert i R) e, v i u = v i s0 ∧ ∀ k ∈ R, v k u = v k t := by
    intro s0 t hs0 ht hst
    have h' : (ker (v i) ⊔ kerOn v R) s0 t := by rw [ha]; exact hst
    obtain ⟨u, h1, h2⟩ := (sup_rel_iff_of_permute hb).mp h'
    rw [ker_def] at h1
    rw [kerOn_rel] at h2
    refine ⟨u, ?_, h1.symm, h2⟩
    intro k hk
    rcases Set.mem_insert_iff.mp hk with hki | hkR
    · subst hki; rw [← h1]; exact hs0
    · rw [h2 k hkR]; exact ht k hkR
  intro k hk
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hs k hk
  · intro a ha'
    rcases Set.mem_insert_iff.mp hk with hki | hkR
    · subst hki
      obtain ⟨s0, rfl⟩ := hA k (Or.inl rfl) ha'
      have hq : Quotient.mk _ s0 ∈ jimg (joinSetoid v k j) (v j) (e j) := hJij ▸ ⟨s0, ha', rfl⟩
      obtain ⟨s1, hs1, hq1⟩ := hq
      have hs1' : v j s1 ∈ v j '' CR v R e := by rw [hRe j hj]; exact hs1
      obtain ⟨t, ht, htj⟩ := hs1'
      have hst : joinSetoid v k j s0 t :=
        (joinSetoid v k j).trans' ((joinSetoid v k j).symm' (Quotient.exact hq1))
          (joinSetoid_of_right htj.symm)
      obtain ⟨u, hu, hui, -⟩ := key s0 t ha' ht hst
      exact ⟨u, hu, hui⟩
    · rw [← hRe k hkR] at ha'
      obtain ⟨t, ht, rfl⟩ := ha'
      have hq : Quotient.mk _ t ∈ jimg (joinSetoid v i j) (v i) (e i) :=
        hJij.symm ▸ ⟨t, ht j hj, rfl⟩
      obtain ⟨s0, hs0, hq0⟩ := hq
      obtain ⟨u, hu, -, hR'⟩ := key s0 t hs0 ht (Quotient.exact hq0)
      exact ⟨u, hu, hR' k hkR⟩

variable (v) in
/-- Index sets reachable from a single index by ear steps. -/
inductive Eliminable : Set ι → Prop
  | single (j : ι) : Eliminable {j}
  | step {R : Set ι} {i j : ι} : i ∉ R → j ∈ R →
      ker (v i) ⊔ kerOn v R = ker (v i) ⊔ ker (v j) →
      Permute (ker (v i)) (kerOn v R) → Eliminable R → Eliminable (insert i R)

/-- A single reading: every attainable family is realized. -/
theorem realizedOn_single (j : ι) (e : ∀ i, Set (L i)) (hA : Attainable v {j} e) :
    RealizedOn v {j} e := by
  intro k hk
  rw [Set.mem_singleton_iff] at hk
  subst hk
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hs k rfl
  · intro a ha
    obtain ⟨s, rfl⟩ := hA k rfl ha
    refine ⟨s, ?_, rfl⟩
    intro l hl
    rw [Set.mem_singleton_iff] at hl
    subst hl; exact ha

/-- **Corollary (ear elimination).** If `R` is eliminable down to a single index, every
attainable join-consistent family on `R` is realized. -/
theorem realizedOn_of_eliminable {R : Set ι} (hE : Eliminable v R) :
    ∀ e, Attainable v R e → JoinConsistent v R e → RealizedOn v R e := by
  induction hE with
  | single j => exact fun e hA _ => realizedOn_single j e hA
  | step hi hj ha hb _ ih => exact ear_step hi hj ha hb ih

/-- **Injective readings.** If every reading is injective, every attainable join-consistent
family (on all indices) is realized. -/
theorem realized_of_injective (hinj : ∀ i, Function.Injective (v i)) (e : ∀ i, Set (L i))
    (hA : Attainable v Set.univ e) (hJ : JoinConsistent v Set.univ e) :
    RealizedOn v Set.univ e := by
  have hbot : ∀ k l, ∀ {s t : S}, joinSetoid v k l s t → s = t := by
    intro k l s t h
    have hk : ker (v k) = ⊥ := by
      ext x y; rw [ker_def]; exact ⟨fun h => hinj k h, fun h => h ▸ rfl⟩
    have hl : ker (v l) = ⊥ := by
      ext x y; rw [ker_def]; exact ⟨fun h => hinj l h, fun h => h ▸ rfl⟩
    unfold joinSetoid at h
    rw [hk, hl, sup_idem] at h
    exact h
  intro k _
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hs k trivial
  · intro a ha
    obtain ⟨s0, rfl⟩ := hA k trivial ha
    refine ⟨s0, ?_, rfl⟩
    intro l _
    by_cases hkl : k = l
    · subst hkl; exact ha
    · have hq : Quotient.mk _ s0 ∈ jimg (joinSetoid v k l) (v l) (e l) :=
        hJ k trivial l trivial hkl ▸ ⟨s0, ha, rfl⟩
      obtain ⟨t, ht, htq⟩ := hq
      rw [hbot k l (Quotient.exact htq)] at ht
      exact ht

end Ear

end Research.B030.JoinInterface
