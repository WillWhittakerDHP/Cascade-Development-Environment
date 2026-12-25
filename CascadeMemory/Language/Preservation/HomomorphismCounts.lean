import Cascade.Language.Preservation
import Mathlib.Basic.Finite.Sum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting homomorphisms determines a finite interpretation

Two finite interpretations that receive equally many homomorphisms from every finite interpretation are isomorphic
(`iso_iff_card_hom_eq`).  The tests may be restricted to any class that contains both and is closed under
images of maps, such as the visible interpretations.  Whether a homomorphism exists, in place of their number,
determines an interpretation only up to homomorphic equivalence (`Hom.id` and `Hom.comp`; `isolated_addition_counted`
separates the two relations).  Injective homomorphisms both ways between finite interpretations are isomorphisms
(`iso_of_injective_homs`); with `f = g` this says that an injective endomorphism is an automorphism.

For graphs, as interpretations of one relation symbol, `iso_iff_card_hom_eq` with every interpretation as a test is the
theorem of Lovász, *Operations with structures* (SRC-0089), as reported by Dell, Grohe and Rattan (SRC-0327, arXiv
1802.08876v2, p. 1).  Tests that are not graphs add nothing there: each has no homomorphism to a graph, or the same ones
as some graph.

A finite interpretation is a **core** when each of its endomorphisms is injective (`IsCore`).  Every finite
interpretation retracts onto a core (`exists_retract_isCore`), and two are homomorphically equivalent iff their cores
are isomorphic (`homEquiv_iff_cores_iso`), so the core is determined up to isomorphism.  On graphs
`IsCore` is the notion of Hell and Nešetřil, *The core of a graph* (SRC-0090), as reported by Čertík, Feldmann, Nešetřil
and Rzążewski (SRC-0336, arXiv 2511.23099v1, p. 5): no endomorphism fails to be surjective.
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} {E E' : Type}

/-- The image of an interpretation under a map of its elements. -/
def Interp.image (T : Interp σ E) (f : E → E') : Interp σ E' :=
  ⟨fun s => f '' T.dom s, fun c => (T.const c).map f, fun r es => ∃ ds, T.holds r ds ∧ ds.map f = es⟩

namespace Hom

variable {T : Interp σ E} {I : Interp σ E'}

theorem ext_toFun {f g : Hom T I} (h : f.toFun = g.toFun) : f = g := by cases f; cases g; cases h; rfl

instance [Finite E] [Finite E'] : Finite (Hom T I) := Finite.of_injective toFun fun _ _ => ext_toFun

/-- Homomorphisms with a given kernel are the injective ones from the image under its quotient map. -/
def kerEquiv (θ : Setoid E) : {f : Hom T I // Setoid.ker f.toFun = θ} ≃
    {g : Hom (T.image (Quotient.mk θ)) I // Function.Injective g.toFun} where
  toFun f := ⟨⟨Quotient.lift f.1.toFun fun a b h => by exact f.2.ge h,
      by rintro s _ ⟨e, he, rfl⟩; exact f.1.dom s e he,
      by
        intro c e he
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 he
        exact f.1.const c d hd,
      by rintro r _ ⟨ds, h, rfl⟩; rw [List.map_map]; exact f.1.holds r ds h⟩, by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound (f.2.le h)⟩
  invFun g := ⟨⟨g.1.toFun ∘ Quotient.mk θ, fun s e he => g.1.dom s _ ⟨e, he, rfl⟩,
      fun c e he => g.1.const c _ (by simp [Interp.image, he]),
      fun r es h => by rw [← List.map_map]; exact g.1.holds r _ ⟨es, h, rfl⟩⟩,
    Setoid.ext fun a b => g.2.eq_iff.trans Quotient.eq⟩
  left_inv f := Subtype.ext (ext_toFun rfl)
  right_inv g := Subtype.ext (ext_toFun (funext fun q => Quotient.inductionOn q fun _ => rfl))

end Hom

theorem card_injective_hom_eq {E₁ E₂ : Type} [Finite E₁] [Finite E₂] {I : Interp σ E₁} {J : Interp σ E₂}
    (C : ∀ E : Type, Interp σ E → Prop)
    (hC : ∀ (E E' : Type) (T : Interp σ E) (f : E → E'), f.Surjective → C E T → C E' (T.image f))
    (h : ∀ (E : Type) [Finite E] (T : Interp σ E), C E T → Nat.card (Hom T I) = Nat.card (Hom T J)) :
    ∀ (k : ℕ) (E : Type) [Finite E] (T : Interp σ E), C E T → Nat.card E = k →
      Nat.card {f : Hom T I // Function.Injective f.toFun} = Nat.card {f : Hom T J // Function.Injective f.toFun} := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E _ T hT hk
  have : Finite (Setoid E) := Finite.of_injective (fun θ a b => θ.r a b) fun _ _ e => Setoid.ext fun a b =>
    iff_of_eq (congrFun₂ e a b)
  let _ := Fintype.ofFinite (Setoid E)
  have sum {E' : Type} [Finite E'] (K : Interp σ E') : Nat.card (Hom T K) =
      ∑ θ : Setoid E, Nat.card {f : Hom T K // Setoid.ker f.toFun = θ} := by
    rw [← Nat.card_sigma]; exact Nat.card_congr (Equiv.sigmaFiberEquiv fun f : Hom T K => Setoid.ker f.toFun).symm
  have rest : ∀ θ ∈ Finset.univ.erase (⊥ : Setoid E), Nat.card {f : Hom T I // Setoid.ker f.toFun = θ} =
      Nat.card {f : Hom T J // Setoid.ker f.toFun = θ} := by
    intro θ hθ
    rw [Nat.card_congr (Hom.kerEquiv θ), Nat.card_congr (Hom.kerEquiv θ)]
    refine ih _ ?_ _ _ (hC _ _ T _ Quotient.mk_surjective hT) rfl
    rw [← hk]
    refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ Quotient.mk_surjective) fun e => ?_
    refine (Finset.mem_erase.1 hθ).1 (Setoid.ext fun a b => ⟨fun hab => ?_, fun hab => hab ▸ θ.refl a⟩)
    exact ((Nat.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, e.symm⟩).1 (Quotient.sound hab)
  have := h E T hT
  rw [sum I, sum J, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥),
    Finset.sum_congr rfl rest] at this
  simpa only [Setoid.ker_eq_bot_iff] using Nat.add_right_cancel this

theorem iso_of_injective_homs [Finite E] [Finite E'] {I : Interp σ E} {J : Interp σ E'} (f : Hom I J) (g : Hom J I)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun) :
    ∃ h : Iso I J, ∀ e, h.equiv e = f.toFun e := by
  have hb : Function.Bijective f.toFun := (Nat.bijective_iff_injective_and_card _).2
    ⟨hf, (Nat.card_le_card_of_injective _ hf).antisymm (Nat.card_le_card_of_injective _ hg)⟩
  obtain ⟨r, hr⟩ : ∃ r : Hom J I, ∀ e, r.toFun (f.toFun e) = e := by
    have pow (k : ℕ) : ∃ p : Hom I I, p.toFun = (g.toFun ∘ f.toFun)^[k] := by
      induction k with
      | zero => exact ⟨Hom.id I, rfl⟩
      | succ k ih => obtain ⟨p, hp⟩ := ih; exact ⟨p.comp (g.comp f), by rw [Function.iterate_succ, ← hp]; rfl⟩
    let p := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hg.comp hf))
    obtain ⟨k, hk, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite p)
    obtain ⟨q, hq⟩ := pow (k - 1)
    refine ⟨q.comp g, fun e => ?_⟩
    have : (g.toFun ∘ f.toFun)^[k - 1 + 1] e = e := by
      rw [Nat.sub_add_cancel hk]
      exact (congrFun (Equiv.Perm.iterate_eq_pow p k) e).trans (by rw [hp]; rfl)
    rwa [Function.iterate_succ_apply, ← hq] at this
  refine ⟨⟨Equiv.ofBijective _ hb, fun s e => ⟨fun h => hr e ▸ r.dom s _ h, f.dom s e⟩, fun c => ?_, fun r' es =>
    ⟨fun h => ?_, f.holds r' es⟩⟩, fun _ => rfl⟩
  · cases hI : I.const c with
    | some e => exact f.const c e hI
    | none =>
      cases hJ : J.const c with
      | none => rfl
      | some e => rw [r.const c e hJ] at hI; cases hI
  · have := r.holds r' _ h
    rwa [List.map_map, show r.toFun ∘ (Equiv.ofBijective _ hb) = id from funext hr, List.map_id] at this

theorem iso_iff_card_hom_eq [Finite E] [Finite E'] {I : Interp σ E} {J : Interp σ E'}
    (C : ∀ E : Type, Interp σ E → Prop)
    (hC : ∀ (E E' : Type) (T : Interp σ E) (f : E → E'), f.Surjective → C E T → C E' (T.image f))
    (hI : C E I) (hJ : C E' J) : Nonempty (Iso I J) ↔
      ∀ (D : Type) [Finite D] (T : Interp σ D), C D T → Nat.card (Hom T I) = Nat.card (Hom T J) := by
  constructor
  · rintro ⟨e⟩ D _ T -
    have inj (T : Interp σ D) : Function.Injective fun f : Hom T I => e.toHom.comp f := fun f g h =>
      Hom.ext_toFun (funext fun d => e.equiv.injective (congrFun (congrArg Hom.toFun h) d))
    refine Nat.card_congr (Equiv.ofBijective _ ⟨inj T, fun g => ⟨⟨e.equiv.symm ∘ g.toFun, ?_, ?_, ?_⟩, ?_⟩⟩)
    · intro s d hd; rw [← e.dom_iff]; simpa using g.dom s d hd
    · intro c d hd
      have := g.const c d hd
      rw [e.const_eq, Option.map_eq_some_iff] at this
      obtain ⟨a, ha, h⟩ := this
      simp [ha, ← h]
    · intro r ds hd; rw [← e.holds_iff]; simpa [List.map_map, Function.comp_def] using g.holds r ds hd
    · exact Hom.ext_toFun (funext fun d => e.equiv.apply_symm_apply _)
  · intro h
    have key (D : Type) [Finite D] (T : Interp σ D) (hT : C D T) := card_injective_hom_eq C hC h _ D T hT rfl
    have h₁ : 0 < Nat.card {f : Hom I J // Function.Injective f.toFun} :=
      key E I hI ▸ Nat.card_pos_iff.2 ⟨⟨Hom.id I, Function.injective_id⟩, inferInstance⟩
    have h₂ : 0 < Nat.card {f : Hom J I // Function.Injective f.toFun} :=
      key E' J hJ ▸ Nat.card_pos_iff.2 ⟨⟨Hom.id J, Function.injective_id⟩, inferInstance⟩
    obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.1 h₁).1
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 h₂).1
    exact (iso_of_injective_homs f g hf hg).nonempty

/-! ## Cores -/

/-- The inverse isomorphism. -/
def Iso.symm {I : Interp σ E} {J : Interp σ E'} (h : Iso I J) : Iso J I where
  equiv := h.equiv.symm
  dom_iff s e := by simpa using (h.dom_iff s (h.equiv.symm e)).symm
  const_eq c := by simp [h.const_eq]
  holds_iff r es := by rw [← h.holds_iff]; simp

/-- Every endomorphism is injective.  For a finite interpretation this says that every endomorphism is an automorphism
(`iso_of_injective_homs`); infinite cores are usually defined by a stronger condition. -/
def IsCore (I : Interp σ E) : Prop := ∀ f : Hom I I, Function.Injective f.toFun

theorem exists_retract_isCore [Finite E] (I : Interp σ E) :
    ∃ (F : Type) (_ : Finite F) (K : Interp σ F) (r : Hom I K) (i : Hom K I), IsCore K ∧ r.comp i = Hom.id K := by
  classical
  -- a homomorphically equivalent interpretation with the fewest elements
  have hP : ∃ n, ∃ (F : Type) (_ : Finite F) (K : Interp σ F), HomEquiv I K ∧ Nat.card F = n :=
    ⟨_, E, inferInstance, I, ⟨⟨Hom.id I⟩, ⟨Hom.id I⟩⟩, rfl⟩
  obtain ⟨F, _, K, ⟨⟨a⟩, ⟨b⟩⟩, hc⟩ := Nat.find_spec hP
  have hK : IsCore K := fun f => by
    let g : F → Set.range f.toFun := Set.rangeFactorization f.toFun
    have hg : Function.Surjective g := Set.rangeFactorization_surjective
    let p : Hom K (K.image g) := ⟨g, fun s e he => ⟨e, he, rfl⟩, fun c e he => by simp [Interp.image, he],
      fun r es h => ⟨es, h, rfl⟩⟩
    let q : Hom (K.image g) K := ⟨Subtype.val, by rintro s _ ⟨e, he, rfl⟩; exact f.dom s e he, by
        intro c e he
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 he
        exact f.const c d hd, by
        rintro r _ ⟨ds, h, rfl⟩; rw [List.map_map]; exact f.holds r ds h⟩
    have hle := Nat.find_min' hP ⟨_, inferInstance, K.image g, ⟨⟨p.comp a⟩, ⟨b.comp q⟩⟩, rfl⟩
    have he := (hc.trans_le hle).antisymm (Nat.card_le_card_of_surjective g hg)
    exact fun x y hxy => ((Nat.bijective_iff_surjective_and_card g).2 ⟨hg, he⟩).1 (Subtype.ext hxy)
  obtain ⟨h, hh⟩ := iso_of_injective_homs (a.comp b) (a.comp b) (hK _) (hK _)
  refine ⟨F, inferInstance, K, a, b.comp h.symm.toHom, hK, Hom.ext_toFun (funext fun e => ?_)⟩
  exact (hh _).symm.trans (h.equiv.apply_symm_apply e)

theorem homEquiv_iff_cores_iso {F F' : Type} [Finite F] [Finite F'] {I : Interp σ E} {J : Interp σ E'}
    {K : Interp σ F} {L : Interp σ F'} (hK : IsCore K) (hL : IsCore L) (hIK : HomEquiv I K) (hJL : HomEquiv J L) :
    HomEquiv I J ↔ Nonempty (Iso K L) := by
  obtain ⟨⟨a⟩, ⟨a'⟩⟩ := hIK
  obtain ⟨⟨b⟩, ⟨b'⟩⟩ := hJL
  constructor
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    let u : Hom K L := b.comp (f.comp a')
    let v : Hom L K := a.comp (g.comp b')
    exact (iso_of_injective_homs u v (Function.Injective.of_comp (f := v.toFun) (hK (v.comp u)))
      (Function.Injective.of_comp (f := u.toFun) (hL (u.comp v)))).nonempty
  · rintro ⟨e⟩
    exact ⟨⟨b'.comp (e.toHom.comp a)⟩, ⟨a'.comp (e.symm.toHom.comp b)⟩⟩

end Cascade.Language
