import CascadeMemory.Matching.Capacities
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Logic.Equiv.Basic

/-!
# Covering a relation by rectangles, with capacities at the points

`CapCover T X Y 𝓡` says that the rectangles in `𝓡` have union `T`, and that those through a left point `a` inject into
`X a`, those through a right point `c` into `Y c`.  By `realized_iff_capCover` this is the realization of `T` by
agreement of labels on parts, `X a` and `Y c` being the parts of the ends.  Labels can be taken in `Option` of the left
parts (`realized_iff_option_labels`), so realizability on finite types is decidable.

* Covers pull back along any two maps of the ends (`CapCover.comap`).  A cover can be trimmed so that a point lies in no
  more rectangles than it has edges, with no more rectangles than edges (`CapCover.trim`).  So existence depends only
  on the capacities cut off at the degrees (`exists_of_le`).
* If active right points have one part, a cover exists iff the distinct columns through each `a` inject into `X a`
  (`exists_iff_columns`).  If active points on both sides have one part, iff `T` is difunctional
  (`exists_iff_difunctional`).
* With capacity two on the right the problem contains vertex cover, for graphs whose vertices are told apart by their
  edges (`exists_iff_vertexCover`).
-/

set_option autoImplicit false

namespace Cascade.Matching.CapacitatedCovers

open Assembly.Surgery.DifunctionalReplacement (exists_representatives)

universe a c x y

variable {A : Type a} {C : Type c} {T : A → C → Prop} {X : A → Type x} {Y : C → Type y}
  {𝓡 : Set (Set A × Set C)}

/-- The rectangles in `𝓡` have union `T`; those through a left point `a` inject into `X a`, those through a right
point `c` into `Y c`. -/
structure CapCover (T : A → C → Prop) (X : A → Type x) (Y : C → Type y) (𝓡 : Set (Set A × Set C)) : Prop where
  iff : ∀ a c, T a c ↔ ∃ ρ ∈ 𝓡, a ∈ ρ.1 ∧ c ∈ ρ.2
  left : ∀ a, Nonempty ({ρ // ρ ∈ 𝓡 ∧ a ∈ ρ.1} ↪ X a)
  right : ∀ c, Nonempty ({ρ // ρ ∈ 𝓡 ∧ c ∈ ρ.2} ↪ Y c)

theorem capCover_of_family {I : Type*} (L : I → Set A) (K : I → Set C)
    (h : ∀ a c, T a c ↔ ∃ i, a ∈ L i ∧ c ∈ K i) (hL : ∀ a, Nonempty ({i // a ∈ L i} ↪ X a))
    (hK : ∀ c, Nonempty ({i // c ∈ K i} ↪ Y c)) : CapCover T X Y (Set.range fun i => (L i, K i)) where
  iff a c := (h a c).trans (by simp)
  left a := (hL a).map fun e => (Function.Embedding.ofSurjective
    (fun i : {i // a ∈ L i} => (⟨(L i, K i), ⟨i, rfl⟩, i.2⟩ : {ρ // ρ ∈ Set.range (fun i => (L i, K i)) ∧ a ∈ ρ.1}))
    (by rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨⟨i, h⟩, rfl⟩)).trans e
  right c := (hK c).map fun e => (Function.Embedding.ofSurjective
    (fun i : {i // c ∈ K i} => (⟨(L i, K i), ⟨i, rfl⟩, i.2⟩ : {ρ // ρ ∈ Set.range (fun i => (L i, K i)) ∧ c ∈ ρ.2}))
    (by rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨⟨i, h⟩, rfl⟩)).trans e

theorem nonempty_embedding_fin_iff {S : Type*} {n : ℕ} : Nonempty (S ↪ Fin n) ↔ ENat.card S ≤ n := by
  constructor
  · rintro ⟨f⟩
    simpa using ENat.card_le_card_of_injective f.injective
  · intro h
    have : Finite S := ENat.card_lt_top.1 (h.trans_lt (ENat.coe_lt_top n))
    have := Fintype.ofFinite S
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h
    exact Function.Embedding.nonempty_of_card_le (by simpa using h)

namespace CapCover

theorem mono {X' : A → Type*} {Y' : C → Type*} (h : CapCover T X Y 𝓡) (hX : ∀ a, Nonempty (X a ↪ X' a))
    (hY : ∀ c, Nonempty (Y c ↪ Y' c)) : CapCover T X' Y' 𝓡 where
  iff := h.iff
  left a := (h.left a).elim fun e => (hX a).map e.trans
  right c := (h.right c).elim fun e => (hY c).map e.trans

theorem comap {A' C' : Type*} (h : CapCover T X Y 𝓡) (f : A' → A) (g : C' → C) :
    CapCover (fun a c => T (f a) (g c)) (fun a => X (f a)) (fun c => Y (g c))
      (Set.range fun ρ : 𝓡 => (f ⁻¹' ρ.1.1, g ⁻¹' ρ.1.2)) := by
  refine capCover_of_family _ _ (fun a c => (h.iff _ _).trans
    ⟨fun ⟨ρ, hρ, h⟩ => ⟨⟨ρ, hρ⟩, h⟩, fun ⟨ρ, h⟩ => ⟨ρ, ρ.2, h⟩⟩) (fun a => ?_) fun c => ?_
  · exact (h.left (f a)).map fun e => .trans ⟨fun i => ⟨i.1.1, i.1.2, i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e
  · exact (h.right (g c)).map fun e => .trans ⟨fun i => ⟨i.1.1, i.1.2, i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e

theorem swap (h : CapCover T X Y 𝓡) :
    CapCover (fun c a => T a c) Y X (Set.range fun ρ : 𝓡 => (ρ.1.2, ρ.1.1)) := by
  refine capCover_of_family _ _ (fun c a => (h.iff a c).trans
    ⟨fun ⟨ρ, hρ, h⟩ => ⟨⟨ρ, hρ⟩, h.symm⟩, fun ⟨ρ, h⟩ => ⟨ρ, ρ.2, h.symm⟩⟩) (fun c => ?_) fun a => ?_
  · exact (h.right c).map fun e => .trans ⟨fun i => ⟨i.1.1, i.1.2, i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e
  · exact (h.left a).map fun e => .trans ⟨fun i => ⟨i.1.1, i.1.2, i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e

theorem trim (h : CapCover T X Y 𝓡) : ∃ 𝓡', CapCover T X Y 𝓡' ∧
    CapCover T (fun a => {c // T a c}) (fun c => {a // T a c}) 𝓡' ∧
    Nonempty (𝓡' ↪ {e : A × C // T e.1 e.2}) := by
  have hF : ∀ e : {e : A × C // T e.1 e.2}, ∃ ρ : 𝓡, e.1.1 ∈ ρ.1.1 ∧ e.1.2 ∈ ρ.1.2 := fun e =>
    let ⟨ρ, h, h'⟩ := (h.iff _ _).1 e.2
    ⟨⟨ρ, h⟩, h'⟩
  choose F hF using hF
  let L : Set.range F → Set A := fun i => {a | ∃ c, ∃ h : T a c, F ⟨(a, c), h⟩ = i}
  let K : Set.range F → Set C := fun i => {c | ∃ a, ∃ h : T a c, F ⟨(a, c), h⟩ = i}
  have hL : ∀ i a, a ∈ L i → a ∈ i.1.1.1 := by rintro i a ⟨c, h, e⟩; rw [← e]; exact (hF _).1
  have hK : ∀ i c, c ∈ K i → c ∈ i.1.1.2 := by rintro i c ⟨a, h, e⟩; rw [← e]; exact (hF _).2
  have hT : ∀ a c, T a c ↔ ∃ i, a ∈ L i ∧ c ∈ K i := fun a c =>
    ⟨fun h => ⟨⟨F ⟨(a, c), h⟩, _, rfl⟩, ⟨c, h, rfl⟩, ⟨a, h, rfl⟩⟩,
      fun ⟨i, h1, h2⟩ => (h.iff a c).2 ⟨i.1.1, i.1.2, hL i a h1, hK i c h2⟩⟩
  refine ⟨_, capCover_of_family L K hT (fun a => ?_) fun c => ?_, capCover_of_family L K hT (fun a => ⟨?_⟩)
    fun c => ⟨?_⟩, ⟨?_⟩⟩
  · exact (h.left a).map fun e => .trans ⟨fun i => ⟨i.1.1.1, i.1.1.2, hL _ _ i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e
  · exact (h.right c).map fun e => .trans ⟨fun i => ⟨i.1.1.1, i.1.1.2, hK _ _ i.2⟩, fun i j e => by
      simpa [Subtype.ext_iff] using e⟩ e
  · exact .ofSurjective (fun c => ⟨⟨F ⟨(a, c.1), c.2⟩, _, rfl⟩, c.1, c.2, rfl⟩)
      (by rintro ⟨i, c, h, e⟩; exact ⟨⟨c, h⟩, Subtype.ext (Subtype.ext e)⟩)
  · exact .ofSurjective (fun a => ⟨⟨F ⟨(a.1, c), a.2⟩, _, rfl⟩, a.1, a.2, rfl⟩)
      (by rintro ⟨i, a, h, e⟩; exact ⟨⟨a, h⟩, Subtype.ext (Subtype.ext e)⟩)
  · exact .ofSurjective (fun e => ⟨(L ⟨F e, _, rfl⟩, K ⟨F e, _, rfl⟩), _, rfl⟩)
      (by rintro ⟨_, ⟨_, e, rfl⟩, rfl⟩; exact ⟨e, rfl⟩)

end CapCover

theorem exists_of_le {X' : A → Type*} {Y' : C → Type*}
    (hX : ∀ a, Nonempty (X a ↪ X' a) ∨ Nonempty ({c // T a c} ↪ X' a))
    (hY : ∀ c, Nonempty (Y c ↪ Y' c) ∨ Nonempty ({a // T a c} ↪ Y' c)) (h : ∃ 𝓡, CapCover T X Y 𝓡) :
    ∃ 𝓡, CapCover T X' Y' 𝓡 := by
  obtain ⟨_, h⟩ := h
  obtain ⟨𝓡, h1, h2, -⟩ := h.trim
  exact ⟨𝓡, h1.iff,
    fun a => (hX a).elim (fun ⟨e⟩ => (h1.left a).map (·.trans e)) fun ⟨e⟩ => (h2.left a).map (·.trans e),
    fun c => (hY c).elim (fun ⟨e⟩ => (h1.right c).map (·.trans e)) fun ⟨e⟩ => (h2.right c).map (·.trans e)⟩

/-! ## Labels on parts -/

section Labels
variable {P : Type x} {Q : Type y}

theorem realized_iff_option_labels (p : P → A) (q : Q → C) (T : A → C → Prop) :
    (∃ (U : Type (max x y)) (l : P → U) (r : Q → U), ∀ a c, T a c ↔ ∃ x y, p x = a ∧ q y = c ∧ l x = r y) ↔
      ∃ (l : P → Option P) (r : Q → Option P), ∀ a c, T a c ↔ ∃ x y, p x = a ∧ q y = c ∧ l x = r y := by
  constructor
  · rintro ⟨U, l, r, h⟩
    obtain ⟨l', r', -, e⟩ := exists_representatives l r
    exact ⟨some ∘ l', r', fun a c => by simp only [h, e, Function.comp_apply, eq_comm]⟩
  · rintro ⟨l, r, h⟩
    exact ⟨ULift (Option P), fun x => ⟨l x⟩, fun y => ⟨r y⟩, fun a c => (h a c).trans
      ⟨fun ⟨x, y, hx, hy, e⟩ => ⟨x, y, hx, hy, congrArg ULift.up e⟩,
        fun ⟨x, y, hx, hy, e⟩ => ⟨x, y, hx, hy, congrArg ULift.down e⟩⟩⟩

instance [Fintype A] [Fintype C] [Fintype P] [Fintype Q] [DecidableEq A] [DecidableEq C] [DecidableEq P]
    [DecidableEq Q] (p : P → A) (q : Q → C) (T : A → C → Prop) [DecidableRel T] :
    Decidable (∃ (U : Type (max x y)) (l : P → U) (r : Q → U),
      ∀ a c, T a c ↔ ∃ x y, p x = a ∧ q y = c ∧ l x = r y) :=
  decidable_of_iff _ (realized_iff_option_labels p q T).symm

theorem realized_iff_capCover (p : P → A) (q : Q → C) (T : A → C → Prop) :
    (∃ (U : Type (max x y)) (l : P → U) (r : Q → U), ∀ a c, T a c ↔ ∃ x y, p x = a ∧ q y = c ∧ l x = r y) ↔
      ∃ 𝓡, CapCover T (fun a => {x // p x = a}) (fun c => {y // q y = c}) 𝓡 := by
  rw [Capacities.realized_iff_cover]
  constructor
  · rintro ⟨I, L, K, h, hL, hK⟩
    exact ⟨_, capCover_of_family L K h hL hK⟩
  · rintro ⟨_, h⟩
    obtain ⟨𝓡, h, -, ⟨e⟩⟩ := h.trim
    -- an edge has parts over both of its ends, so the rectangles are indexed by pairs of parts
    have hp : ∀ e : {e : A × C // T e.1 e.2}, ∃ z : P × Q, p z.1 = e.1.1 ∧ q z.2 = e.1.2 := by
      intro e
      obtain ⟨ρ, hρ, h1, h2⟩ := (h.iff _ _).1 e.2
      obtain ⟨f⟩ := h.left e.1.1
      obtain ⟨g⟩ := h.right e.1.2
      exact ⟨((f ⟨ρ, hρ, h1⟩).1, (g ⟨ρ, hρ, h2⟩).1), (f ⟨ρ, hρ, h1⟩).2, (g ⟨ρ, hρ, h2⟩).2⟩
    choose z hz using hp
    let j : 𝓡 → P × Q := fun ρ => z (e ρ)
    have hj : Function.Injective j := fun ρ σ h => e.injective (Subtype.ext (Prod.ext
      ((hz _).1.symm.trans ((congrArg (fun w => p w.1) h).trans (hz _).1))
      ((hz _).2.symm.trans ((congrArg (fun w => q w.2) h).trans (hz _).2))))
    let E := Equiv.ofInjective j hj
    refine ⟨Set.range j, fun i => (E.symm i).1.1, fun i => (E.symm i).1.2, fun a c => (h.iff a c).trans ?_,
      fun a => ?_, fun c => ?_⟩
    · exact ⟨fun ⟨ρ, hρ, h⟩ => ⟨E ⟨ρ, hρ⟩, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, (E.symm i).2, h⟩⟩
    · exact (h.left a).map fun f => .trans ⟨fun i => ⟨(E.symm i.1).1, (E.symm i.1).2, i.2⟩, fun i j e => by
        have := congrArg Subtype.val e
        exact Subtype.ext (E.symm.injective (Subtype.ext this))⟩ f
    · exact (h.right c).map fun f => .trans ⟨fun i => ⟨(E.symm i.1).1, (E.symm i.1).2, i.2⟩, fun i j e => by
        have := congrArg Subtype.val e
        exact Subtype.ext (E.symm.injective (Subtype.ext this))⟩ f

theorem realized_sigma_iff_capCover (T : A → C → Prop) (X : A → Type x) (Y : C → Type y) :
    (∃ (U : Type (max (max a x) (max c y))) (l : (Σ a, X a) → U) (r : (Σ c, Y c) → U),
        ∀ a c, T a c ↔ ∃ (x : X a) (y : Y c), l ⟨a, x⟩ = r ⟨c, y⟩) ↔ ∃ 𝓡, CapCover T X Y 𝓡 := by
  have key := realized_iff_capCover (Sigma.fst : (Σ a, X a) → A) (Sigma.fst : (Σ c, Y c) → C) T
  refine Iff.trans ?_ (key.trans ⟨fun ⟨𝓡, h⟩ => ⟨𝓡, h.mono (fun a => ⟨(Equiv.sigmaSubtype a).toEmbedding⟩)
    fun c => ⟨(Equiv.sigmaSubtype c).toEmbedding⟩⟩, fun ⟨𝓡, h⟩ => ⟨𝓡, h.mono
      (fun a => ⟨(Equiv.sigmaSubtype a).symm.toEmbedding⟩) fun c => ⟨(Equiv.sigmaSubtype c).symm.toEmbedding⟩⟩⟩)
  refine exists_congr fun U => exists_congr fun l => exists_congr fun r => forall_congr' fun a =>
    forall_congr' fun c => iff_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, y, h⟩; exact ⟨⟨a, x⟩, ⟨c, y⟩, rfl, rfl, h⟩
  · rintro ⟨⟨_, x⟩, ⟨_, y⟩, rfl, rfl, h⟩; exact ⟨x, y, h⟩

end Labels

/-! ## One part on one side -/

theorem fst_eq_column (h : CapCover T X Y 𝓡) {c : C} [Subsingleton (Y c)] {ρ : Set A × Set C} (hρ : ρ ∈ 𝓡)
    (hc : c ∈ ρ.2) : ρ.1 = {a | T a c} := by
  ext a
  refine ⟨fun ha => (h.iff a c).2 ⟨ρ, hρ, ha, hc⟩, fun ha => ?_⟩
  obtain ⟨σ, hσ, h1, h2⟩ := (h.iff a c).1 ha
  obtain ⟨e⟩ := h.right c
  have : ρ = σ := congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨ρ, hρ, hc⟩) (e ⟨σ, hσ, h2⟩)))
  exact this ▸ h1

theorem exists_iff_columns (h1 : ∀ c, (∃ a, T a c) → Subsingleton (Y c)) (h2 : ∀ c, (∃ a, T a c) → Nonempty (Y c)) :
    (∃ 𝓡, CapCover T X Y 𝓡) ↔ ∀ a, Nonempty ({N : Set A // ∃ c, T a c ∧ N = {a' | T a' c}} ↪ X a) := by
  constructor
  · rintro ⟨𝓡, h⟩ a
    have hN : ∀ N : {N : Set A // ∃ c, T a c ∧ N = {a' | T a' c}},
        ∃ ρ : {ρ // ρ ∈ 𝓡 ∧ a ∈ ρ.1}, ρ.1.1 = N.1 := by
      rintro ⟨_, c, hc, rfl⟩
      obtain ⟨ρ, hρ, ha, hc'⟩ := (h.iff a c).1 hc
      have := h1 c ⟨a, hc⟩
      exact ⟨⟨ρ, hρ, ha⟩, fst_eq_column h hρ hc'⟩
    choose f hf using hN
    exact (h.left a).map fun e => .trans ⟨f, fun N N' e => Subtype.ext ((hf N).symm.trans (e ▸ hf N'))⟩ e
  · intro h
    refine ⟨_, capCover_of_family (I := {N : Set A // ∃ c, (∃ a, T a c) ∧ N = {a | T a c}}) (fun N => N.1)
      (fun N => {c | (∃ a, T a c) ∧ {a | T a c} = N.1}) (fun a c => ?_) (fun a => ?_) fun c => ?_⟩
    · constructor
      · exact fun h => ⟨⟨_, c, ⟨a, h⟩, rfl⟩, h, ⟨a, h⟩, rfl⟩
      · rintro ⟨N, ha, -, e⟩; exact (Set.ext_iff.1 e a).2 ha
    · have mem : ∀ N : {N : {N : Set A // ∃ c, (∃ a, T a c) ∧ N = {a | T a c}} // a ∈ N.1},
          ∃ c, T a c ∧ N.1.1 = {a' | T a' c} := by
        rintro ⟨⟨_, c, _, rfl⟩, ha⟩
        exact ⟨c, ha, rfl⟩
      refine (h a).map fun e => .trans ⟨fun N => ⟨N.1.1, mem N⟩, fun N N' e => ?_⟩ e
      have := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext this)
    · by_cases hc : ∃ a, T a c
      · obtain ⟨y⟩ := h2 c hc
        exact ⟨fun _ => y, fun N N' _ => Subtype.ext (Subtype.ext (N.2.2.symm.trans N'.2.2))⟩
      · have : IsEmpty {i : {N : Set A // ∃ c, (∃ a, T a c) ∧ N = {a | T a c}} //
          c ∈ {c | (∃ a, T a c) ∧ {a | T a c} = i.1}} := ⟨fun i => hc i.2.1⟩
        exact ⟨.ofIsEmpty⟩

theorem exists_iff_difunctional {A C : Type} {T : A → C → Prop} {X : A → Type x} {Y : C → Type y}
    (hX : ∀ a c, T a c → Subsingleton (X a) ∧ Nonempty (X a))
    (hY : ∀ a c, T a c → Subsingleton (Y c) ∧ Nonempty (Y c)) :
    (∃ 𝓡, CapCover T X Y 𝓡) ↔ Cascade.Assembly.Difunctional T := by
  rw [exists_iff_columns (fun c ⟨a, h⟩ => (hY a c h).1) fun c ⟨a, h⟩ => (hY a c h).2]
  constructor
  · intro h a a' c c' h1 h2 h3
    obtain ⟨e⟩ := h a'
    have := (hX a' c h2).1
    have := congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨_, c, h2, rfl⟩) (e ⟨_, c', h3, rfl⟩)))
    exact (Set.ext_iff.1 this a).1 h1
  · intro h a
    by_cases ha : ∃ c, T a c
    · obtain ⟨c, hc⟩ := ha
      obtain ⟨x⟩ := (hX a c hc).2
      refine ⟨fun _ => x, ?_⟩
      rintro ⟨_, c, hc, rfl⟩ ⟨_, c', hc', rfl⟩ -
      exact Subtype.ext (Set.ext fun a' => ⟨fun h1 => h _ _ _ _ h1 hc hc', fun h1 => h _ _ _ _ h1 hc' hc⟩)
    · have : IsEmpty {N : Set A // ∃ c, T a c ∧ N = {a' | T a' c}} := ⟨fun ⟨_, c, h, _⟩ => ha ⟨c, h⟩⟩
      exact ⟨.ofIsEmpty⟩

/-! ## Vertex cover -/

section VertexCover
variable {V : Type a} (G : SimpleGraph V) (K : Type x)

/-- Each vertex is related to its edges, and one further point `none` to every edge. -/
def incidence (o : Option V) (e : G.edgeSet) : Prop := ∀ v ∈ o, v ∈ e.1

theorem exists_iff_vertexCover (hG : Function.Injective G.incidenceSet) :
    (∃ 𝓡, CapCover (incidence G) (fun o => o.elim K fun _ => PUnit) (fun _ => Bool) 𝓡) ↔
      ∃ W : Set V, G.IsVertexCover W ∧ Nonempty (W ↪ K) := by
  classical
  constructor
  · rintro ⟨𝓡, h⟩
    have star : ∀ {ρ u}, ρ ∈ 𝓡 → some u ∈ ρ.1 → ∀ e : G.edgeSet, e ∈ ρ.2 ↔ u ∈ e.1 := by
      intro ρ u hρ hu e
      refine ⟨fun he => (h.iff _ _).2 ⟨ρ, hρ, hu, he⟩ u rfl, fun he => ?_⟩
      obtain ⟨σ, hσ, h1, h2⟩ := (h.iff (some u) e).1 (by rintro v ⟨⟩; exact he)
      obtain ⟨f⟩ := h.left (some u)
      have : ρ = σ := congrArg Subtype.val (f.injective (a₁ := ⟨ρ, hρ, hu⟩) (a₂ := ⟨σ, hσ, h1⟩) rfl)
      exact this ▸ h2
    have same : ∀ {ρ u v}, ρ ∈ 𝓡 → some u ∈ ρ.1 → some v ∈ ρ.1 → u = v := fun hρ hu hv => hG <| by
      ext e
      constructor
      · exact fun ⟨he, hm⟩ => ⟨he, (star hρ hv ⟨e, he⟩).1 ((star hρ hu ⟨e, he⟩).2 hm)⟩
      · exact fun ⟨he, hm⟩ => ⟨he, (star hρ hu ⟨e, he⟩).1 ((star hρ hv ⟨e, he⟩).2 hm)⟩
    refine ⟨{u | ∃ ρ ∈ 𝓡, some u ∈ ρ.1 ∧ none ∈ ρ.1}, ?_, ?_⟩
    · intro u v huv
      let e : G.edgeSet := ⟨s(u, v), huv⟩
      obtain ⟨ρ₁, h1, hu, he1⟩ := (h.iff (some u) e).1 (by rintro w ⟨⟩; simp [e])
      obtain ⟨ρ₂, h2, hv, he2⟩ := (h.iff (some v) e).1 (by rintro w ⟨⟩; simp [e])
      obtain ⟨ρ₃, h3, hn, he3⟩ := (h.iff none e).1 (by rintro w ⟨⟩)
      obtain ⟨f⟩ := h.right e
      have two : ∀ b₁ b₂ b₃ : Bool, b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by decide
      rcases two (f ⟨ρ₁, h1, he1⟩) (f ⟨ρ₂, h2, he2⟩) (f ⟨ρ₃, h3, he3⟩) with e | e | e <;>
        have e := congrArg Subtype.val (f.injective e) <;> simp only at e <;> subst e
      · exact (huv.ne (same h1 hu hv)).elim
      · exact .inl ⟨_, h1, hu, hn⟩
      · exact .inr ⟨_, h2, hv, hn⟩
    · obtain ⟨f⟩ := h.left none
      choose ρ hρ hu hn using fun w : {u | ∃ ρ ∈ 𝓡, some u ∈ ρ.1 ∧ none ∈ ρ.1} => w.2
      refine ⟨fun w => f ⟨ρ w, hρ w, hn w⟩, fun w w' e => Subtype.ext ?_⟩
      have := congrArg Subtype.val (f.injective e)
      simp only at this
      exact same (hρ w) (hu w) (this ▸ hu w')
  · rintro ⟨W, hW, ⟨f⟩⟩
    refine ⟨_, capCover_of_family (I := V) (fun u => {o | o = some u ∨ o = none ∧ u ∈ W}) (fun u => {e | u ∈ e.1})
      (fun o e => ?_) (fun o => ?_) fun e => ?_⟩
    · obtain ⟨e, he⟩ := e
      induction e with | _ u v
      cases o with
      | none =>
        refine iff_of_true (by rintro w ⟨⟩) ?_
        rcases hW he with h | h
        · exact ⟨u, .inr ⟨rfl, h⟩, by simp⟩
        · exact ⟨v, .inr ⟨rfl, h⟩, by simp⟩
      | some w => simp [incidence]
    · cases o with
      | none => exact ⟨fun u => f ⟨u.1, by simpa using u.2⟩, fun u v e => by simpa [Subtype.ext_iff] using e⟩
      | some w =>
        refine ⟨fun _ => ⟨⟩, fun u v _ => Subtype.ext ?_⟩
        have hu : w = u.1 := by simpa using u.2
        have hv : w = v.1 := by simpa using v.2
        exact hu.symm.trans hv
    · obtain ⟨e, he⟩ := e
      induction e with | _ u v
      refine ⟨fun w => decide (w.1 = u), fun w w' e => Subtype.ext ?_⟩
      have hw : w.1 = u ∨ w.1 = v := Sym2.mem_iff.1 w.2
      have hw' : w'.1 = u ∨ w'.1 = v := Sym2.mem_iff.1 w'.2
      grind

end VertexCover

end Cascade.Matching.CapacitatedCovers
