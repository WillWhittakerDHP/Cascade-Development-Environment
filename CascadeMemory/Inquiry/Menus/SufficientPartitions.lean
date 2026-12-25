import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Coarsest sufficient partition

`X`: selectors; `Mv`: moves; `H m`: the selectors move `m` handles.
A partition of `X` (a `Setoid X`) is *sufficient* iff every block lies inside some `H m`.
If every selector is handled by some move and `X` is finite, a coarsest sufficient partition
exists iff any two moves with overlapping handled sets are jointly dominated by a third move
(`exists_coarsest_iff`).  From left to right finiteness is not needed (`unionClosed_of_exists_coarsest`).
With three selectors and the three two-element sets as moves there is none, although any two selectors share a move
(`no_coarsest`, `pairs_share`).

A set of selectors is handled when a single move handles all of it (`Offers H A`).  A sufficient partition is maximal
iff no two of its blocks have a handled union (`Sufficient.maximal_iff`), and lies below a maximal one if unions of
nonempty chains of handled sets are handled (`Sufficient.exists_le_maximal`).  For the members of a down-closed family
as moves, the handled sets are the members (`offers_val_iff`), and a partition is sufficient iff its blocks are members
(`sufficient_val_iff`).
-/

namespace Cascade.Inquiry.Menus.SufficientPartitions

open Preservation (Offers)

section General

variable {X Mv : Type*} (H : Mv → Set X)

/-- Every block `{y | s x y}` is handled by a single move. -/
def Sufficient (s : Setoid X) : Prop := ∀ x, ∃ m, {y | s x y} ⊆ H m

/-- `s` is sufficient and every sufficient partition refines it. -/
def IsCoarsestSufficient (s : Setoid X) : Prop :=
  Sufficient H s ∧ ∀ t, Sufficient H t → t ≤ s

/-- Moves with intersecting handled sets are jointly dominated by a third move. -/
def UnionClosed : Prop :=
  ∀ m m', (H m ∩ H m').Nonempty → ∃ m'', H m ∪ H m' ⊆ H m''

theorem unionClosed_iff :
    UnionClosed H ↔ ∀ A B, Offers H A → Offers H B → (A ∩ B).Nonempty → Offers H (A ∪ B) := by
  constructor
  · rintro h A B ⟨m, hm⟩ ⟨m', hm'⟩ ⟨z, hzA, hzB⟩
    obtain ⟨m'', h''⟩ := h m m' ⟨z, hm hzA, hm' hzB⟩
    exact ⟨m'', Set.union_subset_union hm hm' |>.trans h''⟩
  · intro h m m' hne
    exact h (H m) (H m') ⟨m, le_rfl⟩ ⟨m', le_rfl⟩ hne

/-- Partition with one block `A` and singletons elsewhere. -/
def blockSetoid (A : Set X) : Setoid X where
  r x y := x = y ∨ (x ∈ A ∧ y ∈ A)
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨hx, hy⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

theorem blockSetoid_sufficient (hsing : ∀ x, ∃ m, x ∈ H m) {A : Set X} {m : Mv}
    (hA : A ⊆ H m) : Sufficient H (blockSetoid A) := by
  intro x
  by_cases hx : x ∈ A
  · refine ⟨m, fun y hy => ?_⟩
    change x = y ∨ (x ∈ A ∧ y ∈ A) at hy
    rcases hy with rfl | ⟨_, hy⟩
    · exact hA hx
    · exact hA hy
  · obtain ⟨m', hm'⟩ := hsing x
    refine ⟨m', fun y hy => ?_⟩
    change x = y ∨ (x ∈ A ∧ y ∈ A) at hy
    rcases hy with rfl | ⟨hx', _⟩
    · exact hm'
    · exact absurd hx' hx

/-- "Share a move" relation; an equivalence relation under `UnionClosed`. -/
def shareSetoid (hsing : ∀ x, ∃ m, x ∈ H m) (hU : UnionClosed H) : Setoid X where
  r x y := ∃ m, x ∈ H m ∧ y ∈ H m
  iseqv := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hsing x
      exact ⟨m, hm, hm⟩
    · rintro x y ⟨m, hx, hy⟩
      exact ⟨m, hy, hx⟩
    · rintro x y z ⟨m, hx, hy⟩ ⟨m', hy', hz⟩
      obtain ⟨m'', h''⟩ := hU m m' ⟨y, hy, hy'⟩
      exact ⟨m'', h'' (Or.inl hx), h'' (Or.inr hz)⟩

theorem exists_greatest_move [Finite X] (hU : UnionClosed H) (x : X) (hx : ∃ m, x ∈ H m) :
    ∃ m, x ∈ H m ∧ ∀ m', x ∈ H m' → H m' ⊆ H m := by
  let T := {A : Set X // ∃ m, x ∈ H m ∧ H m = A}
  have : Nonempty T := by
    obtain ⟨m, hm⟩ := hx
    exact ⟨⟨H m, m, hm, rfl⟩⟩
  obtain ⟨⟨A, m, hxm, rfl⟩, hmax⟩ := Finite.exists_max (fun A : T => A.1.ncard)
  refine ⟨m, hxm, fun m' hxm' => ?_⟩
  obtain ⟨m'', h''⟩ := hU m m' ⟨x, hxm, hxm'⟩
  have hle : (H m'').ncard ≤ (H m).ncard := hmax ⟨H m'', m'', h'' (Or.inl hxm), rfl⟩
  have heq : H m = H m'' :=
    Set.eq_of_subset_of_ncard_le (Set.subset_union_left.trans h'') hle (Set.toFinite _)
  rw [heq]
  exact Set.subset_union_right.trans h''

theorem unionClosed_of_exists_coarsest (hsing : ∀ x, ∃ m, x ∈ H m)
    (h : ∃ s, IsCoarsestSufficient H s) : UnionClosed H := by
  obtain ⟨s, hs, hmax⟩ := h
  rintro m m' ⟨z, hzm, hzm'⟩
  have hle : ∀ n, z ∈ H n → ∀ x ∈ H n, s z x := fun n hz x hx =>
    hmax _ (blockSetoid_sufficient H hsing (le_refl (H n))) (Or.inr ⟨hz, hx⟩)
  obtain ⟨m'', hm''⟩ := hs z
  refine ⟨m'', ?_⟩
  rintro x (hx | hx)
  · exact hm'' (hle m hzm x hx)
  · exact hm'' (hle m' hzm' x hx)

theorem exists_coarsest_iff [Finite X] (hsing : ∀ x, ∃ m, x ∈ H m) :
    (∃ s, IsCoarsestSufficient H s) ↔ UnionClosed H := by
  refine ⟨unionClosed_of_exists_coarsest H hsing, fun hU => ⟨shareSetoid H hsing hU, ?_, ?_⟩⟩
  · intro x
    obtain ⟨m, hxm, hgr⟩ := exists_greatest_move H hU x (hsing x)
    refine ⟨m, fun y hy => ?_⟩
    obtain ⟨n, hxn, hyn⟩ := hy
    exact hgr n hxn hyn
  · intro t ht x y hxy
    obtain ⟨m, hm⟩ := ht x
    exact ⟨m, hm (t.refl x), hm hxy⟩

/-! ## Maximal sufficient partitions -/

variable {H}

theorem Sufficient.of_le {s t : Setoid X} (h : Sufficient H s) (hts : t ≤ s) : Sufficient H t :=
  fun x => (h x).imp fun _ hm _ hy => hm (hts hy)

theorem Sufficient.maximal_iff {r : Setoid X} (h : Sufficient H r) :
    Maximal (Sufficient H) r ↔ ∀ x y, ¬ r x y → ¬ Offers H ({z | r x z} ∪ {z | r y z}) := by
  refine ⟨fun hm σ τ hστ ⟨m, hp⟩ => ?_, fun hm => ⟨h, fun r' h' hr x y hxy => ?_⟩⟩
  · -- merge the blocks of `σ` and `τ`
    classical
    let f : X → Quotient r := fun ρ => if r τ ρ then ⟦σ⟧ else ⟦ρ⟧
    have hle : r ≤ Setoid.ker f := fun a b hab => by
      have : r τ a ↔ r τ b := ⟨(r.trans · hab), (r.trans · (r.symm hab))⟩
      simp only [Setoid.ker_def, f, this, Quotient.sound hab]
    refine hστ (hm.le_of_ge (y := Setoid.ker f) (fun ρ => ?_) hle (by simp [Setoid.ker_def, f]))
    by_cases hρ : f ρ = ⟦σ⟧
    · refine ⟨m, fun a (ha : f ρ = f a) => hp ?_⟩
      rw [hρ] at ha
      by_cases h1 : r τ a
      exacts [.inr h1, .inl (Quotient.exact (by simpa [f, h1] using ha))]
    · have hρτ : ¬ r τ ρ := fun h1 => hρ (by simp [f, h1])
      refine (h ρ).imp fun n hn a (ha : f ρ = f a) => hn ?_
      by_cases h1 : r τ a
      · exact absurd (ha.trans (by simp [f, h1])) hρ
      · exact Quotient.exact (by simpa only [f, h1, hρτ, if_false] using ha)
  · by_contra hn
    obtain ⟨m, h1⟩ := h' x
    exact hm x y hn ⟨m, Set.union_subset (fun _ hz => h1 (hr hz)) fun _ hz => h1 (r'.trans hxy (hr hz))⟩

theorem Sufficient.exists_le_maximal {r : Setoid X} (h : Sufficient H r)
    (hc : ∀ c : Set (Set X), c.Nonempty → IsChain (· ⊆ ·) c → (∀ A ∈ c, Offers H A) → Offers H (⋃₀ c)) :
    ∃ m, r ≤ m ∧ Maximal (Sufficient H) m := by
  refine zorn_le_nonempty₀ {r | Sufficient H r} (fun c hcs hch F hF => ?_) r h
  let G : Setoid X := ⟨fun x y => ∃ F ∈ c, F x y, fun x => ⟨F, hF, F.refl x⟩,
    fun ⟨F, hF, h⟩ => ⟨F, hF, F.symm h⟩, fun ⟨F, hF, h⟩ ⟨F', hF', h'⟩ =>
      (hch.total hF hF').elim (fun hl => ⟨F', hF', F'.trans (hl h) h'⟩)
        fun hl => ⟨F, hF, F.trans h (hl h')⟩⟩
  refine ⟨G, fun x => ?_, fun F hF x y h => ⟨F, hF, h⟩⟩
  have hch' : IsChain (· ⊆ ·) ((fun F : Setoid X => {y | F x y}) '' c) := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩ -
    exact (hch.total hF hF').imp (fun h _ hy => h hy) fun h _ hy => h hy
  refine (hc _ (Set.image_nonempty.2 ⟨F, hF⟩) hch' ?_).imp fun m hm y ⟨F, hF, h⟩ => hm ⟨_, ⟨F, hF, rfl⟩, h⟩
  rintro _ ⟨F, hF, rfl⟩
  exact hcs hF x

theorem offers_val_iff {𝓐 : Set (Set X)} (h : IsLowerSet 𝓐) {A : Set X} :
    Offers (Subtype.val : 𝓐 → Set X) A ↔ A ∈ 𝓐 :=
  ⟨fun ⟨m, hm⟩ => h hm m.2, fun hA => ⟨⟨A, hA⟩, subset_rfl⟩⟩

theorem sufficient_val_iff {𝓐 : Set (Set X)} (h : IsLowerSet 𝓐) {s : Setoid X} :
    Sufficient (Subtype.val : 𝓐 → Set X) s ↔ ∀ x, {y | s x y} ∈ 𝓐 :=
  forall_congr' fun _ => offers_val_iff h

end General

/-! ## Counterexample: three selectors, moves = the three 2-element subsets

Selectors `0, 1, 2` stand for `A, B, C`; move `i` handles `{i}ᶜ`
(move 0 = {B,C}, move 1 = {A,C}, move 2 = {A,B}). -/

namespace Examples.NoCoarsest

/-- Move `i` handles every selector except `i`. -/
def H : Fin 3 → Set (Fin 3) := fun i => {i}ᶜ

theorem pairs_share : ∀ x y : Fin 3, ∃ m, x ∈ H m ∧ y ∈ H m := by
  simp only [H, Set.mem_compl_iff, Set.mem_singleton_iff]
  decide

theorem no_coarsest : ¬ ∃ s, IsCoarsestSufficient H s := by
  intro h
  obtain ⟨m, hm⟩ := unionClosed_of_exists_coarsest H (fun x => (pairs_share x x).imp fun _ h => h.1) h 0 1
    ⟨2, by simp [H]⟩
  have : m ∈ H 0 ∪ H 1 := by simp only [H, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]; omega
  exact hm this rfl

end Examples.NoCoarsest

end Cascade.Inquiry.Menus.SufficientPartitions
