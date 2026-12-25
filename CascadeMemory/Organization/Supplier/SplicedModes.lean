import CascadeMemory.Organization.Supplier.Modes

/-!
# Splicing organizations in nested modes

* **Chains** (`exists_org_chains`).  For finitely many tables of reach over the same constituents, members and components
  there is one well-formed organization in which a chain of blobs leads to each whole for each table.  Whatever set of
  chains is in effect, a bearer then reaches a whole as in one of the tables whose chains are.
* **Modes at every bearer and length** (`exists_org_modes_eq`).  Lawful suppliers in finitely many states that differ in
  reach alone, with a reach that grows with the state, are one well-formed organization in nested modes: at the first `N`
  wholes and at every bearer and every length, where the suppliers hold of finitely many bearers and gain nothing beyond
  some length.  The number of blobs is known.
* **Splicing** (`exists_org_byWhole_modes`).  So organizations in nested modes over finitely many states can be chosen
  whole by whole: one organization in nested modes says of each whole `X < N`, in every state, what the `X`-th says of it.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.SplicedModes
open Cascade Cascade.Reference Realization Splicing Modes

/-- What reaches a whole when the chains `j` with `P j` are in effect. -/
def along {J : Type} (A : Atoms) (ρ : J → ℕ → ℕ → ℕ → Prop) (L : ℕ) (P : J → Prop) : Atoms :=
  withReach A fun b X ℓ => A.constituent X b ∨ ∃ j m, P j ∧ m < L ∧ m + 1 ≤ ℓ ∧ ρ j b X (m + 1)

theorem exists_org_chains {J : Type} [Fintype J] {A : Atoms} (h : Organizational A)
    (ρ : J → ℕ → ℕ → ℕ → Prop) {N L R : ℕ} (hR : ∀ k b, k.whole < N → A.holds k b → b < R)
    (hρ : ∀ j b X m, X < N → ρ j b X m → b < R) :
    ∃ (O : Org) (E : (J → Prop) → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧
      O.n = N + (N * (Fintype.card J * L) + 3 * R + 2) ∧ (ComponentsDisjoint A → O.H.disjointStar = true) ∧
      (∀ P Q, (∀ j, P j → Q j) → E P ⊆ E Q) ∧ (∀ P Q S, (∀ j, P j → Q j → S j) → ∀ e, e ∈ E P → e ∈ E Q → e ∈ E S) ∧
      ∀ P k, k.whole < N → ∀ b, ((inMode O (E P)).atoms.holds k b ↔ (along A ρ L P).holds k b) := by
  classical
  let T := Fintype.card (Fin N × J × Fin L)
  let num := Fintype.equivFin (Fin N × J × Fin L)
  let code : ℕ → J → ℕ → ℕ := fun X j m => N + if h : X < N ∧ m < L then (num (⟨X, h.1⟩, j, ⟨m, h.2⟩)).val else
    T + Nat.pair X (Nat.pair (Fintype.equivFin J j) m)
  have hge X j m : N ≤ code X j m := Nat.le_add_right _ _
  have hlt {X j m} (hX : X < N) (hm : m < L) : code X j m < N + T := by
    simp only [code, hX, hm, and_self, dite_true]; exact Nat.add_lt_add_left (num _).2 _
  have inj {X j m X' j' m'} (e : code X j m = code X' j' m') : X = X' ∧ j = j' ∧ m = m' := by
    have e := Nat.add_left_cancel e
    split at e <;> split at e
    · simpa using num.injective (Fin.ext e)
    · exact absurd e (by have := (num (⟨X, ‹X < N ∧ m < L›.1⟩, j, ⟨m, ‹X < N ∧ m < L›.2⟩)).2; omega)
    · exact absurd e (by have := (num (⟨X', ‹X' < N ∧ m' < L›.1⟩, j', ⟨m', ‹X' < N ∧ m' < L›.2⟩)).2; omega)
    · obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.add_left_cancel e)
      obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.1 h2
      exact ⟨h1, (Fintype.equivFin J).injective (Fin.ext h2), h3⟩
  -- the wholes as they are, and a whole for each blob of a chain
  let S : ℕ → ℕ → Prop := fun Y b => (Y < N ∧ A.constituent Y b) ∨ ∃ X j m, X < N ∧ Y = code X j m ∧ ρ j b X (m + 1)
  let B : Atoms := ⟨S, fun Y b => Y < N ∧ A.member Y b, fun Y c b => Y < N ∧ A.inComponent Y c b, fun b Y _ => S Y b⟩
  have hB : Organizational B := by
    refine ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun X b hm => .inl ⟨hm.1, h.constituent_of_member X b hm.2⟩, ?_,
      fun X b _ _ _ h₁ h₂ h₃ => h.overlap X b _ _ _ h₁.2 h₂.2 h₃.2⟩
    rintro X ⟨c, b₀, hX, hc⟩ b
    have hc := h.components X ⟨c, b₀, hc⟩ b
    refine ⟨fun h' => hc.1 h'.2, ?_, fun ⟨c', _, h'⟩ => .inl ⟨hX, hc.2.2 ⟨c', h'⟩⟩⟩
    rintro (⟨-, h'⟩ | ⟨X', j, m, -, e, -⟩)
    · exact (hc.2.1 h').imp fun c' h' => ⟨hX, h'⟩
    · exact absurd hX (not_lt.2 (e ▸ hge X' j m))
  have SR {Y b} (hs : S Y b) : b < R := by
    rcases hs with ⟨hY, hs⟩ | ⟨X, j, m, hX, -, hs⟩
    exacts [hR (.constituent Y) b hY hs, hρ j b X _ hX hs]
  obtain ⟨O, w, hn, hs, ag⟩ := exists_org_eq hB (N := N + T) (L := 0) (R := R) (by
    rintro (Y | Y | ⟨Y, c⟩ | ⟨Y, ℓ⟩) b - hk
    exacts [SR hk, hR (.member Y) b hk.1 hk.2, hR (.inComponent Y c) b hk.1 hk.2, SR hk]) fun _ _ _ _ h => h
  have port {X b} (hX : X < N) : O.atoms.constituent X b ↔ A.constituent X b :=
    (ag (.constituent X) (Nat.lt_add_right _ hX) b).trans
      ⟨fun h => h.elim And.right fun ⟨X', j, m, _, e, _⟩ => absurd hX (not_lt.2 (e ▸ hge X' j m)),
        fun h => .inl ⟨hX, h⟩⟩
  have node {X j m b} (hX : X < N) (hm : m < L) : O.atoms.constituent (code X j m) b ↔ ρ j b X (m + 1) := by
    refine (ag (.constituent _) (hlt hX hm) b).trans ⟨?_, fun h => .inr ⟨X, j, m, hX, rfl, h⟩⟩
    rintro (h | ⟨X', j', m', -, e, h⟩)
    · exact absurd h.1 (not_lt.2 (hge X j m))
    · obtain ⟨rfl, rfl, rfl⟩ := inj e; exact h
  refine ⟨O, edges code N L O, w, ?_, fun hd => hs fun X b c₁ c₂ h₁ h₂ => hd X b _ _ h₁.2 h₂.2, fun P Q hPQ e he => ?_,
    fun P Q S h e he he' => ?_, fun P k hX b => ?_⟩
  · simp only [hn, T, Fintype.card_prod, Fintype.card_fin, Nat.mul_zero]; omega
  · obtain ⟨X, j, m, h1, h2, h3, h4⟩ := mem_edges.1 he
    exact mem_edges.2 ⟨X, j, m, h1, h2, hPQ _ h3, h4⟩
  · obtain ⟨X, j₁, m₁, h1, h2, h3, h4, h5⟩ := mem_edges.1 he
    obtain ⟨X', j₂, m₂, -, -, h3', h4', -⟩ := mem_edges.1 he'
    obtain ⟨-, rfl, -⟩ := inj (h4.symm.trans h4')
    exact mem_edges.2 ⟨X, j₁, m₁, h1, h2, h _ h3 h3', h4, h5⟩
  cases k with
  | constituent X => exact port hX
  | member X => rw [inMode_atoms]; exact (ag (.member X) (Nat.lt_add_right _ hX) b).trans (and_iff_right hX)
  | inComponent X c => exact (ag (.inComponent X c) (Nat.lt_add_right _ hX) b).trans (and_iff_right hX)
  | reaches X ℓ =>
    have hX : X < N := hX
    refine (reaches_iff hge inj hX (by omega) (fun _ m hm => (hlt hX hm).trans_le (by omega)) b ℓ).trans ?_
    exact or_congr (port hX) (exists_congr fun j => exists_congr fun m => and_congr_right fun _ =>
      and_congr_right fun hm => and_congr_right fun _ => node hX hm)

theorem reaches_iff_chain {A : Atoms} (h : Organizational A) {b X ℓ L : ℕ}
    (hL : A.reaches b X ℓ → A.reaches b X (min ℓ L)) :
    A.reaches b X ℓ ↔ A.constituent X b ∨ ∃ m, m < L ∧ m + 1 ≤ ℓ ∧ A.reaches b X (m + 1) := by
  constructor
  · intro hr
    have hr := hL hr
    rcases e : min ℓ L with _ | m <;> rw [e] at hr
    · exact .inl ((h.reaches_zero X b).1 hr)
    · exact .inr ⟨m, by omega, by omega, hr⟩
  · rintro (hc | ⟨m, -, hm, hr⟩)
    exacts [reaches_mono h (Nat.zero_le ℓ) ((h.reaches_zero X b).2 hc), reaches_mono h hm hr]

variable {I : Type} [Preorder I] [Finite I]

theorem exists_org_modes_eq {A : Atoms} {r : I → ℕ → ℕ → ℕ → Prop} (hr : ∀ i, Organizational (withReach A (r i)))
    (hmono : ∀ i j, i ≤ j → ∀ b X ℓ, r i b X ℓ → r j b X ℓ) {N L R : ℕ}
    (hR : ∀ i k b, k.whole < N → (withReach A (r i)).holds k b → b < R)
    (hL : ∀ i X b ℓ, X < N → r i b X ℓ → r i b X L) :
    ∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧
      O.n = N + (N * (Nat.card I * L) + 3 * R + 2) ∧ (ComponentsDisjoint A → O.H.disjointStar = true) ∧
      (∀ i, (∀ j, j ≤ i) → E i = O.H.edge) ∧ (∀ i j, i ≤ j → E i ⊆ E j) ∧
      (∀ i j m, (∀ k, k ≤ i → k ≤ j → k ≤ m) → ∀ e, e ∈ E i → e ∈ E j → e ∈ E m) ∧
      ∀ i k, k.whole < N → ∀ b, ((inMode O (E i)).atoms.holds k b ↔ (withReach A (r i)).holds k b) := by
  have := Fintype.ofFinite I
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · let F : Atoms := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩
    have hF : Organizational F := ⟨fun _ _ => Iff.rfl, fun _ _ _ => id, fun _ _ => id, fun _ ⟨_, _, h⟩ => h.elim,
      fun _ _ _ _ _ h => h.elim⟩
    obtain ⟨O, w, hn, hs, -⟩ := exists_org_eq hF (N := N) (L := 0) (R := R)
      (by rintro (_ | _ | _ | _) _ - h <;> exact h.elim) fun _ _ _ _ => id
    exact ⟨O, fun i => isEmptyElim i, w, by simpa using hn, fun _ => hs fun _ _ _ _ h => h.elim, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  let B : Atoms := withReach A fun b X _ => A.constituent X b
  have hB : Organizational B := ⟨fun _ _ => Iff.rfl, fun _ _ _ => id, (hr i₀).constituent_of_member, (hr i₀).components,
    (hr i₀).overlap⟩
  obtain ⟨O, E, w, hn, hs, hE, hE', ag⟩ := exists_org_chains hB r (N := N) (L := L) (R := R) (by
    rintro (X | X | ⟨X, c⟩ | ⟨X, ℓ⟩) b hX h
    exacts [hR i₀ (.constituent X) b hX h, hR i₀ (.member X) b hX h, hR i₀ (.inComponent X c) b hX h,
      hR i₀ (.constituent X) b hX h]) fun i b X m hX => hR i (.reaches X m) b hX
  refine ⟨inMode O (E fun _ => True), fun i => E (· ≤ i), inMode_wellFormed w _,
    by rw [Nat.card_eq_fintype_card]; exact hn,
    fun hd => (inMode_disjointStar w _).2 (hs hd), fun i hi => ?_, fun i j hij => hE _ _ fun _ h => h.trans hij,
    fun i j m h => hE' _ _ _ h, fun i k hX b => (ag _ k hX b).trans ?_⟩
  · exact congrArg E (funext fun j => propext (iff_true_intro (hi j)))
  cases k with
  | reaches X ℓ =>
    refine Iff.trans ?_ (reaches_iff_chain (hr i) (L := L) fun h => ?_).symm
    · exact or_congr_right ⟨fun ⟨j, m, hj, hm, hl, h⟩ => ⟨m, hm, hl, hmono _ _ hj _ _ _ h⟩,
        fun ⟨m, hm, hl, h⟩ => ⟨i, m, le_rfl, hm, hl, h⟩⟩
    · rcases Nat.le_total ℓ L with hℓ | hℓ
      · rwa [Nat.min_eq_left hℓ]
      · rw [Nat.min_eq_right hℓ]; exact hL i X b ℓ hX h
  | _ => exact Iff.rfl

theorem exists_org_byWhole_modes {F : ℕ → OrgIn I} (hF : ∀ X, (F X).1.wellFormed = true)
    (hE : ∀ X i j, i ≤ j → (F X).2 i ⊆ (F X).2 j) (N : ℕ) :
    ∃ θ : OrgIn I, θ.1.wellFormed = true ∧ N ≤ θ.1.n ∧
      ((∀ X, (F X).1.H.disjointStar = true) → θ.1.H.disjointStar = true) ∧
      (∀ i, (∀ j, j ≤ i) → θ.2 i = θ.1.H.edge) ∧ (∀ i j, i ≤ j → θ.2 i ⊆ θ.2 j) ∧
      ∀ i k, k.whole < N → ∀ b,
        ((inMode θ.1 (θ.2 i)).atoms.holds k b ↔ (inMode (F k.whole).1 ((F k.whole).2 i)).atoms.holds k b) := by
  have := Fintype.ofFinite I
  let G (X : ℕ) (i : I) : Atoms := (inMode (F X).1 ((F X).2 i)).atoms
  have wG X i := inMode_wellFormed (hF X) ((F X).2 i)
  have hG X i : G X i = withReach (F X).1.atoms (G X i).reaches := inMode_atoms ..
  choose R L hR hL using fun p : ℕ × I => exists_bounds (wG p.1 p.2)
  let A : Atoms := byWhole fun X => (F X).1.atoms
  let r : I → ℕ → ℕ → ℕ → Prop := fun i b X ℓ => (G X i).reaches b X ℓ
  have hh i k b : (withReach A (r i)).holds k b ↔ (G k.whole i).holds k b := by rw [hG]; cases k <;> rfl
  have le {f : ℕ × I → ℕ} {X i} (hX : X < N) : f (X, i) ≤ (Finset.range N ×ˢ (Finset.univ : Finset I)).sup f :=
    Finset.le_sup (f := f) (Finset.mk_mem_product (Finset.mem_range.2 hX) (Finset.mem_univ i))
  obtain ⟨O, E, w, hn, hs, ht, hm, -, ag⟩ := exists_org_modes_eq (A := A) (r := r) (N := N)
    (L := (Finset.range N ×ˢ (Finset.univ : Finset I)).sup L) (R := (Finset.range N ×ˢ (Finset.univ : Finset I)).sup R)
    (fun i => by
      have : withReach A (r i) = byWhole fun X => withReach (F X).1.atoms (G X i).reaches := rfl
      rw [this]; exact organizational_byWhole fun X => hG X i ▸ organizational_atoms (wG X i))
    (fun i j hij b X ℓ => reaches_of_subset (hE X i j hij))
    (fun i k b hX h => (hR (k.whole, i) k b ((hh i k b).1 h)).trans_le (le hX))
    (fun i X b ℓ hX h => reaches_mono (organizational_atoms (wG X i)) (le hX) (hL (X, i) X b ℓ h))
  exact ⟨⟨O, E⟩, w, hn ▸ Nat.le_add_right _ _, fun h => hs fun X => componentsDisjoint_atoms (hF X) (h X) X, ht, hm,
    fun i k hX b => (ag i k hX b).trans (hh i k b)⟩

end Cascade.Organization.Supplier.SplicedModes
