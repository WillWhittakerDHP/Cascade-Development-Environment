import Cascade.Language.Locality
import CascadeMemory.Language.Preservation.DepthAndVariables
import Mathlib.Data.Int.Interval

/-!
# Disjoint copies of the integers with successor

`chains K` is the disjoint union of copies of the integers indexed by `K`, with the relation from each element to its
successor.  For nonempty `K` and `K'` the interpretations `chains K` and `chains K'` satisfy the same sentences
(`agree`): `n` rounds can be played from two assignments with values at the same finitely many variables, when any two
of these that are at most `2 ^ n` apart on one side are at the same distance on the other (`survives`).  So no sentence
says that there is one copy only (`one_chain_not_definable`).

One copy and several are related by no back-and-forth system (`no_backForth`): elements of two copies are never joined
by a walk along the relation, elements of one copy are.  So infinite domains can agree on all sentences, with every
finite number of rounds playable from the empty assignments, and have no back-and-forth system that relates these
(`agree_without_backForth`).
-/

set_option autoImplicit false

namespace Cascade.Language.SuccessorChains

open Function Ray

variable {K K' : Type} {ρ : Assign (K × ℤ)} {ρ' : Assign (K' × ℤ)}

/-- The element `k` steps after `u`, in the same copy. -/
def shift (u : K × ℤ) (k : ℤ) : K × ℤ := (u.1, u.2 + k)

theorem shift_shift (u : K × ℤ) (k l : ℤ) : shift (shift u k) l = shift u (k + l) := by simp [shift, add_assoc]

theorem eq_shift_iff {u v : K × ℤ} {k : ℤ} : v = shift u k ↔ u = shift v (-k) := by
  constructor <;> rintro rfl <;> simp [shift]

theorem self_eq_shift_iff {u : K × ℤ} {k : ℤ} : u = shift u k ↔ k = 0 := by simp [shift, Prod.ext_iff]

variable (K) in
/-- The copies of the integers indexed by `K`, each element related to its successor. -/
def chains : Interp sig (K × ℤ) := ⟨fun _ => Set.univ, fun _ => none, fun _ es => ∃ u, es = [u, shift u 1]⟩

/-- Finitely many variables have values, the same on both sides, and distances up to `N` are the same. -/
structure Near (N : ℕ) (ρ : Assign (K × ℤ)) (ρ' : Assign (K' × ℤ)) : Prop where
  finite : {x | ρ x ≠ none}.Finite
  none_iff : ∀ x, ρ x = none ↔ ρ' x = none
  dist : ∀ x y u v u' v', ρ x = some u → ρ y = some v → ρ' x = some u' → ρ' y = some v' →
    ∀ k : ℤ, k.natAbs ≤ N → (v = shift u k ↔ v' = shift u' k)

namespace Near

theorem empty (N : ℕ) : Near N (Assign.empty : Assign (K × ℤ)) (Assign.empty : Assign (K' × ℤ)) :=
  ⟨by simp [Assign.empty], fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ _ h => nomatch h⟩

theorem swap {N : ℕ} (h : Near N ρ ρ') : Near N ρ' ρ :=
  ⟨h.finite.subset fun x hx h' => hx ((h.none_iff x).1 h'), fun x => (h.none_iff x).symm,
    fun x y u v u' v' h1 h2 h3 h4 k hk => (h.dist x y u' v' u v h3 h4 h1 h2 k hk).symm⟩

theorem exists_some {N : ℕ} (h : Near N ρ ρ') {x : ℕ} {u : K × ℤ} (hx : ρ x = some u) : ∃ u', ρ' x = some u' :=
  Option.ne_none_iff_exists'.1 fun h' => by simp [(h.none_iff x).2 h'] at hx

theorem extend [Nonempty K'] {N : ℕ} (h : Near (N + N) ρ ρ') (x : ℕ) (e : K × ℤ) :
    ∃ e', Near N (update ρ x (some e)) (update ρ' x (some e')) := by
  obtain ⟨e', he⟩ : ∃ e', ∀ y ≠ x, ∀ v v', ρ y = some v → ρ' y = some v' → ∀ k : ℤ, k.natAbs ≤ N →
      (v = shift e k ↔ v' = shift e' k) := by
    by_cases hc : ∃ y u, ρ y = some u ∧ ∃ k : ℤ, k.natAbs ≤ N ∧ e = shift u k
    · obtain ⟨y, u, hy, k, hk, rfl⟩ := hc
      obtain ⟨u', hy'⟩ := h.exists_some hy
      refine ⟨shift u' k, fun z _ v v' hz hz' l hl => ?_⟩
      rw [shift_shift, shift_shift]
      exact h.dist y z u v u' v' hy hz hy' hz' _ (by omega)
    · have fin : (⋃ y ∈ {y | ρ y ≠ none}, ⋃ k ∈ Set.Icc (-N : ℤ) N,
          {e' | ∃ v', ρ' y = some v' ∧ e' = shift v' k}).Finite := by
        refine h.finite.biUnion fun y _ => (Set.finite_Icc _ _).biUnion fun k _ => ?_
        refine Set.Subsingleton.finite ?_
        rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
        rw [Option.some.inj (hv.symm.trans hw)]
      obtain ⟨e', he'⟩ := fin.exists_notMem
      refine ⟨e', fun y _ v v' hy hy' k hk => iff_of_false (fun hv => hc ⟨y, v, hy, -k, by omega, eq_shift_iff.1 hv⟩)
        fun hv => he' ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨y, by simp [hy], -k, Set.mem_Icc.2 (by omega), v', hy', eq_shift_iff.1 hv⟩
  refine ⟨e', (h.finite.insert x).subset fun y hy => ?_, fun y => ?_, fun y z u v u' v' h1 h2 h3 h4 k hk => ?_⟩
  · by_cases hyx : y = x
    · exact .inl hyx
    · exact .inr (by simpa [update_of_ne hyx] using hy)
  · by_cases hyx : y = x
    · subst hyx; simp
    · simpa [update_of_ne hyx] using h.none_iff y
  · by_cases hy : y = x <;> by_cases hz : z = x
    · subst hy hz
      simp only [update_self, Option.some.injEq] at h1 h2 h3 h4
      subst h1 h2 h3 h4
      rw [self_eq_shift_iff, self_eq_shift_iff]
    · subst hy
      simp only [update_self, update_of_ne hz, Option.some.injEq] at h1 h2 h3 h4
      subst h1 h3
      exact he z hz v v' h2 h4 k hk
    · subst hz
      simp only [update_self, update_of_ne hy, Option.some.injEq] at h1 h2 h3 h4
      subst h2 h4
      rw [eq_shift_iff, eq_shift_iff (u := u')]
      exact he y hy u u' h1 h3 (-k) (by omega)
    · simp only [update_of_ne hy, update_of_ne hz] at h1 h2 h3 h4
      exact h.dist y z u v u' v' h1 h2 h3 h4 k (by omega)

theorem sat_rel {N : ℕ} (hN : 1 ≤ N) (h : Near N ρ ρ') (r : sig.rel) (ts : List Term)
    (hs : sat (chains K) ρ (.rel r ts)) : sat (chains K') ρ' (.rel r ts) := by
  obtain ⟨es, hes, u, rfl⟩ := hs
  obtain _ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩ := evalList_eq_some_iff.1 hes
  rename_i t s
  obtain x | _ := t
  swap; · exact nomatch h1
  obtain y | _ := s
  swap; · exact nomatch h2
  obtain ⟨u', hx⟩ := h.exists_some h1
  obtain ⟨v', hy⟩ := h.exists_some h2
  have : v' = shift u' 1 := (h.dist x y _ _ _ _ h1 h2 hx hy 1 (by simpa using hN)).1 rfl
  subst this
  exact ⟨_, evalList_eq_some_iff.2 (.cons hx (.cons hy .nil)), u', rfl⟩

theorem sat_eq {N : ℕ} (h : Near N ρ ρ') (t s : Term) (hs : sat (chains K) ρ (.eq t s)) :
    sat (chains K') ρ' (.eq t s) := by
  obtain ⟨u, h1, h2⟩ := hs
  obtain x | _ := t
  swap; · exact nomatch h1
  obtain y | _ := s
  swap; · exact nomatch h2
  obtain ⟨u', hx⟩ := h.exists_some h1
  obtain ⟨v', hy⟩ := h.exists_some h2
  have : v' = shift u' 0 := (h.dist x y _ _ _ _ h1 h2 hx hy 0 (Nat.zero_le _)).1 (self_eq_shift_iff.2 rfl)
  exact ⟨u', hx, hy.trans (by rw [this]; simp [shift])⟩

theorem atomsPass {N : ℕ} (hN : 1 ≤ N) (h : Near N ρ ρ') (X : Set ℕ) (A B : Set sig.rel) :
    AtomsPass X A B (chains K) (chains K') ρ ρ' :=
  ⟨fun r _ ts _ => h.sat_rel hN r ts, fun r _ ts _ => h.swap.sat_rel hN r ts,
    fun t s _ _ => ⟨h.sat_eq t s, h.swap.sat_eq t s⟩⟩

theorem survives [Nonempty K] [Nonempty K'] (X : Set ℕ) (W : Set (ℕ × sig.sort)) (A B : Set sig.rel) :
    ∀ {n : ℕ} {ρ : Assign (K × ℤ)} {ρ' : Assign (K' × ℤ)}, Near (2 ^ n) ρ ρ' →
      Survives X W A B (chains K) (chains K') n ρ ρ'
  | 0, _, _, h => survives_zero.2 (h.atomsPass le_rfl X A B)
  | n + 1, _, _, h => by
    have h' := Nat.two_pow_succ n ▸ h
    refine survives_succ.2 ⟨h.atomsPass Nat.one_le_two_pow X A B, fun x _ _ _ e _ => ?_, fun x _ _ _ e' _ => ?_⟩
    · obtain ⟨e', he⟩ := h'.extend x e
      exact ⟨e', trivial, he.survives X W A B⟩
    · obtain ⟨e, he⟩ := h'.swap.extend x e'
      exact ⟨e, trivial, he.swap.survives X W A B⟩

end Near

theorem agree [Nonempty K] [Nonempty K'] (φ : Formula sig) :
    sat (chains K) Assign.empty φ ↔ sat (chains K') Assign.empty φ := by
  have key (K K' : Type) [Nonempty K] [Nonempty K'] (h : sat (chains K) Assign.empty φ) :
      sat (chains K') Assign.empty φ :=
    ((Near.empty _).survives Set.univ Set.univ Set.univ Set.univ).carries (n := φ.depth) φ
      ⟨⟨⟨fun _ _ => trivial, fun _ _ => trivial⟩, φ.within_univ⟩, le_rfl⟩ h
  exact ⟨key K K', key K' K⟩

theorem one_chain_not_definable :
    ¬ ∃ φ : Formula sig, ∀ (K : Type) [Nonempty K], sat (chains K) Assign.empty φ ↔ Subsingleton K := by
  rintro ⟨φ, h⟩
  have := (h Bool).1 ((agree φ).1 ((h Unit).2 inferInstance))
  exact Bool.false_ne_true (Subsingleton.elim _ _)

theorem no_backForth [Subsingleton K] [Nontrivial K'] {Z : Assign (K × ℤ) → Assign (K' × ℤ) → Prop}
    (hZ : BackForth Set.univ Set.univ Set.univ Set.univ (chains K) (chains K') Z) : ¬ Z Assign.empty Assign.empty := by
  -- Values in one copy on the left and in two copies on the right: walk along the left until the two meet.
  have walk : ∀ (n : ℕ) ρ ρ' (y : ℕ) u v u' v', Z ρ ρ' → ρ 0 = some u → ρ y = some v → ρ' 0 = some u' →
      ρ' y = some v' → v'.1 ≠ u'.1 → (v.2 - u.2).natAbs = n → False := by
    intro n
    induction n with
    | zero =>
      intro ρ ρ' y u v u' v' h h0 hy h0' hy' hne hn
      have hvu : v = u := Prod.ext (Subsingleton.elim _ _) (by omega)
      obtain ⟨w, h1, h2⟩ := ((hZ.atoms h).eq (.var y) (.var 0) trivial trivial).1 ⟨u, by rw [← hvu]; exact hy, h0⟩
      exact hne (by rw [Option.some.inj (hy'.symm.trans h1), Option.some.inj (h0'.symm.trans h2)])
    | succ n ih =>
      intro ρ ρ' y u v u' v' h h0 hy h0' hy' hne hn
      have h1 : (0 : ℕ) ≠ y + 1 := by omega
      have h2 : y ≠ y + 1 := by omega
      by_cases hpos : 0 < v.2 - u.2
      · obtain ⟨w', -, hw⟩ := hZ.forth h (y + 1) trivial () trivial (shift v (-1)) trivial
        obtain ⟨es, hes, a, rfl⟩ := (hZ.atoms hw).pos () trivial [.var (y + 1), .var y] (fun t _ => t.within_univ)
          ⟨_, evalList_eq_some_iff.2 (.cons (update_self ..) (.cons ((update_of_ne h2 _ _).trans hy) .nil)),
            shift v (-1), by simp [shift]⟩
        obtain _ | ⟨e1, _ | ⟨e2, ⟨⟩⟩⟩ := evalList_eq_some_iff.1 hes
        have e1 : w' = a := by simpa [Term.eval] using e1
        have e2 : v' = shift a 1 := Option.some.inj (hy'.symm.trans ((update_of_ne h2 _ _).symm.trans e2))
        exact ih _ _ (y + 1) u _ u' _ hw ((update_of_ne h1 _ _).trans h0) (update_self ..)
          ((update_of_ne h1 _ _).trans h0') (update_self ..) (by rw [e1]; rw [e2] at hne; exact hne)
          (by simp only [shift]; omega)
      · obtain ⟨w', -, hw⟩ := hZ.forth h (y + 1) trivial () trivial (shift v 1) trivial
        obtain ⟨es, hes, a, rfl⟩ := (hZ.atoms hw).pos () trivial [.var y, .var (y + 1)] (fun t _ => t.within_univ)
          ⟨_, evalList_eq_some_iff.2 (.cons ((update_of_ne h2 _ _).trans hy) (.cons (update_self ..) .nil)), v, rfl⟩
        obtain _ | ⟨e1, _ | ⟨e2, ⟨⟩⟩⟩ := evalList_eq_some_iff.1 hes
        have e1 : v' = a := Option.some.inj (hy'.symm.trans ((update_of_ne h2 _ _).symm.trans e1))
        have e2 : w' = shift a 1 := by simpa [Term.eval] using e2
        exact ih _ _ (y + 1) u _ u' _ hw ((update_of_ne h1 _ _).trans h0) (update_self ..)
          ((update_of_ne h1 _ _).trans h0') (update_self ..) (by rw [e2]; rw [e1] at hne; exact hne)
          (by simp only [shift]; omega)
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne K'
  obtain ⟨u, -, h1⟩ := hZ.back h 0 trivial () trivial (a, 0) trivial
  obtain ⟨v, -, h2⟩ := hZ.back h1 1 trivial () trivial (b, 0) trivial
  exact walk _ _ _ 1 u v (a, 0) (b, 0) h2 (by simp) (by simp) (by simp) (by simp) hab.symm rfl

theorem agree_without_backForth :
    (∀ φ, sat (chains Unit) Assign.empty φ ↔ sat (chains Bool) Assign.empty φ) ∧
      (∀ n, Survives Set.univ Set.univ Set.univ Set.univ (chains Unit) (chains Bool) n Assign.empty Assign.empty) ∧
      ¬ ∃ Z, BackForth Set.univ Set.univ Set.univ Set.univ (chains Unit) (chains Bool) Z ∧
        Z Assign.empty Assign.empty :=
  ⟨agree, fun _ => (Near.empty _).survives _ _ _ _, fun ⟨_, hZ, h⟩ => no_backForth hZ h⟩

end Cascade.Language.SuccessorChains
