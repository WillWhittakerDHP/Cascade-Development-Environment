import Cascade.Language.Locality
import CascadeMemory.Language.Definability.PosExTopology
import CascadeMemory.Language.DisjointUnion.PositiveExistential
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin

/-!
# Directed paths and directed cycles

A table that receives every finite directed path receives a directed cycle (`exists_dicycle_le`), and one directed cycle
maps into another iff the second length divides the first (`dicycle_le_iff`).

* The paths, an increasing sequence under homomorphism, have no least upper bound among finite tables (`paths_no_lub`).
* An interpretation that decides "somewhere" for the positive existential sentences over the paths is homomorphically
  equivalent to no table (`not_homEquiv_table`).  The ray is one, and the disjoint union of the paths is another
  (`union_decides`).
* The up-set of the ray is compact, as every principal up-set is (`Definability.isCompact_upset`), but not open
  (`upset_ray_not_isOpen`).  So it is not a compact open set, and no positive existential sentence defines it.
* The directed cycles of prime length are infinitely many and pairwise incomparable; no visible supported table decides
  "everywhere" over them, and no positive existential sentence defines their up-set.
-/

set_option autoImplicit false

namespace Cascade.Language.Ray

theorem path_mono {m n : ℕ} (h : m ≤ n) : HomLE (path m).toInterp (path n).toInterp :=
  ⟨{ toFun := id
     dom := fun _ e he => by
      have : e < m + 1 := List.mem_range.1 he
      exact List.mem_range.2 (by simp only [id]; omega)
     const := fun _ _ h => by simp [Table.toInterp, path] at h
     holds := fun _ es he => by
      obtain ⟨i, hi, rfl⟩ := mem_path_holds.1 he
      exact mem_path_holds.2 ⟨i, by omega, rfl⟩ }⟩

/-- The directed cycle `0 → 1 → ⋯ → n - 1 → 0`. -/
def dicycle (n : ℕ) : Table sig :=
  ⟨fun _ => List.range n, fun _ => none, fun _ => (List.range n).map fun i => [i, (i + 1) % n]⟩

theorem mem_dicycle_holds {n : ℕ} {es : List ℕ} : es ∈ (dicycle n).holds () ↔ ∃ i < n, es = [i, (i + 1) % n] := by
  simp [dicycle, eq_comm]

theorem dicycle_visible (n : ℕ) : (dicycle n).toInterp.Visible := by
  intro _ es hes e he
  obtain ⟨i, hi, rfl⟩ := mem_dicycle_holds.1 hes
  refine .inl ⟨(), List.mem_range.2 ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hi
  · exact Nat.mod_lt _ (by omega)

def dicycleSupport (n : ℕ) : (dicycle n).Support where
  sorts := [()]
  rels := [()]
  names := []
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover _ _ _ := List.mem_singleton.2 rfl
  names_cover _ _ h := by simp [dicycle] at h

theorem ray_le_dicycle {n : ℕ} (hn : 0 < n) : HomLE ray (dicycle n).toInterp :=
  ⟨{ toFun := (· % n)
     dom := fun _ e _ => List.mem_range.2 (Nat.mod_lt e hn)
     const := fun _ _ h => by simp [ray] at h
     holds := fun _ es ⟨i, hi⟩ => by
      subst hi
      exact mem_dicycle_holds.2 ⟨i % n, Nat.mod_lt i hn, by simp⟩ }⟩

theorem path_le_dicycle (m : ℕ) {n : ℕ} (hn : 0 < n) : HomLE (path m).toInterp (dicycle n).toInterp :=
  (path_le _ ⟨m, rfl⟩).trans (ray_le_dicycle hn)

theorem dicycle_le_iff {m n : ℕ} (hn : 0 < n) :
    HomLE (dicycle m).toInterp (dicycle n).toInterp ↔ n ∣ m := by
  constructor
  · rintro ⟨f⟩
    have hstep : ∀ i < m, f.toFun ((i + 1) % m) = (f.toFun i + 1) % n := by
      intro i hi
      obtain ⟨j, -, hj⟩ := mem_dicycle_holds.1 (f.holds () _ (mem_dicycle_holds.2 ⟨i, hi, rfl⟩))
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hj
      rw [hj.2, hj.1]
    have hval : ∀ i ≤ m, f.toFun (i % m) ≡ f.toFun 0 + i [MOD n] := by
      intro i hi
      induction i with
      | zero => simp [Nat.ModEq.refl]
      | succ i ih =>
        have := ih (by omega)
        rw [Nat.mod_eq_of_lt (by omega)] at this
        rw [hstep i hi]
        exact (Nat.mod_modEq _ _).trans (this.add_right 1)
    have := hval m le_rfl
    rw [Nat.mod_self] at this
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' _ this).symm
  · intro h
    exact ⟨{ toFun := (· % n)
             dom := fun _ e _ => List.mem_range.2 (Nat.mod_lt e hn)
             const := fun _ _ h => by simp [Table.toInterp, dicycle] at h
             holds := fun _ es he => by
              obtain ⟨i, -, rfl⟩ := mem_dicycle_holds.1 he
              exact mem_dicycle_holds.2 ⟨i % n, Nat.mod_lt i hn, by simp [Nat.mod_mod_of_dvd _ h]⟩ }⟩

theorem exists_dicycle_le {T : Table sig} (h : ∀ n, HomLE (path n).toInterp T.toInterp) :
    ∃ n, 0 < n ∧ HomLE (dicycle n).toInterp T.toInterp := by
  obtain ⟨f⟩ := h (T.dom ()).length
  obtain ⟨i, j, hj, hij, he⟩ : ∃ i j, j ≤ (T.dom ()).length ∧ i < j ∧ f.toFun i = f.toFun j := by
    obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range ((T.dom ()).length + 1)) (t := (T.dom ()).toFinset) (f := f.toFun)
      (by simpa using Nat.lt_succ_of_le (List.toFinset_card_le (T.dom ())))
      (fun i hi => List.mem_toFinset.2 (f.dom () i (List.mem_range.2 (Finset.mem_range.1 hi))))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, by omega, h, he⟩
    · exact ⟨j, i, by omega, h, he.symm⟩
  refine ⟨j - i, by omega, ⟨⟨fun e => f.toFun (i + e), fun _ e hd => ?_,
    fun _ _ h => by simp [Table.toInterp, dicycle] at h, fun _ es hs => ?_⟩⟩⟩
  · have : e < j - i := List.mem_range.1 hd
    exact f.dom () _ (List.mem_range.2 (by omega))
  · obtain ⟨e, hlt, rfl⟩ := mem_dicycle_holds.1 hs
    have key := f.holds () _ (mem_path_holds.2 ⟨i + e, by omega, rfl⟩)
    have : f.toFun (i + (e + 1) % (j - i)) = f.toFun (i + e + 1) := by
      rcases Nat.lt_or_ge (e + 1) (j - i) with h | h
      · rw [Nat.mod_eq_of_lt h, Nat.add_assoc]
      · rw [show e + 1 = j - i by omega, Nat.mod_self, show i + e + 1 = j by omega, Nat.add_zero, he]
    show T.toInterp.holds () [f.toFun (i + e), f.toFun (i + (e + 1) % (j - i))]
    rw [this]
    exact key

theorem paths_no_lub :
    ¬ ∃ T : Table sig, (∀ n, HomLE (path n).toInterp T.toInterp) ∧
      ∀ U : Table sig, U.Supported → U.toInterp.Visible → (∀ n, HomLE (path n).toInterp U.toInterp) →
        HomLE T.toInterp U.toInterp := by
  rintro ⟨T, hT, hle⟩
  obtain ⟨n, hn, h⟩ := exists_dicycle_le hT
  have := (dicycle_le_iff n.succ_pos).1
    (h.trans (hle _ ⟨dicycleSupport _⟩ (dicycle_visible _) fun m => path_le_dicycle m n.succ_pos))
  exact absurd (Nat.le_of_dvd hn this) (by omega)

/-! ## Deciders of possibility over the paths -/

theorem not_homEquiv_table {E : Type} [Nonempty E] {J : Interp sig E}
    (h : ∀ φ : Formula sig, φ.PosEx → ((∃ I ∈ family, sat I Assign.empty φ) ↔ sat J Assign.empty φ)) :
    ¬ ∃ T : Table sig, HomEquiv J T.toInterp := by
  rintro ⟨T, ⟨f⟩, ⟨g⟩⟩
  have hp : ∀ n, HomLE (path n).toInterp T.toInterp := fun n =>
    ⟨f.comp ((Table.sat_canon_iff (pathSupport n) (path_visible n) J).1
      ((h _ (Table.canon_posEx _)).1 ⟨_, ⟨n, rfl⟩, Table.sat_canon_self _ (path_visible n)⟩)).some⟩
  obtain ⟨n, hn, ⟨c⟩⟩ := exists_dicycle_le hp
  obtain ⟨_, ⟨m, rfl⟩, hs⟩ := (h _ (Table.canon_posEx (dicycleSupport n))).2
    ((Table.sat_canon_iff _ (dicycle_visible n) J).2 ⟨g.comp c⟩)
  exact no_hom m ((ray_le_dicycle hn).trans ((Table.sat_canon_iff _ (dicycle_visible n) _).1 hs))

theorem union_decides : DisjointUnion.UnionDecides family := by
  refine (DisjointUnion.union_decides_iff (by rintro _ ⟨n, rfl⟩ c; rfl)).2 ⟨⟨_, 0, rfl⟩, ?_⟩
  rintro φ ψ hφ hψ ⟨_, ⟨m, rfl⟩, h1⟩ ⟨_, ⟨n, rfl⟩, h2⟩
  exact ⟨_, ⟨max m n, rfl⟩, posEx_mono hφ _ _ (path_mono (le_max_left m n)) h1,
    posEx_mono hψ _ _ (path_mono (le_max_right m n)) h2⟩

theorem upset_ray_not_isOpen : ¬ IsOpen {J : Interp sig ℕ | HomLE ray J} := by
  intro ho
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hr, hsub⟩ :=
    Definability.isTopologicalBasis_posEx.exists_subset_of_mem_open (HomLE.refl ray) ho
  exact no_hom _ (hsub (sentence_of_ray φ hφ hr))

/-! ## The directed cycles of prime length -/

def primeCycles : Set (Interp sig ℕ) := {I | ∃ p, p.Prime ∧ I = (dicycle p).toInterp}

theorem primeCycles_infinite : primeCycles.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun p : Nat.Primes => (dicycle p).toInterp) (fun p q h => ?_)
    fun p => ⟨p, p.2, rfl⟩
  have h : (dicycle p).toInterp = (dicycle q).toInterp := h
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1
    ((dicycle_le_iff q.2.pos).1 (h ▸ HomLE.refl _))).symm

theorem primeCycles_antichain : IsAntichain HomLE primeCycles := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne h
  exact hne (by rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 ((dicycle_le_iff hq.pos).1 h)])

theorem primeCycles_no_decider {B : Table sig} (S : B.Support) (hB : B.toInterp.Visible) :
    ¬ ∀ φ : Formula sig, φ.PosEx →
      ((∀ I ∈ primeCycles, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ) := by
  intro h
  obtain ⟨n, hn, hnB⟩ := exists_dicycle_le (T := B) fun m => (Table.sat_canon_iff (pathSupport m) (path_visible m) _).1
    ((h _ (Table.canon_posEx _)).1 fun _ ⟨p, hp, e⟩ => e ▸
      (Table.sat_canon_iff _ (path_visible m) _).2 (path_le_dicycle m hp.pos))
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have hBp : HomLE B.toInterp (dicycle p).toInterp := (Table.sat_canon_iff S hB _).1
    ((h _ (Table.canon_posEx S)).2 (Table.sat_canon_self S hB) _ ⟨p, hp, rfl⟩)
  exact absurd (Nat.le_of_dvd hn ((dicycle_le_iff hp.pos).1 (hnB.trans hBp))) (by omega)

theorem sentence_of_dicycle {φ : Formula sig} (hφ : φ.PosEx) {n : ℕ} (hn : φ.exCount < n)
    (h : sat (dicycle n).toInterp Assign.empty φ) : sat ray Assign.empty φ := by
  obtain ⟨W, hW, hs⟩ := posEx_small_model hφ h
  obtain ⟨v, hv, hvW⟩ : ∃ v < n, v ∉ W := by
    by_contra hc
    push Not at hc
    have := List.nodup_range.length_le_of_subset fun v hv => hc v (List.mem_range.1 hv)
    simp only [List.length_range] at this
    omega
  have hne : ∀ e, (e ∈ W ∨ ∃ c, (dicycle n).toInterp.const c = some e) → e ≠ v := by
    rintro e (he | ⟨c, hc⟩) rfl
    · exact hvW he
    · simp [Table.toInterp, dicycle] at hc
  refine Hom.sentence_of_posEx (I := (dicycle n).toInterp.restrict _) (J := ray)
    { toFun := fun e => if v < e then e - v - 1 else e + n - v - 1, dom := fun _ _ _ => trivial,
      const := fun _ _ hc => by simp [Interp.restrict, Table.toInterp, dicycle] at hc,
      holds := fun _ es ⟨hes, hP⟩ => ?_ } hφ hs
  obtain ⟨i, hi, rfl⟩ := mem_dicycle_holds.1 hes
  have h1 := hne _ (hP i (by simp))
  have h2 := hne _ (hP ((i + 1) % n) (by simp))
  refine ⟨_, List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩
  rcases Nat.lt_or_ge (i + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h] at h2 ⊢
    dsimp only
    split_ifs <;> omega
  · rw [show i + 1 = n by omega, Nat.mod_self] at h2 ⊢
    dsimp only
    split_ifs <;> omega

theorem primeCycles_upset_not_definable :
    ¬ ∃ ψ : Formula sig, ψ.PosEx ∧
      ∀ J : Interp sig ℕ, sat J Assign.empty ψ ↔ ∃ I ∈ primeCycles, HomLE I J := by
  rintro ⟨ψ, hψ, hdef⟩
  obtain ⟨p, hlt, hp⟩ := Nat.exists_infinite_primes (ψ.exCount + 1)
  have hr := sentence_of_dicycle hψ hlt ((hdef _).2 ⟨_, ⟨p, hp, rfl⟩, HomLE.refl _⟩)
  obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := (hdef _).1 (sentence_of_ray ψ hψ hr)
  exact no_hom _ ((ray_le_dicycle hq.pos).trans h)

end Cascade.Language.Ray
