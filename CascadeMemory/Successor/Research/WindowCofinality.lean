import Research.B047.DirectedFiniteLocal

/-!
# Countable cofinality for coordinate windows

Informal research file, based on Cascade development commit
94ef71f926aac1a348c7533cc949a4dddd9db985.  Uses the actual restriction,
compatibility, realization and free realization definitions.

The general inverse-system result is Henkin's.  For the converse here the
bonding maps must be literal restrictions on the prescribed windows.
A single family of labels (natural number, window index) suffices.
-/

set_option autoImplicit false

namespace Research.WindowCofinality

open Cascade.Answer Research.WindowGluing Research.B026.Factor
open Research.B047.DirectedFiniteLocal (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

/-- A countable subfamily cofinal for inclusion, without requiring the
enumeration to be increasing.  A largest window may be repeated. -/
def CountablyCofinal (U : ι → Set P) : Prop :=
  ∃ c : ℕ → ι, ∀ i, ∃ n, U i ⊆ U (c n)

/-- At each point give a number and the name of a window containing it.
Only boundedly many numbers are used locally. Equal numbers name the same window. -/
def labels (U : ι → Set P) (A : Set P) : Set (A → ℕ × ι) :=
  {x | (∃ n : ℕ, ∀ p, (x p).1 < n) ∧ (∀ p, p.1 ∈ U (x p).2) ∧
    ∀ p q, (x p).1 = (x q).1 → (x p).2 = (x q).2}

theorem labels_nonempty (U : ι → Set P) (i : ι) : (labels U (U i)).Nonempty :=
  ⟨fun _ => (0, i), ⟨1, fun _ => Nat.zero_lt_one⟩, fun p => p.2, fun _ _ _ => rfl⟩

/-- On any subwindow the allowable labels are exactly the restrictions.
Use one fresh number for all added points, naming the larger window. -/
theorem labels_image (U : ι → Set P) (i : ι) {A : Set P} (h : A ⊆ U i) :
    Field (labels U (U i)) (resSub (V := fun _ => ℕ × ι) h) = labels U A := by
  classical
  ext z
  constructor
  · rintro ⟨x, ⟨⟨n, hn⟩, hm, he⟩, rfl⟩
    exact ⟨⟨n, fun p => hn ⟨p.1, h p.2⟩⟩, fun p => hm ⟨p.1, h p.2⟩,
      fun p q => he ⟨p.1, h p.2⟩ ⟨q.1, h q.2⟩⟩
  · rintro ⟨⟨n, hn⟩, hm, he⟩
    let y : U i → ℕ × ι := fun p => if hp : p.1 ∈ A then z ⟨p.1, hp⟩ else (n, i)
    refine ⟨y, ⟨⟨n+1, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using Nat.lt_succ_of_lt (hn ⟨p.1, hp⟩)
      · simp [y, hp]
    · intro p
      by_cases hp : p.1 ∈ A
      · simpa only [y, dif_pos hp] using hm ⟨p.1, hp⟩
      · simpa only [y, dif_neg hp] using p.2
    · intro p q
      by_cases hp : p.1 ∈ A
      · by_cases hq : q.1 ∈ A
        · simpa only [y, dif_pos hp, dif_pos hq] using he ⟨p.1, hp⟩ ⟨q.1, hq⟩
        · simp only [y, dif_pos hp, dif_neg hq]
          exact fun h' => False.elim ((hn ⟨p.1, hp⟩).ne h')
      · by_cases hq : q.1 ∈ A
        · simp only [y, dif_neg hp, dif_pos hq]
          exact fun h' => False.elim ((hn ⟨q.1, hq⟩).ne h'.symm)
        · simp [y, hp, hq]
    · funext p
      simp [resSub, y, p.2]

theorem labels_compatible (U : ι → Set P) :
    PairwiseCompatible (V := fun _ => ℕ × ι) U (fun i => labels U (U i)) :=
  fun i j => (labels_image U i Set.inter_subset_left).trans
    (labels_image U j Set.inter_subset_right).symm

theorem labels_attainable (U : ι → Set P) :
    LocallyAttainable (V := fun _ => ℕ × ι) Set.univ U (fun i => labels U (U i)) := by
  classical
  intro i x _
  exact ⟨fun p => if hp : p ∈ U i then x ⟨p, hp⟩ else (0, i), trivial,
    funext fun p => by simp [res, p.2]⟩

/-- One whole in this particular example forces countable cofinality. -/
theorem cofinal_of_labels [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) {g : P → ℕ × ι}
    (hg : ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i)) :
    CountablyCofinal U := by
  classical
  have share : ∀ p q, (g p).1 = (g q).1 → q ∈ U (g p).2 := by
    intro p q hpq
    obtain ⟨i, hi⟩ := hv p
    obtain ⟨j, hj⟩ := hv q
    obtain ⟨k, hk, hk'⟩ := hd i j
    have he : (g p).2 = (g q).2 := (hg k).2.2 ⟨p, hk hi⟩ ⟨q, hk' hj⟩ hpq
    rw [he]
    exact (hg k).2.1 ⟨q, hk' hj⟩
  have bound : ∀ n : ℕ, ∃ i, ∀ p, (g p).1 < n → p ∈ U i := by
    intro n
    induction n with
    | zero => exact ⟨Classical.arbitrary ι, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases h : ∃ p, (g p).1 = n
      · obtain ⟨p, hp⟩ := h
        obtain ⟨k, hk, hk'⟩ := hd i (g p).2
        refine ⟨k, fun q hq => ?_⟩
        rcases (Nat.le_of_lt_succ hq).eq_or_lt with he | hl
        · exact hk' (share p q (hp.trans he.symm))
        · exact hk (hi q hl)
      · refine ⟨i, fun q hq => hi q ?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hq) (fun he => h ⟨q, he⟩)
  choose c hc using bound
  refine ⟨c, fun i => ?_⟩
  obtain ⟨n, hn⟩ := (hg i).1
  exact ⟨n, fun p hp => hc n p (hn ⟨p, hp⟩)⟩

/-! ## Extension along a cofinal sequence -/

/-- Start with a specified window, then include each term of a cofinal
sequence in turn. Directedness makes the resulting sequence increasing. -/
lemma cofinal_chain (hd : Directed (· ⊆ ·) U) (h : CountablyCofinal U) (K : ι) :
    ∃ F : ℕ → ι, F 0 = K ∧ Monotone (fun n => U (F n)) ∧
      ∀ i, ∃ n, U i ⊆ U (F n) := by
  classical
  obtain ⟨c, hc⟩ := h
  choose b hb hb' using fun i j => hd i j
  let F : ℕ → ι := Nat.rec K (fun n v => b v (c n))
  refine ⟨F, rfl, monotone_nat_of_le_succ (fun n => hb (F n) (c n)), ?_⟩
  intro i
  obtain ⟨n, hn⟩ := hc i
  exact ⟨n+1, hn.trans (hb' (F n) (c n))⟩

/-- Every specified local possibility extends. No size restriction on the
windows, the value types or the sets of admitted readings. -/
theorem extend (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) {e : ∀ i, Set (∀ p : U i, V p)}
    (hc : PairwiseCompatible U e) (K : ι) {z : ∀ p : U K, V p} (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ i, res (U i) g ∈ e i) ∧ res (U K) g = z := by
  classical
  obtain ⟨F, h0, hm, hf⟩ := cofinal_chain hd h K
  subst K
  choose step hs ha using fun n (x : ∀ p : U (F n), V p) (hx : x ∈ e (F n)) =>
    exists_agree hc (F (n+1)) (F n) hx
  let xs : ∀ n, e (F n) := Nat.rec (motive := fun n => e (F n)) ⟨z, hz⟩
    (fun n x => ⟨step n x.1 x.2, hs n x.1 x.2⟩)
  have coh : ∀ n m, n ≤ m → ∀ p (hn : p ∈ U (F n)) (hm' : p ∈ U (F m)),
      (xs m).1 ⟨p, hm'⟩ = (xs n).1 ⟨p, hn⟩ := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro p hp hp'; rfl
    | succ m hnm ih =>
      intro p hp hp'
      have hpM : p ∈ U (F m) := hm hnm hp
      exact (ha m (xs m).1 (xs m).2 p hp' hpM).trans (ih p hp hpM)
  have cover : ∀ p, ∃ n, p ∈ U (F n) := by
    intro p
    obtain ⟨i, hi⟩ := hv p
    obtain ⟨n, hn⟩ := hf i
    exact ⟨n, hn hi⟩
  choose f hf' using cover
  let g : ∀ p, V p := fun p => (xs (f p)).1 ⟨p, hf' p⟩
  have hg : ∀ n p (hp : p ∈ U (F n)), g p = (xs n).1 ⟨p, hp⟩ := by
    intro n p hp
    rcases le_total n (f p) with hle | hle
    · exact coh n (f p) hle p hp (hf' p)
    · exact (coh (f p) n hle p (hf' p) hp).symm
  refine ⟨g, fun i => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hf i
    obtain ⟨w, hw, he⟩ := exists_agree hc i (F n) (xs n).2
    have heq : res (U i) g = w := by
      funext p
      exact (hg n p.1 (hn p.2)).trans (he p.1 p.2 (hn p.2)).symm
    rw [heq]
    exact hw
  · funext p
    exact hg 0 p.1 p.2

theorem free_of_cofinal (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (h : CountablyCofinal U) (S : Set (∀ p, V p)) : FreeRealization S U := by
  intro e _ hc
  refine ⟨canon Set.univ U e, Set.subset_univ _, fun i => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.2 i
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend hd hv h hc i hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

/-- One designated test family has a whole iff every value type admits
exact realization on this cover. -/
theorem cofinal_iff_one_test [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    CountablyCofinal U ↔
      ∃ g : P → ℕ × ι, ∀ i, res (V := fun _ => ℕ × ι) (U i) g ∈ labels U (U i) := by
  constructor
  · intro h
    let i := Classical.arbitrary ι
    obtain ⟨z, hz⟩ := labels_nonempty U i
    obtain ⟨g, hg, _⟩ := extend hd hv h (labels_compatible U) i hz
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact cofinal_of_labels hd hv hg

/-- Universal free realization characterizes countable cofinality on
nonempty directed covers, with literal coordinate restrictions. -/
theorem universal_free_iff [Nonempty ι] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ V : P → Type, FreeRealization (V := V) Set.univ U) ↔ CountablyCofinal U := by
  constructor
  · intro h
    obtain ⟨G, _, hG⟩ := h (fun _ => ℕ × ι) _ (labels_attainable U) (labels_compatible U)
    -- B065 repair: state `hG` in beta-reduced form so that `rw` finds it (Lean 4.36).
    have hG : ∀ j, Field G (res (V := fun _ => ℕ × ι) (U j)) = labels U (U j) := hG
    let i := Classical.arbitrary ι
    obtain ⟨x, hx⟩ := labels_nonempty U i
    rw [← hG i] at hx
    obtain ⟨g, hg, _⟩ := hx
    apply (cofinal_iff_one_test hd hv).mpr
    refine ⟨g, fun j => ?_⟩
    rw [← hG j]
    exact ⟨g, hg, rfl⟩
  · exact fun h _ => free_of_cofinal hd hv h _

end Research.WindowCofinality
