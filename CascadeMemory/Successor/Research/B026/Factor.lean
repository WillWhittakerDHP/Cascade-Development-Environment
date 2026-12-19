import Mathlib
import Research.WindowGluing
import Research.B026.Recon

/-!
# B026 — gluing factors into a carrier condition and a free-realization condition

Nothing here is adopted.  Builds on `Research/WindowGluing.lean` (exp:ad4ef506…) and the abstract
extraction/reconstruction connection `Research/B026/Recon.lean`.

1. `canon` is the reconstruction `Recon.R` for the descriptions `res (U i)`, and `Field · (res (U i))`
   is the extraction `Recon.E`.  Hence `exists_realized_iff_canon`: some `G` realizes `e` in `S` iff
   `canon S U e` does; and the Galois connection `field_subset_iff_subset_canon`.
2. `hullX S U := canon univ U (fun i => Field S (res (U i)))`.  For a cover, `JD S U ↔ hullX S U ⊆ S`
   (`jd_iff_hull_subset`).  Transfer (`realized_canon_of_realized_univ`, no cover needed): if `e` is
   locally attainable from `S` and `hullX S U ⊆ S`, realization in `univ` gives realization of `e` in
   `S` by `canon S U e`.  Factorization (`glue_iff_jd_and_free`): for a cover with `Nonempty ι`,
   `Glue S U ↔ JD S U ∧ FreeRealization S U`.  No running intersection.  Corollaries: running
   intersection (a second proof of `glue_of_jd` for covers), the triangle (`Triangle.univ_jd_not_free`,
   `Triangle.diag_jd_and_free`).
3. `Uncountable`: on an uncountable `Q` with windows all finite subsets and values `ℕ`, the family
   "injective on the window" is locally attainable and pairwise compatible but has no realization in
   the full product, so the full product (which satisfies JD) does not glue.
4. `CountableChain`: on a countable `Q` with windows all finite subsets, every pairwise compatible
   family (local attainability not even needed) is realized in the full product by its canonical
   candidate; hence `Glue S W ↔ JD S W` for every `S`.
-/

set_option autoImplicit false

namespace Research.B026.Factor

open Cascade.Answer Research.WindowGluing

variable {P ι : Type} {V : P → Type}

/-! ## 1. The canonical candidate is the reconstruction -/

theorem field_eq_E (U : ι → Set P) (G : Set (∀ p, V p)) :
    (fun i => Field G (res (U i))) = Recon.E (fun i => res (V := V) (U i)) G := rfl

theorem canon_eq_R (S : Set (∀ p, V p)) (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) :
    canon S U e = Recon.R S (fun i => res (U i)) e := rfl

theorem realized_iff_E {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}
    {G : Set (∀ p, V p)} :
    Realized S U e G ↔ G ⊆ S ∧ Recon.E (fun i => res (U i)) G = e := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, funext h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => congrFun h2 i⟩

/-- **The canonical candidate decides realization.** -/
theorem exists_realized_iff_canon (S : Set (∀ p, V p)) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∃ G, Realized S U e G) ↔ Realized S U e (canon S U e) := by
  constructor
  · rintro ⟨G, hG⟩
    rw [realized_iff_E] at hG ⊢
    exact ⟨fun _ h => h.1,
      (Recon.realize_iff (S := S) (r := fun i => res (U i)) e).mp ⟨G, hG.1, hG.2⟩⟩
  · intro h; exact ⟨_, h⟩

/-- **The Galois connection** between window fields and the canonical candidate. -/
theorem field_subset_iff_subset_canon {S G : Set (∀ p, V p)} (hG : G ⊆ S) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∀ i, Field G (res (U i)) ⊆ e i) ↔ G ⊆ canon S U e :=
  Recon.gc hG e

/-! ## 2. Factorization: carrier condition and free realization -/

/-- The hull of `S` at the windows: all conditions every window reading of which is admissible. -/
def hullX (S : Set (∀ p, V p)) (U : ι → Set P) : Set (∀ p, V p) :=
  canon Set.univ U (fun i => Field S (res (U i)))

/-- Free realization: every locally attainable, pairwise compatible family is realized in the
full product. -/
def FreeRealization (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ e : ∀ i, Set (∀ p : U i, V p), LocallyAttainable S U e → PairwiseCompatible U e →
    ∃ G, Realized Set.univ U e G

variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

lemma subset_hullX : S ⊆ hullX S U := fun s hs => ⟨trivial, fun _ => ⟨s, hs, rfl⟩⟩

/-- **(a)** For a cover, the join dependency is `hullX S U ⊆ S`. -/
theorem jd_iff_hull_subset (hcov : ∀ p, ∃ i, p ∈ U i) : JD S U ↔ hullX S U ⊆ S := by
  rw [jd_iff_rectangle hcov]
  constructor
  · intro h g hg; exact h g hg.2
  · intro h g hg; exact h ⟨trivial, hg⟩

lemma locallyAttainable_univ (hA : LocallyAttainable S U e) : LocallyAttainable Set.univ U e :=
  fun i _ hx => let ⟨s, _, h⟩ := hA i hx; ⟨s, trivial, h⟩

/-- Under local attainability and `hullX S U ⊆ S`, the free canonical candidate is the canonical
candidate in `S`. -/
theorem canon_univ_eq (hA : LocallyAttainable S U e) (hH : hullX S U ⊆ S) :
    canon Set.univ U e = canon S U e :=
  Set.ext fun _ => ⟨fun hg => ⟨hH ⟨trivial, fun i => hA i (hg.2 i)⟩, hg.2⟩,
    fun hg => ⟨trivial, hg.2⟩⟩

/-- **(b) Transfer.** (No cover needed.) -/
theorem realized_canon_of_realized_univ (hA : LocallyAttainable S U e) (hH : hullX S U ⊆ S)
    {G : Set (∀ p, V p)} (h : Realized Set.univ U e G) : Realized S U e (canon S U e) := by
  have h' := (exists_realized_iff_canon _ _ _).mp ⟨G, h⟩
  rw [canon_univ_eq hA hH] at h'
  exact ⟨fun _ hs => hs.1, h'.2⟩

/-- **(b) Converse transfer.** -/
theorem realized_univ_of_realized {G : Set (∀ p, V p)} (h : Realized S U e G) :
    Realized Set.univ U e G :=
  ⟨Set.subset_univ _, h.2⟩

/-- **(c) Factorization.** For a cover by a nonempty family of windows, gluing is the join
dependency together with free realization.  No running-intersection hypothesis. -/
theorem glue_iff_jd_and_free [Nonempty ι] (hcov : ∀ p, ∃ i, p ∈ U i) :
    Glue S U ↔ JD S U ∧ FreeRealization S U := by
  constructor
  · intro h
    exact ⟨jd_of_glue h, fun e hA hc =>
      let ⟨G, hG⟩ := h e hA hc; ⟨G, realized_univ_of_realized hG⟩⟩
  · rintro ⟨hJ, hF⟩ e hA hc
    obtain ⟨G, hG⟩ := hF e hA hc
    exact ⟨_, realized_canon_of_realized_univ hA ((jd_iff_hull_subset hcov).mp hJ) hG⟩

/-- Free realization holds on any running-intersection ordering (from `realized_canon_univ`). -/
theorem free_of_running {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) : FreeRealization S U :=
  fun e hA hc => ⟨_, realized_canon_univ hRI e (locallyAttainable_univ hA) hc⟩

/-- **Second proof of `Research.WindowGluing.glue_of_jd` for covers**, via the factorization and the
free-product case (the theorem itself needs neither the cover nor `NeZero n`). -/
example {n : ℕ} [NeZero n] {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hcov : ∀ p, ∃ i, p ∈ U i) (hRI : RunningIntersection U) (hJ : JD S U) : Glue S U :=
  (glue_iff_jd_and_free hcov).mpr ⟨hJ, free_of_running hRI⟩

namespace Triangle

open Research.WindowGluing.Triangle

lemma cover : ∀ p : Fin 3, ∃ i, p ∈ Research.WindowGluing.Triangle.U i := by
  intro p
  fin_cases p
  · exact ⟨1, by simp [Research.WindowGluing.Triangle.U]⟩
  · exact ⟨0, by simp [Research.WindowGluing.Triangle.U]⟩
  · exact ⟨0, by simp [Research.WindowGluing.Triangle.U]⟩

/-- On the triangle the full product satisfies the join dependency, and free realization fails. -/
theorem univ_jd_not_free :
    JD (V := B) Set.univ Research.WindowGluing.Triangle.U ∧
      ¬ FreeRealization (V := B) Set.univ Research.WindowGluing.Triangle.U := by
  obtain ⟨hJ, hG⟩ := full_jd_not_glue
  exact ⟨hJ, fun hF => hG ((glue_iff_jd_and_free cover).mpr ⟨hJ, hF⟩)⟩

/-- The diagonal `{000,111}` has both halves. -/
theorem diag_jd_and_free :
    JD (V := B) diag Research.WindowGluing.Triangle.U ∧
      FreeRealization (V := B) diag Research.WindowGluing.Triangle.U :=
  (glue_iff_jd_and_free cover).mp diag_glue.1

end Triangle

/-! ## 3–4. All finite windows of a type -/

/-- Windows indexed by finite subsets: `W F = ↑F`. -/
def W {Q : Type} (F : Finset Q) : Set Q := ↑F

lemma W_cover {Q : Type} [DecidableEq Q] : ∀ p : Q, ∃ F : Finset Q, p ∈ W F :=
  fun p => ⟨{p}, by simp [W]⟩

instance {Q : Type} (F : Finset Q) : Finite (W F) := (Finset.finite_toSet F).to_subtype

namespace Uncountable

variable {Q : Type}

/-- On each window: injective `ℕ`-labellings. -/
def inj (F : Finset Q) : Set (W F → ℕ) := {x | Function.Injective x}

/-- An injective labelling of a finite subwindow extends to an injective labelling of a countable
window. -/
lemma exists_inj_ext {A B : Set Q} (h : A ⊆ B) [Finite A] [Countable B] (z : A → ℕ)
    (hz : Function.Injective z) :
    ∃ x : B → ℕ, Function.Injective x ∧ resSub (V := fun _ => ℕ) h x = z := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat B
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, z a ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range z).bddAbove
    exact ⟨N, fun a => hN ⟨a, rfl⟩⟩
  refine ⟨fun p => if hp : p.1 ∈ A then z ⟨p.1, hp⟩ else N + 1 + c p, ?_, ?_⟩
  · intro p q hpq
    by_cases hp : p.1 ∈ A
    · by_cases hq : q.1 ∈ A
      · simp only [dif_pos hp, dif_pos hq] at hpq
        exact Subtype.ext (Subtype.mk.inj (hz hpq))
      · simp only [dif_pos hp, dif_neg hq] at hpq
        have := hN ⟨p.1, hp⟩; omega
    · by_cases hq : q.1 ∈ A
      · simp only [dif_neg hp, dif_pos hq] at hpq
        have := hN ⟨q.1, hq⟩; omega
      · simp only [dif_neg hp, dif_neg hq] at hpq
        exact hc (by omega)
  · funext a
    simp [resSub, a.2]

lemma field_inj_resSub {A B : Set Q} (h : A ⊆ B) [Finite B] :
    Field {x : B → ℕ | Function.Injective x} (resSub (V := fun _ => ℕ) h) =
      {z | Function.Injective z} := by
  have : Finite A := Finite.Set.subset B h
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ a b hab
    exact Subtype.ext (Subtype.mk.inj
      (hx hab : (⟨a.1, h a.2⟩ : B) = ⟨b.1, h b.2⟩))
  · intro hz
    obtain ⟨x, hx, hxz⟩ := exists_inj_ext h z hz
    exact ⟨x, hx, hxz⟩

theorem attainable : LocallyAttainable (V := fun _ : Q => ℕ) Set.univ W inj := by
  classical
  intro F x _
  exact ⟨fun p => if hp : p ∈ W F then x ⟨p, hp⟩ else 0, trivial,
    funext fun a => by simp [res, a.2]⟩

theorem compatible : PairwiseCompatible (V := fun _ : Q => ℕ) W inj := by
  intro F G
  exact (field_inj_resSub (B := W F) _).trans (field_inj_resSub (B := W G) _).symm

/-- **No realization in the full product** when `Q` is uncountable: a member of a realizing `G`
would be an injection `Q → ℕ`. -/
theorem not_realized (hQ : ¬ Countable Q) :
    ¬ ∃ G, Realized (V := fun _ : Q => ℕ) Set.univ W inj G := by
  classical
  rintro ⟨G, -, hG⟩
  have hne : (inj (∅ : Finset Q)).Nonempty :=
    ⟨fun p => absurd p.2 (by simp [W]), fun a => absurd a.2 (by simp [W])⟩
  obtain ⟨x, hx⟩ := hne
  rw [← hG ∅] at hx
  obtain ⟨g, hg, -⟩ := hx
  have hinj : Function.Injective g := by
    intro p q hpq
    have hm : res (V := fun _ : Q => ℕ) (W {p, q}) g ∈ inj {p, q} := by
      rw [← hG]; exact ⟨g, hg, rfl⟩
    have := hm (a₁ := ⟨p, by simp [W]⟩) (a₂ := ⟨q, by simp [W]⟩) hpq
    exact congrArg Subtype.val this
  exact hQ hinj.countable

/-- **Free realization fails without any cycle**: on an uncountable type with all finite windows
(a directed family), the full product satisfies the join dependency but does not glue. -/
theorem univ_jd_not_glue (hQ : ¬ Countable Q) :
    JD (V := fun _ : Q => ℕ) Set.univ W ∧ ¬ Glue (V := fun _ : Q => ℕ) Set.univ W ∧
      ¬ FreeRealization (V := fun _ : Q => ℕ) Set.univ W :=
  ⟨fun g _ => ⟨g, trivial, fun _ _ => rfl⟩,
    fun h => not_realized hQ (h inj attainable compatible),
    fun h => not_realized hQ (h inj attainable compatible)⟩

/-- The instance `Q = ℝ`. -/
theorem real_univ_not_glue : ¬ Glue (V := fun _ : ℝ => ℕ) Set.univ W :=
  (univ_jd_not_glue (Q := ℝ) (not_countable)).2.1

end Uncountable

namespace CountableChain

variable {Q : Type} {V : Q → Type}

lemma sub_mem {e : ∀ F : Finset Q, Set (∀ p : W F, V p)} (hc : PairwiseCompatible W e)
    {K F : Finset Q} (hKF : K ⊆ F) {x : ∀ p : W F, V p} (hx : x ∈ e F) :
    ∃ w ∈ e K, ∀ p (hp : p ∈ K), w ⟨p, hp⟩ = x ⟨p, hKF hp⟩ := by
  have hm : resSub (Set.inter_subset_right : W K ∩ W F ⊆ W F) x ∈
      Field (e K) (resSub (Set.inter_subset_left : W K ∩ W F ⊆ W K)) := by
    rw [hc K F]; exact ⟨x, hx, rfl⟩
  obtain ⟨w, hw, hwx⟩ := hm
  exact ⟨w, hw, fun p hp => congrFun hwx ⟨p, hp, hKF hp⟩⟩

lemma ext_mem {e : ∀ F : Finset Q, Set (∀ p : W F, V p)} (hc : PairwiseCompatible W e)
    {F F' : Finset Q} (hFF' : F ⊆ F') {x : ∀ p : W F, V p} (hx : x ∈ e F) :
    ∃ y ∈ e F', ∀ p (hp : p ∈ F), y ⟨p, hFF' hp⟩ = x ⟨p, hp⟩ := by
  have hm : resSub (Set.inter_subset_left : W F ∩ W F' ⊆ W F) x ∈
      Field (e F') (resSub (Set.inter_subset_right : W F ∩ W F' ⊆ W F')) := by
    rw [← hc F F']; exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hm
  exact ⟨y, hy, fun p hp => congrFun hyx ⟨p, hp, hFF' hp⟩⟩

/-- Every point of a local attribution extends, along a cofinal chain of finite windows, to a
global condition all of whose finite-window readings are allowed. -/
theorem extend [Countable Q] {e : ∀ F : Finset Q, Set (∀ p : W F, V p)}
    (hc : PairwiseCompatible W e) (H : Finset Q) (z : ∀ p : W H, V p) (hz : z ∈ e H) :
    ∃ g : ∀ p, V p, (∀ K, res (W K) g ∈ e K) ∧ res (W H) g = z := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat Q
  let F : ℕ → Finset Q := fun n => H ∪ (Finset.range n).preimage f hf.injOn
  have memF : ∀ n p, p ∈ F n ↔ p ∈ H ∨ f p < n := by
    intro n p; simp [F]
  have monoF : ∀ n m, n ≤ m → F n ⊆ F m := by
    intro n m hnm p hp
    rcases (memF n p).1 hp with h | h
    · exact (memF m p).2 (Or.inl h)
    · exact (memF m p).2 (Or.inr (lt_of_lt_of_le h hnm))
  have hstep : ∀ n, ∀ x ∈ e (F n), ∃ y ∈ e (F (n + 1)),
      ∀ p (hp : p ∈ F n), y ⟨p, monoF n (n + 1) (Nat.le_succ n) hp⟩ = x ⟨p, hp⟩ :=
    fun n x hx => ext_mem hc (monoF n (n + 1) (Nat.le_succ n)) hx
  choose step hstep_mem hstep_eq using hstep
  obtain ⟨x0, hx0, hx0z⟩ := ext_mem hc (Finset.subset_union_left : H ⊆ F 0) hz
  let xs : ∀ n, {x // x ∈ e (F n)} := fun n =>
    Nat.rec (motive := fun n => {x // x ∈ e (F n)}) ⟨x0, hx0⟩
      (fun n x => ⟨step n x.1 x.2, hstep_mem n x.1 x.2⟩) n
  have coh : ∀ n m, n ≤ m → ∀ p (hp : p ∈ F n) (hp' : p ∈ F m),
      (xs m).1 ⟨p, hp'⟩ = (xs n).1 ⟨p, hp⟩ := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro p hp hp'; rfl
    | succ m hnm ih =>
      intro p hp hp'
      have hpm : p ∈ F m := monoF n m hnm hp
      have := hstep_eq m (xs m).1 (xs m).2 p hpm
      exact this.trans (ih p hp hpm)
  let g : ∀ p, V p := fun p =>
    (xs (f p + 1)).1 ⟨p, (memF _ p).2 (Or.inr (Nat.lt_succ_self _))⟩
  have hgx : ∀ n p (hp : p ∈ F n), g p = (xs n).1 ⟨p, hp⟩ := by
    intro n p hp
    have h1 := coh n (max n (f p + 1)) (le_max_left _ _) p hp
      (monoF n _ (le_max_left _ _) hp)
    have h2 := coh (f p + 1) (max n (f p + 1)) (le_max_right _ _) p
      ((memF _ p).2 (Or.inr (Nat.lt_succ_self _))) (monoF n _ (le_max_left _ _) hp)
    exact h2.symm.trans h1
  refine ⟨g, fun K => ?_, ?_⟩
  · have hKF : K ⊆ F (K.sup fun q => f q + 1) := by
      intro q hq
      refine (memF _ q).2 (Or.inr ?_)
      exact Nat.lt_of_succ_le (Finset.le_sup (f := fun q => f q + 1) hq)
    obtain ⟨w, hw, hwx⟩ := sub_mem hc hKF (xs _).2
    have : res (W K) g = w := by
      funext ⟨p, hp⟩
      exact (hgx _ p (hKF hp)).trans (hwx p hp).symm
    rw [this]; exact hw
  · funext ⟨p, hp⟩
    exact (hgx 0 p (Finset.subset_union_left hp)).trans (hx0z p hp)

/-- **Countable types: every pairwise compatible family on all finite windows is realized in the
full product** by its canonical candidate (local attainability is not needed). -/
theorem realized_canon_univ_countable [Countable Q] (e : ∀ F : Finset Q, Set (∀ p : W F, V p))
    (hc : PairwiseCompatible W e) : Realized Set.univ W e (canon Set.univ W e) := by
  refine ⟨Set.subset_univ _, fun K => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 K
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend hc K z hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

theorem free [Countable Q] (S : Set (∀ p, V p)) : FreeRealization S (W (Q := Q)) :=
  fun e _ hc => ⟨_, realized_canon_univ_countable e hc⟩

/-- **On a countable type with all finite windows, gluing is the join dependency.** -/
theorem glue_iff_jd [Countable Q] (S : Set (∀ p, V p)) : Glue S (W (Q := Q)) ↔ JD S W := by
  classical
  rw [glue_iff_jd_and_free W_cover]
  exact ⟨fun h => h.1, fun h => ⟨h, free S⟩⟩

end CountableChain

end Research.B026.Factor
